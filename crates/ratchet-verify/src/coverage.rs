//! Functional coverage (MVP spec §8): coverpoints with named bins,
//! ignore/illegal bins, and two-coverpoint crosses. Sampling is
//! explicit. Merge across seeds is implemented (shape-checked);
//! a coverage database format is P1.
//!
//! Semantics are aligned with the formal layer's coverage
//! (`ratchet-formal`): illegal bins are checked before ignore
//! bins, so a value in both is a named illegal failure, never
//! silently dropped; overlapping regular bins are refused by
//! name instead of first-match attribution. Predicate overlap
//! is not decidable at construction in general, so overlap is
//! refused by name when a sampled/classified value matches more
//! than one bin (duplicate labels/values refuse at registration).

use std::rc::Rc;

type Pred<T> = Rc<dyn Fn(&T) -> bool>;

struct Bin<T> {
    label: String,
    pred: Pred<T>,
    hits: u64,
}

/// A coverpoint over values of `T`. A sampled value matching
/// more than one regular bin is refused by name (overlap), never
/// first-match attributed. `illegal` matches are reported by
/// [`Coverpoint::sample`] returning the illegal label and take
/// precedence over `ignore`; `ignore` matches are dropped.
pub struct Coverpoint<T> {
    name: String,
    bins: Vec<Bin<T>>,
    ignore: Vec<Pred<T>>,
    illegal: Vec<Bin<T>>,
    samples: u64,
    ignored: u64,
    unhit_samples: u64,
}

impl<T> Coverpoint<T> {
    pub fn new(name: &str) -> Self {
        Coverpoint {
            name: name.to_string(),
            bins: Vec::new(),
            ignore: Vec::new(),
            illegal: Vec::new(),
            samples: 0,
            ignored: 0,
            unhit_samples: 0,
        }
    }

    pub fn bin(mut self, label: &str, pred: impl Fn(&T) -> bool + 'static) -> Self {
        assert!(
            !self.bins.iter().any(|b| b.label == label),
            "coverage overlap refused by name: coverpoint `{}` duplicate bin label `{label}`",
            self.name
        );
        self.bins.push(Bin {
            label: label.to_string(),
            pred: Rc::new(pred),
            hits: 0,
        });
        self
    }

    /// Convenience: one bin per value in `values`, labeled by Debug.
    pub fn bins_for_values(mut self, values: &[T]) -> Self
    where
        T: Clone + PartialEq + std::fmt::Debug + 'static,
    {
        for (i, v) in values.iter().enumerate() {
            assert!(
                !values[..i].contains(v),
                "coverage overlap refused by name: coverpoint `{}` duplicate bin value {v:?}",
                self.name
            );
            let v = v.clone();
            self.bins.push(Bin {
                label: format!("{v:?}"),
                pred: Rc::new(move |x: &T| *x == v),
                hits: 0,
            });
        }
        self
    }

    pub fn ignore(mut self, pred: impl Fn(&T) -> bool + 'static) -> Self {
        self.ignore.push(Rc::new(pred));
        self
    }

    pub fn illegal(mut self, label: &str, pred: impl Fn(&T) -> bool + 'static) -> Self {
        self.illegal.push(Bin {
            label: label.to_string(),
            pred: Rc::new(pred),
            hits: 0,
        });
        self
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Label of the bin `v` falls in, without recording a hit.
    /// Panics naming the bins if `v` matches more than one
    /// (overlap refused by name, as in [`Coverpoint::sample`]).
    pub fn classify(&self, v: &T) -> Option<String> {
        let mut hits = self.bins.iter().filter(|b| (b.pred)(v));
        let first = hits.next()?;
        if let Some(second) = hits.next() {
            panic!(
                "coverage overlap refused by name: coverpoint `{}` bins `{}` and `{}` both match the sampled value",
                self.name, first.label, second.label
            );
        }
        Some(first.label.clone())
    }

    /// Record one sample. Returns `Err(label)` if an illegal bin
    /// was hit (the caller reports it as an error), `Ok(Some(label))`
    /// for a bin hit, `Ok(None)` for ignored/unbinned samples.
    pub fn sample(&mut self, v: &T) -> Result<Option<String>, String> {
        self.samples += 1;
        // Illegal before ignore (aligned with formal coverage):
        // a value in both is a named illegal failure.
        for b in &mut self.illegal {
            if (b.pred)(v) {
                b.hits += 1;
                return Err(b.label.clone());
            }
        }
        if self.ignore.iter().any(|p| p(v)) {
            self.ignored += 1;
            return Ok(None);
        }
        let matched: Vec<usize> = self
            .bins
            .iter()
            .enumerate()
            .filter(|(_, b)| (b.pred)(v))
            .map(|(i, _)| i)
            .collect();
        match matched.as_slice() {
            [] => {
                self.unhit_samples += 1;
                Ok(None)
            }
            [i] => {
                self.bins[*i].hits += 1;
                Ok(Some(self.bins[*i].label.clone()))
            }
            [i, j, ..] => Err(format!(
                "coverage overlap refused by name: coverpoint `{}` bins `{}` and `{}` both match the sampled value",
                self.name, self.bins[*i].label, self.bins[*j].label
            )),
        }
    }

    pub fn bin_labels(&self) -> Vec<&str> {
        self.bins.iter().map(|b| b.label.as_str()).collect()
    }

    pub fn bin_hits(&self, label: &str) -> u64 {
        self.bins
            .iter()
            .find(|b| b.label == label)
            .map(|b| b.hits)
            .unwrap_or(0)
    }

    pub fn hit_bins(&self) -> usize {
        self.bins.iter().filter(|b| b.hits > 0).count()
    }

    pub fn total_bins(&self) -> usize {
        self.bins.len()
    }

    pub fn percent(&self) -> f64 {
        if self.bins.is_empty() {
            100.0
        } else {
            100.0 * self.hit_bins() as f64 / self.bins.len() as f64
        }
    }

    pub fn unhit_labels(&self) -> Vec<String> {
        self.bins
            .iter()
            .filter(|b| b.hits == 0)
            .map(|b| b.label.clone())
            .collect()
    }

    /// Merge counts from another run of the same coverpoint
    /// (same name and bin labels, e.g. across seeds). Mismatched
    /// shape is an error naming the difference, never a silent
    /// partial merge.
    pub fn merge(&mut self, other: &Coverpoint<T>) -> Result<(), String> {
        if self.name != other.name {
            return Err(format!(
                "coverage merge: name mismatch {} vs {}",
                self.name, other.name
            ));
        }
        let mine: Vec<&str> = self.bins.iter().map(|b| b.label.as_str()).collect();
        let theirs: Vec<&str> = other.bins.iter().map(|b| b.label.as_str()).collect();
        if mine != theirs {
            return Err(format!(
                "coverage merge {}: bin labels differ {mine:?} vs {theirs:?}",
                self.name
            ));
        }
        for (a, b) in self.bins.iter_mut().zip(other.bins.iter()) {
            a.hits += b.hits;
        }
        for (a, b) in self.illegal.iter_mut().zip(other.illegal.iter()) {
            a.hits += b.hits;
        }
        self.samples += other.samples;
        self.ignored += other.ignored;
        self.unhit_samples += other.unhit_samples;
        Ok(())
    }

    pub fn report_line(&self) -> String {
        let unhit = self.unhit_labels();
        format!(
            "coverage {}: {}/{} bins ({:.1}%), {} samples{}",
            self.name,
            self.hit_bins(),
            self.total_bins(),
            self.percent(),
            self.samples,
            if unhit.is_empty() {
                String::new()
            } else {
                format!(", unhit: {}", unhit.join(", "))
            }
        )
    }
}

/// Cross of two coverpoints: cartesian bins over their labels,
/// minus ignored combinations. Sample with the same values the two
/// coverpoints sample.
pub struct Cross<A, B> {
    name: String,
    a_labels: Vec<String>,
    b_labels: Vec<String>,
    ignore: Vec<(String, String)>,
    hits: std::collections::HashMap<(String, String), u64>,
    samples: u64,
    _marker: std::marker::PhantomData<(A, B)>,
}

impl<A, B> Cross<A, B> {
    pub fn new(name: &str, a: &Coverpoint<A>, b: &Coverpoint<B>) -> Self {
        Cross {
            name: name.to_string(),
            a_labels: a.bins.iter().map(|x| x.label.clone()).collect(),
            b_labels: b.bins.iter().map(|x| x.label.clone()).collect(),
            ignore: Vec::new(),
            hits: std::collections::HashMap::new(),
            samples: 0,
            _marker: std::marker::PhantomData,
        }
    }

    pub fn ignore(mut self, a_label: &str, b_label: &str) -> Self {
        self.ignore.push((a_label.to_string(), b_label.to_string()));
        self
    }

    fn is_ignored(&self, a: &str, b: &str) -> bool {
        self.ignore.iter().any(|(x, y)| x == a && y == b)
    }

    pub fn sample(&mut self, a: &Coverpoint<A>, av: &A, b: &Coverpoint<B>, bv: &B) {
        if let (Some(al), Some(bl)) = (a.classify(av), b.classify(bv)) {
            self.sample_labels(&al, &bl);
        }
    }

    pub fn sample_labels(&mut self, al: &str, bl: &str) {
        if !self.is_ignored(al, bl) {
            *self
                .hits
                .entry((al.to_string(), bl.to_string()))
                .or_insert(0) += 1;
            self.samples += 1;
        }
    }

    pub fn total_bins(&self) -> usize {
        self.a_labels
            .iter()
            .flat_map(|a| self.b_labels.iter().map(move |b| (a, b)))
            .filter(|(a, b)| !self.is_ignored(a, b))
            .count()
    }

    pub fn hit_bins(&self) -> usize {
        self.hits.len()
    }

    pub fn percent(&self) -> f64 {
        let total = self.total_bins();
        if total == 0 {
            100.0
        } else {
            100.0 * self.hit_bins() as f64 / total as f64
        }
    }

    pub fn merge(&mut self, other: &Cross<A, B>) -> Result<(), String> {
        if self.name != other.name
            || self.a_labels != other.a_labels
            || self.b_labels != other.b_labels
            || self.ignore != other.ignore
        {
            return Err(format!(
                "coverage merge: cross {} shape mismatch",
                self.name
            ));
        }
        for (k, v) in &other.hits {
            *self.hits.entry(k.clone()).or_insert(0) += *v;
        }
        self.samples += other.samples;
        Ok(())
    }

    pub fn report_line(&self) -> String {
        let mut unhit = Vec::new();
        for a in &self.a_labels {
            for b in &self.b_labels {
                if !self.is_ignored(a, b) && !self.hits.contains_key(&(a.clone(), b.clone())) {
                    unhit.push(format!("{a}x{b}"));
                }
            }
        }
        format!(
            "coverage {}: {}/{} cross bins ({:.1}%), {} samples{}",
            self.name,
            self.hit_bins(),
            self.total_bins(),
            self.percent(),
            self.samples,
            if unhit.is_empty() {
                String::new()
            } else {
                format!(", unhit: {}", unhit.join(", "))
            }
        )
    }
}

/// Coverage-driven generation: per-bin item generators; each draw
/// targets a randomly chosen *unhit* bin (all bins once coverage
/// is full), samples the coverpoint, and returns the item. Closes
/// coverage holes by construction instead of by seed luck.
type BinGen<T> = Box<dyn FnMut(&mut crate::stimulus::Rng) -> T>;

pub struct CoverageDriven<T> {
    coverpoint: std::rc::Rc<std::cell::RefCell<Coverpoint<T>>>,
    generators: Vec<(String, BinGen<T>)>,
}

impl<T> CoverageDriven<T> {
    pub fn new(coverpoint: std::rc::Rc<std::cell::RefCell<Coverpoint<T>>>) -> Self {
        CoverageDriven {
            coverpoint,
            generators: Vec::new(),
        }
    }

    /// Register the generator for one bin label. Unknown labels
    /// panic at registration, not at draw time.
    pub fn bin_gen(
        mut self,
        label: &str,
        gen: impl FnMut(&mut crate::stimulus::Rng) -> T + 'static,
    ) -> Self {
        assert!(
            self.coverpoint.borrow().bin_labels().contains(&label),
            "coverage-driven: unknown bin {label:?} for coverpoint {}",
            self.coverpoint.borrow().name()
        );
        self.generators.push((label.to_string(), Box::new(gen)));
        self
    }

    pub fn gen(&mut self, rng: &mut crate::stimulus::Rng) -> T {
        assert!(
            !self.generators.is_empty(),
            "coverage-driven: no bin generators registered"
        );
        let unhit = self.coverpoint.borrow().unhit_labels();
        let candidates: Vec<usize> = self
            .generators
            .iter()
            .enumerate()
            .filter(|(_, (label, _))| unhit.is_empty() || unhit.contains(label))
            .map(|(i, _)| i)
            .collect();
        let pick = candidates[rng.below(candidates.len() as u64) as usize];
        let item = (self.generators[pick].1)(rng);
        let _ = self.coverpoint.borrow_mut().sample(&item);
        item
    }

    pub fn percent(&self) -> f64 {
        self.coverpoint.borrow().percent()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bins_ignore_illegal_and_cross() {
        let mut op = Coverpoint::new("op")
            .bins_for_values(&[0u64, 1, 2])
            .ignore(|v| *v == 99)
            .illegal("reserved", |v| *v == 3);
        let mut occ = Coverpoint::new("occ")
            .bin("empty", |v: &u64| *v == 0)
            .bin("some", |v: &u64| *v >= 1 && *v < 4)
            .bin("full", |v: &u64| *v >= 4);
        let mut cross = Cross::new("op_x_occ", &op, &occ).ignore("0", "full");

        assert_eq!(op.sample(&0).unwrap(), Some("0".to_string()));
        assert_eq!(op.sample(&99).unwrap(), None);
        assert_eq!(op.sample(&3).unwrap_err(), "reserved");
        occ.sample(&0).unwrap();
        cross.sample(&op, &0, &occ, &0);
        cross.sample(&op, &0, &occ, &4); // ignored combination

        assert_eq!(op.hit_bins(), 1);
        assert_eq!(op.total_bins(), 3);
        assert_eq!(cross.hit_bins(), 1);
        assert_eq!(cross.total_bins(), 8);
        assert!(op.report_line().contains("unhit: 1, 2"));
    }
    #[test]
    fn illegal_takes_precedence_over_ignore() {
        // Negative control: value in both ignore and illegal must
        // be a named illegal failure, never silently dropped.
        let mut cp = Coverpoint::new("op")
            .bins_for_values(&[0u64, 1])
            .ignore(|v| *v == 3)
            .illegal("reserved", |v| *v == 3);
        assert_eq!(cp.sample(&3).unwrap_err(), "reserved");
        assert_eq!(cp.ignored, 0);
    }

    #[test]
    fn overlapping_bins_refused_by_name() {
        // Negative control: overlapping predicate bins refuse by
        // name at sample time, never first-match attribution.
        let mut cp = Coverpoint::new("occ")
            .bin("lo", |v: &u64| *v <= 4)
            .bin("hi", |v: &u64| *v >= 4);
        let err = cp.sample(&4).unwrap_err();
        assert!(err.contains("overlap refused by name"), "{err}");
        assert!(err.contains("`lo`") && err.contains("`hi`"), "{err}");
        assert_eq!(cp.hit_bins(), 0);
        // Non-overlapping samples still attribute normally.
        assert_eq!(cp.sample(&0).unwrap(), Some("lo".to_string()));
    }

    #[test]
    #[should_panic(expected = "overlap refused by name")]
    fn classify_overlap_refused_by_name() {
        let cp = Coverpoint::new("occ")
            .bin("lo", |v: &u64| *v <= 4)
            .bin("hi", |v: &u64| *v >= 4);
        let _ = cp.classify(&4);
    }

    #[test]
    #[should_panic(expected = "duplicate bin label")]
    fn duplicate_bin_label_refused_at_registration() {
        let _ = Coverpoint::new("occ")
            .bin("lo", |v: &u64| *v == 0)
            .bin("lo", |v: &u64| *v == 1);
    }

}
