//! Functional coverage: the Ratchet-native equivalent of
//! SystemVerilog covergroups — coverpoints over property
//! leaves, bins (ranges/values), ignore_bins, illegal_bins,
//! crosses (with ignore/illegal combinations), collection over
//! campaign traces (runtime on/off, default on), reporting
//! with per-bin counts, JSON export and UCIS 1.0 XML
//! interchange export, and cover-directed generation
//! targets. See docs/FORMAL_CRG.md for the feature ledger.
//!
//! Semantics choices (named, SV-aligned where the surface
//! maps): bins of one coverpoint must not overlap (refused by
//! name — deterministic cross attribution); ignore bins take
//! precedence and are excluded from the coverage goal; illegal
//! bins take precedence over regular bins and a hit is a named
//! failure, never a counted bin. Cross totals are the product
//! of regular bin counts minus ignore/illegal combinations.

use crate::crg::CrgError;
use crate::smt::Expr;
use crate::ts::TransitionSystem;
use std::collections::BTreeMap;

type Res<T> = Result<T, CrgError>;

#[derive(Clone, Debug)]
pub struct Bin {
    pub name: String,
    pub lo: u128,
    pub hi: u128,
}

impl Bin {
    pub fn range(name: &str, lo: u128, hi: u128) -> Bin {
        Bin {
            name: name.into(),
            lo,
            hi,
        }
    }
    pub fn value(name: &str, v: u128) -> Bin {
        Bin::range(name, v, v)
    }
    fn contains(&self, v: u128) -> bool {
        self.lo <= v && v <= self.hi
    }
}

#[derive(Clone, Debug)]
pub struct Coverpoint {
    pub name: String,
    /// Property leaf sampled by this coverpoint.
    pub leaf: String,
    pub bins: Vec<Bin>,
    pub ignore_bins: Vec<Bin>,
    pub illegal_bins: Vec<Bin>,
    pub weight: u64,
}

impl Coverpoint {
    pub fn new(name: &str, leaf: &str) -> Coverpoint {
        Coverpoint {
            name: name.into(),
            leaf: leaf.into(),
            bins: Vec::new(),
            ignore_bins: Vec::new(),
            illegal_bins: Vec::new(),
            weight: 1,
        }
    }
    pub fn bin(mut self, b: Bin) -> Coverpoint {
        self.bins.push(b);
        self
    }
    /// SV `bins x[] = {[lo:hi]}` split into `count` bins.
    pub fn bins_split(mut self, prefix: &str, lo: u128, hi: u128, count: usize) -> Coverpoint {
        assert!(count > 0 && lo <= hi);
        let span = hi - lo + 1;
        for i in 0..count {
            let b_lo = lo + span * i as u128 / count as u128;
            let b_hi = lo + span * (i as u128 + 1) / count as u128 - 1;
            if b_lo <= b_hi {
                self.bins
                    .push(Bin::range(&format!("{prefix}_{i}"), b_lo, b_hi));
            }
        }
        self
    }
    pub fn ignore_bin(mut self, b: Bin) -> Coverpoint {
        self.ignore_bins.push(b);
        self
    }
    pub fn illegal_bin(mut self, b: Bin) -> Coverpoint {
        self.illegal_bins.push(b);
        self
    }
    pub fn weight(mut self, w: u64) -> Coverpoint {
        self.weight = w;
        self
    }
    fn validate(&self) -> Res<()> {
        if self.bins.is_empty() {
            return Err(CrgError::Refused(format!(
                "coverpoint `{}` has no bins",
                self.name
            )));
        }
        if self.weight == 0 {
            return Err(CrgError::Refused(format!(
                "coverpoint `{}` has zero weight",
                self.name
            )));
        }
        for (i, a) in self.bins.iter().enumerate() {
            if a.lo > a.hi {
                return Err(CrgError::Refused(format!(
                    "bin `{}.{}` has empty range {}..={}",
                    self.name, a.name, a.lo, a.hi
                )));
            }
            for b in &self.bins[i + 1..] {
                if a.lo <= b.hi && b.lo <= a.hi {
                    return Err(CrgError::Refused(format!(
                        "coverpoint `{}` bins `{}` and `{}` overlap (refused by name: deterministic cross attribution)",
                        self.name, a.name, b.name
                    )));
                }
            }
        }
        Ok(())
    }
    /// Classify a sampled value: Ok(Some(bin)) counted,
    /// Ok(None) ignored/unbinned, Err illegal hit.
    fn classify(&self, v: u128) -> Res<Option<&Bin>> {
        for b in &self.illegal_bins {
            if b.contains(v) {
                return Err(CrgError::Illegal(format!(
                    "illegal bin hit: coverpoint `{}` (leaf `{}`) value {v} in illegal bin `{}` [{}:{}]",
                    self.name, self.leaf, b.name, b.lo, b.hi
                )));
            }
        }
        for b in &self.ignore_bins {
            if b.contains(v) {
                return Ok(None);
            }
        }
        Ok(self.bins.iter().find(|b| b.contains(v)))
    }
}

#[derive(Clone, Debug)]
pub struct Cross {
    pub name: String,
    pub points: Vec<String>,
    /// Combinations (bin name per point, in `points` order)
    /// excluded from the goal.
    pub ignore_combos: Vec<Vec<String>>,
    pub illegal_combos: Vec<Vec<String>>,
    pub weight: u64,
}

impl Cross {
    pub fn new(name: &str, points: &[&str]) -> Cross {
        Cross {
            name: name.into(),
            points: points.iter().map(|s| s.to_string()).collect(),
            ignore_combos: Vec::new(),
            illegal_combos: Vec::new(),
            weight: 1,
        }
    }
    pub fn ignore_combo(mut self, combo: &[&str]) -> Cross {
        self.ignore_combos
            .push(combo.iter().map(|s| s.to_string()).collect());
        self
    }
    pub fn illegal_combo(mut self, combo: &[&str]) -> Cross {
        self.illegal_combos
            .push(combo.iter().map(|s| s.to_string()).collect());
        self
    }
    pub fn weight(mut self, w: u64) -> Cross {
        self.weight = w;
        self
    }
}

/// Per-bin hit count for one regular/ignore/illegal bin.
/// `count` is the number of samples classified into the bin
/// (0 for a bin never hit; ignore/illegal bins are never
/// counted, so their counts stay 0 by construction).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BinCount {
    /// Stable id: percent-encoded path components joined
    /// by `/` (see `stable_id`).
    pub id: String,
    /// Hierarchical path: [group, coverpoint, bin].
    pub path: Vec<String>,
    pub name: String,
    pub lo: u128,
    pub hi: u128,
    pub count: u64,
}

/// Detailed per-coverpoint report: every declared bin with
/// its hit count, in declaration order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoverpointReport {
    pub id: String,
    /// Hierarchical path: [group, coverpoint].
    pub path: Vec<String>,
    pub name: String,
    pub leaf: String,
    pub weight: u64,
    pub hit: usize,
    pub total: usize,
    pub bins: Vec<BinCount>,
    pub ignore_bins: Vec<BinCount>,
    pub illegal_bins: Vec<BinCount>,
}

/// Per-combination hit count for one cross combination
/// (`bins` = bin name per point, in cross point order).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrossComboCount {
    pub id: String,
    /// Hierarchical path: [group, cross, bin...].
    pub path: Vec<String>,
    pub bins: Vec<String>,
    pub count: u64,
}

/// Detailed per-cross report: every regular combination
/// (product of regular bins minus ignore/illegal combos)
/// with its hit count, in declaration enumeration order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrossReport {
    pub id: String,
    /// Hierarchical path: [group, cross].
    pub path: Vec<String>,
    pub name: String,
    pub points: Vec<String>,
    pub weight: u64,
    pub hit: usize,
    pub total: usize,
    pub combos: Vec<CrossComboCount>,
    pub ignore_combos: Vec<Vec<String>>,
    pub illegal_combos: Vec<Vec<String>>,
}

#[derive(Clone, Debug, Default)]
pub struct CoverReport {
    /// Stable id of the covergroup (percent-encoded name).
    pub id: String,
    /// Hierarchical path: [group].
    pub path: Vec<String>,
    /// Covergroup name.
    pub name: String,
    /// Whether collection was enabled when the report was
    /// taken (disabled = no samples were counted while off).
    pub enabled: bool,
    pub samples: u64,
    pub illegal_hits: u64,
    /// (name, hit, total) per coverpoint, declaration order.
    pub points: Vec<(String, usize, usize)>,
    pub crosses: Vec<(String, usize, usize)>,
    /// Per-bin counts, parallel to `points`/`crosses`.
    pub point_details: Vec<CoverpointReport>,
    pub cross_details: Vec<CrossReport>,
    pub hit: usize,
    pub total: usize,
    /// Weight-averaged coverage percent (SV covergroup
    /// `get_coverage` shape).
    pub weighted_pct: f64,
}

/// Stable hierarchical id: each path component
/// percent-encoded (unreserved `A-Za-z0-9._-` kept, every
/// other UTF-8 byte `%XX`), joined by `/`. Deterministic
/// from names alone — same definition, same id, every run;
/// a `/` inside a name can never alias a path boundary.
pub fn stable_id(components: &[&str]) -> String {
    let mut out = String::new();
    for (i, comp) in components.iter().enumerate() {
        if i > 0 {
            out.push('/');
        }
        for b in comp.bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-') {
                out.push(b as char);
            } else {
                out.push_str(&format!("%{b:02X}"));
            }
        }
    }
    out
}

fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn json_bin(b: &BinCount, out: &mut String) {
    out.push_str("{\"id\":");
    json_escape(&b.id, out);
    out.push_str(",\"path\":");
    json_str_list(&b.path, out);
    out.push_str(",\"name\":");
    json_escape(&b.name, out);
    // lo/hi are u128: strings, so no JSON parser loses
    // precision above 2^53.
    out.push_str(&format!(
        ",\"lo\":\"{}\",\"hi\":\"{}\",\"count\":{}}}",
        b.lo, b.hi, b.count
    ));
}

fn json_bins(bins: &[BinCount], out: &mut String) {
    out.push('[');
    for (i, b) in bins.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_bin(b, out);
    }
    out.push(']');
}

fn json_str_list(items: &[String], out: &mut String) {
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_escape(item, out);
    }
    out.push(']');
}

fn json_combo_list(combos: &[Vec<String>], out: &mut String) {
    out.push('[');
    for (i, combo) in combos.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_str_list(combo, out);
    }
    out.push(']');
}

impl CoverReport {
    pub fn pct(&self) -> f64 {
        if self.total == 0 {
            100.0
        } else {
            self.hit as f64 * 100.0 / self.total as f64
        }
    }
    pub fn render(&self) -> String {
        let mut s = format!(
            "functional coverage: {}/{} bins ({:.1}%, weighted {:.1}%) over {} samples\n",
            self.hit,
            self.total,
            self.pct(),
            self.weighted_pct,
            self.samples
        );
        for (name, hit, total) in &self.points {
            s.push_str(&format!("  coverpoint {name}: {hit}/{total}\n"));
        }
        for (name, hit, total) in &self.crosses {
            s.push_str(&format!("  cross {name}: {hit}/{total}\n"));
        }
        if !self.enabled {
            s.push_str("  (collection disabled)\n");
        }
        s
    }

    /// Machine-readable export, schema `ratchet.coverage/1`:
    /// covergroup name/enabled/samples/illegal_hits, totals
    /// and percents, per-coverpoint bins (name, lo/hi as
    /// decimal strings, hit count incl. zeros, ignore and
    /// illegal bins), and per-cross combinations with hit
    /// counts. Hand-rolled: no new dependency.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\"schema\":\"ratchet.coverage/1\",\"id\":");
        json_escape(&self.id, &mut out);
        out.push_str(",\"path\":");
        json_str_list(&self.path, &mut out);
        out.push_str(",\"name\":");
        json_escape(&self.name, &mut out);
        out.push_str(&format!(
            ",\"enabled\":{},\"samples\":{},\"illegal_hits\":{},\"hit\":{},\"total\":{},\"pct\":{:.4},\"weighted_pct\":{:.4},\"coverpoints\":[",
            self.enabled,
            self.samples,
            self.illegal_hits,
            self.hit,
            self.total,
            self.pct(),
            self.weighted_pct
        ));
        for (i, p) in self.point_details.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"id\":");
            json_escape(&p.id, &mut out);
            out.push_str(",\"path\":");
            json_str_list(&p.path, &mut out);
            out.push_str(",\"name\":");
            json_escape(&p.name, &mut out);
            out.push_str(",\"leaf\":");
            json_escape(&p.leaf, &mut out);
            out.push_str(&format!(
                ",\"weight\":{},\"hit\":{},\"total\":{},\"bins\":",
                p.weight, p.hit, p.total
            ));
            json_bins(&p.bins, &mut out);
            out.push_str(",\"ignore_bins\":");
            json_bins(&p.ignore_bins, &mut out);
            out.push_str(",\"illegal_bins\":");
            json_bins(&p.illegal_bins, &mut out);
            out.push('}');
        }
        out.push_str("],\"crosses\":[");
        for (i, c) in self.cross_details.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"id\":");
            json_escape(&c.id, &mut out);
            out.push_str(",\"path\":");
            json_str_list(&c.path, &mut out);
            out.push_str(",\"name\":");
            json_escape(&c.name, &mut out);
            out.push_str(",\"points\":");
            json_str_list(&c.points, &mut out);
            out.push_str(&format!(
                ",\"weight\":{},\"hit\":{},\"total\":{},\"combos\":[",
                c.weight, c.hit, c.total
            ));
            for (j, combo) in c.combos.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str("{\"id\":");
                json_escape(&combo.id, &mut out);
                out.push_str(",\"path\":");
                json_str_list(&combo.path, &mut out);
                out.push_str(",\"bins\":");
                json_str_list(&combo.bins, &mut out);
                out.push_str(&format!(",\"count\":{}}}", combo.count));
            }
            out.push_str("],\"ignore_combos\":");
            json_combo_list(&c.ignore_combos, &mut out);
            out.push_str(",\"illegal_combos\":");
            json_combo_list(&c.illegal_combos, &mut out);
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}

fn xml_escape(s: &str, attr: bool, out: &mut String) {
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' if attr => out.push_str("&quot;"),
            '\'' if attr => out.push_str("&apos;"),
            // Control characters (incl. tab/newline/CR in
            // attributes, which XML would normalize away)
            // as character references, so names round-trip.
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("&#x{:X};", c as u32));
            }
            c => out.push(c),
        }
    }
}

fn xml_attr(s: &str) -> String {
    let mut out = String::new();
    xml_escape(s, true, &mut out);
    out
}

fn xml_text(s: &str) -> String {
    let mut out = String::new();
    xml_escape(s, false, &mut out);
    out
}

fn xml_user_attr(out: &mut String, indent: &str, key: &str, value: &str) {
    out.push_str(&format!(
        "{indent}<userAttr key=\"{key}\" type=\"str\">{}</userAttr>\n",
        xml_text(value)
    ));
}

impl CoverReport {
    /// UCIS 1.0 XML interchange export (Accellera Unified
    /// Coverage Interoperability Standard), functional
    /// coverage subset: one `instanceCoverages` holding one
    /// `covergroupCoverage` with a single `cgInstance`
    /// (type data, `per_instance="false"` — Ratchet has no
    /// design hierarchy or per-instance covergroups).
    /// Coverpoints carry every bin (`type="bins"` /
    /// `"ignore"` / `"illegal"`, `range from/to` exact
    /// decimal, `contents coverageCount` incl. zeros) with
    /// `auto_bin_max="0"` (all bins explicit, no consumer
    /// auto-binning); crosses carry `crossExpr` per point
    /// and one `crossBin` per regular combination (bin
    /// indices into each point's regular bins) plus
    /// ignore/illegal combinations (indices -1, count 0).
    /// Weights map to `options weight`; the sampled leaf
    /// rides the coverpoint `options comment`. Ratchet-only
    /// data with no UCIS home (stable hierarchical id,
    /// enabled, samples, illegal_hits) rides `userAttr`.
    /// Hand-rolled: no new dependency. Boundary: not
    /// validated against `ucis.xsd` (no schema or UCIS
    /// consumer on the build host); element/attribute
    /// shapes follow the UCIS 1.0 XML schema chapter.
    pub fn to_ucis_xml(&self) -> String {
        let mut out = String::new();
        out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
        out.push_str("<UCIS ucisVersion=\"1.0\" writtenBy=\"ratchet-formal\">\n");
        out.push_str("  <sourceFiles>\n");
        out.push_str("    <sourceFile id=\"1\" fileName=\"ratchet-formal\"/>\n");
        out.push_str("  </sourceFiles>\n");
        out.push_str("  <historyNodes>\n");
        out.push_str("    <historyNode id=\"1\" logicalName=\"ratchet\" kind=\"TEST\"/>\n");
        out.push_str("  </historyNodes>\n");
        out.push_str(&format!(
            "  <instanceCoverages name=\"{0}\" moduleName=\"{0}\" key=\"0\">\n",
            xml_attr(&self.name)
        ));
        out.push_str("    <covergroupCoverage weight=\"1\">\n");
        out.push_str(&format!(
            "      <cgInstance name=\"{}\" key=\"0\">\n",
            xml_attr(&self.name)
        ));
        out.push_str(
            "        <options weight=\"1\" goal=\"100\" at_least=\"1\" \
             per_instance=\"false\" merge_instances=\"true\" auto_bin_max=\"0\"/>\n",
        );
        out.push_str(&format!(
            "        <cgId cgName=\"{0}\" moduleName=\"{0}\">\n",
            xml_attr(&self.name)
        ));
        out.push_str("          <cginstSourceId file=\"1\" line=\"1\" inlineCount=\"1\"/>\n");
        out.push_str("          <cgSourceId file=\"1\" line=\"1\" inlineCount=\"1\"/>\n");
        out.push_str("        </cgId>\n");
        for (pi, point) in self.point_details.iter().enumerate() {
            out.push_str(&format!(
                "        <coverpoint name=\"{}\" key=\"{pi}\">\n",
                xml_attr(&point.name)
            ));
            out.push_str(&format!(
                "          <options weight=\"{}\" goal=\"100\" at_least=\"1\" \
                 auto_bin_max=\"0\" comment=\"{}\"/>\n",
                point.weight,
                xml_attr(&format!("leaf={}", point.leaf))
            ));
            let mut key = 0usize;
            for (bins, kind) in [
                (&point.bins, "bins"),
                (&point.ignore_bins, "ignore"),
                (&point.illegal_bins, "illegal"),
            ] {
                for bin in bins {
                    out.push_str(&format!(
                        "          <coverpointBin name=\"{}\" key=\"{key}\" \
                         type=\"{kind}\">\n",
                        xml_attr(&bin.name)
                    ));
                    key += 1;
                    out.push_str(&format!(
                        "            <range from=\"{}\" to=\"{}\">\n",
                        bin.lo, bin.hi
                    ));
                    out.push_str(&format!(
                        "              <contents coverageCount=\"{}\"/>\n",
                        bin.count
                    ));
                    out.push_str("            </range>\n");
                    xml_user_attr(&mut out, "            ", "ratchet_id", &bin.id);
                    out.push_str("          </coverpointBin>\n");
                }
            }
            out.push_str("        </coverpoint>\n");
        }
        for (ci, cross) in self.cross_details.iter().enumerate() {
            out.push_str(&format!(
                "        <cross name=\"{}\" key=\"{ci}\">\n",
                xml_attr(&cross.name)
            ));
            out.push_str(&format!(
                "          <options weight=\"{}\" goal=\"100\" at_least=\"1\"/>\n",
                cross.weight
            ));
            for point in &cross.points {
                out.push_str(&format!(
                    "          <crossExpr>{}</crossExpr>\n",
                    xml_text(point)
                ));
            }
            // Bin index of a combination component within
            // its coverpoint's regular bins (-1 when the
            // report does not resolve it, and for every
            // ignore/illegal combination).
            let bin_index = |point_name: &str, bin_name: &str| -> i64 {
                self.point_details
                    .iter()
                    .find(|p| p.name == point_name)
                    .and_then(|p| p.bins.iter().position(|b| b.name == bin_name))
                    .map(|i| i as i64)
                    .unwrap_or(-1)
            };
            let mut key = 0usize;
            let mut cross_bin =
                |out: &mut String, bins: &[String], kind: &str, count: u64, indices: bool| {
                    out.push_str(&format!(
                        "          <crossBin name=\"&lt;{}&gt;\" key=\"{key}\" \
                     type=\"{kind}\">\n",
                        xml_attr(&bins.join(","))
                    ));
                    key += 1;
                    for (point, bin) in cross.points.iter().zip(bins.iter()) {
                        let index = if indices { bin_index(point, bin) } else { -1 };
                        out.push_str(&format!("            <index>{index}</index>\n"));
                    }
                    out.push_str(&format!(
                        "            <contents coverageCount=\"{count}\"/>\n"
                    ));
                    out.push_str("          </crossBin>\n");
                };
            for combo in &cross.combos {
                cross_bin(&mut out, &combo.bins, "bins", combo.count, true);
            }
            for combo in &cross.ignore_combos {
                cross_bin(&mut out, combo, "ignore", 0, false);
            }
            for combo in &cross.illegal_combos {
                cross_bin(&mut out, combo, "illegal", 0, false);
            }
            out.push_str("        </cross>\n");
        }
        out.push_str("      </cgInstance>\n");
        xml_user_attr(&mut out, "      ", "ratchet_id", &self.id);
        xml_user_attr(
            &mut out,
            "      ",
            "ratchet_enabled",
            if self.enabled { "true" } else { "false" },
        );
        xml_user_attr(
            &mut out,
            "      ",
            "ratchet_samples",
            &self.samples.to_string(),
        );
        xml_user_attr(
            &mut out,
            "      ",
            "ratchet_illegal_hits",
            &self.illegal_hits.to_string(),
        );
        out.push_str("    </covergroupCoverage>\n");
        out.push_str("  </instanceCoverages>\n");
        out.push_str("</UCIS>\n");
        out
    }
}

/// One uncovered bin/combination as a directed-generation
/// target: a hard constraint over one tick's leaf expressions.
#[derive(Clone, Debug)]
pub struct CoverTarget {
    pub label: String,
    pub expr: Expr,
}

pub struct Covergroup {
    pub name: String,
    points: Vec<Coverpoint>,
    crosses: Vec<Cross>,
    point_hits: BTreeMap<String, BTreeMap<String, u64>>,
    cross_hits: BTreeMap<String, BTreeMap<Vec<String>, u64>>,
    pub samples: u64,
    pub illegal_hits: u64,
    /// Runtime collection switch (default on, preserving
    /// historical behavior). Off: `sample`/`sample_trace`
    /// return immediately — no leaf lookup, no classify, no
    /// counts, no illegal-bin check.
    enabled: bool,
}

impl Covergroup {
    pub fn new(name: &str) -> Covergroup {
        Covergroup {
            name: name.into(),
            points: Vec::new(),
            crosses: Vec::new(),
            point_hits: BTreeMap::new(),
            cross_hits: BTreeMap::new(),
            samples: 0,
            illegal_hits: 0,
            enabled: true,
        }
    }

    /// Whether coverage collection is currently on.
    pub fn enabled(&self) -> bool {
        self.enabled
    }

    /// Runtime on/off switch. Turning collection off does
    /// not clear counts already collected; turning it back
    /// on resumes counting from them.
    pub fn set_enabled(&mut self, enabled: bool) {
        self.enabled = enabled;
    }

    /// Builder form of `set_enabled`.
    pub fn with_enabled(mut self, enabled: bool) -> Covergroup {
        self.enabled = enabled;
        self
    }
    /// Declared coverpoints, in declaration order.
    /// Read-only access for formal closure discharge
    /// (crate::closure), which must enumerate exactly
    /// the bins sampling classifies.
    pub fn points(&self) -> &[Coverpoint] {
        &self.points
    }

    /// Declared crosses, in declaration order.
    pub fn crosses(&self) -> &[Cross] {
        &self.crosses
    }

    pub fn add_point(&mut self, p: Coverpoint) -> Res<()> {
        p.validate()?;
        if self.points.iter().any(|x| x.name == p.name) {
            return Err(CrgError::Refused(format!(
                "duplicate coverpoint `{}`",
                p.name
            )));
        }
        self.point_hits.insert(p.name.clone(), BTreeMap::new());
        self.points.push(p);
        Ok(())
    }
    pub fn add_cross(&mut self, c: Cross) -> Res<()> {
        if c.points.len() < 2 {
            return Err(CrgError::Refused(format!(
                "cross `{}` needs at least two coverpoints",
                c.name
            )));
        }
        for name in &c.points {
            if !self.points.iter().any(|p| &p.name == name) {
                return Err(CrgError::Refused(format!(
                    "cross `{}` names unknown coverpoint `{name}`",
                    c.name
                )));
            }
        }
        for combo in c.ignore_combos.iter().chain(c.illegal_combos.iter()) {
            if combo.len() != c.points.len() {
                return Err(CrgError::Refused(format!(
                    "cross `{}` combo {combo:?} arity != {} points",
                    c.name,
                    c.points.len()
                )));
            }
            for (point_name, bin_name) in c.points.iter().zip(combo.iter()) {
                let point = self.points.iter().find(|p| &p.name == point_name).unwrap();
                if !point.bins.iter().any(|b| &b.name == bin_name) {
                    return Err(CrgError::Refused(format!(
                        "cross `{}` combo names unknown bin `{point_name}.{bin_name}`",
                        c.name
                    )));
                }
            }
        }
        self.cross_hits.insert(c.name.clone(), BTreeMap::new());
        self.crosses.push(c);
        Ok(())
    }

    /// Census validation against a transition system: every
    /// coverpoint leaf must exist (inputs/outputs are exposed
    /// as leaves by `Campaign`).
    pub fn validate(&self, ts: &TransitionSystem) -> Res<()> {
        for p in &self.points {
            if !ts.leaves.contains_key(&p.leaf) {
                return Err(CrgError::Refused(format!(
                    "coverpoint `{}` leaf `{}` is not in the census of {} (leaves: {})",
                    p.name,
                    p.leaf,
                    ts.name,
                    ts.leaves.keys().cloned().collect::<Vec<_>>().join(", ")
                )));
            }
        }
        Ok(())
    }

    /// Sample one cycle's leaf row. Illegal bin/combination
    /// hits are named errors (and counted in `illegal_hits`).
    pub fn sample(&mut self, row: &BTreeMap<String, u128>) -> Res<()> {
        if !self.enabled {
            // Collection off: no sampling overhead or counts
            // (row is not even inspected).
            return Ok(());
        }
        self.samples += 1;
        let mut bin_of: BTreeMap<String, Option<String>> = BTreeMap::new();
        for p in &self.points {
            let v = row.get(&p.leaf).copied().ok_or_else(|| {
                CrgError::Refused(format!(
                    "coverpoint `{}` leaf `{}` missing from sample row",
                    p.name, p.leaf
                ))
            })?;
            match p.classify(v) {
                Ok(Some(bin)) => {
                    *self
                        .point_hits
                        .get_mut(&p.name)
                        .unwrap()
                        .entry(bin.name.clone())
                        .or_insert(0) += 1;
                    bin_of.insert(p.name.clone(), Some(bin.name.clone()));
                }
                Ok(None) => {
                    bin_of.insert(p.name.clone(), None);
                }
                Err(e) => {
                    self.illegal_hits += 1;
                    return Err(e);
                }
            }
        }
        for c in &self.crosses {
            let combo: Option<Vec<String>> = c
                .points
                .iter()
                .map(|name| bin_of.get(name).cloned().flatten())
                .collect();
            let Some(combo) = combo else { continue };
            if c.illegal_combos.contains(&combo) {
                self.illegal_hits += 1;
                return Err(CrgError::Illegal(format!(
                    "illegal cross combination hit: cross `{}` combo {combo:?}",
                    c.name
                )));
            }
            if c.ignore_combos.contains(&combo) {
                continue;
            }
            *self
                .cross_hits
                .get_mut(&c.name)
                .unwrap()
                .entry(combo)
                .or_insert(0) += 1;
        }
        Ok(())
    }

    pub fn sample_trace(&mut self, rows: &[BTreeMap<String, u128>]) -> Res<()> {
        for row in rows {
            self.sample(row)?;
        }
        Ok(())
    }

    fn cross_total(&self, c: &Cross) -> usize {
        let product: usize = c
            .points
            .iter()
            .map(|name| {
                self.points
                    .iter()
                    .find(|p| &p.name == name)
                    .unwrap()
                    .bins
                    .len()
            })
            .product();
        product - c.ignore_combos.len() - c.illegal_combos.len()
    }

    pub fn report(&self) -> CoverReport {
        let mut report = CoverReport {
            id: stable_id(&[&self.name]),
            path: vec![self.name.clone()],
            name: self.name.clone(),
            enabled: self.enabled,
            samples: self.samples,
            illegal_hits: self.illegal_hits,
            ..Default::default()
        };
        let mut weighted_sum = 0.0;
        let mut weight_total = 0.0;
        for p in &self.points {
            let hit = self.point_hits[&p.name].len();
            let total = p.bins.len();
            report.points.push((p.name.clone(), hit, total));
            let counts = &self.point_hits[&p.name];
            let detail = |bins: &[Bin]| -> Vec<BinCount> {
                bins.iter()
                    .map(|b| BinCount {
                        id: stable_id(&[&self.name, &p.name, &b.name]),
                        path: vec![self.name.clone(), p.name.clone(), b.name.clone()],
                        name: b.name.clone(),
                        lo: b.lo,
                        hi: b.hi,
                        count: counts.get(&b.name).copied().unwrap_or(0),
                    })
                    .collect()
            };
            report.point_details.push(CoverpointReport {
                id: stable_id(&[&self.name, &p.name]),
                path: vec![self.name.clone(), p.name.clone()],
                name: p.name.clone(),
                leaf: p.leaf.clone(),
                weight: p.weight,
                hit,
                total,
                bins: detail(&p.bins),
                ignore_bins: detail(&p.ignore_bins),
                illegal_bins: detail(&p.illegal_bins),
            });
            report.hit += hit;
            report.total += total;
            weighted_sum += p.weight as f64 * hit as f64 / total as f64;
            weight_total += p.weight as f64;
        }
        for c in &self.crosses {
            let hit = self.cross_hits[&c.name].len();
            let total = self.cross_total(c);
            report.crosses.push((c.name.clone(), hit, total));
            // Enumerate every regular combination in
            // declaration order, count 0 when never hit.
            let point_bins: Vec<Vec<&Bin>> = c
                .points
                .iter()
                .map(|name| {
                    self.points
                        .iter()
                        .find(|p| &p.name == name)
                        .unwrap()
                        .bins
                        .iter()
                        .collect()
                })
                .collect();
            let mut combos: Vec<Vec<String>> = vec![Vec::new()];
            for bins in &point_bins {
                let mut next = Vec::new();
                for prefix in &combos {
                    for bin in bins {
                        let mut combo = prefix.clone();
                        combo.push(bin.name.clone());
                        next.push(combo);
                    }
                }
                combos = next;
            }
            let combo_counts = combos
                .into_iter()
                .filter(|names| {
                    !c.ignore_combos.contains(names) && !c.illegal_combos.contains(names)
                })
                .map(|names| {
                    let mut path = vec![self.name.clone(), c.name.clone()];
                    path.extend(names.iter().cloned());
                    CrossComboCount {
                        id: stable_id(&path.iter().map(|x| x.as_str()).collect::<Vec<_>>()),
                        path,
                        count: self.cross_hits[&c.name].get(&names).copied().unwrap_or(0),
                        bins: names,
                    }
                })
                .collect();
            report.cross_details.push(CrossReport {
                id: stable_id(&[&self.name, &c.name]),
                path: vec![self.name.clone(), c.name.clone()],
                name: c.name.clone(),
                points: c.points.clone(),
                weight: c.weight,
                hit,
                total,
                combos: combo_counts,
                ignore_combos: c.ignore_combos.clone(),
                illegal_combos: c.illegal_combos.clone(),
            });
            report.hit += hit;
            report.total += total;
            if total > 0 {
                weighted_sum += c.weight as f64 * hit as f64 / total as f64;
                weight_total += c.weight as f64;
            }
        }
        report.weighted_pct = if weight_total > 0.0 {
            weighted_sum / weight_total * 100.0
        } else {
            100.0
        };
        report
    }

    /// JSON export of the current report
    /// (`CoverReport::to_json`, schema `ratchet.coverage/1`).
    pub fn export_json(&self) -> String {
        self.report().to_json()
    }

    /// Write the JSON export to `path` (created/truncated).
    pub fn export_json_to(&self, path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
        std::fs::write(path, self.export_json())
    }

    /// UCIS 1.0 XML interchange export of the current
    /// report (`CoverReport::to_ucis_xml`).
    pub fn export_ucis_xml(&self) -> String {
        self.report().to_ucis_xml()
    }

    /// Write the UCIS XML export to `path`
    /// (created/truncated).
    pub fn export_ucis_xml_to(&self, path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
        std::fs::write(path, self.export_ucis_xml())
    }

    fn bin_expr(&self, ts: &TransitionSystem, point: &Coverpoint, bin: &Bin) -> Expr {
        let leaf = ts.leaves[&point.leaf].clone();
        // Compare in the leaf's sort; Bool leaves are 0/1.
        let sort = leaf.sort();
        let lit = |v: u128| match sort {
            crate::smt::Sort::Bool => Expr::Bool(v != 0),
            crate::smt::Sort::Bv(w) => Expr::bv(v, w),
            crate::smt::Sort::Int => Expr::int(v as i128),
            crate::smt::Sort::Data(name) => {
                panic!("coverage bin over datatype sort `{name}` (named refusal; bins are scalar)")
            }
        };
        if bin.lo == bin.hi {
            Expr::eq(leaf, lit(bin.lo))
        } else {
            Expr::and(vec![
                Expr::uge(leaf.clone(), lit(bin.lo)),
                Expr::ule(leaf, lit(bin.hi)),
            ])
        }
    }

    /// Uncovered bins/combinations as directed targets, in
    /// declaration order (crosses after points). The caller
    /// tries targets until one is SAT from the current state;
    /// UNSAT targets are unreachable this cycle, not failures.
    pub fn uncovered_targets(&self, ts: &TransitionSystem) -> Res<Vec<CoverTarget>> {
        self.validate(ts)?;
        let mut out = Vec::new();
        for p in &self.points {
            for bin in &p.bins {
                if !self.point_hits[&p.name].contains_key(&bin.name) {
                    out.push(CoverTarget {
                        label: format!("{}.{}", p.name, bin.name),
                        expr: self.bin_expr(ts, p, bin),
                    });
                }
            }
        }
        for c in &self.crosses {
            // Enumerate combinations in declaration order.
            let point_bins: Vec<Vec<&Bin>> = c
                .points
                .iter()
                .map(|name| {
                    self.points
                        .iter()
                        .find(|p| &p.name == name)
                        .unwrap()
                        .bins
                        .iter()
                        .collect()
                })
                .collect();
            let mut combos: Vec<Vec<&Bin>> = vec![Vec::new()];
            for bins in &point_bins {
                let mut next = Vec::new();
                for prefix in &combos {
                    for bin in bins {
                        let mut combo = prefix.clone();
                        combo.push(bin);
                        next.push(combo);
                    }
                }
                combos = next;
            }
            for combo in combos {
                let names: Vec<String> = combo.iter().map(|b| b.name.clone()).collect();
                if c.ignore_combos.contains(&names)
                    || c.illegal_combos.contains(&names)
                    || self.cross_hits[&c.name].contains_key(&names)
                {
                    continue;
                }
                let exprs: Vec<Expr> = c
                    .points
                    .iter()
                    .zip(combo.iter())
                    .map(|(point_name, bin)| {
                        let point = self.points.iter().find(|p| &p.name == point_name).unwrap();
                        self.bin_expr(ts, point, bin)
                    })
                    .collect();
                out.push(CoverTarget {
                    label: format!("{}[{}]", c.name, names.join(",")),
                    expr: Expr::and(exprs),
                });
            }
        }
        Ok(out)
    }
}

// ---------- merge / consolidate run JSON ----------

/// Minimal JSON value for reading back `ratchet.coverage/1`
/// exports (hand-rolled, no new dependency). Only the
/// shapes the exporter emits need to round-trip; anything
/// else is a named refusal, never a silent partial merge.
#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn err(&self, what: &str) -> CrgError {
        CrgError::Refused(format!(
            "coverage JSON merge refused: {what} at byte {}",
            self.pos
        ))
    }
    fn ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> Res<u8> {
        self.ws();
        self.bytes
            .get(self.pos)
            .copied()
            .ok_or_else(|| self.err("unexpected end of input"))
    }
    fn expect(&mut self, b: u8) -> Res<()> {
        if self.peek()? == b {
            self.pos += 1;
            Ok(())
        } else {
            Err(self.err(&format!("expected `{}`", b as char)))
        }
    }
    fn literal(&mut self, lit: &str, value: Json) -> Res<Json> {
        if self.bytes[self.pos..].starts_with(lit.as_bytes()) {
            self.pos += lit.len();
            Ok(value)
        } else {
            Err(self.err("bad literal"))
        }
    }
    fn string(&mut self) -> Res<String> {
        self.expect(b'"')?;
        let mut out = String::new();
        loop {
            let b = *self
                .bytes
                .get(self.pos)
                .ok_or_else(|| self.err("unterminated string"))?;
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let e = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| self.err("unterminated escape"))?;
                    self.pos += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| self.err("short \\u escape"))?;
                            let text =
                                std::str::from_utf8(hex).map_err(|_| self.err("bad \\u escape"))?;
                            let mut code = u32::from_str_radix(text, 16)
                                .map_err(|_| self.err("bad \\u escape"))?;
                            self.pos += 4;
                            // Surrogate pair.
                            if (0xd800..0xdc00).contains(&code)
                                && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u".as_slice())
                            {
                                let hex2 = self
                                    .bytes
                                    .get(self.pos + 2..self.pos + 6)
                                    .ok_or_else(|| self.err("short surrogate"))?;
                                let lo = u32::from_str_radix(
                                    std::str::from_utf8(hex2)
                                        .map_err(|_| self.err("bad surrogate"))?,
                                    16,
                                )
                                .map_err(|_| self.err("bad surrogate"))?;
                                if (0xdc00..0xe000).contains(&lo) {
                                    code = 0x10000 + ((code - 0xd800) << 10) + (lo - 0xdc00);
                                    self.pos += 6;
                                }
                            }
                            out.push(
                                char::from_u32(code)
                                    .ok_or_else(|| self.err("bad \\u codepoint"))?,
                            );
                        }
                        _ => return Err(self.err("bad escape")),
                    }
                }
                _ => {
                    // Reassemble one UTF-8 char.
                    let start = self.pos - 1;
                    let mut end = self.pos;
                    while end < self.bytes.len() && (self.bytes[end] & 0xc0) == 0x80 {
                        end += 1;
                    }
                    let text = std::str::from_utf8(&self.bytes[start..end])
                        .map_err(|_| self.err("invalid UTF-8 in string"))?;
                    out.push_str(text);
                    self.pos = end;
                }
            }
        }
    }
    fn number(&mut self) -> Res<Json> {
        let start = self.pos;
        while self.pos < self.bytes.len()
            && matches!(
                self.bytes[self.pos],
                b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E'
            )
        {
            self.pos += 1;
        }
        let text = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.err("bad number"))?;
        text.parse::<f64>()
            .map(Json::Num)
            .map_err(|_| self.err("bad number"))
    }
    fn value(&mut self) -> Res<Json> {
        match self.peek()? {
            b'{' => {
                self.pos += 1;
                let mut obj = Vec::new();
                if self.peek()? == b'}' {
                    self.pos += 1;
                    return Ok(Json::Obj(obj));
                }
                loop {
                    let key = self.string()?;
                    self.expect(b':')?;
                    let val = self.value()?;
                    obj.push((key, val));
                    match self.peek()? {
                        b',' => self.pos += 1,
                        b'}' => {
                            self.pos += 1;
                            return Ok(Json::Obj(obj));
                        }
                        _ => return Err(self.err("expected `,` or `}`")),
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                if self.peek()? == b']' {
                    self.pos += 1;
                    return Ok(Json::Arr(arr));
                }
                loop {
                    arr.push(self.value()?);
                    match self.peek()? {
                        b',' => self.pos += 1,
                        b']' => {
                            self.pos += 1;
                            return Ok(Json::Arr(arr));
                        }
                        _ => return Err(self.err("expected `,` or `]`")),
                    }
                }
            }
            b'"' => Ok(Json::Str(self.string()?)),
            b't' => self.literal("true", Json::Bool(true)),
            b'f' => self.literal("false", Json::Bool(false)),
            b'n' => self.literal("null", Json::Null),
            _ => self.number(),
        }
    }
}

fn parse_json(text: &str) -> Res<Json> {
    let mut parser = JsonParser {
        bytes: text.as_bytes(),
        pos: 0,
    };
    let value = parser.value()?;
    parser.ws();
    if parser.pos != parser.bytes.len() {
        return Err(parser.err("trailing data after JSON value"));
    }
    Ok(value)
}

fn merge_refused(what: String) -> CrgError {
    CrgError::Refused(format!("coverage JSON merge refused: {what}"))
}

fn jfield<'a>(obj: &'a Json, key: &str) -> Res<&'a Json> {
    match obj {
        Json::Obj(fields) => fields
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
            .ok_or_else(|| merge_refused(format!("missing field `{key}`"))),
        _ => Err(merge_refused(format!("expected object for `{key}`"))),
    }
}

fn jstr(obj: &Json, key: &str) -> Res<String> {
    match jfield(obj, key)? {
        Json::Str(s) => Ok(s.clone()),
        _ => Err(merge_refused(format!("field `{key}` is not a string"))),
    }
}

fn jbool(obj: &Json, key: &str) -> Res<bool> {
    match jfield(obj, key)? {
        Json::Bool(b) => Ok(*b),
        _ => Err(merge_refused(format!("field `{key}` is not a bool"))),
    }
}

fn ju64(obj: &Json, key: &str) -> Res<u64> {
    match jfield(obj, key)? {
        Json::Num(n) if *n >= 0.0 && n.fract() == 0.0 && *n <= u64::MAX as f64 => Ok(*n as u64),
        _ => Err(merge_refused(format!(
            "field `{key}` is not a non-negative integer"
        ))),
    }
}

fn jarr<'a>(obj: &'a Json, key: &str) -> Res<&'a [Json]> {
    match jfield(obj, key)? {
        Json::Arr(items) => Ok(items),
        _ => Err(merge_refused(format!("field `{key}` is not an array"))),
    }
}

fn jstr_list(obj: &Json, key: &str) -> Res<Vec<String>> {
    jarr(obj, key)?
        .iter()
        .map(|item| match item {
            Json::Str(s) => Ok(s.clone()),
            _ => Err(merge_refused(format!("field `{key}` holds a non-string"))),
        })
        .collect()
}

fn jbin(obj: &Json) -> Res<BinCount> {
    let lo: u128 = jstr(obj, "lo")?
        .parse()
        .map_err(|_| merge_refused("bin `lo` is not a decimal u128".into()))?;
    let hi: u128 = jstr(obj, "hi")?
        .parse()
        .map_err(|_| merge_refused("bin `hi` is not a decimal u128".into()))?;
    Ok(BinCount {
        id: jstr(obj, "id")?,
        path: jstr_list(obj, "path")?,
        name: jstr(obj, "name")?,
        lo,
        hi,
        count: ju64(obj, "count")?,
    })
}

fn jbins(obj: &Json, key: &str) -> Res<Vec<BinCount>> {
    jarr(obj, key)?.iter().map(jbin).collect()
}

fn report_from_json(text: &str) -> Res<CoverReport> {
    let root = parse_json(text)?;
    let schema = jstr(&root, "schema")?;
    if schema != "ratchet.coverage/1" {
        return Err(merge_refused(format!(
            "schema `{schema}` is not `ratchet.coverage/1`"
        )));
    }
    let mut report = CoverReport {
        id: jstr(&root, "id")?,
        path: jstr_list(&root, "path")?,
        name: jstr(&root, "name")?,
        enabled: jbool(&root, "enabled")?,
        samples: ju64(&root, "samples")?,
        illegal_hits: ju64(&root, "illegal_hits")?,
        ..Default::default()
    };
    for p in jarr(&root, "coverpoints")? {
        report.point_details.push(CoverpointReport {
            id: jstr(p, "id")?,
            path: jstr_list(p, "path")?,
            name: jstr(p, "name")?,
            leaf: jstr(p, "leaf")?,
            weight: ju64(p, "weight")?,
            hit: ju64(p, "hit")? as usize,
            total: ju64(p, "total")? as usize,
            bins: jbins(p, "bins")?,
            ignore_bins: jbins(p, "ignore_bins")?,
            illegal_bins: jbins(p, "illegal_bins")?,
        });
    }
    for c in jarr(&root, "crosses")? {
        let mut combos = Vec::new();
        for combo in jarr(c, "combos")? {
            combos.push(CrossComboCount {
                id: jstr(combo, "id")?,
                path: jstr_list(combo, "path")?,
                bins: jstr_list(combo, "bins")?,
                count: ju64(combo, "count")?,
            });
        }
        let combo_lists = |key: &str| -> Res<Vec<Vec<String>>> {
            jarr(c, key)?
                .iter()
                .map(|item| match item {
                    Json::Arr(names) => names
                        .iter()
                        .map(|n| match n {
                            Json::Str(s) => Ok(s.clone()),
                            _ => Err(merge_refused(format!("`{key}` holds a non-string"))),
                        })
                        .collect(),
                    _ => Err(merge_refused(format!("`{key}` holds a non-array"))),
                })
                .collect()
        };
        report.cross_details.push(CrossReport {
            id: jstr(c, "id")?,
            path: jstr_list(c, "path")?,
            name: jstr(c, "name")?,
            points: jstr_list(c, "points")?,
            weight: ju64(c, "weight")?,
            hit: ju64(c, "hit")? as usize,
            total: ju64(c, "total")? as usize,
            combos,
            ignore_combos: combo_lists("ignore_combos")?,
            illegal_combos: combo_lists("illegal_combos")?,
        });
    }
    recompute_totals(&mut report);
    Ok(report)
}

/// Recompute hit/total/weighted fields from per-bin counts
/// (single source of truth after a merge).
fn recompute_totals(report: &mut CoverReport) {
    report.points.clear();
    report.crosses.clear();
    report.hit = 0;
    report.total = 0;
    let mut weighted_sum = 0.0;
    let mut weight_total = 0.0;
    for p in &mut report.point_details {
        p.hit = p.bins.iter().filter(|b| b.count > 0).count();
        p.total = p.bins.len();
        report.points.push((p.name.clone(), p.hit, p.total));
        report.hit += p.hit;
        report.total += p.total;
        if p.total > 0 {
            weighted_sum += p.weight as f64 * p.hit as f64 / p.total as f64;
            weight_total += p.weight as f64;
        }
    }
    for c in &mut report.cross_details {
        c.hit = c.combos.iter().filter(|b| b.count > 0).count();
        c.total = c.combos.len();
        report.crosses.push((c.name.clone(), c.hit, c.total));
        report.hit += c.hit;
        report.total += c.total;
        if c.total > 0 {
            weighted_sum += c.weight as f64 * c.hit as f64 / c.total as f64;
            weight_total += c.weight as f64;
        }
    }
    report.weighted_pct = if weight_total > 0.0 {
        weighted_sum / weight_total * 100.0
    } else {
        100.0
    };
}

fn same_bin_definition(a: &[BinCount], b: &[BinCount]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(x, y)| {
            x.id == y.id && x.path == y.path && x.name == y.name && x.lo == y.lo && x.hi == y.hi
        })
}

/// Consolidate coverage reports from multiple runs of the
/// same covergroup definition: samples/illegal_hits and
/// every per-bin/per-combination count sum, hit/total and
/// percents recompute from counts, `enabled` is true when
/// any input run had collection on. Definition mismatch
/// (group id, leaf, weight, bin/combo sets or bounds) is a
/// named refusal — never a silent partial merge.
pub fn merge_reports(reports: &[CoverReport]) -> Res<CoverReport> {
    let Some(first) = reports.first() else {
        return Err(merge_refused("no input reports".into()));
    };
    let mut merged = first.clone();
    for other in &reports[1..] {
        if other.id != merged.id || other.path != merged.path {
            return Err(merge_refused(format!(
                "covergroup id `{}` does not match `{}`",
                other.id, merged.id
            )));
        }
        merged.samples += other.samples;
        merged.illegal_hits += other.illegal_hits;
        merged.enabled |= other.enabled;
        if other.point_details.len() != merged.point_details.len()
            || other.cross_details.len() != merged.cross_details.len()
        {
            return Err(merge_refused(
                "coverpoint/cross count differs between runs".into(),
            ));
        }
        for (dst, src) in merged
            .point_details
            .iter_mut()
            .zip(other.point_details.iter())
        {
            if dst.id != src.id
                || dst.leaf != src.leaf
                || dst.weight != src.weight
                || !same_bin_definition(&dst.bins, &src.bins)
                || !same_bin_definition(&dst.ignore_bins, &src.ignore_bins)
                || !same_bin_definition(&dst.illegal_bins, &src.illegal_bins)
            {
                return Err(merge_refused(format!(
                    "coverpoint `{}` definition differs between runs",
                    dst.id
                )));
            }
            for (d, s) in dst.bins.iter_mut().zip(src.bins.iter()) {
                d.count += s.count;
            }
        }
        for (dst, src) in merged
            .cross_details
            .iter_mut()
            .zip(other.cross_details.iter())
        {
            if dst.id != src.id
                || dst.points != src.points
                || dst.weight != src.weight
                || dst.ignore_combos != src.ignore_combos
                || dst.illegal_combos != src.illegal_combos
                || dst.combos.len() != src.combos.len()
                || dst
                    .combos
                    .iter()
                    .zip(src.combos.iter())
                    .any(|(d, s)| d.id != s.id || d.path != s.path || d.bins != s.bins)
            {
                return Err(merge_refused(format!(
                    "cross `{}` definition differs between runs",
                    dst.id
                )));
            }
            for (d, s) in dst.combos.iter_mut().zip(src.combos.iter()) {
                d.count += s.count;
            }
        }
    }
    recompute_totals(&mut merged);
    Ok(merged)
}

/// Consolidate multiple run exports (`ratchet.coverage/1`
/// JSON texts) into one full test-run coverage JSON.
/// Order-independent for counts; see `merge_reports` for
/// the refusal rules.
pub fn merge_coverage_json(inputs: &[&str]) -> Res<String> {
    if inputs.is_empty() {
        return Err(merge_refused("no input JSON documents".into()));
    }
    let reports: Vec<CoverReport> = inputs
        .iter()
        .map(|text| report_from_json(text))
        .collect::<Res<Vec<_>>>()?;
    Ok(merge_reports(&reports)?.to_json())
}

/// Consolidate multiple run exports (`ratchet.coverage/1`
/// JSON texts) into one full test-run coverage report,
/// exported as UCIS 1.0 XML (`CoverReport::to_ucis_xml`).
/// Same refusal rules as `merge_coverage_json`.
pub fn merge_coverage_ucis_xml(inputs: &[&str]) -> Res<String> {
    if inputs.is_empty() {
        return Err(merge_refused("no input JSON documents".into()));
    }
    let reports: Vec<CoverReport> = inputs
        .iter()
        .map(|text| report_from_json(text))
        .collect::<Res<Vec<_>>>()?;
    Ok(merge_reports(&reports)?.to_ucis_xml())
}
