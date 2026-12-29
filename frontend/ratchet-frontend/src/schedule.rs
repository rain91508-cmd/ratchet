//! Frontend schedule elaboration (batch 5b/5c): build the
//! pure elaboration core's input (`ratchet_derive::elab`)
//! from model summaries + registration metadata and an
//! explicit instance/binding graph, then run the same
//! `elaborate` the typed `Sim` delegates to. The graph is
//! the construct-time wiring the arena/Sim emission will
//! consume (instances, caller bindings, externals, order
//! witnesses, seed); until construction emission lands it
//! is supplied as JSON:
//!
//! ```json
//! {
//!   "instances": [{"name": "stage", "comp": "IncrStage",
//!                  "vec_lens": {"field": 2},
//!                  "handles": {"child": "sink"}}],
//!   "bindings": [{"comp": "stage", "field": "send",
//!                 "elem": null, "target_comp": "sink",
//!                 "target_method": "recv", "index": null,
//!                 "declared": {"set_writes": ["req"],
//!                              "consume_writes": [],
//!                              "payload_writes": [],
//!                              "reads": []},
//!                 "contract": null}],
//!   "externals": [{"comp": "stage", "method": "recv_req",
//!                  "index": null, "declared": null}],
//!   "witnesses": [["stage", "up", "sink", "down"]],
//!   "seed": null
//! }
//! ```
//!
//! `comp` names a model component (specialized mangled
//! name for generic instantiations). Summaries are charged
//! (checked-helper calls resolved and folded in) exactly
//! as registration charges them.

use crate::model::{ActionKind, Model};
use ratchet_derive::elab::*;
use std::collections::BTreeMap;
use std::path::Path;

pub(crate) fn charged_summary(
    model: &Model,
    comp: &crate::model::ComponentDef,
    summary: &ratchet_derive::DerivedSummary,
) -> Result<ratchet_derive::DerivedSummary, String> {
    let mut s = summary.clone();
    for hc in &summary.helper_calls {
        let resolved =
            crate::codegen::resolve_helper_ops(model, &comp.module_path, &hc.descriptor, 0)?;
        let ops: Vec<String> = resolved.ops.into_iter().collect();
        s.charge_helper(&hc.field, hc.elem, &ops, resolved.push_count);
    }
    s.helper_calls.clear();
    Ok(s)
}

fn declared_of(v: &serde_json::Value) -> Option<ElabDeclared> {
    if v.is_null() {
        return None;
    }
    let list = |k: &str| -> Vec<String> {
        v[k].as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    };
    Some(ElabDeclared {
        set_writes: list("set_writes"),
        consume_writes: list("consume_writes"),
        payload_writes: list("payload_writes"),
        reads: list("reads"),
    })
}

fn contract_of(v: &serde_json::Value) -> Option<ratchet_derive::ContractRegistration> {
    if v.is_null() {
        return None;
    }
    Some(ratchet_derive::ContractRegistration {
        interface: v["interface"].as_str().unwrap_or_default().to_string(),
        method: v["method"].as_str().unwrap_or_default().to_string(),
        bound: v["bound"]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|p| {
                        let p = p.as_array()?;
                        Some((
                            p.first()?.as_str()?.to_string(),
                            p.get(1)?.as_str()?.to_string(),
                        ))
                    })
                    .collect()
            })
            .unwrap_or_default(),
    })
}

/// Build the elaboration input for `graph` over `model`.
pub fn elab_input(model: &Model, graph: &serde_json::Value) -> Result<ElabInput, String> {
    let instances = graph["instances"]
        .as_array()
        .ok_or("graph: instances array required")?;
    let mut inst_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut inst_comp: Vec<&crate::model::ComponentDef> = Vec::new();
    for (i, inst) in instances.iter().enumerate() {
        let name = inst["name"].as_str().ok_or("graph: instance name")?;
        let comp_name = inst["comp"].as_str().ok_or("graph: instance comp")?;
        let comp = model
            .components
            .get(comp_name)
            .ok_or_else(|| format!("graph: unknown component `{comp_name}`"))?;
        if comp.is_generic {
            return Err(format!(
                "graph: component `{comp_name}` is generic; name a specialized instantiation"
            ));
        }
        inst_index.insert(name.to_string(), i);
        inst_comp.push(comp);
    }
    let inst_of = |name: &str| -> Result<usize, String> {
        inst_index
            .get(name)
            .copied()
            .ok_or_else(|| format!("graph: unknown instance `{name}`"))
    };
    // Interface contracts by interface name.
    let contracts_by_iface: BTreeMap<String, Vec<ratchet_derive::ContractRegistration>> = model
        .interface_traits
        .iter()
        .filter_map(|tr| {
            ratchet_derive::derive_interface_contracts(tr)
                .ok()
                .map(|cs| (tr.ident.to_string(), cs))
        })
        .collect();
    // Binding lookup: (instance, field, elem) -> binding json.
    let bindings = graph["bindings"].as_array().cloned().unwrap_or_default();
    let binding_for = |inst: &str, field: &str, elem: Option<usize>| {
        bindings.iter().find(|b| {
            b["comp"].as_str() == Some(inst)
                && b["field"].as_str() == Some(field)
                && b["elem"].as_u64().map(|e| e as usize) == elem
        })
    };

    let mut input = ElabInput {
        sim_id: 1,
        seed: graph["seed"].as_u64(),
        ..Default::default()
    };
    for (i, inst) in instances.iter().enumerate() {
        let comp = inst_comp[i];
        let reg = comp
            .registration
            .as_ref()
            .ok_or_else(|| format!("{}: no registration metadata", comp.name))?;
        let vec_lens = &inst["vec_lens"];
        let mut fields: Vec<ElabField> = Vec::new();
        for rf in &reg.fields {
            let fdef = comp.fields.iter().find(|f| f.name == rf.name);
            let shape_len = match rf.shape.as_str() {
                "single" => 1,
                "array" => match fdef.map(|f| &f.ty) {
                    Some(crate::types::Ty::Array(_, len)) => len.const_val().unwrap_or(0),
                    _ => vec_lens[&rf.name].as_u64().unwrap_or(0) as usize,
                },
                _ => vec_lens[&rf.name]
                    .as_u64()
                    .map(|n| n as usize)
                    .unwrap_or_else(|| {
                        // Vec caller length from bound elements.
                        bindings
                            .iter()
                            .filter(|b| {
                                b["comp"].as_str() == inst["name"].as_str()
                                    && b["field"].as_str() == Some(rf.name.as_str())
                            })
                            .filter_map(|b| b["elem"].as_u64())
                            .map(|e| e as usize + 1)
                            .max()
                            .unwrap_or(0)
                    }),
            };
            let mut embedded = Vec::new();
            if let Some(target) = inst["handles"][&rf.name].as_str() {
                embedded.push(ElabEmbedded::Handle {
                    sim: 1,
                    comp: inst_of(target)?,
                });
            }
            fields.push(ElabField {
                name: rf.name.clone(),
                class: rf.class.clone(),
                vis: rf.vis.clone(),
                shape_len,
                single: rf.shape == "single",
                batch: rf.batch,
                handle: !rf.handle_types.is_empty() || !embedded.is_empty(),
                embedded,
            });
        }
        // Synthetic latency queue-state fields, appended as
        // registration appends them.
        for a in &comp.actions {
            if a.kind == ActionKind::Latency {
                let field = format!("__latency_{}", a.name);
                if !fields.iter().any(|f| f.name == field) {
                    fields.push(ElabField {
                        name: field,
                        class: "latency".to_string(),
                        vis: None,
                        shape_len: 1,
                        single: true,
                        batch: false,
                        handle: false,
                        embedded: Vec::new(),
                    });
                }
            }
        }
        // Declared interfaces: component-attr form plus
        // cl_impl-side `implements = ..` for this component.
        let mut impl_implements: Vec<String> = Vec::new();
        for imp in &model.cl_impls {
            let imp_comp = match &*imp.self_ty {
                syn::Type::Path(tp) => tp
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default(),
                _ => continue,
            };
            if imp_comp != reg.name {
                continue;
            }
            for a in &imp.attrs {
                if a.path()
                    .segments
                    .last()
                    .map(|s| s.ident == "cl_impl")
                    .unwrap_or(false)
                {
                    if let syn::Meta::List(l) = &a.meta {
                        let toks = l.tokens.to_string();
                        if let Some(rest) = toks.split("implements =").nth(1) {
                            impl_implements.push(rest.trim().to_string());
                        }
                    }
                }
            }
        }
        let mut interfaces = Vec::new();
        for t in reg.implements.iter().chain(impl_implements.iter()) {
            let head = t
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .find(|s| !s.is_empty())
                .unwrap_or("");
            if let Some(cs) = contracts_by_iface.get(head) {
                interfaces.extend(cs.iter().cloned());
            }
        }
        input.comps.push(ElabComp {
            name: reg.name.clone(),
            synth: reg.synth.clone(),
            fields,
            interfaces,
        });
        for a in &comp.actions {
            match a.kind {
                ActionKind::Once | ActionKind::Commit => {
                    input.actions.push(ElabAction {
                        comp: i,
                        name: a.name.clone(),
                        kind: if a.kind == ActionKind::Once {
                            "once".to_string()
                        } else {
                            "commit".to_string()
                        },
                        summary: charged_summary(model, comp, &a.summary)?,
                    });
                }
                ActionKind::Callee | ActionKind::Latency => {
                    input.methods.push(ElabMethod {
                        comp: i,
                        name: a.name.clone(),
                        summary: charged_summary(model, comp, &a.summary)?,
                        guard: charged_summary(model, comp, &a.guard_summary)?,
                        vis: a.callee_vis.clone(),
                        family: a.family,
                        latency: a.latency.clone(),
                    });
                }
                ActionKind::Probe => {}
            }
        }
        // Caller fields expanded per element, bound from
        // the graph (unbound stays unbound: elaboration
        // names it, as the typed runtime does).
        let inst_name = inst["name"].as_str().unwrap_or_default();
        for field in &reg.caller_fields {
            let rf = reg.fields.iter().find(|f| &f.name == field);
            let shape = rf.map(|f| f.shape.as_str()).unwrap_or("single");
            let len = input.comps[i]
                .fields
                .iter()
                .find(|f| &f.name == field)
                .map(|f| f.shape_len)
                .unwrap_or(1);
            let elems: Vec<Option<usize>> = if shape == "single" {
                vec![None]
            } else {
                (0..len).map(Some).collect()
            };
            for elem in elems {
                let b = binding_for(inst_name, field, elem);
                let target = match b {
                    Some(b) => Some(ElabTarget {
                        sim: 1,
                        comp: inst_of(
                            b["target_comp"]
                                .as_str()
                                .ok_or("graph: binding target_comp")?,
                        )?,
                        method: b["target_method"]
                            .as_str()
                            .ok_or("graph: binding target_method")?
                            .to_string(),
                        index: b["index"].as_u64().map(|n| n as usize),
                    }),
                    None => None,
                };
                input.caller_fields.push(ElabCallerField {
                    comp: i,
                    name: field.clone(),
                    elem,
                    target,
                    declared: b.and_then(|b| declared_of(&b["declared"])),
                    contract: b.and_then(|b| contract_of(&b["contract"])),
                });
            }
        }
    }
    for ext in graph["externals"].as_array().cloned().unwrap_or_default() {
        input.externals.push(ElabTarget {
            sim: 1,
            comp: inst_of(ext["comp"].as_str().ok_or("graph: external comp")?)?,
            method: ext["method"]
                .as_str()
                .ok_or("graph: external method")?
                .to_string(),
            index: ext["index"].as_u64().map(|n| n as usize),
        });
        input.external_declared.push(declared_of(&ext["declared"]));
    }
    for w in graph["witnesses"].as_array().cloned().unwrap_or_default() {
        let w = w
            .as_array()
            .ok_or("graph: witness must be [comp, name, comp, name]")?;
        let get = |i: usize| w.get(i).and_then(|v| v.as_str()).unwrap_or_default();
        input.witnesses.push((
            inst_of(get(0))?,
            get(1).to_string(),
            inst_of(get(2))?,
            get(3).to_string(),
        ));
    }
    Ok(input)
}

/// `schedule[-tree|-tb] <model> <graph.json>`: elaborate
/// the graph over the model and print the schedule listing
/// (numbered, as `Sim::schedule_listing`), or the
/// elaboration error.
pub fn schedule_listing(
    paths: &[&Path],
    tree: bool,
    tb: bool,
    graph_path: &Path,
) -> Result<String, String> {
    let cache_dir = std::env::temp_dir().join("ratchet-frontend-wasm-cache");
    let _ = std::fs::create_dir_all(&cache_dir);
    let model = crate::model::parse_model_cached(paths, tree, tb, &cache_dir)?;
    let model = if model.body_lookup_failed {
        crate::model::parse_model_full_cached(paths, tree, tb, &cache_dir)?
    } else {
        model
    };
    let graph_text = std::fs::read_to_string(graph_path)
        .map_err(|e| format!("read {}: {e}", graph_path.display()))?;
    let graph: serde_json::Value =
        serde_json::from_str(&graph_text).map_err(|e| format!("graph json: {e}"))?;
    let input = elab_input(&model, &graph)?;
    let out = ratchet_derive::elab::elaborate(&input)?;
    Ok(out
        .node_names
        .iter()
        .enumerate()
        .map(|(i, n)| format!("{}. {}", i + 1, n))
        .collect::<Vec<_>>()
        .join("\n"))
}

fn slot_of(v: &serde_json::Value) -> ratchet_derive::SummarySlotRef {
    let elem = match &v["elem"] {
        serde_json::Value::String(s) if s == "family" => ratchet_derive::SummaryElem::Family,
        serde_json::Value::Object(o) => {
            ratchet_derive::SummaryElem::Index(o["index"].as_u64().unwrap_or(0) as usize)
        }
        _ => ratchet_derive::SummaryElem::Whole,
    };
    ratchet_derive::SummarySlotRef {
        field: v["field"].as_str().unwrap_or_default().to_string(),
        elem,
    }
}

fn slots_of(v: &serde_json::Value, key: &str) -> Vec<ratchet_derive::SummarySlotRef> {
    v[key]
        .as_array()
        .map(|a| a.iter().map(slot_of).collect())
        .unwrap_or_default()
}

fn summary_of(v: &serde_json::Value) -> ratchet_derive::DerivedSummary {
    let strings = |key: &str| -> Vec<String> {
        v[key]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    };
    let mut s = ratchet_derive::DerivedSummary {
        valid_tests: slots_of(v, "valid_tests"),
        peeks: slots_of(v, "peeks"),
        consumed_tests: slots_of(v, "consumed_tests"),
        control_tests: slots_of(v, "control_tests"),
        batch_pushes: slots_of(v, "batch_pushes"),
        set_writes: slots_of(v, "set_writes"),
        consume_writes: slots_of(v, "consume_writes"),
        payload_writes: slots_of(v, "payload_writes"),
        takes: slots_of(v, "takes"),
        gets: slots_of(v, "gets"),
        field_reads: strings("field_reads"),
        const_reads: strings("const_reads"),
        field_writes: strings("field_writes"),
        helper_mut: strings("helper_mut"),
        helper_ref: strings("helper_ref"),
        helper_mut_fields: slots_of(v, "helper_mut_fields"),
        helper_writes: slots_of(v, "helper_writes"),
        consume_before_set: slots_of(v, "consume_before_set"),
        ghost_updates: strings("ghost_updates"),
        probe_updates: strings("probe_updates"),
        ..Default::default()
    };
    if let Some(calls) = v["calls"].as_array() {
        for c in calls {
            let elem = match &c["elem"] {
                serde_json::Value::String(s) if s == "family" => {
                    ratchet_derive::SummaryElem::Family
                }
                serde_json::Value::Object(o) => {
                    ratchet_derive::SummaryElem::Index(o["index"].as_u64().unwrap_or(0) as usize)
                }
                _ => ratchet_derive::SummaryElem::Whole,
            };
            s.calls.push(ratchet_derive::SummaryCallSite {
                caller_field: c["caller_field"].as_str().unwrap_or_default().to_string(),
                elem,
                form: c["form"].as_str().unwrap_or_default().to_string(),
            });
        }
    }
    s
}

fn target_of(v: &serde_json::Value) -> Option<ElabTarget> {
    if v.is_null() {
        return None;
    }
    Some(ElabTarget {
        sim: v["sim"].as_u64().unwrap_or(0),
        comp: v["comp"].as_u64().unwrap_or(0) as usize,
        method: v["method"].as_str().unwrap_or_default().to_string(),
        index: v["index"].as_u64().map(|n| n as usize),
    })
}

/// Parse a serialized `ElabInput` (the JSON form a typed
/// `Sim` dump produces; summaries in sidecar format).
pub fn elab_input_json(v: &serde_json::Value) -> Result<ElabInput, String> {
    let mut input = ElabInput {
        sim_id: v["sim_id"].as_u64().unwrap_or(1),
        seed: v["seed"].as_u64(),
        ..Default::default()
    };
    for c in v["comps"].as_array().cloned().unwrap_or_default() {
        let mut fields = Vec::new();
        for f in c["fields"].as_array().cloned().unwrap_or_default() {
            let embedded = f["embedded"]
                .as_array()
                .map(|a| {
                    a.iter()
                        .filter_map(|e| {
                            if let Some(name) = e["component"].as_str() {
                                Some(ElabEmbedded::Component(name.to_string()))
                            } else if e["handle"].is_object() {
                                Some(ElabEmbedded::Handle {
                                    sim: e["handle"]["sim"].as_u64().unwrap_or(0),
                                    comp: e["handle"]["comp"].as_u64().unwrap_or(0) as usize,
                                })
                            } else {
                                None
                            }
                        })
                        .collect()
                })
                .unwrap_or_default();
            fields.push(ElabField {
                name: f["name"].as_str().unwrap_or_default().to_string(),
                class: f["class"].as_str().unwrap_or_default().to_string(),
                vis: f["vis"].as_str().map(|s| s.to_string()),
                shape_len: f["shape_len"].as_u64().unwrap_or(1) as usize,
                single: f["single"].as_bool().unwrap_or(true),
                batch: f["batch"].as_bool().unwrap_or(false),
                handle: f["handle"].as_bool().unwrap_or(false),
                embedded,
            });
        }
        input.comps.push(ElabComp {
            name: c["name"].as_str().unwrap_or_default().to_string(),
            synth: c["synth"].as_str().unwrap_or("none").to_string(),
            fields,
            interfaces: c["interfaces"]
                .as_array()
                .map(|a| a.iter().filter_map(|i| contract_of(i)).collect())
                .unwrap_or_default(),
        });
    }
    for a in v["actions"].as_array().cloned().unwrap_or_default() {
        input.actions.push(ElabAction {
            comp: a["comp"].as_u64().unwrap_or(0) as usize,
            name: a["name"].as_str().unwrap_or_default().to_string(),
            kind: a["kind"].as_str().unwrap_or_default().to_string(),
            summary: summary_of(&a["summary"]),
        });
    }
    for m in v["methods"].as_array().cloned().unwrap_or_default() {
        input.methods.push(ElabMethod {
            comp: m["comp"].as_u64().unwrap_or(0) as usize,
            name: m["name"].as_str().unwrap_or_default().to_string(),
            summary: summary_of(&m["summary"]),
            guard: summary_of(&m["guard"]),
            vis: m["vis"].as_str().map(|s| s.to_string()),
            family: m["family"].as_bool().unwrap_or(false),
            latency: if m["latency"].is_null() {
                None
            } else {
                Some((
                    m["latency"][0].as_u64().unwrap_or(0) as u32,
                    m["latency"][1].as_str().unwrap_or_default().to_string(),
                ))
            },
        });
    }
    for cf in v["caller_fields"].as_array().cloned().unwrap_or_default() {
        input.caller_fields.push(ElabCallerField {
            comp: cf["comp"].as_u64().unwrap_or(0) as usize,
            name: cf["name"].as_str().unwrap_or_default().to_string(),
            elem: cf["elem"].as_u64().map(|n| n as usize),
            target: target_of(&cf["target"]),
            declared: declared_of(&cf["declared"]),
            contract: contract_of(&cf["contract"]),
        });
    }
    for (i, e) in v["externals"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        if let Some(t) = target_of(e) {
            input.externals.push(t);
        }
        input
            .external_declared
            .push(declared_of(&v["external_declared"][i]));
    }
    for w in v["witnesses"].as_array().cloned().unwrap_or_default() {
        input.witnesses.push((
            w[0].as_u64().unwrap_or(0) as usize,
            w[1].as_str().unwrap_or_default().to_string(),
            w[2].as_u64().unwrap_or(0) as usize,
            w[3].as_str().unwrap_or_default().to_string(),
        ));
    }
    Ok(input)
}

/// `elaborate-json <input.json>`: elaborate a serialized
/// input and print the numbered listing or the error.
pub fn elaborate_json(path: &Path) -> Result<String, String> {
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let v: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("input json: {e}"))?;
    let input = elab_input_json(&v)?;
    let out = ratchet_derive::elab::elaborate(&input)?;
    Ok(out
        .node_names
        .iter()
        .enumerate()
        .map(|(i, n)| format!("{}. {}", i + 1, n))
        .collect::<Vec<_>>()
        .join("\n"))
}
