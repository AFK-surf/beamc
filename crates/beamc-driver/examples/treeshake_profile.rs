//! Attribute conservative module reachability to imports, atom names, literals and attributes.
use beamc_core::beam::etf::{decode_etf, EtfNode};
use beamc_driver::decode_beam;
use beamc_driver::treeshake::{tree_shake_beams, TreeShakeConfig};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Edges = BTreeMap<String, BTreeSet<&'static str>>;
type Graph = BTreeMap<String, Edges>;

fn walk(graph: &Graph, roots: &[String], imports_only: bool) -> BTreeMap<String, (String, String)> {
    let mut queue = VecDeque::from(roots.to_vec());
    let mut seen = BTreeMap::new();
    for root in roots {
        seen.insert(root.clone(), (String::new(), "root".to_owned()));
    }
    while let Some(from) = queue.pop_front() {
        for (to, reasons) in &graph[&from] {
            if (!imports_only || reasons.contains("import")) && !seen.contains_key(to) {
                seen.insert(
                    to.clone(),
                    (
                        from.clone(),
                        reasons.iter().copied().collect::<Vec<_>>().join("+"),
                    ),
                );
                queue.push_back(to.clone());
            }
        }
    }
    seen
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let entry_spec = args
        .next()
        .ok_or("usage: treeshake_profile ENTRY[:FUN/ARITY] BEAMS...")?;
    let (entry, entry_mfa) = if let Some((m, fa)) = entry_spec.split_once(':') {
        let (f, a) = fa
            .split_once('/')
            .ok_or("expected ENTRY:FUN/ARITY when ':' is used")?;
        let arity: u32 = a.parse()?;
        (m.to_owned(), Some((m.to_owned(), f.to_owned(), arity)))
    } else {
        (entry_spec, None)
    };
    let bytes = args.map(std::fs::read).collect::<Result<Vec<_>, _>>()?;
    let raw = bytes.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let modules = raw
        .iter()
        .map(|b| decode_beam(b).map_err(|e| e.message))
        .collect::<Result<Vec<_>, _>>()?;
    let names: BTreeSet<_> = modules.iter().map(|m| m.name.clone()).collect();
    if !names.contains(&entry) || names.len() != modules.len() {
        return Err("expected unique module names and a present entry module".into());
    }
    let mut graph = Graph::new();
    for m in &modules {
        let edges = graph.entry(m.name.clone()).or_default();
        let mut record = |name: &str, reason| {
            if name != m.name && names.contains(name) {
                edges.entry(name.to_owned()).or_default().insert(reason);
            }
        };
        for a in &m.atoms {
            record(a, "atom");
        }
        for i in &m.imports {
            record(&m.atoms[i.mod_atom as usize], "import");
        }
        for (chunk, reason) in m
            .literals
            .iter()
            .map(|b| (b, "literal"))
            .chain([(&m.attr_chunk, "attribute")])
        {
            if let Ok(term) = decode_etf(chunk) {
                for node in term.nodes {
                    if let EtfNode::Atom(a) = node {
                        record(&a, reason);
                    }
                }
            }
        }
    }
    // Derive implicit root seeds by asking the production shaker about each module in isolation.
    let hooks = TreeShakeConfig {
        include_runtime_hooks: true,
        ..TreeShakeConfig::default()
    };
    let mut roots = vec![entry.clone()];
    for (b, m) in raw.iter().zip(&modules) {
        let report = tree_shake_beams(&[*b], &hooks).map_err(|e| e.message)?;
        if report.kept_modules == 1 && m.name != entry {
            roots.push(m.name.clone());
        }
    }
    let config = if let Some(mfa) = entry_mfa {
        TreeShakeConfig {
            entry_mfas: vec![mfa],
            ..hooks
        }
    } else {
        TreeShakeConfig {
            roots: vec![entry.clone()],
            ..hooks
        }
    };
    let production = tree_shake_beams(&raw, &config).map_err(|e| e.message)?;
    let conservative = walk(&graph, &roots, false);
    let imports = walk(&graph, &roots, true);
    let entry_only = walk(&graph, &[entry], false);
    let kept_prod: BTreeSet<&str> = production
        .kept_indices
        .iter()
        .map(|&i| modules[i].name.as_str())
        .collect();
    println!(
        "inputs={} production={} conservative={} entry_only={} imports_only={} roots={}",
        modules.len(),
        kept_prod.len(),
        conservative.len(),
        entry_only.len(),
        imports.len(),
        roots.join(",")
    );
    println!(
        "module\tproduction_kept\timports_reachable\tentry_reachable\tparent\treasons\tentry_parent\tentry_reasons"
    );
    for (name, (parent, reasons)) in conservative {
        let (entry_parent, entry_reasons) = entry_only
            .get(&name)
            .map_or(("", ""), |(p, r)| (p.as_str(), r.as_str()));
        println!(
            "{name}\t{}\t{}\t{}\t{parent}\t{reasons}\t{entry_parent}\t{entry_reasons}",
            kept_prod.contains(name.as_str()),
            imports.contains_key(&name),
            entry_only.contains_key(&name)
        );
    }
    Ok(())
}
