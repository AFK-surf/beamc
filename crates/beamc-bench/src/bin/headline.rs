//! `headline`: the per-function census of the certified build's stage checkers
//! (`beamc_bench::headline`), over one program, for `scripts/headline/run.sh`.
//!
//! usage: headline <file.beam>...
//!   prints one JSON object (the census; see `scripts/headline/combine.py` for the report) and,
//!   with `FNS=path`, writes one TSV row per function: name, index, module, module_info, then
//!   one verdict column per stage (`accept` or `reject:<class>`), then every rejection class of
//!   the function (`Census::classes`, `;`-separated; `-` when none).
//! Exit 0 when the census ran; 1 when a module does not read or the program does not get through
//! the front end (decode, lift, IR check): then nothing is measured and nothing is printed.

use beamc_bench::headline::{census, Verdict};
use beamc_core::Target;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Instant;

fn esc(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o
}

fn fail(msg: String) -> ! {
    eprintln!("headline: {msg}");
    std::process::exit(1);
}

fn main() {
    let t0 = Instant::now();
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() {
        fail("no .beam files given".into());
    }
    let target = Target::LinuxX86_64;
    let raw: Vec<Vec<u8>> = files
        .iter()
        .map(|p| std::fs::read(p).unwrap_or_else(|e| fail(format!("read {p}: {e}"))))
        .collect();
    let raws: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let c = census(&raws, target, |beam, ssa| {
        beamc_oracle::analyze_program_for(beam, ssa, target)
    })
    .unwrap_or_else(|e| {
        fail(format!(
            "front end rejects the program ({}): {}",
            e.stage, e.message
        ))
    });
    let n = c.names.len();

    let mut j = String::new();
    let _ = write!(
        j,
        "{{\"target\":\"linux-x86_64\",\"modules_input\":{},\"functions\":{},",
        files.len(),
        n
    );
    let _ = write!(j, "\"stages\":[");
    for (si, st) in c.stages.iter().enumerate() {
        if si > 0 {
            j.push(',');
        }
        let _ = write!(
            j,
            "{{\"stage\":\"{}\",\"per_function\":{}}}",
            st.name, st.per_function
        );
    }
    let s = c.seconds;
    let _ = write!(
        j,
        "],\"seconds\":{{\"front\":{:.1},\"lower_rt\":{:.1},\"selection\":{:.1},\"encode_verify\":{:.1},\"total\":{:.1}}},",
        s.front,
        s.lower_rt,
        s.selection,
        s.encode_verify,
        t0.elapsed().as_secs_f64()
    );
    // Program-level messages (a stage that decides the whole program).
    let mut prog: BTreeMap<&str, String> = BTreeMap::new();
    for st in &c.stages {
        if !st.per_function {
            if let Some(Verdict::Reject(r)) = st.verdicts.first() {
                prog.insert(st.name, r.clone());
            }
        }
    }
    let _ = write!(
        j,
        "\"program_rejections\":{{{}}}}}",
        prog.iter()
            .map(|(k, v)| format!("\"{}\":\"{}\"", k, esc(v)))
            .collect::<Vec<_>>()
            .join(",")
    );
    if let Ok(p) = std::env::var("FNS") {
        let mut o = String::new();
        for i in 0..n {
            let _ = write!(
                o,
                "{}\t{}\t{}\t{}",
                c.names[i], i, c.modules[i], c.module_info[i] as u8
            );
            for st in &c.stages {
                match &st.verdicts[i] {
                    Verdict::Accept => o.push_str("\taccept"),
                    Verdict::Reject(r) => {
                        let _ = write!(o, "\treject:{}", r.replace('\t', " "));
                    }
                }
            }
            if c.classes[i].is_empty() {
                o.push_str("\t-");
            } else {
                let _ = write!(o, "\t{}", c.classes[i].join(";").replace('\t', " "));
            }
            o.push('\n');
        }
        std::fs::write(&p, o).unwrap_or_else(|e| fail(format!("write {p}: {e}")));
    }
    println!("{j}");
}
