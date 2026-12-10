//! `ssa-hops`: run modules through the production stages of `compile_program` (decode, lift,
//! the optimizer stages, `lower_rt`, selection) outside the kernel, report each hop, and
//! serialize the SSA programs the top theorem's domain predicates take (`st.core`,
//! `st.optimized` and `loweredProgram st.optimized st.low`) as JSON in the shape of Lean's
//! derived `FromJson` for the extracted types (`proofs/BeamcProofs/DiffFuzz/SsaJson.lean`).
//!
//! Input lines: `<id> <path>`. Output lines:
//! * `HOP <id> <hop> ok|err <detail>`;
//! * `SSA <id> <core|optimized|lowered> <json>`.

use beamc_core::beam::{self, BeamProgram};
use beamc_core::ssa::{verify, SsaProgram};
use beamc_core::witness::ProgramWitness;
use beamc_core::{lower_rt, mach, module_reflection, opt, ssa, Target};
use std::fs;
use std::io::{self, BufRead, Write};

/// Rust structs whose Lean translation is a structure (an object in JSON). Every other
/// `Name { .. }` is an enum variant with named fields, which Aeneas translates to a
/// constructor with anonymous arguments (an array).
const STRUCTS: &[&str] = &[
    "SsaProgram",
    "SsaFunction",
    "SsaBlock",
    "SwitchCase",
    "RecordRef",
    "BsSegment",
    "SsaRecordDef",
];

/// Rust newtypes translated as their field (`def ssa.ValId := Std.U32`).
const NEWTYPES: &[&str] = &["ValId", "BlockId", "FuncId"];

struct P<'a> {
    s: &'a [u8],
    i: usize,
}

impl P<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && (self.s[self.i] == b' ' || self.s[self.i] == b'\n') {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> u8 {
        self.ws();
        if self.i < self.s.len() {
            self.s[self.i]
        } else {
            0
        }
    }
    fn eat(&mut self, c: u8) {
        assert_eq!(self.peek(), c, "at {}: {}", self.i, String::from_utf8_lossy(&self.s[self.i..]));
        self.i += 1;
    }
    fn ident(&mut self) -> String {
        self.ws();
        let st = self.i;
        while self.i < self.s.len() && (self.s[self.i].is_ascii_alphanumeric() || self.s[self.i] == b'_') {
            self.i += 1;
        }
        String::from_utf8(self.s[st..self.i].to_vec()).unwrap()
    }
    /// Comma-separated values up to `close`.
    fn seq(&mut self, close: u8) -> Vec<String> {
        let mut out = Vec::new();
        while self.peek() != close {
            out.push(self.value());
            if self.peek() == b',' {
                self.i += 1;
            }
        }
        self.i += 1;
        out
    }
    fn string(&mut self) -> String {
        self.eat(b'"');
        let mut out = String::from("\"");
        loop {
            let c = self.s[self.i];
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let e = self.s[self.i];
                    self.i += 1;
                    match e {
                        b'u' => {
                            self.eat(b'{');
                            let st = self.i;
                            while self.s[self.i] != b'}' {
                                self.i += 1;
                            }
                            let cp = u32::from_str_radix(std::str::from_utf8(&self.s[st..self.i]).unwrap(), 16).unwrap();
                            self.i += 1;
                            out.push_str(&format!("\\u{:04x}", cp));
                        }
                        b'0' => out.push_str("\\u0000"),
                        b'\'' => out.push('\''),
                        _ => {
                            out.push('\\');
                            out.push(e as char);
                        }
                    }
                }
                _ => {
                    // Raw UTF-8 bytes pass through.
                    let st = self.i - 1;
                    let len = match c {
                        0..=0x7f => 1,
                        0xc0..=0xdf => 2,
                        0xe0..=0xef => 3,
                        _ => 4,
                    };
                    self.i = st + len;
                    out.push_str(std::str::from_utf8(&self.s[st..st + len]).unwrap());
                }
            }
        }
        out.push('"');
        out
    }
    fn value(&mut self) -> String {
        match self.peek() {
            b'[' => {
                self.i += 1;
                format!("[{}]", self.seq(b']').join(","))
            }
            b'(' => {
                self.i += 1;
                tuple(self.seq(b')'))
            }
            b'"' => self.string(),
            c if c == b'-' || c.is_ascii_digit() => {
                let st = self.i;
                self.i += 1;
                while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                String::from_utf8(self.s[st..self.i].to_vec()).unwrap()
            }
            _ => {
                let name = self.ident();
                match self.peek() {
                    b'{' => {
                        self.i += 1;
                        let mut fields = Vec::new();
                        while self.peek() != b'}' {
                            let f = self.ident();
                            self.eat(b':');
                            fields.push((f, self.value()));
                            if self.peek() == b',' {
                                self.i += 1;
                            }
                        }
                        self.i += 1;
                        if STRUCTS.contains(&name.as_str()) {
                            let body: Vec<String> = fields.iter().map(|(f, v)| format!("\"{f}\":{v}")).collect();
                            format!("{{{}}}", body.join(","))
                        } else {
                            variant(&name, fields.into_iter().map(|(_, v)| v).collect())
                        }
                    }
                    b'(' => {
                        self.i += 1;
                        let args = self.seq(b')');
                        if name == "Some" || NEWTYPES.contains(&name.as_str()) {
                            assert_eq!(args.len(), 1);
                            args.into_iter().next().unwrap()
                        } else {
                            variant(&name, args)
                        }
                    }
                    _ => match name.as_str() {
                        "None" => "null".into(),
                        "true" | "false" => name,
                        _ => format!("\"{name}\""),
                    },
                }
            }
        }
    }
}

/// Lean's derived `FromJson` for a constructor with anonymous arguments: `{"C": x}` for one
/// argument, `{"C": [x, y, ..]}` for more.
fn variant(name: &str, args: Vec<String>) -> String {
    if args.len() == 1 {
        format!("{{\"{name}\":{}}}", args[0])
    } else {
        format!("{{\"{name}\":[{}]}}", args.join(","))
    }
}

/// Lean's `α × β × γ` is `α × (β × γ)`: a pair whose second component is a pair.
fn tuple(xs: Vec<String>) -> String {
    match xs.len() {
        0 => "[]".into(),
        1 => xs.into_iter().next().unwrap(),
        2 => format!("[{},{}]", xs[0], xs[1]),
        _ => {
            let mut it = xs.into_iter();
            let h = it.next().unwrap();
            format!("[{},{}]", h, tuple(it.collect()))
        }
    }
}

/// The JSON of an SSA program, from its `Debug` form.
pub fn ssa_json(p: &SsaProgram) -> String {
    let s = format!("{:?}", p);
    let mut parser = P { s: s.as_bytes(), i: 0 };
    let out = parser.value();
    assert_eq!(parser.peek(), 0, "trailing input");
    out
}

fn hop(out: &mut impl Write, id: &str, name: &str, r: Result<String, String>) -> bool {
    match r {
        Ok(d) => writeln!(out, "HOP {id} {name} ok {d}").unwrap(),
        Err(e) => writeln!(out, "HOP {id} {name} err {e}").unwrap(),
    }
    true
}

fn err(e: beamc_core::CompileError) -> String {
    format!("{}:{}", e.stage, e.message)
}

fn same(a: &SsaProgram, b: &SsaProgram) -> String {
    if format!("{a:?}") == format!("{b:?}") {
        "identity".into()
    } else {
        "changed".into()
    }
}

fn run_one(out: &mut impl Write, id: &str, bytes: &[u8]) {
    let target = Target::LinuxX86_64;
    let witness = ProgramWitness::default();
    let mut module = match beam::decode_module(bytes) {
        Ok(m) => m,
        Err(e) => {
            hop(out, id, "decode", Err(err(e)));
            return;
        }
    };
    hop(out, id, "decode", Ok(format!("function_count={} code={} literals={}", module.function_count, module.code.len(), module.literals.len())));
    let reflection = vec![module_reflection::ModuleReflection::from_module(&mut module, bytes)];
    let beam_prog = BeamProgram { modules: vec![module] };
    let core = match ssa::lift_program(&beam_prog) {
        Ok(p) => p,
        Err(e) => {
            hop(out, id, "lift", Err(err(e)));
            return;
        }
    };
    hop(out, id, "lift", Ok(format!("functions={}", core.functions.len())));
    let mut bad = Vec::new();
    for (i, f) in core.functions.iter().enumerate() {
        let c = verify::verify_code(f);
        if c != 0 {
            bad.push(format!("fn{i}:{c}"));
        }
    }
    hop(out, id, "verify_code", if bad.is_empty() { Ok("all".into()) } else { Err(bad.join(",")) });
    hop(out, id, "wf.check_program", opt::wf::check_program(&core).map(|_| String::new()).map_err(err));
    writeln!(out, "SSA {id} core {}", ssa_json(&core)).unwrap();
    // The optimizer stages of `Top/Obligations.lean` (`OptimizerParts`), each against its input.
    match opt::opt_begin(&core, &witness) {
        Err(e) => {
            hop(out, id, "opt.begin", Err(err(e)));
        }
        Ok(mut run) => {
            let p0 = core.clone();
            opt::opt_fold(&mut run);
            opt::opt_checkpoint(&mut run);
            let fold = run.p.clone();
            opt::opt_inline_tco(&mut run);
            opt::opt_checkpoint(&mut run);
            let inline = run.p.clone();
            opt::opt_sroa_dualabi(&mut run, &witness);
            opt::opt_checkpoint(&mut run);
            let spec = run.p.clone();
            opt::opt_prepare_rounds(&mut run);
            let prepared = run.p.clone();
            hop(out, id, "opt.fold", Ok(same(&p0, &fold)));
            hop(out, id, "opt.inline", Ok(same(&fold, &inline)));
            hop(out, id, "opt.sroa", Ok(same(&inline, &spec)));
            hop(out, id, "opt.prepare", Ok(same(&spec, &prepared)));
            match opt::optimize_program(&core, &witness) {
                Err(e) => {
                    hop(out, id, "opt.finish", Err(err(e)));
                }
                Ok(q) => {
                    hop(out, id, "opt.finish", Ok(same(&prepared, &q)));
                    writeln!(out, "SSA {id} optimized {}", ssa_json(&q)).unwrap();
                    match lower_rt::lower_program(&q, target) {
                        Err(e) => {
                            hop(out, id, "lower", Err(err(e)));
                        }
                        Ok(low) => {
                            let lowered = SsaProgram {
                                functions: low.functions.iter().map(|f| f.ssa.clone()).collect(),
                                ..q.clone()
                            };
                            hop(out, id, "lower", Ok(same(&q, &lowered)));
                            writeln!(out, "SSA {id} lowered {}", ssa_json(&lowered)).unwrap();
                            let extra = module_reflection::reflected_fun_ids_for_low(&low, &reflection);
                            for t in [Target::LinuxX86_64, Target::LinuxAArch64] {
                                let r = mach::select_and_validate_with_external(&low, t, &witness.regalloc, &extra);
                                hop(
                                    out,
                                    id,
                                    &format!("select.{t:?}"),
                                    r.map(|m| format!("functions={}", m.functions.len())).map_err(err),
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    let r = beamc_core::compile_program(&[bytes], target, &witness);
    hop(out, id, "compile_program", r.map(|_| String::new()).map_err(err));
}

pub fn ssa_hops_stdin() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 2 {
            continue;
        }
        match fs::read(parts[1]) {
            Err(e) => writeln!(out, "HOP {} read err {}", parts[0], e).unwrap(),
            Ok(bytes) => run_one(&mut out, parts[0], &bytes),
        }
    }
}
