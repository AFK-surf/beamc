//! `stage-trace [--cut] <module.beam>...`: every extracted stage of the compiler on these modules as one program,
//! for `scripts/stage-diff.py` (`U-AENEAS-BREADTH`): each stage's output as `{:?}`, one `<NAME> <value>`
//! line. `proofs/DiffFuzzMain/StageRunner.lean` runs the extracted stages on the same bytes.
//!
//! Two routes: `cert.*` is the certified build's stages (`compile_program_with` in `CERTIFIED_BUILD`), `prod.*`
//! the default build's, with the optimizer and the oracle's witness. The checks that only answer yes or no
//! (`fragment`, `narrow`, `wf`, `recheck`, `strict`, `cut`, `verify`) do not stop a route here, so that a program the
//! certified build refuses still runs the later stages; a stage that gives no value ends its route.
//! Selection and the encoding validator run for x86-64 and for AArch64; the cut check (`check_program_cut`,
//! which takes Lean seconds a function) for x86-64, and only with `--cut`;
//! `--certs` with it also runs it on certificates and programs changed in one place (`mutants::odd_certs`).
//!
//! `IN.*` lines are what is not extracted and the Lean run is given: the oracle's witness, the cut
//! certificates, `extra_external`, the encoder's image and witness, and the object the driver writes of it.
//!
//! `stage-cover [--certified] [--cut] <module.beam>...`, in a build with `-C instrument-coverage`, leaves the profile of the stages the
//! Lean run executes and of nothing else: it runs the program once to have the `IN.*` values, resets the
//! counters, and runs the stages again on those values (`scripts/stage-cover.py`).

use crate::mutants;
use beamc_core::beam::{self, BeamModule, BeamProgram};
use beamc_core::build_mode::CERTIFIED_BUILD;
use beamc_core::module_reflection::{reflected_fun_ids_for_low, ModuleReflection};
use beamc_core::witness::ProgramWitness;
use beamc_core::{certcheck_mach, encode, lower_rt, mach, mach_verify, opt, ssa, CompileError, Target};
use std::any::Any;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::panic::{catch_unwind, AssertUnwindSafe};

const TARGETS: [(&str, Target); 2] = [("x86", Target::LinuxX86_64), ("a64", Target::LinuxAArch64)];

/// One run of the stages. `given` holds the values that are not extracted, once made.
struct Run {
    print: bool,
    /// Only the certified build's route, for x86-64 and without the cut check.
    certified: bool,
    cut: bool,
    /// With `cut`: also the certificates and programs of `mutants::odd_certs`.
    certs: bool,
    /// Only the object below, for x86-64: for programs whose other stages would take Lean hours.
    object: bool,
    /// Also the object as an executable has it: with the startup glue and its packed tables.
    glued: bool,
    /// Seeds of `mutants.rs`, for the certified checks of the x86-64 code.
    seeds: Vec<u64>,
    /// Seeds of `mutants::witness`, for the encoding validator without the certified build's restrictions.
    plain: Vec<u64>,
    /// Seeds of `mutants.rs`, for the certified build's stages on changed decoded, lifted and lowered programs.
    ssa: Vec<u64>,
    given: BTreeMap<String, Box<dyn Any>>,
}

impl Run {
    fn line(&self, name: &str, value: std::fmt::Arguments) {
        if self.print {
            println!("{name} {value}");
        }
    }

    /// Runs one stage and prints what it gave: `Ok(..)`, `Err(<message>)`, or `Panic`. The value, if any.
    fn stage<T: Debug>(&self, name: &str, run: impl FnOnce() -> Result<T, CompileError>) -> Option<T> {
        match catch_unwind(AssertUnwindSafe(run)) {
            Ok(Ok(v)) => {
                self.line(name, format_args!("Ok({v:?})"));
                Some(v)
            }
            Ok(Err(e)) => {
                self.line(name, format_args!("Err({:?})", e.message));
                None
            }
            Err(_) => {
                self.line(name, format_args!("Panic"));
                None
            }
        }
    }

    /// A stage that cannot refuse.
    fn total<T: Debug>(&self, name: &str, run: impl FnOnce() -> T) -> Option<T> {
        self.stage(name, || Ok(run()))
    }

    /// A value the Lean run is given: made in the first run, the same one in a second.
    fn give<T: Debug + Clone + 'static>(&mut self, name: &str, make: impl FnOnce() -> T) -> T {
        if let Some(v) = self.given.get(name) {
            return v.downcast_ref::<T>().expect(name).clone();
        }
        let v = make();
        self.line(&format!("IN.{name}"), format_args!("{v:?}"));
        self.given.insert(name.to_string(), Box::new(v.clone()));
        v
    }

    /// Selection for both targets, then (with `cert`) the strict and the cut check, and the encoding validator.
    fn back(&mut self, route: &str, low: &lower_rt::LowProgram, reflection: &[ModuleReflection], optimized: Option<&ssa::SsaProgram>, again: bool) {
        let cert = route == "cert";
        let extra = self.give(&format!("{route}.extra"), || reflected_fun_ids_for_low(low, reflection));
        for (name, target) in TARGETS {
            if self.certified && target != Target::LinuxX86_64 {
                continue;
            }
            let regalloc = self.give(&format!("{route}.{name}.regalloc"), || {
                optimized.map_or_else(Vec::new, |p| beamc_oracle::parallel::allocate_all(p, target))
            });
            let Some(m) = self.stage(&format!("{route}.{name}.select"), || mach::select_and_validate_mode(low, target, &regalloc, &extra, cert)) else {
                continue;
            };
            if cert {
                let ctx = self.total(&format!("{route}.{name}.match_ctx"), || mach::compute_match_ctx_params_with_external(low, &extra)).unwrap_or_default();
                self.stage(&format!("{route}.{name}.strict"), || mach_verify::linear::check_program_strict(low, target, &m, &ctx));
                if self.cut && target == Target::LinuxX86_64 {
                    let certs = self.give(&format!("{route}.{name}.cut_certs"), || beamc_oracle::cut_cert::cut_certs_any(low, &m).0);
                    self.total(&format!("{route}.{name}.cut"), || certcheck_mach::check_program_cut(low, target, &m, &certs));
                    if self.certs {
                        let odd = self.give(&format!("{route}.{name}.odd_certs"), || mutants::odd_certs(low, &m, &certs));
                        for (what, m, certs) in &odd {
                            self.total(&format!("{route}.{name}.cert_{what}"), || certcheck_mach::check_program_cut(low, target, m, certs));
                        }
                    }
                    for (what, changed) in mutants::odd_cuts(&m) {
                        let changed = self.give(&format!("{route}.{name}.odd_{what}"), || changed);
                        self.total(&format!("{route}.{name}.cut_{what}"), || certcheck_mach::check_program_cut(low, target, &changed, &certs));
                    }
                }
            }
            if cert && target == Target::LinuxX86_64 {
                self.mutants(&format!("{route}.{name}"), low, &m, &extra);
                if !self.plain.is_empty() {
                    let ctx = mach::compute_match_ctx_params_with_external(low, &extra);
                    for (what, why, programs) in mutants::odd_ops(&m) {
                        let refused = |p: &mach::PhysMachProgram| mach_verify::linear::check_program_strict(low, target, p, &ctx).is_err_and(|e| e.message.contains(why));
                        let p = self.give(&format!("{route}.{name}.odd_{what}"), || programs.into_iter().find(refused));
                        if let Some(p) = p {
                            self.stage(&format!("{route}.{name}.odd_{what}"), || mach_verify::linear::check_program_strict(low, target, &p, &ctx));
                        }
                    }
                }
            }
            let encoded = self.give(&format!("{route}.{name}.encoded"), || {
                catch_unwind(AssertUnwindSafe(|| {
                    if cert { encode::encode_program_witness_plain(&m, target) } else { encode::encode_program_witness(&m, target) }
                }))
                .ok()
                .and_then(Result::ok)
            });
            let Some((image, w)) = encoded else { continue };
            if target == Target::LinuxX86_64 && !self.plain.is_empty() {
                // The validator without the certified build's restriction to its own kinds of step, on the plain encoding.
                let plain = self.give(&format!("{route}.{name}.plain"), || {
                    catch_unwind(AssertUnwindSafe(|| encode::encode_program_witness_plain(&m, target))).ok().and_then(Result::ok)
                });
                let seeds = self.plain.clone();
                let seeds = self.give(&format!("{route}.{name}.plain_seeds"), || seeds);
                if let Some((image, w)) = plain {
                    for (what, w) in if cert { mutants::refused_steps(&m, &w) } else { Vec::new() } {
                        let w = self.give(&format!("{route}.{name}.refused_{what}"), || w);
                        self.stage(&format!("{route}.{name}.refused_{what}"), || encode::verify::verify_encoded_layout_certified(&m, &image, &w));
                    }
                    for seed in seeds {
                        let w = self.give(&format!("{route}.{name}.plain_witness.{seed}"), || mutants::witness(&w, seed));
                        self.stage(&format!("{route}.{name}.plain_verify.{seed}"), || encode::verify::verify_encoded_layout(&m, &image, &w));
                    }
                }
            }
            if self.glued && target == Target::LinuxAArch64 {
                // What the checks make of a Mach-O object.
                let macho = self.give(&format!("{route}.macho.glued"), || {
                    let (p, _) = catch_unwind(AssertUnwindSafe(|| encode::encode_program_witness_plain(&m, Target::MacOSAArch64))).ok()?.ok()?;
                    let object = catch_unwind(AssertUnwindSafe(|| beamc_driver::write_object(&p))).ok()?.ok()?;
                    Some((p, object))
                });
                if let Some((p, object)) = macho {
                    self.stage(&format!("{route}.macho.tables"), || encode::verify::objtab::verify_object_tables(&p, &object));
                    self.stage(&format!("{route}.macho.literals"), || {
                        encode::verify::objlits::verify_object_literals(&encode::verify::objlits::snapshot_for_test(&p)?, &object)
                    });
                }
            }
            if self.glued {
                let glued = self.give(&format!("{route}.{name}.glued"), || {
                    let mut p = image.clone();
                    let entry = p.symbols.iter().find(|s| s.name.starts_with("beamx__"))?.name.clone();
                    beamc_driver::append_entry_glue(&mut p, &entry, 0).ok()?;
                    let object = catch_unwind(AssertUnwindSafe(|| beamc_driver::write_object(&p))).ok()?.ok()?;
                    Some((p, object))
                });
                if let Some((p, object)) = glued {
                    self.stage(&format!("{route}.{name}.glued_tables"), || encode::verify::objtab::verify_object_tables(&p, &object));
                    self.stage(&format!("{route}.{name}.glued_literals"), || {
                        encode::verify::objlits::verify_object_literals(&encode::verify::objlits::snapshot_for_test(&image)?, &object)
                    });
                    let packed = self.give(&format!("{route}.{name}.packed"), || {
                        let q = mutants::packed_lines(&p)?;
                        catch_unwind(AssertUnwindSafe(|| beamc_driver::write_object(&q))).ok()?.ok()
                    });
                    if let Some(object) = packed {
                        self.stage(&format!("{route}.{name}.packed_tables"), || encode::verify::objtab::verify_object_tables(&p, &object));
                    }
                }
            }
            // The object the driver writes, without startup glue, and what reads it back.
            let object = self.give(&format!("{route}.{name}.object"), || {
                catch_unwind(AssertUnwindSafe(|| beamc_driver::write_object(&image))).ok().and_then(Result::ok)
            });
            if let Some(object) = &object {
                type Check = fn(&encode::CompiledProgram, &[u8]) -> Result<(), CompileError>;
                let checks: [(&str, Check); 2] = [("tables", encode::verify::objtab::verify_object_tables), ("literals", |image, object| {
                    encode::verify::objlits::verify_object_literals(&encode::verify::objlits::snapshot_for_test(image)?, object)
                })];
                for (what, check) in checks {
                    self.stage(&format!("{route}.{name}.{what}"), || check(&image, object));
                    // They answer only yes or no, and yes to every object the driver writes: also one with a bit changed
                    // where the check refuses it (after the ELF header).
                    let changed = |at: usize| {
                        let mut o = object.clone();
                        o[at] ^= 1;
                        o
                    };
                    let refused = |at: usize| catch_unwind(AssertUnwindSafe(|| check(&image, &changed(at)).is_err())).unwrap_or(true);
                    let at = self.give(&format!("{route}.{name}.{what}_changed"), || (0..64).map(|k| 64 + 7 + object.len() * k / 64).find(|at| *at < object.len() && refused(*at)));
                    if let Some(at) = at {
                        self.stage(&format!("{route}.{name}.{what}_changed"), || check(&image, &changed(at)));
                    }
                }
            }
            if again && !(cert && target == Target::LinuxX86_64) {
                continue; // the Lean run has no other `verify` (`stage-diff.py`'s NOT_RUN)
            }
            self.stage(&format!("{route}.{name}.verify"), || {
                if cert {
                    encode::verify::verify_encoded_layout_certified(&m, &image, &w)
                } else {
                    encode::verify::verify_encoded_layout(&m, &image, &w)
                }
            });
        }
    }

    fn object_only(&mut self, raws: &[Vec<u8>], again: bool) {
        type Encoded = Option<(encode::CompiledProgram, encode::EncodeWitness)>;
        type Glued = Option<(encode::CompiledProgram, Vec<u8>)>;
        let of = self.give("object", || {
            assert!(!again);
            let mut inner = Run { print: false, certified: false, cut: false, certs: false, object: false, glued: true, seeds: Vec::new(), plain: Vec::new(), ssa: Vec::new(), given: BTreeMap::new() };
            inner.program(raws, false);
            // The default build's where the certified one refuses the program: the checks are the same.
            let of = |what: &str| ["cert", "prod"].iter().find_map(|route| inner.given.get(&format!("{route}.x86.{what}"))).expect("no image");
            let (image, _) = of("encoded").downcast_ref::<Encoded>().unwrap().clone().expect("no image");
            let (p, object) = of("glued").downcast_ref::<Glued>().unwrap().clone().expect("no object");
            (image, p, object)
        });
        let (image, p, object) = of;
        self.stage("object_tables", || encode::verify::objtab::verify_object_tables(&p, &object));
        let deflated = self.give("object_deflated", || mutants::deflated_stream(&object));
        if let Some(object) = deflated {
            self.stage("object_tables_deflated", || encode::verify::objtab::verify_object_tables(&p, &object));
        }
        self.stage("object_literals", || {
            encode::verify::objlits::verify_object_literals(&encode::verify::objlits::snapshot_for_test(&image)?, &object)
        });
    }

    /// What the table of direct builtins answers for each of its rows, for the row's name at every other arity, and for names
    /// that are not in it. `lookup` is private to beamc-core, whose unit tests hold it to `MFAS`, read here.
    fn bif_table(&mut self) {
        let mfas = beamc_core::abi_names::direct_bif::MFAS;
        let mut asked: Vec<(String, String, usize)> = Vec::new();
        for (m, f, _) in mfas {
            asked.extend((0..5).map(|a| (m.to_string(), f.to_string(), a)));
        }
        asked.extend((0..5).flat_map(|a| [("erlang".into(), "no_such_builtin".into(), a), ("no_such_module".into(), "length".into(), a), (String::new(), String::new(), a)]));
        let asked = self.give("bif_table", || asked);
        self.total("bif_table", || {
            asked.iter().map(|(m, f, a)| mfas.iter().position(|r| (r.0, r.1, r.2 as usize) == (m, f, *a))).collect::<Vec<_>>()
        });
    }

    /// The functions of Rust's library that Lean has by hand (`BeamcCore/*/FunsExternal.lean`), on the ends of their ranges, and on
    /// texts and bytes that are and are not UTF-8.
    fn library(&mut self) {
        let of = [0, 1, 2, 7, 127, 128, 129, 200, 255, 256, 32767, 32768, 65535, 65536, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 1 << 32, i64::MAX as u64, 1 << 63, u64::MAX];
        let ints = self.give("library_ints", || of.iter().flat_map(|x| of.iter().map(|y| (*x, *y))).collect::<Vec<(u64, u64)>>());
        self.total("library_ints", || {
            ints.iter()
                .map(|&(x, y)| {
                    let multiple = if (1..=8).contains(&y) && x < 1 << 62 { (x as usize).next_multiple_of(y as usize) } else { 0 };
                    let small = x as u8;
                    (x.wrapping_neg(), (x as u32).saturating_mul(y as u32), small.count_ones(), (i16::from(small), i32::from(small), i32::from(x as u16), i64::from(x as u32)), multiple)
                })
                .collect::<Vec<_>>()
        });
        let texts = ["", "a", "ab", "é", "日本", "a\0b", "\u{10FFFF}", "e\u{301}"];
        let bytes: [&[u8]; 14] = [
            b"", b"a", b"ab", "é".as_bytes(), "日本".as_bytes(), b"a\0b", "\u{10FFFF}".as_bytes(), b"\x80", b"\xC0\x80", b"\xC3", b"\xED\xA0\x80", b"\xF4\x90\x80\x80", b"a\xFF", b"\xE9t",
        ];
        let pairs = self.give("library_texts", || texts.iter().flat_map(|t| bytes.iter().map(|b| (t.to_string(), b.to_vec()))).collect::<Vec<(String, Vec<u8>)>>());
        self.total("library_texts", || {
            pairs
                .iter()
                .map(|(t, b)| {
                    let read = String::from_utf8(b.clone()).ok();
                    let u = read.clone().unwrap_or_default();
                    let last = b.last().copied().unwrap_or(233);
                    let mut joined = String::with_capacity(t.len());
                    joined.push_str(t);
                    joined.push(char::from(last));
                    joined.push_str(u.as_str());
                    (read, joined, *t == u, t.as_str() == u.as_str(), t != u.as_str(), t.as_bytes().to_vec(), String::from(u.as_str()))
                })
                .collect::<Vec<_>>()
        });
        let mut keys: Vec<Vec<u64>> = vec![vec![], vec![3], vec![2, 1], vec![5, 5, 1, u64::MAX, 0, 1 << 40, 7, 5]];
        keys.push((0..40).map(|k| k * 7919 % 41).collect());
        let keys = self.give("library_sort", || keys);
        self.total("sort", || {
            let mut keys = keys.clone();
            keys.iter_mut().for_each(|v| opt::util::sort_u64(v));
            keys
        });
        // Its rows are made by `const fn`s, which nothing runs when the compiler does.
        self.total("strict_table", || mach_verify::linear::table::TABLE.iter().map(|t| (t.form, t.elems.to_vec())).collect::<Vec<_>>());
        let pairs = [(false, 0u32, None), (false, 1, None), (true, 0, Some(0u32)), (true, 0, Some(1)), (false, 0, Some(0))];
        self.total("library_pairs", || {
            pairs
                .iter()
                .flat_map(|x| pairs.iter().map(move |y| (x.0.cmp(&y.0) as i8 + 1, (x.1, x.0) == (y.1, y.0), (x.1, x.0) != (y.1, y.0), *x == *y, *x != *y, x.2 == y.2)))
                .collect::<Vec<_>>()
        });
    }

    /// The strict check and the encoding validator on changed programs, and the validator on changed images of `m`.
    fn mutants(&mut self, at: &str, low: &lower_rt::LowProgram, m: &mach::PhysMachProgram, extra: &[ssa::FuncId]) {
        let target = Target::LinuxX86_64;
        let ctx = mach::compute_match_ctx_params_with_external(low, extra);
        let encode = |m: &mach::PhysMachProgram| {
            catch_unwind(AssertUnwindSafe(|| encode::encode_program_witness_plain(m, target))).ok().and_then(Result::ok)
        };
        let seeds = self.seeds.clone();
        for seed in self.give(&format!("{at}.seeds"), || seeds) {
            let changed = self.give(&format!("{at}.mutant.{seed}"), || mutants::program(m, seed));
            self.stage(&format!("{at}.mutant_strict.{seed}"), || mach_verify::linear::check_program_strict(low, target, &changed, &ctx));
            if let Some((image, w)) = self.give(&format!("{at}.mutant_encoded.{seed}"), || encode(&changed)) {
                self.stage(&format!("{at}.mutant_verify.{seed}"), || encode::verify::verify_encoded_layout_certified(&changed, &image, &w));
            }
            if let Some((image, w)) = self.give(&format!("{at}.mutant_image.{seed}"), || encode(m).map(|(p, w)| (mutants::image(&p, seed), w))) {
                self.stage(&format!("{at}.mutant_image_verify.{seed}"), || encode::verify::verify_encoded_layout_certified(m, &image, &w));
            }
        }
    }

    /// The certified build's stages on changed decoded, lifted and lowered programs, each made from a seed.
    fn ssa_mutants(&mut self, prog: &BeamProgram, core: &ssa::SsaProgram) {
        let seeds = self.ssa.clone();
        if !seeds.is_empty() {
            for (what, changed) in self.give("cert.odd_selects", || mutants::odd_selects(prog)) {
                self.stage(&format!("cert.odd_select.{what}"), || ssa::check_narrow(&changed, core, true));
            }
        }
        for seed in self.give("cert.ssa_seeds", || seeds) {
            let (kind, seed) = (seed % 4, seed / 4);
            let at = |what: &str| format!("cert.ssa_{what}.{}", 4 * seed + kind);
            if kind == 0 {
                let changed = self.give(&at("beam"), || mutants::beam(prog, seed));
                self.stage(&at("narrow"), || ssa::check_narrow(&changed, core, true));
                self.stage(&at("lift"), || ssa::lift_program_mode(&changed, CERTIFIED_BUILD));
                continue;
            }
            let changed = self.give(&at("core"), || match (kind, seed % 4) {
                (1, 0) => mutants::pool(core, seed),
                (1, _) => mutants::ssa(core, seed),
                _ => mutants::small_ssa(core, seed),
            });
            self.stage(&at("verify"), || changed.functions.iter().try_for_each(ssa::verify_function));
            self.stage(&at("wf"), || opt::wf::check_program(&changed));
            self.stage(&at("narrow"), || ssa::check_narrow(prog, &changed, true));
            if kind == 2 && !self.certified {
                self.stage(&at("prod_lower"), || lower_rt::lower_program_mode(&changed, Target::LinuxX86_64, 0));
            }
            let Some(low) = self.stage(&at("lower"), || lower_rt::lower_program_mode(&changed, Target::LinuxX86_64, CERTIFIED_BUILD)) else {
                continue;
            };
            self.ssa_back(&at("made"), &low, kind == 3);
            if kind == 3 {
                let low = self.give(&at("low"), || mutants::low(&low, seed));
                self.ssa_back(&at("changed"), &low, false);
            }
        }
    }

    fn ssa_back(&mut self, at: &str, low: &lower_rt::LowProgram, image: bool) {
        for (name, target) in TARGETS {
            if self.certified && target != Target::LinuxX86_64 {
                continue;
            }
            let Some(m) = self.stage(&format!("{at}.{name}.select"), || mach::select_and_validate_mode(low, target, &[], &[], true)) else {
                continue;
            };
            let ctx = self.total(&format!("{at}.{name}.match_ctx"), || mach::compute_match_ctx_params_with_external(low, &[])).unwrap_or_default();
            self.stage(&format!("{at}.{name}.strict"), || mach_verify::linear::check_program_strict(low, target, &m, &ctx));
            if image && target == Target::LinuxX86_64 {
                let encoded = self.give(&format!("{at}.encoded"), || catch_unwind(AssertUnwindSafe(|| encode::encode_program_witness_plain(&m, target))).ok().and_then(Result::ok));
                if let Some((image, w)) = encoded {
                    self.stage(&format!("{at}.verify"), || encode::verify::verify_encoded_layout_certified(&m, &image, &w));
                }
            }
        }
    }

    fn program(&mut self, raws: &[Vec<u8>], again: bool) {
        if raws.is_empty() {
            self.bif_table();
            self.library();
            let streams = self.give("streams", mutants::streams);
            self.total("inflate", || streams.iter().map(|(z, most)| encode::verify::inflate::inflate_zlib(z, *most)).collect::<Vec<_>>());
            return;
        }
        if self.object {
            return self.object_only(raws, again);
        }
        let mut modules: Vec<BeamModule> = Vec::new();
        let mut reflection = Vec::new();
        for (i, raw) in raws.iter().enumerate() {
            let Some(mut m) = self.stage(&format!("decode.{i}"), || beam::decode_module(raw)) else {
                return;
            };
            let (attributes, compile) = beam::take_reflection_chunks(&mut m);
            self.line(&format!("strip.{i}"), format_args!("Ok({:?})", ((&attributes, &compile), &m)));
            if !again {
                reflection.push(ModuleReflection::from_parts(&m, attributes, compile, raw));
            }
            modules.push(m);
        }
        self.stage("fragment", || beam::check_fragment(&modules, true));
        let prog = BeamProgram { modules };

        if let Some(core) = self.stage("cert.lift", || ssa::lift_program_mode(&prog, CERTIFIED_BUILD)) {
            self.stage("cert.narrow", || ssa::check_narrow(&prog, &core, true));
            self.stage("cert.wf", || opt::wf::check_program(&core));
            self.ssa_mutants(&prog, &core);
            if let Some(low) = self.stage("cert.lower", || lower_rt::lower_program_mode(&core, Target::LinuxX86_64, CERTIFIED_BUILD)) {
                self.back("cert", &low, &reflection, None, again);
            }
        }

        if self.certified {
            return;
        }
        if let Some(core) = self.stage("prod.lift", || ssa::lift_program_mode(&prog, 0)) {
            let plan: ProgramWitness = self.give("prod.witness", || beamc_oracle::plan_program(&prog, &core));
            if let Some(optimized) = self.stage("prod.optimize", || opt::optimize_program(&core, &plan)) {
                if let Some(low) = self.stage("prod.lower", || lower_rt::lower_program_mode(&optimized, Target::LinuxX86_64, 0)) {
                    self.back("prod", &low, &reflection, Some(&optimized), again);
                }
            }
        }
    }
}

/// The options before the modules, and the modules' bytes: `--cut`, `--certs`, `--certified`, `--seeds 1,2`.
fn read(mut args: &[String], print: bool) -> (Run, Vec<Vec<u8>>) {
    std::panic::set_hook(Box::new(|_| {}));
    let mut run = Run { print, certified: false, cut: false, certs: false, object: false, glued: false, seeds: Vec::new(), plain: Vec::new(), ssa: Vec::new(), given: BTreeMap::new() };
    while let Some(a) = args.first().filter(|a| a.starts_with("--")) {
        match a.as_str() {
            "--cut" => run.cut = true,
            "--certs" => run.certs = true,
            "--certified" => run.certified = true,
            "--tables" => {}
            "--object" => run.object = true,
            "--glued" => run.glued = true,
            "--seeds" | "--ssa" | "--plain" => {
                let seeds = args[1].split(',').map(|s| s.parse().unwrap()).collect();
                match a.as_str() {
                    "--ssa" => run.ssa = seeds,
                    "--plain" => run.plain = seeds,
                    _ => run.seeds = seeds,
                }
                args = &args[1..];
            }
            _ => panic!("unknown option {a}"),
        }
        args = &args[1..];
    }
    run.cut &= !run.certified;
    (run, args.iter().map(|p| std::fs::read(p).unwrap_or_else(|e| panic!("{p}: {e}"))).collect())
}

pub fn stage_trace(args: &[String]) {
    let (mut run, raws) = read(args, true);
    run.program(&raws, false);
}

#[cfg(coverage_run)]
pub fn stage_cover(args: &[String]) {
    extern "C" {
        fn __llvm_profile_reset_counters();
    }
    let (mut run, raws) = read(args, false);
    run.program(&raws, false);
    // SAFETY: the profile runtime `-C instrument-coverage` links; no other thread runs.
    unsafe { __llvm_profile_reset_counters() };
    run.program(&raws, true);
}

/// `stage-fuzz <seconds> <out dir> <module.beam>...`: changes bytes of the modules' `Code` chunks at random, runs the
/// certified route, and writes to the directory each changed module that executes code no module before it did. With `--ssa` for
/// the directory it prints the `--ssa` seeds that do, on the last module.
#[cfg(coverage_run)]
pub fn stage_fuzz(args: &[String]) {
    extern "C" {
        fn __llvm_profile_begin_counters() -> *mut u64;
        fn __llvm_profile_end_counters() -> *mut u64;
    }
    std::panic::set_hook(Box::new(|_| {}));
    let limit = std::time::Duration::from_secs(args[0].parse().unwrap());
    let start = std::time::Instant::now();
    // SAFETY: the profile runtime's counters, which only this thread changes.
    let counters = || unsafe {
        let (b, e) = (__llvm_profile_begin_counters(), __llvm_profile_end_counters());
        std::slice::from_raw_parts_mut(b, e.offset_from(b) as usize)
    };
    let mut seen = vec![false; counters().len()];
    let mut new = |raw: &Vec<u8>, ssa: Vec<u64>| {
        counters().fill(0);
        Run { print: false, certified: true, cut: false, certs: false, object: false, glued: false, seeds: Vec::new(), plain: Vec::new(), ssa, given: BTreeMap::new() }.program(std::slice::from_ref(raw), false);
        let mut n = 0;
        for (s, c) in seen.iter_mut().zip(counters().iter()) {
            if *c != 0 && !*s {
                *s = true;
                n += 1;
            }
        }
        n
    };
    let mut pool: Vec<Vec<u8>> = args[2..].iter().map(|p| std::fs::read(p).unwrap()).collect();
    for raw in &pool {
        new(raw, Vec::new());
    }
    if args[1] == "--ssa" {
        for seed in (0..).take_while(|_| start.elapsed() < limit) {
            if new(&pool[pool.len() - 1], vec![seed]) > 0 {
                print!("{seed},");
            }
        }
        return println!();
    }
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut random = move |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x % n.max(1) as u64) as usize
    };
    let (mut runs, mut kept) = (0u64, 0);
    while start.elapsed() < limit {
        let mut raw = pool[random(pool.len())].clone();
        let Some(code) = raw.windows(4).position(|w| w == b"Code") else { continue };
        let len = u32::from_be_bytes(raw[code + 4..code + 8].try_into().unwrap()) as usize;
        for _ in 0..1 + random(3) {
            let at = code + 28 + random(len.saturating_sub(20));
            if at < raw.len() {
                raw[at] = match random(3) {
                    0 => random(256) as u8,
                    1 => raw[at] ^ (1 << random(8)),
                    _ => raw[code + 28 + random(len.saturating_sub(20))],
                };
            }
        }
        runs += 1;
        let n = new(&raw, Vec::new());
        if n > 0 {
            std::fs::write(format!("{}/{kept:05}.beam", args[1]), &raw).unwrap();
            kept += 1;
            pool.push(raw);
        }
    }
    println!("{runs} runs, {kept} kept");
}

#[cfg(not(coverage_run))]
pub fn stage_cover(_: &[String]) {
    eprintln!("stage-cover needs RUSTFLAGS='-C instrument-coverage --cfg coverage_run' (scripts/stage-cover.py)");
    std::process::exit(2);
}
