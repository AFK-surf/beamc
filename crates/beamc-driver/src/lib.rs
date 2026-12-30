//! `beamc-driver` library: the untrusted-oracle + verified-core compilation pipeline, object
//! writers (ELF64 / Mach-O), CAS build cache, the standalone-executable startup glue and native
//! linking against `libbeamrt.a`.

pub mod backend_cache;
mod cabi_scan;
pub mod cache_gc;
pub mod cas;
mod certified_code;
pub mod certified_inputs;
pub mod incremental;
pub mod islands;
pub mod link;
pub mod target;
mod module_reflection;
pub mod obj_elf;
mod obj_literals;
mod obj_lit_dump;
/// The JSON of `BEAMC_DUMP_LITERAL_AREAS` (machev-probe's twin image renders the areas it decodes
/// from a certified build's object with it: `beamc-bench` `obj-lit-areas`).
pub use obj_lit_dump::render as render_literal_areas;
mod obj_pcln;
mod obj_stackmap;
mod obj_startup;
pub mod obj_macho;
mod otp_boot;
pub mod boot_apps;
pub mod pipeline;
pub mod treeshake;
pub mod v3_cache;
pub mod compiler_id;
pub mod usage;
pub mod wasm;

pub use islands::Islands;

pub use cabi_scan::{
    link_extra_needs_cabi_wrappers, link_extra_static_nifs, should_emit_cabi_wrappers,
    wasm_link_extra_static_nifs,
};
pub use pipeline::{
    certified_build, checked_objects, cut_switch, cut_switch_check, fresh_build_required, opt_verify_enabled,
    opt_verify_report, set_certified_build, set_cut_switch, set_opt_verify, set_strict_opt_verify, set_verify_encoded,
    verified_outputs, verify_encoded_enabled, Timings,
};

use std::borrow::Cow;
use std::io::Read;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use beamc_core::abi;
use beamc_core::beam::{self, BeamModule};
use beamc_core::encode::{
    AssemblyOptions, CompiledProgram, DefinedSymbol, RelocKind, Relocation, SymSection,
};
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::{FuncRegAllocWitness, ProgramWitness};
use beamc_core::{CompileError, Target};

/// Decode a BEAM input, including whole-file gzip compression from OTP's `compressed` option.
/// The core validates the resulting IFF payload in both cases.
pub fn decode_beam(raw: &[u8]) -> Result<BeamModule, CompileError> {
    beam::decode_module(beam_bytes(raw)?.as_ref())
}

/// The names of the modules in BEAM inputs, in their order.
pub fn module_names(raw: &[&[u8]]) -> Result<Vec<String>, CompileError> {
    raw.iter()
        .map(|raw| {
            module_reflection::read_beam_module_name(&beam_bytes(raw)?)
                .ok_or_else(|| CompileError::new("decode", "an input is not a BEAM module".into()))
        })
        .collect()
}

/// The order in which the compiler numbers the modules of a program: by module name, so
/// that function, atom and literal numbers, and the decisions that depend on them, do not
/// depend on the order of the inputs.
///
/// Modules with an `on_load` function keep their input order among themselves: the
/// runtime runs `on_load` functions in the order of the program's table, which follows the
/// module order. They take the positions that name order gives to modules with an
/// `on_load` function, so the result depends only on the set of modules and the input
/// order of those with one. Equal names (an error later) keep their input order.
pub fn canonical_module_order(modules: &[BeamModule]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..modules.len()).collect();
    order.sort_by(|&a, &b| modules[a].name.cmp(&modules[b].name).then(a.cmp(&b)));
    let mut on_load = (0..modules.len()).filter(|&i| modules[i].on_load.is_some());
    for slot in order.iter_mut() {
        if modules[*slot].on_load.is_some() {
            *slot = on_load.next().expect("as many on_load modules as slots");
        }
    }
    order
}

/// A program's inputs in [`canonical_module_order`], decoded. Everything that compiles a
/// program numbers its modules this way.
pub(crate) struct CanonicalInputs<'a> {
    pub(crate) raw: Vec<&'a [u8]>,
    pub(crate) func_masks: Option<Vec<Option<Vec<bool>>>>,
    pub(crate) modules: Vec<BeamModule>,
}

impl<'a> CanonicalInputs<'a> {
    /// Permutes the inputs together: `func_masks` and `predecoded` align with `raw`.
    pub(crate) fn new(
        raw: &[&'a [u8]],
        func_masks: Option<&[Option<Vec<bool>>]>,
        predecoded: Option<Vec<BeamModule>>,
    ) -> Result<Self, CompileError> {
        let decoded = match predecoded {
            Some(modules) if modules.len() == raw.len() => modules,
            _ => pipeline::decode_all(raw)?.modules,
        };
        let order = canonical_module_order(&decoded);
        let mut slots: Vec<Option<BeamModule>> = decoded.into_iter().map(Some).collect();
        Ok(Self {
            raw: order.iter().map(|&i| raw[i]).collect(),
            func_masks: func_masks.map(|masks| {
                order
                    .iter()
                    .map(|&i| masks.get(i).cloned().flatten())
                    .collect()
            }),
            modules: order
                .iter()
                .map(|&i| slots[i].take().expect("each module taken once"))
                .collect(),
        })
    }
}

fn beam_bytes(raw: &[u8]) -> Result<Cow<'_, [u8]>, CompileError> {
    if !raw.starts_with(&[0x1f, 0x8b]) {
        return Ok(Cow::Borrowed(raw));
    }

    let mut gzip = flate2::bufread::MultiGzDecoder::new(raw);
    let mut header = [0; 12];
    let gzip_error = |e| CompileError::new("decode", format!("gzip BEAM: {e}"));
    gzip.read_exact(&mut header).map_err(gzip_error)?;
    if &header[..4] != b"FOR1" || &header[8..] != b"BEAM" {
        return Ok(Cow::Owned(header.to_vec()));
    }

    // FOR1 includes the four-byte BEAM tag in its size. Read one byte beyond the
    // declared payload so the decoder checks the gzip trailer at EOF.
    let size = u32::from_be_bytes(header[4..8].try_into().unwrap());
    let payload_len = u64::from(size.saturating_sub(4));
    let mut bytes = header.to_vec();
    gzip.take(payload_len + 1)
        .read_to_end(&mut bytes)
        .map_err(gzip_error)?;
    if bytes.len() as u64 != u64::from(size) + 8 {
        return Err(CompileError::new(
            "decode",
            "gzip BEAM: inflated data differs from the FOR1 size".into(),
        ));
    }
    Ok(Cow::Owned(bytes))
}

pub use certified_code::CertifiedImage;

/// Serialize a compiled program in the target's native relocatable object format. A certified
/// build writes with `write_object_with` (core's image as returned); here it fails.
pub fn write_object(p: &CompiledProgram) -> Result<Vec<u8>, String> {
    write_object_with(p, None)
}

/// `write_object` with `image`, the copy of what core's certified entry returned
/// (`BuildOutput::certified`), which the caller may since have changed (startup glue, pruned
/// symbols): in a certified build the serialized object bytes this returns, the bytes written to
/// disk, are checked against `image` (code, its relocations, literals), and the write fails without it.
pub fn write_object_with(p: &CompiledProgram, image: Option<&CertifiedImage>) -> Result<Vec<u8>, String> {
    let obj = match p.target {
        Target::LinuxX86_64 | Target::LinuxAArch64 => obj_elf::write_elf(p),
        Target::MacOSAArch64 => obj_macho::write_macho(p),
    }?;
    // With `verify_encoded` on, and always in a certified build, the serialized object bytes
    // (before they are written to disk: the same buffer, unchanged) are decoded: the stack-map
    // and line tables found at their symbols, after `obj_stackmap` / `obj_pcln` repacked them,
    // must decode to the compiled program's validated tables (V1.7d-a). With a program
    // descriptor the runtime reaches the tables through its relocated pointers, not by symbol:
    // that it reads these bytes closes with the relocation check of V1.7d-b.
    if pipeline::verify_encoded_enabled() || pipeline::certified_build() {
        let what = if pipeline::certified_build() { "certified object-table check" } else { "object-table check" };
        beamc_core::encode::verify::objtab::verify_object_tables(p, &obj)
            .map_err(|e| format!("{what} ({:?}): [{}] {}", p.target, e.stage, e.message))?;
        // The literal areas and symbols (`LIT-SYMS-POST-GLUE`) of a certified object's bytes,
        // against the snapshot core's certified entry took of the image it returned, before glue
        // and pruning: never against a snapshot of an image that may have changed. Only
        // a certified build writes core's literal stream as encoded (`LiteralStream::compress`
        // deflates it otherwise), so the check runs there.
        if pipeline::certified_build() {
            let image = image.ok_or_else(|| format!("{what} ({:?}): no copy of the image as compiled", p.target))?;
            image.check_code(&obj).map_err(|e| format!("{what} ({:?}): {e}", p.target))?;
            beamc_core::encode::verify::objlits::verify_object_literals(image.literals(), &obj)
                .map_err(|e| format!("{what} ({:?}): [{}] {}", p.target, e.stage, e.message))?;
        }
        pipeline::note_checked_object();
    }
    Ok(obj)
}

fn standalone_metadata_compression(standalone: bool) -> flate2::Compression {
    if standalone {
        flate2::Compression::default()
    } else {
        // Preserve the encoding of relocatable objects without startup glue.
        flate2::Compression::fast()
    }
}

/// Fast non-cryptographic FxHash-style hasher for trusted compiler-internal identifiers
/// (symbol names, module/function atoms, relocation keys). Not intended for untrusted
/// external hash-DoS inputs.
#[derive(Default)]
pub(crate) struct NameHasher(u64);

impl std::hash::Hasher for NameHasher {
    fn write(&mut self, bytes: &[u8]) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut h = self.0;
        let (chunks, rest) = bytes.as_chunks::<8>();
        for c in chunks {
            let w = u64::from_le_bytes(*c);
            h = (h.rotate_left(5) ^ w).wrapping_mul(K);
        }
        for &b in rest {
            h = (h.rotate_left(5) ^ b as u64).wrapping_mul(K);
        }
        self.0 = h;
    }

    fn write_u8(&mut self, b: u8) {
        self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type FastMap<K, V> =
    std::collections::HashMap<K, V, std::hash::BuildHasherDefault<NameHasher>>;
pub(crate) type FastSet<K> =
    std::collections::HashSet<K, std::hash::BuildHasherDefault<NameHasher>>;

/// Free a large intermediate (decoded/lifted/optimized programs, `LowProgram`,
/// `PhysMachProgram`: millions of small allocations at OTP scale) on a helper thread, so its
/// destructor does not sit on the build's critical path (Track 8B: ~0.4 s at 280 modules).
///
/// Track 11B-2: one long-lived helper thread takes every such value in order (a thread per
/// value cost a thread creation and a stack release, i.e. a TLB shootdown on every core).
pub fn drop_in_background<T: Send + 'static>(x: T) {
    if pipeline::worker_threads() <= 1 {
        drop(x);
        return;
    }
    use std::sync::mpsc::{channel, Sender};
    use std::sync::{Mutex, OnceLock};
    type Garbage = Box<dyn Send>;
    static DROPPER: OnceLock<Mutex<Sender<Garbage>>> = OnceLock::new();
    let tx = DROPPER.get_or_init(|| {
        let (tx, rx) = channel::<Garbage>();
        let _ = std::thread::Builder::new()
            .name("beamc-drop".into())
            .spawn(move || {
                for g in rx {
                    drop(g);
                }
            });
        Mutex::new(tx)
    });
    if let Err(e) = tx.lock().unwrap().send(Box::new(x)) {
        // No helper thread: free it here.
        drop(e.0);
    }
}

/// Backend-only pipeline (V4 → V7) for an already lifted/optimized `SsaProgram`.
pub fn compile_ssa(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
) -> Result<CompiledProgram, CompileError> {
    compile_ssa_timed(prog, target, witness, &mut Timings::default())
}

/// `compile_ssa` with each backend stage timed; V4 lowering runs on all cores.
pub fn compile_ssa_timed(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    t: &mut Timings,
) -> Result<CompiledProgram, CompileError> {
    if pipeline::certified_build() {
        return Err(CompileError::new(
            "certified",
            "--certified compiles whole programs with core compile_program_certified; the \
             SSA-level backend entry is not part of a certified build"
                .into(),
        ));
    }
    compile_ssa_timed_with_options(prog, target, witness, t, AssemblyOptions::default())
}

pub(crate) enum OwnedOrRef<'a, T> {
    Owned(T),
    Ref(&'a T),
}

impl<T> OwnedOrRef<'_, T> {
    pub(crate) fn as_ref(&self) -> &T {
        match self {
            Self::Owned(v) => v,
            Self::Ref(r) => r,
        }
    }
}

impl<T: Send + 'static> OwnedOrRef<'_, T> {
    pub(crate) fn drop_owned_in_background(self) {
        if let Self::Owned(v) = self {
            drop_in_background(v);
        }
    }
}

fn compile_ssa_timed_with_options(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<CompiledProgram, CompileError> {
    compile_ssa_timed_impl(
        OwnedOrRef::Ref(prog),
        target,
        OwnedOrRef::Ref(witness),
        t,
        options,
    )
}

/// Owned variant of [`compile_ssa_timed_with_options`] that releases `prog` right after
/// `V4.lower_rt` and `witness` right after `V5.mach` to minimize peak RSS.
fn compile_ssa_timed_with_options_owned(
    prog: SsaProgram,
    target: Target,
    witness: ProgramWitness,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<CompiledProgram, CompileError> {
    compile_ssa_timed_impl(
        OwnedOrRef::Owned(prog),
        target,
        OwnedOrRef::Owned(witness),
        t,
        options,
    )
}

fn compile_ssa_timed_impl(
    prog: OwnedOrRef<'_, SsaProgram>,
    target: Target,
    witness: OwnedOrRef<'_, ProgramWitness>,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<CompiledProgram, CompileError> {
    let low = pipeline::lower_program_par(prog.as_ref())?;
    prog.drop_owned_in_background();
    t.mark("V4.lower_rt");
    let extra_external = options
        .reflection
        .map(|r| beamc_core::module_reflection::reflected_fun_ids_for_low(&low, r))
        .unwrap_or_default();
    let mach = pipeline::select_program_par_with_external(
        &low,
        target,
        &witness.as_ref().regalloc,
        &extra_external,
    )?;
    drop_in_background(low);
    witness.drop_owned_in_background();
    t.mark("V5.mach");
    let out = pipeline::encode_program_par_with_options(&mach, target, options)?;
    // `compile_beams_with_mach` on this thread keeps the selected program (moved, not copied).
    let mach = KEEP_MACH.with(|k| match k.borrow_mut().as_mut() {
        Some(slot) => {
            *slot = Some(mach);
            None
        }
        None => Some(mach),
    });
    if let Some(mach) = mach {
        drop_in_background(mach);
    }
    t.mark("V6.encode");
    Ok(out)
}

std::thread_local! {
    /// Set by `compile_beams_with_mach` for the build it runs on this thread.
    static KEEP_MACH: std::cell::RefCell<Option<Option<beamc_core::mach::PhysMachProgram>>> =
        const { std::cell::RefCell::new(None) };
}

/// `compile_beams`, also returning the selected (Mach) program the object was encoded from, for
/// tests that check the selected code of the builds they already make (`None` if the build
/// selected none on this thread, e.g. a certified build).
#[doc(hidden)]
pub fn compile_beams_with_mach(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
) -> Result<(CompiledProgram, Option<beamc_core::mach::PhysMachProgram>), CompileError> {
    KEEP_MACH.with(|k| *k.borrow_mut() = Some(None));
    let r = compile_beams(raw, target, use_oracle);
    let mach = KEEP_MACH.with(|k| k.borrow_mut().take()).flatten();
    r.map(|p| (p, mach))
}

/// Full pipeline for raw `.beam` files: decode + lift (verified core), untrusted
/// `beamc-oracle` analysis (type/escape/inline/SROA plans and register allocation, every
/// witness re-checked by the core), verified optimizer, lowering, isel and encoding.
/// `use_oracle = false` (`--no-opt`) compiles with an empty witness (A/B baseline, debugging).
///
/// Track 6E: the oracle returns the verified-core optimizer's output (`OracleResult`)
/// alongside the witness, so V3 never runs twice on a full build.
pub fn compile_beams(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
) -> Result<CompiledProgram, CompileError> {
    compile_beams_with_cache(raw, target, use_oracle, None)
}

/// Compiles `raw` for multiple native `targets`, running the target-independent front end
/// (decode, lift, type inference, optimization, and `lower_rt`) once and running register
/// allocation, selection, encoding, and reflection attachment per target.
#[doc(hidden)]
pub fn compile_beams_for_targets(
    raw: &[&[u8]],
    targets: &[Target],
    use_oracle: bool,
) -> Result<Vec<CompiledProgram>, CompileError> {
    if targets.is_empty() {
        return Ok(Vec::new());
    }
    if targets.len() == 1 || pipeline::certified_build() {
        return targets
            .iter()
            .map(|&target| compile_beams(raw, target, use_oracle))
            .collect();
    }
    pipeline::certified_cache_check(false)?;
    pipeline::cut_switch_check()?;
    let n_targets = targets.len();
    let mut t = Timings::default();
    let canonical = CanonicalInputs::new(raw, None, None)?;
    let raw = canonical.raw.as_slice();
    let (beam, per_mod_reflections, _pruned) = module_reflection::decode_with_reflection(
        raw,
        None,
        Some(canonical.modules),
        |module, bytes| {
            let (attributes, compile) = beamc_core::beam::take_reflection_chunks(module);
            let mut copies = Vec::with_capacity(n_targets);
            for i in 0..n_targets {
                if i + 1 == n_targets {
                    copies.push(beamc_core::module_reflection::ModuleReflection::from_parts(
                        module,
                        attributes,
                        compile,
                        bytes,
                    ));
                    break;
                }
                copies.push(beamc_core::module_reflection::ModuleReflection::from_parts(
                    module,
                    attributes.clone(),
                    compile.clone(),
                    bytes,
                ));
            }
            copies
        },
    )?;
    let mut reflections: Vec<Vec<beamc_core::module_reflection::ModuleReflection>> =
        (0..n_targets).map(|_| Vec::with_capacity(per_mod_reflections.len())).collect();
    for mut copies in per_mod_reflections {
        for (slot, refl) in reflections.iter_mut().rev().zip(copies.drain(..).rev()) {
            slot.push(refl);
        }
    }
    t.mark("decode");
    let ssa = Arc::new(pipeline::lift_program_par_timed_with_mode(&beam, false, &mut t)?);
    let (opt, witness) = if use_oracle {
        let (inf, value_facts, pre, check, begin) = {
            let (inf, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
            drop_in_background(beam);
            let check = pipeline::wf_check_par(&ssa);
            let rec = beamc_core::opt::callgraph::recursive_set(&ssa);
            let sroa_returns = beamc_oracle::plan::sroa_returns_with_rec(&ssa, &rec);
            let begin = pipeline::begin_prepare_with_rec(&ssa, rec.clone());
            let noescape_params = beamc_oracle::escape::noescape_params(&ssa);
            let pre =
                beamc_oracle::PrePlan::from_parts_with_rec(noescape_params, sroa_returns, rec);
            (inf, value_facts, pre, check, begin)
        };
        t.mark("oracle.type_infer");
        let fx = pipeline::facts_check_par(&ssa, &value_facts);
        t.mark("V3.facts");
        let w = beamc_oracle::plan_with_pre(&ssa, &inf, value_facts, &fx, pre, &mut |s| {
            t.mark(s)
        });
        drop_in_background(inf);
        let opt = match pipeline::optimize_program_prepared_cached(
            &ssa, &w, fx, check, begin, None, &mut t,
        ) {
            Ok((p, stats)) => {
                pipeline::opt_verify_report(&stats)?;
                p
            }
            Err(e) => {
                pipeline::warn_whole_program_fallback(&format!("optimizer error: {}", e.message));
                (*ssa).clone()
            }
        };
        drop_in_background(ssa);
        (opt, w)
    } else {
        drop_in_background(beam);
        let w = ProgramWitness::default();
        let (o, st) = pipeline::optimize_program_par(&ssa, &w, None, &mut t)?;
        pipeline::opt_verify_report(&st)?;
        drop_in_background(ssa);
        (o, w)
    };
    let low = pipeline::lower_program_par(&opt)?;
    let extra_external =
        beamc_core::module_reflection::reflected_fun_ids_for_low(&low, &reflections[0]);
    let mut programs = Vec::with_capacity(n_targets);
    for (&target, reflection) in targets.iter().zip(reflections) {
        let regalloc = if use_oracle {
            beamc_oracle::parallel::allocate_all(&opt, target)
        } else {
            witness.regalloc.clone()
        };
        let mach =
            pipeline::select_program_par_with_external(&low, target, &regalloc, &extra_external)?;
        let options = AssemblyOptions {
            emit_cabi_wrappers: true,
            reflection: Some(&reflection),
        };
        let mut program = pipeline::encode_program_par_with_options(&mach, target, options)?;
        beamc_core::module_reflection::attach(&mut program, reflection)?;
        programs.push(program);
    }
    Ok(programs)
}

/// Full pipeline with an optional IRC-witness CAS: identical to `compile_beams`, but when
/// `cache` is `Some(cas)` the IRC register-allocation step consults the cache per function
/// (keyed on `(target, canonical_func_bytes)`). The closed-world atom table, exports,
/// literals and cross-module inline witnesses are produced exactly as in a non-cached build,
/// so the emitted ELF64 / Mach-O object is a **single, linkable closed-world object** with
/// no duplicate symbols or atom-table conflicts (Neon R2 P0 #1).
pub fn compile_beams_with_cache(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
) -> Result<CompiledProgram, CompileError> {
    compile_beams_timed(raw, target, use_oracle, cache, &mut Timings::default()).map(|b| b.program)
}

/// Result of `compile_beams_timed`.
#[derive(Debug, Clone)]
pub struct BuildOutput {
    pub program: CompiledProgram,
    /// Per-function IRC CAS hits / misses (both 0 without a cache).
    pub irc_hits: usize,
    pub irc_misses: usize,
    /// Functions of the optimized SSA program.
    pub ssa_functions: usize,
    /// Actual number of dead functions pruned by `prune_beam_module_functions` during decode.
    pub pruned_functions: usize,
    /// Per-function backend CAS (V5 + V6) counts (all 0 without a cache).
    pub backend: backend_cache::BackendCacheStats,
    /// Per-function V3 CAS counts (all 0 without a cache; Track 11B).
    pub v3: V3CacheStats,
    /// The copy of what core's certified entry returned (`None` outside a certified build), for
    /// `write_object_with`.
    pub certified: Option<CertifiedImage>,
}

/// Per-function V3 CAS counts of one build (`v3_cache`).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct V3CacheStats {
    /// Functions whose scalar rounds + `finish_one` were replayed from the cache.
    pub hits: usize,
    /// Functions computed in this build (present at the start of the scalar rounds).
    pub misses: usize,
    /// New entries written.
    pub stored: usize,
    /// Entries found under a key but not used (digest mismatch or malformed): misses.
    pub rejected: usize,
    /// Functions computed by the function-local runner (`v3_cache::run_local`).
    pub local: usize,
    /// Functions that ran on the global path (only a marker is cached).
    pub global: usize,
    /// Of those, the ones whose marker came from the cache (`run_local` skipped).
    pub known_global: usize,
    /// Workers whose neutral shell was left dirty (results discarded; always 0 unless a V3
    /// step writes outside its own function).
    pub shell_violations: usize,
    /// How many local runs reached `spec_loops`, `redirect_all` and the worker check.
    pub steps: v3_cache::LocalCounts,
    /// The optimizer fell back to its input for the whole program (a stage boundary failed
    /// the IR contract, or the final validation failed): the program is compiled unoptimized.
    pub opt_fell_back: bool,
}

/// The full multi-core pipeline (`pipeline`), each stage timed into `t`.
pub fn compile_beams_timed(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    compile_beams_timed_with_mode(raw, target, use_oracle, cache, false, t)
}

/// The executable boot path defers calls into modules whose on-load hook has not run.
pub fn compile_beams_timed_with_mode(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    defer_on_load: bool,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    compile_beams_timed_with_options(raw, target, use_oracle, cache, defer_on_load, true, t)
}

pub fn compile_beams_timed_with_options(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    defer_on_load: bool,
    emit_cabi_wrappers: bool,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    compile_beams_timed_with_func_masks(
        raw,
        target,
        use_oracle,
        cache,
        defer_on_load,
        emit_cabi_wrappers,
        None,
        t,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn compile_beams_timed_with_func_masks(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    defer_on_load: bool,
    emit_cabi_wrappers: bool,
    func_masks: Option<&[Option<Vec<bool>>]>,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    compile_beams_timed_with_func_masks_and_decoded(
        raw,
        target,
        use_oracle,
        cache,
        defer_on_load,
        emit_cabi_wrappers,
        func_masks,
        None,
        &Islands::default(),
        t,
    )
}

/// Like [`compile_beams_timed_with_func_masks`], accepting optional `predecoded` [`BeamModule`]s
/// from [`treeshake::tree_shake_beams_with_decoded`] to avoid decoding kept modules twice.
///
/// When `predecoded` is `Some(modules)`, `modules` must align 1:1 in length and order with `raw`
/// (each `modules[i]` decoded from `raw[i]`). A call that leaves for one of `islands` is an error.
#[allow(clippy::too_many_arguments)]
pub fn compile_beams_timed_with_func_masks_and_decoded(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    defer_on_load: bool,
    emit_cabi_wrappers: bool,
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
    islands: &Islands,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    let (out, flushes) = compile_beams_deferred(
        raw,
        target,
        use_oracle,
        cache,
        defer_on_load,
        emit_cabi_wrappers,
        func_masks,
        predecoded,
        islands,
        t,
    )?;
    for h in flushes {
        let _ = h.join();
    }
    t.mark("cas.store");
    Ok(out)
}

/// Resolves the optional report destination. Checked before any object or executable
/// cache lookup, since a hit skips the SSA census.
pub fn fbip_stats_path(cache_enabled: bool) -> Result<Option<std::path::PathBuf>, CompileError> {
    let path = std::env::var_os("BEAMC_FBIP_STATS")
        .filter(|value| !value.is_empty())
        .map(std::path::PathBuf::from);
    if cache_enabled && path.is_some() {
        return Err(CompileError::new(
            "fbip_stats",
            "BEAMC_FBIP_STATS requires a full compile without a cache (--cache-dir)".into(),
        ));
    }
    Ok(path)
}

fn write_fbip_report(path: &std::path::Path, report: &str) -> std::io::Result<()> {
    use std::io::{ErrorKind, Write as _};
    use std::sync::atomic::{AtomicU64, Ordering};

    match std::fs::symlink_metadata(path) {
        Ok(metadata) if !metadata.is_file() => return std::fs::write(path, report),
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }

    static SEQUENCE: AtomicU64 = AtomicU64::new(0);
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(format!(
        ".tmp-{}-{}",
        std::process::id(),
        SEQUENCE.fetch_add(1, Ordering::Relaxed),
    ));
    let tmp = std::path::PathBuf::from(tmp);
    let mut file = std::fs::File::create_new(&tmp)?;
    let written = file.write_all(report.as_bytes());
    drop(file);
    let result = written.and_then(|()| std::fs::rename(&tmp, path));
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

fn write_fbip_stats(
    path: Option<&std::path::Path>,
    ssa: &SsaProgram,
    verified: u32,
    timings: &mut Timings,
) -> Result<(), CompileError> {
    if let Some(path) = path {
        let mut report = beamc_oracle::fbip::census(ssa);
        report.inplace_reuse_verified = u64::from(verified);
        write_fbip_report(path, &report.to_json())
            .map_err(|e| CompileError::new("fbip_stats", format!("{}: {e}", path.display())))?;
        timings.mark("fbip_stats");
    }
    Ok(())
}

/// RAII guard that joins a background preload thread if `compile_beams_deferred` returns early
/// via `?`, keeping library callers free of detached pack-loader threads on error paths.
pub(crate) struct JoinOnDrop<T>(Option<std::thread::JoinHandle<T>>);

impl<T> JoinOnDrop<T> {
    pub(crate) fn new(handle: std::thread::JoinHandle<T>) -> Self {
        Self(Some(handle))
    }

    pub(crate) fn join(mut self) -> T {
        self.0
            .take()
            .expect("JoinOnDrop joined twice")
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    }

    pub(crate) fn into_inner(mut self) -> std::thread::JoinHandle<T> {
        self.0.take().expect("JoinOnDrop already consumed")
    }
}

impl<T> Drop for JoinOnDrop<T> {
    fn drop(&mut self) {
        if let Some(h) = self.0.take() {
            let _ = h.join();
        }
    }
}

/// Certified build (`--certified`, lead ruling DRIVER-PIPELINE 2026-12-10): the image is exactly
/// what core `compile_program_certified` returns, the function the top theorems are stated over
/// (decode, lift, lower, select, encode, attach; the certified build does not run the optimizer).
/// With `--cut-switch` it is what `compile_program_certified_cut` returns ([`compile_cut`]).
/// The driver only inflates gzip inputs, puts the modules in [`canonical_module_order`] and
/// computes the oracle witness, which core validates (untrusted, as everywhere). None of the
/// driver's own parallel pipeline runs: no function masks (tree-shake keeps whole modules), no
/// dead-function or literal pruning, no caches. With the OTP boot entry (`defer_on_load`), core
/// has refused every on_load module (`certified_no_on_load`), so the on_load table is empty and
/// the driver only marks it as the OTP boot table (`otp_boot::mark_otp_boot_empty`).
fn compile_certified(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    defer_on_load: bool,
    predecoded: Option<Vec<BeamModule>>,
    t: &mut Timings,
) -> Result<BuildOutput, CompileError> {
    let canonical = CanonicalInputs::new(raw, None, predecoded)?;
    let inflated = canonical
        .raw
        .iter()
        .map(|r| beam_bytes(r))
        .collect::<Result<Vec<_>, _>>()?;
    let inputs: Vec<&[u8]> = inflated.iter().map(|b| b.as_ref()).collect();
    t.mark("certified.inputs");
    let beam = beam::BeamProgram { modules: canonical.modules };
    let ssa = beamc_core::ssa::lift_program(&beam)?;
    let witness = if use_oracle {
        beamc_oracle::analyze_program_for(&beam, &ssa, target)
    } else {
        ProgramWitness::default()
    };
    drop_in_background((beam, ssa));
    t.mark("certified.witness");
    let certified = if pipeline::cut_switch() {
        refused_if_it_panics(|| compile_cut(&inputs, target, witness, t))?
    } else {
        beamc_core::compile_program_certified(&inputs, target, &witness)?
    };
    let (mut program, image) = CertifiedImage::split(certified);
    t.mark("certified.compile_program");
    if defer_on_load {
        otp_boot::mark_otp_boot_empty(&mut program)?;
    }
    Ok(BuildOutput {
        program,
        irc_hits: 0,
        irc_misses: 0,
        ssa_functions: 0,
        pruned_functions: 0,
        backend: Default::default(),
        v3: V3CacheStats::default(),
        certified: Some(image),
    })
}

/// `--certified --cut-switch`: the oracle's Route B certificates for the selection core makes,
/// then core's certified build on the same inputs and witness, which accepts the selection only
/// if `certcheck_mach::check_program_cut` accepts every function's certificate on the segments
/// core produces itself. The certificates are untrusted. Every refusal is the build's error: there
/// is no second try with the strict checker.
fn compile_cut(
    inputs: &[&[u8]],
    target: Target,
    mut witness: ProgramWitness,
    t: &mut Timings,
) -> Result<beamc_core::CertifiedProgram, CompileError> {
    let (low, mach) = beamc_core::certified_selection(inputs, target, &witness)?;
    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&low, &mach);
    let name = |i: usize| {
        let atom = |a: u32| mach.atom_table.get(a as usize).map_or("?", |s| s.as_str());
        mach.functions
            .get(i)
            .map_or_else(|| "?".to_string(), |f| format!("{}:{}/{}", atom(f.mod_atom), atom(f.fun_atom), f.arity))
    };
    if let Some((i, reason)) = why.iter().enumerate().find_map(|(i, w)| Some((i, w.as_ref()?))) {
        return Err(CompileError::new(
            "cut_cert",
            format!(
                "--cut-switch: no Route B certificate for {} ({reason}); {} of {} functions have none",
                name(i),
                why.iter().flatten().count(),
                why.len()
            ),
        ));
    }
    witness.cut_certs = certs;
    t.mark("certified.cut_certs");
    beamc_core::compile_program_certified_cut(inputs, target, &witness).map_err(|mut e| {
        // Core's refusal names no function: run its check again for the message only.
        if e.stage == "cut_check" {
            let (i, code) = beamc_core::certcheck_mach::check_program_cut(&low, target, &mach, &witness.cut_certs);
            e.message = format!("{}: {} (code {code})", e.message, name(i));
        }
        e
    })
}

/// `build`'s result, or a refusal if it panics: the Route B check may stop on a certificate it
/// does not expect (a bound it reads past), which refuses the program and makes no image.
fn refused_if_it_panics<T>(build: impl FnOnce() -> Result<T, CompileError>) -> Result<T, CompileError> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(build)).unwrap_or_else(|payload| {
        let what = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("no message");
        Err(CompileError::new("cut_check", format!("--cut-switch: refused, the Route B check panicked: {what}")))
    })
}

#[cfg(test)]
mod cut_switch_panic_tests {
    use super::{refused_if_it_panics, CompileError};

    #[test]
    fn a_panic_in_the_route_b_check_is_a_refusal() {
        let refused = refused_if_it_panics(|| -> Result<(), CompileError> { panic!("index {} out of bounds", 7) });
        let e = refused.expect_err("a panic makes no image");
        assert_eq!(e.stage, "cut_check");
        assert!(e.message.contains("index 7 out of bounds"), "{}", e.message);
        assert!(refused_if_it_panics(|| Ok(())).is_ok());
        let own = refused_if_it_panics(|| -> Result<(), _> { Err(CompileError::new("lower", "own".into())) });
        assert_eq!(own.map_err(|e| e.stage), Err("lower"));
    }
}

/// `compile_beams_timed` whose cache writes may still be running: the caller joins the
/// returned threads (Track 11B-2: they overlap with writing the object).
#[allow(clippy::too_many_arguments)]
fn compile_beams_deferred(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: Option<&cas::Cas>,
    defer_on_load: bool,
    emit_cabi_wrappers: bool,
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
    islands: &Islands,
    t: &mut Timings,
) -> Result<(BuildOutput, Vec<std::thread::JoinHandle<()>>), CompileError> {
    pipeline::certified_cache_check(cache.is_some())?;
    pipeline::cut_switch_check()?;
    if pipeline::certified_build() {
        if !islands.is_empty() {
            return Err(CompileError::new("islands", "a certified build has none".into()));
        }
        return Ok((
            compile_certified(raw, target, use_oracle, defer_on_load, predecoded, t)?,
            Vec::new(),
        ));
    }
    let fbip_path = fbip_stats_path(cache.is_some())?;
    let mut v3s = V3CacheStats::default();
    let mut flushes: Vec<JoinOnDrop<()>> = Vec::new();
    // Preload the V3 and IRC cache packs while decode + lift.prepare run.
    // `backend_packs` (~450+ MiB at OTP scale) is intentionally deferred until after V3 finishes
    // (overlapped with `regalloc` instead) so it never stacks on top of the V3 memory peak.
    let front_packs = cache.filter(|_| use_oracle).map(|c| {
        // The V3 key's compiler identity (`compiler_id`), hashed while the front end runs.
        compiler_id::prefetch();
        let c = c.clone();
        JoinOnDrop::new(std::thread::spawn(move || {
            std::thread::scope(|s| {
                let v3 = s.spawn(|| cas::Pack::load(&c, v3_cache::V3_PACK));
                let irc = cas::Pack::load(&c, IRC_PACK);
                let v3 = v3
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e));
                (v3, irc)
            })
        }))
    });
    let canonical = CanonicalInputs::new(raw, func_masks, predecoded)?;
    let raw = canonical.raw.as_slice();
    let (beam, reflection, pruned_functions) = module_reflection::decode_with_func_masks(
        raw,
        canonical.func_masks.as_deref(),
        Some(canonical.modules),
    )?;
    let on_load_sources = defer_on_load
        .then(|| otp_boot::source_digests(&beam, raw))
        .transpose()?;
    t.mark("decode");
    let ssa = Arc::new(pipeline::lift_program_par_timed_with_mode(&beam, defer_on_load, t)?);
    islands::check(&ssa, islands)?;
    let safe = islands::prove_safe(&ssa, islands);
    let original_entries = (!emit_cabi_wrappers).then(|| extract_original_entries(&beam));
    let mut fbip_verified = 0;
    let (opt, witness, hits, misses, backend_packs) = if use_oracle {
        // Plan once (no regalloc), then V3 once, then IRC with the optional cache.
        // Overlap the single-threaded no-escape parameter fixpoint and whole-program recursive-set
        // SCC on separate scoped threads alongside the pool-parallel passes (type inference, WF
        // check), joining `noescape_params` only after `sroa_returns_with_rec` and
        // `begin_prepare_with_rec` so neither helper blocks the critical path even at high core
        // counts (8t/16t+).
        let (inf, value_facts, pre, check, begin) = {
            fn run_body<R, N>(
                beam: beam::BeamProgram,
                ssa: &SsaProgram,
                get_rec: R,
                get_ne: N,
            ) -> (
                beamc_oracle::type_infer::Inference,
                Vec<beamc_core::witness::FuncFactsWitness>,
                beamc_oracle::PrePlan,
                Result<(), CompileError>,
                pipeline::BeginPre,
            )
            where
                R: FnOnce() -> beamc_core::opt::util::BitSet,
                N: FnOnce() -> Vec<beamc_core::witness::NoEscapeParam>,
            {
                let (inf, value_facts) = beamc_oracle::infer_values(&beam, ssa);
                // `beam` (~300+ MB at OTP scale) is no longer needed once lifting, `infer_values`,
                // and `original_entries` extraction finish; release it off the critical path before V3.
                drop_in_background(beam);
                let check = pipeline::wf_check_par(ssa);
                let rec = get_rec();
                let sroa_returns = beamc_oracle::plan::sroa_returns_with_rec(ssa, &rec);
                let begin = pipeline::begin_prepare_with_rec(ssa, rec.clone());
                let noescape_params = get_ne();
                let pre =
                    beamc_oracle::PrePlan::from_parts_with_rec(noescape_params, sroa_returns, rec);
                (inf, value_facts, pre, check, begin)
            }
            if pipeline::worker_threads() <= 1 {
                run_body(
                    beam,
                    &ssa,
                    || beamc_core::opt::callgraph::recursive_set(&ssa),
                    || beamc_oracle::escape::noescape_params(&ssa),
                )
            } else {
                std::thread::scope(|s| {
                    let ne_handle = s.spawn(|| beamc_oracle::escape::noescape_params(&ssa));
                    let rec_handle = s.spawn(|| beamc_core::opt::callgraph::recursive_set(&ssa));
                    run_body(
                        beam,
                        &ssa,
                        move || {
                            rec_handle
                                .join()
                                .unwrap_or_else(|e| std::panic::resume_unwind(e))
                        },
                        move || {
                            ne_handle
                                .join()
                                .unwrap_or_else(|e| std::panic::resume_unwind(e))
                        },
                    )
                })
            }
        };
        let packs = front_packs.map(JoinOnDrop::join);
        t.mark("oracle.type_infer");
        // The verified core's facts check runs once; the oracle's escape planner reads the
        // same verified result (it only needs the facts the core will accept).
        let fx = pipeline::facts_check_par(&ssa, &value_facts);
        t.mark("V3.facts");
        let mut w = beamc_oracle::plan_with_pre(&ssa, &inf, value_facts, &fx, pre, &mut |s| {
            t.mark(s)
        });
        // `inf` is not read after `plan_with_pre`; release it before V3 allocates shells.
        drop_in_background(inf);
        let (mut v3_pack, irc_pack) = match packs {
            Some((a, b)) => (Some(a), Some(b)),
            None => (None, None),
        };
        let mut opt = {
            let mut v3c = v3_pack.as_ref().map(pipeline::V3Cache::new);
            let (opt, fell_back) = match pipeline::optimize_program_prepared_cached(
                &ssa,
                &w,
                fx,
                check,
                begin,
                v3c.as_mut(),
                t,
            ) {
                Ok((p, stats)) => {
                    fbip_verified = stats.escape.inplace_reuse_verified;
                    pipeline::opt_verify_report(&stats)?;
                    (p, stats.fell_back)
                }
                Err(e) => {
                    pipeline::warn_whole_program_fallback(&format!("optimizer error: {}", e.message));
                    ((*ssa).clone(), true)
                }
            };
            if let Some(c) = &v3c {
                v3s = V3CacheStats {
                    hits: c.hits,
                    misses: c.misses,
                    stored: c.stored,
                    rejected: c.rejected,
                    local: c.local,
                    global: c.global,
                    known_global: c.known_global,
                    shell_violations: c.shell_violations,
                    steps: c.steps,
                    opt_fell_back: false,
                };
            }
            v3s.opt_fell_back = fell_back;
            opt
        };
        // Release `v3_pack` immediately after V3 finishes so it does not overlap with
        // `prune_functions`, `regalloc`, or `backend_packs` loading.
        if let Some(v3) = v3_pack.take() {
            // Also without new entries: the flush records which entries were used.
            flushes.push(JoinOnDrop::new(std::thread::spawn(move || {
                let _ = v3.flush();
            })));
        }
        let mut ssa_opt = Some(ssa);
        if fbip_path.is_none() {
            if let Some(s) = ssa_opt.take() {
                drop_in_background(s);
            }
        }
        // Start preloading `low_pack` and `code_pack` right after V3 releases `ssa` and `v3_pack`:
        // `low_pack` overlaps with `prune_functions`, `prune_literals`, `regalloc`, and `V4.keys`;
        // `code_pack` (~400+ MiB) also overlaps with `V4.lower_rt`, `V5.nothrow`, and `V5.keys`,
        // so neither stacks on the V3 peak nor stalls Warm1.
        let backend_packs = cache.map(backend_cache::DeferredBackendPacks::spawn);
        if let Some(entries) = &original_entries {
            prune_unreachable_functions(&mut opt, entries);
            t.mark("prune_functions");
        }
        // Standalone executables (`!emit_cabi_wrappers`) and function-pruned builds
        // (`func_masks.is_some()`) compact unreferenced literals after dead-function pruning.
        // Plain C-ABI object builds without `func_masks` skip this so `compile_beams` remains
        // byte-identical to the sequential `beamc-core` reference tested in `corpus_tests`.
        if !emit_cabi_wrappers || func_masks.is_some() {
            prune_unreachable_literals(&mut opt);
            t.mark("prune_literals");
        }
        if let Some(s) = ssa_opt.take() {
            write_fbip_stats(fbip_path.as_deref(), &s, fbip_verified, t)?;
            drop_in_background(s);
        }
        drop_in_background(original_entries);
        let (regs, hits, misses) = match irc_pack {
            Some(pack) => {
                t.mark("cas.load");
                let r = allocate_all_packed(&opt, target, &pack)?;
                t.mark("regalloc");
                // New entries are written while the backend runs (a failed cache write
                // only costs future misses).
                // Also without new entries: the flush records which entries were used.
                flushes.push(JoinOnDrop::new(std::thread::spawn(move || {
                    let _ = pack.flush();
                })));
                t.mark("cas.store");
                r
            }
            None => {
                let r = (beamc_oracle::parallel::allocate_all(&opt, target), 0, 0);
                t.mark("regalloc");
                r
            }
        };
        w.regalloc = regs;
        (opt, w, hits, misses, backend_packs)
    } else {
        drop_in_background(beam);
        let w = ProgramWitness::default();
        let (mut o, st) = pipeline::optimize_program_par(&ssa, &w, None, t)?;
        pipeline::opt_verify_report(&st)?;
        v3s.opt_fell_back = st.fell_back;
        let backend_packs = cache.map(backend_cache::DeferredBackendPacks::spawn);
        if let Some(entries) = &original_entries {
            prune_unreachable_functions(&mut o, entries);
            t.mark("prune_functions");
        }
        // Match the oracle branch: compact unreferenced literals for standalone executables
        // or function-pruned builds while preserving byte-identical C-ABI object output.
        if !emit_cabi_wrappers || func_masks.is_some() {
            prune_unreachable_literals(&mut o);
            t.mark("prune_literals");
        }
        write_fbip_stats(fbip_path.as_deref(), &ssa, fbip_verified, t)?;
        drop_in_background((ssa, original_entries));
        (o, w, 0, 0, backend_packs)
    };
    let ssa_functions = opt.functions.len();
    let options = AssemblyOptions {
        emit_cabi_wrappers,
        reflection: Some(&reflection),
    };
    let (mut program, backend) = match backend_packs {
        Some(packs) => {
            let (program, stats, packs) =
                backend_cache::compile_ssa_with_deferred_packs_owned(
                    opt, target, witness, packs, t, options,
                )?;
            // Also when everything hit: the flush records which entries were used.
            flushes.push(JoinOnDrop::new(std::thread::spawn(move || packs.flush())));
            (program, stats)
        }
        None => (
            compile_ssa_timed_with_options_owned(opt, target, witness, t, options)?,
            Default::default(),
        ),
    };
    if let Some(safe) = safe {
        safe.join()?;
        t.mark("safety");
    }
    beamc_core::module_reflection::attach(&mut program, reflection)?;
    if let Some(sources) = on_load_sources {
        otp_boot::attach_source_digests(&mut program, &sources)?;
    }
    Ok((
        BuildOutput {
            program,
            irc_hits: hits,
            irc_misses: misses,
            ssa_functions,
            pruned_functions,
            backend,
            v3: v3s,
            certified: None,
        },
        flushes.into_iter().map(JoinOnDrop::into_inner).collect(),
    ))
}

/// Extract `MakeFun` targets (address-taken) and direct call edges per function in a single
/// parallel pass. Must stay aligned with `beamc_core::opt::callgraph::{address_taken, callees}`.
///
/// Matches `SsaInstr` exhaustively (no wildcard `_`) so adding any new instruction carrying a
/// `FuncId` callee fails to compile until explicitly classified here.
fn scan_function_reachability(prog: &SsaProgram) -> Vec<(Vec<u32>, Vec<u32>)> {
    use beamc_core::ssa::{SsaInstr, SsaTerm};
    let nf = prog.functions.len();
    pipeline::par_map(&prog.functions, |_, fun| {
        let mut made: Vec<u32> = Vec::new();
        let mut callees: Vec<u32> = Vec::new();
        for block in &fun.blocks {
            for instr in &block.instrs {
                match instr {
                    SsaInstr::MakeFun { callee, .. } => {
                        if (callee.0 as usize) < nf {
                            made.push(callee.0);
                        }
                    }
                    SsaInstr::CallDirect { callee, .. } => {
                        if (callee.0 as usize) < nf {
                            callees.push(callee.0);
                        }
                    }
                    SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
                    | SsaInstr::ConstFloatBits { .. }
                    | SsaInstr::BoxI64 { .. }
                    | SsaInstr::UnboxI64 { .. }
                    | SsaInstr::Add { .. }
                    | SsaInstr::Sub { .. }
                    | SsaInstr::Mul { .. }
                    | SsaInstr::IntDiv { .. }
                    | SsaInstr::IntRem { .. }
                    | SsaInstr::CmpEq { .. }
                    | SsaInstr::CmpLt { .. }
                    | SsaInstr::MakeTuple { .. }
                    | SsaInstr::TupleGet { .. }
                    | SsaInstr::MakeCons { .. }
                    | SsaInstr::ConsHead { .. }
                    | SsaInstr::ConsTail { .. }
                    | SsaInstr::CallBif { .. }
                    | SsaInstr::CallApply { .. }
                    | SsaInstr::Send { .. }
                    | SsaInstr::RecvPeek { .. }
                    | SsaInstr::RecvWait { .. }
                    | SsaInstr::RecvRemove
                    | SsaInstr::RedsCheck { .. }
                    | SsaInstr::HeapCheck { .. }
                    | SsaInstr::Line { .. }
                    | SsaInstr::ConstLiteral { .. }
                    | SsaInstr::CallFun { .. }
                    | SsaInstr::Prim { .. } => {}
                }
            }
            if let SsaTerm::TailCallDirect { callee, .. } = &block.term {
                if (callee.0 as usize) < nf {
                    callees.push(callee.0);
                }
            }
        }
        (made, callees)
    })
}

/// Compact lookup table of `(module_name, fun_name, arity)` entries for `FunT` closures and
/// `-nifs` stubs so [`beam::BeamProgram`] can be freed before V3 runs and
/// [`prune_unreachable_functions`] can query by `(&str, &str, u32)` without rebuilding a second
/// `HashSet`.
struct OriginalEntries(std::collections::HashMap<String, std::collections::HashMap<String, Vec<u32>>>);

impl OriginalEntries {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn contains(&self, module: &str, name: &str, arity: u32) -> bool {
        self.0
            .get(module)
            .and_then(|funs| funs.get(name))
            .is_some_and(|arities| arities.contains(&arity))
    }
}

/// Extract `(module_name, fun_name, arity)` entries for `FunT` closures and `-nifs` stubs so
/// [`beam::BeamProgram`] can be freed before V3 runs.
fn extract_original_entries(beam: &beam::BeamProgram) -> OriginalEntries {
    let mut entries: std::collections::HashMap<
        String,
        std::collections::HashMap<String, Vec<u32>>,
    > = std::collections::HashMap::new();
    for module in &beam.modules {
        let funs = module.funs.iter().map(|f| (f.fun_atom, f.arity));
        for (name, arity) in funs.chain(module.nifs.iter().copied()) {
            if let Some(name) = module.atoms.get(name as usize) {
                let arities = entries
                    .entry(module.name.clone())
                    .or_default()
                    .entry(name.clone())
                    .or_default();
                if !arities.contains(&arity) {
                    arities.push(arity);
                }
            }
        }
    }
    OriginalEntries(entries)
}

/// Drop private code unreachable from a closed executable's entry points.
/// Run after V3 witnesses have been consumed and before allocating registers.
fn prune_unreachable_functions(prog: &mut SsaProgram, original_entries: &OriginalEntries) {
    use beamc_core::opt::util::BitSet;
    use beamc_core::ssa::{FuncId, SsaInstr, SsaTerm};
    use std::collections::HashSet;

    let nf = prog.functions.len();
    let mut live = BitSet::new(nf);
    for (_, _, _, id) in &prog.exports {
        if (id.0 as usize) < nf {
            live.insert(id.0 as usize);
        }
    }
    for id in &prog.on_load {
        if (id.0 as usize) < nf {
            live.insert(id.0 as usize);
        }
    }

    let scanned = scan_function_reachability(prog);
    for (made, _) in &scanned {
        for &callee in made {
            live.insert(callee as usize);
        }
    }

    // FunT is observable through ETF even after V3 removes the last MakeFun.
    // Retain original NIF stubs as well. Literals contain external MFA
    // references, including record defaults, so exports already cover them.
    if !original_entries.is_empty() {
        for (i, fun) in prog.functions.iter().enumerate() {
            let module = prog.atom_table[fun.mod_atom as usize].as_str();
            let name = prog.atom_table[fun.fun_atom as usize].as_str();
            if original_entries.contains(module, name, u32::from(fun.arity)) {
                live.insert(i);
            }
        }
    }

    let mut pending: Vec<_> = (0..nf).filter(|&i| live.contains(i)).collect();
    let visit = |live: &mut BitSet, pending: &mut Vec<usize>| {
        while let Some(i) = pending.pop() {
            for &callee in &scanned[i].1 {
                if live.insert(callee as usize) {
                    pending.push(callee as usize);
                }
            }
        }
    };
    visit(&mut live, &mut pending);

    // The encoder derives the loaded-module inventory from function bodies.
    // Keep a representative when a module has no otherwise live functions.
    let mut modules: HashSet<_> = prog
        .functions
        .iter()
        .enumerate()
        .filter(|(i, _)| live.contains(*i))
        .map(|(_, f)| f.mod_atom)
        .collect();
    for (i, fun) in prog.functions.iter().enumerate() {
        if modules.insert(fun.mod_atom) {
            live.insert(i);
            pending.push(i);
        }
    }
    visit(&mut live, &mut pending);
    drop(scanned);

    let mut next = 0;
    let ids: Vec<_> = (0..nf)
        .map(|i| {
            if live.contains(i) {
                let id = FuncId(next);
                next += 1;
                id
            } else {
                FuncId(u32::MAX)
            }
        })
        .collect();
    if next as usize == nf {
        return;
    }
    let remap_id = |id: &mut FuncId| {
        // Invalid references must not turn into an unrelated live function.
        *id = ids.get(id.0 as usize).copied().unwrap_or(FuncId(u32::MAX));
    };
    prog.functions.retain(|fun| live.contains(fun.id.0 as usize));
    pipeline::par_for_each_chunk_mut(&mut prog.functions, |chunk| {
        for fun in chunk {
            remap_id(&mut fun.id);
            for block in &mut fun.blocks {
                for instr in &mut block.instrs {
                    if let SsaInstr::CallDirect { callee, .. } | SsaInstr::MakeFun { callee, .. } =
                        instr
                    {
                        remap_id(callee);
                    }
                }
                if let SsaTerm::TailCallDirect { callee, .. } = &mut block.term {
                    remap_id(callee);
                }
            }
        }
    });
    for (_, _, _, id) in &mut prog.exports {
        remap_id(id);
    }
    for id in &mut prog.on_load {
        remap_id(id);
    }
}

/// Drop `SsaProgram.literals` nodes not transitively reachable from any remaining
/// `SsaInstr::ConstLiteral` or `prog.records[*].field_defaults`, preserving topological order.
fn prune_unreachable_literals(prog: &mut SsaProgram) {
    use beamc_core::ssa::{LitNode, SsaInstr};

    let n = prog.literals.len();
    if n == 0 {
        return;
    }
    let threads = pipeline::worker_threads();
    let nf = prog.functions.len();
    let mut live = vec![false; n];
    if threads <= 1 || nf <= 64 {
        for fun in &prog.functions {
            for block in &fun.blocks {
                for instr in &block.instrs {
                    if let SsaInstr::ConstLiteral { lit, .. } = *instr {
                        if let Some(slot) = live.get_mut(lit as usize) {
                            *slot = true;
                        }
                    }
                }
            }
        }
    } else {
        // Each chunk marks into a private bitset to avoid cross-core cache-line contention on
        // frequently referenced literals (`ok`, `error`, `[]`, ...).
        let words = n.div_ceil(64);
        let chunk_len = (nf / (threads * 2)).max(256);
        let chunks: Vec<&[beamc_core::ssa::SsaFunction]> =
            prog.functions.chunks(chunk_len).collect();
        let bitsets = pipeline::par_map(&chunks, |_, chunk| {
            let mut bits = vec![0u64; words];
            for fun in *chunk {
                for block in &fun.blocks {
                    for instr in &block.instrs {
                        if let SsaInstr::ConstLiteral { lit, .. } = *instr {
                            let idx = lit as usize;
                            if idx < n {
                                bits[idx >> 6] |= 1u64 << (idx & 63);
                            }
                        }
                    }
                }
            }
            bits
        });
        let mut merged = vec![0u64; words];
        for bits in bitsets {
            for (m, b) in merged.iter_mut().zip(bits) {
                *m |= b;
            }
        }
        for (w, mut word) in merged.into_iter().enumerate() {
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                let idx = (w << 6) + tz;
                if idx < n {
                    live[idx] = true;
                }
                word &= word - 1;
            }
        }
    }

    let mut stack: Vec<u32> = live
        .iter()
        .enumerate()
        .filter_map(|(i, &b)| b.then_some(i as u32))
        .collect();
    let mark = |idx: u32, live: &mut [bool], stack: &mut Vec<u32>| {
        if let Some(slot) = live.get_mut(idx as usize) {
            if !*slot {
                *slot = true;
                stack.push(idx);
            }
        }
    };
    for rec in &prog.records {
        for &lit in rec.field_defaults.iter().flatten() {
            mark(lit, &mut live, &mut stack);
        }
    }
    while let Some(idx) = stack.pop() {
        match &prog.literals[idx as usize] {
            LitNode::Tuple(elems) => {
                for &c in elems {
                    mark(c, &mut live, &mut stack);
                }
            }
            LitNode::Cons { head, tail } => {
                mark(*head, &mut live, &mut stack);
                mark(*tail, &mut live, &mut stack);
            }
            LitNode::Map { keys, values } => {
                for &c in keys.iter().chain(values.iter()) {
                    mark(c, &mut live, &mut stack);
                }
            }
            LitNode::NativeRecord { values, .. } => {
                for &c in values {
                    mark(c, &mut live, &mut stack);
                }
            }
            LitNode::Small(_)
            | LitNode::BigInt { .. }
            | LitNode::Atom(_)
            | LitNode::Nil
            | LitNode::FloatBits(_)
            | LitNode::Binary { .. }
            | LitNode::ExternalFun { .. } => {}
        }
    }

    let mut remap = vec![u32::MAX; n];
    let mut next = 0u32;
    for (i, &is_live) in live.iter().enumerate() {
        if is_live {
            remap[i] = next;
            next += 1;
        }
    }
    if next as usize == n {
        return;
    }

    let mut new_lits = Vec::with_capacity(next as usize);
    for (i, mut node) in std::mem::take(&mut prog.literals).into_iter().enumerate() {
        if !live[i] {
            continue;
        }
        match &mut node {
            LitNode::Tuple(elems) => {
                for c in elems {
                    *c = remap[*c as usize];
                }
            }
            LitNode::Cons { head, tail } => {
                *head = remap[*head as usize];
                *tail = remap[*tail as usize];
            }
            LitNode::Map { keys, values } => {
                for c in keys.iter_mut().chain(values.iter_mut()) {
                    *c = remap[*c as usize];
                }
            }
            LitNode::NativeRecord { values, .. } => {
                for c in values {
                    *c = remap[*c as usize];
                }
            }
            LitNode::Small(_)
            | LitNode::BigInt { .. }
            | LitNode::Atom(_)
            | LitNode::Nil
            | LitNode::FloatBits(_)
            | LitNode::Binary { .. }
            | LitNode::ExternalFun { .. } => {}
        }
        new_lits.push(node);
    }
    prog.literals = new_lits;

    pipeline::par_for_each_chunk_mut(&mut prog.functions, |chunk| {
        for fun in chunk {
            for block in &mut fun.blocks {
                for instr in &mut block.instrs {
                    if let SsaInstr::ConstLiteral { lit, .. } = instr {
                        *lit = remap[*lit as usize];
                    }
                }
            }
        }
    });
    for rec in &mut prog.records {
        for lit in rec.field_defaults.iter_mut().flatten() {
            *lit = remap[*lit as usize];
        }
    }
}

#[cfg(test)]
mod canonical_order_tests {
    use super::*;

    fn module(name: &str, on_load: bool) -> BeamModule {
        let mut m = decode_beam(include_bytes!("../tests/e2e_fixtures/entry_stubs.beam"))
            .expect("fixture decodes");
        m.name = name.into();
        m.on_load = on_load.then_some((0, 0));
        m
    }

    fn names(modules: &[BeamModule]) -> Vec<&str> {
        canonical_module_order(modules)
            .into_iter()
            .map(|i| modules[i].name.as_str())
            .collect()
    }

    #[test]
    fn modules_are_numbered_by_name_whatever_their_input_order() {
        let forward = [module("b", false), module("c", false), module("a", false)];
        let backward = [module("a", false), module("c", false), module("b", false)];
        assert_eq!(names(&forward), ["a", "b", "c"]);
        assert_eq!(names(&backward), ["a", "b", "c"]);
    }

    /// The runtime runs on_load functions in module order, so modules with one keep
    /// their input order in the slots that name order gives them.
    #[test]
    fn modules_with_on_load_keep_their_input_order() {
        let modules = [
            module("main", false),
            module("z", true),
            module("b", false),
            module("a", true),
        ];
        assert_eq!(names(&modules), ["z", "b", "main", "a"]);
        let swapped = [
            module("a", true),
            module("b", false),
            module("z", true),
            module("main", false),
        ];
        assert_eq!(names(&swapped), ["a", "b", "main", "z"]);
    }
}

#[cfg(test)]
mod reachability_tests {
    use super::*;
    use beamc_core::ssa::{
        BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId,
    };

    #[test]
    fn prune_unreachable_literals_drops_dead_nodes_and_remaps_children() {
        use beamc_core::ssa::{LitNode, SsaRecordDef, ValType};

        let mut prog = SsaProgram {
            atom_table: vec!["m".into(), "f".into(), "r".into(), "fld".into()],
            literals: vec![
                LitNode::Small(10),                          // 0: dead
                LitNode::Small(20),                          // 1: live child of 2
                LitNode::Tuple(vec![1]),                     // 2: live via ConstLiteral
                LitNode::Small(30),                          // 3: dead
                LitNode::Cons { head: 1, tail: 5 },          // 4: dead (5 is live via record)
                LitNode::Small(40),                          // 5: live via record default
            ],
            records: vec![SsaRecordDef {
                mod_atom: 0,
                name_atom: 2,
                exported: true,
                field_atoms: vec![3],
                field_defaults: vec![Some(5)],
            }],
            functions: vec![SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 1,
                arity: 0,
                conv: CallConv::Boxed,
                param_types: vec![],
                ret_types: vec![ValType::Term],
                val_types: vec![ValType::Term],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: vec![],
                    instrs: vec![SsaInstr::ConstLiteral {
                        dst: ValId(0),
                        lit: 2,
                    }],
                    term: SsaTerm::Return(vec![ValId(0)]),
                }],
            }],
            ..SsaProgram::default()
        };
        prune_unreachable_literals(&mut prog);
        assert_eq!(
            prog.literals,
            vec![
                LitNode::Small(20),
                LitNode::Tuple(vec![0]),
                LitNode::Small(40),
            ]
        );
        assert_eq!(
            prog.functions[0].blocks[0].instrs[0],
            SsaInstr::ConstLiteral {
                dst: ValId(0),
                lit: 1,
            }
        );
        assert_eq!(prog.records[0].field_defaults, vec![Some(2)]);
    }

    #[test]
    fn prune_beam_module_functions_prunes_dead_and_lifts_cleanly() {
        let raw = include_bytes!("../tests/e2e_fixtures/entry_stubs.beam");
        let full = decode_beam(raw).unwrap();
        let nf = full.function_count as usize;
        assert!(nf >= 3, "fixture should have multiple functions");
        // Keep only the first function (plus module_info/0,1 + transitive local/FunT callees).
        let mut mask = vec![false; nf];
        mask[0] = true;
        let mut pruned = full.clone();
        let removed = crate::treeshake::prune_beam_module_functions(&mut pruned, &mask);
        assert!(removed > 0, "at least one unreachable function should be pruned");
        assert_eq!(pruned.function_count as usize + removed, nf);
        // Must still lift cleanly into valid SSA.
        let ssa = beamc_core::ssa::lift_program(&beam::BeamProgram {
            modules: vec![pruned],
        })
        .expect("pruned module must lift cleanly");
        assert_eq!(ssa.functions.len() + removed, nf);
    }

    #[test]
    fn prune_unreachable_functions_matches_core_callgraph() {
        use beamc_core::opt::callgraph;
        use beamc_core::ssa::ValType;
        use std::collections::BTreeSet;

        let mk_fun = |id: u32, fun_atom: u32, instrs: Vec<SsaInstr>, term: SsaTerm, nvals: usize| {
            SsaFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom,
                arity: 0,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: vec![ValType::Term],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    instrs,
                    term,
                }],
                val_types: vec![ValType::Term; nvals],
            }
        };

        let prog = SsaProgram {
            atom_table: vec![
                "m".into(),
                "entry".into(),
                "direct".into(),
                "tail".into(),
                "closure".into(),
                "dead".into(),
            ],
            functions: vec![
                // f0 (exported): MakeFun(f3), CallDirect(f1), TailCallDirect(f2)
                mk_fun(
                    0,
                    1,
                    vec![
                        SsaInstr::MakeFun {
                            dst: ValId(0),
                            callee: FuncId(3),
                            free: Vec::new(),
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(1)],
                            callee: FuncId(1),
                            args: Vec::new(),
                            exc: None,
                        },
                    ],
                    SsaTerm::TailCallDirect {
                        callee: FuncId(2),
                        args: Vec::new(),
                    },
                    2,
                ),
                // f1: returns const
                mk_fun(
                    1,
                    2,
                    vec![SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: 1,
                    }],
                    SsaTerm::Return(vec![ValId(0)]),
                    1,
                ),
                // f2: tail-calls f1
                mk_fun(
                    2,
                    3,
                    Vec::new(),
                    SsaTerm::TailCallDirect {
                        callee: FuncId(1),
                        args: Vec::new(),
                    },
                    0,
                ),
                // f3: address-taken closure
                mk_fun(
                    3,
                    4,
                    vec![SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: 3,
                    }],
                    SsaTerm::Return(vec![ValId(0)]),
                    1,
                ),
                // f4: unreachable dead function
                mk_fun(
                    4,
                    5,
                    vec![SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: 4,
                    }],
                    SsaTerm::Return(vec![ValId(0)]),
                    1,
                ),
            ],
            exports: vec![(0, 1, 0, FuncId(0))],
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };

        let scanned = scan_function_reachability(&prog);
        let core_addr = callgraph::address_taken(&prog);
        let mut scan_addr = BTreeSet::new();
        for (_, _, _, id) in &prog.exports {
            if (id.0 as usize) < prog.functions.len() {
                scan_addr.insert(id.0 as usize);
            }
        }
        for id in &prog.on_load {
            if (id.0 as usize) < prog.functions.len() {
                scan_addr.insert(id.0 as usize);
            }
        }
        for (made, _) in &scanned {
            for &c in made {
                scan_addr.insert(c as usize);
            }
        }
        let core_addr_set: BTreeSet<usize> = (0..prog.functions.len())
            .filter(|&i| core_addr.contains(i))
            .collect();
        assert_eq!(scan_addr, core_addr_set, "root set drifted from core callgraph::address_taken");

        let all_core_callees = callgraph::callees(&prog);
        for (i, core_list) in all_core_callees.iter().enumerate() {
            let scan_callees: BTreeSet<u32> = scanned[i].1.iter().copied().collect();
            let core_callees: BTreeSet<u32> = core_list.iter().copied().collect();
            assert_eq!(
                scan_callees, core_callees,
                "direct callees for f{i} drifted from core callgraph::callees"
            );
        }
    }

    #[cfg(test)]
    fn empty_test_module(name: &str, atoms: Vec<String>) -> beam::BeamModule {
        beam::BeamModule {
            name: name.into(),
            atoms,
            exports: vec![],
            imports: vec![],
            funs: vec![],
            literals: vec![],
            records: vec![],
            lines: vec![],
            type_chunk: vec![],
            code: vec![],
            max_opcode: 185,
            label_count: 1,
            function_count: 0,
            locals: vec![],
            strings: vec![],
            line_files: vec![],
            meta_chunk: vec![],
            attr_chunk: vec![],
            cinf_chunk: vec![],
            on_load: None,
            nifs: vec![],
            code_format: 0,
        }
    }

    #[test]
    fn prune_beam_module_functions_remaps_make_fun3_and_compacts_funt() {
        use beamc_core::beam::{opcodes, BeamArg, BeamInstr, ExportEntry, FunEntry};

        // Construct a synthetic module with 3 functions (0-based atoms: atoms[0] = module name):
        //   0: main/0 (entry label 2) -> calls OP_MAKE_FUN3(1, ...) referencing live_closure/0
        //   1: dead_closure/0 (entry label 4) -> FunT[0], unreachable
        //   2: live_closure/0 (entry label 6) -> FunT[1], referenced by main/0
        let mut m = empty_test_module(
            "funt_test",
            vec![
                "funt_test".into(),
                "main".into(),
                "dead_closure".into(),
                "live_closure".into(),
            ],
        );
        m.exports = vec![
            ExportEntry {
                fun_atom: 1,
                arity: 0,
                label: 2,
            },
            ExportEntry {
                fun_atom: 2,
                arity: 0,
                label: 4,
            },
        ];
        m.funs = vec![
            FunEntry {
                fun_atom: 2,
                arity: 0,
                label: 4,
                index: 0,
                num_free: 0,
                old_uniq: 1,
            },
            FunEntry {
                fun_atom: 3,
                arity: 0,
                label: 6,
                index: 1,
                num_free: 0,
                old_uniq: 2,
            },
        ];
        m.code = vec![
            // func 0: main/0
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(1)],
            },
            BeamInstr {
                opcode: opcodes::OP_FUNC_INFO,
                args: vec![BeamArg::Atom(0), BeamArg::Atom(1), BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(2)],
            },
            BeamInstr {
                opcode: opcodes::OP_MAKE_FUN3,
                args: vec![
                    BeamArg::Unsigned(1),
                    BeamArg::XReg(0),
                    BeamArg::List(vec![]),
                ],
            },
            BeamInstr {
                opcode: opcodes::OP_RETURN,
                args: vec![],
            },
            // func 1: dead_closure/0
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(3)],
            },
            BeamInstr {
                opcode: opcodes::OP_FUNC_INFO,
                args: vec![BeamArg::Atom(0), BeamArg::Atom(2), BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(4)],
            },
            BeamInstr {
                opcode: opcodes::OP_MOVE,
                args: vec![BeamArg::LiteralInt(0), BeamArg::XReg(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_RETURN,
                args: vec![],
            },
            // func 2: live_closure/0
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(5)],
            },
            BeamInstr {
                opcode: opcodes::OP_FUNC_INFO,
                args: vec![BeamArg::Atom(0), BeamArg::Atom(3), BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(6)],
            },
            BeamInstr {
                opcode: opcodes::OP_MOVE,
                args: vec![BeamArg::LiteralInt(1), BeamArg::XReg(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_RETURN,
                args: vec![],
            },
            BeamInstr {
                opcode: opcodes::OP_INT_CODE_END,
                args: vec![],
            },
        ];
        m.function_count = 3;
        m.label_count = 7;

        // Even if the mask marks live_closure (idx 2) as false, OP_MAKE_FUN3 closure retains it.
        let removed = crate::treeshake::prune_beam_module_functions(&mut m, &[true, false, false]);
        assert_eq!(removed, 1, "only dead_closure should be pruned");
        assert_eq!(m.function_count, 2);
        assert_eq!(m.funs.len(), 1, "FunT must be compacted to live closures");
        assert_eq!(m.funs[0].label, 6, "surviving FunT entry must be live_closure");
        let make_fun = m
            .code
            .iter()
            .find(|ins| ins.opcode == opcodes::OP_MAKE_FUN3)
            .expect("OP_MAKE_FUN3 must remain in main/0");
        assert_eq!(
            make_fun.args[0],
            BeamArg::Unsigned(0),
            "OP_MAKE_FUN3 index must be remapped from 1 -> 0"
        );
        let ssa = beamc_core::ssa::lift_program(&beam::BeamProgram { modules: vec![m] })
            .expect("compacted FunT module must lift cleanly");
        assert_eq!(ssa.functions.len(), 2);
    }

    #[test]
    fn prune_beam_module_functions_preserves_nifs_and_on_load() {
        use beamc_core::beam::{opcodes, BeamArg, BeamInstr};

        let make_fn = |l_info: u64, fun_atom: u32, arity: u64, l_entry: u64| {
            vec![
                BeamInstr {
                    opcode: opcodes::OP_LABEL,
                    args: vec![BeamArg::Unsigned(l_info)],
                },
                BeamInstr {
                    opcode: opcodes::OP_FUNC_INFO,
                    args: vec![
                        BeamArg::Atom(0),
                        BeamArg::Atom(fun_atom),
                        BeamArg::Unsigned(arity),
                    ],
                },
                BeamInstr {
                    opcode: opcodes::OP_LABEL,
                    args: vec![BeamArg::Unsigned(l_entry)],
                },
                BeamInstr {
                    opcode: opcodes::OP_RETURN,
                    args: vec![],
                },
            ]
        };

        let mut code = Vec::new();
        code.extend(make_fn(1, 1, 0, 2)); // 0: main/0
        code.extend(make_fn(3, 2, 1, 4)); // 1: my_nif/1
        code.extend(make_fn(5, 3, 0, 6)); // 2: my_onload/0
        code.extend(make_fn(7, 4, 0, 8)); // 3: dead/0
        code.push(BeamInstr {
            opcode: opcodes::OP_INT_CODE_END,
            args: vec![],
        });

        let mut m = empty_test_module(
            "hooks_test",
            vec![
                "hooks_test".into(),
                "main".into(),
                "my_nif".into(),
                "my_onload".into(),
                "dead".into(),
            ],
        );
        m.nifs = vec![(2, 1)];
        m.on_load = Some((3, 0));
        m.code = code;
        m.function_count = 4;
        m.label_count = 9;

        // Mask asks to keep only main/0; -nifs and -on_load must still be retained.
        let removed =
            crate::treeshake::prune_beam_module_functions(&mut m, &[true, false, false, false]);
        assert_eq!(removed, 1, "only dead/0 should actually be pruned");
        assert_eq!(m.function_count, 3);
        let retained_atoms: Vec<u32> = m
            .code
            .iter()
            .filter(|ins| ins.opcode == opcodes::OP_FUNC_INFO)
            .map(|ins| match ins.args[1] {
                BeamArg::Atom(a) => a,
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(retained_atoms, vec![1, 2, 3]);
    }

    #[test]
    fn prune_beam_module_functions_updates_module_info_exports_reflection() {
        let raw = include_bytes!("../tests/e2e_fixtures/entry_stubs.beam");
        let full = decode_beam(raw).unwrap();
        let nf = full.function_count as usize;
        let mut mask = vec![false; nf];
        mask[0] = true;

        let (prog, reflections, pruned) =
            module_reflection::decode_with_func_masks(&[raw.as_slice()], Some(&[Some(mask)]), None)
                .expect("decode_with_func_masks must succeed");
        assert!(pruned > 0);
        assert_eq!(prog.modules.len(), 1);
        assert_eq!(reflections.len(), 1);

        // Surviving module.exports (the source of `module_info(exports)`) must retain
        // `module_info/0,1` and drop pruned exports, and lifted SSA exports must match.
        let m = &prog.modules[0];
        let export_names: Vec<(&str, u32)> = m
            .exports
            .iter()
            .map(|e| (m.atoms[e.fun_atom as usize].as_str(), e.arity))
            .collect();
        assert!(export_names.contains(&("module_info", 0)));
        assert!(export_names.contains(&("module_info", 1)));
        assert!(
            m.exports.len() < full.exports.len(),
            "pruned exports must be removed from BeamModule::exports before reflection"
        );
        let ssa = beamc_core::ssa::lift_program(&prog).expect("pruned module must lift");
        assert_eq!(
            ssa.exports.len(),
            m.exports.len(),
            "lifted export table (used by module_info(exports)) must match post-prune exports"
        );
    }

    #[test]
    fn prune_beam_module_functions_matches_scan_functions_boundaries() {
        use beamc_core::beam::{opcodes, BeamArg, BeamInstr};

        // Interleave OP_LINE / OP_EXECUTABLE_LINE / OP_DEBUG_LINE between OP_LABEL and
        // OP_FUNC_INFO to verify prune_beam_module_functions matches
        // beamc_core::ssa::program::scan_functions boundary rules.
        let mut m = empty_test_module(
            "boundary_test",
            vec!["boundary_test".into(), "keep_fn".into(), "drop_fn".into()],
        );
        m.code = vec![
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(1)],
            },
            BeamInstr {
                opcode: opcodes::OP_LINE,
                args: vec![BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_EXECUTABLE_LINE,
                args: vec![BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_FUNC_INFO,
                args: vec![BeamArg::Atom(0), BeamArg::Atom(1), BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(2)],
            },
            BeamInstr {
                opcode: opcodes::OP_MOVE,
                args: vec![BeamArg::LiteralInt(0), BeamArg::XReg(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_RETURN,
                args: vec![],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(3)],
            },
            BeamInstr {
                opcode: opcodes::OP_DEBUG_LINE,
                args: vec![
                    BeamArg::Atom(0),
                    BeamArg::Unsigned(0),
                    BeamArg::Unsigned(0),
                    BeamArg::Unsigned(0),
                ],
            },
            BeamInstr {
                opcode: opcodes::OP_FUNC_INFO,
                args: vec![BeamArg::Atom(0), BeamArg::Atom(2), BeamArg::Unsigned(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_LABEL,
                args: vec![BeamArg::Unsigned(4)],
            },
            BeamInstr {
                opcode: opcodes::OP_MOVE,
                args: vec![BeamArg::LiteralInt(1), BeamArg::XReg(0)],
            },
            BeamInstr {
                opcode: opcodes::OP_RETURN,
                args: vec![],
            },
            BeamInstr {
                opcode: opcodes::OP_INT_CODE_END,
                args: vec![],
            },
        ];
        m.function_count = 2;
        m.label_count = 5;

        let ssa_before = beamc_core::ssa::lift_program(&beam::BeamProgram {
            modules: vec![m.clone()],
        })
        .expect("unpruned module with line opcodes must lift");
        assert_eq!(ssa_before.functions.len(), 2);

        let removed = crate::treeshake::prune_beam_module_functions(&mut m, &[true, false]);
        assert_eq!(removed, 1);
        let ssa_after = beamc_core::ssa::lift_program(&beam::BeamProgram { modules: vec![m] })
            .expect("pruned module with line opcodes must lift cleanly");
        assert_eq!(ssa_after.functions.len(), 1);
    }

    #[test]
    fn compile_beams_cas_func_masks_affects_cache_key() {
        let raw = include_bytes!("../tests/e2e_fixtures/entry_stubs.beam");
        let full = decode_beam(raw).unwrap();
        let nf = full.function_count as usize;
        let mut mask = vec![false; nf];
        mask[0] = true;

        let dir = std::env::temp_dir().join(format!(
            "beamc-cas-fm-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cas = cas::Cas::open(&dir).expect("open temp CAS");
        let slices = [raw.as_slice()];

        let (obj_full, sum_full) = compile_beams_cas_timed_with_func_masks(
            &slices,
            Target::LinuxX86_64,
            false,
            &cas,
            b"",
            true,
            None,
            &mut Timings::default(),
        )
        .expect("full compile");
        assert!(!sum_full.program_hit);
        assert_eq!(sum_full.pruned_functions, 0);

        // Same raw bytes & empty program_salt, but non-empty func_masks: MUST miss CAS.
        let masks = [Some(mask)];
        let (obj_pruned, sum_pruned) = compile_beams_cas_timed_with_func_masks(
            &slices,
            Target::LinuxX86_64,
            false,
            &cas,
            b"",
            true,
            Some(&masks),
            &mut Timings::default(),
        )
        .expect("pruned compile");
        assert!(
            !sum_pruned.program_hit,
            "different func_masks must not collide with unmasked CAS entry"
        );
        assert!(sum_pruned.pruned_functions > 0);
        assert_ne!(obj_full, obj_pruned);

        // Repeating with identical func_masks MUST hit CAS.
        let (obj_pruned_hit, sum_hit) = compile_beams_cas_timed_with_func_masks(
            &slices,
            Target::LinuxX86_64,
            false,
            &cas,
            b"",
            true,
            Some(&masks),
            &mut Timings::default(),
        )
        .expect("pruned repeat");
        assert!(sum_hit.program_hit);
        assert_eq!(obj_pruned_hit, obj_pruned);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn standalone_pruning_retains_original_entries_and_remaps_live_edges() {
        let raw = include_bytes!("../tests/e2e_fixtures/entry_stubs.beam");
        let mut module = decode_beam(raw).unwrap();
        let closure = module.funs[0];
        let nif = module.exports.iter().find(|f| f.arity == 1).unwrap();
        let closure_name = module.atoms[closure.fun_atom as usize].clone();
        let nif_name = module.atoms[nif.fun_atom as usize].clone();
        module.nifs.push((nif.fun_atom, nif.arity));

        let mut prog = SsaProgram {
            atom_table: vec![
                module.name.clone(),
                "main".into(),
                "dead_a".into(),
                "dead_b".into(),
                closure_name,
                "capture".into(),
                "boot".into(),
                nif_name,
                "inventory_only".into(),
            ],
            exports: vec![(0, 1, 0, FuncId(2))],
            on_load: vec![FuncId(5)],
            ..SsaProgram::default()
        };
        let tail = |callee| SsaTerm::TailCallDirect {
            callee: FuncId(callee),
            args: vec![],
        };
        let ret = || SsaTerm::Return(vec![]);
        for (id, (module, name, arity, term)) in [
            (0, 2, 0, tail(1)),
            (0, 3, 0, tail(0)),
            (0, 1, 0, tail(5)),
            (0, 4, closure.arity as u16, ret()),
            (0, 5, 0, ret()),
            (0, 6, 0, ret()),
            (0, 7, 1, ret()),
            (8, 1, 0, ret()),
        ]
        .into_iter()
        .enumerate()
        {
            prog.functions.push(SsaFunction {
                id: FuncId(id as u32),
                mod_atom: module,
                fun_atom: name,
                arity,
                conv: CallConv::Boxed,
                param_types: vec![],
                ret_types: vec![],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: vec![],
                    instrs: vec![],
                    term,
                }],
                val_types: vec![],
            });
        }
        let main = &mut prog.functions[2].blocks[0];
        main.instrs.push(SsaInstr::CallDirect {
            dsts: vec![],
            callee: FuncId(5),
            args: vec![],
            exc: None,
        });
        main.instrs.push(SsaInstr::MakeFun {
            dst: ValId(0),
            callee: FuncId(4),
            free: vec![],
        });

        let entries = extract_original_entries(&beam::BeamProgram {
            modules: vec![module],
        });
        prune_unreachable_functions(&mut prog, &entries);
        assert_eq!(
            prog.functions
                .iter()
                .map(|f| (f.id.0, f.mod_atom, f.fun_atom))
                .collect::<Vec<_>>(),
            [
                (0, 0, 1),
                (1, 0, 4),
                (2, 0, 5),
                (3, 0, 6),
                (4, 0, 7),
                (5, 8, 1)
            ],
        );
        assert_eq!(prog.exports, [(0, 1, 0, FuncId(0))]);
        assert_eq!(prog.on_load, [FuncId(3)]);
        let main = &prog.functions[0].blocks[0];
        assert!(matches!(
            main.instrs[0],
            SsaInstr::CallDirect {
                callee: FuncId(3),
                ..
            }
        ));
        assert!(matches!(
            main.instrs[1],
            SsaInstr::MakeFun {
                callee: FuncId(2),
                ..
            }
        ));
        assert_eq!(main.term, tail(3));
    }
}

/// Pack namespace of the per-function IRC witnesses.
pub const IRC_PACK: &str = "irc";

/// IRC-witness CAS layer. Runs `beamc_oracle::regalloc::allocate_function` behind a
/// content-addressed store keyed by `(target, canonical_func_bytes)`; a serialized
/// `FuncRegAllocWitness` lands in the store on miss and is reused on every future build
/// whose post-V3 SSA for that function hashes the same.
///
/// IRC is purely per-function and deterministic, so cache correctness reduces to
/// canonical-byte equality: this is exactly what Neon called out as the right core CAS
/// for closed-world incremental rebuilds. Returns `(witnesses, hits, misses)`.
pub fn allocate_all_cached(
    prog: &SsaProgram,
    target: Target,
    cache: &cas::Cas,
) -> Result<(Vec<FuncRegAllocWitness>, usize, usize), CompileError> {
    pipeline::certified_cache_check(true)?;
    let pack = cas::Pack::load(cache, IRC_PACK);
    let r = allocate_all_packed(prog, target, &pack)?;
    let _ = pack.flush();
    Ok(r)
}

/// `allocate_all_cached` against an already loaded IRC pack (new witnesses are recorded in
/// it; the caller flushes it).
pub fn allocate_all_packed(
    prog: &SsaProgram,
    target: Target,
    cache: &cas::Pack,
) -> Result<(Vec<FuncRegAllocWitness>, usize, usize), CompileError> {
    pipeline::certified_cache_check(true)?;
    let n = prog.functions.len();
    if n == 0 {
        return Ok((Vec::new(), 0, 0));
    }
    let hits = AtomicUsize::new(0);
    let misses = AtomicUsize::new(0);
    type Slot = Mutex<Option<FuncRegAllocWitness>>;
    let slots: Vec<Slot> = (0..n).map(|_| Mutex::new(None)).collect();
    let cursor = AtomicUsize::new(0);
    // One worker per core, capped at the function count; no nested parallelism (IRC itself
    // is single-threaded per function, so outer × inner saturation is avoided).
    let threads = std::thread::available_parallelism()
        .map(|t| t.get())
        .unwrap_or(1)
        .min(n.max(1));
    beamc_oracle::parallel::broadcast(threads, &|| loop {
                let i = cursor.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let f = &prog.functions[i];
                let key = incremental::func_regalloc_key(target, f);
                let cached = cache
                    .get(&key)
                    .and_then(|bytes| incremental::decode_regalloc_witness(bytes, f.id));
                let witness = match cached {
                    Some(w) => {
                        hits.fetch_add(1, Ordering::Relaxed);
                        w
                    }
                    None => {
                        let (w, _) = beamc_oracle::regalloc::allocate_function(f, target);
                        cache.put(key, incremental::encode_regalloc_witness(&w));
                        misses.fetch_add(1, Ordering::Relaxed);
                        w
                    }
                };
                *slots[i].lock().unwrap() = Some(witness);
            });
    let out: Vec<FuncRegAllocWitness> = slots
        .into_iter()
        .map(|m| m.into_inner().unwrap().expect("every worker filled its slot"))
        .collect();
    Ok((out, hits.load(Ordering::Relaxed), misses.load(Ordering::Relaxed)))
}

/// Summary of a closed-world CAS-assisted build: whole-program object hit, and the IRC
/// per-function hit/miss count on the full-compile fallback path.
#[derive(Debug, Default, Clone)]
pub struct CacheSummary {
    /// `true` if the whole-program object was served straight from the cache (no V3, no
    /// IRC, no encode ran).
    pub program_hit: bool,
    /// Per-function IRC hit count on the full-compile path.
    pub irc_hits: usize,
    /// Per-function IRC miss count on the full-compile path.
    pub irc_misses: usize,
    pub total_functions: usize,
    /// Actual number of dead functions pruned by `prune_beam_module_functions` (0 on cache hit).
    pub pruned_functions: usize,
    /// Per-function V3 CAS counts on the full-compile path (Track 11B).
    pub v3: V3CacheStats,
}

/// Compile a closed-world program with the CAS. On an untouched program, the whole-program
/// object is returned straight from the CAS (sub-second rebuild); on a miss, the full
/// pipeline runs with per-function IRC hits from the CAS and the resulting object goes
/// back into the whole-program slot. One single-file closed-world object out, always
/// linkable (one atom table, one export table, no duplicated globals).
pub fn compile_beams_cas(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
    program_salt: &[u8],
) -> Result<(Vec<u8>, CacheSummary), String> {
    compile_beams_cas_timed(raw, target, use_oracle, cache, program_salt, &mut Timings::default())
}

/// `compile_beams_cas` with each stage timed into `t`.
pub fn compile_beams_cas_timed(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
    program_salt: &[u8],
    t: &mut Timings,
) -> Result<(Vec<u8>, CacheSummary), String> {
    compile_beams_cas_timed_with_options(raw, target, use_oracle, cache, program_salt, true, t)
}

/// Whole-program cache key of `raw` compiled for `target` under `program_salt`.
pub fn program_cache_key(
    raw: &[&[u8]],
    target: Target,
    emit_cabi_wrappers: bool,
    program_salt: &[u8],
) -> cas::CacheKey {
    let keys: Vec<cas::CacheKey> = raw
        .iter()
        .map(|m| cas::module_key(target, m, b""))
        .collect();
    // Output policy changes whole-program objects, but per-function code is shared.
    let mut salt = Vec::with_capacity(1 + program_salt.len());
    salt.push(u8::from(emit_cabi_wrappers));
    salt.extend_from_slice(program_salt);
    cas::program_key(target, &keys, &salt)
}

pub fn compile_beams_cas_timed_with_options(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
    program_salt: &[u8],
    emit_cabi_wrappers: bool,
    t: &mut Timings,
) -> Result<(Vec<u8>, CacheSummary), String> {
    compile_beams_cas_timed_with_func_masks(
        raw,
        target,
        use_oracle,
        cache,
        program_salt,
        emit_cabi_wrappers,
        None,
        t,
    )
}

/// Append a deterministic encoding of `func_masks` to a whole-program CAS salt so builds
/// with different per-function pruning masks never collide in the cache.
pub fn encode_func_masks_salt(func_masks: Option<&[Option<Vec<bool>>]>, out: &mut Vec<u8>) {
    let Some(masks) = func_masks else {
        return;
    };
    out.extend_from_slice(b";fm=");
    for mask in masks {
        match mask {
            None => out.push(b'*'),
            Some(bits) => {
                out.push(b'[');
                out.extend_from_slice(&(bits.len() as u32).to_le_bytes());
                let mut byte = 0u8;
                for (bi, &b) in bits.iter().enumerate() {
                    if b {
                        byte |= 1u8 << (bi & 7);
                    }
                    if (bi & 7) == 7 {
                        out.push(byte);
                        byte = 0;
                    }
                }
                if !bits.len().is_multiple_of(8) {
                    out.push(byte);
                }
                out.push(b']');
            }
        }
    }
}

/// Inputs that uniquely determine the result of a `--tree-shake` build before running
/// `tree_shake_beams`, allowing 0-change warm rebuilds to short-circuit tree-shaking.
pub struct PreTreeShakeKeyInputs<'a, T = Target> {
    pub raw_beams: &'a [&'a [u8]],
    pub target: T,
    pub wasm_stress_gc: bool,
    pub wasm_tier: beamc_wasm::Tier,
    pub prune_functions: bool,
    pub entry: Option<(&'a str, &'a str, u16)>,
    pub default_entry: Option<(&'a str, u16)>,
    pub keep_modules: &'a [String],
    pub app_roots: &'a [String],
    pub keep_apps: &'a [String],
    pub boot_etf: &'a [Vec<u8>],
    pub use_oracle: bool,
    pub emit_cabi_wrappers: bool,
    pub defer_on_load: bool,
    pub native_inputs: bool,
    pub strip_exec_symbols: bool,
    /// [`Bundle::cache_salt`] of what the executable carries (empty: nothing).
    pub bundle: &'a [u8],
}

/// Content-addressed key for a `--tree-shake` whole-program object computed directly from
/// raw `.beam` inputs, resolved app roots, `.boot` payloads, and compiler/tree-shake flags.
/// Preserves input `.beam` order (which governs `-on_load` ordering).
pub fn pre_treeshake_cache_key<T: Into<target::BuildTarget> + Copy>(
    inputs: &PreTreeShakeKeyInputs<'_, T>,
) -> cas::CacheKey {
    let beam_digests: Vec<[u8; 32]> =
        crate::pipeline::par_map(inputs.raw_beams, |_, b| cas::Sha256::digest(b));
    let mut h = cas::Sha256::new();
    let mut feed = |part: &[u8]| {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    };
    feed(cas::CACHE_SCHEMA.as_bytes());
    feed(b"pre-treeshake-v2");
    feed(crate::backend_cache::build_id());
    let target = inputs.target.into();
    feed(target.object_tag().as_bytes());
    feed(&[
        u8::from(inputs.prune_functions),
        u8::from(inputs.use_oracle),
        u8::from(inputs.emit_cabi_wrappers),
        u8::from(inputs.defer_on_load),
        u8::from(inputs.native_inputs),
        u8::from(inputs.strip_exec_symbols),
        u8::from(inputs.wasm_stress_gc),
    ]);
    if target.is_wasm() {
        feed(&[inputs.wasm_tier as u8]);
    }
    match inputs.entry {
        Some((m, f, a)) => {
            feed(b"entry");
            feed(m.as_bytes());
            feed(f.as_bytes());
            feed(&a.to_le_bytes());
        }
        None => feed(b"no-entry"),
    }
    match inputs.default_entry {
        Some((m, a)) => {
            feed(b"default");
            feed(m.as_bytes());
            feed(&a.to_le_bytes());
        }
        None => feed(b"no-default"),
    }
    feed(&(inputs.keep_modules.len() as u64).to_le_bytes());
    for pat in inputs.keep_modules {
        feed(pat.as_bytes());
    }
    feed(&(inputs.app_roots.len() as u64).to_le_bytes());
    for root in inputs.app_roots {
        feed(root.as_bytes());
    }
    feed(&(inputs.keep_apps.len() as u64).to_le_bytes());
    for app in inputs.keep_apps {
        feed(app.as_bytes());
    }
    feed(&(inputs.boot_etf.len() as u64).to_le_bytes());
    for boot in inputs.boot_etf {
        let d = cas::Sha256::digest(boot);
        feed(&d);
    }
    if !inputs.bundle.is_empty() {
        feed(b"bundle");
        feed(inputs.bundle);
    }
    feed(&(beam_digests.len() as u64).to_le_bytes());
    for d in &beam_digests {
        h.update(d);
    }
    cas::CacheKey(h.finish())
}

#[allow(clippy::too_many_arguments)]
pub fn compile_beams_cas_timed_with_func_masks(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
    program_salt: &[u8],
    emit_cabi_wrappers: bool,
    func_masks: Option<&[Option<Vec<bool>>]>,
    t: &mut Timings,
) -> Result<(Vec<u8>, CacheSummary), String> {
    compile_beams_cas_timed_with_func_masks_and_decoded(
        raw,
        target,
        use_oracle,
        cache,
        program_salt,
        emit_cabi_wrappers,
        func_masks,
        None,
        t,
    )
}

/// Like [`compile_beams_cas_timed_with_func_masks`], accepting optional `predecoded`
/// [`BeamModule`]s from [`treeshake::tree_shake_beams_with_decoded`] to avoid decoding kept
/// modules twice.
///
/// When `predecoded` is `Some(modules)`, `modules` must align 1:1 in length and order with `raw`
/// (each `modules[i]` decoded from `raw[i]`).
#[allow(clippy::too_many_arguments)]
pub fn compile_beams_cas_timed_with_func_masks_and_decoded(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
    program_salt: &[u8],
    emit_cabi_wrappers: bool,
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
    t: &mut Timings,
) -> Result<(Vec<u8>, CacheSummary), String> {
    fbip_stats_path(true).map_err(|e| e.message)?;
    let mut salted = program_salt.to_vec();
    encode_func_masks_salt(func_masks, &mut salted);
    let program_key = program_cache_key(raw, target, emit_cabi_wrappers, &salted);
    // With a fail-closed validator on, a cached whole-program object is not reused: it was not
    // validated in this build (it is still written back below).
    let reuse = !pipeline::fresh_build_required();
    if let Some(bytes) = cache.get_checked(&program_key).filter(|_| reuse) {
        if let Some(pre) = predecoded {
            drop_in_background(pre);
        }
        pipeline::gate_report_cached_object(Some(target), "program");
        t.mark("cas.program_lookup");
        return Ok((
            bytes,
            CacheSummary {
                program_hit: true,
                ..Default::default()
            },
        ));
    }
    t.mark("cas.program_lookup");
    let (built, flushes) = compile_beams_deferred(
        raw,
        target,
        use_oracle,
        Some(cache),
        false,
        emit_cabi_wrappers,
        func_masks,
        predecoded,
        &Islands::default(),
        t,
    )
    .map_err(|e| {
        if e.stage == "decode" || e.stage.starts_with("beam") {
            format!("decode: {}", e.message)
        } else {
            format!("compile [{}]: {}", e.stage, e.message)
        }
    })?;
    let (irc_hits, irc_misses, total_functions, pruned_functions) = (
        built.irc_hits,
        built.irc_misses,
        built.ssa_functions,
        built.pruned_functions,
    );
    let bytes = write_object_with(&built.program, built.certified.as_ref())?;
    t.mark("write_object");
    // A whole-program optimizer fallback (warned about) is not cached as a program hit: the
    // next build runs the optimizer, and warns, again.
    if !built.v3.opt_fell_back {
        let _ = cache.put_checked(&program_key, &bytes);
    }
    for h in flushes {
        let _ = h.join();
    }
    t.mark("cas.store");
    Ok((
        bytes,
        CacheSummary {
            program_hit: false,
            irc_hits,
            irc_misses,
            total_functions,
            pruned_functions,
            v3: built.v3,
        },
    ))
}

pub fn parse_target(s: &str) -> Option<Target> {
    target::BuildTarget::parse(s).and_then(target::BuildTarget::core_target)
}

pub fn object_extension(_t: Target) -> &'static str {
    "o"
}

// ---------------------------------------------------------------------------------------------
// Standalone executable startup glue.
// ---------------------------------------------------------------------------------------------

pub use beamc_core::abi_names::{PROGRAM_DESC_MAGIC, PROGRAM_DESC_SYMBOL};

/// Symbols (in order) whose addresses follow `{magic, text_len}` in `beamc_program_desc`.
/// Layout (all u64, matching `beamrt::exports::ProgramDesc`):
/// `magic, text_len, code_start, atom_table, export_table, record_table, stackmap_table,
/// pcln_table, on_load_table, prim_table, literals, xret, entry_xentry, entry_arity,
/// bif_families, bundle` (`entry_arity` 0: `mod:fun()`; 1: `mod:fun(Argv)` with the
/// command-line arguments as a list of strings; `bif_families`, present with
/// `PROGRAM_DESC_FLAG_BIF_FAMILIES` in the magic: the `beamc_bif_families` table; `bundle`,
/// present with `PROGRAM_DESC_FLAG_BUNDLE`: the `BundleDesc` of a non-empty [`Bundle`]).
pub const PROGRAM_DESC_TABLES: [&str; 10] = [
    abi::SYM_CODE_START,
    abi::SYM_ATOM_TABLE,
    abi::SYM_EXPORT_TABLE,
    abi::SYM_RECORD_TABLE,
    abi::SYM_STACKMAP_TABLE,
    abi::SYM_PCLN_TABLE,
    abi::SYM_ON_LOAD_TABLE,
    abi::SYM_PRIM_TABLE,
    abi::SYM_LITERALS,
    abi::SYM_XRET,
];

/// x-entry symbol (`beamx__…`) of the exported function `module:function/arity`.
pub fn entry_xentry_symbol(
    p: &CompiledProgram,
    module: &str,
    function: &str,
    arity: u16,
) -> Result<String, String> {
    let atom = |s: &str| p.atom_table.iter().position(|a| a == s).map(|i| i as u32);
    let (m, f) = match (atom(module), atom(function)) {
        (Some(m), Some(f)) => (m, f),
        _ => {
            return Err(format!(
                "entry {module}:{function}/{arity} is not part of the program"
            ))
        }
    };
    let func = p
        .funcs
        .iter()
        .find(|c| {
            c.mod_atom == m
                && c.fun_atom == f
                && c.arity == arity
                && p.symbols.iter().any(|d| d.global && d.name == c.symbol)
        })
        .ok_or_else(|| format!("entry {module}:{function}/{arity} is not an exported function"))?;
    let x = format!("beamx{}", &func.symbol[4..]);
    if !p.symbols.iter().any(|d| d.name == x) {
        return Err(format!("entry {module}:{function}/{arity} has no x-entry"));
    }
    Ok(x)
}

/// Symbols of the runtime BIF families a program with this atom table can call
/// (`beamc_core::abi_names::bif_family`). Module families match the module atom and
/// control families match the BIF name. Atom sources retain every family but beamc's own.
pub fn bif_families(atoms: &[String]) -> Vec<&'static str> {
    select_bif_families(|name| atoms.iter().any(|a| a == name), false).0
}

fn select_bif_families(
    has_atom: impl Fn(&str) -> bool,
    native_inputs: bool,
) -> (Vec<&'static str>, bool) {
    use beamc_core::abi_names::bif_family::{ATOM_SOURCES, FAMILIES, LOAD_NIF_FAMILY_SYMBOL};
    // A native input can introduce atoms, even when the BEAM inputs cannot.
    let all = native_inputs || ATOM_SOURCES.iter().any(|name| has_atom(name));
    let mut exports_nifs = all;
    let mut families = Vec::new();
    for family in FAMILIES {
        if (all && !family.internal) || has_atom(family.module) {
            families.push(family.symbol);
            exports_nifs |= family.preloaded_nif;
        }
    }
    for &(symbol, names) in CONTROL_BIF_FAMILIES {
        if all || names.iter().copied().any(&has_atom) {
            families.push(symbol);
        }
    }
    if exports_nifs {
        families.push(LOAD_NIF_FAMILY_SYMBOL);
    }
    (families, exports_nifs)
}

macro_rules! control_family_names {
    ($( $family:ident, $symbol:literal; $( $m:literal : $n:literal / $a:literal => $f:path ),+ $(,)? );+ $(;)?) => {
        const CONTROL_BIF_FAMILIES: &[(&str, &[&str])] = &[
            $( ($symbol, &[$($n),+]), )+
        ];
    };
}

beamc_core::control_bif_families!(control_family_names, crate);

fn align_vec(v: &mut Vec<u8>, a: usize, fill: u8) {
    while !v.len().is_multiple_of(a) {
        v.push(fill);
    }
}

/// Appends the standalone-executable startup glue to `p`: the read-only program descriptor
/// `beamc_program_desc` (absolute pointers to every compiled table, `beamc_xret` and the
/// entry x-entry) and a tiny C `main(argc, argv)` that tail-calls
/// `beamrt_entry_main(argc, argv, &beamc_program_desc)`. Nothing else (no C stub) is linked.
pub fn append_entry_glue(
    p: &mut CompiledProgram,
    entry_xentry: &str,
    entry_arity: u16,
) -> Result<(), String> {
    append_entry_glue_for_link(p, entry_xentry, entry_arity, false).map(|_| ())
}

/// Appends startup glue and reports whether the linker must export the full NIF API.
/// `native_inputs` conservatively retains all families for caller-supplied native objects.
pub fn append_entry_glue_for_link(
    p: &mut CompiledProgram,
    entry_xentry: &str,
    entry_arity: u16,
    native_inputs: bool,
) -> Result<bool, String> {
    append_entry_glue_with_bundle(p, entry_xentry, entry_arity, native_inputs, &Bundle::default())
}

/// What a standalone executable carries besides its compiled code, described to the
/// runtime by the descriptor's `BundleDesc` (`beamc_core::abi_names::tables`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bundle {
    /// Library names of the static NIF libraries among the link inputs: `<name>_nif_init`
    /// is referenced from the bundle, which links the library in (also out of an archive)
    /// and lets `erlang:load_nif/2` find it. No constructor or registration call is needed.
    pub static_nifs: Vec<String>,
    /// Applications compiled into the executable: `code:lib_dir/1` and `code:priv_dir/1`
    /// name their directory under the bundle root when no release on disk has them.
    pub apps: Vec<String>,
    /// The read-only file tree (`--embed`): `prim_file` answers for these paths under the
    /// bundle root from the executable itself, and an application with files here has its
    /// directory here whatever is on disk.
    pub files: Vec<EmbeddedFile>,
    /// Arguments OTP's `init` is given before the command line's own (`--boot-arg`), in
    /// the order given: for an executable whose entry is `init:boot/1`.
    pub boot_args: Vec<String>,
    /// The modules that run only in a scope of their own (`--island`).
    pub islands: Islands,
}

/// A file of the bundle's tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmbeddedFile {
    /// Relative to the bundle root: `lib/<app>/priv/...`.
    pub path: String,
    pub data: Vec<u8>,
}

impl Bundle {
    pub fn is_empty(&self) -> bool {
        self.static_nifs.is_empty()
            && self.apps.is_empty()
            && self.files.is_empty()
            && self.boot_args.is_empty()
            && self.islands.is_empty()
    }

    /// Sorted and without duplicate names, so equal bundles give equal objects. Two files
    /// at one path, or a file where another path needs a directory, are an error.
    pub fn normalize(&mut self) -> Result<(), String> {
        for names in [&mut self.static_nifs, &mut self.apps] {
            names.sort();
            names.dedup();
        }
        self.files.sort_by(|a, b| a.path.cmp(&b.path));
        // Sorted, a path's directory conflict need not be its neighbour (`a`, `a.b`, `a/c`).
        let paths: FastSet<&str> = self.files.iter().map(|f| f.path.as_str()).collect();
        if paths.len() != self.files.len() {
            let twice = self.files.windows(2).find(|pair| pair[0].path == pair[1].path);
            let path = twice.map_or("", |pair| pair[0].path.as_str());
            return Err(format!("--embed: two files for {path}"));
        }
        for file in &self.files {
            let mut parent = file.path.as_str();
            while let Some((directory, _)) = parent.rsplit_once('/') {
                if paths.contains(directory) {
                    return Err(format!(
                        "--embed: {directory} is a file, and a directory for {}",
                        file.path
                    ));
                }
                parent = directory;
            }
        }
        Ok(())
    }

    /// Bytes that determine the bundle, for cache keys. Empty for an empty bundle.
    pub fn cache_salt(&self) -> Vec<u8> {
        let mut salt = Vec::new();
        if self.is_empty() {
            return salt;
        }
        for (tag, names) in [(b'n', &self.static_nifs), (b'a', &self.apps)] {
            for name in names {
                salt.push(tag);
                salt.extend_from_slice(&(name.len() as u64).to_le_bytes());
                salt.extend_from_slice(name.as_bytes());
            }
        }
        for file in &self.files {
            salt.push(b'f');
            salt.extend_from_slice(&(file.path.len() as u64).to_le_bytes());
            salt.extend_from_slice(file.path.as_bytes());
            salt.extend_from_slice(&cas::Sha256::digest(&file.data));
        }
        for arg in &self.boot_args {
            salt.push(b'b');
            salt.extend_from_slice(&(arg.len() as u64).to_le_bytes());
            salt.extend_from_slice(arg.as_bytes());
        }
        salt.extend(self.islands.cache_salt());
        salt
    }
}

/// The modules `{modules, [...]}` of an `.app` file lists (a light scan: the names up to
/// the list's closing bracket, unquoted).
fn app_modules(source: &str) -> Vec<String> {
    let mut rest = source;
    while let Some(at) = rest.find("modules") {
        let before = rest[..at].trim_end();
        let after = rest[at + "modules".len()..].trim_start();
        rest = &rest[at + "modules".len()..];
        if !before.ends_with('{') {
            continue;
        }
        let Some(list) = after
            .strip_prefix(',')
            .and_then(|after| after.trim_start().strip_prefix('['))
        else {
            continue;
        };
        let Some(end) = list.find(']') else {
            continue;
        };
        return list[..end]
            .split(',')
            .map(|name| name.trim().trim_matches('\'').to_owned())
            .filter(|name| !name.is_empty())
            .collect();
    }
    Vec::new()
}

/// The applications compiled in: those whose `<app>.app` lies beside an input `.beam` and
/// lists at least one of the input modules (an `.app` that only shares a directory with
/// the inputs is not part of the program).
pub fn sibling_apps(inputs: &[std::path::PathBuf]) -> Vec<String> {
    sibling_app_files(inputs)
        .into_iter()
        .map(|(app, _)| app)
        .collect()
}

/// [`sibling_apps`] with each application's `.app` file, sorted by name. Of two files for
/// one application the first in path order is kept.
pub fn sibling_app_files(inputs: &[std::path::PathBuf]) -> Vec<(String, std::path::PathBuf)> {
    let modules: FastSet<&str> = inputs
        .iter()
        .filter_map(|input| input.file_stem()?.to_str())
        .collect();
    let mut dirs: Vec<&std::path::Path> = inputs.iter().filter_map(|p| p.parent()).collect();
    dirs.sort();
    dirs.dedup();
    let mut apps = Vec::new();
    for dir in dirs {
        let dir = if dir.as_os_str().is_empty() {
            std::path::Path::new(".")
        } else {
            dir
        };
        let Ok(entries) = std::fs::read_dir(dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().is_none_or(|ext| ext != "app") {
                continue;
            }
            let Some(app) = path.file_stem().and_then(|stem| stem.to_str()) else {
                continue;
            };
            let Ok(source) = std::fs::read_to_string(&path) else {
                continue;
            };
            if app_modules(&source)
                .iter()
                .any(|module| modules.contains(module.as_str()))
            {
                apps.push((app.to_owned(), path));
            }
        }
    }
    apps.sort();
    apps.dedup_by(|later, first| later.0 == first.0);
    apps
}

/// The directory of an application under the bundle root's `lib/`, named as on disk when
/// its `.app` file lies in `<app>[-<vsn>]/ebin/` (an OTP release's boot script names
/// `$ROOT/lib/<app>-<vsn>/ebin`), else after the application.
fn bundle_app_dir(app: &str, app_file: &std::path::Path) -> String {
    app_file
        .parent()
        .filter(|ebin| ebin.file_name().is_some_and(|name| name == "ebin"))
        .and_then(|ebin| ebin.parent()?.file_name()?.to_str())
        .filter(|dir| {
            dir.strip_prefix(app).is_some_and(|rest| {
                rest.is_empty()
                    || rest
                        .strip_prefix('-')
                        .is_some_and(|vsn| vsn.starts_with(|c: char| c.is_ascii_digit()))
            })
        })
        .unwrap_or(app)
        .to_owned()
}

/// The bundle's file tree, laid out as an OTP release so that the stock `init`, code
/// server and application controller find in the executable what they read from a
/// release on disk:
///
/// * `lib/<app>[-<vsn>]/ebin/<app>.app` for each application compiled in (`app_files`),
///   and for each application a `--keep-boot` script loads: the `.app` file beside the
///   inputs when there is one, else the specification the script carries;
/// * `lib/<app>[-<vsn>]/priv/...` for each `--embed <app>/priv=<dir>` (`embeds`),
/// * `bin/<name>.boot` for each `--keep-boot` script (`boots`); the first is also
///   `bin/start.boot`, the script `init` boots when none is named.
///
/// The tree is then an OTP root for every script: each `$ROOT/lib/<dir>/ebin` a script's
/// `{path, ...}` names is there, or the build fails.
///
/// Returns the applications named, the files (not yet sorted) and each application's
/// directory under `lib/` (the one place that decides it, see [`on_load_objects`]).
pub fn bundle_tree(
    app_files: &[(String, std::path::PathBuf)],
    embeds: &[(String, std::path::PathBuf)],
    boots: &[std::path::PathBuf],
) -> Result<BundleTree, String> {
    let read = |path: &std::path::Path| {
        std::fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))
    };
    let mut boot_names: Vec<&str> = Vec::new();
    for boot in boots {
        let name = boot
            .file_name()
            .and_then(|name| name.to_str())
            .ok_or_else(|| format!("--keep-boot: {} has no UTF-8 file name", boot.display()))?;
        if boot_names.contains(&name) {
            return Err(format!(
                "--keep-boot: two scripts named {name} (the second is {})",
                boot.display()
            ));
        }
        boot_names.push(name);
    }
    let mut scripts = Vec::with_capacity(boots.len());
    for boot in boots {
        let data = read(boot)?;
        let script = boot_apps::boot_script(&data)
            .map_err(|e| format!("--keep-boot {}: {e}", boot.display()))?;
        scripts.push((data, script));
    }
    let boot_app = |app: &str| {
        scripts
            .iter()
            .find_map(|(_, script)| script.apps.iter().find(|boot_app| boot_app.name == app))
    };
    let mut apps = Vec::new();
    let mut files = Vec::new();
    let mut dirs: FastMap<&str, String> = FastMap::default();
    for (app, file) in app_files {
        if dirs.contains_key(app.as_str()) {
            continue;
        }
        // A script's own layout wins: its `{path, ...}` names `<app>-<vsn>`.
        let dir = boot_app(app).map_or_else(|| bundle_app_dir(app, file), |boot| boot.lib_dir());
        files.push(EmbeddedFile {
            path: format!("lib/{dir}/ebin/{app}.app"),
            data: read(file)?,
        });
        dirs.insert(app, dir);
        apps.push(app.clone());
    }
    for (_, script) in &scripts {
        for boot in &script.apps {
            if dirs.contains_key(boot.name.as_str()) {
                continue;
            }
            let dir = boot.lib_dir();
            files.push(EmbeddedFile {
                path: format!("lib/{dir}/ebin/{}.app", boot.name),
                data: boot.app_file.clone().into_bytes(),
            });
            dirs.insert(&boot.name, dir);
            apps.push(boot.name.clone());
        }
    }
    for ((_, script), boot) in scripts.iter().zip(boots) {
        if let Some(missing) = script.lib_dirs.iter().find(|dir| !dirs.values().any(|d| d == *dir)) {
            return Err(format!(
                "--keep-boot {}: the script's code path names $ROOT/lib/{missing}/ebin, but no \
                 application of the executable is there (give its .app file beside its modules)",
                boot.display()
            ));
        }
    }
    for (app, dir) in embeds {
        let lib_dir = dirs.get(app.as_str()).map_or(app.as_str(), String::as_str);
        files.extend(embed_priv(app, lib_dir, dir)?);
        apps.push(app.clone());
    }
    // A script named start.boot is the default wherever it comes; else the first is.
    let default = boot_names
        .iter()
        .position(|name| *name == "start.boot")
        .unwrap_or(0);
    let mut lib_dirs: Vec<(String, String)> =
        dirs.into_iter().map(|(app, dir)| (app.to_owned(), dir)).collect();
    lib_dirs.sort_unstable();
    for (index, ((data, _), name)) in scripts.into_iter().zip(&boot_names).enumerate() {
        if index == default && *name != "start.boot" {
            files.push(EmbeddedFile {
                path: "bin/start.boot".into(),
                data: data.clone(),
            });
        }
        files.push(EmbeddedFile {
            path: format!("bin/{name}"),
            data,
        });
    }
    Ok(BundleTree { apps, files, lib_dirs })
}

/// What [`bundle_tree`] lays out.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BundleTree {
    /// The applications named, in input order (with repeats).
    pub apps: Vec<String>,
    /// Its files, not yet sorted.
    pub files: Vec<EmbeddedFile>,
    /// Each application's directory under `lib/`, sorted by application.
    pub lib_dirs: Vec<(String, String)>,
}

impl BundleTree {
    /// The directory under `lib/` of `app`, if the tree has one.
    pub fn lib_dir(&self, app: &str) -> Option<&str> {
        self.lib_dirs
            .binary_search_by(|(name, _)| name.as_str().cmp(app))
            .ok()
            .map(|i| self.lib_dirs[i].1.as_str())
    }
}

/// `--embed <app>/priv=<dir>`: the application and the directory whose files become its
/// priv directory in the executable.
pub fn parse_embed_spec(spec: &str) -> Result<(String, std::path::PathBuf), String> {
    let usage = || format!("--embed: expected <app>/priv=<dir>, got '{spec}'");
    let (target, dir) = spec.split_once('=').ok_or_else(usage)?;
    let app = target.strip_suffix("/priv").ok_or_else(usage)?;
    let valid = !app.is_empty()
        && app
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'@' | b'-'));
    if !valid || dir.is_empty() {
        return Err(usage());
    }
    Ok((app.to_owned(), std::path::PathBuf::from(dir)))
}

/// What the tree holds in place of the object file of each input module with an on-load
/// callback, for an executable whose entry is `init:boot/1`: at
/// `lib/<app>[-<vsn>]/ebin/<Module>.beam`, the digest of the object file the module is
/// compiled from.
///
/// The stock loader activates such a module by reading its `.beam` from the code path
/// and handing the bytes to `erlang:prepare_loading/2`, which the runtime checks against
/// that digest. A release on disk has the file. The tree carries no object code: the
/// digest is what the check would compute, and the runtime accepts it in the file's place.
/// A module beside no application's `.app` is in no directory of the tree, and gets none.
pub fn on_load_objects(
    inputs: &[std::path::PathBuf],
    raw: &[&[u8]],
    app_files: &[(String, std::path::PathBuf)],
    tree: &BundleTree,
) -> Result<Vec<EmbeddedFile>, String> {
    let found = crate::pipeline::par_map(raw, |_, bytes| -> Result<_, CompileError> {
        let bytes = beam_bytes(bytes)?;
        let module = beam::decode_module(bytes.as_ref())?;
        Ok(module
            .on_load
            .is_some()
            .then(|| (module.name, cas::Sha256::digest(&bytes))))
    });
    let mut files = Vec::new();
    for (input, found) in inputs.iter().zip(found) {
        // An input that does not decode is reported when it is compiled.
        let Ok(Some((module, digest))) = found else {
            continue;
        };
        let app = app_files
            .iter()
            .find(|(_, app_file)| app_file.parent() == input.parent());
        if let Some((app, app_file)) = app {
            // The application's directory in the tree, where its `.app` file is.
            let dir = tree
                .lib_dir(app)
                .map_or_else(|| bundle_app_dir(app, app_file), str::to_owned);
            files.push(EmbeddedFile {
                path: format!("lib/{dir}/ebin/{module}.beam"),
                data: digest.to_vec(),
            });
        }
    }
    Ok(files)
}

/// The regular files under `dir`, as the priv directory of `app` in the bundle's tree
/// (`lib/<lib_dir>/priv/<path below dir>`, `lib_dir` being the application's directory
/// there), sorted by path. A symbolic link is read through
/// when it names a regular file inside `dir`; one that leaves `dir`, or names a
/// directory, is an error, as is anything that is neither a file nor a directory.
/// Directories without files are not kept.
pub fn embed_priv(
    app: &str,
    lib_dir: &str,
    dir: &std::path::Path,
) -> Result<Vec<EmbeddedFile>, String> {
    let fail = |path: &std::path::Path, what: &dyn std::fmt::Display| {
        format!("--embed {app}/priv: {}: {what}", path.display())
    };
    let root = std::fs::canonicalize(dir).map_err(|e| fail(dir, &e))?;
    if !root.is_dir() {
        return Err(fail(dir, &"not a directory"));
    }
    let mut files = Vec::new();
    let mut pending = vec![(root.clone(), format!("lib/{lib_dir}/priv"))];
    while let Some((directory, prefix)) = pending.pop() {
        let entries = std::fs::read_dir(&directory).map_err(|e| fail(&directory, &e))?;
        for entry in entries {
            let entry = entry.map_err(|e| fail(&directory, &e))?;
            let path = entry.path();
            let name = entry.file_name();
            let name = name
                .to_str()
                .ok_or_else(|| fail(&path, &"the name is not UTF-8"))?;
            let embedded = format!("{prefix}/{name}");
            let mut kind = entry.file_type().map_err(|e| fail(&path, &e))?;
            let mut source = path.clone();
            if kind.is_symlink() {
                source = std::fs::canonicalize(&path).map_err(|e| fail(&path, &e))?;
                if !source.starts_with(&root) {
                    return Err(fail(&path, &"a symbolic link out of the embedded directory"));
                }
                kind = std::fs::metadata(&source)
                    .map_err(|e| fail(&path, &e))?
                    .file_type();
                if kind.is_dir() {
                    return Err(fail(&path, &"a symbolic link to a directory"));
                }
            }
            if kind.is_dir() {
                pending.push((path, embedded));
            } else if kind.is_file() {
                let data = std::fs::read(&source).map_err(|e| fail(&path, &e))?;
                files.push(EmbeddedFile { path: embedded, data });
            } else {
                return Err(fail(&path, &"neither a regular file nor a directory"));
            }
        }
    }
    files.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(files)
}

const BUNDLE_SYMBOL: &str = "beamc_bundle";
const BUNDLE_DATA_SYMBOL: &str = "beamc_bundle_data";

/// Appends the bundle: to relro one block (the `BundleDesc`, its static NIF, application,
/// file, boot argument and Island records, then the names and arguments the records point to), and
/// to rodata the files' paths and bytes, which the file records point to.
fn append_bundle(p: &mut CompiledProgram, bundle: &Bundle) -> Result<(), String> {
    use beamc_core::abi_names::tables::{
        BootArgEntry, BundleDesc, EmbeddedAppEntry, EmbeddedFileEntry, IslandEntry, StaticNifEntry,
        BUNDLE_VERSION,
    };
    use std::mem::size_of;
    // Symbol offsets and sizes are 32-bit.
    let data_len: usize = bundle.files.iter().map(|f| f.path.len() + f.data.len()).sum();
    if u32::try_from(p.rodata.len() + data_len).is_err() {
        return Err(format!(
            "--embed: {data_len} bytes of files do not fit in the executable's 4 GiB of read-only data"
        ));
    }
    align_vec(&mut p.relro, 8, 0);
    let base = p.relro.len();
    let nifs_at = size_of::<BundleDesc>();
    let apps_at = nifs_at + bundle.static_nifs.len() * size_of::<StaticNifEntry>();
    let files_at = apps_at + bundle.apps.len() * size_of::<EmbeddedAppEntry>();
    let boot_args_at = files_at + bundle.files.len() * size_of::<EmbeddedFileEntry>();
    let islands_at = boot_args_at + bundle.boot_args.len() * size_of::<BootArgEntry>();
    let islands = bundle.islands.marks(&p.atom_table);
    let mut name_at = islands_at + islands.len() * size_of::<IslandEntry>();
    // Every address is a symbol plus an offset, except the libraries' init functions.
    let mut relocs = Vec::new();
    let mut block = Vec::new();
    let mut names = Vec::new();
    let mut pointer = |block: &mut Vec<u8>, symbol: &str, addend: usize| {
        relocs.push(Relocation {
            offset: (base + block.len()) as u32,
            symbol: symbol.into(),
            kind: RelocKind::Abs64,
            addend: addend as i64,
        });
        block.extend_from_slice(&0u64.to_le_bytes());
    };
    block.extend_from_slice(&BUNDLE_VERSION.to_le_bytes());
    block.extend_from_slice(&0u32.to_le_bytes());
    for (at, len) in [
        (nifs_at, bundle.static_nifs.len()),
        (apps_at, bundle.apps.len()),
        (files_at, bundle.files.len()),
        (boot_args_at, bundle.boot_args.len()),
        (islands_at, islands.len()),
    ] {
        if len == 0 {
            block.extend_from_slice(&0u64.to_le_bytes());
        } else {
            pointer(&mut block, BUNDLE_SYMBOL, at);
        }
        block.extend_from_slice(&(len as u64).to_le_bytes());
    }
    debug_assert_eq!(block.len(), nifs_at);
    for (name, is_nif) in bundle
        .static_nifs
        .iter()
        .map(|name| (name, true))
        .chain(bundle.apps.iter().map(|name| (name, false)))
    {
        pointer(&mut block, BUNDLE_SYMBOL, name_at);
        block.extend_from_slice(&(name.len() as u64).to_le_bytes());
        if is_nif {
            pointer(&mut block, &format!("{name}_nif_init"), 0);
        }
        names.extend_from_slice(name.as_bytes());
        name_at += name.len();
    }
    let data_base = p.rodata.len();
    for file in &bundle.files {
        for bytes in [file.path.as_bytes(), file.data.as_slice()] {
            pointer(&mut block, BUNDLE_DATA_SYMBOL, p.rodata.len() - data_base);
            block.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            p.rodata.extend_from_slice(bytes);
        }
    }
    debug_assert_eq!(block.len(), boot_args_at);
    for arg in &bundle.boot_args {
        pointer(&mut block, BUNDLE_SYMBOL, name_at);
        block.extend_from_slice(&(arg.len() as u64).to_le_bytes());
        names.extend_from_slice(arg.as_bytes());
        name_at += arg.len();
    }
    debug_assert_eq!(block.len(), islands_at);
    for (mod_atom, island) in islands {
        IslandEntry { mod_atom, island }.write_to(&mut block);
    }
    if !bundle.files.is_empty() {
        p.symbols.push(DefinedSymbol {
            name: BUNDLE_DATA_SYMBOL.into(),
            section: SymSection::Rodata,
            offset: data_base as u32,
            size: (p.rodata.len() - data_base) as u32,
            global: false,
            is_func: false,
        });
    }
    block.extend_from_slice(&names);
    p.relro.extend_from_slice(&block);
    p.relro_relocs.extend(relocs);
    p.symbols.push(DefinedSymbol {
        name: BUNDLE_SYMBOL.into(),
        section: SymSection::Relro,
        offset: base as u32,
        size: block.len() as u32,
        global: false,
        is_func: false,
    });
    Ok(())
}

/// [`append_entry_glue_for_link`] for an executable that carries `bundle` (normalized).
/// An empty bundle leaves the descriptor as it was before bundles existed.
pub fn append_entry_glue_with_bundle(
    p: &mut CompiledProgram,
    entry_xentry: &str,
    entry_arity: u16,
    native_inputs: bool,
    bundle: &Bundle,
) -> Result<bool, String> {
    // Before the glue touches `.relro` (its descriptor relocations) or repacks `.rodata`: the
    // compiled image the checker decoded (`LIT-AREA-LOADED` probe dump).
    obj_lit_dump::dump_if_requested(p);
    if entry_arity > 1 {
        return Err("the entry function must have arity 0 or 1 (argv)".into());
    }
    let mut targets: Vec<&str> = PROGRAM_DESC_TABLES.to_vec();
    targets.push(entry_xentry);
    for t in &targets {
        if !p.symbols.iter().any(|d| d.name == *t) {
            return Err(format!("startup glue: compiled program does not define `{t}`"));
        }
    }
    let mut magic = beamc_core::encode::program_desc_magic(p);
    use beamc_core::abi_names::tables::{
        PROGRAM_DESC_MAGIC_PACKED_STARTUP, PROGRAM_DESC_MAGIC_PAGED_PCLN,
    };
    if magic == PROGRAM_DESC_MAGIC_PAGED_PCLN && obj_startup::compress(p) {
        magic = PROGRAM_DESC_MAGIC_PACKED_STARTUP;
    }
    magic |= beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;
    if !bundle.is_empty() {
        magic |= beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_BUNDLE;
    }
    // The only writer of the certified mark: a build that is not `--certified` never sets it.
    if crate::pipeline::certified_build() {
        magic |= beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_CERTIFIED;
    }
    let text_len = p.text.len() as u64;
    // Descriptor in relro.
    align_vec(&mut p.relro, 8, 0);
    let desc_off = p.relro.len() as u32;
    p.relro.extend_from_slice(&magic.to_le_bytes());
    p.relro.extend_from_slice(&text_len.to_le_bytes());
    for t in targets {
        p.relro_relocs.push(Relocation {
            offset: p.relro.len() as u32,
            symbol: t.to_string(),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        p.relro.extend_from_slice(&0u64.to_le_bytes());
    }
    p.relro
        .extend_from_slice(&(entry_arity as u64).to_le_bytes());
    use beamc_core::abi_names::bif_family::TABLE_SYMBOL;
    p.relro_relocs.push(Relocation {
        offset: p.relro.len() as u32,
        symbol: TABLE_SYMBOL.into(),
        kind: RelocKind::Abs64,
        addend: 0,
    });
    p.relro.extend_from_slice(&0u64.to_le_bytes());
    if !bundle.is_empty() {
        p.relro_relocs.push(Relocation {
            offset: p.relro.len() as u32,
            symbol: BUNDLE_SYMBOL.into(),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        p.relro.extend_from_slice(&0u64.to_le_bytes());
    }
    p.symbols.push(DefinedSymbol {
        name: PROGRAM_DESC_SYMBOL.into(),
        section: SymSection::Relro,
        offset: desc_off,
        size: p.relro.len() as u32 - desc_off,
        global: true,
        is_func: false,
    });
    let has_atom = |name: &str| {
        p.atom_table
            .iter()
            .chain(&p.reflection_atoms)
            .any(|a| a == name)
    };
    let (families, exports_nifs) = select_bif_families(has_atom, native_inputs);
    let table_off = p.relro.len() as u32;
    p.relro
        .extend_from_slice(&(families.len() as u64).to_le_bytes());
    for symbol in families {
        p.relro_relocs.push(Relocation {
            offset: p.relro.len() as u32,
            symbol: symbol.into(),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        p.relro.extend_from_slice(&0u64.to_le_bytes());
    }
    p.symbols.push(DefinedSymbol {
        name: TABLE_SYMBOL.into(),
        section: SymSection::Relro,
        offset: table_off,
        size: p.relro.len() as u32 - table_off,
        global: false,
        is_func: false,
    });
    if !bundle.is_empty() {
        append_bundle(p, bundle)?;
    }
    // `main`.
    let fill = if p.target == Target::LinuxX86_64 {
        0xCC
    } else {
        0
    };
    align_vec(&mut p.text, 16, fill);
    let main_off = p.text.len() as u32;
    let entry = beamc_core::abi::SYM_ENTRY_MAIN.to_string();
    match p.target {
        Target::LinuxX86_64 => {
            use beamc_core::encode::x86_64::{X86Emitter, RDX};
            // lea rdx, [rip + beamc_program_desc]; jmp beamrt_entry_main
            let mut e = X86Emitter::new();
            let desc_rel = e.lea_rip(RDX) as u32;
            let entry_rel = e.jmp32() as u32;
            p.text.extend_from_slice(&e.buf);
            p.relocs.push(Relocation {
                offset: main_off + desc_rel,
                symbol: PROGRAM_DESC_SYMBOL.into(),
                kind: RelocKind::X86Pc32,
                addend: -4,
            });
            p.relocs.push(Relocation {
                offset: main_off + entry_rel,
                symbol: entry,
                kind: RelocKind::X86PcRel32,
                addend: -4,
            });
        }
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            use beamc_core::encode::aarch64::{
                addsub_imm, adrp, bl, ldp_post, stp_pre, A64Emitter, FP, LR, RET, SP,
            };
            const X2: u8 = 2;
            let mut e = A64Emitter::new();
            e.w(stp_pre(FP, LR, SP, -16));
            e.w(addsub_imm(false, false, FP, SP, 0, false));
            let adrp_off = e.pos();
            e.w(adrp(X2, 0));
            let lo12_off = e.pos();
            e.w(addsub_imm(false, false, X2, X2, 0, false));
            let bl_off = e.pos();
            e.w(bl(0));
            e.w(ldp_post(FP, LR, SP, 16));
            e.w(RET);
            p.text.extend_from_slice(&e.buf);
            for (off, kind, sym) in [
                (
                    adrp_off,
                    RelocKind::AArch64AdrpPage21,
                    PROGRAM_DESC_SYMBOL.to_string(),
                ),
                (
                    lo12_off,
                    RelocKind::AArch64AddLo12,
                    PROGRAM_DESC_SYMBOL.to_string(),
                ),
                (bl_off, RelocKind::AArch64Call26, entry.clone()),
            ] {
                p.relocs.push(Relocation {
                    offset: main_off + off,
                    symbol: sym,
                    kind,
                    addend: 0,
                });
            }
        }
    }
    p.symbols.push(DefinedSymbol {
        name: "main".into(),
        section: SymSection::Text,
        offset: main_off,
        size: p.text.len() as u32 - main_off,
        global: true,
        is_func: true,
    });
    Ok(exports_nifs)
}

#[cfg(test)]
mod pre_treeshake_cas_tests {
    use super::*;

    #[test]
    fn pre_treeshake_cache_key_hits_on_same_and_misses_on_any_change() {
        let b1 = b"FOR1\0\0\0\x04BEAMa".as_slice();
        let b2 = b"FOR1\0\0\0\x04BEAMb".as_slice();
        let b2_mod = b"FOR1\0\0\0\x04BEAMc".as_slice();
        let beams_base = [b1, b2];
        let beams_mod = [b1, b2_mod];
        let beams_swap = [b2, b1];
        let keep_mods = vec!["foo_*".to_string()];
        let app_roots = vec!["my_app".to_string()];
        let app_roots2 = vec!["my_app".to_string(), "extra_app".to_string()];
        let keep_apps = vec!["my_app".to_string()];
        let keep_apps2 = vec!["my_app".to_string(), "extra_app".to_string()];
        let boots = vec![vec![131u8, 100, 0, 2, b'o', b'k']];
        let boots2 = vec![vec![131u8, 100, 0, 2, b'n', b'o']];

        let base_inputs = || PreTreeShakeKeyInputs {
            raw_beams: &beams_base,
            target: target::BuildTarget::LinuxX86_64,
            wasm_stress_gc: false,
            wasm_tier: beamc_wasm::Tier::Direct,
            prune_functions: true,
            entry: Some(("init", "boot", 1)),
            default_entry: None,
            keep_modules: &keep_mods,
            app_roots: &app_roots,
            keep_apps: &keep_apps,
            boot_etf: &boots,
            use_oracle: true,
            emit_cabi_wrappers: false,
            defer_on_load: true,
            native_inputs: false,
            strip_exec_symbols: true,
            bundle: &[],
        };

        let k_base = pre_treeshake_cache_key(&base_inputs());
        assert_eq!(k_base, pre_treeshake_cache_key(&base_inputs()));

        let mut x = base_inputs();
        x.raw_beams = &beams_mod;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.raw_beams = &beams_swap;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.prune_functions = false;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.target = target::BuildTarget::LinuxAArch64;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.target = target::BuildTarget::Wasm32Unknown;
        let production = pre_treeshake_cache_key(&x);
        x.wasm_stress_gc = true;
        assert_ne!(production, pre_treeshake_cache_key(&x));
        x.wasm_stress_gc = false;
        x.wasm_tier = beamc_wasm::Tier::MinBudget;
        let min_budget = pre_treeshake_cache_key(&x);
        assert_ne!(production, min_budget);
        x.wasm_tier = beamc_wasm::Tier::CpsOnly;
        let cps_only = pre_treeshake_cache_key(&x);
        assert_ne!(cps_only, production);
        assert_ne!(cps_only, min_budget);

        let mut x = base_inputs();
        x.entry = Some(("init", "boot", 0));
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.app_roots = &app_roots2;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.keep_apps = &keep_apps2;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.boot_etf = &boots2;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.use_oracle = false;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.strip_exec_symbols = false;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));

        let mut x = base_inputs();
        x.native_inputs = true;
        assert_ne!(k_base, pre_treeshake_cache_key(&x));
    }
}
