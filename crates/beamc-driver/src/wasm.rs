//! Wasm compilation starts after the target-independent BEAM and SSA stages.

use beamc_core::abi::GcRootKind;
use beamc_core::beam::BeamModule;
use beamc_core::lower_rt::{LowFunction, LowProgram, Safepoint};
use beamc_core::ssa::{FuncId, SsaRecordDef, ValId};
use beamc_core::witness::ProgramWitness;
use beamc_core::CompileError;

use crate::cas::{self, Cas, Sha256};
use crate::module_reflection::decode_with_reflection;
use crate::target::BuildTarget;
use crate::v3_cache::{Dec, Enc};
use crate::{
    drop_in_background, encode_func_masks_salt, extract_original_entries, fbip_stats_path,
    otp_boot, pipeline, prune_unreachable_functions, prune_unreachable_literals,
    select_bif_families, write_fbip_stats, Bundle, Timings,
};

const LOW_CACHE_MAGIC: &[u8] = b"beamc-wasm-low-v1\0";

/// The modules of OTP 29's `crypto` application, as its `crypto.app` lists them. They
/// wrap the OpenSSL NIF, which Wasm programs do not have: their `crypto` calls go to the
/// runtime's `crypto` BIFs instead.
pub const OTP_CRYPTO_MODULES: [&str; 2] = ["crypto", "crypto_ec_curves"];

/// The inputs that are modules of OTP's `crypto` application: positions and names.
pub fn otp_crypto_inputs(raw: &[&[u8]]) -> Vec<(usize, String)> {
    raw.iter()
        .enumerate()
        .filter_map(|(i, raw)| {
            let bytes = crate::beam_bytes(raw).ok()?;
            let name = crate::module_reflection::read_beam_module_name(&bytes)?;
            OTP_CRYPTO_MODULES
                .contains(&name.as_str())
                .then_some((i, name))
        })
        .collect()
}

/// Calls in the inputs to `crypto` functions outside the runtime's Wasm subset
/// ([`beamc_wasm_abi::WASM_CRYPTO_BIFS`]): each `(function, arity)` with the sorted modules
/// that import it. Such calls raise `undef` at run time. Inputs that do not parse are skipped:
/// compilation reports them.
pub fn crypto_calls_outside_subset(raw: &[&[u8]]) -> Vec<((String, u32), Vec<String>)> {
    let mut calls: std::collections::BTreeMap<(String, u32), Vec<String>> = Default::default();
    for raw in raw {
        let Some((module, imports)) = crate::beam_bytes(raw)
            .ok()
            .and_then(|bytes| crate::module_reflection::read_beam_imports(&bytes))
        else {
            continue;
        };
        for (target, function, arity) in imports {
            let supported = beamc_wasm_abi::WASM_CRYPTO_BIFS
                .iter()
                .any(|&(name, a)| name == function && u32::from(a) == arity);
            if target == "crypto" && !supported {
                let importers = calls.entry((function, arity)).or_default();
                if !importers.contains(&module) {
                    importers.push(module.clone());
                }
            }
        }
    }
    calls
        .into_iter()
        .map(|(call, mut importers)| {
            importers.sort();
            (call, importers)
        })
        .collect()
}

pub struct Options<'a> {
    pub target: BuildTarget,
    pub use_oracle: bool,
    pub defer_on_load: bool,
    pub stress_gc: bool,
    pub tier: beamc_wasm::Tier,
    pub entry: Option<(&'a str, &'a str, u16)>,
    pub bundle: &'a Bundle,
}

fn object_key_from_parts(
    digests: &[[u8; 32]],
    masks: &[u8],
    options: &Options<'_>,
) -> cas::CacheKey {
    let (module, function, arity) = options.entry.unwrap_or_default();
    cas::build_key(
        b"wasm-object",
        &[
            options.target.name().as_bytes(),
            digests.as_flattened(),
            &[
                u8::from(options.use_oracle),
                u8::from(options.defer_on_load),
                u8::from(options.stress_gc),
                options.tier as u8,
                u8::from(options.entry.is_some()),
            ],
            module.as_bytes(),
            function.as_bytes(),
            &arity.to_le_bytes(),
            &options.bundle.cache_salt(),
            masks,
        ],
    )
}

#[cfg(test)]
fn object_key(
    raw: &[&[u8]],
    options: &Options<'_>,
    func_masks: Option<&[Option<Vec<bool>>]>,
) -> cas::CacheKey {
    // Module order controls on-load order. Keep it in the key even when all digests match.
    let digests = pipeline::par_map(raw, |_, bytes| Sha256::digest(bytes));
    let mut masks = Vec::new();
    encode_func_masks_salt(func_masks, &mut masks);
    object_key_from_parts(&digests, &masks, options)
}

/// Key of the target- and codegen-option-independent lowered Wasm frontend output
/// (`LowProgram`, module reflections, and optional OTP on-load source digests).
fn low_key_from_parts(
    digests: &[[u8; 32]],
    masks: &[u8],
    options: &Options<'_>,
) -> cas::CacheKey {
    cas::build_key(
        b"wasm-low",
        &[
            LOW_CACHE_MAGIC,
            digests.as_flattened(),
            &[u8::from(options.use_oracle), u8::from(options.defer_on_load)],
            // What a hit was checked against (`islands::check`).
            &options.bundle.islands.cache_salt(),
            masks,
        ],
    )
}

#[cfg(test)]
fn low_key(
    raw: &[&[u8]],
    options: &Options<'_>,
    func_masks: Option<&[Option<Vec<bool>>]>,
) -> cas::CacheKey {
    let digests = pipeline::par_map(raw, |_, bytes| Sha256::digest(bytes));
    let mut masks = Vec::new();
    encode_func_masks_salt(func_masks, &mut masks);
    low_key_from_parts(&digests, &masks, options)
}

fn encode_str(e: &mut Enc, s: &str) {
    e.bytes(s.as_bytes());
}

fn decode_str(d: &mut Dec<'_>) -> Option<String> {
    String::from_utf8(d.bytes()?).ok()
}

fn encode_wasm_low(
    low: &LowProgram,
    reflection: &[beamc_wasm::ModuleReflection],
    on_load_sources: Option<&otp_boot::SourceDigests>,
) -> Option<Vec<u8>> {
    let mut e = Enc::default();
    e.out.extend_from_slice(LOW_CACHE_MAGIC);
    let LowProgram {
        atom_table,
        functions,
        exports,
        literals,
        on_load,
        records,
    } = low;
    e.len(atom_table.len());
    for atom in atom_table {
        encode_str(&mut e, atom);
    }
    e.len(functions.len());
    for lf in functions {
        let LowFunction { ssa, safepoints } = lf;
        e.function(ssa);
        e.len(safepoints.len());
        for sp in safepoints {
            let Safepoint { block, instr, line, roots } = sp;
            e.u32(*block);
            e.u32(*instr);
            e.u32(*line);
            e.len(roots.len());
            for (val, kind) in roots {
                e.u32(val.0);
                e.u8(match kind {
                    GcRootKind::TaggedTerm => 0,
                    GcRootKind::RawHeapPtr => 1,
                    GcRootKind::BinaryMatchBase => 2,
                });
            }
        }
    }
    e.len(exports.len());
    for &(mod_atom, fun_atom, arity, id) in exports {
        e.u32(mod_atom);
        e.u32(fun_atom);
        e.u32(arity);
        e.u32(id.0);
    }
    e.len(literals.len());
    for lit in literals {
        e.lit_node(lit);
    }
    e.len(on_load.len());
    for id in on_load {
        e.u32(id.0);
    }
    e.len(records.len());
    for rec in records {
        let SsaRecordDef {
            mod_atom,
            name_atom,
            exported,
            field_atoms,
            field_defaults,
        } = rec;
        e.u32(*mod_atom);
        e.u32(*name_atom);
        e.bool(*exported);
        e.u32s(field_atoms);
        e.len(field_defaults.len());
        for default in field_defaults {
            match default {
                None => e.u8(0),
                Some(idx) => {
                    e.u8(1);
                    e.u32(*idx);
                }
            }
        }
    }
    e.len(reflection.len());
    for module in reflection {
        let beamc_wasm::ReflectionMetadata {
            name,
            attributes,
            compile,
            md5,
            functions,
        } = module.metadata();
        encode_str(&mut e, name);
        e.bytes(attributes);
        e.bytes(compile);
        e.out.extend_from_slice(md5);
        e.len(functions.len());
        for fun in functions {
            let beamc_wasm::ReflectionFun {
                name,
                arity,
                num_free,
                old_index,
                new_index,
                old_uniq,
            } = fun;
            encode_str(&mut e, name);
            e.u32(*arity);
            e.u32(*num_free);
            e.u32(*old_index);
            e.u32(*new_index);
            e.u32(*old_uniq);
        }
        let atoms = module.atoms();
        e.len(atoms.len());
        for atom in atoms {
            encode_str(&mut e, atom);
        }
    }
    match on_load_sources {
        None => e.u8(0),
        Some(digests) => {
            e.u8(1);
            let mut entries: Vec<(&str, &[u8; 32])> =
                digests.iter().map(|(k, v)| (k.as_str(), v)).collect();
            entries.sort_unstable_by_key(|(k, _)| *k);
            e.len(entries.len());
            for (name, digest) in entries {
                encode_str(&mut e, name);
                e.out.extend_from_slice(digest);
            }
        }
    }
    (!e.overflow).then_some(e.out)
}

fn decode_wasm_low(
    bytes: &[u8],
    expect_on_load_sources: bool,
) -> Option<(LowProgram, Vec<beamc_wasm::ModuleReflection>, Option<otp_boot::SourceDigests>)> {
    if !bytes.starts_with(LOW_CACHE_MAGIC) {
        return None;
    }
    let mut d = Dec { b: bytes, at: LOW_CACHE_MAGIC.len() };
    let n_atoms = d.len()?;
    let mut atom_table = Vec::with_capacity(n_atoms);
    for _ in 0..n_atoms {
        atom_table.push(decode_str(&mut d)?);
    }
    let n_funcs = d.len()?;
    let mut functions = Vec::with_capacity(n_funcs);
    for i in 0..n_funcs {
        let ssa = d.function()?;
        if ssa.id.0 as usize != i
            || ssa.mod_atom as usize >= atom_table.len()
            || ssa.fun_atom as usize >= atom_table.len()
        {
            return None;
        }
        let n_sp = d.len()?;
        let mut safepoints = Vec::with_capacity(n_sp);
        for _ in 0..n_sp {
            let block = d.u32()?;
            let instr = d.u32()?;
            let line = d.u32()?;
            let n_roots = d.len()?;
            let mut roots = Vec::with_capacity(n_roots);
            for _ in 0..n_roots {
                let val = ValId(d.u32()?);
                let kind = match d.u8()? {
                    0 => GcRootKind::TaggedTerm,
                    1 => GcRootKind::RawHeapPtr,
                    2 => GcRootKind::BinaryMatchBase,
                    _ => return None,
                };
                roots.push((val, kind));
            }
            safepoints.push(Safepoint { block, instr, line, roots });
        }
        functions.push(LowFunction { ssa, safepoints });
    }
    let n_exports = d.len()?;
    let mut exports = Vec::with_capacity(n_exports);
    for _ in 0..n_exports {
        let mod_atom = d.u32()?;
        let fun_atom = d.u32()?;
        let arity = d.u32()?;
        let id = FuncId(d.u32()?);
        if mod_atom as usize >= atom_table.len()
            || fun_atom as usize >= atom_table.len()
            || id.0 as usize >= functions.len()
        {
            return None;
        }
        exports.push((mod_atom, fun_atom, arity, id));
    }
    let n_lits = d.len()?;
    let mut literals = Vec::with_capacity(n_lits);
    for _ in 0..n_lits {
        literals.push(d.lit_node()?);
    }
    let n_on_load = d.len()?;
    let mut on_load = Vec::with_capacity(n_on_load);
    for _ in 0..n_on_load {
        let id = FuncId(d.u32()?);
        if id.0 as usize >= functions.len() {
            return None;
        }
        on_load.push(id);
    }
    let n_records = d.len()?;
    let mut records = Vec::with_capacity(n_records);
    for _ in 0..n_records {
        let mod_atom = d.u32()?;
        let name_atom = d.u32()?;
        let exported = d.bool()?;
        let field_atoms = d.u32s()?;
        let n_defaults = d.len()?;
        if n_defaults != field_atoms.len() {
            return None;
        }
        let mut field_defaults = Vec::with_capacity(n_defaults);
        for _ in 0..n_defaults {
            field_defaults.push(match d.u8()? {
                0 => None,
                1 => Some(d.u32()?),
                _ => return None,
            });
        }
        records.push(SsaRecordDef {
            mod_atom,
            name_atom,
            exported,
            field_atoms,
            field_defaults,
        });
    }
    let n_mods = d.len()?;
    let mut reflection = Vec::with_capacity(n_mods);
    for _ in 0..n_mods {
        let name = decode_str(&mut d)?;
        let attributes = d.bytes()?;
        let compile = d.bytes()?;
        let end = d.at.checked_add(16)?;
        let md5: [u8; 16] = d.b.get(d.at..end)?.try_into().ok()?;
        d.at = end;
        let n_funs = d.len()?;
        let mut funs = Vec::with_capacity(n_funs);
        for _ in 0..n_funs {
            funs.push(beamc_wasm::ReflectionFun {
                name: decode_str(&mut d)?,
                arity: d.u32()?,
                num_free: d.u32()?,
                old_index: d.u32()?,
                new_index: d.u32()?,
                old_uniq: d.u32()?,
            });
        }
        if !funs.windows(2).all(|w| (&w[0].name, w[0].arity) <= (&w[1].name, w[1].arity)) {
            return None;
        }
        let n_ref_atoms = d.len()?;
        let mut atoms = Vec::with_capacity(n_ref_atoms);
        for _ in 0..n_ref_atoms {
            atoms.push(decode_str(&mut d)?);
        }
        reflection.push(beamc_wasm::ModuleReflection::from_parts(
            beamc_wasm::ReflectionMetadata {
                name,
                attributes,
                compile,
                md5,
                functions: funs,
            },
            atoms,
        ));
    }
    let on_load_sources = match d.u8()? {
        0 => None,
        1 => {
            let n = d.len()?;
            let mut map = otp_boot::SourceDigests::with_capacity(n);
            for _ in 0..n {
                let name = decode_str(&mut d)?;
                let end = d.at.checked_add(32)?;
                let digest: [u8; 32] = d.b.get(d.at..end)?.try_into().ok()?;
                d.at = end;
                map.insert(name, digest);
            }
            Some(map)
        }
        _ => return None,
    };
    if d.at != bytes.len() || on_load_sources.is_some() != expect_on_load_sources {
        return None;
    }
    Some((
        LowProgram {
            atom_table,
            functions,
            exports,
            literals,
            on_load,
            records,
        },
        reflection,
        on_load_sources,
    ))
}

/// Compile BEAM inputs to a standard relocatable Wasm object and report a whole-object CAS hit.
pub fn compile_beams(
    raw: &[&[u8]],
    options: &Options<'_>,
    cache: Option<&Cas>,
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
    timings: &mut Timings,
) -> Result<(Vec<u8>, bool), CompileError> {
    if !options.target.is_wasm() {
        return Err(CompileError::new(
            "Wasm",
            "Wasm compilation requires a Wasm target".into(),
        ));
    }
    if crate::pipeline::verify_encoded_enabled() {
        // `verify_encoded` checks native code only: with the switch on, an unvalidated Wasm
        // module is an error, never a successful build.
        return Err(CompileError::new(
            "verify",
            format!(
                "verify_encoded validates native targets only; {} has no encoding validator (drop --verify-encoded / BEAMC_VERIFY_ENCODED)",
                options.target
            ),
        ));
    }
    if crate::pipeline::certified_build() {
        // Core has no Wasm target: a certified build cannot be the theorem's function here.
        return Err(CompileError::new(
            "certified",
            format!("--certified: core has no {} target", options.target),
        ));
    }
    let fbip_path = fbip_stats_path(cache.is_some())?;
    let keys = cache.map(|cache| {
        // Module order controls on-load order. Keep it in both keys even when all digests match.
        let digests = pipeline::par_map(raw, |_, bytes| Sha256::digest(bytes));
        let mut masks = Vec::new();
        encode_func_masks_salt(func_masks, &mut masks);
        (
            cache,
            object_key_from_parts(&digests, &masks, options),
            low_key_from_parts(&digests, &masks, options),
        )
    });
    if let Some((cache, key, _)) = &keys {
        let hit = cache.get_checked(key);
        timings.mark("cas.wasm_object_lookup");
        if let Some(bytes) = hit {
            if let Some(modules) = predecoded {
                drop_in_background(modules);
            }
            return Ok((bytes, true));
        }
    }
    let skip_low_cache = crate::pipeline::fresh_build_required() || crate::pipeline::opt_verify_enabled();
    let cached_low = keys.as_ref().filter(|_| !skip_low_cache).and_then(|(cache, _, low_key)| {
        let hit = cache
            .get_checked(low_key)
            .and_then(|bytes| decode_wasm_low(&bytes, options.defer_on_load));
        timings.mark("cas.wasm_low_lookup");
        hit
    });

    let (low, reflection, on_load_sources, fell_back) = if let Some((low, reflection, on_load_sources)) = cached_low {
        if let Some(modules) = predecoded {
            drop_in_background(modules);
        }
        (low, reflection, on_load_sources, false)
    } else {
        let canonical = crate::CanonicalInputs::new(raw, func_masks, predecoded)?;
        let raw = canonical.raw.as_slice();
        let (beam, reflection, _) = decode_with_reflection(
            raw,
            canonical.func_masks.as_deref(),
            Some(canonical.modules),
            beamc_wasm::ModuleReflection::from_module,
        )?;
        let on_load_sources = options
            .defer_on_load
            .then(|| otp_boot::source_digests(&beam, raw))
            .transpose()?;
        timings.mark("decode");
        let ssa = std::sync::Arc::new(pipeline::lift_program_par_timed_with_mode(
            &beam,
            options.defer_on_load,
            timings,
        )?);
        crate::islands::check(&ssa, &options.bundle.islands)?;
        let original_entries = extract_original_entries(&beam);
        pipeline::wf_check_par(&ssa)?;
        timings.mark("V3.check_input");
        let islands = &options.bundle.islands;
        let (witness, facts, safe) = if options.use_oracle {
            let (inf, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
            timings.mark("oracle.type_infer");
            let facts = pipeline::facts_check_par(&ssa, &value_facts);
            timings.mark("V3.facts");
            let safe = crate::islands::prove_safe(&ssa, &facts, islands);
            let witness = beamc_oracle::plan_with_facts(&ssa, &inf, value_facts, &facts, &mut |s| timings.mark(s));
            (witness, facts, safe)
        } else {
            let safe = crate::islands::prove_unplanned(&beam, &ssa, islands);
            let witness = ProgramWitness::default();
            let facts = pipeline::facts_check_par(&ssa, &witness.value_facts);
            timings.mark("V3.facts");
            (witness, facts, safe)
        };
        drop_in_background(beam);
        let (mut optimized, stats) = pipeline::optimize_checked_par(&ssa, &witness, facts, timings)?;
        write_fbip_stats(
            fbip_path.as_deref(),
            &ssa,
            stats.escape.inplace_reuse_verified,
            timings,
        )?;
        drop_in_background((ssa, witness));
        prune_unreachable_functions(&mut optimized, &original_entries);
        timings.mark("prune_functions");
        prune_unreachable_literals(&mut optimized);
        timings.mark("prune_literals");
        let low = pipeline::lower_program_par(&optimized)?;
        drop_in_background(optimized);
        timings.mark("V4.lower_rt");
        if let Some(safe) = safe {
            safe.join()?;
            timings.mark("safety");
        }
        if let Some((cache, _, low_key)) = keys.as_ref().filter(|_| !stats.fell_back && !skip_low_cache) {
            if let Some(encoded) = encode_wasm_low(&low, &reflection, on_load_sources.as_ref()) {
                let _ = cache.put_checked(low_key, &encoded);
                timings.mark("cas.wasm_low_store");
            }
        }
        (low, reflection, on_load_sources, stats.fell_back)
    };

    let atoms: crate::FastSet<&str> = low
        .atom_table
        .iter()
        .chain(reflection.iter().flat_map(|module| module.atoms()))
        .map(String::as_str)
        .collect();
    let (bif_families, _) = select_bif_families(|atom| atoms.contains(atom), false);
    let files: Vec<(&str, &[u8])> = options
        .bundle
        .files
        .iter()
        .map(|file| (file.path.as_str(), file.data.as_slice()))
        .collect();
    let on_load_digests = on_load_sources.as_ref().map(|digests| {
        digests
            .iter()
            .map(|(name, digest)| (name.as_str(), *digest))
            .collect::<Vec<_>>()
    });
    let codegen = beamc_wasm::CompileOptions {
        entry: options.entry,
        stress_gc: options.stress_gc,
        tier: options.tier,
        command: options.target == BuildTarget::Wasm32Wasi && options.entry.is_some(),
        bif_families: &bif_families,
        bundle: beamc_wasm::Bundle {
            static_nifs: &options.bundle.static_nifs,
            apps: &options.bundle.apps,
            files: &files,
            boot_args: &options.bundle.boot_args,
            islands: &options.bundle.islands.marks(&low.atom_table),
        },
        on_load_digests: on_load_digests.as_deref(),
    };
    let object = beamc_wasm::compile_program(&low, reflection, &codegen)?;
    drop_in_background(low);
    timings.mark("Wasm.codegen");
    // A whole-program optimizer fallback (warned about) is never cached: the next build runs
    // the optimizer, and warns, again.
    if let Some((cache, key, _)) = keys.filter(|_| !fell_back) {
        let _ = cache.put_checked(&key, &object);
        timings.mark("cas.store");
    }
    Ok((object, false))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A BEAM file with an `AtU8` table and an `ImpT` of `(module, function, arity)` atom indices.
    fn beam_with_imports(atoms: &[&str], imports: &[(u32, u32, u32)]) -> Vec<u8> {
        let mut atu8 = (atoms.len() as i32).to_be_bytes().to_vec();
        for atom in atoms {
            atu8.push(atom.len() as u8);
            atu8.extend_from_slice(atom.as_bytes());
        }
        let mut impt = (imports.len() as u32).to_be_bytes().to_vec();
        for &(m, f, a) in imports {
            for word in [m, f, a] {
                impt.extend_from_slice(&word.to_be_bytes());
            }
        }
        let mut body = b"BEAM".to_vec();
        for (tag, data) in [(b"AtU8", atu8), (b"ImpT", impt)] {
            body.extend_from_slice(tag);
            body.extend_from_slice(&(data.len() as u32).to_be_bytes());
            body.extend_from_slice(&data);
            body.resize(body.len().next_multiple_of(4), 0);
        }
        let mut beam = b"FOR1".to_vec();
        beam.extend_from_slice(&(body.len() as u32).to_be_bytes());
        beam.extend_from_slice(&body);
        beam
    }

    #[test]
    fn crypto_calls_outside_the_subset_are_listed_once_per_function() {
        let a = beam_with_imports(
            &["app_a", "crypto", "hash", "pbkdf2_hmac", "mac", "lists"],
            &[(2, 3, 2), (2, 4, 5), (2, 5, 4), (2, 5, 5), (6, 3, 2)],
        );
        let b = beam_with_imports(&["app_b", "crypto", "pbkdf2_hmac"], &[(2, 3, 5)]);
        let calls = crypto_calls_outside_subset(&[&b, &a, b"not a beam"]);
        assert_eq!(
            calls,
            [
                (("mac".into(), 5), vec!["app_a".into()]),
                (
                    ("pbkdf2_hmac".into(), 5),
                    vec!["app_a".into(), "app_b".into()]
                ),
            ]
        );
        let only_subset = beam_with_imports(&["c", "crypto", "hash"], &[(2, 3, 2)]);
        assert!(crypto_calls_outside_subset(&[&only_subset]).is_empty());
    }

    #[test]
    fn whole_wasm_object_keys_distinguish_target_entry_and_order() {
        let raw: &[&[u8]] = &[b"one", b"two"];
        let mut options = Options {
            target: BuildTarget::Wasm32Wasi,
            use_oracle: true,
            defer_on_load: false,
            stress_gc: false,
            tier: beamc_wasm::Tier::Direct,
            entry: Some(("entry", "main", 0)),
            bundle: &Bundle::default(),
        };
        let command = object_key(raw, &options, None);
        options.stress_gc = true;
        assert_ne!(command, object_key(raw, &options, None));
        options.stress_gc = false;
        options.tier = beamc_wasm::Tier::CpsOnly;
        let cps = object_key(raw, &options, None);
        options.tier = beamc_wasm::Tier::MinBudget;
        let min = object_key(raw, &options, None);
        assert_ne!(command, cps);
        assert_ne!(command, min);
        assert_ne!(cps, min);
        options.tier = beamc_wasm::Tier::Direct;
        assert_ne!(command, object_key(&[b"two", b"one"], &options, None));
        options.target = BuildTarget::Wasm32Unknown;
        let reactor = object_key(raw, &options, None);
        assert_ne!(command, reactor);
        options.entry = None;
        assert_ne!(reactor, object_key(raw, &options, None));
    }

    #[test]
    fn wasm_object_key_includes_static_nif_names() {
        let opts = |bundle| Options {
            target: BuildTarget::Wasm32Wasi,
            use_oracle: true,
            defer_on_load: false,
            stress_gc: false,
            tier: beamc_wasm::Tier::Direct,
            entry: Some(("entry", "main", 0)),
            bundle,
        };
        let empty = Bundle::default();
        let bundle = Bundle {
            static_nifs: vec!["fixture".to_owned()],
            ..Bundle::default()
        };
        let empty = object_key(&[b"beam"], &opts(&empty), None);
        assert_ne!(empty, object_key(&[b"beam"], &opts(&bundle), None));
    }

    #[test]
    fn wasi_compiles_relocatable_object_without_entry() {
        let beam = include_bytes!("../tests/warm_fixtures/base/warm_mod.beam");
        let options = Options {
            target: BuildTarget::Wasm32Wasi,
            use_oracle: true,
            defer_on_load: false,
            stress_gc: false,
            tier: beamc_wasm::Tier::Direct,
            entry: None,
            bundle: &Bundle::default(),
        };
        let (object, _) =
            compile_beams(&[beam], &options, None, None, None, &mut Timings::default()).unwrap();
        assert!(object.starts_with(b"\0asm\x01\0\0\0"));
        assert!(object.windows(7).any(|bytes| bytes == b"linking"));
    }

    #[test]
    fn low_key_ignores_codegen_options_and_tracks_frontend_inputs() {
        let raw: &[&[u8]] = &[b"one", b"two"];
        let mut options = Options {
            target: BuildTarget::Wasm32Wasi,
            use_oracle: true,
            defer_on_load: false,
            stress_gc: false,
            tier: beamc_wasm::Tier::Direct,
            entry: Some(("entry", "main", 0)),
            bundle: &Bundle::default(),
        };
        let base = low_key(raw, &options, None);
        let bundle = Bundle {
            static_nifs: vec!["fixture".to_owned()],
            ..Bundle::default()
        };
        options.target = BuildTarget::Wasm32Unknown;
        options.stress_gc = true;
        options.tier = beamc_wasm::Tier::CpsOnly;
        options.entry = None;
        options.bundle = &bundle;
        assert_eq!(base, low_key(raw, &options, None));

        options.use_oracle = false;
        assert_ne!(base, low_key(raw, &options, None));
        options.use_oracle = true;
        options.defer_on_load = true;
        assert_ne!(base, low_key(raw, &options, None));
        options.defer_on_load = false;
        assert_ne!(base, low_key(&[b"two", b"one"], &options, None));
        assert_ne!(base, low_key(raw, &options, Some(&[Some(vec![true]), None])));
    }

    #[test]
    fn wasm_low_codec_round_trips_and_rejects_corrupt_entries() {
        let beam = include_bytes!("../tests/warm_fixtures/base/warm_mod.beam");
        let (decoded, reflection, _) = decode_with_reflection(
            &[beam.as_slice()],
            None,
            None,
            beamc_wasm::ModuleReflection::from_module,
        )
        .unwrap();
        let ssa = pipeline::lift_program_par_timed_with_mode(
            &decoded,
            false,
            &mut Timings::default(),
        )
        .unwrap();
        let mut low = pipeline::lower_program_par(&ssa).unwrap();
        low.functions[0].safepoints.push(Safepoint {
            block: 0,
            instr: 0,
            line: 7,
            roots: vec![
                (ValId(0), GcRootKind::TaggedTerm),
                (ValId(1), GcRootKind::RawHeapPtr),
                (ValId(2), GcRootKind::BinaryMatchBase),
            ],
        });
        low.records.push(SsaRecordDef {
            mod_atom: 0,
            name_atom: 0,
            exported: true,
            field_atoms: vec![0, 0],
            field_defaults: vec![None, Some(0)],
        });
        let mut sources = otp_boot::SourceDigests::new();
        sources.insert("warm_mod".into(), [0xAB; 32]);
        let encoded = encode_wasm_low(&low, &reflection, Some(&sources)).unwrap();
        let (dec_low, dec_ref, dec_sources) = decode_wasm_low(&encoded, true).unwrap();
        assert_eq!(dec_low, low);
        assert_eq!(dec_ref.len(), reflection.len());
        assert_eq!(dec_ref[0].metadata(), reflection[0].metadata());
        assert_eq!(dec_ref[0].atoms(), reflection[0].atoms());
        assert_eq!(dec_sources, Some(sources));
        assert!(decode_wasm_low(&encoded, false).is_none());
        assert!(decode_wasm_low(&encoded[..encoded.len() - 1], true).is_none());
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode_wasm_low(&trailing, true).is_none());
        let mut bad_magic = encoded.clone();
        bad_magic[0] ^= 0xff;
        assert!(decode_wasm_low(&bad_magic, true).is_none());

        let mut unsorted = reflection;
        let fun = |name: &str, arity| beamc_wasm::ReflectionFun {
            name: name.into(),
            arity,
            num_free: 0,
            old_index: 0,
            new_index: 0,
            old_uniq: 0,
        };
        let mut meta = unsorted[0].metadata().clone();
        meta.functions = vec![fun("z", 1), fun("a", 0)];
        unsorted[0] = beamc_wasm::ModuleReflection::from_parts(meta, vec![]);
        let unsorted_bytes = encode_wasm_low(&low, &unsorted, None).unwrap();
        assert!(decode_wasm_low(&unsorted_bytes, false).is_none());
    }

    #[test]
    fn wasm_low_cache_reuses_lowered_program_across_targets() {
        let beam = include_bytes!("../tests/warm_fixtures/base/warm_mod.beam");
        let dir = std::env::temp_dir().join(format!(
            "beamc-wasm-low-test-{}-{}",
            std::process::id(),
            cas::now_nanos()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cas = Cas::open(&dir).unwrap();
        let bundle = Bundle::default();
        let opts = |target, stress_gc, tier| Options {
            target,
            use_oracle: true,
            defer_on_load: false,
            stress_gc,
            tier,
            entry: None,
            bundle: &bundle,
        };
        let wasi_opts = opts(BuildTarget::Wasm32Wasi, false, beamc_wasm::Tier::Direct);
        let (_, hit) = compile_beams(
            &[beam],
            &wasi_opts,
            Some(&cas),
            None,
            None,
            &mut Timings::default(),
        )
        .unwrap();
        assert!(!hit);
        assert!(cas.contains(&low_key(&[beam], &wasi_opts, None)));

        let unk_opts = opts(BuildTarget::Wasm32Unknown, true, beamc_wasm::Tier::CpsOnly);
        let mut hit_timings = Timings::default();
        let (cached_obj, obj_hit) =
            compile_beams(&[beam], &unk_opts, Some(&cas), None, None, &mut hit_timings).unwrap();
        assert!(!obj_hit);
        assert!(hit_timings.stages.iter().all(|(name, _)| *name != "V4.lower_rt"));
        assert!(hit_timings.stages.iter().any(|(name, _)| *name == "cas.wasm_low_lookup"));

        let (fresh_obj, _) =
            compile_beams(&[beam], &unk_opts, None, None, None, &mut Timings::default()).unwrap();
        assert_eq!(cached_obj, fresh_obj);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
