//! Wasm compilation starts after the target-independent BEAM and SSA stages.

use beamc_core::beam::BeamModule;
use beamc_core::witness::ProgramWitness;
use beamc_core::CompileError;

use crate::cas::{self, Cas, Sha256};
use crate::module_reflection::decode_with_reflection;
use crate::target::BuildTarget;
use crate::{
    drop_in_background, encode_func_masks_salt, extract_original_entries, fbip_stats_path,
    otp_boot, pipeline, prune_unreachable_functions, prune_unreachable_literals,
    select_bif_families, write_fbip_stats, Bundle, Timings,
};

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

fn object_key(
    raw: &[&[u8]],
    options: &Options<'_>,
    func_masks: Option<&[Option<Vec<bool>>]>,
) -> cas::CacheKey {
    // Module order controls on-load order. Keep it in the key even when all digests match.
    let digests = pipeline::par_map(raw, |_, bytes| Sha256::digest(bytes));
    let mut masks = Vec::new();
    encode_func_masks_salt(func_masks, &mut masks);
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
            &masks,
        ],
    )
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
    let key = cache.map(|cache| (cache, object_key(raw, options, func_masks)));
    if let Some((cache, key)) = &key {
        let hit = cache.get_checked(key);
        timings.mark("cas.wasm_object_lookup");
        if let Some(bytes) = hit {
            if let Some(modules) = predecoded {
                drop_in_background(modules);
            }
            return Ok((bytes, true));
        }
    }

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
    let ssa = pipeline::lift_program_par_timed_with_mode(&beam, options.defer_on_load, timings)?;
    let original_entries = extract_original_entries(&beam);
    let witness = if options.use_oracle {
        beamc_oracle::plan_program_timed(&beam, &ssa, &mut |s| timings.mark(s))
    } else {
        ProgramWitness::default()
    };
    drop_in_background(beam);
    let (mut optimized, stats) = pipeline::optimize_program_par(&ssa, &witness, None, timings)?;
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
        },
        on_load_digests: on_load_digests.as_deref(),
    };
    let object = beamc_wasm::compile_program(&low, reflection, &codegen)?;
    drop_in_background(low);
    timings.mark("Wasm.codegen");
    // A whole-program optimizer fallback (warned about) is never cached: the next build runs
    // the optimizer, and warns, again.
    if let Some((cache, key)) = key.filter(|_| !stats.fell_back) {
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
}
