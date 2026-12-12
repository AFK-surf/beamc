//! The one build-mode decision shared by the optimizer, `lower_rt` and later the backend
//! (Front K / C2, 2026-12-10). Primitives only (`u64` mode bits, `u32` stage ids): a new enum
//! or struct reachable from two extraction slices would be translated twice and collide.

/// Certified build: only stages with a merged closing proof run unrestricted.
pub const CERTIFIED: u64 = 1;
/// Route B translation-validated optimizer steps on (they count as proven when set).
pub const OPT_VERIFY: u64 = 2;
/// The certified build: the mode `compile_program_certified` passes and the top theorems are
/// stated at (`certifiedMode` in `proofs/BeamcProofs/Top/Pipeline.lean` is this constant, as
/// extracted in the `orch` slice).
pub const CERTIFIED_BUILD: u64 = CERTIFIED | OPT_VERIFY;
/// With `CERTIFIED`: run the certified optimizer `opt::optimize_certified` (the stages of
/// `stage_gated`, every change validated; its hop is the open obligation `CERT-OPT`). Without it
/// the certified build's optimizer step is the identity.
pub const CERTIFIED_OPT: u64 = 4;
/// The certified build with the certified optimizer (`--certified-opt`).
pub const CERTIFIED_OPT_BUILD: u64 = CERTIFIED_BUILD | CERTIFIED_OPT;

// Optimizer stage ids (1–99).
pub const OPT_SCHEDULE: u32 = 1;
pub const OPT_REMAT: u32 = 2;
pub const OPT_UNROLL: u32 = 3;
pub const OPT_SPEC_LOOPS: u32 = 4;
pub const OPT_INLINE: u32 = 5;
pub const OPT_DUAL_ABI: u32 = 6;
pub const OPT_REDIRECT: u32 = 7;
pub const OPT_SPEC_RETURN: u32 = 8;
// Intraprocedural stages (one function at a time, same function count and signatures): the
// ones `opt::optimize_certified` can run once they are proven (workflow C, C1–C4).
pub const OPT_CLEANUP: u32 = 9;
pub const OPT_FORWARD: u32 = 10;
pub const OPT_FOLD: u32 = 11;
pub const OPT_CANON_CMPS: u32 = 12;
pub const OPT_PEEPHOLE: u32 = 13;
pub const OPT_GVN: u32 = 14;
pub const OPT_LICM: u32 = 15;
pub const OPT_SINK: u32 = 16;
pub const OPT_TCO: u32 = 17;
pub const OPT_BSM_HOIST: u32 = 18;
pub const OPT_SROA_PHIS: u32 = 19;
pub const OPT_UNBOX: u32 = 20;
/// One past the largest optimizer stage id (per-stage counter tables are this long).
pub const OPT_STAGE_END: u32 = 21;

// lower_rt stage ids (101–199, C2).
pub const LOWER_SPLIT_WIDE_OPS: u32 = 101;
pub const LOWER_ELIDE_FLOAT_CHECKS: u32 = 102;
pub const LOWER_LARGE_POOL: u32 = 103;

/// May `stage` run unrestricted in `mode`? Production (`CERTIFIED` unset): always. Certified:
/// only stages with a merged closing proof, the rows of `proofs/scoreboard/STAGES.tsv` whose
/// `proof` is not `-` (none yet; `scripts/check-stages.py` keeps the two equal: list each one
/// here as `stage == OPT_X`).
pub fn stage_proven(mode: u64, _stage: u32) -> bool {
    mode & CERTIFIED == 0
}

/// The stages `opt::optimize_certified` runs (with `CERTIFIED_OPT`), each change through the
/// gate in front of it: the rows of `proofs/scoreboard/STAGES.tsv` whose `gate` is not `none`
/// (`scripts/check-stages.py` keeps the two equal).
pub fn stage_gated(stage: u32) -> bool {
    stage == OPT_SCHEDULE || stage == OPT_REMAT
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn production_runs_everything_certified_only_proven() {
        assert!(stage_proven(0, OPT_INLINE) && stage_proven(0, LOWER_LARGE_POOL));
        assert!(!stage_proven(CERTIFIED, OPT_INLINE) && !stage_proven(CERTIFIED, LOWER_SPLIT_WIDE_OPS));
        let mut s = 1;
        while s < OPT_STAGE_END {
            assert!(!stage_proven(CERTIFIED_BUILD, s) && !stage_proven(CERTIFIED_OPT_BUILD, s));
            assert!(stage_proven(0, s));
            assert_eq!(stage_gated(s), s == OPT_SCHEDULE || s == OPT_REMAT);
            s += 1;
        }
    }
}
