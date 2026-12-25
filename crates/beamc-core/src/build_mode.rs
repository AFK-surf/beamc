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
/// CUT-SWITCH (feature switch until the Lean composition lands, P1 page 12-14): with
/// `CERTIFIED`, the selected program is accepted by Route B (`certcheck_mach::check_program_cut`:
/// E2 segments + `check_mach` on the witness's `cut_certs`) **instead of** Route A's strict linear
/// checker (`mach_verify::linear::check_program_strict`); never both, never either.
pub const CUT_SWITCH: u64 = 4;

/// `mode` with CUT-SWITCH set: the **only** place a mode gets `CUT_SWITCH`. Crate-private, and
/// its only non-test caller is `compile_program_certified_cut`, which the driver calls only for
/// `--certified --cut-switch`: no other build reaches the Route B branch of `compile_program_with`
/// (`scripts/check-cut-switch-unset.sh` checks the callers and keeps every other mention of
/// `CUT_SWITCH` a read).
pub(crate) const fn with_cut_switch(mode: u64) -> u64 {
    mode | CUT_SWITCH
}

// Optimizer stage ids (1–99).
pub const OPT_SCHEDULE: u32 = 1;
pub const OPT_REMAT: u32 = 2;
pub const OPT_UNROLL: u32 = 3;
pub const OPT_SPEC_LOOPS: u32 = 4;
pub const OPT_INLINE: u32 = 5;
pub const OPT_DUAL_ABI: u32 = 6;
pub const OPT_REDIRECT: u32 = 7;
pub const OPT_SPEC_RETURN: u32 = 8;

// lower_rt stage ids (101–199, C2).
pub const LOWER_SPLIT_WIDE_OPS: u32 = 101;
pub const LOWER_ELIDE_FLOAT_CHECKS: u32 = 102;
pub const LOWER_LARGE_POOL: u32 = 103;

/// May `stage` run unrestricted in `mode`? Production (`CERTIFIED` unset): always. Certified:
/// only stages with a merged proof; the Route B validated ones (schedule, remat) when
/// `OPT_VERIFY` is also set. Stages not listed here are the proven ones and do not ask.
pub fn stage_proven(mode: u64, stage: u32) -> bool {
    if mode & CERTIFIED == 0 || stage == LOWER_SPLIT_WIDE_OPS {
        true
    } else if stage == OPT_SCHEDULE || stage == OPT_REMAT {
        mode & OPT_VERIFY != 0
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn production_runs_everything_certified_only_proven() {
        assert!(stage_proven(0, OPT_INLINE) && stage_proven(0, LOWER_LARGE_POOL));
        assert!(!stage_proven(CERTIFIED, OPT_INLINE) && stage_proven(CERTIFIED, LOWER_SPLIT_WIDE_OPS));
        assert!(!stage_proven(CERTIFIED, OPT_SCHEDULE));
        assert!(stage_proven(CERTIFIED | OPT_VERIFY, OPT_SCHEDULE));
        assert!(stage_proven(CERTIFIED | OPT_VERIFY, OPT_REMAT));
        assert!(!stage_proven(CERTIFIED | OPT_VERIFY, OPT_SPEC_LOOPS));
    }
}
