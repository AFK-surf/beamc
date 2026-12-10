/-
The input premises of the optimizer passes that already have a changed-output proof (Front K2
table, 2026-12-10; rows 15–16 added by #925; rows 3 and 4, merge and dce, derived since the
cleanup migration; row 17 added by it): each is a `verify_code … = ok 0` (or `VerifiedFacts`) requirement on a pass's
input, still assumed by the stage that consumes it. Together with the Route B validators they
make up the optimizer layer of `top-obligations.sh`.

Each row names the Lean field that carries the premise today. The names are resolved when this
file is elaborated (double-backtick quotation), so a PR that proves a premise away and deletes
its field fails to build until the row is removed here too, which lowers `DEFAULT-BUILD` in the
same PR (rule R8; the optimizer layers are owed only by a build that runs the optimizer, so they
are counted apart from the certified build's `OPEN TOTAL`). A premise that becomes derived while its field stays (the stage now proves
it instead of assuming it) is removed here by the PR that derives it. A PR that replaces a field
by a new premise must rename the row and say why the new premise is an obligation.

Fields assumed only off the default chain are not rows: `Dce.StaticInput.verified` is still a
hypothesis of `PipelineDriverFinish.DceSite.of_static`, which no stage of
`OptimizerStaticRoute` uses (on the chain, `Cleanup.ofCleanupExecution` derives it).
-/
import BeamcProofs.Top.OptimizerRoute
import BeamcProofs.Opt.Extracted.FinishStaticStage
import BeamcProofs.Opt.Extracted.PeepholeStage

namespace BeamcProofs.Top

/-- One open input premise: its row in the K2 table, the field that states it, and the program
it constrains. -/
structure InputPremise where
  row : Nat
  field : Lean.Name
  subject : String

/-- The open input premises of the proved optimizer passes. -/
def optimizerInputPremises : List InputPremise := [
  ⟨1, ``BeamcProofs.Opt.Extracted.OptFold.LiteralChecks.static,
    "opt_fold: every function of the fold input (row 0 = lift output) passes verify_code"⟩,
  ⟨2, ``BeamcProofs.Opt.Extracted.Cleanup.StaticInput.facts,
    "cleanup: the cleanup input function has VerifiedFacts (every later cleanup phase derives its facts)"⟩,
  ⟨5, ``BeamcProofs.Opt.Extracted.InlineTco.TailChecks.verified,
    "tco: the inline output function passes verify_code"⟩,
  ⟨6, ``BeamcProofs.Opt.Extracted.InlineTco.HoistChecks.verified,
    "bsm hoist: the tco output function passes verify_code"⟩,
  ⟨7, ``BeamcProofs.Opt.Extracted.Sroa.AllVerified,
    "sroa: every function of inlineChecked.p passes verify_code"⟩,
  ⟨8, ``BeamcProofs.Opt.Extracted.ScalarPre.FoldChecks.static,
    "scalar fold: every function of each scalar_pre input (first: canon_cmps output)"⟩,
  ⟨9, ``BeamcProofs.Opt.Extracted.ScalarPre.UnboxChecks.static,
    "unbox: every function of the sroa_phis output"⟩,
  ⟨10, ``BeamcProofs.Opt.Extracted.ScalarPre.UnboxChecks.verified,
    "unbox middle: the unbox_ints output function passes verify_code"⟩,
  ⟨11, ``BeamcProofs.Opt.FullPassSound.Fold.PeepholeStaticInput.verified,
    "peephole: the scalar_pre / spec output function passes verify_code"⟩,
  ⟨12, ``BeamcProofs.Opt.FullPassSound.Gvn.VerifiedInput.checked,
    "gvn: the peephole output function passes verify_code"⟩,
  ⟨13, ``BeamcProofs.Opt.FullPassSound.Licm.HoistRoundDomain.checked,
    "licm: each round's input passes verify_code"⟩,
  ⟨14, ``BeamcProofs.Opt.Extracted.ScalarPost.StaticInput.second,
    "second cleanup and sink: the LICM output function has VerifiedFacts and RowsFit (sink derives its facts by cleanup_then_schedule_preserves); closing it needs LICM to preserve both, per round, and a RowsFit source for the LICM input (row 13 gives only verify_code)"⟩,
  -- Rows 15–16 (#925, K2 02:48): uncounted while the default chain had to leave the code
  -- unchanged; with the resumable stage instances and Route B the forwarding and peephole
  -- rewrites run, and then these are real premises with no source yet.
  ⟨15, ``BeamcProofs.Opt.Extracted.Finish.BranchRowChecks.accepted,
    "forward: the finish stage's first cleanup output passes verify_code (removed by K2 via cleanup_then_schedule_preserves)"⟩,
  ⟨16, ``BeamcProofs.Opt.FullPassSound.Fold.PeepholeStaticInput.targetVerified,
    "peephole: the peephole output passes verify_code, assumed by its soundness proof (removed by peephole_preserves from row 11)"⟩,
  ⟨17, ``BeamcProofs.Opt.Extracted.Cleanup.StaticInput.rows,
    "cleanup: the cleanup input function's rows fit in u32 (RowsFit; no runtime source since #912)"⟩,
  -- Row 18 (M1b): the scheduler step after each stage-boundary cleanup runs through
  -- `schedule_validated`; with validation on, a validated output is used on the validator's word.
  ⟨18, ``BeamcProofs.Opt.Extracted.Cleanup.ScheduledInput.validated,
    "Route B validator soundness (LV3): a scheduler output accepted by opt_verify.validate_same_cfg refines its input (ProductionOptStageR); removed by the LV0–LV3 validator theorem"⟩,
  -- Row 19 (M1b, 2026-12-10): `bsm::resume_known_starts` runs first in `tco_one` (the OTP xmerl
  -- whole-program fallback fix). Its preservation is assumed per slot; closing PR: the
  -- resume_known_starts preservation proof, due 2026-12-17.
  ⟨19, ``BeamcProofs.Opt.Extracted.InlineTco.RowChecks.resume,
    "bsm resume_known_starts: dropping a BsStartMatch on a value that is a match context on every execution (ctx_values) preserves the program (spec Prim.eval .bsStartMatch returns a context operand unchanged and never fails), and removing the blocks only their failure edges reached keeps verify_code; removed by its preservation proof"⟩
]

/-! The census (`scripts/top-obligations.sh`) reads the row count from the first guard and checks
it against the rows it parses, so a row written in a form the script does not parse fails the
census instead of being skipped. -/
#guard optimizerInputPremises.length = 17
#guard (optimizerInputPremises.map (·.field)).eraseDups.length = optimizerInputPremises.length
#guard (optimizerInputPremises.map (·.row)).eraseDups.length = optimizerInputPremises.length

end BeamcProofs.Top
