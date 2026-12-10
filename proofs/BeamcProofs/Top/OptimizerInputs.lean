/-
The 14 input premises of the optimizer passes that already have a changed-output proof (Front K2
table, 2026-12-10): each is a `verify_code … = ok 0` (or `VerifiedFacts`) requirement on a pass's
input, still assumed by the stage that consumes it. Together with the Route B validators they
make up the optimizer layer of `top-obligations.sh`.

Each row names the Lean field that carries the premise today. The names are resolved when this
file is elaborated (double-backtick quotation), so a PR that proves a premise away and deletes
its field fails to build until the row is removed here too, which lowers `OPEN TOTAL` in the
same PR (rule R8). A premise that becomes derived while its field stays (the stage now proves
it instead of assuming it) is removed here by the PR that derives it. A PR that replaces a field
by a new premise must rename the row and say why the new premise is an obligation.
-/
import BeamcProofs.Top.OptimizerRoute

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
  ⟨2, ``BeamcProofs.Opt.Extracted.Cleanup.PruneChecks.verified,
    "prune: the cleanup input function passes verify_code"⟩,
  ⟨3, ``BeamcProofs.Opt.Extracted.Cleanup.MergeChecks.verified,
    "merge: the prune output function passes verify_code"⟩,
  ⟨4, ``BeamcProofs.Opt.FullPassSound.Dce.StaticInput.verified,
    "dce: the input of both sweeps passes verify_code"⟩,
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
  ⟨14, ``BeamcProofs.Opt.Extracted.ScalarPost.SinkChecks.verified,
    "sink: the second cleanup output function passes verify_code"⟩
]

end BeamcProofs.Top
