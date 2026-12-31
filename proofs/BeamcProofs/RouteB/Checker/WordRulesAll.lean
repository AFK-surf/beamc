import BeamcProofs.RouteB.Checker.WordRuleCmp
import BeamcProofs.RouteB.Checker.WordRuleHdr
import BeamcProofs.RouteB.Checker.WordRuleFunArity

/-!
# Every word rule is sound (DECIDE-SOUND (a); B3)

The ten handled codes, each proved, through `word_rule_sound_ofRun`: `JustifiesFails`' and the src
decisions' `word_rule` half, for the side condition `wexpand` is proved sound under.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck

/-- **Word-rule soundness**, under `RunFacts`. -/
theorem word_rule_sound (r : Std.U16) : RuleSoundRun Wexpand.WexpandSideAt r RunFacts :=
  word_rule_sound_ofRun
    (rule_sound_W_TERM_ADD Wexpand.wexpandSoundThm fun s => s.noOvf)
    (rule_sound_W_I64_CMP Wexpand.wexpandFrameThm Wexpand.wexpandSoundThm vlkLive)
    (rule_sound_W_EXACT_EQ_IMM Wexpand.wexpandSoundThm)
    (rule_sound_W_UNBOX Wexpand.wexpandSoundThm)
    (rule_sound_W_TERM_ORDER Wexpand.wexpandSoundThm)
    (rule_sound_W_I64_ARITH Wexpand.wexpandSoundThm fun s => s.noOvf)
    (rule_sound_W_HDR_ARITY Wexpand.wexpandSoundThm)
    (rule_sound_W_TYPE_SET_bin Wexpand.wexpandSoundThm)
    rule_sound_W_TERM_CMP
    rule_sound_W_PRIM_BOOL
    (rule_sound_W_FUN_ARITY Wexpand.wexpandSoundThm) r

end BeamcProofs.RouteB.Cut.Word
