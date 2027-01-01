import BeamcProofs.RouteB.Checker.JustifiesFrame
import BeamcProofs.RouteB.Checker.GrowWords
import BeamcProofs.RouteB.Checker.DeriveFrame

/-!
# `JUSTIFIES-OK` outside `Derive` (B3; DECIDE, on #1663)

The decision check keeps the run invariant `Ok`, accepted or rejected: `justifies` extends the arena
by machine-word nodes only (`wordGrow_justifies`, `JustifiesFrame.lean`), and `Ok` carries over such
a growth (`Ok.growWords`, `GrowWords.lean`) given that the arena after the call has its machine
children earlier (`KidsIn`) and is well formed (`ArenaWF`). Neither is kept step by step by
`justifies` (`Arena::intern` does not check that a child is earlier): both come, by prefix, from the
final arena's `arena_facts_ok` (`faEnd`, LV's STEP-SRC composition, 12-19 01:57), through
`OkStep`'s `Fin`. The value-side half of the frame (`jframe`: prefix and `Arena.WF`) needs neither:
the new nodes are machine words, which `Arena.WF` does not constrain (`absWF_wordGrow`).
The `Derive` case is the frame of `derive_decision`: it too adds machine-word nodes only
(DERIVE-DECISION-FRAME, `gtw_derive_decision`, `DeriveFrame.lean`), so no premise is left.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.JustifiesFrame (GTW FrW wordGrow_justifies gtw_derive_decision)
open BeamcProofs.SsaSym.Ext (absArena)

variable {S : Nat → Prop}

/-- `KidsIn` holds of every prefix (LV 12-19 02:00: `Fin` downward closed). -/
theorem KidsIn.of_prefix {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : a.nodes.val <+: a'.nodes.val)
    (k : KidsIn a') : KidsIn a := by
  intro x w hx c hc hne
  have hx' : (BeamcProofs.RouteB.Checker.MachInv.wArena a')[x]? = some w := by
    obtain ⟨t, ht⟩ := pre
    have hl : x < (BeamcProofs.RouteB.Checker.MachInv.wArena a).length :=
      (List.getElem?_eq_some_iff.mp hx).1
    have e : BeamcProofs.RouteB.Checker.MachInv.wArena a' =
        BeamcProofs.RouteB.Checker.MachInv.wArena a ++
          t.map BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf := by
      simp only [BeamcProofs.RouteB.Checker.MachInv.wArena, ← ht, List.map_append]
    rw [e, List.getElem?_append_left hl]; exact hx
  exact k x w hx' c hc hne

/-- `ArenaWF` holds of every prefix. -/
theorem ArenaWF.of_prefix {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : a.nodes.val <+: a'.nodes.val)
    (h : ArenaWF a') : ArenaWF a := by
  refine ⟨fun j o x y hj => ?_, Nat.le_trans pre.length_le h.2⟩
  have pa : absArena a <+: absArena a' := by
    obtain ⟨t, ht⟩ := pre
    exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩
  rcases hj with hj | hj
  · exact h.1 j o x y (.inl (BeamcProofs.RouteB.Cut.Wexpand.prefix_get pa hj))
  · exact h.1 j o x y (.inr (BeamcProofs.RouteB.Cut.Wexpand.prefix_get pa hj))

/-- A growth by machine-word nodes keeps the value side well formed (`Arena.WF` constrains only
`op` / `fails` nodes; a machine-word node abstracts to `fresh` or `word`). -/
theorem absWF_wordGrow {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} (g : WordGrow a a')
    (wf : (absArena a).WF) : (absArena a').WF := by
  intro j o x y hj
  by_cases jl : j < a.nodes.val.length
  · have same : (absArena a')[j]? = (absArena a)[j]? := by
      obtain ⟨t, ht⟩ := g.pre
      simp only [absArena, List.getElem?_map, ← ht, List.getElem?_append_left jl]
    rw [same] at hj; exact wf j o x y hj
  · have hj' : ∃ n, a'.nodes.val[j]? = some n ∧
        (BeamcProofs.SsaSym.Ext.absNode n = .op o x y ∨ BeamcProofs.SsaSym.Ext.absNode n = .fails o x y) := by
      rcases hj with hj | hj <;>
      · simp only [absArena, List.getElem?_map, Option.map_eq_some_iff] at hj
        obtain ⟨n, hn, e⟩ := hj
        first | exact ⟨n, hn, .inl e⟩ | exact ⟨n, hn, .inr e⟩
    obtain ⟨n, hn, e⟩ := hj'
    rcases absNode_word (g.words j n (by omega) hn) with ⟨k, hk⟩ | ⟨w, hw⟩ <;>
      rcases e with e | e <;> simp_all

/-- **`JUSTIFIES-OK`**: `justifies` keeps `Ok` whatever it returns, given the
arena after it is `Fin` (`KidsIn ∧ ArenaWF ∧ LitsIn`). -/
theorem justOk_of
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {d : BeamcCore.Opt.certfmt.Decision} {node : Std.U32} {holds b : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w'))
    (kids : KidsIn ar') (wf : ArenaWF ar') (lin : LitsIn S ar') (hok : Ok S f V ar ps) : Ok S f V ar' ps := by
  have fr : FrW ar ar' := wordGrow_justifies gtw_derive_decision h
  exact Ok.growWords ⟨fr.1.1, fr.2.1⟩ kids wf lin hok

/-- The `justOk` hypothesis of `okStep_src` and its `SwitchSrc` / goto siblings (accepting). -/
theorem justOk_forall
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps :=
  fun _ _ _ _ _ _ _ _ _ h _ fin o => justOk_of h fin.1 fin.2.1 fin.2.2 o

/-- The `justOk` hypothesis of the switch lemmas: `Ok` of any walk state `q`, not only the one `justifies` read. -/
theorem justOk_forall'
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q :=
  fun _ _ _ _ _ _ _ _ _ h _ fin q o =>
    have fr := wordGrow_justifies gtw_derive_decision h
    Ok.growWords ⟨fr.1.1, fr.2.1⟩ fin.1 fin.2.1 fin.2.2 o

/-- The `jframe` hypothesis of `okStep_src` and its siblings, unchanged in shape: the accepted
arena extends the input on the mirror and keeps it well formed. -/
theorem jframe_forall :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) := by
  intro ar ps px d node holds w ar' w' h _ _
  have fr : FrW ar ar' := wordGrow_justifies gtw_derive_decision h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2.1⟩
  exact ⟨g.absPre, absWF_wordGrow g⟩

/-- The `jframe` hypothesis of `switch_step` / `switch_loop` / `ok_src_switch` / `src_switch_sound`:
as `jframe_forall`, and the input had not overflowed (overflow is sticky). -/
theorem jframe_forall' :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false := by
  intro ar ps px d node holds w ar' w' h nov _
  have fr : FrW ar ar' := wordGrow_justifies gtw_derive_decision h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2.1⟩
  refine ⟨g.absPre, absWF_wordGrow g, ?_⟩
  cases e : ar.overflow
  · rfl
  · rw [fr.1.2 e] at nov; cases nov

/-- As `jframe_forall'`, for a `justifies` call that returned `false` (tried before another polarity). -/
theorem jframe_forall_false' :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false := by
  intro ar ps px d node holds w ar' w' h nov _
  have fr : FrW ar ar' := wordGrow_justifies gtw_derive_decision h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2.1⟩
  refine ⟨g.absPre, absWF_wordGrow g, ?_⟩
  cases e : ar.overflow
  · rfl
  · rw [fr.1.2 e] at nov; cases nov

/-- As `justOk_forall'`, for a `justifies` call that returned `false`. -/
theorem justOk_forall_false'
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q :=
  fun _ _ _ _ _ _ _ _ _ h _ fin q o =>
    have fr := wordGrow_justifies gtw_derive_decision h
    Ok.growWords ⟨fr.1.1, fr.2.1⟩ fin.1 fin.2.1 fin.2.2 o

end BeamcProofs.RouteB.Cut.Word
