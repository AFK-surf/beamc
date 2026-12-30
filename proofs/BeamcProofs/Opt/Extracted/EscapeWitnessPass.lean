import BeamcProofs.Opt.Extracted.EscapeWitnessStep

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (NoEscapePostfixed ReadOnlyFunction ReuseOK UniqueSendTree)
open Specret (Functions)

/-- The checks use the live claim vector supplied to this entry point.
For the public verifier path, `apply_rows` also supplies the proof that
the vector is postfixed, subject to the verifier's claim-index bound. -/
def RuntimeChecks (fx : opt.facts.Facts) (index : ClaimIndex) (live : Slice Bool)
    (w : witness.EscapeWitness) (before : Functions) : Prop :=
  ∃ fn, before.val[w.func.val]? = some fn ∧
    match w.kind with
    | .StackAlloc => ReadOnlyFunction (Array.to_slice (Std.Array.empty witness.NoEscapeParam))
        index true live w.val fn
    | .MoveOnSend => ∃ defs, opt.cfg.def_sites fn = ok defs ∧
        UniqueSendTree fn defs.deref fx (UScalar.cast .Usize w.func) w.val
    | .InPlaceReuse dead => ∃ defs, opt.cfg.def_sites fn = ok defs ∧ ReuseOK fn defs.deref w.val dead

/-- Each successful witness is justified against the function at the
point it is processed. In-place reuse has a verified-site count and
does not change the instruction stream. -/
theorem ApplyAction.runtime_checks {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool}
    {w : witness.EscapeWitness} {before after : Functions} {stats next : opt.escape.EscapeStats}
    (action : ApplyAction fx index live w before stats after next true) :
    RuntimeChecks fx index live w before := by
  cases action with
  | stack kind atFn _ _ guard _ _ =>
    refine ⟨_, atFn, ?_⟩
    rw [kind]
    exact BeamcProofs.Opt.Escape.read_only_uses_idx_sound _ _ _ _ guard
  | send kind atFn defined _ guard _ _ =>
    refine ⟨_, atFn, ?_⟩
    rw [kind]
    exact ⟨_, defined, BeamcProofs.Opt.Escape.unique_tree_sound _ _ _ _ _ guard⟩
  | reuse kind atFn defined guard _ =>
    refine ⟨_, atFn, ?_⟩
    rw [kind]
    exact ⟨_, defined, BeamcProofs.Opt.Escape.reuse_ok_sound _ _ _ _ guard⟩

inductive WitnessScan (fx : opt.facts.Facts) (hints : Slice witness.EscapeWitness)
    (index : ClaimIndex) (live : Slice Bool) (input : Functions) (initial : opt.escape.EscapeStats) :
    Nat → Functions → opt.escape.EscapeStats → Prop where
  | start : WitnessScan fx hints index live input initial 0 input initial
  | next {i w before after stats decided final worked} :
      WitnessScan fx hints index live input initial i before stats →
      hints.val[i]? = some w →
      ApplyAction fx index live w before stats after decided worked →
      (if worked then ok decided else do
        let total ← decided.rejected + 1#u32
        ok { decided with rejected := total }) = ok final →
      WitnessScan fx hints index live input initial (i + 1) after final

theorem WitnessScan.rows {fx : opt.facts.Facts} {hints : Slice witness.EscapeWitness}
    {index : ClaimIndex} {live : Slice Bool} {initial final : opt.escape.EscapeStats}
    {before after : Functions} {n : Nat} (scan : WitnessScan fx hints index live before initial n after final) :
    List.Forall₂ (FunctionRows SameOperands) before.val after.val := by
  induction scan with
  | start => exact all_self (FunctionRows.refl (r := SameOperands) (fun _ => rfl)) _
  | next _ _ action _ prior =>
    exact all_trans (r := FunctionRows SameOperands)
      (fun ⦃a b c⦄ ab bc => FunctionRows.trans (r := SameOperands) (a := a) (b := b) (c := c)
        (fun ⦃_ _ _⦄ x y => Eq.trans x y) ab bc) prior action.rows

private theorem scan_witnesses {fx : opt.facts.Facts} {hints : Slice witness.EscapeWitness}
    {index : ClaimIndex} {live : Slice Bool} {initial final : opt.escape.EscapeStats}
    {before after : Functions}
    (run : opt.escape.apply_with_live_loop before fx hints live index initial 0#usize = ok (after, final)) :
    WitnessScan fx hints index live before initial hints.val.length after final := by
  unfold opt.escape.apply_with_live_loop at run
  refine loop_partial _ (fun (functions, stats, i) => i.val ≤ hints.val.length ∧
      WitnessScan fx hints index live before initial i.val functions stats)
    (fun (functions, stats) => WitnessScan fx hints index live before initial hints.val.length functions stats)
    ?_ _ ⟨Nat.zero_le _, .start⟩ _ run
  rintro ⟨functions, stats, i⟩ ⟨bound, prior⟩
  constructor
  · rintro ⟨_, _⟩ stop
    simp only [opt.escape.apply_with_live_loop.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have finish : hints.val.length ≤ i.val := by simpa using outside
      exact le_antisymm bound finish ▸ prior
  · rintro ⟨next, stats', j⟩ step
    obtain ⟨inc, w, decided, worked, found, action, counted⟩ := apply_attempt step
    have inside := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨by omega, inc.symm ▸ .next prior found action counted⟩

theorem apply_with_live_rows {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam} {live : Slice Bool}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply_with_live p fx hints claims live = ok (stats, q)) :
    ProgramRows SameOperands p q ∧
    ∃ index initial, opt.escape.full_claim_index claims p.functions.len = ok index ∧
      opt.escape.EscapeStats.Insts.CoreDefaultDefault.default = ok initial ∧
      WitnessScan fx hints index live p.functions initial hints.val.length q.functions stats := by
  unfold opt.escape.apply_with_live at run
  obtain ⟨index, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, defaulted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, stats'⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have scan := scan_witnesses loopRun
  exact ⟨⟨rfl, scan.rows⟩, index, initial, indexed, defaulted, scan⟩

theorem apply_rows {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam} {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q)) :
    ProgramRows SameOperands p q ∧
      ∃ live, opt.escape.verify_noescape p claims = ok live ∧
        (claims.val.length ≤ 2 ^ U32.numBits → NoEscapePostfixed p claims live.slice) ∧
        opt.escape.apply_with_live p fx hints claims live.deref = ok (stats, q) := by
  unfold opt.escape.apply at run
  obtain ⟨live, verified, applied⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨(apply_with_live_rows applied).1, live, verified,
    fun fits => BeamcProofs.Opt.Escape.verify_noescape_sound p claims live fits verified, applied⟩

end BeamcProofs.Opt.Extracted.EscapeFlags
