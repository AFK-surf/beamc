import BeamcProofs.RouteB.Checker.WordRules
import BeamcProofs.RouteB.Checker.WexpandAlive
import BeamcProofs.RouteB.Checker.JustifiesFrame
import BeamcProofs.RouteB.Checker.WordRuleRun

/-!
# The operands of a word rule, from the epoch's alive leaves (DECIDE-SOUND (a); B3)

`word_rule` expands the decision's operands and passes the words to the rule named. Under
`RunFacts.alive` an expanded word represents its operand's value with no fact about the literal
(`opnd_repr`): `wexpand` answers only over alive leaves.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The gate before every rule: both operands expanded, and the leaves kept. -/
theorem rule_gate {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {a b wa wb : Std.U32}
    {work2 work' : Std.U64} {body : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)}
    (h : (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
      else if (b != ssa_sym.sym.NONE) = true then
        (if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
         else do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then body else ok (false, ar2, work2))
      else do
        let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
        if k = true then body else ok (false, ar2, work2)) = ok (true, ar', work')) :
    wa ≠ ssa_sym.sym.NONE ∧ (b ≠ ssa_sym.sym.NONE → wb ≠ ssa_sym.sym.NONE) ∧
      body = ok (true, ar', work') := by
  have tail : (do
      let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
      if k = true then body else ok (false, ar2, work2)) = ok (true, ar', work') →
      body = ok (true, ar', work') := by
    intro h
    obtain ⟨k, -, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hk : k = true
    · rw [if_pos hk] at h; exact h
    · rw [if_neg hk] at h; ok_inj h; exact h.1.elim
  by_cases hwa : wa = ssa_sym.sym.NONE
  · rw [if_pos hwa] at h; ok_inj h; exact h.1.elim
  rw [if_neg hwa] at h
  by_cases hb : (b != ssa_sym.sym.NONE) = true
  · rw [if_pos hb] at h
    by_cases hwb : wb = ssa_sym.sym.NONE
    · rw [if_pos hwb] at h; ok_inj h; exact h.1.elim
    · rw [if_neg hwb] at h; exact ⟨hwa, fun _ => hwb, tail h⟩
  · rw [if_neg hb] at h
    exact ⟨hwa, fun e => absurd (by simpa using e) hb, tail h⟩

/-- A rule's result, repacked with the work counter. -/
theorem rule_ret {r : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)} {w work' : Std.U64}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : (do let (b, ar3) ← r; ok (b, ar3, w) :
      Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work')) :
    r = ok (true, ar') := by
  obtain ⟨⟨b1, ar3⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (b1, ar3, w) = ok (true, ar', work') at h
  ok_inj h
  obtain ⟨rfl, rfl, -⟩ := h
  exact hs

/-- **An expanded term operand's word represents its value**, over alive leaves. -/
theorem opnd_repr {Side : SideT} (hwx : WexpandSoundThm Side) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} {ρ : Nat → BitVec 64}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits} {alive : Slice Std.U32}
    {ep : Std.U32} (hov : T.overflow = false) (hp : PathVal (wArena T) E ρ) (hep : E.epoch = ep.val)
    (vs : ValSem f V T E) (hl : LitsTrue ρ lits) (hawf : ArenaWF T)
    (side : Side f V E ρ T lits alive ep) (live : ∀ u ∈ alive.val, E.live u.val)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {x w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_word.wexpand ar lits alive x ep work = ok (w, ar1, work1))
    (hw : w ≠ ssa_sym.sym.NONE) (g : Wexpand.Grows ar1 T)
    (fx : BeamcProofs.SsaSym.LaneFits (some .Term)
      (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x.val)) {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x.val = some v) :
    FullRepr E.view (ρ w.val) v := by
  have la := lane_of vs fx hv
  have r := hwx f V E ρ T lits alive ep hov hp hep vs hl hawf side ar x work w ar1 work1 h hw g.1
    (no_ovf_back g.2 hov) (Wexpand.liveVals_of_alive hawf.2 h hw g live) v hv
  rw [la] at r
  simpa only [LaneRepr] using r

/-- **A decision node with two term operands**: its value is the operation's on the operands'. -/
theorem cond_op2 {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} {E : WEnv}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (vs : ValSem f V T E) {cond a b : Std.U32} {op : Std.U16}
    (hget : T.nodes.val[cond.val]? = some (.Op op a b)) (h14 : op.val ≠ 14)
    (hsig : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool))
    (hbn : b ≠ ssa_sym.sym.NONE) (hsome : (E.valNode cond.val).isSome) :
    ∃ va vb v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V a.val = some va ∧
      BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V b.val = some vb ∧
      BeamcProofs.SsaSym.evalOpX V.names op.val va (some vb) = some v ∧
      E.valNode cond.val = some (BeamcProofs.SsaSym.valLane v, v) ∧
      BeamcProofs.SsaSym.LaneFits (some .Term)
        (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) a.val) ∧
      BeamcProofs.SsaSym.LaneFits (some .Term)
        (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) b.val) := by
  have hT := absArena_op hget h14
  have hbv : b.val ≠ BeamcProofs.SsaSym.NONE := fun e =>
    hbn (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
  obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
  have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget] at e; cases e)).resolve_right
    fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget] at e; cases e)
  obtain ⟨va, hva, hcase⟩ := denote_op_some hT hd
  rcases hcase with ⟨e, -⟩ | ⟨-, vb, hvb, he⟩
  · exact absurd e hbv
  obtain ⟨ins, out, hs, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
  rw [hsig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨fa, fb⟩ := hm
  exact ⟨va, vb, v, hva, hvb, he, by rw [hv, ht], fa, fb.resolve_left hbv⟩

/-- A `Bool` value of the decision node is its truth value. -/
theorem condIs_of {E : WEnv} {cond : Nat} {v : FullVal} {holds : Bool}
    (h : E.valNode cond = some (BeamcProofs.SsaSym.valLane v, v)) (hv : v = .bool holds) :
    CondIs E cond holds := by
  subst hv; exact h

/-- Growth of a rule that has run, from its frame. -/
theorem grows_of_gtw {α : Type} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {m : Result α}
    {g : α → BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.RouteB.Checker.JustifiesFrame.GTW ar m g) {x : α} (hx : m = ok x) :
    Wexpand.Grows ar (g x) := (h x hx).1

/-- An accepted `Eq` test of two words on a true literal. -/
theorem lit_says_eq {ar ar1 T : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (hc : ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok c)
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (true, ar1))
    (hov : T.overflow = false) (g : Wexpand.Grows ar1 T) (hp : PathVal (wArena T) E ρ)
    (hlit : LitTrue ρ lit.val pol) : (ρ a.val = ρ b.val) ↔ holds = true := by
  have e0 : c = 0#u8 := Wexpand.cc_val hc
  subst e0
  have r := lit_says_true (cond := .Eq) h (no_ovf_back g.2 hov) g.1 hp (by decide) rfl hlit
  simp only [cmpCond, Option.some.injEq] at r
  rw [← r]; simp

/-- An accepted signed `Lt` test of two words on a true literal. -/
theorem lit_says_lt {ar ar1 T : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (hc : ssa_sym.sym.cond_code beamc_core.mach.Cond.Lt = ok c)
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (true, ar1))
    (hov : T.overflow = false) (g : Wexpand.Grows ar1 T) (hp : PathVal (wArena T) E ρ)
    (hlit : LitTrue ρ lit.val pol) : (ρ a.val).slt (ρ b.val) = holds := by
  have e0 : c = 2#u8 := Wexpand.cc_val hc
  subst e0
  have r := lit_says_true (cond := .Lt) h (no_ovf_back g.2 hov) g.1 hp (by decide) rfl hlit
  simpa only [cmpCond, Option.some.injEq] using r

/-- An `Imm` node's word. -/
theorem imm_word_of {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (hp : PathVal (wArena T) E ρ) (g : Wexpand.Grows ar T) {w : Std.U32} {c : Std.U64}
    (h : ssa_sym.sym.Arena.imm_of ar w = ok (some c)) : ρ w.val = c.bv := by
  rw [hp.imm _ _ (Wexpand.word_node (Wexpand.imm_of_some h) g rfl), Wexpand.ofNat_val_u64]

end BeamcProofs.RouteB.Cut.Word
