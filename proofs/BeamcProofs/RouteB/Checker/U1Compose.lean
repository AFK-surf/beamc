import BeamcProofs.RouteB.Checker.Rule6Args
import BeamcProofs.RouteB.Checker.U1Raised
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.RouteB.Checker.JustifiesWord
import BeamcProofs.RouteB.Checker.JustifiesWordProof
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.ArenaFacts

/-!
# U1, the composition layer (LV): discharging `src_taken_sound`'s `u1raised`

`SsaSym/SrcWalk.lean` `src_taken_sound` takes `u1raised`: at a src `CallBif dst ma fa xs (some t)`
row whose exception check decided `raised`, the src operands read to `vs` and the src `callBif`
raises (with some trace; P2 (b+), 12-16). P1's `u1raised_of_barrier` gives that from facts about
the paired machine call. This file supplies those facts from what the composition layer sees at a
paired BIF barrier:

* **BAR-ROW** (`barrier_rowSat`): the machine step at a `CallFunc` whose thunk is `bifDirect` is
  that call and satisfies its row, whose `sem` is `.bifDirect` (`Sim.F0.step_call'`, V2 12-16);
* **the arguments** (`args_fullRepr`): the barrier pairing's `BarArgsDenote` (P1
  `pair_barrier_args`) read in the composition's coherent valuation of the barrier's epoch, at the
  `Term` lane, with the valuation's argument words being the machine's argument registers and the
  valuation's view below the machine's heap view;
* `world`, `modm`, `key`, `nv` as `u1raised_of_barrier` takes them.

Named premises of this Draft (OPEN rows, see `RULES.md`):
* `words` — **BARRIER-ARGS-AT-EPOCH** (RC #1680): at the barrier, the valuation's word of argument
  node `i` is the machine's argument register `2 + i`;
* `term` — **U1-ARGS-PRESENT** (`term` half): every src operand value is of the `Term` lane (the
  pending `NotRaw` typing tightening, #1774); the read itself is `u1raised`'s input (`hvs`, P2
  `f365c6f0`: `src_taken_exc_sound` derives it from `safe`);
* `key` — **BIF-KEY** (LV / E2): the machine's key register names the src `(ma, fa, |xs|)`;
* `world`, `nv` — **U1-WORLD** / **U1-NV** (LV): the src process's world is the machine's (an
  `InvBody` conjunct to add), and the walk's justified `SetCC(Eq, result, THE_NON_VALUE)` read
  through the coherent valuation after the call.
-/

namespace BeamcProofs.RouteB.Checker.U1Compose

open Aeneas Aeneas.Std Result

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace FullVal)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Spec.FullSsa (Operand Operand.read)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal HoldsM RegHolds FlagState ofExtractedLeaf decodeLeaf)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Checker.Rule6Args (BarArgsDenote)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog}

/-- **BAR-ROW.** At a `CallFunc` site whose callee is the `bifDirect` thunk, any machine step is the
call and satisfies the thunk's row, whose `sem` is `.bifDirect` (for the production table,
`abiTable`, by `rfl`). -/
theorem barrier_rowSat {tbl : AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W}
    {tr : Trace} (hc : tbl.calleeAt prog s.func s.m.pc = some (.thunk .bifDirect))
    (hsem : (tbl.row (.thunk .bifDirect)).sem = .bifDirect)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .bifDirect)) s tr s' ∧
      (tbl.row (.thunk .bifDirect)).sem = .bifDirect :=
  ⟨(BeamcProofs.Sim.F0.step_call' hc e).2, hsem⟩

/-- The production table's `bifDirect` row is a `bifDirect` row. -/
theorem abiTable_bifDirect_sem (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect)).sem = .bifDirect :=
  rfl

/-- A successful operand read gives each operand register a value. -/
theorem present_of_read {regs : RegFile} {entry : List BeamcCore.Opt.ssa.ValId} :
    ∀ (xs : List BeamcCore.Opt.ssa.ValId) {vs : List FullVal},
      (xs.map (operand entry)).mapM (Operand.read regs) = some vs →
      ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: xs, vs, h, i, hi => by
    simp only [List.map_cons, List.mapM_cons] at h
    cases ha : Operand.read regs (operand entry x) with
    | none => simp [ha] at h
    | some a =>
      cases hb : (xs.map (operand entry)).mapM (Operand.read regs) with
      | none => simp [ha, hb] at h
      | some rest =>
        cases i with
        | zero => exact ⟨a, by simpa [operand, Operand.read] using ha⟩
        | succ i => exact present_of_read xs hb i (by simpa using hi)

/-- **The arguments.** The barrier pairing's `BarArgsDenote`, read in a coherent valuation of the
barrier's epoch whose argument words are the machine's argument registers and whose view lies
below the machine's heap view, gives `u1raised_of_barrier`'s `args`. -/
theorem args_fullRepr {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : BeamcCore.CertCheck.certcheck_word.Lits}
    {ep : Aeneas.Std.U32} {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile}
    {xs : List BeamcCore.Opt.ssa.ValId} {bargs : List Aeneas.Std.U32}
    {psB : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (bad : BarArgsDenote f V ar lits ep entry regs xs bargs psB)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar) Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar Ew) (lt : LitsTrue ρ lits)
    (asound : BeamcProofs.RouteB.Checker.Rule6Args.AllocWordSound V psB ρ ar Ew.view)
    (live : ∀ i (hi : i < bargs.length), LiveSub Ew ar bargs[i])
    {sm : MachEv.State W}
    (words : ∀ i (hi : i < bargs.length), arch.arg sm.m (2 + i) = ρ bargs[i].val)
    (vle : Ew.view.Le (heapView arch prog sm))
    (present : ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v)
    (term : ∀ i (hi : i < xs.length) v, regs (slot entry xs[i]) = some v → valLane v = .Term) :
    ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v ∧
      FullRepr (heapView arch prog sm) (arch.arg sm.m (2 + i)) v := by
  intro i hi
  have ha : i < bargs.length := bad.1 ▸ hi
  obtain ⟨v, hv⟩ := present i hi
  refine ⟨v, hv, ?_⟩
  have lr := bad.2 Ew ρ pv hep vsem lt asound i hi ha (live i ha) v hv
  rw [term i hi v hv] at lr
  rw [words i ha]
  exact FullRepr.mono vle lr

/-! ## U1-NV (b): the return register after a raised call -/

/-- **The barrier result's word is `THE_NON_VALUE`** when the exception check's condition node
`SetCC(Eq, res₀, nv)` (`nv` the immediate `TERM_THE_NON_VALUE = 0x13`) holds in the valuation
(`ρ raised = boolWord true`: row 9's word layer, `JustifiesWord`, B3). `PathVal.setCC` evaluates the
compare, `boolWord` is injective, `PathVal.imm` gives `nv`'s word. -/
theorem res_word_of_raised {ar : WArena} {Ew : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal ar Ew ρ) {raised : Nat} {c : Aeneas.Std.U8} {res₀ nv : Aeneas.Std.U32}
    (hs : ar[raised]? = some (.SetCC c res₀ nv)) (hc : condOfCode c.val = some .Eq)
    {k : Aeneas.Std.U64} (hn : ar[u nv]? = some (.Imm k)) (hk : k.val = 19)
    (hr : ρ raised = BeamcProofs.Sim.boolWord true) :
    ρ (u res₀) = theNonValue := by
  have e := pv.setCC raised c res₀ nv .Eq _ hs hc rfl
  rw [hr] at e
  have hnv : ρ (u nv) = theNonValue := by
    rw [pv.imm _ k hn, hk]; rfl
  by_cases h : ρ (u res₀) = ρ (u nv)
  · rw [h, hnv]
  · exfalso
    simp only [BeamcProofs.Sim.cmpCond, h, decide_false] at e
    exact absurd e (by decide)

/-- **U1-NV (b)**: after the call, the machine's return register holds `THE_NON_VALUE`. The walk's
coherence at the state after the barrier (`HoldsM.regs`) reads `retReg` as the result node's word
(`finish_barrier` rebinds the result to `retReg`, `RegHolds st retReg res₀`). -/
theorem nv_of_raised {ar : WArena} {Ew : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (pv : PathVal ar Ew ρ) (hm : HoldsM ρ φ Ew st R') {raised : Nat} {c : Aeneas.Std.U8}
    {res₀ nv : Aeneas.Std.U32} (hs : ar[raised]? = some (.SetCC c res₀ nv))
    (hc : condOfCode c.val = some .Eq) {k : Aeneas.Std.U64} (hn : ar[u nv]? = some (.Imm k))
    (hk : k.val = 19) (hr : ρ raised = BeamcProofs.Sim.boolWord true)
    {retReg : Nat} (bound : RegHolds st retReg (u res₀)) :
    R'.reg retReg = theNonValue := by
  rw [hm.regs retReg _ bound]
  exact res_word_of_raised pv hs hc hn hk hr

/-- `exc_decide` deciding `raised` (P1's `exc_decide_raised` with the check's nodes kept): the
immediate `nv := TERM_THE_NON_VALUE`, the check node `raised := SetCC(Eq, res[0], nv)`, both in the
arena `arm` the decision `d` reads. -/
theorem exc_decide_raised_nodes {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Aeneas.Std.Slice Aeneas.Std.U32}
    {handler : Aeneas.Std.U32} {w w' : Aeneas.Std.U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      .ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w')) :
    ∃ (arm : BeamcCore.Opt.ssa_sym.sym.Arena) (d : BeamcCore.CertCheck.certfmt.Decision)
      (raised nv i2 : Aeneas.Std.U32) (i1 : Aeneas.Std.U8),
      arm.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = .ok (some d, ps') ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.justifies arm ps' px d raised true w =
        .ok (true, ar', w') ∧ ar'.overflow = false ∧
      BeamcCore.CertCheck.ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = .ok i1 ∧
      Aeneas.Std.Slice.index_usize res 0#usize = .ok i2 ∧
      arm.nodes.val[raised.val]? = some (.SetCC i1 i2 nv) ∧
      arm.nodes.val[nv.val]? = some (.Imm BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE) ∧
      -- only a target-word decision is admitted (`is_from_tgt_word`, R3)
      (∃ s r fi c, d = BeamcCore.CertCheck.certfmt.Decision.FromTgtWord s r fi c) := by
  have ne : ∀ {c : Aeneas.Std.U8} {a : BeamcCore.Opt.ssa_sym.sym.Arena}
      {q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Aeneas.Std.U64},
      c ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED →
      (Aeneas.Std.Result.ok (c, a, q, d) : Aeneas.Std.Result (Aeneas.Std.U8 ×
        BeamcCore.Opt.ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P ×
        Aeneas.Std.U64)) ≠
        .ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w') := by
    intro c a q d hc e
    have e := Aeneas.Std.Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    exact hc e.1
  have nV : BeamcCore.CertCheck.opt_verify.VALID ≠
      BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.VALID BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have nS : BeamcCore.CertCheck.certcheck.CC_SYNC ≠
      BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.certcheck.CC_SYNC BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have nD : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠
      BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have nR : BeamcCore.CertCheck.opt_verify.REJECT_SIZE ≠
      BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.REJECT_SIZE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide at h
  by_cases c0 : handler = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c0 h) (ne nV)
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c0 h
  cases c1 : (Aeneas.Std.Slice.len res != 1#usize)
  · replace h := BeamcProofs.SsaSym.Ext.iteB_f c1 h
    obtain ⟨⟨nv, ar1⟩, hnv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c2 : ar2.overflow
    · replace h := BeamcProofs.SsaSym.Ext.iteB_f c2 h
      obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rcases o with _ | x
      · exact absurd h (ne nD)
      obtain ⟨fb, hfb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases cfb : fb
      · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f cfb h) (ne nD)
      replace h := BeamcProofs.SsaSym.Ext.iteB_t cfb h
      have hftw : ∃ s r fi c, x = BeamcCore.CertCheck.certfmt.Decision.FromTgtWord s r fi c := by
        subst cfb
        cases x <;> simp [BeamcCore.CertCheck.certcheck_mach.path_check.is_from_tgt_word] at hfb ⊢
      obtain ⟨⟨j, ar3, w1⟩, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases c3 : ar3.overflow
      · replace h := BeamcProofs.SsaSym.Ext.iteB_f c3 h
        cases cj : j
        · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f cj h) (ne nD)
        · replace h := BeamcProofs.SsaSym.Ext.iteB_t cj h
          replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
          have e := Aeneas.Std.Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, rfl⟩ := e
          subst cj
          unfold BeamcCore.CertCheck.ssa_sym.sym.Arena.imm at hnv
          obtain ⟨p1, s1, n1⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hnv
          obtain ⟨p2, s2, n2⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hr
          have o1 : ar1.overflow = false := by
            cases e1 : ar1.overflow
            · rfl
            · rw [s2 e1] at c2; cases c2
          exact ⟨ar2, x, raised, nv, i2, i1, c2, hnd, hj, c3, hi1, hi2, n2 c2,
            BeamcProofs.CertCheck.AddSound.prefix_getElem? p2 (n1 o1), hftw⟩
      · exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c3 h) (ne nR)
    · exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c2 h) (ne nR)
  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c1 h) (ne nS)

/-- **U1-NV**, composed: `exc_decide` deciding `raised`, row 9's word layer (`JustifiesWord`, B3)
on the check node, and the walk's coherence after the barrier with the result in `retReg`, give
`retReg = THE_NON_VALUE`. The valuation premises are `JustifiesWord`'s, at the decision state `ps'`. -/
theorem nv_of_exc_raised {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    (jw : BeamcProofs.RouteB.Cut.Word.JustifiesWord f V)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Aeneas.Std.Slice Aeneas.Std.U32}
    {handler : Aeneas.Std.U32} {w w' : Aeneas.Std.U64}
    (hex : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      .ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    {Ew : WEnv} {ρ : Nat → BitVec 64} {ep : Aeneas.Std.U32}
    (dep : ∀ d, BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = .ok (some d, ps') →
      BeamcProofs.RouteB.Cut.Word.DecisionEpoch ps' d ep)
    (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val) (vsem : ValSem f V ar' Ew)
    (al : BeamcProofs.RouteB.Cut.Word.AliveLive ps' ep Ew)
    (lits : ∀ e ∈ ps'.lit_at.val, e.2.2.2 = ep → BeamcProofs.RouteB.Cut.Word.LitTrue ρ e.2.1.val e.2.2.1)
    (decided : ∀ p ∈ ps'.decided.val, BeamcProofs.RouteB.Cut.Word.CondTrue V ar' ρ p.1.val p.2)
    {φ : Nat → FlagState} {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (hm : HoldsM ρ φ Ew st R') {retReg : Nat}
    (bound : ∀ i2, Aeneas.Std.Slice.index_usize res 0#usize = .ok i2 → RegHolds st retReg (u i2)) :
    R'.reg retReg = theNonValue := by
  obtain ⟨arm, d, raised, nv, i2, i1, -, hnd, hj, nov', hi1, hi2, hs, hn, -⟩ := exc_decide_raised_nodes hex
  obtain ⟨pre, hr⟩ := jw _ _ _ _ _ _ _ _ _ hj nov' ⟨_, _, hs, rfl⟩ Ew ρ ep (dep d hnd) pv hep vsem al
    lits decided
  have hs' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hs
  have hn' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn
  have e1 : i1 = 0#u8 := by
    simp only [BeamcCore.CertCheck.ssa_sym.sym.cond_code] at hi1
    exact (Aeneas.Std.Result.ok_injective hi1).symm
  subst e1
  refine nv_of_raised pv hm (raised := raised.val) (c := 0#u8) (res₀ := i2) (nv := nv)
    (by simp [wArena, hs', ofExtractedLeaf, decodeLeaf, ofExtracted]) rfl (k := BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE)
    (by simp [wArena, u, hn', ofExtractedLeaf, decodeLeaf, ofExtracted])
    (by unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE; rfl) hr (bound i2 hi2)

/-- **U1-NV (a) closed**: `exc_decide` admits only a `FromTgtWord` decision (`is_from_tgt_word`,
R3), and on it row 9's word layer is B3's `justifiesWord_fromTgtWord`, with no `ValRows` and no
liveness premise; the rest is `nv_of_raised` as in `nv_of_exc_raised`. -/
theorem nv_of_exc_raised_ftw
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Aeneas.Std.Slice Aeneas.Std.U32}
    {handler : Aeneas.Std.U32} {w w' : Aeneas.Std.U64}
    (hex : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      .ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    {Ew : WEnv} {ρ : Nat → BitVec 64} {ep : Aeneas.Std.U32}
    (dep : ∀ d, BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = .ok (some d, ps') →
      BeamcProofs.RouteB.Cut.Word.DecisionEpoch ps' d ep)
    (pv : PathVal (wArena ar') Ew ρ)
    (lits : ∀ e ∈ ps'.lit_at.val, e.2.2.2 = ep → BeamcProofs.RouteB.Cut.Word.LitTrue ρ e.2.1.val e.2.2.1)
    {φ : Nat → FlagState} {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (hm : HoldsM ρ φ Ew st R') {retReg : Nat}
    (bound : ∀ i2, Aeneas.Std.Slice.index_usize res 0#usize = .ok i2 → RegHolds st retReg (u i2)) :
    R'.reg retReg = theNonValue := by
  obtain ⟨arm, d, raised, nv, i2, i1, -, hnd, hj, nov', hi1, hi2, hs, hn, ⟨s, r, fi, c, rfl⟩⟩ :=
    exc_decide_raised_nodes hex
  obtain ⟨pre, hr⟩ := BeamcProofs.RouteB.Cut.Word.justifiesWord_fromTgtWord hj ⟨_, _, hs, rfl⟩ ρ ep
    (dep _ hnd) lits
  have hs' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hs
  have hn' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn
  have e1 : i1 = 0#u8 := by
    simp only [BeamcCore.CertCheck.ssa_sym.sym.cond_code] at hi1
    exact (Aeneas.Std.Result.ok_injective hi1).symm
  subst e1
  refine nv_of_raised pv hm (raised := raised.val) (c := 0#u8) (res₀ := i2) (nv := nv)
    (by simp [wArena, hs', ofExtractedLeaf, decodeLeaf, ofExtracted]) rfl (k := BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE)
    (by simp [wArena, u, hn', ofExtractedLeaf, decodeLeaf, ofExtracted])
    (by unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE; rfl) hr (bound i2 hi2)

/-- **U1-NV** with row 9's word layer from B3's `justifiesWord` (#1799 `98c7a7ec2`): the premise
left from rule 9 is `ValRowsWord f V` (and `AliveLive`, B3 #1819 `5fcacbc1c`) (row `DERIVE-VALROWS`, B3; U1 needs its `cmp` field). -/
theorem nv_of_exc_raised_vr {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    (VR : BeamcProofs.RouteB.Cut.Word.ValRowsWord f V)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Aeneas.Std.Slice Aeneas.Std.U32}
    {handler : Aeneas.Std.U32} {w w' : Aeneas.Std.U64}
    (hex : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      .ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    {Ew : WEnv} {ρ : Nat → BitVec 64} {ep : Aeneas.Std.U32}
    (dep : ∀ d, BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = .ok (some d, ps') →
      BeamcProofs.RouteB.Cut.Word.DecisionEpoch ps' d ep)
    (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val) (vsem : ValSem f V ar' Ew)
    (al : BeamcProofs.RouteB.Cut.Word.AliveLive ps' ep Ew)
    (lits : ∀ e ∈ ps'.lit_at.val, e.2.2.2 = ep → BeamcProofs.RouteB.Cut.Word.LitTrue ρ e.2.1.val e.2.2.1)
    (decided : ∀ p ∈ ps'.decided.val, BeamcProofs.RouteB.Cut.Word.CondTrue V ar' ρ p.1.val p.2)
    {φ : Nat → FlagState} {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (hm : HoldsM ρ φ Ew st R') {retReg : Nat}
    (bound : ∀ i2, Aeneas.Std.Slice.index_usize res 0#usize = .ok i2 → RegHolds st retReg (u i2)) :
    R'.reg retReg = theNonValue :=
  nv_of_exc_raised (BeamcProofs.RouteB.Cut.Word.justifiesWord VR) hex dep pv hep vsem al lits decided
    hm bound

/-- **`u1raised` at a paired BIF barrier** (the composition, Draft). **No certified consumer until
`CALLBIFDIRECT-NOT-ADMITTED` closes (K2)**: a certified image admits no `thunk .bifDirect` call
(`encode/verify.rs` `CERTIFIED_RT_THUNKS`; lead ruling 12-16 22:00, outcome (i)). BAR-ROW from the machine step
at the `bifDirect` call, the arguments from `BarArgsDenote`, then P1's `u1raised_of_barrier`. The
conclusion is `src_taken_sound`'s `u1raised` body, with the machine call's own trace. -/
theorem u1raised_at_barrier {tbl : AbiTable W} {runtime : Runtime W} {sm sm' : MachEv.State W}
    {tr : Trace} (hc : tbl.calleeAt prog sm.func sm.m.pc = some (.thunk .bifDirect))
    (hsem : (tbl.row (.thunk .bifDirect)).sem = .bifDirect)
    (step : MachEvStep arch abi prog tbl runtime sm tr sm')
    {s : BeamcProofs.Spec.FullMachine.State W}
    (world : s.process.world = sm.proc.world) (modm : prog.modAtom sm.func = s.currentModule)
    {entry : List BeamcCore.Opt.ssa.ValId} {ma fa : Aeneas.Std.U32}
    {xs : List BeamcCore.Opt.ssa.ValId}
    (key : prog.bifOfKey (arch.arg sm.m 1).toNat = some (ma.val, fa.val, xs.length))
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : BeamcCore.CertCheck.certcheck_word.Lits}
    {ep : Aeneas.Std.U32} {bargs : List Aeneas.Std.U32}
    {psB : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (bad : BarArgsDenote f V ar lits ep entry s.frame.regs xs bargs psB)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar) Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar Ew) (lt : LitsTrue ρ lits)
    (asound : BeamcProofs.RouteB.Checker.Rule6Args.AllocWordSound V psB ρ ar Ew.view)
    (live : ∀ i (hi : i < bargs.length), LiveSub Ew ar bargs[i])
    (words : ∀ i (hi : i < bargs.length), arch.arg sm.m (2 + i) = ρ bargs[i].val)
    (vle : Ew.view.Le (heapView arch prog sm))
    {vs : List FullVal} (hvs : (xs.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (term : ∀ i (hi : i < xs.length) v, s.frame.regs (slot entry xs[i]) = some v →
      valLane v = .Term)
    (nv : sm'.m.regs arch.retReg = theNonValue) :
    ∃ exc process,
      runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, tr) := by
  obtain ⟨sat, sem⟩ := barrier_rowSat hc hsem step
  obtain ⟨vs', exc, process, hvs', hcb⟩ :=
    BeamcProofs.RouteB.Checker.Rule6.u1raised_of_barrier sat sem world modm key
      (args_fullRepr bad pv hep vsem lt asound live words vle (present_of_read xs hvs) term) nv
  have e : vs' = vs := Option.some.inj (hvs'.symm.trans hvs)
  subst e
  exact ⟨exc, process, hcb⟩

end BeamcProofs.RouteB.Checker.U1Compose
