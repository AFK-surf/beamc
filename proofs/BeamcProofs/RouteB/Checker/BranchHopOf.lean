import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.SegCheckSound
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.RouteB.Checker.AbsorbedOf
import BeamcProofs.RouteB.Checker.EdgeAtPc
import BeamcProofs.RouteB.Checker.Raising
import BeamcProofs.RouteB.Checker.RunPos

/-!
# The machine's hop at a branch (BRANCH-HOP; LV)

A `Branch` event is a macro step: the run goes over the ops the producer absorbs, each of which only moves the pc
(`absorbed_silent`, `run_absorbed`), and takes the branch's `Jcc`, which ends the macro step. So the machine reads
the same words, its heap view, zones and `ctx` stay, and it stands at the first call of the arm it took, or, for a
`then` arm that is a cut, at the cut edge the same call pushed (`branchHop_of`: `BranchHop`, the premise `hop` of
`BranchPrem`).

The ops the producer absorbs on the way to the `Jcc` end at no boundary (`notB_of_passed`): the absorbed run stops at a
cut `Label` (`Absorb.goto`'s `nc`), and none of its ops has a step in some segment, is a cold stub's `Jcc`, a runtime
call or, after the first, an unwinding jump. Named premises: of the boundary `k` the step starts at (`BranchRun`), it is
inside no resolver's call, no cold stub and no propagation code, and not at the jump into it; of the function's
code (`EntryLabel`), op 0 is no `Label` the producer has no cut for.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.BranchHopOf

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.JccSteps (kinds kinds_length call_shape)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.RunPos (OnGoto)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The producer's side -/

section
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  (c : Call mf sigs atoms)

/-- The op before a resolver's `CmpRI` is the resolver's call. -/
theorem after_packed_ok {pos : Usize} (h : mach_verify.segprod.after_packed_resolver mf pos = ok true) :
    ∃ (q : Usize) (op : beamc_core.mach.MachOp), pos - 1#usize = ok q ∧ pos.val = q.val + 1 ∧
      BeamcProofs.RouteB.E2.ResOp op ∧ mf.ops.val[q.val]? = some op := by
  unfold mach_verify.segprod.after_packed_resolver at h
  by_cases h0 : pos = 0#usize
  · rw [if_pos h0] at h
    simp at h
  rw [if_neg h0] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have hqv : pos.val = q.val + 1 := by
    have := UScalar.sub_equiv pos 1#usize
    rw [hq] at this
    simp at this
    omega
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  have hat : mf.ops.val[q.val]? = some mf.ops.val[q.val] := List.getElem?_eq_getElem hlt
  generalize mf.ops.val[q.val] = op at h hat
  cases op with
  | CallFunc func n =>
    dsimp only at h
    obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    have e : func = f := by simpa using Result.ok_injective h
    subst e
    exact ⟨q, _, hq, hqv, .inl ⟨func, n, hf, rfl⟩, hat⟩
  | CallRt sym n =>
    cases sym
    case ApplyMfa => exact ⟨q, _, hq, hqv, .inr (.inl ⟨n, rfl⟩), hat⟩
    case ApplyFun => exact ⟨q, _, hq, hqv, .inr (.inr ⟨n, rfl⟩), hat⟩
    all_goals simp at h
  | _ => simp at h

set_option maxHeartbeats 1000000 in
/-- **A `CmpRI` the producer goes over is a resolver's**: the op before it is the resolver's call. -/
theorem cmpRI_resolver {q : Usize} (hr : c.r = .Ok (.Goto q)) {reg : U8} {imm : I32} (hop : c.op = .CmpRI reg imm) :
    ∃ (q0 : Usize) (op : beamc_core.mach.MachOp), c.pos.val = q0.val + 1 ∧
      BeamcProofs.RouteB.E2.ResOp op ∧ mf.ops.val[q0.val]? = some op ∧
      (mach_verify.segprod.resolver_call_at c.pB mf q0 = ok true ∨
        mach_verify.segprod.resolver_handler_call_at c.pB mf q0 = ok true) := by
  have h := c.eq
  rw [hr, hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b = true
  swap
  · exfalso
    rw [if_neg hb1] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp at e
  subst hb1
  rw [if_pos rfl] at h
  obtain ⟨q0, op0, hq0, hv, hf, hat⟩ := after_packed_ok hb
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hq0] at hi
  cases Result.ok_injective hi
  obtain ⟨b1, hres, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  · subst hb1
    exact ⟨q0, op0, hv, hf, hat, .inl hres⟩
  · rw [if_neg hb1] at h
    obtain ⟨b2, hres2, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hb2 : b2 = true
    · subst hb2
      exact ⟨q0, op0, hv, hf, hat, .inr hres2⟩
    · exfalso
      rw [if_neg hb2] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp at e

variable {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
include ho

/-- A `Jcc` call that pushed a step reads its label's cold stub. -/
theorem jcc_stub (lt : c.pB.steps.val.length < c.pA.steps.val.length) :
    ∃ o, mach_verify.segprod.stub_at c.pB mf l = ok o := by
  have e := c.eq
  rw [ho] at e
  have h := (one_op_jcc_pushed e lt).1
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, h1, -⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨o, h1⟩

/-- An absorbed `Jcc` leads to no cold stub. -/
theorem absorbed_noStub {q : Usize} (hr : c.r = .Ok (.Goto q))
    (np : c.pA.steps.val.length = c.pB.steps.val.length) (sb : mach_verify.segprod.Stub) :
    mach_verify.segprod.stub_at c.pB mf l ≠ ok (some sb) := by
  intro h
  have e := c.eq
  rw [hr, ho] at e
  obtain ⟨j, hj, ⟨st, hst, -, -⟩, -⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc h (one_op_jcc_stub h (by rw [c.atOp, ho]) (by simp) e).1
  have := (List.getElem?_eq_some_iff.mp hst).1
  omega

/-- **Before an absorbed `Jcc` is its `CmpRI`**, a call's check or an arithmetic call's. -/
theorem absorbed_cmp {q : Usize} (hr : c.r = .Ok (.Goto q)) (np : c.pA.steps.val.length = c.pB.steps.val.length) :
    0 < c.pos.val ∧ ∃ r imm, mf.ops.val[c.pos.val - 1]? = some (.CmpRI r imm) := by
  have e := c.eq
  rw [hr, ho] at e
  rcases one_op_jcc_split e with ⟨-, -, -, -, -, -, -, hc, -⟩ | ⟨-, -, -, -, -, -, -, h2, hrp, hrh, -⟩ | ⟨hj, -, -⟩
  · obtain ⟨k, _, _, _, -, -, i0, r, imm, h0, h1, -, h2, -⟩ :=
      arith_check_window hc (List.getElem?_eq_some_iff.mp c.atOp).1
    exact ⟨by omega, r, imm, h2⟩
  · obtain ⟨hcmp, -⟩ := resolver_handler_call_spec hrh
    rw [show c.pB.resolver_pos.val + 1 = c.pos.val - 1 by omega] at hcmp
    exact ⟨by omega, c.pB.ri.cret, 0#i32, hcmp⟩
  · have hj1 := hj
    unfold mach_verify.segprod.jcc at hj1
    obtain ⟨o, hst, -⟩ := (bind_eq_ok _ _ _).mp hj1
    cases o with
    | some sb => exact absurd hst (absorbed_noStub c ho hr np sb)
    | none =>
      obtain ⟨-, -, -, -, -, -, -, h0, imm, _, h2, -⟩ := BeamcProofs.CertCheck.SegprodSound.jcc_goto hj hst
      exact ⟨h0, _, imm, h2⟩

/-- A `Jcc` call that pushed a step, with no cold stub at its label, has the label's position. -/
theorem jcc_label_ne (hst : mach_verify.segprod.stub_at c.pB mf l = ok none)
    (hlt : c.pB.steps.val.length < c.pA.steps.val.length) :
    labelAt c.pB l ≠ mach_verify.segprod.NOPOS.val := by
  have e := c.eq
  rw [ho] at e
  have h := (one_op_jcc_pushed e hlt).1
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho1
  cases Result.ok_injective ho1
  dsimp only at h
  obtain ⟨tp, htp, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn : tp = mach_verify.segprod.NOPOS
  · rw [if_pos hn] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    have := congrArg (fun p => p.steps.val.length) e.2.1
    try simp only at this
    omega
  · rw [← label_at_val htp hn]
    exact fun h' => hn (UScalar.eq_of_val_eq h')

/-- **After its `Branch` a `Jcc` call pushes its cut edge only**, and its label is no cold stub's. -/
theorem branch_then {j : Nat} {b : SymStep} (lo : c.pB.steps.val.length ≤ j)
    (hb : c.pA.steps.val[j]? = some b) {cd t e : U32} (hk : b.kind = .Branch cd t e)
    (hr : ∀ err, err ≠ 0#u16 → c.r ≠ .Err err) :
    mach_verify.segprod.stub_at c.pB mf l = ok none ∧
      ∀ j' b', j < j' → c.pA.steps.val[j']? = some b' →
        b'.kind = .End ∨
          (b'.kind = .Float ∧ j' = c.pB.steps.val.length + 1 ∧
            ∃ b'', c.pA.steps.val[j' + 1]? = some b'' ∧ b''.kind = .End) := by
  have at_ : ∀ {K : List opt_verify.seg.StepKind} {i : Nat} {b : SymStep}, kinds c.pA = kinds c.pB ++ K →
      c.pB.steps.val.length ≤ i → c.pA.steps.val[i]? = some b →
      K[i - c.pB.steps.val.length]? = some b.kind := by
    intro K i b k1 lo h
    have h1 : (kinds c.pA)[i]? = some b.kind := by
      unfold BeamcProofs.CertCheck.JccSteps.kinds
      rw [List.getElem?_map, h, Option.map_some]
    rwa [k1, List.getElem?_append_right (by rw [kinds_length]; exact lo), kinds_length] at h1
  have no : ∀ {K : List opt_verify.seg.StepKind}, kinds c.pA = kinds c.pB ++ K →
      (∀ k ∈ K, ∀ cd t e, k ≠ .Branch cd t e) → False :=
    fun k1 h => h _ (List.mem_of_getElem? (at_ k1 lo hb)) _ _ _ hk
  obtain ⟨o, hst⟩ := jcc_stub c ho (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  rcases call_shape c ho with ⟨-, -, hs, hn⟩ |
    ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨h0, -, _, _, _, rfl | rfl⟩ | ⟨_, -, -, _, _, _, _, rfl⟩⟩
  · cases o with
    | some sb =>
      exfalso
      obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := hs ⟨sb, hst⟩ <;> exact no k1 (by simp)
    | none =>
      refine ⟨hst, fun j' b' hj hb' => ?_⟩
      exfalso
      obtain ⟨ks, k1, rfl | ⟨_, _, _, rfl⟩ | ⟨err, _, _, _, herr, hne, rfl⟩⟩ := hn hst
      · exact no k1 (by simp)
      · have h := (List.getElem?_eq_some_iff.mp (at_ k1 (by omega) hb')).1
        simp only [List.length_singleton] at h
        omega
      · exact absurd herr (hr err hne)
  · refine ⟨h0, fun j' b' hj hb' => ?_⟩
    have h := at_ k1 (by omega) hb'
    have hl := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at hl
    rw [show j' - c.pB.steps.val.length = 1 by omega] at h
    exact .inl (Option.some.inj h).symm
  · refine ⟨h0, fun j' b' hj hb' => ?_⟩
    have hj0 : j = c.pB.steps.val.length := by
      have h := at_ k1 lo hb
      have hl := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      have hc : j - c.pB.steps.val.length = 0 ∨ j - c.pB.steps.val.length = 1 ∨
          j - c.pB.steps.val.length = 2 := by omega
      rcases hc with hc | hc | hc
      · omega
      · rw [hc, hk] at h; simp at h
      · rw [hc, hk] at h; simp at h
    have h := at_ k1 (by omega) hb'
    have hl := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hc : j' - c.pB.steps.val.length = 1 ∨ j' - c.pB.steps.val.length = 2 := by omega
    rcases hc with hc | hc
    · rw [hc] at h
      refine .inr ⟨(Option.some.inj h).symm, by omega, ?_⟩
      have h2' : (kinds c.pA)[c.pB.steps.val.length + 2]? = some .End := by
        rw [k1, List.getElem?_append_right (by rw [kinds_length]; omega), kinds_length]
        simp
      unfold BeamcProofs.CertCheck.JccSteps.kinds at h2'
      rw [List.getElem?_map] at h2'
      cases hg : c.pA.steps.val[c.pB.steps.val.length + 2]? with
      | none => simp [hg] at h2'
      | some b'' =>
        rw [hg, Option.map_some, Option.some.injEq] at h2'
        exact ⟨b'', by rw [show j' + 1 = c.pB.steps.val.length + 2 by omega]; exact hg, h2'⟩
    · rw [hc] at h
      exact .inl (Option.some.inj h).symm
  · exact (no k1 (by simp)).elim

end

/-- **A `Branch` step is one its `Jcc` call pushed.** -/
theorem branch_call {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {c : Call mf sigs atoms} {arF : BeamcCore.Opt.ssa_sym.sym.Arena} {j : Nat} {a : SymStep}
    (o : OriginAt c arF j a) {cd th el : U32} (hk : a.kind = .Branch cd th el) :
    ∃ cond l b t e, c.op = .Jcc cond l ∧ c.pB.steps.val.length ≤ j ∧ c.pA.steps.val[j]? = some b ∧
      b.kind = .Branch cd t e := by
  cases o with
  | @stepped kind ws hr hj same pre =>
    obtain ⟨t', e', hk'⟩ := skel_branch (k := kind) (by
      have := same.1
      rw [hk] at this
      exact this)
    subst hk'
    exact ((one_op_new c.eq).2 _ ws hr).elim
  | @inCall lo b hb same pre =>
    obtain ⟨-, hq⟩ := (one_op_new c.eq).1.new j b lo hb
    have hs : skel b.kind = .Branch cd opt_verify.seg.NONE opt_verify.seg.NONE := by
      rw [same.1, hk]; rfl
    rw [hs] at hq
    obtain ⟨t, e, hb'⟩ := skel_branch hs
    cases hop : c.op with
    | Jcc cond l => exact ⟨cond, l, b, t, e, rfl, lo, hb, hb'⟩
    | _ => rw [hop] at hq; exact hq.elim

/-! ## The machine's side -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- The only edge at a `Jcc` whose condition is true: to its label, nothing emitted. -/
theorem step_jccTaken {s s' : MachEv.State World} {tr : Trace} {c : beamc_core.mach.Cond} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.Jcc c l)) (hcond : s.m.condition c = some true)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    ∃ q, LabelAt ops l q ∧ s' = movePc s q := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops
    cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h with
    | jccTaken h1 _ hl =>
      rw [hop] at h1
      cases h1
      exact ⟨_, hl, rfl⟩
    | jccNot h1 h2 =>
      rw [hop] at h1
      cases h1
      rw [hcond] at h2
      cases h2
    | _ => simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, hop] at hc'
  | frameNop _ h1 => rcases h1 with h1 | h1 <;> (rw [hop] at h1; cases h1)
  | _ => simp_all

/-- A `Jcc` that steps has its condition defined. -/
theorem step_jccDefined {s s' : MachEv.State World} {tr : Trace} {c : beamc_core.mach.Cond} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.Jcc c l))
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') : ∃ b, s.m.condition c = some b := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops
    cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h with
    | jccTaken h1 h2 _ =>
      rw [hop] at h1
      cases h1
      exact ⟨_, h2⟩
    | jccNot h1 h2 =>
      rw [hop] at h1
      cases h1
      exact ⟨_, h2⟩
    | _ => simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, hop] at hc'
  | frameNop _ h1 => rcases h1 with h1 | h1 <;> (rw [hop] at h1; cases h1)
  | _ => simp_all

/-- **Position `i` is among a resolver's ops**: the run was at a resolver less than four steps before, whether it
returned or raised. -/
def InRes (P : WProg World) (st : Nat → MachEv.State World) (i : Nat) : Prop :=
  ∃ j, j < i ∧ i < j + 4 ∧ AtResolver P (st j) ∧
    ¬ (i = j + 3 ∧ AtHandlerResolver P (st j) ∧ (st (j + 1)).m.regs P.arch.retReg = 0 ∧
      (st (j + 1)).m.regs (P.W (st j).func).p0.ri.cret.val = 0)

theorem not_inRes_succ {st : Nat → MachEv.State World} {i : Nat} (h : ¬ InRes P st i)
    (hc : P.tbl.calleeAt P.prog (st i).func (st i).m.pc = none) : ¬ InRes P st (i + 1) := by
  rintro ⟨j, h1, h2, a, nh⟩
  rcases Nat.lt_or_ge j i with hj | hj
  · refine h ⟨j, hj, by omega, a, ?_⟩
    rintro ⟨rfl, -⟩
    omega
  · obtain rfl : j = i := by omega
    obtain ⟨⟨_, h1, -⟩, -⟩ := a
    cases h1.symm.trans hc

/-- An op the producer goes over is no runtime call. -/
theorem goto_noCallee {g : Nat} {s : MachEv.State World} (T : TableOf P g)
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize} (hf : s.func = g) (hp : s.m.pc = ca.pos.val)
    (hr : ca.r = .Ok (.Goto q)) : P.tbl.calleeAt P.prog s.func s.m.pc = none := by
  have hop := call_opAt (prog := P.prog) ca (by rw [hf]; exact T.code) hp
  unfold MachEv.AbiTable.calleeAt
  rw [hop]
  rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; try simp)

/-- An op the producer goes over is no cold stub's `Jcc`. -/
theorem onGoto_noStub {s : MachEv.State World} (h : OnGoto P s) (sb : mach_verify.segprod.Stub) : ¬ AtStub P s sb := by
  rintro ⟨cd, l, hop, hst⟩
  obtain ⟨hfn, ca, q, hp, hr, np, ok'⟩ := h
  have e : P.prog.opAt s.func s.m.pc = some ca.op := call_opAt ca hfn hp
  have ho : ca.op = .Jcc cd l := Option.some.inj (e.symm.trans hop)
  exact absorbed_noStub ca ho hr np sb ((stub_at_congr ok'.pb.2 l).trans hst)

/-- **A `Jmp` call pushes nothing, or its label is a cut's.** -/
theorem jmp_call {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : Call mf sigs atoms) {l : U32} (hop : c.op = .Jmp l) : c.pA = c.pB ∨ IsCut c.pB l := by
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨at_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact .inl (ok_snd h).symm
  · obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hn : cc = opt_verify.seg.NONE
    · left
      have hb : (cc != opt_verify.seg.NONE) = false := by simp [hn]
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      exact (ok_snd h).symm
    · exact .inr ⟨cc, hcc, hn⟩

/-- **The op at `i` can follow an op the producer goes over** outside a resolver's call: it is a `Label`, or the op
before it is a `Label` or a `Jcc`. -/
def AfterGoto (ops : List beamc_core.mach.MachOp) (i : Nat) : Prop :=
  (∃ l, ops[i]? = some (.Label l)) ∨
    ∃ p, i = p + 1 ∧ ((∃ l, ops[p]? = some (.Label l)) ∨ ∃ cond l, ops[p]? = some (.Jcc cond l))

theorem afterGoto_of {g : Nat} {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize}
    (hr : ca.r = .Ok (.Goto q)) (np : ca.pA.steps.val.length = ca.pB.steps.val.length) (ok' : CallOk (P.W g).p0 ca)
    (nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm)) :
    AfterGoto (P.W g).mf.ops.val q.val := by
  have hat := ca.atOp
  have e := ca.eq
  rw [hr] at e
  rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨cond, l, hl⟩ | h | h
  · rw [hl] at e hat
    obtain ⟨-, -, h | ⟨i, hi, hv, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_label e
    · cases h.1
    · cases hi
      exact .inr ⟨_, hv, .inl ⟨l, hat⟩⟩
  · rw [hl] at e
    obtain ⟨-, -, h | ⟨i, hi, hv, hne, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
    · cases h.1
    · cases hi
      rcases ok'.pb.1.labOk l with h | h
      · exact absurd (UScalar.eq_of_val_eq ((label_at_val hv hne).trans h)) hne
      · rw [← label_at_val hv hne] at h
        exact .inl h
  · rw [hl] at hat
    exact .inr ⟨_, (MidState.absorbed_jcc ca hr np hl).1, .inr ⟨cond, l, hat⟩⟩
  · exact absurd (.inl h) nr
  · exact absurd (.inr h) nr

/-- **No segment has a step at an op the producer goes over** outside a resolver's call. -/
theorem not_produced_of_goto {g : Nat} (T : TableOf P g) {s : MachEv.State World}
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize} (hf : s.func = g) (hp : s.m.pc = ca.pos.val)
    (hr : ca.r = .Ok (.Goto q)) (np : ca.pA.steps.val.length = ca.pB.steps.val.length) (ok' : CallOk (P.W g).p0 ca)
    (nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm)) : ¬ Produced P s := by
  rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨cond, l, hl⟩ | h | h
  rotate_left 2
  · exact not_produced_of_fold T hf hp hr np ok' hl
  · exact absurd (.inl h) nr
  · exact absurd (.inr h) nr
  all_goals
    subst hf
    rintro ⟨-, ci, hs, j, c, hj, hC, hpos, nl⟩
    have hop : c.op = ca.op := by
      have h1 := c.atOp
      rw [hpos, hp, ca.atOp] at h1
      exact (Option.some.inj h1).symm
    rw [hl] at hop
  · exact nl l hop
  · have I := T.inv ci hs
    have ok1 := I.ok _ _ hC
    obtain ⟨c', hc', o, -⟩ := I.get j _ (List.getElem?_eq_getElem hj)
    rw [hC] at hc'
    cases hc'
    have e := ca.eq
    rw [hr, hl] at e
    obtain ⟨-, -, h | ⟨_, -, -, -, hcut, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
    · cases h.1
    rcases jmp_call c hop with hAB | hc
    · cases o with
      | stepped hr' _ _ _ =>
        have e1 := c.eq
        rw [hr', hop] at e1
        obtain ⟨-, -, h | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e1
        · cases h.1
        · cases h
      | inCall lo hb _ _ =>
        have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hAB] at this
        omega
    · obtain ⟨cc, h1, h2⟩ := hc.congr (ok'.pb.2.isCut.trans ok1.pb.2.isCut.symm)
      rw [hcut] at h1
      exact h2 (Result.ok_injective h1).symm

/-- **No op the producer goes over after another one is an unwinding jump**: the folded check stands behind its
`CmpRI`, the raise's `Jmp` behind its `CallRt`. -/
theorem not_unwind_of {g : Nat} {s : MachEv.State World} (hf : s.func = g)
    (af : AfterGoto (P.W g).mf.ops.val s.m.pc) (h : OnGoto P s) : ¬ UnwindJump P s := by
  subst hf
  obtain ⟨hfn, cb, q, hp, hr, np, ok'⟩ := h
  have at_ : ∀ j, P.prog.opAt s.func j = (P.W s.func).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, hfn]
  have key : ∀ {p : Nat} {op op' : beamc_core.mach.MachOp}, s.m.pc = p + 1 →
      (P.W s.func).mf.ops.val[p]? = some op → (P.W s.func).mf.ops.val[s.m.pc]? = some op' →
      (∀ l, op ≠ .Label l) → (∀ cond l, op ≠ .Jcc cond l) → (∀ l, op' ≠ .Label l) → False := by
    intro p op op' hp1 h1 h2 n1 n2 n3
    rcases af with ⟨l, h⟩ | ⟨p', hp', h⟩
    · rw [h2] at h
      exact n3 l (Option.some.inj h)
    · obtain rfl : p' = p := by omega
      rcases h with ⟨l, h⟩ | ⟨cond, l, h⟩ <;> rw [h1] at h
      · exact n1 l (Option.some.inj h)
      · exact n2 cond l (Option.some.inj h)
  rintro (⟨l, hop, -, -⟩ | ⟨l, p, sf, hop, hpc, hcall⟩)
  · unfold opOf at hop
    rw [at_] at hop
    have hl : cb.op = .Jcc .Eq l := by
      have h1 := cb.atOp
      rw [← hp, hop] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨h0, _, _, hcmp⟩ := absorbed_cmp cb hl hr np
    exact key (p := cb.pos.val - 1) (by omega) hcmp hop (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)
  · unfold opOf at hop
    rw [at_] at hop hcall
    exact key hpc hcall hop (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)

/-- **No op the producer goes over after another one is a `try/catch` handler jump**: the check's `Jcc Eq` at `q + 6`
stands behind its `CmpRI cret TERM_THE_NON_VALUE`. -/
theorem not_handler_of {g : Nat} (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {s : MachEv.State World}
    (hf : s.func = g) (af : AfterGoto (P.W g).mf.ops.val s.m.pc) : ¬ HandlerJump P s := by
  subst hf
  rintro ⟨q, -, l, hpq, -, -, hres, hop, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨imm, hcmp1, -⟩, -, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hres
  rcases af with ⟨l', h⟩ | ⟨p, hp, h⟩
  · simp only [opOf, MachEv.Prog.opAt, code, Option.bind_eq_bind, Option.bind_some] at hop
    rw [h] at hop
    cases hop
  · obtain rfl : p = q.val + 5 := by omega
    rcases h with ⟨l', h⟩ | ⟨cond, l', h⟩ <;> rw [hcmp1] at h <;> cases h

/-- **No cut-less `Label` at op 0** (CUT-LABELS, named premise): the entry's cut is at op 0, before the prologue, so a
`Label` there the producer has no cut for would be gone over while the machine stands at a cut point. `produce` does
not check it. -/
def EntryLabel (P : WProg World) (g : Nat) : Prop :=
  ∀ l, (P.W g).mf.ops.val[0]? = some (.Label l) → IsCut (P.W g).p0 l

/-- **The cuts are at cut `Label`s**: a cut not at op 0 is at a `Label`, and the producer has a cut for each `Label` a
cut is at. -/
def CutLabels (P : WProg World) (g : Nat) : Prop :=
  ∀ e, e < (P.X g).cert.cut.cuts.val.length →
    (cutPc (P.X g) e ≠ 0 → ∃ l, (P.W g).mf.ops.val[cutPc (P.X g) e]? = some (.Label l)) ∧
    ∀ l, (P.W g).mf.ops.val[cutPc (P.X g) e]? = some (.Label l) → IsCut (P.W g).p0 l

theorem cutLabels_of {g : Nat} (F : FnFacts P g) (E0 : EntryLabel P g) : CutLabels P g := by
  intro e he
  by_cases h0 : cutPc (P.X g) e = 0
  · exact ⟨fun h => absurd h0 h, fun l hl => E0 l (by rw [← h0]; exact hl)⟩
  · obtain ⟨l, hop, hc⟩ := F.cutAt e he h0
    exact ⟨fun _ => ⟨l, hop⟩, fun l' hl => by rw [hop] at hl; cases hl; exact hc⟩

/-- **At a cut point no check fails**: it is a function's first op or a `Label`. -/
theorem nofail_cut {s : MachEv.State World} (code : P.prog.funcs[s.func]? = some (P.W s.func).mf.ops.val)
    (CL : CutLabels P s.func) (h : AtCut P s) : ¬ AtFail P s := by
  rintro ⟨-, q, _, imm, -, hq, ho, -⟩
  obtain ⟨-, e, he, hpc⟩ := h
  obtain ⟨l, hl⟩ := (CL e he).1 (by omega)
  have ho : P.prog.opAt s.func s.m.pc = some (.CmpRI (P.W s.func).p0.ri.cret imm) := ho
  simp only [MachEv.Prog.opAt, code, Option.bind_eq_bind, Option.bind_some] at ho
  rw [hpc, hl] at ho
  cases ho

theorem not_atCut_of {g : Nat} (CL : CutLabels P g) {s : MachEv.State World} (hf : s.func = g)
    (af : AfterGoto (P.W g).mf.ops.val s.m.pc)
    (nl : ∀ l, (P.W g).mf.ops.val[s.m.pc]? = some (.Label l) → ¬ IsCut (P.W g).p0 l) : ¬ AtCut P s := by
  subst hf
  rintro ⟨-, e, he, hpc⟩
  obtain ⟨h1, h2⟩ := CL e he
  rw [← hpc] at h1 h2
  obtain ⟨l, hl⟩ : ∃ l, (P.W s.func).mf.ops.val[s.m.pc]? = some (.Label l) := by
    rcases af with h | ⟨p, hp, -⟩
    · exact h
    · exact h1 (by omega)
  exact nl l hl (h2 l hl)

/-- **What a position the absorbed run passes is**: at an op the producer goes over that is no unwinding jump and has
no step, with no cut point just after it. -/
structure Passed (P : WProg World) (st : Nat → MachEv.State World) (m : Nat) : Prop where
  goto : OnGoto P (st m)
  nu : ¬ UnwindJump P (st m)
  nh : ¬ HandlerJump P (st m)
  np : ¬ Produced P (st m)
  call : P.tbl.calleeAt P.prog (st m).func (st m).m.pc = none
  cut : ¬ AtCut P (st (m + 1))
  ncmp : ∀ r imm, opOf P (st m) ≠ some (.CmpRI r imm)

/-- **What BRANCH-HOP asks of the boundary `k` a branch's macro step starts at** (named premises). -/
structure BranchRun (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop where
  /-- Not among a resolver's ops, returned (MACRO-FACTS) or raised (RAISE-RESOLVER), but at the `FrameExit` of a tail
  call: a tail resolver's call is done there, a boundary (`AfterWindow`), one op before its `TailJmpInd`. -/
  res : ∀ op, opOf P (st k) = some op → (∀ f, op ≠ .FrameExit f) → ¬ InRes P st k
  /-- Not inside a cold stub. -/
  stub : ¬ InStub P st k
  /-- Not in propagation code (UNW-BOUNDARY), -/
  prop : ¬ InProp P st k
  /-- nor at the jump into it: the call before it did not raise, -/
  unw : ¬ UnwindJump P (st k)
  /-- Not inside a raised `try/catch` `ApplyMfa` handler check (`InHandler`). -/
  inh : ¬ InHandler P st k

/-- An op the producer goes over outside a resolver's call is no `CmpRI`. -/
theorem ncmp_of {g : Nat} (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {s : MachEv.State World} (hf : s.func = g)
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hp : s.m.pc = ca.pos.val)
    (nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm)) :
    ∀ r imm, opOf P s ≠ some (.CmpRI r imm) := by
  intro r imm h
  have h1 : opOf P s = some ca.op := call_opAt ca (by rw [hf]; exact code) hp
  rw [h1] at h
  exact nr (.inr ⟨r, imm, Option.some.inj h⟩)

/-- An op the producer goes over is no `FrameExit`. -/
theorem goto_notExit {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q)) : ∀ f, c.op ≠ .FrameExit f := by
  intro f hf
  rcases goto_op c hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [hf] at h; cases h)

/-- **An absorption to a call that is no `FrameExit` starts at no `FrameExit`.** -/
theorem absorb_notExit {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {p0 : mach_verify.segprod.Prod} {x : Nat × I64} {c : Call mf sigs atoms}
    (a : Absorb mf sigs atoms p0 x c.entry) (nx : ∀ f, c.op ≠ .FrameExit f) :
    ∃ op, mf.ops.val[x.1]? = some op ∧ ∀ f, op ≠ .FrameExit f := by
  generalize hy : c.entry = y at a
  cases a with
  | refl =>
    subst hy
    exact ⟨_, c.atOp, nx⟩
  | goto c' hx hr _ _ _ _ =>
    subst hx
    exact ⟨_, c'.atOp, goto_notExit c' hr⟩

/-- **A walk step whose call is no `FrameExit` starts among no resolver's ops.** -/
theorem BranchRun.out {st : Nat → MachEv.State World} {k : Nat} (R : BranchRun P st k) {g : Nat}
    (hf : (st k).func = g) (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {d : I64}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((st k).m.pc, d) c.entry)
    (nx : ∀ f, c.op ≠ .FrameExit f) : ¬ InRes P st k := by
  obtain ⟨op, hop, h⟩ := absorb_notExit a nx
  refine R.res op ?_ h
  unfold opOf MachEv.Prog.opAt
  rw [hf, code]
  exact hop

/-- **The absorbed ops from a boundary on end at no boundary.** -/
theorem notB_of_passed {st : Nat → MachEv.State World} {k j : Nat} (R : BranchRun P st k) (hj : k < j)
    (h : ∀ m, k ≤ m → m < j → Passed P st m) : ¬ B P st j := by
  have out : ¬ InRes P st k := by
    obtain ⟨hfn, ca, q, hp, hr, -⟩ := (h k (Nat.le_refl k) hj).goto
    exact R.res ca.op (call_opAt ca hfn hp) (goto_notExit ca hr)
  rintro (⟨hc, -⟩ | ⟨i, sb, hi, hat, -, nobk⟩ | ⟨i, rs, hi⟩ | (⟨i, hi, hu, hall⟩ | ⟨i, hi, hi2, rs, -, -⟩) | ⟨i, rfl, hi⟩)
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact (h m (by omega) (by omega)).cut hc
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact R.stub ⟨i, sb, hik, hat, fun m a b => nobk m a (by omega)⟩
    · exact onGoto_noStub (h i hik hi).goto sb hat
  · have hij : i < j ∧ j ≤ i + 4 := by omega
    rcases Nat.lt_or_ge i k with hik | hik
    · exact out ⟨i, hik, by omega, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
    · obtain ⟨_, hc, -⟩ := rs.1.1
      cases hc.symm.trans (h i hik hij.1).call
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact R.prop (.inl ⟨i, hik, hu, fun m a b => hall m a (by omega)⟩)
    · rcases hu with hu | ⟨c, hc, -⟩
      · exact (h i hik hi).nu hu
      · rw [(h i hik hi).call] at hc
        cases hc
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact out ⟨i, hik, by omega, rs, fun ⟨h3, _⟩ => by omega⟩
    · obtain ⟨_, hc, -⟩ := rs.1
      cases hc.symm.trans (h i hik hi).call
  · have hp := h i (by omega) (Nat.lt_succ_self i)
    rcases hi with ⟨h1, -⟩ | ⟨op, hop, he⟩ | hh
    · exact hp.np h1
    · obtain ⟨hfn, ca, q, hpc, hr, -⟩ := hp.goto
      have h1 : opOf P (st i) = some ca.op := call_opAt ca hfn hpc
      rw [hop] at h1
      cases h1
      exact BeamcProofs.CertCheck.SegprodLand.call_endOp_not_goto ca he hr
    · rcases hh with hh | ⟨i0, heq, hr, hz⟩
      · exact hp.nh hh
      · rcases Nat.lt_or_ge i0 k with hik | hik
        · exact R.inh ⟨i0, hik, by omega, hr, hz⟩
        · obtain ⟨⟨_, hc, -⟩, -⟩ := hr
          cases hc.symm.trans (h i0 hik (by omega)).call

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g)
include h0 hz thunk T

/-- **A resolver's `CmpRI` and `CallInd` are met among its ops only.** -/
theorem inRes_of {i : Nat} (hin : InLen τ.len (i + 1)) {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize}
    (hf : (τ.st i).func = g) (hp : (τ.st i).m.pc = ca.pos.val) (hr : ca.r = .Ok (.Goto q))
    (ok' : CallOk (P.W g).p0 ca)
    (hop : (∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm) : InRes P τ.st i := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  have hin0 : InLen τ.len i := hin.le (Nat.le_succ i)
  have run := edge_running (τ.step i hin)
  -- a resolver's position is `AtResolver`
  have res : ∀ {j : Nat} {q0 : Usize} {cal : MachEv.Callee}, P.tbl.calleeAt P.prog g q0.val = some cal →
      ResolverCallee cal →
      (mach_verify.segprod.resolver_call_at ca.pB (P.W g).mf q0 = ok true ∨
        mach_verify.segprod.resolver_handler_call_at ca.pB (P.W g).mf q0 = ok true) →
      (τ.st j).func = g → (τ.st j).m.pc = q0.val → AtResolver P (τ.st j) := by
    intro j q0 cal hcal hcr hres f0 p0
    refine ⟨⟨cal, by rw [f0, p0]; exact hcal, hcr⟩, q0, p0, .inl ?_⟩
    rw [f0]
    rcases hres with hres | hres
    · exact .inl (resolver_call_at_congr ok'.pb.2 hres)
    · exact .inr (resolver_handler_call_at_congr ok'.pb.2 hres)
  rcases hop with ⟨reg, n, hop⟩ | ⟨reg, imm, hop⟩
  · obtain ⟨-, hne, hpos, hres⟩ := Call_callInd_resolver ca hr hop
    obtain ⟨op0, ho, hcall⟩ := ok'.res hne
    have o123 : ∃ l, (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 1]? = some (.CmpRI ca.pB.ri.cret 0#i32) ∧
        (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 2]? = some (.Jcc .Eq l) ∧
        (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 3]? = some (.CallInd ca.pB.ri.cret n) := by
      rcases hres with hres | hres
      · obtain ⟨l, -, o1, o2, -⟩ := resolver_ops hres
        have hreg := (Call_callInd_resolver ca hr hop).1
        exact ⟨l, o1, o2, by rw [← hpos, ca.atOp, hop, hreg]⟩
      · obtain ⟨o1, l, -, -, -, o2, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
        have hreg := (Call_callInd_resolver ca hr hop).1
        exact ⟨l, o1, o2, by rw [← hpos, ca.atOp, hop, hreg]⟩
    obtain ⟨l, o1, o2, o3⟩ := o123
    rw [← at_] at hcall o1 o2 o3
    obtain ⟨cal, hcal, hcr⟩ := ResolverOp.callee_of_resOp thunk ho hcall
    obtain ⟨j, rfl, f0, p0, hne⟩ := resolver_back h0 hz hin0 run hf (hp.trans hpos)
      (by simp [MachEv.AbiTable.calleeAt, o3]) (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
    refine ⟨j, by omega, by omega, res hcal hcr hres f0 p0, fun ⟨_, _, _, zc⟩ => hne ?_⟩
    rw [f0] at zc
    rw [ok'.pb.2.ri, zc]
    rfl
  · obtain ⟨q0, op0, hpos, ho, hcall, hres⟩ := cmpRI_resolver ca hr hop
    have o : P.prog.opAt g (q0.val + 1) = some (.CmpRI reg imm) := by rw [at_, ← hpos, ca.atOp, hop]
    rw [← at_] at hcall
    obtain ⟨cal, hcal, hcr⟩ := ResolverOp.callee_of_resOp thunk ho hcall
    obtain ⟨j, rfl, f0, p0⟩ := pred_at (p := q0.val) h0 hz hin0 run hf (hp.trans hpos)
      (by simp [MachEv.AbiTable.calleeAt, o]) (fun _ h => by rw [o] at h; cases h)
      (fun h => by rw [h.1] at hcal; cases hcal)
    exact ⟨j, by omega, by omega, res hcal hcr hres f0 p0, fun ⟨h3, _⟩ => by omega⟩

omit h0 hz thunk T in
/-- A `Jcc Eq` at `q' + 6` of a `try/catch` `ApplyMfa` handler call is never absorbed as `Goto` by `segprod`. -/
theorem not_handlerJump_of_jcc_goto {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize}
    (hr : ca.r = .Ok (.Goto q)) (np : ca.pA.steps.val.length = ca.pB.steps.val.length)
    (ok' : CallOk (P.W g).p0 ca)
    {l : U32} (hl : ca.op = .Jcc .Eq l)
    {q' : Usize} (hpc' : ca.pos.val = q'.val + 6)
    (hres' : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf q' = ok true) : False := by
  obtain ⟨-, -, -, h1l, -, -, -, -, -, -, ⟨imm_c, hcmp1, himm_c⟩, hj2, hpb, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hres'
  have h1_eq : l = h1l := by
    have : (P.W g).mf.ops.val[q'.val + 6]? = some (.Jcc .Eq l) := by
      rw [← hpc']; exact ca.atOp.trans (by rw [hl])
    rw [hj2] at this; exact Option.some.inj (by cases this; rfl)
  subst h1_eq
  have e_j := ca.eq
  rw [hr, hl] at e_j
  rcases BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_split e_j with
    ⟨-, -, -, -, -, -, -, -, hp_past⟩ |
    ⟨-, -, -, -, -, -, -, -, hrp, hrh2, -, -, -⟩ |
    ⟨hj, -, -⟩
  · rcases BeamcProofs.CertCheck.SegprodTrace.past_check_cases hp_past with ⟨hpb', -⟩ | ⟨-, h⟩
    · rw [BeamcProofs.CertCheck.SegprodTrace.propBlock_congr ok'.pb.2, hpb] at hpb'; cases Result.ok_injective hpb'
    · cases h
  · have hq4 : ca.pB.resolver_pos.val = q'.val + 4 := by omega
    have hcall_at := (BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrh2).1
    rw [hq4, hcmp1] at hcall_at
    have himm0 : imm_c = (0#i32 : I32) := (beamc_core.mach.MachOp.CmpRI.inj (Option.some.inj hcall_at)).2
    subst himm0
    have hz : IScalar.hcast .U64 (IScalar.cast .I64 (0#i32 : I32)) = 0#u64 := by decide
    rw [hz] at himm_c
    simp [BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE] at himm_c
  · unfold mach_verify.segprod.jcc at hj
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp hj
    cases o with
    | some _ =>
      obtain ⟨k_s, hk_s, ⟨st_s, hst_s, -, -⟩, -⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc ho hj
      have := (List.getElem?_eq_some_iff.mp hst_s).1; omega
    | none =>
      obtain ⟨-, -, -, -, -, -, -, -, imm_g, k_g, -, -, hp_g⟩ :=
        BeamcProofs.CertCheck.SegprodSound.jcc_goto hj ho
      obtain ⟨-, -, -, -, hpb'⟩ := BeamcProofs.CertCheck.SegprodSound.p_prop_spec hp_g
      rw [BeamcProofs.CertCheck.SegprodTrace.propBlock_congr ok'.pb.2, hpb] at hpb'; cases Result.ok_injective hpb'

/-- **An absorbed op outside a resolver's call only moves the pc**, to where the producer goes on, at the same offset,
unless it is an unwinding jump. -/
theorem absorbed_silent {i : Nat} (hin : InLen τ.len (i + 1)) (out : ¬ InRes P τ.st i)
    (nu : ¬ UnwindJump P (τ.st i))
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize}
    (hf : (τ.st i).func = g) (hp : (τ.st i).m.pc = ca.pos.val) (hr : ca.r = .Ok (.Goto q))
    (np : ca.pA.steps.val.length = ca.pB.steps.val.length) (ok' : CallOk (P.W g).p0 ca) :
    τ.ev i = [] ∧ τ.st (i + 1) = movePc (τ.st i) q.val ∧ ca.sp' = ca.sp := by
  have hst := τ.step i hin
  have hfn : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hf]; exact T.code
  have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn hp
  rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨c, l, hl⟩ | h | h
  · exact absorb_label_step ca hr hl hst hop hp
  · exact absorb_jmp_step ca hr hl (labelPosOK_of_lp ok'.pb.1 T.below l) T.uniq hfn hst hop
  · obtain ⟨hq, hsp, rfl⟩ := MidState.absorbed_jcc ca hr np hl
    rw [hl] at hop
    cases hcond : (τ.st i).m.condition .Eq with
    | none => exact (WalkReach.jcc_none_stuck hst hop hcond).elim
    | some b =>
      cases b with
      | false =>
        obtain ⟨he, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hop hcond hst
        refine ⟨he, e.trans ?_, hsp⟩
        simp only [movePc, MState.adv, MState.goto, hq, hp]
      | true =>
        by_cases hj : IsHandlerJcc P (τ.st i)
        · rcases hj with ⟨q', c', hpc' | hpc', hcal', hcr', hres'⟩
          · exact (out (by
              obtain ⟨o1, l', -, -, -, o2, -, -, -⟩ :=
                BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres'
              have ho1 : P.prog.opAt (τ.st i).func (q'.val + 1) =
                  some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
                rw [hf]; simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]; rwa [← hf]
              have ho2 : P.prog.opAt (τ.st i).func (q'.val + 2) = some (.Jcc .Eq l') := by
                rw [hf]; simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]; rwa [← hf]
              have hruni : (τ.st i).outcome = .running := edge_running hst
              obtain ⟨i1, hi1, f1, p1⟩ := pred_at (p := q'.val + 1) h0 hz (hin.le (by omega)) hruni rfl hpc'
                (by simp [MachEv.AbiTable.calleeAt, ho2]) (fun _ h => by rw [ho2] at h; cases h) (by
                  rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [ho1] at h; cases h))
              have in1 : InLen τ.len i1 := hin.le (by omega)
              obtain ⟨i0, hi0, f0, p0⟩ := pred_at (p := q'.val) h0 hz in1 (edge_running (τ.step i1 (hin.le (by omega))))
                f1 p1 (by simp [MachEv.AbiTable.calleeAt, ho1]) (fun _ h => by rw [ho1] at h; cases h) (by
                  rintro ⟨h, -⟩; rw [hcal'] at h; cases h)
              exact ⟨i0, by omega, by omega, ⟨⟨c', by rw [f0, p0]; exact hcal', hcr'⟩, q', p0,
                .inl (.inr (by rw [f0]; exact hres'))⟩, fun ⟨h3, _⟩ => by omega⟩)).elim
          · exact (not_handlerJump_of_jcc_goto hr np ok' hl (q' := q') (by rw [← hp]; exact hpc') (by rwa [← hf])).elim
        · exact (nu (.inl ⟨l, hop, not_produced_of_fold T hf hp hr np ok' hl, hj, hcond⟩)).elim
  · exact (out (inRes_of h0 hz thunk T hin hf hp hr ok' (.inl h))).elim
  · exact (out (inRes_of h0 hz thunk T hin hf hp hr ok' (.inr h))).elim

/-- **Over the absorbed ops up to position `n`** the run only moves the pc, passing no boundary's op: it comes to where
they lead (`y`, no `Label`), or is still on them at `n`. -/
theorem run_absorbed (CL : CutLabels P g) {n k0 : Nat} (hin : InLen τ.len n)
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    (∀ l, (P.W g).mf.ops.val[y.1]? ≠ some (.Label l)) →
    ∀ k, k0 ≤ k → k ≤ n → (∀ m, k0 ≤ m → m < k → Passed P τ.st m) → ¬ InRes P τ.st k →
      (OnGoto P (τ.st k) → ¬ UnwindJump P (τ.st k)) →
      (τ.st k).func = g → (τ.st k).m.pc = x.1 →
      (∃ i, k ≤ i ∧ i ≤ n ∧ x.2 = y.2 ∧ τ.st i = movePc (τ.st k) y.1 ∧ ¬ InRes P τ.st i ∧
        (∀ m, k0 ≤ m → m < i → Passed P τ.st m) ∧ ∀ m, k ≤ m → m < i → τ.ev m = []) ∨
      ∀ m, k0 ≤ m → m < n → Passed P τ.st m := by
  induction a with
  | refl x =>
    intro _ k _ hk hist out _ hf hp
    exact .inl ⟨k, Nat.le_refl k, hk, rfl, by rw [← hp]; rfl, out, hist, fun m h1 h2 => by omega⟩
  | @goto ca x y q hx hr np ok' nc rest ih =>
    intro hy k hk0 hk hist out hnu hf hp
    subst hx
    rcases Nat.lt_or_ge k n with hlt | hge
    swap
    · obtain rfl : k = n := by omega
      exact .inr hist
    have hgo : OnGoto P (τ.st k) := by
      unfold OnGoto
      rw [hf]
      exact ⟨T.code, ca, _, hp, hr, np, ok'⟩
    have nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm) := fun h =>
      out (inRes_of h0 hz thunk T (hin.le hlt) hf hp hr ok' h)
    obtain ⟨he, e1, hsp⟩ := absorbed_silent h0 hz thunk T (hin.le hlt) out (hnu hgo) hf hp hr np ok'
    have hnc := goto_noCallee T hf hp hr
    have hf1 : (τ.st (k + 1)).func = g := by rw [e1]; exact hf
    have hp1 : (τ.st (k + 1)).m.pc = q.val := by rw [e1]; rfl
    have af : AfterGoto (P.W g).mf.ops.val (τ.st (k + 1)).m.pc := by
      rw [hp1]
      exact afterGoto_of hr np ok' nr
    have cut : ¬ AtCut P (τ.st (k + 1)) := by
      refine not_atCut_of CL hf1 af fun l hl hc => ?_
      rw [hp1] at hl
      exact hy l (by rw [nc l hl hc]; exact hl)
    have hist' : ∀ m, k0 ≤ m → m < k + 1 → Passed P τ.st m := by
      intro m h1 h2
      rcases Nat.lt_or_ge m k with h | h
      · exact hist m h1 h
      · obtain rfl : m = k := by omega
        have hnh' : ¬ HandlerJump P (τ.st m) := by
          rintro ⟨q', c', l', hpq', -, -, hres', hop', -⟩
          have hop_ca : opOf P (τ.st m) = some ca.op := call_opAt ca (by rw [hf]; exact T.code) hp
          have h_eq : ca.op = .Jcc .Eq l' := Option.some.inj (hop_ca.symm.trans hop')
          exact not_handlerJump_of_jcc_goto hr np ok' h_eq (by change ca.entry.1 = _; rw [← hp]; exact hpq') (by rwa [← hf])
        exact ⟨hgo, hnu hgo, hnh', not_produced_of_goto T hf hp hr np ok' nr, hnc, cut, ncmp_of T.code hf hp nr⟩
    rcases ih hy (k + 1) (by omega) hlt hist' (not_inRes_succ out hnc) (not_unwind_of hf1 af) hf1 hp1 with
      ⟨i, h1, h2, h3, h4, h5, h6, h7⟩ | h
    · refine .inl ⟨i, by omega, h2, hsp.symm.trans h3, by rw [h4, e1]; rfl, h5, h6, ?_⟩
      intro m a b
      rcases Nat.lt_or_ge k m with h | h
      · exact h7 m h b
      · obtain rfl : m = k := by omega
        exact he
    · exact .inr h

end Run

/-- **The run comes to the walk's next call** from boundary `k`, over the ops the producer absorbs, before a position
`k'` up to which it does not only go over them (`stop`: a boundary, `notB_of_passed`, or a callee's state). -/
theorem reach_call {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat} (hle : k ≤ k') (hin : InLen τ.len k')
    (stop : ¬ ∀ m, k ≤ m → m < k' → Passed P τ.st m) (R : BranchRun P τ.st k) (hf : (τ.st k).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (out : ¬ InRes P τ.st k) :
    ∃ i, k ≤ i ∧ i < k' ∧ d = c.sp ∧ τ.st i = movePc (τ.st k) c.pos.val ∧ ¬ InRes P τ.st i ∧
      ∀ m, k ≤ m → m < i → Passed P τ.st m := by
  rcases run_absorbed h0 hz thunk T CL (k0 := k) hin ha
      (fun l h => nl l (Option.some.inj (c.atOp.symm.trans h)))
      k (Nat.le_refl k) hle (fun m h1 h2 => by omega) out (fun _ => R.unw) hf rfl with
    ⟨i, h1, h2, h3, h4, h5, h6, -⟩ | h
  · rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact ⟨i, h1, h, h3, h4, h5, h6⟩
    · rw [h] at h6
      exact absurd h6 stop
  · exact absurd h stop

/-- **The machine at a `Jcc` with no cold stub**: its macro step only moves the pc to the `Jcc`, and takes it. `arm`:
where the flags define the condition, it is `taken`. -/
theorem branch_at {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) (hf0 : (τ.st k).func = g) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    {n : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci n = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l)
    (hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none) {d : I64}
    (ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    {taken : Bool} (arm : ∀ b, (τ.st k).m.condition cond = some b → b = taken) :
    d = c.sp ∧ ∃ i, k' = i + 1 ∧ τ.st i = movePc (τ.st k) c.pos.val ∧
      P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.Jcc cond l) ∧ (τ.st i).m.condition cond = some taken := by
  obtain ⟨i, hki, hik', hd, hsi, hri, hgo⟩ := reach_call h0 hz thunk T CL (Nat.le_of_lt hlt) hin
    (fun h => notB_of_passed R hlt h hB) R hf0 ha0 (fun l h => by rw [hop] at h; cases h)
    (R.out hf0 T.code ha0 fun f h => by rw [hop] at h; cases h)
  refine ⟨hd, i, ?_⟩
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf0
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hfni : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.Jcc cond l) := by
    rw [call_opAt c hfni hpi, hop]
  -- just after it is the next boundary
  have hB1 : B P τ.st (i + 1) := by
    refine b_of_produced ?_ ?_ ?_ (fun h => by
      obtain ⟨c', hc', -⟩ := h.1.1
      have hopi' : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.Jcc cond l) := hopi
      simp [MachEv.AbiTable.calleeAt, hopi'] at hc')
      (by
        rintro ⟨i0, h1', h2', hr, hz⟩
        rcases Nat.lt_or_ge i0 k with hlt' | hge'
        · exact R.inh ⟨i0, hlt', by omega, hr, hz⟩
        · rcases Nat.lt_or_ge i0 i with hlt'' | hge''
          · obtain ⟨⟨c', hcal', -⟩, -⟩ := hr
            rw [(hgo i0 hge' hlt'').call] at hcal'; cases hcal'
          · obtain rfl : i0 = i := by omega
            obtain ⟨⟨c', hcal', -⟩, -⟩ := hr
            have hopi' : P.prog.opAt (τ.st i0).func (τ.st i0).m.pc = some (.Jcc cond l) := hopi
            simp [MachEv.AbiTable.calleeAt, hopi'] at hcal')
    · unfold Produced
      rw [hfi]
      exact ⟨hg, ci, hs, _, c, (T.inv ci hs).lt hc, hc, hpi.symm, fun l' h => by rw [hop] at h; cases h⟩
    · rintro ⟨i0, sb, hi0, hat, nobk⟩
      rcases Nat.lt_or_ge i0 k with h | h
      · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
      rcases Nat.lt_or_ge i0 i with h' | h'
      · exact onGoto_noStub (hgo i0 h h').goto sb hat
      obtain rfl : i0 = i := by omega
      obtain ⟨cd', l', hop', hsb⟩ := hat
      have e := hopi.symm.trans hop'
      cases e
      rw [hfi, hst0] at hsb
      cases Result.ok_injective hsb
    · rintro ⟨j, h1, h2, rs, -⟩
      exact not_inRes_succ hri (by simp [MachEv.AbiTable.calleeAt, hopi]) ⟨j, h1, h2, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
  have hk' : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hB1 (nB _ (by omega) h)
    · omega
  subst hk'
  refine ⟨rfl, hsi, hopi, ?_⟩
  have hstep := τ.step i hin
  obtain ⟨b1, h1⟩ := step_jccDefined hfni hopi hstep
  have h2 : (τ.st k).m.condition cond = some b1 := by
    rw [hsi] at h1
    exact h1
  rw [h1, arm b1 h2]

/-- **BRANCH-HOP**: at a `Branch` step the machine's macro step only moves the pc, to the arm it took. -/
theorem branchHop_of {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (E0 : EntryLabel P g)
    (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (chk : opt_verify.seg.check_segment arC (P.X g).segs.val[ci.val] = ok true)
    {a : SymStep} (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {cd th el : U32}
    (hk : a.kind = .Branch cd th el) {taken : Bool}
    (arm : ∀ c cond l b, (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Jcc cond l →
      (τ.st k).m.condition cond = some b → b = taken)
    (next : y'.2.2.1.step = if taken then th else el) :
    BranchHop (P.X g) (P.W g) pin ci (τ.st k) (τ.st k') y y' := by
  obtain ⟨hf, _, c, d, hfn, I, hc, hpos, hctx, hsp, hen, hun⟩ := ht
  have hf0 : (τ.st k).func = g := hf.trans F.func
  -- the step is the `Branch` of a `Jcc` call
  obtain ⟨c0, hc0, o, lk⟩ := I.get _ _ ha
  rw [hc] at hc0
  cases hc0
  obtain ⟨cond, l, b, t0, e0, hop, lo, hb, bk⟩ := branch_call o hk
  have ok' := I.ok _ _ hc
  obtain ⟨hst, hend⟩ := branch_then c hop lo hb bk (fun err hne h => hne (T.noErr ci hs _ c err hc h))
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none :=
    (stub_at_congr ok'.pb.2 l).symm.trans hst
  have nT : ¬ TailRes (P.W g) c := by
    exact fun t => t.2.1.ne_jcc _ _ hop
  have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry := by
    rcases hpos with ⟨h, -⟩ | h | h
    · exact h
    · exact absurd h.1 nT
    · rcases h.1 with ⟨-, -, b1, hb1, hk1⟩ | ⟨-, -, -, b1, -, hb1, hk1, -⟩ <;>
        (rw [hb] at hb1; cases hb1; rw [bk] at hk1; cases hk1)
  have hun0 : BeamcProofs.RouteB.E2.Unent ((P.X g).prog.saved (P.X g).arch (P.X g).func) (τ.st k) d.val := by
    rcases hun with h | h | h
    · exact h
    · rw [hop] at h
      exact h.elim
    · exact absurd h.1 nT
  -- the run comes to the `Jcc`
  obtain ⟨hd, i, rfl, hsi, hopi, hcd⟩ := branch_at h0 hz thunk hg T (cutLabels_of F E0) hlt hin hB nB R hf0 hs hc hop
    hst0 ha0 (fun b => arm c cond l b hc hop)
  subst hd
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf0
  have hfni : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hstep := τ.step i hin
  -- the machine only moved, to the arm it took
  obtain ⟨q, hq, hσ⟩ : ∃ q, q = (if taken = true then labelAt c.pB l else c.pos.val + 1) ∧
      τ.st (i + 1) = movePc (τ.st k) q := by
    cases taken with
    | false =>
      obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hopi hcd hstep
      refine ⟨c.pos.val + 1, by simp, ?_⟩
      rw [e, hsi]
      rfl
    | true =>
      obtain ⟨q, hl, e⟩ := step_jccTaken hfni hopi hcd hstep
      have hne := jcc_label_ne c hop hst (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
      refine ⟨q, ?_, ?_⟩
      · rw [if_pos rfl]
        exact T.uniq l q _ hl (labelPosOK_of_lp ok'.pb.1 T.below l hne ⟨q, hl⟩)
      · rw [e, hsi]
        rfl
  -- the arm's first step
  have arms := (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps_fwd chk _ _ ha).2.2 cd th el hk
  obtain ⟨c', hc', af, hent, hgt⟩ : ∃ c', (P.W g).C ci y'.2.2.1.step.val = some c' ∧
      ArmFollows (P.W g).p0 c taken c' ∧ (c' ≠ c → y'.2.2.1.step.val = c'.pB.steps.val.length) ∧
      y.2.2.1.step.val < y'.2.2.1.step.val := by
    have l2 := lk.2 cd th el hk
    have e2 := (I.ent _ _ _ ha hc).2 cd th el hk
    cases taken with
    | false =>
      have hn : y'.2.2.1.step = el := by simpa using next
      rw [hn]
      obtain ⟨c', h1, h2⟩ := l2.2 arms.2.1
      exact ⟨c', h1, h2, fun _ => e2.2 arms.2.1 c' h1, arms.2.2⟩
    | true =>
      have hn : y'.2.2.1.step = th := by simpa using next
      rw [hn]
      obtain ⟨c', h1, h2⟩ := l2.1 arms.1.1
      exact ⟨c', h1, h2, e2.1 arms.1.1 c' h1, arms.1.2⟩
  have hent' : TailRes (P.W g) c' → y'.2.2.1.step.val = c'.pB.steps.val.length := fun t =>
    hent fun e => nT (e ▸ t)
  have nS : ¬ TailStep (P.W g) ci y := by
    rintro ⟨c1, h1, t, -⟩
    rw [hc] at h1
    cases h1
    exact nT t
  have nS' : ¬ TailStep (P.W g) ci y' := by
    rintro ⟨c1, h1, t, lt⟩
    rw [hc'] at h1
    cases h1
    have := hent' t
    omega
  refine ⟨if_neg nS, ?_, ?_, fun Zn h => ?_, ?_, ?_⟩
  · unfold seen
    rw [if_neg nS', hσ]
    rfl
  · rw [hσ]
    exact viewLe_refl _
  · rw [hσ]
    exact h.congr rfl rfl rfl rfl rfl rfl
  · rw [hσ]
  rcases af with ⟨ht1, hcc⟩ | ⟨e, he, hab⟩
  · -- the cut edge the call itself pushed
    subst hcc ht1
    obtain ⟨a', ha'⟩ : ∃ a', (P.X g).segs.val[ci.val].steps.val[y'.2.2.1.step.val]? = some a' :=
      ⟨_, List.getElem?_eq_getElem (I.lt hc')⟩
    obtain ⟨c1, h1, o', -⟩ := I.get _ _ ha'
    rw [hc'] at h1
    cases h1
    have ed : EdgeAt (P.W g) c (τ.st (i + 1)) c.sp y' := by
      cases o' with
      | stepped hr _ _ _ =>
        exfalso
        rcases call_shape c hop with ⟨-, n, -⟩ | ⟨hr', -⟩
        · exact n _ _ hr
        · rw [hr'] at hr
          cases hr
      | inCall lo' hb' same _ =>
        rcases hend _ _ hgt hb' with hke | ⟨hfl, hj1, b'', hb'', hb''k⟩
        · have s := same.1
          rw [hke] at s
          have hk' : a'.kind = .End := kind_of_skel s (fun _ _ _ h => by cases h)
          exact EdgeAtPc.edgeAt_taken F hs I ha' hk' hc' hop (σt := τ.st (i + 1)) (by rw [hσ]; exact hf0)
            hstep hopi hcd hst0
        · exact EdgeAtPc.edgeAt_taken_clob F hs I hc' hop (σt := τ.st (i + 1)) (by rw [hσ]; exact hf0)
            hj1 hb' hfl hb'' hb''k hstep hopi hcd hst0
    rw [hσ] at ed ⊢
    exact ⟨hf, hs, c, c.sp, hfn, I, hc', .inr (.inr ed), hctx, hsp, hen, .inl hun0⟩
  · have ri : c'.pB.ri = c.pB.ri := BeamcProofs.CertCheck.SegprodLand.riConst_of_inv I _ _ _ _ hc hc'
    simp only [Call.armExit, hop, Option.some.injEq] at he
    rw [← he, ← hq] at hab
    rw [hσ]
    exact ⟨hf, hs, c', c.sp, hfn, I, hc', .inl ⟨hab.1, hent', .inl hab.2⟩, by rw [ri]; exact hctx, by rw [ri]; exact hsp, hen,
      .inl hun0⟩

/-- **`BranchPrem.hop`**: BRANCH-HOP at a `Branch` event of an accepted path. `arm`: the choice the walk took is the
machine's, where the flags define the condition (they do where the `Jcc` steps). -/
theorem branchHop_event {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (E0 : EntryLabel P g)
    (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (chk : opt_verify.seg.check_segment arC (P.X g).segs.val[ci.val] = ok true)
    {choices : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step cc : U32} {taken : Bool} {psT ps' : certcheck_mach.path_check.P}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val] choices y
      (ar, st, cur, .Branch step cc taken, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Branch step cc taken) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (arm : ∀ stp cd th el c cond l b ch, (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
      stp.kind = .Branch cd th el → (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Jcc cond l →
      choices.val[y.2.2.1.choice.val]? = some ch → (τ.st k).m.condition cond = some b → b = decide (ch.val = 0)) :
    BranchHop (P.X g) (P.W g) pin ci (τ.st k) (τ.st k') y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) := by
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  obtain ⟨stp, cond, th, el, ch, ar1, st1, hstp, hk, hch, -, -, -, rfl, hcur⟩ := iter_branch_event hi
  unfold certcheck_mach.path_check.tgt_event at hte
  obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
  obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
  have e := Result.ok_injective hte
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, -, -, rfl⟩ := e
  exact branchHop_of h0 hz thunk hg F T hlt hin hB nB E0 R hs ht chk hstp hk
    (fun c cond' l b hc hop hb => arm stp cond th el c cond' l b ch hstp hk hc hop hch hb) hcur

end BeamcProofs.RouteB.Checker.BranchHopOf
