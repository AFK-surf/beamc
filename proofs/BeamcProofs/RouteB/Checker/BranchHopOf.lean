import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.SegCheckSound
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.RouteB.Checker.AbsorbedOf
import BeamcProofs.RouteB.Checker.EdgeAtPc
import BeamcProofs.RouteB.Checker.RunPos

/-!
# The machine's hop at a branch (BRANCH-HOP; LV)

A `Branch` event is a macro step: the run goes over the ops the producer absorbs, each of which only moves the pc
(`absorbed_silent`, `run_absorbed`), and takes the branch's `Jcc`, which ends the macro step. So the machine reads
the same words, its heap view, zones and `ctx` stay, and it stands at the first call of the arm it took, or, for a
`then` arm that is a cut, at the cut edge the same call pushed (`branchHop_of`: `BranchHop`, the premise `hop` of
`BranchPrem`).

Named premises (`BranchRun`), of the boundary `k` the step starts at: it is inside no resolver's call and no cold
stub, and the ops the producer absorbs on the way to the `Jcc` end at no boundary (`nb`, the part of `SegprodLand`'s
`brun` about the absorbed run; it also says that no absorbed check there is taken, for an unwinding jump ends at a
boundary).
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
    ∃ (q : Usize) (f n : U32), pos - 1#usize = ok q ∧ pos.val = q.val + 1 ∧
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ mf.ops.val[q.val]? = some (.CallFunc f n) := by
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
    exact ⟨q, func, n, hq, hqv, hf, hat⟩
  | _ => simp at h

set_option maxHeartbeats 1000000 in
/-- **A `CmpRI` the producer goes over is a resolver's**: the op before it is the resolver's call. -/
theorem cmpRI_resolver {q : Usize} (hr : c.r = .Ok (.Goto q)) {reg : U8} {imm : I32} (hop : c.op = .CmpRI reg imm) :
    ∃ (q0 : Usize) (f n : U32), c.pos.val = q0.val + 1 ∧
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ mf.ops.val[q0.val]? = some (.CallFunc f n) ∧
      mach_verify.segprod.resolver_call_at c.pB mf q0 = ok true := by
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
  obtain ⟨q0, f, n, hq0, hv, hf, hat⟩ := after_packed_ok hb
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hq0] at hi
  cases Result.ok_injective hi
  obtain ⟨b1, hres, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  · subst hb1
    exact ⟨q0, f, n, hv, hf, hat, hres⟩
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

variable {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
include ho

/-- A `Jcc` call reads its label's cold stub. -/
theorem jcc_stub : ∃ o, mach_verify.segprod.stub_at c.pB mf l = ok o := by
  have e := c.eq
  rw [ho] at e
  have h := one_op_jcc_eq e
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, h1, -⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨o, h1⟩

/-- An absorbed `Jcc` leads to no cold stub. -/
theorem absorbed_noStub {q : Usize} (hr : c.r = .Ok (.Goto q))
    (np : c.pA.steps.val.length = c.pB.steps.val.length) :
    mach_verify.segprod.stub_at c.pB mf l = ok none := by
  obtain ⟨o, h⟩ := jcc_stub c ho
  cases o with
  | none => exact h
  | some stub =>
    exfalso
    have e := c.eq
    rw [hr, ho] at e
    obtain ⟨j, hj, ⟨st, hst, -, -⟩, -⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc h (one_op_jcc_eq e)
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega

/-- A `Jcc` call that pushed a step, with no cold stub at its label, has the label's position. -/
theorem jcc_label_ne (hst : mach_verify.segprod.stub_at c.pB mf l = ok none)
    (hlt : c.pB.steps.val.length < c.pA.steps.val.length) :
    labelAt c.pB l ≠ mach_verify.segprod.NOPOS.val := by
  have e := c.eq
  rw [ho] at e
  have h := one_op_jcc_eq e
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
    (hb : c.pA.steps.val[j]? = some b) {cd t e : U32} (hk : b.kind = .Branch cd t e) :
    mach_verify.segprod.stub_at c.pB mf l = ok none ∧
      ∀ j' b', j < j' → c.pA.steps.val[j']? = some b' → b'.kind = .End := by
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
  obtain ⟨o, hst⟩ := jcc_stub c ho
  rcases call_shape c ho with ⟨-, -, hs, hn⟩ |
    ⟨-, l', ks, ⟨_, _, k1, -⟩, ⟨h0, -, _, _, _, rfl⟩ | ⟨_, -, -, _, _, _, _, rfl⟩⟩
  · cases o with
    | some sb =>
      exfalso
      obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := hs ⟨sb, hst⟩ <;> exact no k1 (by simp)
    | none =>
      refine ⟨hst, fun j' b' hj hb' => ?_⟩
      exfalso
      obtain ⟨ks, k1, rfl | ⟨_, _, _, rfl⟩⟩ := hn hst
      · exact no k1 (by simp)
      · have h := (List.getElem?_eq_some_iff.mp (at_ k1 (by omega) hb')).1
        simp only [List.length_singleton] at h
        omega
  · refine ⟨h0, fun j' b' hj hb' => ?_⟩
    have h := at_ k1 (by omega) hb'
    have hl := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at hl
    rw [show j' - c.pB.steps.val.length = 1 by omega] at h
    exact (Option.some.inj h).symm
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

/-- **Position `i` is among a resolver's ops**: the run was at a resolver less than four steps before, whether it
returned or raised. -/
def InRes (P : WProg World) (st : Nat → MachEv.State World) (i : Nat) : Prop :=
  ∃ j, j < i ∧ i < j + 4 ∧ AtResolver P (st j)

theorem not_inRes_succ {st : Nat → MachEv.State World} {i : Nat} (h : ¬ InRes P st i)
    (hc : P.tbl.calleeAt P.prog (st i).func (st i).m.pc = none) : ¬ InRes P st (i + 1) := by
  rintro ⟨j, h1, h2, a⟩
  rcases Nat.lt_or_ge j i with hj | hj
  · exact h ⟨j, hj, by omega, a⟩
  · obtain rfl : j = i := by omega
    rw [a.1] at hc
    cases hc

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
  have h1 := absorbed_noStub ca ho hr np
  rw [stub_at_congr ok'.pb.2 l, hst] at h1
  cases Result.ok_injective h1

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
  have res : ∀ {j : Nat} {q0 : Usize} {f n : U32}, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.prog.opAt g q0.val = some (.CallFunc f n) →
      mach_verify.segprod.resolver_call_at ca.pB (P.W g).mf q0 = ok true →
      (τ.st j).func = g → (τ.st j).m.pc = q0.val → AtResolver P (τ.st j) := by
    intro j q0 f n hth hcall hres f0 p0
    refine ⟨by rw [f0, p0]; simp [MachEv.AbiTable.calleeAt, hcall, thunk f hth], q0, p0, .inl ?_⟩
    rw [f0]
    exact resolver_call_at_congr ok'.pb.2 hres
  rcases hop with ⟨reg, n, hop⟩ | ⟨reg, imm, hop⟩
  · obtain ⟨-, hne, hpos, hres⟩ := Call_callInd_resolver ca hr hop
    obtain ⟨func, k1, hth, hcall⟩ := ok'.res hne
    obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
    rw [← at_] at hcall o1 o2 o3
    have hcal : P.tbl.calleeAt P.prog g ca.pB.resolver_pos.val = some (.thunk .applyMfaPacked) := by
      simp [MachEv.AbiTable.calleeAt, hcall, thunk func hth]
    obtain ⟨j, rfl, f0, p0, -⟩ := resolver_back h0 hz hin0 run hf (hp.trans hpos)
      (by simp [MachEv.AbiTable.calleeAt, o3]) (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
    exact ⟨j, by omega, by omega, res hth hcall hres f0 p0⟩
  · obtain ⟨q0, f, n, hpos, hth, hcall, hres⟩ := cmpRI_resolver ca hr hop
    have o : P.prog.opAt g (q0.val + 1) = some (.CmpRI reg imm) := by rw [at_, ← hpos, ca.atOp, hop]
    rw [← at_] at hcall
    have hcal : P.tbl.calleeAt P.prog g q0.val = some (.thunk .applyMfaPacked) := by
      simp [MachEv.AbiTable.calleeAt, hcall, thunk f hth]
    obtain ⟨j, rfl, f0, p0⟩ := pred_at (p := q0.val) h0 hz hin0 run hf (hp.trans hpos)
      (by simp [MachEv.AbiTable.calleeAt, o]) (fun _ h => by rw [o] at h; cases h)
      (fun h => by rw [h.1] at hcal; cases hcal)
    exact ⟨j, by omega, by omega, res hth hcall hres f0 p0⟩

/-- **An absorbed op outside a resolver's call only moves the pc**, to where the producer goes on, at the same offset,
unless it is an unwinding jump. -/
theorem absorbed_silent {i : Nat} (hin : InLen τ.len (i + 1)) (out : ¬ InRes P τ.st i)
    (nu : ¬ UnwindJump P (τ.st i)) {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize}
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
      | true => exact (nu (.inl ⟨l, hop, not_produced_of_fold T hf hp hr np ok' hl, hcond⟩)).elim
  · exact (out (inRes_of h0 hz thunk T hin hf hp hr ok' (.inl h))).elim
  · exact (out (inRes_of h0 hz thunk T hin hf hp hr ok' (.inr h))).elim

/-- **Over the absorbed ops up to position `n`** the run only moves the pc: it comes to where they lead, or is still on
them at `n`. -/
theorem run_absorbed {n k0 : Nat} (hin : InLen τ.len n)
    (nu : ∀ i, k0 ≤ i → i < n → (∀ m, k0 ≤ m → m ≤ i → OnGoto P (τ.st m)) → ¬ UnwindJump P (τ.st i))
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    ∀ k, k0 ≤ k → k ≤ n → (∀ m, k0 ≤ m → m < k → OnGoto P (τ.st m)) → ¬ InRes P τ.st k →
      (τ.st k).func = g → (τ.st k).m.pc = x.1 →
      (∃ i, k ≤ i ∧ i ≤ n ∧ x.2 = y.2 ∧ τ.st i = movePc (τ.st k) y.1 ∧ ¬ InRes P τ.st i ∧
        (∀ m, k0 ≤ m → m < i → OnGoto P (τ.st m)) ∧ ∀ m, k ≤ m → m < i → τ.ev m = []) ∨
      ∀ m, k0 ≤ m → m ≤ n → OnGoto P (τ.st m) := by
  induction a with
  | refl x =>
    intro k _ hk hist out hf hp
    exact .inl ⟨k, Nat.le_refl k, hk, rfl, by rw [← hp]; rfl, out, hist, fun m h1 h2 => by omega⟩
  | goto ca hx hr np ok' nc rest ih =>
    intro k hk0 hk hist out hf hp
    subst hx
    have hgo : OnGoto P (τ.st k) := by
      unfold OnGoto
      rw [hf]
      exact ⟨T.code, ca, _, hp, hr, np, ok'⟩
    have hist' : ∀ m, k0 ≤ m → m < k + 1 → OnGoto P (τ.st m) := by
      intro m h1 h2
      rcases Nat.lt_or_ge m k with h | h
      · exact hist m h1 h
      · obtain rfl : m = k := by omega
        exact hgo
    rcases Nat.lt_or_ge k n with hlt | hge
    · obtain ⟨he, e1, hsp⟩ := absorbed_silent h0 hz thunk T (hin.le hlt) out
        (nu k hk0 hlt fun m h1 h2 => hist' m h1 (by omega)) hf hp hr np ok'
      have out' := not_inRes_succ out (goto_noCallee T hf hp hr)
      rcases ih (k + 1) (by omega) hlt hist' out' (by rw [e1]; exact hf) (by rw [e1]; rfl) with
        ⟨i, h1, h2, h3, h4, h5, h6, h7⟩ | h
      · refine .inl ⟨i, by omega, h2, hsp.symm.trans h3, by rw [h4, e1]; rfl, h5, h6, ?_⟩
        intro m a b
        rcases Nat.lt_or_ge k m with h | h
        · exact h7 m h b
        · obtain rfl : m = k := by omega
          exact he
      · exact .inr h
    · obtain rfl : k = n := by omega
      exact .inr fun m h1 h2 => hist' m h1 (by omega)

end Run

/-- **What BRANCH-HOP asks of the boundary `k` a branch's macro step to `k'` starts at** (named premises). -/
structure BranchRun (P : WProg World) (st : Nat → MachEv.State World) (k k' : Nat) : Prop where
  /-- Not among a resolver's ops, returned (MACRO-FACTS) or raised (RAISE-RESOLVER). -/
  res : ¬ InRes P st k
  /-- Not inside a cold stub. -/
  stub : ¬ InStub P st k
  /-- The absorbed ops from `k` on end at no boundary. -/
  nb : ∀ j, k < j → j ≤ k' → (∀ m, k ≤ m → m < j → OnGoto P (st m)) → ¬ B P st j

/-- **BRANCH-HOP**: at a `Branch` step the machine's macro step only moves the pc, to the arm it took. -/
theorem branchHop_of {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k k')
    {pin : EntryPin} {ci : Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (chk : opt_verify.seg.check_segment arC (P.X g).segs.val[ci.val] = ok true)
    {a : SymStep} (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {cd th el : U32}
    (hk : a.kind = .Branch cd th el) {taken : Bool}
    (arm : ∀ c cond l, (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Jcc cond l →
      (τ.st k).m.condition cond = some taken)
    (next : y'.2.2.1.step = if taken then th else el) :
    BranchHop (P.X g) (P.W g) pin ci (τ.st k) (τ.st k') y y' := by
  obtain ⟨hf, _, c, d, hfn, I, hc, hpos, hctx, hsp, hen, hun⟩ := ht
  have hf0 : (τ.st k).func = g := hf.trans F.func
  -- the step is the `Branch` of a `Jcc` call
  obtain ⟨c0, hc0, o, lk⟩ := I.get _ _ ha
  rw [hc] at hc0
  cases hc0
  obtain ⟨cond, l, b, t0, e0, hop, lo, hb, bk⟩ := branch_call o hk
  obtain ⟨hst, hend⟩ := branch_then c hop lo hb bk
  have ok' := I.ok _ _ hc
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none :=
    (stub_at_congr ok'.pb.2 l).symm.trans hst
  have nT : ¬ TailRes (P.W g) c := by
    rintro ⟨-, _, _, _, _, -, h, -⟩
    rw [hop] at h
    cases h
  have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry := by
    rcases hpos with ⟨h, -⟩ | h | h
    · exact h
    · exact absurd h.1 nT
    · obtain ⟨⟨-, -, b1, hb1, hk1⟩, -⟩ := h
      rw [hb] at hb1
      cases hb1
      rw [bk] at hk1
      cases hk1
  have hun0 : BeamcProofs.RouteB.E2.Unent ((P.X g).prog.saved (P.X g).arch (P.X g).func) (τ.st k) d.val := by
    rcases hun with h | h | h
    · exact h
    · rw [hop] at h
      exact h.elim
    · exact absurd h.1 nT
  -- the run comes to the `Jcc`
  obtain ⟨i, hki, hik, hd, hsi, hri, hgo⟩ : ∃ i, k ≤ i ∧ i ≤ k' ∧ d = c.sp ∧
      τ.st i = movePc (τ.st k) c.pos.val ∧ ¬ InRes P τ.st i ∧ ∀ m, k ≤ m → m < i → OnGoto P (τ.st m) := by
    rcases run_absorbed h0 hz thunk T (k0 := k) hin (fun i h1 h2 hist hu =>
      R.nb (i + 1) (by omega) h2 (fun m a b => hist m a (by omega))
        (.inr (.inr (.inr (.inl ⟨i, Nat.lt_succ_self i, hu, fun m h1 h2 => by omega⟩)))))
      ha0 k (Nat.le_refl k) (Nat.le_of_lt hlt) (fun m h1 h2 => by omega) R.res hf0 rfl with
      ⟨i, h1, h2, h3, h4, h5, h6, -⟩ | h
    · exact ⟨i, h1, h2, h3, h4, h5, h6⟩
    · exact absurd hB (R.nb k' hlt (Nat.le_refl k') fun m a b => h m a (Nat.le_of_lt b))
  subst hd
  have hik' : i < k' := by
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact h
    · rw [h] at hgo
      exact absurd hB (R.nb k' hlt (Nat.le_refl k') hgo)
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf0
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hfni : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.Jcc cond l) := by
    rw [call_opAt c hfni hpi, hop]
  have hcd : (τ.st i).m.condition cond = some taken := by
    rw [hsi]
    exact arm c cond l hc hop
  -- just after it is the next boundary
  have hB1 : B P τ.st (i + 1) := by
    refine b_of_produced ?_ ?_ ?_
    · unfold Produced
      rw [hfi]
      exact ⟨hg, ci, hs, _, c, I.lt hc, hc, hpi.symm, fun l' h => by rw [hop] at h; cases h⟩
    · rintro ⟨i0, sb, hi0, hat, nobk⟩
      rcases Nat.lt_or_ge i0 k with h | h
      · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
      rcases Nat.lt_or_ge i0 i with h' | h'
      · exact onGoto_noStub (hgo i0 h h') sb hat
      obtain rfl : i0 = i := by omega
      obtain ⟨cd', l', hop', hsb⟩ := hat
      have e := hopi.symm.trans hop'
      cases e
      rw [hfi, hst0] at hsb
      cases Result.ok_injective hsb
    · rintro ⟨j, h1, h2, rs, -⟩
      exact not_inRes_succ hri (by simp [MachEv.AbiTable.calleeAt, hopi]) ⟨j, h1, h2, rs.1⟩
  obtain rfl : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hB1 (nB _ (by omega) h)
    · omega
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
      exact ⟨c', h1, h2, e2.2 arms.2.1 c' h1, arms.2.2⟩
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
    exact h.congr rfl rfl rfl rfl rfl
  · rw [hσ]
  rcases af with ⟨ht1, hcc⟩ | ⟨e, he, hab⟩
  · -- the cut edge the call itself pushed
    subst hcc ht1
    obtain ⟨a', ha'⟩ : ∃ a', (P.X g).segs.val[ci.val].steps.val[y'.2.2.1.step.val]? = some a' :=
      ⟨_, List.getElem?_eq_getElem (I.lt hc')⟩
    obtain ⟨c1, h1, o', -⟩ := I.get _ _ ha'
    rw [hc'] at h1
    cases h1
    have hk' : a'.kind = .End := by
      cases o' with
      | stepped hr _ _ _ =>
        exfalso
        rcases call_shape c hop with ⟨-, n, -⟩ | ⟨hr', -⟩
        · exact n _ _ hr
        · rw [hr'] at hr
          cases hr
      | inCall lo' hb' same _ =>
        have s := same.1
        rw [hend _ _ hgt hb'] at s
        exact kind_of_skel s (fun _ _ _ h => by cases h)
    have ed := EdgeAtPc.edgeAt_taken F hs I ha' hk' hc' hop (σt := τ.st (i + 1)) (by rw [hσ]; exact hf0) hstep hopi hcd
      hst0
    rw [hσ] at ed ⊢
    exact ⟨hf, hs, c, c.sp, hfn, I, hc', .inr (.inr ed), hctx, hsp, hen, .inl hun0⟩
  · have ri : c'.pB.ri = c.pB.ri := BeamcProofs.CertCheck.SegprodLand.riConst_of_inv I _ _ _ _ hc hc'
    simp only [Call.armExit, hop, Option.some.injEq] at he
    rw [← he, ← hq] at hab
    rw [hσ]
    exact ⟨hf, hs, c', c.sp, hfn, I, hc', .inl ⟨hab, hent'⟩, by rw [ri]; exact hctx, by rw [ri]; exact hsp, hen,
      .inl hun0⟩

/-- **`BranchPrem.hop`**: BRANCH-HOP at a `Branch` event of an accepted path. `arm`: the choice the walk took is the
machine's (`CutChecked.armTaken_of`'s premise). -/
theorem branchHop_event {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k k')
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
    (arm : ∀ stp cd th el c cond l ch, (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
      stp.kind = .Branch cd th el → (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Jcc cond l →
      choices.val[y.2.2.1.choice.val]? = some ch → (τ.st k).m.condition cond = some (decide (ch.val = 0))) :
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
  exact branchHop_of h0 hz thunk hg F T hlt hin hB nB R hs ht chk hstp hk
    (fun c cond' l hc hop => arm stp cond th el c cond' l ch hstp hk hc hop hch) hcur

end BeamcProofs.RouteB.Checker.BranchHopOf
