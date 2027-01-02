import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.RouteB.Checker.OpenTgtOf
import BeamcProofs.Sim.F0.Moves

/-!
# `TgtPc` at the restart after an `ApplyMfa` resolver's call (OPEN-SIDE, SEGPROD, P4)

`OpenTgtOf` with the packed resolver, whose macro step covers more than the resolver's row:

* **not a tail call** (`tgtPc_resolver`): `CallFunc` on the resolver, `CmpRI cret, 0`, `Jcc Eq`, `CallInd cret`. The
  walk's half: a producer's call at any of the last three pushes no step, so the next step's call is reached from the
  op after the `CallInd` (`absorb_resolver`). The machine's: none of the states up to there is a boundary
  (`notB_inside`), and the `CallInd` to `beamc_xret` returns to the op after it (`E2.xret_tail`);
* **a tail call** (`tgtPc_tailResolver`): the walk stays in the call, at its `Float`, the machine at the `FrameExit`.

That the resolver returned (`Resolved`) is a premise: a raise ends the walk's step otherwise (RAISE-RESOLVER).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.ResolverTgt

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-- **Every row of the concrete table resumes at the next op**, but the receive wait's, which may poll again. -/
theorem abiTable_next {W : Type} (arch : MachEv.Arch) (thunkOf : Nat → Option MachEv.ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (exportOf : Nat → Nat → Nat → Option (BitVec 64))
    (c : MachEv.Callee) :
    ((MachEv.abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes = .next ∨
      (c = .rt .RecvWait ∧ ((MachEv.abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes = .poll) := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩

/-- **No row restarts the process**. -/
theorem abiTable_noRestart {W : Type} (arch : MachEv.Arch) (thunkOf : Nat → Option MachEv.ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (exportOf : Nat → Nat → Nat → Option (BitVec 64))
    (c : MachEv.Callee) : ((MachEv.abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes ≠ .restart := by
  rcases abiTable_next (W := W) arch thunkOf unpack exportOf c with h | ⟨-, h⟩ <;> (rw [h]; simp)

/-! ## The producer over a resolver's ops -/

section Producer
variable {p p0 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String}

/-- A read at a known op. -/
theorem index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact vidx_get v i hl

/-- `pos - k` at a known position. -/
theorem sub_of {pos q k : Usize} (h : pos.val = q.val + k.val) : pos - k = ok q := by
  have e := UScalar.sub_equiv pos k
  split at e
  · rename_i z hz
    rw [Result.match.isOk.mp hz]
    exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  · omega
  · exact e.elim

set_option maxHeartbeats 2000000 in
/-- A resolver's failure check goes to the propagation block. -/
theorem resolver_prop {pos : Usize} (h : mach_verify.segprod.resolver_call_at p mf pos = ok true) {l : U32}
    (hj : mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l)) : mach_verify.segprod.prop_block p mf l = ok true := by
  unfold mach_verify.segprod.resolver_call_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, cmp⟩, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jcc, hjcc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨call, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp : p1 = p := by
    cases mo with
    | CmpRI a imm =>
      dsimp only at hcmp
      obtain ⟨_, -, hcmp⟩ := (bind_eq_ok _ _ _).mp hcmp
      exact (congrArg Prod.fst (Result.ok_injective hcmp)).symm
    | _ =>
      dsimp only at hcmp
      exact (congrArg Prod.fst (Result.ok_injective hcmp)).symm
  have hc : jcc = true := by
    clear hcmp hjcc hcall hmo hmo1 hmo2 hi hi2 hi3
    revert h
    cases cmp <;> cases jcc <;> cases call <;> simp
  subst hp hc
  have e2 := op_at hi3 hmo1
  have e3 : mo1 = .Jcc .Eq l := Option.some.inj (e2.symm.trans hj)
  subst e3
  exact hjcc

set_option maxHeartbeats 2000000 in
/-- A tail call's resolver's failure check goes to the propagation block. -/
theorem tail_prop {pos : Usize} (h : mach_verify.segprod.tail_mfa_at p mf pos = ok true) {l : U32}
    (hj : mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l)) : mach_verify.segprod.prop_block p mf l = ok true := by
  unfold mach_verify.segprod.tail_mfa_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbt : b = true := by
    clear ha hb hc hd hmo hmo1 hmo2 hmo3 hi hi2 hi3 hi4
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  subst hbt
  have e2 := op_at hi3 hmo1
  have e3 : mo1 = .Jcc .Eq l := Option.some.inj (e2.symm.trans hj)
  subst e3
  exact hb

/-- **The check after a resolver is its call's** (`p_prop`, `k = 0`). -/
theorem p_prop_resolver {pos q : Usize} (hq : pos.val = q.val + 2) {l : U32} {op : beamc_core.mach.MachOp}
    (ho : BeamcProofs.RouteB.E2.ResOp op) (hat : mf.ops.val[q.val]? = some op)
    (hb : mach_verify.segprod.prop_block p mf l = ok true) :
    mach_verify.segprod.p_prop p mf pos 0#u64 l = ok true := by
  have hs : pos - 2#usize = ok q := sub_of (by simpa using hq)
  have hc : mach_verify.segprod.call_exc_value p mf q 0#u64 = ok true := ResolverOp.exc_resolver hat ho
  unfold mach_verify.segprod.p_prop
  rw [if_neg (by scalar_tac), hs]
  simp [hc, hb]

/-- The label table at a known entry. -/
theorem label_at_of {l : U32} {x tp : Usize} (h : p.label_pos.val[l.val]? = some x)
    (ht : mach_verify.segprod.label_at p l = ok tp) : tp = x := by
  unfold mach_verify.segprod.label_at at ht
  obtain ⟨i, hi, ht⟩ := (bind_eq_ok _ _ _).mp ht
  have hiv : i.val = l.val := by
    rw [← Result.ok_injective hi]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  dsimp only at ht
  rw [if_pos (show i < alloc.vec.Vec.len p.label_pos by
    have : (alloc.vec.Vec.len p.label_pos).val = p.label_pos.val.length := by simp
    show i.val < (alloc.vec.Vec.len p.label_pos).val
    omega)] at ht
  obtain ⟨i2, hi2, ht⟩ := (bind_eq_ok _ _ _).mp ht
  have hiv2 : i2.val = l.val := by
    rw [← Result.ok_injective hi2]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have := BeamcProofs.RouteB.E2.vidx_some ht
  rw [hiv2, h] at this
  exact (Option.some.inj this).symm

/-- **A call that pushes no step**: it goes on (to `n`, if it goes on at all), its producer's steps as they were. -/
structure NoStep (c : Call mf sigs atoms) (n : Nat) : Prop where
  r : ∀ kind ws, c.r ≠ .Ok (.Step kind ws)
  np : c.pA.steps.val.length = c.pB.steps.val.length
  goto : ∀ q, c.r = .Ok (.Goto q) → q.val = n

private theorem resolver_handler_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf pos = ok true) :
    ∃ l n1, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.CallInd p.ri.cret n1) ∧
      (∀ sb, mach_verify.segprod.stub_at p mf l ≠ ok (some sb)) := by
  obtain ⟨o1, l, -, -, -, o2, -, -, -⟩ := resolver_handler_call_spec h
  have hnostub : ∀ sb, mach_verify.segprod.stub_at p mf l ≠ ok (some sb) := fun sb hs => by
    have hlt := (List.getElem?_eq_some_iff.mp o2).1
    let p' := { p with resolver_pos := pos }
    have hres' : mach_verify.segprod.resolver_handler_call_at p' mf p'.resolver_pos = ok true :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr (p := p') (p' := p) ⟨rfl, rfl, rfl, rfl⟩ h
    have hs' : mach_verify.segprod.stub_at p' mf l = ok (some sb) := by
      rw [BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (p := p) (p' := p') ⟨rfl, rfl, rfl, rfl⟩]
      exact hs
    exact BeamcProofs.CertCheck.SegprodTrace.noStub_of_resolver_handler_call hres'
      (pos := UScalar.ofNatCore (pos.val + 2) (by have := mf.ops.property; scalar_tac)) (by simp) (by simp [p']) o2 hs'
  unfold mach_verify.segprod.resolver_handler_call_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hlen : i ≥ alloc.vec.Vec.len mf.ops
  · rw [if_pos hlen] at h; cases Result.ok_injective h
  rw [if_neg hlen] at h
  have hiv : i.val = pos.val + 6 := by
    have a := UScalar.add_equiv pos 6#usize
    rw [hi] at a; simp at a; omega
  have hlt5 : pos.val + 6 < mf.ops.val.length := by
    have := Nat.lt_of_not_ge hlen
    simpa [alloc.vec.Vec.len] using hiv ▸ this
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, cmp0⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hri1 : p1.ri = p.ri := by
    cases op1 <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hp1
    all_goals try exact hp1.1 ▸ rfl
    · obtain ⟨_, -, hp1⟩ := (bind_eq_ok _ _ _).mp hp1
      have e := Prod.mk.inj (Result.ok_injective hp1)
      exact e.1 ▸ rfl
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op3, hop3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p2, call_ok⟩, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi4v : i4.val = pos.val + 3 := by
    have a := UScalar.add_equiv pos 3#usize
    rw [hi4] at a; simp at a; omega
  have hget3 : mf.ops.val[pos.val + 3]? = some op3 := by
    rw [← hi4v]
    exact BeamcProofs.RouteB.E2.vidx_some hop3
  have hcall_true : call_ok = true := by
    cases call_ok
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    · rfl
  subst hcall_true
  cases op3 with
  | CallInd reg n1 =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at hp2
    have hreg : reg = p.ri.cret := by
      have := hp2.2
      rw [hri1] at this
      exact of_decide_eq_true this
    subst hreg
    exact ⟨l, n1, o1, o2, hget3, hnostub⟩
  | _ => simp at hp2

private theorem res_ops_any {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize}
    (hres : mach_verify.segprod.resolver_call_at p mf pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at p mf pos = ok true) :
    ∃ l n1, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.CallInd p.ri.cret n1) ∧
      (∀ sb, mach_verify.segprod.stub_at p mf l ≠ ok (some sb)) := by
  rcases hres with h | h
  · obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops h
    exact ⟨l, n1, o1, o2, o3, fun sb hs => by cases noStub_of_prop (resolver_prop h o2) hs⟩
  · exact resolver_handler_ops h

variable {pos : Usize} {op : beamc_core.mach.MachOp} (ho : BeamcProofs.RouteB.E2.ResOp op)
  (hat : mf.ops.val[pos.val]? = some op)
  (hres : mach_verify.segprod.resolver_call_at p0 mf pos = ok true ∨
    mach_verify.segprod.resolver_handler_call_at p0 mf pos = ok true)
include ho hat hres

set_option maxHeartbeats 2000000 in
/-- A call at a resolver's `CmpRI` pushes no step. -/
theorem noStep_cmp (c : Call mf sigs atoms) (k : CallOk p0 c) (hp : c.pos.val = pos.val + 1) :
    NoStep c (pos.val + 2) := by
  obtain ⟨l, n1, o1, -, -, -⟩ := res_ops_any hres
  have hop : c.op = .CmpRI p0.ri.cret 0#i32 := by
    have h := c.atOp
    rw [hp, o1] at h
    exact (Option.some.inj h).symm
  have hresB : mach_verify.segprod.resolver_call_at c.pB mf pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at c.pB mf pos = ok true :=
    hres.imp (resolver_call_at_congr ⟨k.pb.2.ri.symm, k.pb.2.labelPos.symm, k.pb.2.isCut.symm, k.pb.2.frame.symm⟩)
      (resolver_handler_call_at_congr ⟨k.pb.2.ri.symm, k.pb.2.labelPos.symm, k.pb.2.isCut.symm, k.pb.2.frame.symm⟩)
  have hs : c.pos - 1#usize = ok pos := sub_of (by simpa using hp)
  have hap : mach_verify.segprod.after_packed_resolver mf c.pos = ok true := by
    unfold mach_verify.segprod.after_packed_resolver
    rw [if_neg (by scalar_tac), hs]
    simp only [bind_ok]
    rw [index_of hat]
    rcases ho with ⟨f, n, hf, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [*]
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  rw [hap] at h
  simp only [bind_ok, ↓reduceIte] at h
  rw [hs] at h
  simp only [bind_ok] at h
  have hgoto : (do
      let i1 ← c.pos + 1#usize
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Goto i1), c.pB, c.arB,
        c.sp, c.onPath, c.first, c.prev, c.sub)) =
    ok (c.r, c.pA, c.arA, c.sp', c.onPath', c.first', c.prev', c.sub') := by
    rcases hresB with hrC | hrH
    · rw [hrC] at h
      simpa only [bind_ok, ite_eq_left] using h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1
      · rw [ite_eq_right Bool.false_ne_true] at h
        rw [hrH] at h
        simpa only [bind_ok, ite_eq_left] using h
      · rw [ite_eq_left rfl] at h
        exact h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp hgoto
  have hqv := BeamcProofs.Ssa.add1_ok _ _ hq
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, -⟩ := e
  refine ⟨fun _ _ h => ?_, by rw [← e2], fun q' h => ?_⟩
  · rw [← e1] at h
    cases h
  · rw [← e1] at h
    cases h
    omega

omit hres in
/-- A call at a resolver's `Jcc` is folded: it pushes no step (handler variant derives `c.pB.resolver_pos = pos` from `k.hr`). -/
theorem noStep_jcc_handler (hresH : mach_verify.segprod.resolver_handler_call_at p0 mf pos = ok true)
    (c : Call mf sigs atoms) (k : CallOk p0 c) (hp : c.pos.val = pos.val + 2) :
    NoStep c (pos.val + 3) := by
  obtain ⟨l, n1, o1, o2, -, -⟩ := resolver_handler_ops hresH
  have hop : c.op = .Jcc .Eq l := by
    have h := c.atOp
    rw [hp, o2] at h
    exact (Option.some.inj h).symm
  have hresB : mach_verify.segprod.resolver_handler_call_at c.pB mf pos = ok true :=
    resolver_handler_call_at_congr
      ⟨k.pb.2.ri.symm, k.pb.2.labelPos.symm, k.pb.2.isCut.symm, k.pb.2.frame.symm⟩ hresH
  have hrpos : c.pB.resolver_pos = pos := by
    apply UScalar.eq_of_val_eq
    have hrc : BeamcProofs.CertCheck.SegprodTrace.ResCall op := ho
    exact k.hr.2 l pos p0.ri.cret 0#i32 op (by rw [hp]; exact o2) hp o1 hrc hat hresB
  have e := c.eq
  rw [hop] at e
  unfold mach_verify.segprod.one_op at e
  dsimp only at e
  obtain ⟨b, hb, e⟩ := (bind_eq_ok _ _ _).mp e
  cases b with
  | true =>
    exfalso
    -- `arith_check` requires `ops[pos+1]` to be `CmpRI _ imm` with `imm` casting to `TERM_THE_NON_VALUE`,
    -- contradicting `o1 : CmpRI cret 0#i32`.
    obtain ⟨_, _, _, _, -, -, _, _, imm, -, -, -, hcmp, ⟨i1, h1, h2⟩, -⟩ :=
      arith_check_window hb (List.getElem?_eq_some_iff.mp (by rw [hp]; exact o2)).1
    rw [show c.pos.val - 1 = pos.val + 1 by omega, o1] at hcmp
    have himm : imm = 0#i32 := by cases hcmp; rfl
    subst himm
    simp [abi.TERM_THE_NON_VALUE] at h1 h2
    have h1' := Result.ok_injective h1
    subst h1'
    have h2' := Result.ok_injective h2
    exact absurd (congrArg UScalar.val h2') (by decide)
  | false =>
    rw [if_neg Bool.false_ne_true] at e
    have hge : c.pos ≥ 2#usize := by scalar_tac
    rw [if_pos hge] at e
    obtain ⟨i, hi, e⟩ := (bind_eq_ok _ _ _).mp e
    have hipos : i = pos := by
      apply UScalar.eq_of_val_eq
      have a := UScalar.sub_equiv c.pos 2#usize
      rw [hi] at a; simp at a; omega
    rw [hipos] at e
    rw [if_pos hrpos] at e
    obtain ⟨b1, hb1, e⟩ := (bind_eq_ok _ _ _).mp e
    rw [hresB] at hb1
    have hb1t : b1 = true := (Result.ok_injective hb1).symm
    rw [hb1t, if_pos rfl] at e
    obtain ⟨i1, hi1, e⟩ := (bind_eq_ok _ _ _).mp e
    have eq := Result.ok_injective e
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e1, e2, -⟩ := eq
    refine ⟨fun _ _ h => ?_, by rw [← e2], fun q h => ?_⟩
    · rw [← e1] at h; cases h
    · rw [← e1] at h; cases h
      have a := UScalar.add_equiv c.pos 1#usize
      rw [hi1] at a; simp at a; omega

omit hres in
/-- A call at a resolver's `Jcc` is folded: it pushes no step. -/
theorem noStep_jcc (hresC : mach_verify.segprod.resolver_call_at p0 mf pos = ok true)
    (c : Call mf sigs atoms) (k : CallOk p0 c) (hp : c.pos.val = pos.val + 2) :
    NoStep c (pos.val + 3) := by
  obtain ⟨l, n1, o1, o2, -⟩ := resolver_ops hresC
  have hop : c.op = .Jcc .Eq l := by
    have h := c.atOp
    rw [hp, o2] at h
    exact (Option.some.inj h).symm
  have hb : mach_verify.segprod.prop_block c.pB mf l = ok true := by
    rw [propBlock_congr k.pb.2]
    exact resolver_prop hresC o2
  have e := c.eq
  rw [hop] at e
  rcases one_op_jcc_split e with ⟨hpA, -, -, -, -, -, -, -, hr⟩ | ⟨hpA, -, -, -, -, -, -, -, -, -, ⟨i1, hi1, hr⟩⟩ | ⟨hj, -, -⟩
  · refine ⟨past_check_noStep hr, by rw [hpA], fun g h => ?_⟩
    rcases past_check_cases hr with ⟨-, g', h', hg⟩ | ⟨-, h'⟩ <;> rw [h] at h' <;> cases h'
    omega
  · refine ⟨(fun _ _ h => by rw [hr] at h; cases h), by rw [hpA], fun g h => ?_⟩
    rw [hr] at h; cases h
    have := BeamcProofs.Ssa.add1_ok _ _ hi1
    omega
  obtain ⟨o, hst⟩ : ∃ o, mach_verify.segprod.stub_at c.pB mf l = ok o := by
    have h := hj
    unfold mach_verify.segprod.jcc at h
    obtain ⟨o, h1, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨o, h1⟩
  obtain rfl := noStub_of_prop hb hst
  obtain ⟨tp, htp⟩ : ∃ tp, mach_verify.segprod.label_at c.pB l = ok tp := by
    have h := hj
    unfold mach_verify.segprod.jcc at h
    obtain ⟨o, ho', h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hst] at ho'
    cases Result.ok_injective ho'
    dsimp only at h
    obtain ⟨tp, htp, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨tp, htp⟩
  obtain ⟨lp, hlp, hne, -⟩ := BeamcProofs.CertCheck.SegprodSound.prop_block_spec hb
  obtain rfl := label_at_of hlp htp
  have hget : mf.ops.val[c.pos.val - 1]? = some (.CmpRI c.pB.ri.cret 0#i32) := by
    rw [show c.pos.val - 1 = pos.val + 1 by omega, o1, k.pb.2.ri]
  obtain ⟨⟨g, hg⟩, hpA⟩ := jcc_fold hj hst htp hne (by omega) hget ⟨_, rfl, by rfl⟩
    (p_prop_resolver hp ho hat hb)
  refine ⟨fun _ _ h => ?_, by rw [hpA], fun q h => ?_⟩
  · rw [hg] at h
    cases h
  · rw [h] at hj
    have := (BeamcProofs.CertCheck.SegprodSound.jcc_goto hj hst).1
    omega

omit ho hat in
/-- A call at a resolver's `CallInd` pushes no step. -/
theorem noStep_ind (c : Call mf sigs atoms) (hp : c.pos.val = pos.val + 3) : NoStep c (pos.val + 4) := by
  obtain ⟨l, n1, -, -, o3, -⟩ := res_ops_any hres
  have hop : c.op = .CallInd p0.ri.cret n1 := by
    have h := c.atOp
    rw [hp, o3] at h
    exact (Option.some.inj h).symm
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, -⟩ := e
  refine ⟨fun _ _ h => ?_, ?_, fun q h => by rw [callInd_goto c h hop]; omega⟩
  · rcases call_ind_cases h1 with ⟨_, hx⟩ | ⟨_, hx⟩ <;>
      (have := congrArg Prod.fst hx
       dsimp only at this
       rw [← e1, this] at h
       cases h)
  · rcases call_ind_cases h1 with ⟨_, hx⟩ | ⟨_, hx⟩ <;>
      (have := congrArg Prod.snd hx
       dsimp only at this
       rw [← e2, this])

omit ho hat hres in
/-- **Over an op at which no call pushes a step** the absorbed run goes on: the next step's call is not there. -/
theorem absorb_past {steps : List SymStep} {arF : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps arF C) {j : Nat} {c' : Call mf sigs atoms} (hc' : C j = some c') {m m' : Nat}
    {d : I64} (no : ∀ c : Call mf sigs atoms, CallOk p0 c → c.pos.val = m → NoStep c m')
    (a : Absorb mf sigs atoms p0 (m, d) c'.entry) :
    Absorb mf sigs atoms p0 (m', d) c'.entry ∧ Stop mf p0 (m', d) c'.entry := by
  generalize hy : c'.entry = y at a
  generalize hx : (m, d) = x at a
  cases a with
  | refl =>
    exfalso
    have hp : c'.pos.val = m := congrArg Prod.fst (hy.trans hx.symm)
    have N := no c' (I.ok _ _ hc') hp
    obtain ⟨c1, h1, o, -⟩ := I.get j _ (List.getElem?_eq_getElem (I.lt hc'))
    rw [hc'] at h1
    cases h1
    cases o with
    | stepped hr _ _ _ => exact N.r _ _ hr
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      have := N.np
      omega
  | @goto c _ _ q hx' hr _ ok' nc rest =>
    have e : c.entry = (m, d) := hx'.trans hx.symm
    have N := no c ok' (congrArg Prod.fst e)
    have hs : c.sp' = d := (goto_offset c hr).trans (congrArg Prod.snd e)
    have stop : Stop mf p0 (q.val, c.sp') _ := ⟨c.landed_goto ok'.pb.1.labOk hr, nc⟩
    rw [N.goto q hr, hs] at rest stop
    exact ⟨rest, stop⟩

/-- **After a resolver's call the walk is at the op after its `CallInd`**: no call pushes a step at its three ops. -/
theorem absorb_resolver {steps : List SymStep} {arF : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps arF C) {j : Nat} {c' : Call mf sigs atoms} (hc' : C j = some c') {d : I64}
    (a : Absorb mf sigs atoms p0 (pos.val + 1, d) c'.entry) :
    Absorb mf sigs atoms p0 (pos.val + 4, d) c'.entry ∧ Stop mf p0 (pos.val + 4, d) c'.entry :=
  absorb_past I hc' (fun c _ h => noStep_ind hres c h)
    (absorb_past I hc' (fun c k h => match hres with
      | .inl hC => noStep_jcc ho hat hC c k h
      | .inr hH => noStep_jcc_handler ho hat hH c k h)
      (absorb_past I hc' (fun c k h => noStep_cmp ho hat hres c k h) a).1).1

end Producer

/-! ## The machine over a resolver's ops -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **An op of a resolver's check**: its `CmpRI`, its `Jcc` (to no cold stub, not taken) or its `CallInd`. -/
def Mid (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ op, opOf P s = some op ∧ ((∃ a v, op = .CmpRI a v) ∨ (∃ r n, op = .CallInd r n) ∨
    ∃ l, op = .Jcc .Eq l ∧ s.m.condition .Eq = some false ∧
      ∀ sb, mach_verify.segprod.stub_at (P.W s.func).p0 (P.W s.func).mf l ≠ ok (some sb))

theorem Mid.quiet {s : MachEv.State World} (h : Mid P s) : P.tbl.calleeAt P.prog s.func s.m.pc = none := by
  obtain ⟨op, hop, h⟩ := h
  unfold opOf at hop
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, -⟩ <;> simp [MachEv.AbiTable.calleeAt, hop]

theorem Mid.noStub {s : MachEv.State World} (h : Mid P s) (sb) : ¬ AtStub P s sb := by
  rintro ⟨cd, l, hop', hst⟩
  obtain ⟨op, hop, h⟩ := h
  rw [hop'] at hop
  cases hop
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -, h2⟩ <;> cases h
  exact h2 sb hst

theorem Mid.noUnwind {s : MachEv.State World} (h : Mid P s) : ¬ UnwindJump P s := by
  obtain ⟨op, hop, h⟩ := h
  rintro (⟨l, hop', -, -, hc⟩ | ⟨l, _, _, hop', -⟩) <;>
    (rw [hop'] at hop
     cases hop
     rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, h2, -⟩ <;> cases h)
  rw [hc] at h2
  cases h2

theorem Mid.noHandler {s : MachEv.State World} (h : Mid P s) : ¬ HandlerJump P s := by
  obtain ⟨op, hop, h⟩ := h
  rintro ⟨_, _, l, _, -, -, -, hop', hc⟩
  rw [hop'] at hop
  cases hop
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, h2, -⟩ <;> cases h
  rw [hc] at h2
  cases h2

theorem Mid.noEnd {s : MachEv.State World} (h : Mid P s) : ¬ AtEnd P s := by
  obtain ⟨op, hop, h⟩ := h
  rintro ⟨op', hop', he⟩
  rw [hop'] at hop
  cases hop
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, -⟩ <;> simp [EndOp] at he

theorem Mid.noCut {g : Nat} (CL : CutLabels P g) {s : MachEv.State World} (h : Mid P s) (hf : s.func = g)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (hp : s.m.pc ≠ 0) : ¬ AtCut P s := by
  subst hf
  rintro ⟨-, e, he, hpc⟩
  obtain ⟨l, hl⟩ := (CL e he).1 (by rw [← hpc]; exact hp)
  obtain ⟨op, hop, h⟩ := h
  simp only [opOf, MachEv.Prog.opAt, code, hpc, Option.bind_eq_bind, Option.bind_some, hl] at hop
  cases hop
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ <;> cases h

/-- **No state of a resolver's check is a boundary**: from the boundary `k` over absorbed ops to the resolver at `i`,
which returned, up to `j`, at most its `CallInd` (`wt`: in a tail call, its `Jcc`). -/
theorem notB_inside {st : Nat → MachEv.State World} {k i j : Nat} (R : BranchRun P st k) (hki : k ≤ i) (hij : i < j)
    (hj : j < i + 4) (out : ¬ InRes P st i) (pass : ∀ m, k ≤ m → m < i → Passed P st m) (rs : Resolved P st i)
    (wt : AtTailResolver P (st i) → j < i + 3) {op : beamc_core.mach.MachOp} (hop : opOf P (st i) = some op)
    (ho : BeamcProofs.RouteB.E2.ResOp op)
    (mid : ∀ m, i < m → m ≤ j → Mid P (st m)) (cut : ¬ AtCut P (st j)) : ¬ B P st j := by
  have stub : ∀ m, i ≤ m → m < j → ∀ sb, ¬ AtStub P (st m) sb := by
    intro m h1 h2 sb
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact (mid m h (by omega)).noStub sb
    · rintro ⟨_, _, h, -⟩
      exact ho.ne_jcc _ _ (Option.some.inj (hop.symm.trans h))
  have unw : ∀ m, i ≤ m → m < j → ¬ UnwindJump P (st m) := by
    intro m h1 h2
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact (mid m h (by omega)).noUnwind
    · rintro (⟨_, h, -⟩ | ⟨_, _, _, h, -⟩)
      · exact ho.ne_jcc _ _ (Option.some.inj (hop.symm.trans h))
      · have e := Option.some.inj (hop.symm.trans h)
        rcases ho with ⟨_, _, -, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'.symm.trans e
  rintro (⟨hc, -⟩ | ⟨i0, sb, hi, hat, -, nobk⟩ | ⟨i0, rs0, hi⟩ | (⟨i0, hi, hu, hall⟩ |
      ⟨i0, hi, hi2, rs0, _nh, z⟩) | ⟨i0, rfl, hi⟩)
  · exact cut hc
  · rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_or_ge i0 i with h' | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    · exact stub i0 h' hi sb hat
  · rcases Nat.lt_trichotomy i0 i with h | rfl | h
    · exact out ⟨i0, h, by omega, rs0.1, fun ⟨_, _, z, _⟩ => rs0.2 z⟩
    · rcases hi with h | ⟨h, t⟩
      · omega
      · have := wt t
        omega
    · obtain ⟨_, hc', -⟩ := rs0.1.1
      cases hc'.symm.trans (mid i0 h (by omega)).quiet
  · rcases Nat.lt_or_ge i0 k with h | h
    · exact R.prop (.inl ⟨i0, h, hu, fun m a b => hall m a (by omega)⟩)
    rcases Nat.lt_or_ge i0 i with h' | h'
    · rcases hu with hu | ⟨c, hc, -⟩
      · exact (pass i0 h h').nu hu
      · rw [(pass i0 h h').call] at hc
        cases hc
    · rcases hu with hu | ⟨c, hc, ne, -⟩
      · exact unw i0 h' hi hu
      · rcases Nat.lt_or_eq_of_le h' with h1 | rfl
        · have q := (mid i0 h1 (by omega)).quiet
          rw [hc] at q
          cases q
        · obtain ⟨_, hc', hr'⟩ := rs.1.1
          cases hc'.symm.trans hc
          exact ne hr'
  · -- the check of a resolver that raised
    rcases Nat.lt_trichotomy i0 i with h | rfl | h
    · exact out ⟨i0, h, by omega, rs0, fun ⟨h3, _⟩ => by omega⟩
    · exact rs.2 z
    · obtain ⟨_, hc', -⟩ := rs0.1
      cases hc'.symm.trans (mid i0 h (by omega)).quiet
  · rcases hi with ⟨-, -, h⟩ | h | h
    · exact h.1 ⟨i, hij, hj, rs, wt⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h' | rfl
      · exact (mid i0 h' (by omega)).noEnd h
      · obtain ⟨op, h1, h2⟩ := h
        rw [hop] at h1
        cases h1
        exact ResolverOp.notEnd ho h2
    · rcases h with h | ⟨i0, heq, hr, hz⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h' | rfl
        · exact (mid i0 h' (by omega)).noHandler h
        · obtain ⟨_, _, l, _, -, -, -, h1, -⟩ := h
          rw [hop] at h1
          cases h1
          cases ho <;> simp_all
      · rcases Nat.lt_or_ge i i0 with hlt | hge
        · obtain ⟨⟨_, hc', -⟩, -⟩ := hr
          cases hc'.symm.trans (mid i0 hlt (by omega)).quiet
        · rcases Nat.eq_or_lt_of_le hge with rfl | hlt'
          · omega
          · rcases Nat.lt_or_ge i0 k with hik | hik
            · exact R.inh ⟨i0, hik, by omega, hr, hz⟩
            · obtain ⟨⟨_, hc', -⟩, -⟩ := hr
              cases hc'.symm.trans (pass i0 hik hlt').call

/-- **The walk stays in a tail call's resolver**: its `Barrier` is the call's own step and the walk goes on at its
`Float`. -/
theorem tail_stays {g : Nat} (T : TableOf P g) {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (hT : TailRes (P.W g) c) :
    (P.W g).C ci y'.2.2.1.step.val = some c ∧ y.2.2.1.step.val = c.pB.steps.val.length ∧
      y'.2.2.1.step.val = c.pB.steps.val.length + 1 := by
  have hr := hT.1
  have I := T.inv ci hs
  -- the event's step is the call's `Barrier`
  obtain ⟨-, -, -, b, hb, h⟩ := tail_steps I S.call (tailCall_of_tailRes hT)
  rw [S.at_] at hb
  cases hb
  have atB : y.2.2.1.step.val = c.pB.steps.val.length := by
    have hp := S.plain
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at hp
      exact hp.elim
    · rw [h] at hp
      exact hp.elim
  -- the walk stays in the call
  have hne : y'.2.2.1.step ≠ opt_verify.seg.NONE := by
    intro e
    have h1 := S.lt
    have h2 := I.cap
    rw [e] at h1
    omega
  have atF : y'.2.2.1.step.val = c.pB.steps.val.length + 1 := by
    have hc0 := S.call
    have ha0 := S.at_
    rw [atB] at hc0 ha0
    rw [S.next]
    exact tail_next I hc0 (tailCall_of_tailRes hT) ha0 (by rw [← S.next]; exact hne)
  obtain ⟨c', hc', hfo, -⟩ := event_follows I ⟨a, S.at_, S.next⟩ hne S.call
  obtain rfl : c = c' := by
    rcases hfo with h | ⟨x, hx, -⟩
    · exact h
    · unfold Call.exit at hx
      rw [hr] at hx
      cases hx
  exact ⟨hc', atB, atF⟩

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) (hP : ProducerOf P)
  {g : Nat} (T : TableOf P g) (Sh : P.Shared) (hg : g < P.nfun)
include h0 hz hP T Sh hg

omit h0 hz in
/-- **From a resolver that returned to its compare**: the row's step. -/
theorem to_cmp {i : Nat} (hin : InLen τ.len (i + 1)) {σ : MachEv.State World} {q : Nat} (hsi : τ.st i = movePc σ q)
    {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some cal) (hcr : CutWhole.ResolverCallee cal)
    (d : I64) :
    BackAtPc (P.X g) σ (τ.st (i + 1)) d (q + 1) := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i hin)
  obtain ⟨e1, e2, -, e4, -⟩ := Sh g hg
  rw [hsi] at hrow
  exact back_row (X := P.X g) (sig := P.tbl.signals) (abi := mabi) (tr := τ.ev i) d
    (by rw [e1, e2, e4]; exact hrow) (hP.next _ hcr)

omit h0 hz Sh hg in
/-- **The compare and the untaken `Jcc`** after a resolver that returned: the pc alone moves, and the flags. -/
theorem over_check {i q : Nat} (hf : (τ.st (i + 1)).func = g) (hp : (τ.st (i + 1)).m.pc = q + 1) {l : U32}
    (o1 : P.prog.opAt g (q + 1) = some (.CmpRI (P.W g).p0.ri.cret 0#i32))
    (o2 : P.prog.opAt g (q + 2) = some (.Jcc .Eq l)) (ne : (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    (InLen τ.len (i + 2) → (τ.st (i + 2)).func = g ∧ (τ.st (i + 2)).m.pc = q + 2 ∧
      (τ.st (i + 2)).m.condition .Eq = some false) ∧
    (InLen τ.len (i + 3) → (τ.st (i + 3)).func = g ∧ (τ.st (i + 3)).m.pc = q + 3 ∧
      (τ.st (i + 3)).m.regs = (τ.st (i + 1)).m.regs ∧ (τ.st (i + 3)).entered = (τ.st (i + 1)).entered) := by
  have first : InLen τ.len (i + 2) → (τ.st (i + 2)).func = g ∧ (τ.st (i + 2)).m.pc = q + 2 ∧
      (τ.st (i + 2)).m.condition .Eq = some false ∧ (τ.st (i + 2)).m.regs = (τ.st (i + 1)).m.regs ∧
      (τ.st (i + 2)).entered = (τ.st (i + 1)).entered := by
    intro hin
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [hf, hp]; exact o1) (τ.step (i + 1) hin)
    refine ⟨by rw [e2]; exact hf, ?_, ?_, by rw [e2]; rfl, by rw [e2]⟩
    · rw [e2]
      simp [MState.adv, MState.setFlags, hp]
    · rw [e2]
      simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
      rw [hP.cret]
      simpa using ne
  refine ⟨fun hin => ⟨(first hin).1, (first hin).2.1, (first hin).2.2.1⟩, fun hin => ?_⟩
  obtain ⟨f2, p2, c2, r2, n2⟩ := first (hin.le (by omega))
  obtain ⟨-, e3⟩ := BeamcProofs.RouteB.E2.step_jccNot (by rw [f2, p2]; exact o2) c2 (τ.step (i + 2) hin)
  refine ⟨by rw [e3]; exact f2, ?_, by rw [e3]; exact r2, by rw [e3]; exact n2⟩
  rw [e3]
  simp [MState.adv, p2]

/-- **What the run does at a resolver's call** from the boundary `k`: over absorbed ops to the resolver at `i`, which
returned, and past its row, its compare and its untaken `Jcc`, none of them just before a boundary. -/
structure AtCheck (P : WProg World) (g : Nat) (st : Nat → MachEv.State World) (k i k' : Nat)
    (d : I64) (q : Nat) : Prop where
  lo : k ≤ i
  hi : i + 3 ≤ k'
  out : ¬ InRes P st i
  pass : ∀ m, k ≤ m → m < i → Passed P st m
  res : Resolved P st i
  op : ∃ op, opOf P (st i) = some op ∧ BeamcProofs.RouteB.E2.ResOp op
  pos : (st i).m.pc = q ∧ (st i).func = g
  back : BackAtPc (P.X g) (st k) (st (i + 1)) d (q + 1)
  mid : ∀ m, i < m → m < i + 3 → Mid P (st m)
  func3 : (st (i + 3)).func = g
  pc3 : (st (i + 3)).m.pc = q + 3
  regs3 : (st (i + 3)).m.regs = (st (i + 1)).m.regs
  entered3 : (st (i + 3)).entered = (st (i + 1)).entered
  /-- The resolver is the call the producer read. -/
  here : st i = movePc (st k) q
  /-- The op before the check's end is its `Jcc`. -/
  jcc : ∀ r imm, opOf P (st (i + 2)) ≠ some (.CmpRI r imm)

/-- **The run at a resolver's call**, one of a tail call or not (`shape`). `ret`: the resolver returned (else
RAISE-RESOLVER). -/
theorem at_check (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked) (CL : CutLabels P g) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (R : BranchRun P τ.st k) (hf : (τ.st k).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (shape : (mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf c.pos = ok true) ∨
      mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf c.pos = ok true) {l : U32}
    (o1 : (P.W g).mf.ops.val[c.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret 0#i32))
    (o2 : (P.W g).mf.ops.val[c.pos.val + 2]? = some (.Jcc .Eq l))
    (noStub : ∀ sb, mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l ≠ ok (some sb))
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    ∃ i, AtCheck P g τ.st k i k' c.sp c.pos.val := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  have opm : ∀ {s : MachEv.State World} {q : Nat}, s.func = g → s.m.pc = q →
      opOf P s = (P.W g).mf.ops.val[q]? := by
    intro s q h1 h2
    show P.prog.opAt _ _ = _
    rw [h1, h2, at_]
  have hopc : (P.W g).mf.ops.val[c.pos.val]? = some c.op := c.atOp
  obtain ⟨i, hki, hik, hsi, out, pass⟩ := to_call h0 hz thunk T CL hlt hin hB R hf a
    (fun _ h => by rcases ho with ⟨_, _, -, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases h.symm.trans e)
    (fun _ h => by rcases ho with ⟨_, _, -, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases h.symm.trans e)
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hopi : opOf P (τ.st i) = some c.op := (opm hfi hpi).trans hopc
  obtain ⟨cal, hcal, hcr⟩ := ResolverOp.callee_of_resOp thunk ho hopi
  have atR : AtResolver P (τ.st i) := ⟨⟨_, hcal, hcr⟩, c.pos, hpi, by rw [hfi]; exact shape⟩
  have ne := ret i hki hik hsi atR
  have rs : Resolved P τ.st i := ⟨atR, ne⟩
  have b1 := to_cmp hP T Sh hg (hin.le hik) hsi hcal hcr c.sp
  have f1 : (τ.st (i + 1)).func = g := b1.func.trans hf
  have p1 := b1.pc
  obtain ⟨s2, s3⟩ := over_check hP T f1 p1 (by rw [at_]; exact o1) (by rw [at_]; exact o2) ne
  have m1 : Mid P (τ.st (i + 1)) := ⟨_, (opm f1 p1).trans o1, .inl ⟨_, _, rfl⟩⟩
  have m2 : InLen τ.len (i + 2) → Mid P (τ.st (i + 2)) := fun h => by
    obtain ⟨f2, p2, c2⟩ := s2 h
    exact ⟨_, (opm f2 p2).trans o2, .inr (.inr ⟨l, rfl, c2, fun sb hs => by
      rw [f2] at hs
      exact noStub sb hs⟩)⟩
  have ntail : ∀ {j}, j < i + 3 → AtTailResolver P (τ.st i) → j < i + 3 := fun h _ => h
  have g1 : i + 1 < k' := by
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k' from hik) with h | h
    · exact h
    · refine absurd (show B P τ.st (i + 1) from h ▸ hB) (notB_inside R hki (Nat.lt_succ_self i) (by omega) out pass rs
        (ntail (by omega)) hopi ho
        (fun m h1 h2 => ?_) (m1.noCut CL f1 T.code (by rw [p1]; omega)))
      obtain rfl : m = i + 1 := by omega
      exact m1
  have in2 : InLen τ.len (i + 2) := hin.le g1
  have g2 : i + 2 < k' := by
    rcases Nat.lt_or_eq_of_le (show i + 2 ≤ k' from g1) with h | h
    · exact h
    · obtain ⟨f2, p2, -⟩ := s2 in2
      refine absurd (h ▸ hB) (notB_inside R hki (by omega) (by omega) out pass rs (ntail (by omega)) hopi ho
        (fun m h1 h2 => ?_) ((m2 in2).noCut CL f2 T.code (by rw [p2]; omega)))
      rcases (show m = i + 1 ∨ m = i + 2 by omega) with rfl | rfl
      · exact m1
      · exact m2 in2
  obtain ⟨f3, p3, r3, n3⟩ := s3 (hin.le g2)
  refine ⟨i, hki, g2, out, pass, rs, ⟨_, hopi, ho⟩, ⟨hpi, hfi⟩, b1, fun m h1 h2 => ?_, f3, p3, r3, n3, hsi,
    fun r im h => ?_⟩
  · rcases (show m = i + 1 ∨ m = i + 2 by omega) with rfl | rfl
    · exact m1
    · exact m2 in2
  · obtain ⟨f2, p2, -⟩ := s2 in2
    cases h.symm.trans ((opm f2 p2).trans o2)

/-- **The macro step at a resolver's call that is no tail call** is the four ops: the resolver, its compare, its untaken
`Jcc` and its `CallInd`. -/
theorem span_resolver (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf c.pos = ok true)
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    ∃ i, AtCheck P g τ.st k i k' c.sp c.pos.val ∧ k' = i + 4 := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨l, n1, o1, o2, o3, hst⟩ := res_ops_any hres
  obtain ⟨i, K⟩ := at_check h0 hz hP T Sh hg thunk CL hlt hin hB R hf a ho (.inl hres) o1 o2 hst ret
  refine ⟨i, K, ?_⟩
  obtain ⟨hki, hi3, out, pass, rs, ⟨op, hopi, ho'⟩, ⟨hpi, hfi⟩, b1, mid, f3, p3, -, -, -, -⟩ := K
  have nt : ¬ AtTailResolver P (τ.st i) := by
    rintro ⟨q, hq, ht⟩
    obtain rfl : c.pos = q := UScalar.eq_of_val_eq (hpi.symm.trans hq)
    rw [hfi] at ht
    obtain ⟨_, _, -, -, h3, -⟩ := tail_ops ht
    rw [o3] at h3
    cases h3
  have m3 : Mid P (τ.st (i + 3)) := by
    refine ⟨.CallInd (P.W g).p0.ri.cret n1, ?_, .inr (.inl ⟨_, _, rfl⟩)⟩
    show P.prog.opAt _ _ = _
    rw [f3, p3, at_, o3]
  have g3 : i + 3 < k' := by
    rcases Nat.lt_or_eq_of_le hi3 with h | h
    · exact h
    · refine absurd (h ▸ hB) (notB_inside R hki (by omega) (by omega) out pass rs (fun t => absurd t nt) hopi ho'
        (fun m h1 h2 => ?_) (m3.noCut CL f3 T.code (by rw [p3]; omega)))
      rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
      · exact mid m h1 h2
      · exact m3
  rcases Nat.lt_or_eq_of_le (show i + 4 ≤ k' from g3) with h | h
  · exact absurd (.inr (.inr (.inl ⟨i, rs, .inl rfl⟩))) (nB (i + 4) (by omega) h)
  · exact h.symm

/-- **The macro step at a resolver's call that is no tail call**, where the resolver answered `beamc_xret` (`xr`), is
the four ops: the machine is back at the op after the `CallInd`. -/
theorem next_resolver (A : BeamcProofs.Sim.F0.ArchOk P.arch) (hrc : P.arch.retReg ≠ P.arch.ctxReg)
    (hrh : P.arch.retReg ∉ P.arch.havoc) {len : Nat} (RO : ResolverOk P τ.st len) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hlen : k' ≤ len) (hin : InLen τ.len k') (hB : B P τ.st k')
    (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf c.pos = ok true)
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0)
    (xr : ∀ i, k' = i + 4 → Resolved P τ.st i → (τ.st i).func = g → (τ.st i).m.pc = c.pos.val →
      (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret) :
    BackAtPc (P.X g) (τ.st k) (τ.st k') c.sp (c.pos.val + 4) := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨l, n1, o1, o2, o3, -⟩ := res_ops_any hres
  obtain ⟨i, K, rfl⟩ := span_resolver h0 hz hP T Sh hg RO.thunk CL hlt hin hB nB R hf a ho hres ret
  have rs := K.res
  have b1 := K.back
  have f1 : (τ.st (i + 1)).func = g := b1.func.trans hf
  have p1 := b1.pc
  have hx := xr i rfl rs K.pos.2 K.pos.1
  have hxne : P.prog.xret ≠ 0 := by
    rw [← hx]
    exact rs.2
  obtain ⟨-, -, -, p4, f4, -, n4, -, -, -, -, -, sp4, keep, -⟩ := BeamcProofs.RouteB.E2.xret_tail
    (c := (P.W g).p0.ri.cret) (l := l) (n := n1)
    (by rw [f1, p1, at_]; exact o1) (by rw [f1, p1, at_]; exact o2) (by rw [f1, p1, at_]; exact o3)
    (by rw [hP.cret]; exact hx) hxne RO.noEntry hrh A.ret_sp (τ.step (i + 1) (hin.le (by omega)))
    (τ.step (i + 2) (hin.le (by omega))) (τ.step (i + 3) hin)
  obtain ⟨e1, -⟩ := Sh g hg
  have hra : P.arch.raReg ≠ some P.arch.ctxReg := by
    intro h
    rcases A.ra with ⟨h1, -⟩ | ⟨r, _, h1, -, -, -, -, -, h2, -⟩
    · rw [h1] at h
      cases h
    · rw [h1] at h
      exact h2 (Option.some.inj h)
  refine b1.trans ⟨f4, ?_, by rw [e1]; exact sp4, ?_, fun e => n4.trans e, fun _ e => .inl (n4.trans e)⟩
  · rw [p4, p1]
  · rw [e1]
    exact keep _ A.havoc_keep.2.1 A.sp_ctx.symm hra hrc.symm

omit h0 hz hP Sh hg in
/-- **`TgtPc` at the restart after a resolver's call that is no tail call**, once the machine is back at the op after its
`CallInd` (`back`), from the resolver itself or from the export it found. -/
theorem tgtPc_resolver_of {σt σt' : MachEv.State World} {pin : EntryPin} {ci : Usize} {y y' : WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci σt y) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (sf : SegFwd (P.X g).segs.val[ci.val]) (spR : c.pB.ri.sp.val = (P.X g).arch.spReg)
    (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg) (ho : BeamcProofs.RouteB.E2.ResOp c.op) {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step (.Barrier op imm args roots) ws))
    (back : ∀ d, Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (σt.m.pc, d) c.entry →
      BackAtPc (P.X g) σt σt' c.sp (c.pos.val + 4)) : TgtPc (P.X g) (P.W g) pin ci σt' y' := by
  have I := T.inv ci hs
  have ok' := I.ok _ _ S.call
  have e := c.eq
  rw [hr] at e
  obtain ⟨hpA, hsp, hrA⟩ := AbsorbedOf.barrier_of_resOp ho e
  have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf c.pos = ok true :=
    hrA.imp (resolver_call_at_congr (ok'.pb.2.trans (one_op_ext c.eq).rest))
      (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext c.eq).rest))
  obtain ⟨c', hc', ne, hfo, first⟩ := S.follows sf I (lastOf_of S I (.inl (by rw [hpA])))
  refine tgtPc_back ht S.call hc' spR ctxR (ResolverOp.notEnd ho) (fun t => ?_) ⟨fun t => ?_, fun t => ?_⟩ (fun _ => first)
    fun d ab => ?_
  · have h := t.1
    rw [hr] at h
    cases h
  · have h := t.1
    rw [hr] at h
    cases h
  · have h := t.1
    rw [hr] at h
    cases h
  · obtain ⟨x, hx, a', -⟩ := hfo.resolve_left fun h => ne h.symm
    unfold Call.exit at hx
    rw [hr] at hx
    cases hx
    obtain rfl : c.sp = d := absorb_offset ab
    rw [hsp] at a'
    exact ⟨c.pos.val + 4, back _ ab, absorb_resolver ho c.atOp hres I hc' a'⟩

/-- **`TgtPc` at the restart after a resolver's call that is no tail call**, where the resolver answered `beamc_xret`
(`CallTgt.pc` at its `B_CALL_BIF`, or at its `B_CALL_APPLY` when it ran a builtin). -/
theorem tgtPc_resolver (A : BeamcProofs.Sim.F0.ArchOk P.arch) (hrc : P.arch.retReg ≠ P.arch.ctxReg)
    (hrh : P.arch.retReg ∉ P.arch.havoc) {len : Nat} (RO : ResolverOk P τ.st len) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hlen : k' ≤ len) (hin : InLen τ.len k') (hB : B P τ.st k')
    (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op) {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step (.Barrier op imm args roots) ws))
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0)
    (xr : ∀ i, k' = i + 4 → Resolved P τ.st i → (τ.st i).func = g → (τ.st i).m.pc = c.pos.val →
      (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret) : TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' := by
  have hf : (τ.st k).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  have I := T.inv ci hs
  have ok' := I.ok _ _ S.call
  have e := c.eq
  rw [hr] at e
  obtain ⟨-, -, hrA⟩ := AbsorbedOf.barrier_of_resOp ho e
  have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf c.pos = ok true :=
    hrA.imp (resolver_call_at_congr (ok'.pb.2.trans (one_op_ext c.eq).rest))
      (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext c.eq).rest))
  exact tgtPc_resolver_of T hs ht S sf spR ctxR ho hr fun d ab => next_resolver h0 hz hP T Sh hg A hrc hrh RO CL hlt
    hlen hin hB nB R hf ab ho hres ret xr

/-- **The macro step at a tail call's resolver** is the three ops up to its `FrameExit`. -/
theorem span_tail (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (htl : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf c.pos = ok true)
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    ∃ i, AtCheck P g τ.st k i k' c.sp c.pos.val ∧ k' = i + 3 := by
  obtain ⟨l, n1, o1, o2, -⟩ := tail_ops htl
  obtain ⟨i, K⟩ := at_check h0 hz hP T Sh hg thunk CL hlt hin hB R hf a ho (.inr htl) o1 o2
    (fun sb hs => by cases noStub_of_prop (tail_prop htl o2) hs) ret
  refine ⟨i, K, ?_⟩
  rcases Nat.lt_or_eq_of_le K.hi with h | h
  · have hki := K.lo
    refine absurd (.inr (.inr (.inl ⟨i, K.res, .inr ⟨rfl, c.pos, K.pos.1, ?_⟩⟩))) (nB (i + 3) (by omega) h)
    rw [K.pos.2]
    exact htl
  · exact h.symm

/-- **The macro step at a tail call's resolver** ends at the `FrameExit`. -/
theorem next_tailResolver (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (htl : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf c.pos = ok true)
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    BackAtPc (P.X g) (τ.st k) (τ.st k') c.sp (c.pos.val + 3) := by
  obtain ⟨i, K, rfl⟩ := span_tail h0 hz hP T Sh hg thunk CL hlt hin hB nB R hf a ho htl ret
  have f1 : (τ.st (i + 1)).func = g := K.back.func.trans hf
  exact K.back.trans ⟨K.func3.trans f1.symm, K.pc3, by rw [K.regs3], by rw [K.regs3],
    fun e => K.entered3.trans e, fun _ e => .inl (K.entered3.trans e)⟩

/-- **`TgtPc` at the restart after a tail call's resolver** (`CallTgt.pc` at its `B_CALL_BIF`): the walk goes on at the
call's `Float` (`SegprodTrace.tail_next`). -/
theorem tgtPc_tailResolver (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked) (CL : CutLabels P g) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j)
    (R : BranchRun P τ.st k) {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    (hT : TailRes (P.W g) c)
    (ret : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0) : TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' := by
  have hf : (τ.st k).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  have I := T.inv ci hs
  have ok' := I.ok _ _ S.call
  have ho := hT.2.1
  obtain ⟨hc', atB, atF⟩ := tail_stays T hs S hT
  have htl0 : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf c.pos = ok true :=
    (MacroPred.tail_mfa_at_congr ok'.pb.2 _ _).symm.trans (tailRes_mfa hT)
  obtain ⟨d, ab⟩ : ∃ d, Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry := by
    obtain ⟨-, _, c0, d, -, -, hc0, ha, -⟩ := id ht
    rw [S.call] at hc0
    cases hc0
    rcases ha with ⟨h, -⟩ | h | h
    · exact ⟨d, h⟩
    · exfalso
      rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    · exfalso
      rcases h.1 with ⟨-, ⟨_, _, h1⟩, -⟩ | ⟨-, ⟨_, _, h1⟩, -⟩ <;> exact ho.ne_jcc _ _ h1
  exact tgtPc_tailBarrier ht S.call hT spR ctxR atB hc' atF
    (next_tailResolver h0 hz hP T Sh hg thunk CL hlt hin hB nB R hf ab ho htl0 ret)

end Run

end BeamcProofs.RouteB.Checker.ResolverTgt
