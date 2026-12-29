import BeamcProofs.CertCheck.StructFacts
import BeamcProofs.CertCheck.SegprodLinkWalk

/-!
# The producer's frame is the function's (CALL-PROP-CHECK, P4)

`produce` takes the size of the first `FrameEnter` as the frame (`produce_loop2`). With check 61 accepted
(`frame_depth_ok`) every `FrameEnter` has the function's `frame_size`, and at a `FrameExit` (or a `CallFunc` or
`CallInd`) the frame is up, so there is one: `frame_of_exit` / `frame_of_call`, what
`PropAtBlock.propBlock_of_propAt` and `CheckFollows.check_of_follows` ask of the frame. An accepted propagation
block has that `FrameExit` (`PropAtBlock.exit_of_propAt`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.FrameScan

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind sidx_ok vidx_ok add1_ok)

/-- Some op of `v` is a `FrameEnter`. -/
def Enters (v : List beamc_core.mach.MachOp) : Prop := ∃ (j : Nat) (f : U32), v[j]? = some (.FrameEnter f)

/-! ## The producer's scan -/

/-- **`produce_loop2`** finds a `FrameEnter`'s size, if there is one. -/
theorem frameScan {v : alloc.vec.Vec beamc_core.mach.MachOp} {fr : Option U32}
    (h : mach_verify.segprod.produce_loop2 v none 0#usize = ok fr) (he : Enters v.val) :
    ∃ f, fr = some f ∧ ∃ j : Nat, v.val[j]? = some (.FrameEnter f) := by
  obtain ⟨j0, f0, h0⟩ := he
  unfold mach_verify.segprod.produce_loop2 at h
  refine loop_ind _ (fun x => v.val.length - x.2.val)
    (fun x => (∃ f, x.1 = some f ∧ ∃ j : Nat, v.val[j]? = some (.FrameEnter f)) ∨ (x.1 = none ∧ x.2.val ≤ j0))
    (fun y => ∃ f, y = some f ∧ ∃ j : Nat, v.val[j]? = some (.FrameEnter f)) ?_ (none, 0#usize) fr
    (.inr ⟨rfl, by simp⟩) h
  have hj0 := (List.getElem?_eq_some_iff.mp h0).1
  rintro ⟨o, k⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.produce_loop2.body at hy
    dsimp only at hy
    rcases hI with hI | ⟨rfl, hk⟩
    · split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · have e := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at e
          exact e ▸ hI
      · have e := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e
        exact e ▸ hI
    · have hlt : k < alloc.vec.Vec.len v := by
        have : k.val < v.val.length := by omega
        simpa [alloc.vec.Vec.len] using this
      simp only [hlt, if_true, core.option.Option.is_none] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
  · intro x' hx
    unfold mach_verify.segprod.produce_loop2.body at hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : k.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
      split at hx
      · obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨o1, ho1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have ek := add1_ok _ _ hk1
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        dsimp only
        have hop : v.val[k.val]? = some mo := by
          obtain ⟨h1, e1⟩ := vidx_ok _ _ _ hmo
          rw [List.getElem?_eq_getElem h1, e1]
        refine ⟨?_, by omega⟩
        cases mo
        case FrameEnter f => exact .inl ⟨f, (Result.ok_injective ho1).symm, k.val, hop⟩
        all_goals
          have e1 := Result.ok_injective ho1
          subst e1
          rcases hI with hI | ⟨hn, hk⟩
          · exact .inl hI
          · refine .inr ⟨hn, ?_⟩
            rcases Nat.lt_or_eq_of_le hk with hk | hk
            · omega
            · rw [hk, h0] at hop
              cases hop
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-- What `produce_loop2` finds is a `FrameEnter`'s size. -/
theorem frameScan_some {v : alloc.vec.Vec beamc_core.mach.MachOp} {fr : Option U32}
    (h : mach_verify.segprod.produce_loop2 v none 0#usize = ok fr) :
    fr = none ∨ ∃ f, fr = some f ∧ ∃ j : Nat, v.val[j]? = some (.FrameEnter f) := by
  by_cases he : Enters v.val
  · exact .inr (frameScan h he)
  · refine .inl ?_
    unfold mach_verify.segprod.produce_loop2 at h
    refine loop_ind _ (fun x => v.val.length - x.2.val) (fun x => x.1 = none) (fun y => y = none) ?_
      (none, 0#usize) fr rfl h
    rintro ⟨o, k⟩ hI
    dsimp only at hI ⊢
    subst hI
    constructor
    · intro y hy
      unfold mach_verify.segprod.produce_loop2.body at hy
      dsimp only at hy
      split at hy
      · simp only [core.option.Option.is_none, if_true] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · have e := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e
        exact e.symm
    · intro x' hx
      unfold mach_verify.segprod.produce_loop2.body at hx
      dsimp only at hx
      split at hx
      · rename_i hlt
        have hlt' : k.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
        simp only [core.option.Option.is_none, if_true] at hx
        obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨o1, ho1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have ek := add1_ok _ _ hk1
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hop : v.val[k.val]? = some mo := by
          obtain ⟨h1, e1⟩ := vidx_ok _ _ _ hmo
          rw [List.getElem?_eq_getElem h1, e1]
        refine ⟨?_, by dsimp only; omega⟩
        cases mo
        case FrameEnter f => exact absurd ⟨k.val, f, hop⟩ he
        all_goals exact (Result.ok_injective ho1).symm
      · cases Result.ok_injective hx

/-! ## Check 61's scan -/

/-- `first_frame_enter`: `NONE`, or there is a `FrameEnter`. -/
theorem firstEnter_loop {ops : Slice beamc_core.mach.MachOp} (n : Nat) : ∀ (k : Usize) (q r : U32),
    ops.val.length - k.val = n → (q = BeamcCore.MachVerify.mach_verify.cert.NONE ∨ Enters ops.val) →
    BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop ops k q = ok r →
    r = BeamcCore.MachVerify.mach_verify.cert.NONE ∨ Enters ops.val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k q r hn hq h
    rw [BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : k.val < ops.val.length := by simpa [Slice.len] using hlt
      obtain ⟨q1, hq1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
      have ek := add1_ok _ _ hk1
      refine ih _ (by omega) k1 q1 r rfl ?_ h
      split at hq1
      · obtain ⟨mo, hmo, hq1⟩ := (bind_eq_ok _ _ _).mp hq1
        obtain ⟨b, hb, hq1⟩ := (bind_eq_ok _ _ _).mp hq1
        have hop : ops.val[k.val]? = some mo := by
          obtain ⟨h1, e1⟩ := sidx_ok _ _ _ hmo
          rw [List.getElem?_eq_getElem h1, e1]
        cases mo
        case FrameEnter f => exact .inr ⟨k.val, f, hop⟩
        all_goals
          have e1 := Result.ok_injective hb
          subst e1
          rw [if_neg (by decide)] at hq1
          exact Result.ok_injective hq1 ▸ hq
      · exact Result.ok_injective hq1 ▸ hq
    · exact Result.ok_injective h ▸ hq

/-! ## At an exit -/

/-- The calls the frame is up at. -/
def UpOp (op : beamc_core.mach.MachOp) : Prop := (∃ f n, op = .CallFunc f n) ∨ ∃ r n, op = .CallInd r n

open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge in
/-- **At a `FrameExit` the frame is up**, so some op enters it. -/
theorem StructAcc_exit {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {x : BeamcCore.MachVerify.mach_verify.cert.Fx}
    (h : BeamcProofs.CertCheck.StructFacts.StructAcc target mf x) {k : Nat} {f : U32}
    (hk : mf.ops.val[k]? = some (.FrameExit f)) : Enters mf.ops.val := by
  obtain ⟨q, kc, hq, -, hd⟩ := frame_depth_ok_ok' (arch := archOfTarget target) h.depth
  have hops : (absFx x (archOfTarget target)).ops = mf.ops.val := by rw [absFx_ops, h.hmf]
  have hup : depthB (absFx x (archOfTarget target)) q.val kc.val k = true :=
    (frameDepth_exit hd (by rw [hops]; exact hk)).2.1
  have hqn : q.val ≠ NONE := by
    simp only [depthB, Bool.and_eq_true, decide_eq_true_eq] at hup
    exact hup.1.1.1.2
  unfold BeamcCore.MachVerify.mach_verify.cert.first_frame_enter at hq
  rcases firstEnter_loop _ _ _ _ rfl (.inl rfl) hq with e | e
  · refine absurd ?_ hqn
    rw [e]
    unfold BeamcCore.MachVerify.mach_verify.cert.NONE
    first | rfl | decide
  · rw [h.hmf] at e
    first | exact e | simpa using e

open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge in
/-- **At a `CallFunc` or a `CallInd` the frame is up**: the frame is nonzero and some op enters it. -/
theorem StructAcc_call {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {x : BeamcCore.MachVerify.mach_verify.cert.Fx}
    (h : BeamcProofs.CertCheck.StructFacts.StructAcc target mf x) {k : Nat} {op : beamc_core.mach.MachOp}
    (hk : mf.ops.val[k]? = some op) (hu : UpOp op) : mf.frame_size.val ≠ 0 ∧ Enters mf.ops.val := by
  obtain ⟨q, kc, hq, -, hd⟩ := frame_depth_ok_ok' (arch := archOfTarget target) h.depth
  have hops : (absFx x (archOfTarget target)).ops = mf.ops.val := by rw [absFx_ops, h.hmf]
  have ha := frameDepthB_at hd (k := k) (op := op) (by rw [hops]; exact hk)
  have hup : depthB (absFx x (archOfTarget target)) q.val kc.val k = true := by
    rcases hu with ⟨f, n, rfl⟩ | ⟨r, n, rfl⟩ <;>
      (simp only [frameDepthAt, depthHereB, Bool.and_eq_true] at ha
       exact ha.1.1)
  refine ⟨fun e => frame_of_depth hup (h.frame.trans e), ?_⟩
  have hqn : q.val ≠ NONE := by
    simp only [depthB, Bool.and_eq_true, decide_eq_true_eq] at hup
    exact hup.1.1.1.2
  unfold BeamcCore.MachVerify.mach_verify.cert.first_frame_enter at hq
  rcases firstEnter_loop _ _ _ _ rfl (.inl rfl) hq with e | e
  · refine absurd ?_ hqn
    rw [e]
    unfold BeamcCore.MachVerify.mach_verify.cert.NONE
    first | rfl | decide
  · rw [h.hmf] at e
    first | exact e | simpa using e

/-- **The producer's frame is the function's** in a function that has none, or that leaves it somewhere. -/
theorem frame_of_exit {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {fr : Option U32}
    (h : BeamcProofs.CertCheck.StructFacts.StructAcc target mf x)
    (hs : mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok fr)
    (hx : mf.frame_size ≠ 0#u32 → ∃ (k : Nat) (f : U32), mf.ops.val[k]? = some (.FrameExit f)) :
    fr = if mf.frame_size = 0#u32 then none else some mf.frame_size := by
  by_cases h0 : mf.frame_size = 0#u32
  · rw [if_pos h0]
    rcases frameScan_some hs with e | ⟨f, -, j, hj⟩
    · exact e
    · obtain ⟨hnz, -, -, e, -⟩ := h.frameOp (.inl hj)
      exact absurd (by rw [e, h0]; rfl) hnz
  · obtain ⟨k, f, hk⟩ := hx h0
    obtain ⟨f', rfl, j, hj⟩ := frameScan hs (StructAcc_exit h hk)
    rw [if_neg h0, show f' = mf.frame_size from UScalar.eq_of_val_eq (h.frameOp (.inl hj)).2.2.2.1]

/-- **The producer's frame is the function's** in a function with such a call. -/
theorem frame_of_call {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {fr : Option U32}
    (h : BeamcProofs.CertCheck.StructFacts.StructAcc target mf x)
    (hs : mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok fr) {k : Nat} {op : beamc_core.mach.MachOp}
    (hk : mf.ops.val[k]? = some op) (hu : UpOp op) :
    fr = if mf.frame_size = 0#u32 then none else some mf.frame_size := by
  obtain ⟨hnz, he⟩ := StructAcc_call h hk hu
  obtain ⟨f', rfl, j, hj⟩ := frameScan hs he
  have e : f' = mf.frame_size := UScalar.eq_of_val_eq (h.frameOp (.inl hj)).2.2.2.1
  rw [if_neg (fun e0 => hnz (by rw [e0]; rfl)), e]

end BeamcProofs.RouteB.Checker.FrameScan
