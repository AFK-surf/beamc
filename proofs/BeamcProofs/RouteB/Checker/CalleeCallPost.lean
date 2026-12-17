import BeamcProofs.RouteB.Checker.Callee

/-! # CALLEE-REAL-WITNESS `CALLPOST`: the machine side of the call edge (LV)

`CalleeObligations.entry` (`Callee.lean`) asks, of the call edge `s → s₁` out of a call site of a
caller meeting `Pre`, the callee invariant at `s₁`: the pushed frame (return op `s.m.pc + 1`, SP at
the call's SP less the return address), what the callee has kept so far (`SoFar`, seen with the
frame not yet up), and the callee's walk. This file is the machine part: the frame the edge pushes
and the callee entering with its frame down. The register roles it needs are `ArchCall`.
-/

namespace BeamcProofs.RouteB.Checker.CalleeCallPost

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- **The register roles at a call edge**: SP is no C-argument / x-entry scratch register (an
indirect call's x-entry keeps it). -/
structure ArchCall (arch : MachEv.Arch) : Prop where
  spArgs : arch.spReg ∉ arch.cArgs
  spX1 : arch.spReg ≠ arch.xScratch
  spX2 : arch.spReg ≠ arch.xScratch2

/-- **The call edge pushes the caller's frame at the call's SP less the return address and enters
the callee with its frame down.** -/
theorem callEdge_frames (ac : ArchCall arch) {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) :
    s₁.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames ∧ s₁.entered = false := by
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc _ _ _ _ _ hcp =>
    refine ⟨?_, rfl⟩
    simp only [List.cons.injEq, and_true]
    rw [hcp.1]
  | callInd _ _ _ _ _ hcp hxe =>
    refine ⟨?_, rfl⟩
    simp only [List.cons.injEq, and_true]
    rw [hxe.2.2.1 arch.spReg (fun h => ac.spArgs (List.mem_of_mem_take h)) (fun _ => ac.spX1)
      (fun _ => ac.spX2), hcp.1]
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;> simp_all


/-- **A caller level's root lives at the same place seen from the entered-but-not-yet-framed
callee** (`lvlLoc … u 1 i` = `lvlLoc … s 0 i`): the pushed frame's body SP is the caller's SP, and
the younger frames seen from the callee are the caller's (the caller entered, the callee not). -/
theorem lvlLoc_call {s u : State W}
    (hfr : u.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames)
    (sen : s.entered = true) (uen : u.entered = false) (i : Nat) (x : FLoc) :
    lvlLoc arch prog u 1 i x = lvlLoc arch prog s 0 i x := by
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  cases i with
  | zero =>
    simp only [lvlLoc, Nat.zero_add, Nat.add_zero, one_ne_zero, if_false, ↓reduceIte, Nat.sub_self,
      hfr, List.getElem?_cons_zero, Option.map_some, Option.getD_some, hsp]
    cases x with
    | slot off => rfl
    | reg r => simp [frameLoc, youngerFrames, uen, FLoc.at]
  | succ k =>
    simp only [lvlLoc, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.succ_ne_zero, false_and,
      if_false, ↓reduceIte, Nat.add_sub_cancel, hfr, List.getElem?_cons_succ]
    cases x with
    | slot off => rfl
    | reg r =>
      have hy : youngerFrames arch u (k + 1) = youngerFrames arch s k := by
        simp [youngerFrames, hfr, uen, sen, List.take_succ_cons, List.reverse_cons, hsp]
      simp only [frameLoc, hy, Nat.add_zero, Nat.add_sub_cancel]

end BeamcProofs.RouteB.Checker.CalleeCallPost
