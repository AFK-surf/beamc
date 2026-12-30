import BeamcProofs.Sim.MachEv

/-!
# The runtime-entry table changes no row (`rt-row-family` R1)

`abiTable` reads its rows from the table (`rowOf ∘ entryOf`). This file keeps the hand-written
table it replaced (`abiTableRowV0`, main `ee7ed785` plus #1603's GcAlloc row, #1631's MakeFun /
ApplyFun rows, R2b-b's `GrowStack` `mayExit := false`, R2b-c's `BifCmp` row, Front C #1704's send and
receive rows, and the write-buffer PR's `liveX` of
`ApplyMfaPacked` / `ApplyFun` and `bufWrites` of `ApplyFun`, `XEXTRA-GUARD-SCOPE`, and their x
writes `xWritesX0`, `OSBODY-XREG-WRITES`) and shows the rows agree except for `Send`.
Resumable sends can now end the caller before publishing.
-/

namespace BeamcProofs.Sim.MachEv

/-- The rows as they were written before the table. -/
def abiTableRowV0 (arch : Arch) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Callee → AbiRow
  | .rt .Yield => osBodyRow true true [] (fun _ => 0) .yield
  | .rt .GcAlloc => osBodyRow true true [] (fun _ => 0) .gcAlloc
  | .rt .Raise => osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) .raise
  | .thunk .bifDirect =>
    osBodyRow true true [.excClass, .excReason, .excTrace] (fun _ => 0) .bifDirect
  | .thunk .applyMfaPacked =>
    osBodyRow true true [.excClass, .excReason, .excTrace]
      (fun m => ((unpack (arch.arg m 1)).map (·.2.2)).getD 0) (.applyMfa (.packed unpack) exportOf)
      xWritesX0
  | .grow =>
    { regsKept := arch.growKeeps, collects := false,
      ctxWrites := fun f => decide (f = .stackLimit ∨ f = .savedSp),
      writtenSlots := fun _ => [], liveX := fun _ => 0, mayExit := false, mayExhaust := true,
      resumes := .next, sem := .grow }
  | .rt .MakeFun => osBodyRow true true [] (fun _ => 0) .makeFun
  | .rt .ApplyFun =>
    { osBodyRow true true [.excClass, .excReason, .excTrace] (fun m => (arch.arg m 2).toNat)
        (.applyFun exportOf) with bufWrites := fun _ => true }
  -- #1773 (R-RT-ApplyMfa): a new row, not a refactor: `CallRt ApplyMfa` had no row before.
  | .rt .ApplyMfa =>
    { osBodyRow true true [.excClass, .excReason, .excTrace] (fun m => (arch.arg m 3).toNat)
        (.applyMfa .terms exportOf) with bufWrites := fun _ => true }
  | .rt .BifCmp =>
    { osBodyRow false false [] (fun _ => 0) .termCmp with regsKept := [arch.heapReg, arch.redsReg] }
  -- R-RT-BifAdd/Sub/Mul: new rows.
  | .rt .BifAdd =>
    osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) (.arith .add)
  | .rt .BifSub =>
    osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) (.arith .sub)
  | .rt .BifMul =>
    osBodyRow true false [.excClass, .excReason, .excTrace] (fun _ => 0) (.arith .mul)
  -- Front C #1704's send and receive rows (F2), written by hand before they moved onto the table.
  | .rt .Send => osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) .send
  | .rt .RecvPeek => osBodyRow false true [] (fun _ => 0) .recvPeek
  | .thunk .recvNext => { osBodyRow false false [] (fun _ => 0) .recvNext with mayExhaust := false }
  | .rt .RecvRemove =>
    { osBodyRow false false [] (fun _ => 0) .recvRemove with mayExhaust := false }
  | .rt .RecvWait => { osBodyRow true true [] (fun _ => 0) .recvWait with resumes := .poll }
  -- R-RT-GetException / R-RT-ReRaise: a new row.
  | .rt .Prim => osBodyRow true true [.excClass, .excReason, .excTrace] (fun _ => 0) .prim
  | _ => unmodeledRow

/-- The old and current tables agree away from `Send`. -/
theorem abiTable_row_v0 {W : Type} (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) (h : c ≠ .rt .Send) :
    (abiTable (W := W) arch thunkOf unpack exportOf).row c = abiTableRowV0 arch unpack exportOf c := by
  rcases c with sym | k | _
  · cases sym <;> first | rfl | exact (h rfl).elim
  · cases k <;> rfl
  · show rowOf arch unpack exportOf (entryOf .grow) = _
    simp only [rowOf, entryOf, abiTableRowV0, AbiRow.mk.injEq, true_and, and_true]
    funext f
    simp [List.mem_cons, or_comm]

end BeamcProofs.Sim.MachEv
