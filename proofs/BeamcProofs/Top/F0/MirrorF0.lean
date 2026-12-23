/-
# R10 (ii): the mirror accepts the F0 run's functions

The strict check's context `Fx` of each of the three functions of `stF0.mach` (`f/0`,
`module_info/0`, `module_info/1`), written out: the ops, frame and label table of the selected
function, the first row of each block, and one certificate row per SSA instruction and terminator
(the boundary op, the rank, the locations). The Lean mirror of `check_func_cert` accepts each
(`checkFunc_A` / `_B` / `_C`).

The extracted `check_program_strict` is not evaluated: its loops are `Aeneas.Std.loop`, a
`partial_fixpoint` the kernel cannot run. The mirror is not `decide`d either (`movesEnd` is
well-founded recursion, and `CertCheck` elaborates some `decide`s with `Classical.propDecidable`):
each row is evaluated by `simp` (`ck`).
-/
import BeamcProofs.Sim.F0.WitnessStF0
import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcProofs.Top.MachSimNarrow

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.MirrorF0

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (stF0)
open BeamcProofs.Sim.F0.WitnessStF0 (fnA fnB fnC opsA opsB opsC mfs blkA0 blkA1 blkB0 blkB1 blkC0
  blkC1 argsC)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

set_option maxRecDepth 100000

/-! ## The check contexts -/

/-- A certificate row: boundary op `op`, rank `rk`, the locations `loc`, nothing across, no return
point. -/
def rc (op rk : Nat) (loc : List LocE := []) : RowC := ⟨op, NONE, loc, [], rk⟩

/-- The StackMap rows of function `g`, as `FLoc`s (`absFx`'s reading). -/
def spsR (g : Nat) : List (List FLoc) :=
  ((mfs[g]?).map (fun mf => mf.safepoints.val.map
    (fun s => s.roots.val.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs)))).getD []

def fxR (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction) (ops : List beamc_core.mach.MachOp)
    (frame : Nat) (rows : List RowC) (labels : List Nat) : Fx where
  arch := Arch.x86
  f := f
  ops := ops
  frame := frame
  save := 0
  labels := labels
  blockRow := [0, 2]
  rows := rows
  safepoints := spsR g

/-- `f/0`: `42`, no frame. -/
def fxA : Fx := fxR 0 fnA opsA 0 [rc 0 10, rc 0 9, rc 0 8, rc 0 7 [⟨1#u32, .imm 687⟩]] []

/-- `module_info/0`: the reductions check, then the tail call `erlang:get_module_info(f0)`. -/
def fxB : Fx := fxR 1 fnB opsB 8 [rc 1 10, rc 4 9, rc 4 8, rc 4 7 [⟨1#u32, .imm 1995⟩]]
  [NONE, NONE, 17, NONE, NONE, 13, 3]

/-- `module_info/1`: the reductions check, then the tail call `erlang:get_module_info(f0, X)`. -/
def fxC : Fx := fxR 2 fnC opsC 8 [rc 2 10 [⟨0#u32, .at (.reg 0)⟩], rc 5 9 [⟨0#u32, .at (.reg 0)⟩],
  rc 5 8 [⟨1#u32, .at (.reg 0)⟩], rc 5 7 [⟨1#u32, .at (.reg 0)⟩, ⟨3#u32, .imm 1995⟩]]
  [NONE, NONE, 21, NONE, NONE, 15, 4]

/-! ## The SSA functions, read off -/

section
open BeamcCore.Opt
theorem vA : fnA.blocks.val = [blkA0, blkA1] := rfl
theorem vB : fnB.blocks.val = [blkB0, blkB1] := rfl
theorem vC : fnC.blocks.val = [blkC0, blkC1] := rfl
theorem tA : fnA.val_types.val = [.Term, .Term] := rfl
theorem tB : fnB.val_types.val = [.Term, .Term] := rfl
theorem tC : fnC.val_types.val = [.Term, .Term, .Term, .Term] := rfl
theorem pA0 : blkA0.params.val = [] := rfl
theorem pA1 : blkA1.params.val = [] := rfl
theorem pB0 : blkB0.params.val = [] := rfl
theorem pB1 : blkB1.params.val = [] := rfl
theorem pC0 : blkC0.params.val = [0#u32] := rfl
theorem pC1 : blkC1.params.val = [1#u32] := rfl
theorem iA0 : blkA0.instrs.val = [.RedsCheck 1#u32] := rfl
theorem iA1 : blkA1.instrs.val = [.ConstSmall 1#u32 42#i64] := rfl
theorem iB0 : blkB0.instrs.val = [.RedsCheck 1#u32] := rfl
theorem iB1 : blkB1.instrs.val = [.ConstAtom 1#u32 31#u32] := rfl
theorem iC0 : blkC0.instrs.val = [.RedsCheck 1#u32] := rfl
theorem iC1 : blkC1.instrs.val = [.ConstAtom 3#u32 31#u32] := rfl
theorem jA0 : blkA0.term = .Jump 1#u32 (alloc.vec.Vec.new _) := rfl
theorem jB0 : blkB0.term = .Jump 1#u32 (alloc.vec.Vec.new _) := rfl
theorem jC0 : blkC0.term = .Jump 1#u32 argsC := rfl
theorem aC : argsC.val = [0#u32] := rfl
end

theorem fa1 {p : Nat → Prop} : (∀ x ≤ 1, p x) ↔ p 0 ∧ p 1 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h x hx => by
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    exacts [h.1, h.2]⟩

theorem fa0 {p : Nat → Prop} : (∀ x ≤ 0, p x) ↔ p 0 :=
  ⟨fun h => h 0 (by omega), fun h x hx => by rcases (by omega : x = 0) with rfl; exact h⟩

/-- Evaluate a piece of the mirror on `fxA` / `fxB` / `fxC`. -/
local macro "ck" : tactic => `(tactic| simp (config := {decide := true}) [Fx.row, Fx.opAtR,
  Fx.rank, Fx.loc, Fx.tyIs, Fx.msrc, Fx.movesOk, Fx.exitOps, Fx.raFrame, Fx.callCert, Fx.rtAlign,
  Fx.rootsAfter, Fx.tailOf, NONE, findLoc, opt, isMove, movesEnd, seg, xOffB, slotInB, srcOkB,
  pinnedB, addrOkB, moveOkB, movesOkB, exitOpsB, CertCheck.labelPos, edgeOpsB, returnRow,
  raiseRetOk, raiseRow, constDst, constTyped, isLine, silentLocOk, silentRow, indexOf, nodupB,
  argTyped, jumpLocOk, jumpM, jumpRow, callSafeB, rootsInFrameB, movesLocsB, isLabelAt, isYieldAt,
  labelAtIs, jmpToAt, redsColdLoc, redsCold, redsRow, isF0Builtin, packedMfa, applyMfaPackedId,
  tailMfaArg, tailMfaCold, isTailJmpRet, tailMfaRow, tailBifRow, isBifDirectCall, bifDirectId,
  tyOf, entryCharged, isBoxed, tailDirectTyped,
  tailDirectArg, isTailJmpFunc, tailDirectRow, entryLocOk, entryFrom, entryBody, probeOk,
  stackGuard, entryCert, locOkB, rowLocOk, rowShape, flowInstrOk, flowEdgeOk, allLocated,
  usesTermOk, checkRow, isBranch, fxA, fxB, fxC, fxR, rc, opsA, opsB, opsC, vA, vB, vC, tA, tB, tC, pA0, pA1,
  pB0, pB1, pC0, pC1, iA0, iA1, iB0, iB1, iC0, iC1, jA0, jB0, jC0, aC, WitnessStF0.blkA1,
  WitnessStF0.blkB1, WitnessStF0.blkC1, spsR, movesSrc, Src.ofVLoc, back, fa0, fa1,
  BeamcProofs.SsaSym.TyIs, ImmFor, decide_eq_true_eq, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
  encodeAtom, encodeSmall, IsFixnum, fixMin, fixMax])

/-! ## The rows -/

theorem entryA : entryCert fxA = true := by ck
theorem entryB : entryCert fxB = true := by ck
theorem entryC : entryCert fxC = true := by ck
theorem rootsA : rootsInFrameB fxA = true := by ck
theorem rootsB : rootsInFrameB fxB = true := by ck
theorem rootsC : rootsInFrameB fxC = true := by ck

theorem rowA0 : checkRow fxA stF0.mach.atom_table.val (fnsOf stF0) 0 0 0 = true := by ck
theorem rowA1 : checkRow fxA stF0.mach.atom_table.val (fnsOf stF0) 0 1 1 = true := by ck
theorem rowA2 : checkRow fxA stF0.mach.atom_table.val (fnsOf stF0) 1 0 2 = true := by ck
theorem rowA3 : checkRow fxA stF0.mach.atom_table.val (fnsOf stF0) 1 1 3 = true := by ck
theorem rowB0 : checkRow fxB stF0.mach.atom_table.val (fnsOf stF0) 0 0 0 = true := by ck
theorem rowB1 : checkRow fxB stF0.mach.atom_table.val (fnsOf stF0) 0 1 1 = true := by ck
theorem rowB2 : checkRow fxB stF0.mach.atom_table.val (fnsOf stF0) 1 0 2 = true := by ck
theorem rowB3 : checkRow fxB stF0.mach.atom_table.val (fnsOf stF0) 1 1 3 = true := by ck
set_option maxHeartbeats 2000000 in
theorem rowC0 : checkRow fxC stF0.mach.atom_table.val (fnsOf stF0) 0 0 0 = true := by ck
theorem rowC1 : checkRow fxC stF0.mach.atom_table.val (fnsOf stF0) 0 1 1 = true := by ck
theorem rowC2 : checkRow fxC stF0.mach.atom_table.val (fnsOf stF0) 1 0 2 = true := by ck
theorem rowC3 : checkRow fxC stF0.mach.atom_table.val (fnsOf stF0) 1 1 3 = true := by ck

/-! ## The functions -/

theorem range2 : List.range 2 = [0, 1] := rfl

/-- The driver over a two-block function with one instruction per block. -/
theorem checkFunc_of {fx : Fx} {atoms : List String} {fns : List BeamcCore.Opt.ssa.SsaFunction}
    {b0 b1 : BeamcCore.Opt.ssa.SsaBlock} {i0 i1 : BeamcCore.Opt.ssa.SsaInstr}
    (hb : fx.f.blocks.val = [b0, b1]) (h0 : b0.instrs.val = [i0]) (h1 : b1.instrs.val = [i1])
    (hbr : fx.blockRow = [0, 2]) (hrows : fx.rows.length = blockPc fx.f 0 2)
    (hf1 : decide (fx.frame = 0 ∨ (fx.frame + fx.arch.raPush) % 16 = 0) = true)
    (hf2 : decide (fx.frame = 0 ∨ (fx.save ≤ fx.frame ∧ fx.frame < 2 ^ 31)) = true)
    (he : entryCert fx = true) (hr : rootsInFrameB fx = true)
    (r0 : checkRow fx atoms fns 0 0 0 = true) (r1 : checkRow fx atoms fns 0 1 1 = true)
    (r2 : checkRow fx atoms fns 1 0 2 = true) (r3 : checkRow fx atoms fns 1 1 3 = true) :
    checkFunc fx atoms fns = true := by
  simp only [checkFunc, checkBlock, hb, h0, h1, hbr, List.length_cons, List.length_nil,
    Nat.reduceAdd, range2, List.all_cons, List.all_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Nat.add_zero, Nat.zero_add, r0, r1, r2, r3, he, hr,
    hrows, hf1, hf2, Bool.and_true, Bool.true_and]
  simp

theorem checkFunc_A : checkFunc fxA stF0.mach.atom_table.val (fnsOf stF0) = true :=
  checkFunc_of vA iA0 iA1 rfl (by decide) (by decide) (by decide) entryA rootsA rowA0 rowA1 rowA2 rowA3

theorem checkFunc_B : checkFunc fxB stF0.mach.atom_table.val (fnsOf stF0) = true :=
  checkFunc_of vB iB0 iB1 rfl (by decide) (by decide) (by decide) entryB rootsB
    rowB0 rowB1 rowB2 rowB3

theorem checkFunc_C : checkFunc fxC stF0.mach.atom_table.val (fnsOf stF0) = true :=
  checkFunc_of vC iC0 iC1 rfl (by decide) (by decide) (by decide) entryC rootsC
    rowC0 rowC1 rowC2 rowC3

end BeamcProofs.Top.F0.MirrorF0
