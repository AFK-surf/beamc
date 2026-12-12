/-
# The Bridge: the extracted `check_func_cert` accepting implies the mirror accepts

`Sim/F0/CertCheck.lean` mirrors `crates/beamc-core/src/mach_verify/cert.rs` one function at a time
and proves the mirror sound (`checkFunc_sound`, `checkFunc_wf`). This file relates the Aeneas
extraction of `cert.rs` (`BeamcCore.MachVerify`, the `mach-verify` slice) to those mirrors.

**Direction.** Every lemma reads the extracted function's result back: `f args = ok r → r = mirror`
(or `r = true → mirror = true` for a check). The certified gate accepts a function only when
`check_func_cert` returns `ok (Ok ())`, so only the accepting runs matter; a run that fails
(`Result.fail`, an overflow or index panic in the extracted semantics) proves nothing and needs
nothing.

**Representation** (`absFx`, `ArchRel`). The extracted `Fx` holds machine integers and the real
`PhysMachFunction`; the mirror's `Fx` holds naturals and lists:
* `ArchC` ↔ `Arch`: register numbers, `ra = NO_REG` ↔ `raReg = none`, `ra_push`, `lr`, the
  argument and callee-saved register lists (`ArchRel`);
* `VLoc` ↔ `MachRel.VLoc`: `Reg r ↦ .at (.reg r)`, `Slot o ↦ .at (.slot o)`, `Imm w ↦ .imm w`;
* `Src` ↔ `F0.Src` (`srcAbs`);
* a StackMap root ↦ a frame location only when it is a physical register or a stack slot with a
  non-negative number (`rootAbs`): exactly the roots `root_has` can find.

**Split** (V2, 12-12): P2 writes the representation, the leaf functions, the shared loops, the
entry, `check_row` / `check_block` / `check_func_cert` and the `Fits` derivation; L1 writes the
row checks (`silent_row` … `tail_direct_row`) on branch `feat/l1-cert-bridge-rows`, against the
statements here.
-/
import BeamcProofs.Sim.F0.CertCheck
import BeamcCore.MachVerify.Funs

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify

/-- The extraction's names. -/
abbrev RFx := BeamcCore.MachVerify.mach_verify.cert.Fx
abbrev RArch := BeamcCore.MachVerify.mach_verify.cert.ArchC
abbrev RVLoc := BeamcCore.MachVerify.mach_verify.cert.VLoc
abbrev RLoc := BeamcCore.MachVerify.mach_verify.cert.LocEntry
abbrev RRow := BeamcCore.MachVerify.mach_verify.cert.RowCert
abbrev RSrc := BeamcCore.MachVerify.mach_verify.cert.Src


/-! ## Representation -/

/-- `VLoc` (`Slot` is a `u32` offset). -/
def vlocAbs : RVLoc → VLoc
  | .Reg r => .at (.reg r.val)
  | .Slot o => .at (.slot o.val)
  | .Imm w => .imm w.bv

/-- `LocEntry`. -/
def locAbs (e : RLoc) : LocE := ⟨e.id, vlocAbs e.loc⟩

/-- `RowCert`. -/
def rowAbs (r : RRow) : RowC :=
  ⟨r.op_at.val, r.ret_op_at.val, r.loc.val.map locAbs, r.loc_across.val.map locAbs, r.rank.val⟩

/-- `Src`. -/
def srcAbs : RSrc → Src
  | .Reg r => .reg r.val
  | .Slot o => .slot o.bv
  | .Ctxw o => .ctxw o.bv
  | .Imm w => .imm w.bv
  | .None => .none

/-- A StackMap root as a frame location: a physical register or a stack slot, numbered from 0
(`root_has` finds only these). -/
def rootAbs (r : abi.StackMapRoot) : Option FLoc :=
  if 0 ≤ r.reg_or_slot.val then
    match r.loc_kind with
    | .PhysReg => some (.reg r.reg_or_slot.val.toNat)
    | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
    | .SavedCsrMask => none
  else none

/-- `ArchC` against the Lean `Arch`. -/
structure ArchRel (a : RArch) (arch : Arch) : Prop where
  sp : a.sp.val = arch.spReg
  ret : a.ret.val = arch.retReg
  ctx : a.ctx.val = arch.ctxReg
  heap : a.heap.val = arch.heapReg
  ra : (a.ra.val = 255 ∧ arch.raReg = none) ∨ (a.ra.val ≠ 255 ∧ arch.raReg = some a.ra.val)
  raPush : a.ra_push.val = arch.raPush
  lr : a.lr = arch.lr.isSome
  cArgs : a.c_args.val.map (·.val) = arch.cArgs
  csrs : a.csrs.val.map (·.val) = arch.csrs

/-- The mirror's `Fx` of the extraction's, with the Lean `Arch` the `ArchC` stands for. -/
def absFx (x : RFx) (arch : Arch) : Fx where
  arch := arch
  f := x.f
  ops := x.mf.ops.val
  frame := x.frame.val
  save := x.save.val
  labels := x.label_at.val.map (·.val)
  blockRow := x.block_row.val.map (·.val)
  rows := x.cert.rows.val.map rowAbs
  safepoints := x.mf.safepoints.val.map (fun s => s.roots.val.filterMap rootAbs)

/-! ## Leaf functions (P2; statements for L1, proofs follow) -/

variable {x : RFx} {arch : Arch}

theorem slot_in_frame_ok {frame save o : U64} {b : Bool}
    (h : mach_verify.cert.slot_in_frame frame save o = .ok b) :
    b = slotInB frame.val save.val o.val := by
  sorry

theorem slot_in_ok {o : U64} {b : Bool} (h : mach_verify.cert.Fx.slot_in x o = .ok b) :
    b = slotInB x.frame.val x.save.val o.val := by
  sorry

theorem x_off_ok {o : U64} {b : Bool} (h : mach_verify.cert.Fx.x_off x o = .ok b) :
    b = xOffB o.val := by
  sorry

theorem src_ok_ok {s : RSrc} {b : Bool} (h : mach_verify.cert.Fx.src_ok x s = .ok b) :
    b = srcOkB x.frame.val x.save.val (srcAbs s) := by
  sorry

theorem pinned_ok (ar : ArchRel x.a arch) {r : U8} {b : Bool}
    (h : mach_verify.cert.pinned x.a r = .ok b) : b = pinnedB arch r.val := by
  sorry

theorem addr_ok_ok (ar : ArchRel x.a arch) {base : U8} {off : I32} {b : Bool}
    (h : mach_verify.cert.Fx.addr_ok x base off = .ok b) :
    b = addrOkB arch x.frame.val x.save.val base off := by
  sorry

theorem is_move_ok {op : mach.MachOp} {b : Bool} (h : mach_verify.cert.is_move op = .ok b) :
    b = isMove op := by
  sorry

theorem move_ok_ok (ar : ArchRel x.a arch) {op : mach.MachOp} {b : Bool}
    (h : mach_verify.cert.Fx.move_ok x op = .ok b) :
    b = moveOkB arch x.frame.val x.save.val op := by
  sorry

theorem src_of_vloc_ok {l : RVLoc} {s : RSrc} (h : mach_verify.cert.src_of_vloc l = .ok s) :
    srcAbs s = Src.ofVLoc (vlocAbs l) := by
  sorry

theorem label_pos_ok {l : U32} {p : U32} (h : mach_verify.cert.Fx.label_pos x l = .ok p) :
    p.val = labelPos ((absFx x arch).labels) l.val := by
  sorry

theorem label_at_is_ok {l : U32} {k : Usize} {b : Bool}
    (h : mach_verify.cert.Fx.label_at_is x l k = .ok b) :
    b = labelAtIs (absFx x arch).labels l.val k.val := by
  sorry

theorem op_ok {k : Usize} {o : Option mach.MachOp} (h : mach_verify.cert.Fx.op x k = .ok o) :
    o = x.mf.ops.val[k.val]? := by
  sorry

theorem exit_ops_ok {p : Usize} {o : Option Usize} (h : mach_verify.cert.Fx.exit_ops x p = .ok o) :
    o.map (·.val) = (absFx x arch).exitOps p.val := by
  sorry

theorem row_ok {i : Usize} {o : Option RRow} (h : mach_verify.cert.Fx.row x i = .ok o) :
    o.map rowAbs = (absFx x arch).row i.val := by
  sorry

theorem op_at_ok {i : Usize} {k : U32} (h : mach_verify.cert.Fx.op_at x i = .ok k) :
    k.val = (absFx x arch).opAtR i.val := by
  sorry

theorem rank_ok {i : Usize} {k : U32} (h : mach_verify.cert.Fx.rank x i = .ok k) :
    k.val = (absFx x arch).rank i.val := by
  sorry

/-- A row whose ids are strictly ascending (`check_row`'s location check). -/
def Ascending (ls : List RLoc) : Prop :=
  ∀ j (h : j + 1 < ls.length), ls[j].id.val < ls[j + 1].id.val

theorem find_loc_ok {ls : Slice RLoc} {id : U32} {o : Option RVLoc} (asc : Ascending ls.val)
    (h : mach_verify.cert.find_loc ls id = .ok o) :
    o.map vlocAbs = findLoc (ls.val.map locAbs) id := by
  sorry

/-- Every certificate row is ascending (from `check_row` on every row, `checkFunc`). -/
def RowsAscending (x : RFx) : Prop := ∀ r ∈ x.cert.rows.val, Ascending r.loc.val

theorem loc_ok' (asc : RowsAscending x) {i : Usize} {id : U32} {o : Option RVLoc}
    (h : mach_verify.cert.Fx.loc x i id = .ok o) :
    o.map vlocAbs = (absFx x arch).loc i.val id := by
  sorry

theorem ty_is_ok {id : ssa.ValId} {ty : ssa.ValType} {b : Bool}
    (h : mach_verify.cert.Fx.ty_is x id ty = .ok b) : b = (absFx x arch).tyIs id ty := by
  sorry

theorem ty_of_ok {f : ssa.SsaFunction} {id : ssa.ValId} {o : Option ssa.ValType}
    (h : mach_verify.cert.ty_of f id = .ok o) : o = tyOf f id := by
  sorry

theorem loc_ok_ok (ar : ArchRel x.a arch) {l : RVLoc} {b : Bool}
    (h : mach_verify.cert.loc_ok x l = .ok b) : b = locOkB (absFx x arch) (vlocAbs l) := by
  sorry

theorem call_cert_ok (ar : ArchRel x.a arch) {k : Usize} {align : U32} {b : Bool}
    (h : mach_verify.cert.call_cert x k align = .ok b) :
    b = (absFx x arch).callCert k.val align.val := by
  sorry

theorem rt_align_ok (ar : ArchRel x.a arch) {n : U32} (h : mach_verify.cert.rt_align x.a = .ok n) :
    n.val = (absFx x arch).rtAlign := by
  sorry

theorem const_dst_ok {ins : ssa.SsaInstr} {o : Option ssa.ValId}
    (h : mach_verify.cert.const_dst ins = .ok o) : o = constDst ins := by
  sorry

theorem index_of_ok {vs : Slice ssa.ValId} {v : U32} {n : U32}
    (small : vs.val.length < 4294967295) (h : mach_verify.cert.index_of vs v = .ok n) :
    opt n.val = indexOf vs.val v := by
  sorry

theorem contains_val_ok {vs : Slice ssa.ValId} {v : U32} {b : Bool}
    (h : mach_verify.cert.contains_val vs v = .ok b) :
    b = vs.val.any (fun q => decide (q.val = v.val)) := by
  sorry

theorem nodup_ok {vs : Slice ssa.ValId} {b : Bool} (h : mach_verify.cert.nodup vs = .ok b) :
    b = nodupB vs.val := by
  sorry

theorem contains_u8_ok {rs : Slice U8} {r : U8} {b : Bool}
    (h : mach_verify.cert.contains_u8 rs r = .ok b) : b = decide (r.val ∈ rs.val.map (·.val)) := by
  sorry

theorem root_has_ok {rs : Slice abi.StackMapRoot} {slot : Bool} {n : U64} {b : Bool}
    (h : mach_verify.cert.root_has rs slot n = .ok b) :
    b = decide ((if slot then FLoc.slot n.val else FLoc.reg n.val) ∈ rs.val.filterMap rootAbs) := by
  sorry

theorem roots_after_ok {k : Usize} {o : Option Usize}
    (h : mach_verify.cert.roots_after x k = .ok o) :
    o.bind (fun sp => (absFx x arch).safepoints[sp.val]?) = (absFx x arch).rootsAfter k.val := by
  sorry

/-! ## Shared loops (P2) -/

theorem moves_end_ok {ops : Slice mach.MachOp} {k : Usize} {e : Usize}
    (h : mach_verify.cert.moves_end ops k = .ok e) : e.val = movesEnd ops.val k.val := by
  sorry

theorem moves_ok_ok (ar : ArchRel x.a arch) {a b : Usize} {r : Bool}
    (h : mach_verify.cert.Fx.moves_ok x a b = .ok r) :
    r = (absFx x arch).movesOk a.val b.val := by
  sorry

theorem msrc_ok (ar : ArchRel x.a arch) {a b : Usize} {l s : RSrc}
    (h : mach_verify.cert.Fx.msrc x a b l = .ok s) :
    srcAbs s = (absFx x arch).msrc a.val b.val (srcAbs l) := by
  sorry

end BeamcProofs.Sim.F0.CertBridge
