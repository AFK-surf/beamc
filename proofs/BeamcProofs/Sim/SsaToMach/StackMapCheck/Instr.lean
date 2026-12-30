/-
One backward step of the checker (`check_instr`): kill results, add the side-exit live-in,
check the instruction's safepoint entries against the across-set, add operands.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Roots
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

theorem resize_vals_zero {v out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone v 0#usize 0#u32 = ok out) :
    out = alloc.vec.Vec.new ssa.ValId :=
  BeamcProofs.Opt.Escape.uses_buffer_empty v out h

theorem resize_blocks_zero {v out : alloc.vec.Vec ssa.BlockId}
    (h : alloc.vec.Vec.resize ssa.BlockId.Insts.CoreCloneClone v 0#usize 0#u32 = ok out) :
    out = alloc.vec.Vec.new ssa.BlockId := by
  have spec := alloc.vec.Vec.resize_spec ssa.BlockId.Insts.CoreCloneClone v 0#usize 0#u32 rfl
  rw [h] at spec
  have hv : out.val = [] := by simpa [List.resize] using ((WP.spec_ok out).mp spec)
  rw [alloc.vec.Vec.eq_iff]
  exact hv

/-- Entries `lo ≤ j < hi` are accepted against the set of `st`. -/
def EntriesExact (f : ssa.SsaFunction) (st : LC) (sps : List lower_rt.Safepoint) (lo hi : Nat) : Prop :=
  ∀ j (h : j < sps.length), lo ≤ j → j < hi → RootsExact f st sps[j].roots.val

theorem instr_roots_ok_spec {f : ssa.SsaFunction} {st : LC} {sps : Slice lower_rt.Safepoint}
    {lo hi : Usize}
    (run : lower_rt.stackmap_check.instr_roots_ok f st sps lo hi = ok true) :
    EntriesExact f st sps.val lo.val hi.val := by
  unfold lower_rt.stackmap_check.instr_roots_ok lower_rt.stackmap_check.instr_roots_ok_loop at run
  refine loop_success _
    (fun (p : Bool × Usize) => lo.val ≤ p.2.val ∧
      (p.1 = true → EntriesExact f st sps.val lo.val p.2.val))
    (fun r => r = true → EntriesExact f st sps.val lo.val hi.val)
    ?_ ?_ _ _ ⟨le_refl _, fun _ j _ a b => by dsimp only at b; omega⟩ run rfl
  · rintro ⟨flag, i⟩ ⟨flag', i'⟩ ⟨low, inv⟩ step
    dsimp only at low inv ⊢
    simp only [lower_rt.stackmap_check.instr_roots_ok_loop.body] at step
    split at step
    · obtain ⟨b, entry, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, add, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have iVal := add1_ok _ _ add
      refine ⟨by omega, fun good => ?_⟩
      obtain ⟨flagT, bT⟩ := Bool.and_eq_true_iff.mp good
      subst bT
      unfold lower_rt.stackmap_check.entry_roots_ok at entry
      obtain ⟨sp, readSp, entry⟩ := (bind_eq_ok _ _ _).mp entry
      obtain ⟨insideSp, rfl⟩ := sidx_ok _ _ _ readSp
      have exact := roots_exact_spec entry
      intro j hj lj ij
      by_cases old : j < i.val
      · exact inv flagT j hj lj old
      · have : j = i.val := by omega
        subst this
        simpa using exact
    · cases Result.ok_injective step
  · rintro ⟨flag, i⟩ r ⟨low, inv⟩ step
    dsimp only at low inv ⊢
    simp only [lower_rt.stackmap_check.instr_roots_ok_loop.body] at step
    split at step
    · exfalso
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      intro good j hj lj ij
      exact inv good j hj lj (by scalar_tac)

/-- The certificate live-in contributed by an instruction's side exit (none: empty). -/
def SideLive (f : ssa.SsaFunction) (lv : lower_rt.Liveness) (ins : ssa.SsaInstr)
    (side : Finset Nat) : Prop :=
  (lower_rt.instr_side_exit ins = ok none ∧ side = ∅) ∨
  (∃ t s, lower_rt.instr_side_exit ins = ok (some t) ∧ t.val < f.blocks.val.length ∧
    lower_rt.Liveness.live_in lv (UScalar.cast .Usize t) = ok s ∧ side = ids s.val)

/-- What an accepted backward step over instruction `k` of block `b` establishes. -/
structure InstrStep (f : ssa.SsaFunction) (lv : lower_rt.Liveness) (sps : Slice lower_rt.Safepoint)
    (b k : Usize) (first : Slice Usize) (st st' : LC) where
  ins : ssa.SsaInstr
  blk : ssa.SsaBlock
  atBlock : f.blocks.val[b.val]? = some blk
  atInstr : blk.instrs.val[k.val]? = some ins
  defs : alloc.vec.Vec ssa.ValId
  defsRun : lower_rt.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs
  uses : alloc.vec.Vec ssa.ValId
  usesRun : lower_rt.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses
  side : Finset Nat
  sideLive : SideLive f lv ins side
  across : LC
  acrossInv : Inv f across
  acrossTag : across.tag = st.tag
  acrossMem : members across = (members st \ ids defs.val) ∪ side
  lo : Usize
  hi : Usize
  atLo : first.val[k.val]? = some lo
  atHi : first.val[k.val + 1]? = some hi
  entries : EntriesExact f across sps.val lo.val hi.val
  inv' : Inv f st'
  tag' : st'.tag = st.tag
  mem' : members st' = members across ∪ ids uses.val

theorem check_instr_spec {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} {b k : Usize} {first : Slice Usize}
    {st st' : LC} {sc sc' : lower_rt.stackmap_check.Scratch} (inv : Inv f st)
    (run : lower_rt.stackmap_check.check_instr f lv sps b k first st sc = ok (true, st', sc')) :
    Nonempty (InstrStep f lv sps b k first st st') := by
  unfold lower_rt.stackmap_check.check_instr at run
  obtain ⟨blk, readBlk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideB, rfl⟩ := vidx_ok _ _ _ readBlk
  obtain ⟨ins, readIns, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideK, rfl⟩ := vidx_ok _ _ _ readIns
  obtain ⟨v0, resize0, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resize_vals_zero resize0
  obtain ⟨defs, defsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inRange, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  obtain ⟨st1, removed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inv1, tag1, mem1⟩ := remove_all_spec inv removed
  obtain ⟨o, sideRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have atBlock : f.blocks.val[b.val]? = some f.blocks.val[b.val] := List.getElem?_eq_getElem insideB
  have atInstr : f.blocks.val[b.val].instrs.val[k.val]? = some f.blocks.val[b.val].instrs.val[k.val] :=
    List.getElem?_eq_getElem insideK
  cases o with
  | none =>
    obtain ⟨lo, readLo, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨k1, addK, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hi, readHi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨b2, rootsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    swap
    · cases Result.ok_injective run
    rename_i rootsOk
    subst rootsOk
    obtain ⟨v2, resize2, run⟩ := (bind_eq_ok _ _ _).mp run
    cases resize_vals_zero resize2
    obtain ⟨uses, usesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inRange2, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    swap
    · cases Result.ok_injective run
    obtain ⟨st2, inserted, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨inv2, tag2, mem2⟩ := insert_all_spec inv1 inserted
    obtain ⟨insideLo, rfl⟩ := sidx_ok _ _ _ readLo
    obtain ⟨insideHi, rfl⟩ := sidx_ok _ _ _ readHi
    have kVal := add1_ok _ _ addK
    exact ⟨{
      ins := _, blk := _, atBlock, atInstr, defs, defsRun, uses, usesRun,
      side := ∅, sideLive := Or.inl ⟨sideRun, rfl⟩,
      across := st1, acrossInv := inv1, acrossTag := tag1,
      acrossMem := by simp [mem1],
      lo := _, hi := _,
      atLo := List.getElem?_eq_getElem insideLo,
      atHi := by rw [← kVal]; exact List.getElem?_eq_getElem insideHi,
      entries := instr_roots_ok_spec rootsRun,
      inv' := inv2, tag' := tag2.trans tag1, mem' := by simpa using mem2 }⟩
  | some t =>
    simp only [lift, bind_ok] at run
    split at run
    · cases Result.ok_injective run
    rename_i inBlocks
    obtain ⟨s2, liveRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨st2, insertedSide, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inv2, tag2, mem2⟩ := insert_all_spec inv1 insertedSide
    obtain ⟨lo, readLo, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨k1, addK, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hi, readHi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨b2, rootsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    swap
    · cases Result.ok_injective run
    rename_i rootsOk
    subst rootsOk
    obtain ⟨v2, resize2, run⟩ := (bind_eq_ok _ _ _).mp run
    cases resize_vals_zero resize2
    obtain ⟨uses, usesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inRange2, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    swap
    · cases Result.ok_injective run
    obtain ⟨st3, inserted, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨inv3, tag3, mem3⟩ := insert_all_spec inv2 inserted
    obtain ⟨insideLo, rfl⟩ := sidx_ok _ _ _ readLo
    obtain ⟨insideHi, rfl⟩ := sidx_ok _ _ _ readHi
    have kVal := add1_ok _ _ addK
    have tInside : t.val < f.blocks.val.length := by
      have : ¬ (UScalar.cast .Usize t ≥ alloc.vec.Vec.len f.blocks) := inBlocks
      have c := BeamcProofs.Ssa.cast_usize t
      scalar_tac
    exact ⟨{
      ins := _, blk := _, atBlock, atInstr, defs, defsRun, uses, usesRun,
      side := ids s2.val, sideLive := Or.inr ⟨t, s2, sideRun, tInside, liveRun, rfl⟩,
      across := st2, acrossInv := inv2, acrossTag := tag2.trans tag1,
      acrossMem := by simp [mem2, mem1],
      lo := _, hi := _,
      atLo := List.getElem?_eq_getElem insideLo,
      atHi := by rw [← kVal]; exact List.getElem?_eq_getElem insideHi,
      entries := instr_roots_ok_spec rootsRun,
      inv' := inv3, tag' := tag3.trans (tag2.trans tag1), mem' := by simpa using mem3 }⟩

end BeamcProofs.Sim.SsaToMach.StackMapCheck
