import BeamcProofs.Opt.Extracted.SinkRows
import BeamcProofs.Opt.Interf.Base
/-
  The use table of the sink pass.

  `opt.sink.use_blocks` records, for each value, the one block that uses it,
  or a sentinel for a value used in several blocks. A recorded block holds
  every use of the value: every operand of an instruction and of the
  terminator, as the optimizer lists them.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)

/-- A use of a value in a block, as the optimizer lists them. -/
def UsedIn (f : ssa.SsaFunction) (v : ssa.ValId) (b : Nat) : Prop :=
  ∃ blk, f.blocks.val[b]? = some blk ∧
    ((∃ (k : Nat) (ins : ssa.SsaInstr) (us : alloc.vec.Vec ssa.ValId), blk.instrs.val[k]? = some ins ∧
        opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧ v ∈ us.val) ∨
      ∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧ v ∈ us.val)

/-- The value of the sentinel for a value with uses in several blocks. -/
def manyBlocks : Nat := 2 ^ 32 - 2

theorem many_value {m : U32} (run : opt.sink.MANY = ok m) : m.val = manyBlocks := by
  unfold opt.sink.MANY at run
  have spec := UScalar.sub_spec (x := core.num.U32.MAX) (y := 1#u32) (by simp [core.num.U32.MAX, U32.rMax])
  rw [run] at spec
  have value := ((WP.spec_ok m).mp spec).1
  simp [core.num.U32.MAX, U32.rMax] at value
  simp [manyBlocks, value]

theorem no_block_value : opt.sink.NO_BLOCK.val = 2 ^ 32 - 1 := by
  simp [opt.sink.NO_BLOCK, core.num.U32.MAX, U32.rMax]

/-- A table tracks some uses: each tracked value has a recorded block, and
unless it is the sentinel for many blocks, the use is in that block. -/
def Tracks (n : Nat) (site : List U32) (used : ssa.ValId → Nat → Prop) : Prop :=
  site.length = n ∧ ∀ (v : ssa.ValId) (b : Nat), used v b → v.val < n →
    ∃ u, site[v.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧ (u.val ≠ manyBlocks → u.val = b)

theorem note_use_tracks {n : Nat} {site site' : Slice U32} {used : ssa.ValId → Nat → Prop}
    {v : ssa.ValId} {b : U32} (tracked : Tracks n site.val used) (real : b ≠ opt.sink.NO_BLOCK)
    (run : opt.sink.note_use site v b = ok site') :
    Tracks n site'.val (fun w c => used w c ∨ (w = v ∧ c = b.val)) := by
  obtain ⟨length, recorded⟩ := tracked
  unfold opt.sink.note_use at run
  simp only [lift, bind_ok] at run
  have castVal : (UScalar.cast .Usize v).val = v.val := BeamcProofs.Ssa.cast_usize v
  split at run
  · rename_i inRange
    obtain ⟨current, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside', currentAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have inside : v.val < site.val.length := by rw [← castVal]; exact inside'
    have currentRead : site.val[v.val]? = some current := by
      rw [currentAt, ← List.getElem?_eq_getElem inside']
      simp only [castVal]
    -- After writing `value` at `v`, the rest of the table is unchanged.
    have written {value : U32} {updated : Slice U32}
        (put : Slice.update site (UScalar.cast .Usize v) value = ok updated) :
        updated.val.length = n ∧ updated.val[v.val]? = some value ∧
          ∀ w : ssa.ValId, w.val ≠ v.val → updated.val[w.val]? = site.val[w.val]? := by
      obtain ⟨_, contents⟩ := BeamcCore.Opt.InterfProofs.update_ok _ _ _ _ put
      rw [castVal] at contents
      refine ⟨by rw [contents, List.length_set, length], by rw [contents, List.getElem?_set_self inside],
        fun w other => by rw [contents, List.getElem?_set_ne (Ne.symm other)]⟩
    split at run
    · rename_i empty
      obtain ⟨sized, here, elsewhere⟩ := written run
      refine ⟨sized, fun w c use within => ?_⟩
      by_cases same : w.val = v.val
      · rcases use with old | ⟨rfl, rfl⟩
        · obtain ⟨u, at_, filled, _⟩ := recorded w c old within
          rw [same, currentRead] at at_
          cases Option.some.inj at_
          exact (filled empty).elim
        · exact ⟨b, here, real, fun _ => rfl⟩
      · rw [elsewhere w same]
        rcases use with old | ⟨rfl, rfl⟩
        · exact recorded w c old within
        · exact (same rfl).elim
    · rename_i occupied
      split at run
      · obtain ⟨many, manyRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have manyIs := many_value manyRun
        obtain ⟨sized, here, elsewhere⟩ := written run
        refine ⟨sized, fun w c use within => ?_⟩
        by_cases same : w.val = v.val
        · rw [same]
          refine ⟨many, here, fun isNone => ?_, fun notMany => (notMany manyIs).elim⟩
          have := congrArg UScalar.val isNone
          rw [manyIs, no_block_value] at this
          simp [manyBlocks] at this
        · rw [elsewhere w same]
          rcases use with old | ⟨rfl, rfl⟩
          · exact recorded w c old within
          · exact (same rfl).elim
      · rename_i agrees
        have sameBlock : current = b := UScalar.eq_of_val_eq (by simpa using agrees)
        cases Result.ok_injective run
        refine ⟨length, fun w c use within => ?_⟩
        rcases use with old | ⟨rfl, rfl⟩
        · exact recorded w c old within
        · exact ⟨current, currentRead, occupied, fun _ => by rw [sameBlock]⟩
  · rename_i outRange
    cases Result.ok_injective run
    refine ⟨length, fun w c use within => ?_⟩
    rcases use with old | ⟨rfl, rfl⟩
    · exact recorded w c old within
    · exfalso
      apply outRange
      change (UScalar.cast .Usize w).val < site.val.length
      rw [castVal, length]
      exact within

theorem Tracks.mono {n : Nat} {site : List U32} {used used' : ssa.ValId → Nat → Prop}
    (tracked : Tracks n site used) (weaker : ∀ v b, used' v b → used v b) : Tracks n site used' :=
  ⟨tracked.1, fun v b use within => tracked.2 v b (weaker v b use) within⟩

theorem block_cast {b : Usize} (small : b.val < 2 ^ 32 - 1) :
    (UScalar.cast .U32 b).val = b.val ∧ UScalar.cast .U32 b ≠ opt.sink.NO_BLOCK := by
  have value : (UScalar.cast .U32 b).val = b.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : (2 : Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
    omega
  refine ⟨value, fun same => ?_⟩
  have := congrArg UScalar.val same
  rw [value, no_block_value] at this
  omega

/-- Noting every value of a use list in one block. -/
theorem note_uses_tracks {n : Nat} {used : ssa.ValId → Nat → Prop} {us : alloc.vec.Vec ssa.ValId}
    {b : Usize} (small : b.val < 2 ^ 32 - 1) {site site' : alloc.vec.Vec U32}
    (tracked : Tracks n site.val used)
    (run : opt.sink.use_blocks_loop0_loop0_loop0 site us b 0#usize = ok site') :
    Tracks n site'.val (fun w c => used w c ∨ (w ∈ us.val ∧ c = b.val)) := by
  obtain ⟨castValue, real⟩ := block_cast small
  unfold opt.sink.use_blocks_loop0_loop0_loop0 at run
  refine loop_partial _ (fun (state : alloc.vec.Vec U32 × Usize) => Tracks n state.1.val
      (fun w c => used w c ∨ (∃ i < state.2.val, us.val[i]? = some w ∧ c = b.val)))
    (fun result => Tracks n result.val (fun w c => used w c ∨ (w ∈ us.val ∧ c = b.val)))
    ?_ _ (tracked.mono fun w c use => by rcases use with old | ⟨i, below, _⟩; exact old; simp at below) _ run
  rintro ⟨current, j⟩ invariant
  simp only at invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0_loop0_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok, lift, alloc.vec.Vec.deref_mut] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      refine invariant.mono fun w c use => ?_
      rcases use with old | ⟨member, rfl⟩
      · exact .inl old
      · obtain ⟨i, at_⟩ := List.getElem?_of_mem member
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        exact .inr ⟨i, by change ¬j.val < us.val.length at exhausted; omega, at_, rfl⟩
  · rintro ⟨next, j'⟩ advancing
    simp only [opt.sink.use_blocks_loop0_loop0_loop0.body] at advancing
    split at advancing
    · simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at advancing
      obtain ⟨value, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      obtain ⟨inside, valueAt⟩ := vidx_ok _ _ _ read
      have step := note_use_tracks invariant real note
      have nextIndex := add1_ok _ _ increment
      simp only
      refine step.mono fun w c use => ?_
      rcases use with old | ⟨i, below, at_, rfl⟩
      · exact .inl (.inl old)
      · by_cases last : i = j.val
        · subst last
          rw [List.getElem?_eq_getElem inside, ← valueAt] at at_
          exact .inr ⟨(Option.some.inj at_).symm, castValue.symm⟩
        · exact .inl (.inr ⟨i, by omega, at_, rfl⟩)
    · simp at advancing

/-- Noting every value of a terminator use list in one block. -/
theorem note_term_uses_tracks {n : Nat} {used : ssa.ValId → Nat → Prop} {us : alloc.vec.Vec ssa.ValId}
    {b : Usize} (small : b.val < 2 ^ 32 - 1) {site site' : alloc.vec.Vec U32}
    (tracked : Tracks n site.val used)
    (run : opt.sink.use_blocks_loop0_loop1 site us b 0#usize = ok site') :
    Tracks n site'.val (fun w c => used w c ∨ (w ∈ us.val ∧ c = b.val)) := by
  obtain ⟨castValue, real⟩ := block_cast small
  unfold opt.sink.use_blocks_loop0_loop1 at run
  refine loop_partial _ (fun (state : alloc.vec.Vec U32 × Usize) => Tracks n state.1.val
      (fun w c => used w c ∨ (∃ i < state.2.val, us.val[i]? = some w ∧ c = b.val)))
    (fun result => Tracks n result.val (fun w c => used w c ∨ (w ∈ us.val ∧ c = b.val)))
    ?_ _ (tracked.mono fun w c use => by rcases use with old | ⟨i, below, _⟩; exact old; simp at below) _ run
  rintro ⟨current, j⟩ invariant
  simp only at invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0_loop1.body] at finished
    split at finished
    · simp [bind_eq_ok, lift, alloc.vec.Vec.deref_mut] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      refine invariant.mono fun w c use => ?_
      rcases use with old | ⟨member, rfl⟩
      · exact .inl old
      · obtain ⟨i, at_⟩ := List.getElem?_of_mem member
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        exact .inr ⟨i, by change ¬j.val < us.val.length at exhausted; omega, at_, rfl⟩
  · rintro ⟨next, j'⟩ advancing
    simp only [opt.sink.use_blocks_loop0_loop1.body] at advancing
    split at advancing
    · simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at advancing
      obtain ⟨value, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      obtain ⟨inside, valueAt⟩ := vidx_ok _ _ _ read
      have step := note_use_tracks invariant real note
      have nextIndex := add1_ok _ _ increment
      simp only
      refine step.mono fun w c use => ?_
      rcases use with old | ⟨i, below, at_, rfl⟩
      · exact .inl (.inl old)
      · by_cases last : i = j.val
        · subst last
          rw [List.getElem?_eq_getElem inside, ← valueAt] at at_
          exact .inr ⟨(Option.some.inj at_).symm, castValue.symm⟩
        · exact .inl (.inr ⟨i, by omega, at_, rfl⟩)
    · simp at advancing

/-- Noting the uses of every instruction of one block. -/
theorem note_block_tracks {n : Nat} {used : ssa.ValId → Nat → Prop} {us : alloc.vec.Vec ssa.ValId}
    {b : Usize} (small : b.val < 2 ^ 32 - 1) {blk : ssa.SsaBlock} {site site' : alloc.vec.Vec U32}
    {us' : alloc.vec.Vec ssa.ValId} {term : ssa.SsaTerm}
    (tracked : Tracks n site.val used)
    (run : opt.sink.use_blocks_loop0_loop0 site us b blk 0#usize = ok (site', us', term)) :
    term = blk.term ∧ Tracks n site'.val (fun w c => used w c ∨
      ((∃ (k : Nat) (ins : ssa.SsaInstr) (uses : alloc.vec.Vec ssa.ValId), blk.instrs.val[k]? = some ins ∧
        opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧ w ∈ uses.val) ∧ c = b.val)) := by
  unfold opt.sink.use_blocks_loop0_loop0 at run
  refine loop_partial _ (fun (state : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × Usize) =>
      Tracks n state.1.val (fun w c => used w c ∨
        ((∃ (k : Nat) (ins : ssa.SsaInstr) (uses : alloc.vec.Vec ssa.ValId), k < state.2.2.val ∧
          blk.instrs.val[k]? = some ins ∧
          opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧ w ∈ uses.val) ∧ c = b.val)))
    (fun (result : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × ssa.SsaTerm) => result.2.2 = blk.term ∧
      Tracks n result.1.val (fun w c => used w c ∨
        ((∃ (k : Nat) (ins : ssa.SsaInstr) (uses : alloc.vec.Vec ssa.ValId), blk.instrs.val[k]? = some ins ∧
          opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧ w ∈ uses.val) ∧ c = b.val)))
    ?_ _ (tracked.mono fun w c use => by
      rcases use with old | ⟨⟨k, _, _, below, _⟩, _⟩
      · exact old
      · simp at below) _ run
  rintro ⟨current, buffer, k⟩ invariant
  simp only at invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      refine ⟨rfl, invariant.mono fun w c use => ?_⟩
      rcases use with old | ⟨⟨i, ins, uses, at_, listed, member⟩, rfl⟩
      · exact .inl old
      · exact .inr ⟨⟨i, ins, uses, by
          have := (List.getElem?_eq_some_iff.mp at_).1
          change ¬k.val < blk.instrs.val.length at exhausted
          omega, at_, listed, member⟩, rfl⟩
  · rintro ⟨next, buffer', k'⟩ advancing
    simp only [opt.sink.use_blocks_loop0_loop0.body] at advancing
    split at advancing
    · obtain ⟨cleared, clear, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨ins, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨uses, listed, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      have empty := BeamcProofs.Opt.Escape.uses_buffer_empty _ _ clear
      subst empty
      obtain ⟨inside, insAt⟩ := vidx_ok _ _ _ read
      have nextIndex := add1_ok _ _ increment
      have step := note_uses_tracks small invariant note
      simp only
      refine step.mono fun w c use => ?_
      rcases use with old | ⟨⟨i, ins', uses', below, at_, listed', member⟩, rfl⟩
      · exact .inl (.inl old)
      · by_cases last : i = k.val
        · subst last
          rw [List.getElem?_eq_getElem inside, ← insAt] at at_
          cases Option.some.inj at_
          rw [listed] at listed'
          cases Result.ok_injective listed'
          exact .inr ⟨member, rfl⟩
        · exact .inl (.inr ⟨⟨i, ins', uses', by omega, at_, listed', member⟩, rfl⟩)
    · simp at advancing

/-- **The use table holds every use.** A value recorded for one block,
rather than none or many, has all of its uses in that block. -/
theorem use_blocks_tracks {f : ssa.SsaFunction} {site : alloc.vec.Vec U32}
    (bound : f.blocks.val.length < 2 ^ 32) (run : opt.sink.use_blocks f = ok site) :
    Tracks f.val_types.val.length site.val (UsedIn f) := by
  unfold opt.sink.use_blocks at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (alloc.vec.Vec.len f.val_types) opt.sink.NO_BLOCK rfl
  rw [resized] at spec
  have initialValue : initial.val = List.replicate f.val_types.val.length opt.sink.NO_BLOCK := by
    simpa [List.resize] using (WP.spec_ok initial).mp spec
  unfold opt.sink.use_blocks_loop0 at run
  refine loop_partial _ (fun (state : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × Usize) =>
      state.2.2.val ≤ f.blocks.val.length ∧
      Tracks f.val_types.val.length state.1.val (fun w c => c < state.2.2.val ∧ UsedIn f w c))
    (fun result => Tracks f.val_types.val.length result.val (UsedIn f))
    ?_ _ ⟨by simp, by rw [initialValue]; simp, fun w c use => by simp at use⟩ _ run
  rintro ⟨current, buffer, b⟩ ⟨bounded, invariant⟩
  simp only at bounded invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      refine invariant.mono fun w c use => ⟨?_, use⟩
      obtain ⟨blk, at_, _⟩ := use
      have := (List.getElem?_eq_some_iff.mp at_).1
      change ¬b.val < f.blocks.val.length at exhausted
      omega
  · rintro ⟨next, buffer', b'⟩ advancing
    simp only [opt.sink.use_blocks_loop0.body] at advancing
    split at advancing
    · rename_i remaining
      change b.val < f.blocks.val.length at remaining
      have small : b.val < 2 ^ 32 - 1 := by omega
      obtain ⟨blk, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨⟨scanned, buffer1, term⟩, scan, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨cleared, clear, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨termUses, listed, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      have empty := BeamcProofs.Opt.Escape.uses_buffer_empty _ _ clear
      subst empty
      obtain ⟨inside, blkAt⟩ := vidx_ok _ _ _ read
      have rowAt : f.blocks.val[b.val]? = some blk := by rw [List.getElem?_eq_getElem inside, blkAt]
      obtain ⟨sameTerm, instrs⟩ := note_block_tracks small invariant scan
      subst sameTerm
      have terms := note_term_uses_tracks small instrs note
      have nextIndex := add1_ok _ _ increment
      refine ⟨by simp only; omega, ?_⟩
      simp only
      refine terms.mono fun w c use => ?_
      obtain ⟨below, row, rowRead, which⟩ := use
      by_cases last : c = b.val
      · subst last
        cases Option.some.inj (rowRead.symm.trans rowAt)
        rcases which with ⟨k, ins, uses, at_, listed', member⟩ | ⟨uses, listed', member⟩
        · exact .inl (.inr ⟨⟨k, ins, uses, at_, listed', member⟩, rfl⟩)
        · rw [listed] at listed'
          cases Result.ok_injective listed'
          exact .inr ⟨member, rfl⟩
      · exact .inl (.inl ⟨by omega, row, rowRead, which⟩)
    · simp at advancing

theorem use_block_holds_uses {f : ssa.SsaFunction} {site : alloc.vec.Vec U32}
    (bound : f.blocks.val.length < 2 ^ 32) (run : opt.sink.use_blocks f = ok site)
    {v : ssa.ValId} {u : U32} (recorded : site.val[v.val]? = some u) (single : u.val ≠ manyBlocks)
    {c : Nat} (use : UsedIn f v c) : c = u.val := by
  obtain ⟨length, tracked⟩ := use_blocks_tracks bound run
  have within : v.val < f.val_types.val.length := by
    rw [← length]; exact (List.getElem?_eq_some_iff.mp recorded).1
  obtain ⟨u', at_, _, holds⟩ := tracked v c use within
  cases Option.some.inj (recorded.symm.trans at_)
  exact (holds single).symm

end BeamcProofs.Opt.Extracted.SinkLayout
