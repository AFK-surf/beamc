/-
Coverage of the safepoint table (`entries_ok`, `cover_instr`, `cover_block`): every
instruction `k` of block `b` owns the contiguous entries `[first[k], first[k+1])`, exactly
`instr_safepoint_count_w` of them, all naming `(b, k)`; the terminator owns
`term_safepoint_count` entries naming `(b, n)` with no roots.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Block

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Entries `[pos, pos + count)` exist and name `(block, instr)`; terminator entries have no roots. -/
def Labeled (sps : List lower_rt.Safepoint) (pos count block instr : Nat) (term : Bool) : Prop :=
  pos + count ≤ sps.length ∧ ∀ j (h : j < sps.length), pos ≤ j → j < pos + count →
    sps[j].block.val = block ∧ sps[j].instr.val = instr ∧ (term = true → sps[j].roots.val = [])

theorem entry_ok_spec {sps : Slice lower_rt.Safepoint} {i : Usize} {block instr line : U32}
    {term : Bool} (run : lower_rt.stackmap_check.entry_ok sps i block instr line term = ok true) :
    ∃ h : i.val < sps.val.length, sps.val[i.val].block = block ∧ sps.val[i.val].instr = instr ∧
      (term = true → sps.val[i.val].roots.val = []) := by
  unfold lower_rt.stackmap_check.entry_ok at run
  obtain ⟨sp, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  refine ⟨inside, ?_⟩
  split at run
  · cases Result.ok_injective run
  rename_i sameBlock
  split at run
  · cases Result.ok_injective run
  rename_i sameInstr
  split at run
  · cases Result.ok_injective run
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at sameBlock sameInstr
  refine ⟨sameBlock, sameInstr, fun isTerm => ?_⟩
  simp only [isTerm, ↓reduceIte] at run
  simp only [alloc.vec.Vec.is_empty] at run
  have := Result.ok_injective run
  simpa using this

theorem entries_ok_spec {sps : Slice lower_rt.Safepoint} {pos : Usize} {count : U32}
    {block instr line : U32} {term : Bool}
    (run : lower_rt.stackmap_check.entries_ok sps pos count block instr line term = ok true) :
    Labeled sps.val pos.val count.val block.val instr.val term := by
  unfold lower_rt.stackmap_check.entries_ok at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  rename_i notShort
  obtain ⟨room, sub, run⟩ := (bind_eq_ok _ _ _).mp run
  have roomVal := usub_ok sub
  simp only [lift, bind_ok] at run
  split at run
  · cases Result.ok_injective run
  rename_i enough
  have lenGe : pos.val ≤ sps.val.length := by scalar_tac
  have fits : pos.val + count.val ≤ sps.val.length := by
    have : ¬ (UScalar.cast .U64 room < UScalar.cast .U64 count) := enough
    have r : (UScalar.cast .U64 room).val = room.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      have h1 := room.hmax
      have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 :=
        Nat.pow_le_pow_right (by norm_num)
          (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
      omega
    have c : (UScalar.cast .U64 count).val = count.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      have := count.hBounds
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have : ¬ room.val < count.val := by
      intro h; apply this; rw [UScalar.lt_equiv, r, c]; exact h
    have : room.val = sps.val.length - pos.val := by
      rw [roomVal.1]; simp
    omega
  refine ⟨fits, ?_⟩
  unfold lower_rt.stackmap_check.entries_ok_loop at run
  refine loop_success _
    (fun (p : Bool × Usize) => p.2.val ≤ count.val ∧
      (p.1 = true → ∀ j (h : j < sps.val.length), pos.val ≤ j → j < pos.val + p.2.val →
        sps.val[j].block.val = block.val ∧ sps.val[j].instr.val = instr.val ∧
          (term = true → sps.val[j].roots.val = [])))
    (fun r => r = true → ∀ j (h : j < sps.val.length), pos.val ≤ j → j < pos.val + count.val →
        sps.val[j].block.val = block.val ∧ sps.val[j].instr.val = instr.val ∧
          (term = true → sps.val[j].roots.val = []))
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ j _ lo hi => by simp at hi; omega⟩ run rfl
  · rintro ⟨flag, c⟩ ⟨flag', c'⟩ ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.entries_ok_loop.body, lift, bind_ok] at step
    split at step
    · rename_i inside
      have cLt : c.val < count.val := by
        have cc := BeamcProofs.Ssa.cast_usize count
        scalar_tac
      obtain ⟨idx, add, step⟩ := (bind_eq_ok _ _ _).mp step
      have idxVal : idx.val = pos.val + c.val := by
        have := UScalar.add_equiv pos c
        rw [add] at this
        simp at this
        omega
      obtain ⟨good, entry, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c1, addC, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have cVal := add1_ok _ _ addC
      refine ⟨by omega, fun both => ?_⟩
      obtain ⟨flagT, goodT⟩ := Bool.and_eq_true_iff.mp both
      subst goodT
      obtain ⟨insideE, eb, ei, er⟩ := entry_ok_spec entry
      intro j h lo hi
      by_cases old : j < pos.val + c.val
      · exact inv flagT j h lo old
      · have : j = idx.val := by omega
        subst this
        exact ⟨by rw [eb], by rw [ei], er⟩
    · simp at step
  · rintro ⟨flag, c⟩ r ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.entries_ok_loop.body, lift, bind_ok] at step
    split at step
    · exfalso
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      have cGe : count.val ≤ c.val := by
        have cc := BeamcProofs.Ssa.cast_usize count
        scalar_tac
      intro flagT j h lo hi
      exact inv flagT j h lo (by omega)

theorem cast_u32_val (x : Usize) : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  simp [UScalar.cast_val_eq, UScalarTy.numBits]

/-- Instruction `j` of block `b` owns the entries `[lo, hi)`. -/
def InstrCov (f : ssa.SsaFunction) (consts : Slice (Option U64)) (webs : lower_rt.BsWebs)
    (sps : List lower_rt.Safepoint) (b j : Nat) (lo hi : Nat) : Prop :=
  ∃ blk ins cnt, f.blocks.val[b]? = some blk ∧ blk.instrs.val[j]? = some ins ∧
    lower_rt.instr_safepoint_count_w f consts webs ins = ok cnt ∧ hi = lo + cnt.val ∧
    Labeled sps lo cnt.val (b % 2 ^ 32) (j % 2 ^ 32) false

theorem cover_instr_spec {f : ssa.SsaFunction} {consts : Slice (Option U64)} {webs : lower_rt.BsWebs}
    {sps : Slice lower_rt.Safepoint} {b k : Usize} {line line' : U32} {cursor c : Usize}
    {first first' : alloc.vec.Vec Usize}
    (run : lower_rt.stackmap_check.cover_instr f consts webs sps b k line cursor first =
      ok (some (line', c), first')) :
    first'.val = first.val ++ [cursor] ∧ InstrCov f consts webs sps.val b.val k.val cursor.val c.val := by
  unfold lower_rt.stackmap_check.cover_instr at run
  obtain ⟨blk, readBlk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideB, rfl⟩ := vidx_ok _ _ _ readBlk
  obtain ⟨ins, readIns, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideK, rfl⟩ := vidx_ok _ _ _ readIns
  obtain ⟨line1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cnt, cntRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨first1, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨good, entries, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i goodT
  subst goodT
  obtain ⟨c', add, run⟩ := (bind_eq_ok _ _ _).mp run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨⟨_, rfl⟩, rfl⟩ := e
  have cVal : c'.val = cursor.val + cnt.val := by
    have := UScalar.add_equiv cursor (UScalar.cast .Usize cnt)
    rw [add] at this
    simp at this
    have cc := BeamcProofs.Ssa.cast_usize cnt
    omega
  refine ⟨push_ok _ _ _ pushed, _, _, cnt, List.getElem?_eq_getElem insideB,
    List.getElem?_eq_getElem insideK, cntRun, cVal, ?_⟩
  have lab := entries_ok_spec entries
  simpa only [cast_u32_val] using lab

/-- Block `b`'s entries: `first` (length `n + 1`, starting at `start`) delimits the
instructions' entries; the terminator owns `[first[n], stop)`, with no roots. -/
structure BlockCover (f : ssa.SsaFunction) (consts : Slice (Option U64)) (webs : lower_rt.BsWebs)
    (sps : List lower_rt.Safepoint) (b : Nat) (start stop : Nat) (first : List Usize) where
  blk : ssa.SsaBlock
  atBlock : f.blocks.val[b]? = some blk
  len : first.length = blk.instrs.val.length + 1
  head : ∀ h : 0 < first.length, first[0].val = start
  instrs : ∀ j (h : j + 1 < first.length), InstrCov f consts webs sps b j first[j].val first[j + 1].val
  tc : U32
  tcRun : lower_rt.term_safepoint_count blk.term = ok tc
  stopEq : ∀ h : blk.instrs.val.length < first.length, stop = first[blk.instrs.val.length].val + tc.val
  term : ∀ h : blk.instrs.val.length < first.length,
    Labeled sps first[blk.instrs.val.length].val tc.val (b % 2 ^ 32) (blk.instrs.val.length % 2 ^ 32) true

theorem resize_usize_zero {v out : alloc.vec.Vec Usize} {x : Usize}
    (h : alloc.vec.Vec.resize core.clone.CloneUsize v 0#usize x = ok out) :
    out = alloc.vec.Vec.new Usize := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneUsize v 0#usize x rfl
  rw [h] at spec
  have hv : out.val = [] := by simpa [List.resize] using ((WP.spec_ok out).mp spec)
  rw [alloc.vec.Vec.eq_iff]
  exact hv

private def CoverUpTo (f : ssa.SsaFunction) (consts : Slice (Option U64)) (webs : lower_rt.BsWebs)
    (sps : List lower_rt.Safepoint) (b : Nat) (start : Nat) (M : List Usize) (k : Nat) : Prop :=
  M.length = k + 1 ∧ (∀ h : 0 < M.length, M[0].val = start) ∧
    ∀ j (h : j + 1 < M.length), InstrCov f consts webs sps b j M[j].val M[j + 1].val

theorem cover_block_spec {f : ssa.SsaFunction} {consts : Slice (Option U64)} {webs : lower_rt.BsWebs}
    {sps : Slice lower_rt.Safepoint} {b start c : Usize} {first first' : alloc.vec.Vec Usize}
    (run : lower_rt.stackmap_check.cover_block f consts webs sps b start first = ok (some c, first')) :
    Nonempty (BlockCover f consts webs sps.val b.val start.val c.val first'.val) := by
  unfold lower_rt.stackmap_check.cover_block at run
  obtain ⟨blk, readBlk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideB, rfl⟩ := vidx_ok _ _ _ readBlk
  obtain ⟨first1, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resize_usize_zero resized
  obtain ⟨⟨first2, cursor, line, ok1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  change (if ok1 = true then _ else ok (none, first2)) = ok (some c, first') at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i ok1T
  subst ok1T
  let n := (alloc.vec.Vec.len f.blocks.val[b.val].instrs)
  have nVal : n.val = f.blocks.val[b.val].instrs.val.length := by simp [n]
  -- The instruction walk.
  have walk : CoverUpTo f consts webs sps.val b.val start.val (first2.val ++ [cursor]) n.val := by
    unfold lower_rt.stackmap_check.cover_block_loop at loopRun
    refine loop_success _
      (fun (p : alloc.vec.Vec Usize × Usize × U32 × Bool × Usize) => p.2.2.2.2.val ≤ n.val ∧
        (p.2.2.2.1 = true → CoverUpTo f consts webs sps.val b.val start.val
          (p.1.val ++ [p.2.1]) p.2.2.2.2.val))
      (fun (r : alloc.vec.Vec Usize × Usize × U32 × Bool) => r.2.2.2 = true →
        CoverUpTo f consts webs sps.val b.val start.val (r.1.val ++ [r.2.1]) n.val)
      ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ => ⟨by simp [alloc.vec.Vec.new], fun _ => by simp [alloc.vec.Vec.new],
        fun j h => by simp [alloc.vec.Vec.new] at h⟩⟩ loopRun rfl
    · rintro ⟨fs, cur, ln, flag, k⟩ ⟨fs', cur', ln', flag', k'⟩ ⟨bound, inv⟩ step
      dsimp only at bound inv ⊢
      simp only [lower_rt.stackmap_check.cover_block_loop.body] at step
      split at step
      · rename_i flagT
        split at step
        · rename_i inside
          have kLt : k.val < n.val := by scalar_tac
          obtain ⟨⟨o, fs1⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
          cases o with
          | none =>
            obtain ⟨⟨_, _, _⟩, sel, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective sel
            obtain ⟨k1, addK, step⟩ := (bind_eq_ok _ _ _).mp step
            have e := ControlFlow.cont.inj (Result.ok_injective step)
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
            exact ⟨by have := add1_ok _ _ addK; omega, fun h => by simp at h⟩
          | some p =>
            obtain ⟨l, cc⟩ := p
            obtain ⟨⟨_, _, _⟩, sel, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective sel
            obtain ⟨k1, addK, step⟩ := (bind_eq_ok _ _ _).mp step
            have e := ControlFlow.cont.inj (Result.ok_injective step)
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
            have kVal := add1_ok _ _ addK
            have instrRun : lower_rt.stackmap_check.cover_instr f consts webs sps b k ln cur fs =
                ok (some (l, cc), fs1) := instr
            obtain ⟨pushed, cov⟩ := cover_instr_spec instrRun
            obtain ⟨len, head, prev⟩ := inv flagT
            have fsLen : fs.val.length = k.val := by simpa using len
            have newM : fs1.val ++ [cc] = (fs.val ++ [cur]) ++ [cc] := by rw [pushed]
            refine ⟨by omega, fun _ => ?_⟩
            rw [newM]
            refine ⟨by simp [fsLen]; omega, fun h => ?_, fun j h => ?_⟩
            · rw [List.getElem_append_left (by simp)]; exact head (by simp)
            · simp only [List.length_append, List.length_singleton] at h
              by_cases old : j + 1 < (fs.val ++ [cur]).length
              · rw [List.getElem_append_left (by simp at old ⊢; omega), List.getElem_append_left old]
                exact prev j old
              · have jk : j = k.val := by simp at old; omega
                subst jk
                have a1 : ((fs.val ++ [cur]) ++ [cc])[k.val]'(by simp [fsLen]) = cur := by
                  rw [List.getElem_append_left (by simp [fsLen])]
                  exact List.getElem_concat_length (by simp [fsLen]) _
                have a2 : ((fs.val ++ [cur]) ++ [cc])[k.val + 1]'(by simp [fsLen]) = cc :=
                  List.getElem_concat_length (by simp [fsLen]) _
                simp only [a1, a2]
                exact cov
        · simp at step
      · simp at step
    · rintro ⟨fs, cur, ln, flag, k⟩ r ⟨bound, inv⟩ step
      dsimp only at bound inv ⊢
      simp only [lower_rt.stackmap_check.cover_block_loop.body] at step
      split at step
      · split at step
        · exfalso
          obtain ⟨⟨o, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
        · rename_i flagT outside
          cases Result.ok_injective step
          intro _
          have kEq : k.val = n.val := by
            have : ¬ k.val < n.val := by scalar_tac
            omega
          rw [← kEq]; exact inv flagT
      · cases Result.ok_injective step
        rename_i flagF
        intro h
        exact absurd h flagF
  obtain ⟨len, head, prev⟩ := walk
  obtain ⟨blk1, readBlk1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ readBlk1
  obtain ⟨tc, tcRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨first3, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨good, entries, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i goodT
  subst goodT
  obtain ⟨c', add, run⟩ := (bind_eq_ok _ _ _).mp run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have cVal : c'.val = cursor.val + tc.val := by
    have := UScalar.add_equiv cursor (UScalar.cast .Usize tc)
    rw [add] at this
    simp at this
    have cc := BeamcProofs.Ssa.cast_usize tc
    omega
  have f3 : first3.val = first2.val ++ [cursor] := push_ok _ _ _ pushed
  have fsLen : first2.val.length = n.val := by simpa using len
  have lab := entries_ok_spec entries
  simp only [cast_u32_val] at lab
  have lastAt : ∀ h : f.blocks.val[b.val].instrs.val.length < (first2.val ++ [cursor]).length,
      (first2.val ++ [cursor])[f.blocks.val[b.val].instrs.val.length]'h = cursor :=
    fun h => List.getElem_concat_length (by rw [fsLen, nVal]) h
  refine ⟨{
    blk := _, atBlock := List.getElem?_eq_getElem insideB,
    len := by rw [f3, len, nVal],
    head := fun h => by
      rw [List.getElem_of_eq f3 h]
      exact head (by simp),
    instrs := fun j h => by
      have h' : j + 1 < (first2.val ++ [cursor]).length := by simpa [f3] using h
      rw [List.getElem_of_eq f3 (by omega), List.getElem_of_eq f3 h]
      exact prev j h',
    tc := tc, tcRun := tcRun,
    stopEq := fun h => by
      rw [List.getElem_of_eq f3 h, lastAt, cVal],
    term := fun h => by
      rw [List.getElem_of_eq f3 h, lastAt]
      simpa [nVal] using lab }⟩

end BeamcProofs.Sim.SsaToMach.StackMapCheck
