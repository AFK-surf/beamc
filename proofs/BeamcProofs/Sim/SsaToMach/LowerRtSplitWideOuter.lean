/-
L1 (stage 101, Route B): the outer loops of `split_wide_ops_checked`.

On `(g, true)` every block of `g` is its block of `f` with each instruction either kept as one row
or replaced by rows that passed `split_chunks_ok`, numbered from the value count at that point;
the value types only grow (`f.val_types` is a prefix of `g.val_types`), so the temporaries of
different chunks occupy disjoint, increasing ranges past `f.val_types`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCheck
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Outer

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok push_ok spec_iff_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_instr)

theorem clone_vec' {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ x : α, inst.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => identity x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

theorem clone_types (v : alloc.vec.Vec ssa.ValType) :
    alloc.vec.CloneVec.clone ssa.ValType.Insts.CoreCloneClone v = ok v :=
  clone_vec' _ (fun ty => by cases ty <;> rfl) v

theorem clone_instrs (v : alloc.vec.Vec ssa.SsaInstr) :
    alloc.vec.CloneVec.clone ssa.SsaInstr.Insts.CoreCloneClone v = ok v :=
  clone_vec' _ clone_instr v

/-- `types_extend old new`: `old` is a prefix of `new`. -/
theorem types_extend_ok {old new : Slice ssa.ValType}
    (h : lower_rt.types_extend old new = ok true) : old.val <+: new.val := by
  unfold lower_rt.types_extend lower_rt.types_extend_loop at h
  suffices key : old.val.length ≤ new.val.length ∧ ∀ i (h1 : i < old.val.length) (h2 : i < new.val.length),
      old.val[i] = new.val[i] by
    obtain ⟨len, each⟩ := key
    refine ⟨new.val.drop old.val.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < old.val.length
      · rw [List.getElem_append_left hi]; exact each i hi (by omega)
      · rw [List.getElem_append_right (by omega)]; simp; congr 1; omega
  refine loop_success _
    (fun (p : Bool × Usize) => p.1 = true → old.val.length ≤ new.val.length ∧
      ∀ i (h1 : i < old.val.length) (h2 : i < new.val.length), i < p.2.val → old.val[i] = new.val[i])
    (fun r => r = true → old.val.length ≤ new.val.length ∧
      ∀ i (h1 : i < old.val.length) (h2 : i < new.val.length), old.val[i] = new.val[i])
    ?_ ?_ _ _ (fun t => ⟨by simp at t; scalar_tac, fun i _ _ lt => absurd lt (by simp)⟩) h rfl
  · rintro ⟨okk, i⟩ ⟨okn, i'⟩ inv step
    dsimp only at inv ⊢
    unfold lower_rt.types_extend_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : i < Slice.len old
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step; obtain ⟨vt, rvt, step⟩ := step
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvt
        rw [bind_eq_ok] at step; obtain ⟨vt1, rvt1, step⟩ := step
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvt1
        rw [bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨i2, hi2, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2⟩ := step
        subst h1 h2
        have i2v := add1_ok _ _ hi2
        intro t
        have bF : b = false := by
          cases b
          · rfl
          · simp at hok2; simp_all
        have eqT : old.val[i.val] = new.val[i.val] := by
          simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            ssa.ValType.Insts.CoreCmpPartialEqValType, ssa.ValType.Insts.CoreCmpPartialEqValType.eq] at hb
          subst bF
          revert hb
          cases old.val[i.val] <;> cases new.val[i.val] <;> simp [read_discriminant, ssa.ValType.read_discriminant]
        obtain ⟨len, prev⟩ := inv okt
        refine ⟨len, fun k k1 k2 lt => ?_⟩
        by_cases e : k = i.val
        · subst e; exact eqT
        · exact prev k k1 k2 (by omega)
      · rw [if_neg inside0] at step; simp at step
    · rw [if_neg okt] at step; simp at step
  · rintro ⟨okk, i⟩ r inv step
    dsimp only at inv ⊢
    unfold lower_rt.types_extend_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : i < Slice.len old
      · rw [if_pos inside0] at step
        repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
        simp at step
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro t
        obtain ⟨len, prev⟩ := inv t
        have outside : ¬ i.val < old.val.length := by scalar_tac
        exact ⟨len, fun k k1 k2 => prev k k1 k2 (by omega)⟩
    · rw [if_neg okt] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t; simp_all

/-- Appending a chunk's rows to the block under construction. -/
theorem push_rows {ni chunk out : alloc.vec.Vec ssa.SsaInstr}
    (h : lower_rt.split_wide_ops_checked_loop0_loop0_loop0 ni chunk 0#usize = ok out) :
    out.val = ni.val ++ chunk.val := by
  unfold lower_rt.split_wide_ops_checked_loop0_loop0_loop0 at h
  refine loop_success _
    (fun (p : alloc.vec.Vec ssa.SsaInstr × Usize) => p.2.val ≤ chunk.val.length ∧
      p.1.val = ni.val ++ chunk.val.take p.2.val)
    (fun r : alloc.vec.Vec ssa.SsaInstr => r.val = ni.val ++ chunk.val)
    ?_ ?_ _ _ ⟨by simp, by simp⟩ h
  · rintro ⟨cur, r⟩ ⟨cur', r'⟩ ⟨le, eq⟩ step
    dsimp only at le eq ⊢
    unfold lower_rt.split_wide_ops_checked_loop0_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : r < alloc.vec.Vec.len chunk
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ rsi
      rw [bind_eq_ok] at step; obtain ⟨si1, rsi1, step⟩ := step
      rw [clone_instr] at rsi1
      obtain rfl := Result.ok_injective rsi1
      rw [bind_eq_ok] at step; obtain ⟨ni1, hni1, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨r1, hr1, step⟩ := step
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
      obtain ⟨h1, h2⟩ := step
      subst h1 h2
      have r1v := add1_ok _ _ hr1
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ hni1, eq, r1v, List.take_add_one, List.getElem?_eq_getElem inside]
      simp
    · rw [if_neg inside0] at step; simp at step
  · rintro ⟨cur, r⟩ x ⟨le, eq⟩ step
    dsimp only at le eq ⊢
    unfold lower_rt.split_wide_ops_checked_loop0_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : r < alloc.vec.Vec.len chunk
    · rw [if_pos inside0] at step
      repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
      simp at step
    · rw [if_neg inside0] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      have outside : ¬ r.val < chunk.val.length := by scalar_tac
      rw [eq, List.take_of_length_le (by omega)]

/-- How a block's instructions became the split block's rows, the value count going from `t0` to
`t`: each instruction kept as one row, or replaced by checked rows numbered from the count at
that point (types `V` at the end). -/
inductive SplitRows (V : List ssa.ValType) (t0 : Nat) : List ssa.SsaInstr → List ssa.SsaInstr → Nat → Prop
  | nil : SplitRows V t0 [] [] t0
  | keep {old new : List ssa.SsaInstr} {t : Nat} (i : ssa.SsaInstr) :
      SplitRows V t0 old new t → SplitRows V t0 (old ++ [i]) (new ++ [i]) t
  | split {old new : List ssa.SsaInstr} {t : Nat} (i : ssa.SsaInstr) (chunk : alloc.vec.Vec ssa.SsaInstr)
      (types : alloc.vec.Vec ssa.ValType) (n0 : Usize) :
      SplitRows V t0 old new t → n0.val = t → t ≤ types.val.length → types.val <+: V →
      lower_rt.split_chunks_ok i (alloc.vec.Vec.deref chunk) n0 (alloc.vec.Vec.deref types) = ok true →
      SplitRows V t0 (old ++ [i]) (new ++ chunk.val) types.val.length

theorem SplitRows.mono {V V' : List ssa.ValType} (pre : V <+: V') {t0 : Nat} {old new : List ssa.SsaInstr}
    {t : Nat} (r : SplitRows V t0 old new t) : SplitRows V' t0 old new t := by
  induction r with
  | nil => exact .nil
  | keep i _ ih => exact .keep i ih
  | split i chunk types n0 _ h1 h2 h3 h4 ih => exact .split i chunk types n0 ih h1 h2 (h3.trans pre) h4

theorem SplitRows.le {V : List ssa.ValType} {t0 : Nat} {old new : List ssa.SsaInstr} {t : Nat}
    (r : SplitRows V t0 old new t) : t0 ≤ t := by
  induction r with
  | nil => exact le_refl _
  | keep _ _ ih => exact ih
  | split _ _ _ _ _ _ h2 _ _ ih => omega

/-- The rows loop of one block. -/
theorem rows_loop_spec {all : U32} {v0 : alloc.vec.Vec ssa.ValType} {old ni0 : alloc.vec.Vec ssa.SsaInstr}
    {r : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr}
    (h : lower_rt.split_wide_ops_checked_loop0_loop0 all v0 true old ni0 0#usize = ok r) :
    r.2.1 = true → v0.val <+: r.1.val ∧ ∃ new, r.2.2.val = ni0.val ++ new ∧
      SplitRows r.1.val v0.val.length old.val new r.1.val.length := by
  unfold lower_rt.split_wide_ops_checked_loop0_loop0 at h
  refine loop_success _
    (fun (p : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr × Usize) =>
      p.2.2.2.val ≤ old.val.length ∧ (p.2.1 = true → v0.val <+: p.1.val ∧ ∃ new, p.2.2.1.val = ni0.val ++ new ∧
        SplitRows p.1.val v0.val.length (old.val.take p.2.2.2.val) new p.1.val.length))
    (fun r : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr => r.2.1 = true →
      v0.val <+: r.1.val ∧ ∃ new, r.2.2.val = ni0.val ++ new ∧
        SplitRows r.1.val v0.val.length old.val new r.1.val.length)
    ?_ ?_ _ _ ⟨by simp, fun _ => ⟨List.prefix_refl _, [], by simp, by simpa using SplitRows.nil⟩⟩ h
  · rintro ⟨v, okk, ni, k⟩ ⟨v', okn, ni', k'⟩ ⟨kle, inv⟩ step
    dsimp only at kle inv ⊢
    unfold lower_rt.split_wide_ops_checked_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : k < alloc.vec.Vec.len old
    · rw [if_pos inside0] at step
      have inside : k.val < old.val.length := by scalar_tac
      rw [bind_eq_ok] at step; obtain ⟨types, htypes, step⟩ := step
      rw [clone_types] at htypes
      obtain rfl := Result.ok_injective htypes
      rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rsi
      obtain ⟨⟨b, types1, chunk⟩, hsplit, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if b = true then _ else _) = _ at step
      have takeK : old.val.take (k.val + 1) = old.val.take k.val ++ [old.val[k.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem inside]; rfl
      split at step
      · -- split: the rows passed the check (when `ok` stays true)
        obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨ni1, hni1, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨k1, hk1, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2, h3, h4⟩ := step
        subst h1 h2 h3 h4
        have k1v := add1_ok _ _ hk1
        refine ⟨by omega, fun t => ?_⟩
        split at hok2
        · rename_i b1T
          subst b1T
          rw [bind_eq_ok] at hok2; obtain ⟨b2, hb2, hok2⟩ := hok2
          split at hok2
          · rename_i b2T
            subst b2T
            simp at hok2
            subst hok2
            obtain ⟨pre, new, nieq, rows⟩ := inv t
            have ext : v.val <+: types1.val := by
              have e := types_extend_ok hb1
              simpa [alloc.vec.Vec.deref] using e
            refine ⟨pre.trans ext, new ++ chunk.val, ?_, ?_⟩
            · rw [push_rows hni1, nieq]; simp
            · rw [k1v, takeK]
              refine .split _ chunk types1 (alloc.vec.Vec.len v) (rows.mono ext) (by simp [alloc.vec.Vec.len]) ?_ (List.prefix_refl _) hb2
              exact ext.length_le
          · simp at hok2; subst hok2; cases t
        · simp at hok2; subst hok2; cases t
      · -- kept: the row is pushed unchanged
        rw [bind_eq_ok] at step; obtain ⟨si1, rsi1, step⟩ := step
        rw [clone_instr] at rsi1
        obtain rfl := Result.ok_injective rsi1
        rw [bind_eq_ok] at step; obtain ⟨ni1, hni1, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨k1, hk1, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2, h3, h4⟩ := step
        subst h1 h2 h3 h4
        have k1v := add1_ok _ _ hk1
        refine ⟨by omega, fun t => ?_⟩
        obtain ⟨pre, new, nieq, rows⟩ := inv t
        refine ⟨pre, new ++ [old.val[k.val]], ?_, ?_⟩
        · rw [push_ok _ _ _ hni1, nieq]; simp
        · rw [k1v, takeK]; exact .keep _ rows
    · rw [if_neg inside0] at step; simp at step
  · rintro ⟨v, okk, ni, k⟩ x ⟨kle, inv⟩ step
    dsimp only at kle inv ⊢
    unfold lower_rt.split_wide_ops_checked_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : k < alloc.vec.Vec.len old
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨types, htypes, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
      obtain ⟨⟨b, types1, chunk⟩, hsplit, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if b = true then _ else _) = _ at step
      split at step
      · repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
        simp at step
      · repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
        simp at step
    · rw [if_neg inside0] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t
      obtain ⟨pre, new, nieq, rows⟩ := inv t
      have outside : ¬ k.val < old.val.length := by scalar_tac
      rw [List.take_of_length_le (by omega)] at rows
      exact ⟨pre, new, nieq, rows⟩

theorem rows_loop_false {all : U32} {v0 : alloc.vec.Vec ssa.ValType} {old ni0 : alloc.vec.Vec ssa.SsaInstr}
    {k : Usize} {r : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr}
    (h : lower_rt.split_wide_ops_checked_loop0_loop0 all v0 false old ni0 k = ok r) : r.2.1 = false := by
  unfold lower_rt.split_wide_ops_checked_loop0_loop0 at h
  refine loop_success _
    (fun (p : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr × Usize) => p.2.1 = false)
    (fun r : alloc.vec.Vec ssa.ValType × Bool × alloc.vec.Vec ssa.SsaInstr => r.2.1 = false)
    ?_ ?_ _ _ rfl h
  · rintro ⟨v, okk, ni, kk⟩ ⟨v', okn, ni', k'⟩ hf step
    dsimp only at hf ⊢
    subst hf
    unfold lower_rt.split_wide_ops_checked_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : kk < alloc.vec.Vec.len old
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨types, htypes, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
      obtain ⟨⟨b, types1, chunk⟩, hsplit, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if b = true then _ else _) = _ at step
      split at step
      · rw [bind_eq_ok] at step; obtain ⟨b1, hb1, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨ni1, hni1, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨k1, hk1, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨-, h2, -, -⟩ := step
        subst h2
        split at hok2
        · rw [bind_eq_ok] at hok2; obtain ⟨b2, hb2, hok2⟩ := hok2
          split at hok2 <;> simp at hok2 <;> rw [← hok2]
        · simp at hok2; rw [← hok2]
      · repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨-, h2, -, -⟩ := step
        rw [← h2]
    · rw [if_neg inside0] at step; simp at step
  · rintro ⟨v, okk, ni, kk⟩ x hf step
    dsimp only at hf ⊢
    subst hf
    unfold lower_rt.split_wide_ops_checked_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : kk < alloc.vec.Vec.len old
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨types, htypes, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
      obtain ⟨⟨b, types1, chunk⟩, hsplit, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if b = true then _ else _) = _ at step
      split at step <;>
        (repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))) <;>
        simp at step
    · rw [if_neg inside0] at step
      simp only [ok.injEq, done.injEq] at step
      subst step; rfl

/-- The header of a split function and the block shells (id, parameters, terminator) are kept. -/
def SameShell (b c : ssa.SsaBlock) : Prop := c.id = b.id ∧ c.params = b.params ∧ c.term = b.term

/-- Loop invariant of the block loop. -/
abbrev OuterI (f : ssa.SsaFunction) : ssa.SsaFunction × Bool × Usize → Prop :=
  fun (p : ssa.SsaFunction × Bool × Usize) => p.1.id = f.id ∧ p.1.mod_atom = f.mod_atom ∧
    p.1.fun_atom = f.fun_atom ∧ p.1.arity = f.arity ∧ p.1.conv = f.conv ∧ p.1.param_types = f.param_types ∧
    p.1.ret_types = f.ret_types ∧ p.1.blocks.val.length = f.blocks.val.length ∧ p.2.2.val ≤ f.blocks.val.length ∧
    (∀ j (h1 : j < f.blocks.val.length) (h2 : j < p.1.blocks.val.length), p.2.2.val ≤ j →
      p.1.blocks.val[j] = f.blocks.val[j]) ∧
    (p.2.1 = true → f.val_types.val <+: p.1.val_types.val ∧ ∃ T : Nat → Nat, T 0 = f.val_types.val.length ∧
      T p.2.2.val = p.1.val_types.val.length ∧
      ∀ j (h1 : j < f.blocks.val.length) (h2 : j < p.1.blocks.val.length), j < p.2.2.val →
        SameShell f.blocks.val[j] p.1.blocks.val[j] ∧
        SplitRows p.1.val_types.val (T j) f.blocks.val[j].instrs.val p.1.blocks.val[j].instrs.val (T (j + 1)))

/-- What the block loop returns. -/
abbrev OuterQ (f : ssa.SsaFunction) : ssa.FuncId × U32 × U32 × U16 × ssa.CallConv × alloc.vec.Vec ssa.ValType × alloc.vec.Vec ssa.ValType ×
    alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValType × Bool → Prop :=
  fun (r : ssa.FuncId × U32 × U32 × U16 × ssa.CallConv × alloc.vec.Vec ssa.ValType × alloc.vec.Vec ssa.ValType ×
      alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValType × Bool) =>
    r.1 = f.id ∧ r.2.1 = f.mod_atom ∧ r.2.2.1 = f.fun_atom ∧ r.2.2.2.1 = f.arity ∧ r.2.2.2.2.1 = f.conv ∧
    r.2.2.2.2.2.1 = f.param_types ∧ r.2.2.2.2.2.2.1 = f.ret_types ∧
    r.2.2.2.2.2.2.2.1.val.length = f.blocks.val.length ∧
    (r.2.2.2.2.2.2.2.2.2 = true → f.val_types.val <+: r.2.2.2.2.2.2.2.2.1.val ∧
      ∃ T : Nat → Nat, T 0 = f.val_types.val.length ∧ T f.blocks.val.length = r.2.2.2.2.2.2.2.2.1.val.length ∧
      ∀ b (h1 : b < f.blocks.val.length) (h2 : b < r.2.2.2.2.2.2.2.1.val.length),
        SameShell f.blocks.val[b] r.2.2.2.2.2.2.2.1.val[b] ∧
        SplitRows r.2.2.2.2.2.2.2.2.1.val (T b) f.blocks.val[b].instrs.val r.2.2.2.2.2.2.2.1.val[b].instrs.val
          (T (b + 1)))

/-- **The outer loops of `split_wide_ops_checked`**: on `(g, true)`, `g` has `f`'s header, block
shells and a value-type list extending `f`'s; block `b`'s rows are related to `f`'s by
`SplitRows`, the value count going from `T b` to `T (b + 1)`. -/
theorem split_checked_spec {f g : ssa.SsaFunction} {all : U32}
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true)) :
    g.id = f.id ∧ g.mod_atom = f.mod_atom ∧ g.fun_atom = f.fun_atom ∧ g.arity = f.arity ∧ g.conv = f.conv ∧
      g.param_types = f.param_types ∧ g.ret_types = f.ret_types ∧ f.val_types.val <+: g.val_types.val ∧
      g.blocks.val.length = f.blocks.val.length ∧
      ∃ T : Nat → Nat, T 0 = f.val_types.val.length ∧ T f.blocks.val.length = g.val_types.val.length ∧
        ∀ b (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length),
          SameShell f.blocks.val[b] g.blocks.val[b] ∧
          SplitRows g.val_types.val (T b) f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val (T (b + 1)) := by
  unfold lower_rt.split_wide_ops_checked at h
  rw [bind_eq_ok] at h; obtain ⟨out, hout, h⟩ := h
  rw [BeamcProofs.Opt.Extracted.MergeBlocks.clone_function] at hout
  obtain rfl := Result.ok_injective hout
  obtain ⟨res, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨fi, i, i1, i2, cc, v, v1, v2, v3, ok1⟩ := res
  change ok _ = ok _ at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have key : OuterQ f (fi, i, i1, i2, cc, v, v1, v2, v3, true) := by
    unfold lower_rt.split_wide_ops_checked_loop0 at hloop
    refine loop_success _
      (OuterI f) (OuterQ f)
      ?_ ?_ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, fun _ _ _ _ => rfl,
        fun _ => ⟨List.prefix_refl _, fun _ => f.val_types.val.length, rfl, by simp, fun j _ _ lt => absurd lt (by simp)⟩⟩
      hloop
    · rintro ⟨o, okk, b⟩ ⟨o', okn, b'⟩ ⟨hid, hm, hfa, har, hcc, hpt, hrt, hlen, ble, untouched, inv⟩ step
      dsimp only at hid hm hfa har hcc hpt hrt hlen ble untouched inv ⊢
      unfold lower_rt.split_wide_ops_checked_loop0.body at step
      dsimp only at step
      by_cases inside0 : b < alloc.vec.Vec.len o.blocks
      · rw [if_pos inside0] at step
        have inside : b.val < o.blocks.val.length := by scalar_tac
        rw [bind_eq_ok] at step; obtain ⟨sb, rsb, step⟩ := step
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rsb
        rw [bind_eq_ok] at step; obtain ⟨old, hold, step⟩ := step
        rw [clone_instrs] at hold
        obtain rfl := Result.ok_injective hold
        obtain ⟨⟨v, ok2, ni1⟩, hrows, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨sb1, back⟩, hmut, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ hmut
        obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2, h3⟩ := step
        subst h1 h2 h3
        have b1v := add1_ok _ _ hb1
        have hb : b.val < f.blocks.val.length := by omega
        have sbEq : o.blocks.val[b.val] = f.blocks.val[b.val] := untouched _ hb inside (le_refl _)
        show OuterI f _
        simp only [OuterI]
        refine ⟨hid, hm, hfa, har, hcc, hpt, hrt, by simp [hlen], by omega, fun j h1 h2 hj => ?_, fun t => ?_⟩
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
          rw [if_neg (by omega)]
          exact untouched j h1 (by simpa using h2) (by omega)
        · cases okk
          · have := rows_loop_false hrows; simp_all
          · obtain ⟨pre, new, nieq, rows⟩ := rows_loop_spec hrows t
            obtain ⟨vpre, T, T0, Tb, prev⟩ := inv rfl
            refine ⟨vpre.trans pre, fun j => if j ≤ b.val then T j else v.val.length, by simp [T0], by simp [b1v],
              fun j h1 h2 hj => ?_⟩
            simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
            by_cases e : j = b.val
            · subst e
              simp only [if_true, le_refl, show ¬ b.val + 1 ≤ b.val by omega, if_false]
              refine ⟨⟨by rw [sbEq], by rw [sbEq], by rw [sbEq]⟩, ?_⟩
              have : ni1.val = new := by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using nieq
              rw [this, Tb, ← sbEq]
              simpa using rows
            · rw [if_neg (Ne.symm e)]
              have hj2 : j < o.blocks.val.length := by simpa using h2
              obtain ⟨shell, rws⟩ := prev j h1 hj2 (by omega)
              simp only [show j ≤ b.val by omega, show j + 1 ≤ b.val by omega, if_true]
              exact ⟨shell, rws.mono pre⟩
      · rw [if_neg inside0] at step; simp at step
    · rintro ⟨o, okk, b⟩ r ⟨hid, hm, hfa, har, hcc, hpt, hrt, hlen, ble, untouched, inv⟩ step
      dsimp only at hid hm hfa har hcc hpt hrt hlen ble untouched inv ⊢
      unfold lower_rt.split_wide_ops_checked_loop0.body at step
      dsimp only at step
      by_cases inside0 : b < alloc.vec.Vec.len o.blocks
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step; obtain ⟨sb, rsb, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨old, hold, step⟩ := step
        obtain ⟨⟨v, ok2, ni1⟩, hrows, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨sb1, back⟩, hmut, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        have outside : ¬ b.val < o.blocks.val.length := by scalar_tac
        refine ⟨hid, hm, hfa, har, hcc, hpt, hrt, hlen, fun t => ?_⟩
        obtain ⟨vpre, T, T0, Tb, prev⟩ := inv t
        have bEq : b.val = f.blocks.val.length := by omega
        exact ⟨vpre, T, T0, by rw [← bEq]; exact Tb, fun j h1 h2 => prev j h1 h2 (by omega)⟩
  obtain ⟨hid, hm, hfa, har, hcc, hpt, hrt, hlen, rest⟩ := key
  obtain ⟨vpre, T, T0, Tn, rows⟩ := rest rfl
  exact ⟨hid, hm, hfa, har, hcc, hpt, hrt, vpre, hlen, T, T0, Tn, rows⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Outer
