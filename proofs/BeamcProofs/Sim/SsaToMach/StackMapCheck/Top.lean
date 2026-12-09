/-
The whole checker (`verify_lower_rt`): the blocks' entry ranges tile the safepoint table in
block order, every block is covered (`BlockCover`) and replayed (`BlockReplay`), the
certificate lists are duplicate-free, and nothing is live into the entry block.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Cover

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Block `b` owns `[lo, hi)` of the table, is covered and replayed with the same `first`. -/
def BlockOK (f : ssa.SsaFunction) (consts : Slice (Option U64)) (webs : lower_rt.BsWebs)
    (lv : lower_rt.Liveness) (sps : Slice lower_rt.Safepoint) (b : Usize) (lo hi : Nat) : Prop :=
  ∃ first : Slice Usize, Nonempty (BlockCover f consts webs sps.val b.val lo hi first.val) ∧
    Nonempty (BlockReplay f lv sps b first)

/-- The blocks `[0, k)` tile `[0, pos k)`. -/
def Tiled (f : ssa.SsaFunction) (consts : Slice (Option U64)) (webs : lower_rt.BsWebs)
    (lv : lower_rt.Liveness) (sps : Slice lower_rt.Safepoint) (k : Nat) (pos : Nat → Nat) : Prop :=
  pos 0 = 0 ∧ ∀ b < k, ∃ bu : Usize, bu.val = b ∧ BlockOK f consts webs lv sps bu (pos b) (pos (b + 1))

theorem fresh_zero {f : ssa.SsaFunction} {mark : alloc.vec.Vec U32}
    (run : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len f.val_types) 0#u32 = ok mark) :
    Fresh f { mark, tag := 0#u32, n_live := 0#usize, n_gc := 0#usize } 0 := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (alloc.vec.Vec.len f.val_types) 0#u32 rfl
  rw [run] at spec
  have hv := (WP.spec_ok mark).mp spec
  refine ⟨by simp [hv, alloc.vec.Vec.new, List.resize], fun j h => ?_⟩
  simp only at h ⊢
  have : mark.val[j] = 0#u32 := by
    simp only [hv, alloc.vec.Vec.new, List.resize, List.nil_append] at h ⊢
    simp
  rw [this]; rfl

theorem blocks_loop_spec {f : ssa.SsaFunction} {lv : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {sps : Slice lower_rt.Safepoint} {nb : Usize} {consts : alloc.vec.Vec (Option U64)}
    {st : LC} {sc : lower_rt.stackmap_check.Scratch} {cursor : Usize}
    (nbEq : nb.val = f.blocks.val.length) (small : nb.val < 2 ^ 32 - 1)
    (fresh : Fresh f st 0)
    (run : lower_rt.stackmap_check.verify_lower_rt_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types lv.start lv.vals webs sps nb consts st sc
      (alloc.vec.Vec.new Usize) 0#usize true 0#usize = ok (cursor, true)) :
    ∃ pos : Nat → Nat, Tiled f consts.deref webs lv sps nb.val pos ∧ pos nb.val = cursor.val := by
  unfold lower_rt.stackmap_check.verify_lower_rt_loop0 at run
  refine loop_success _
    (fun (p : LC × lower_rt.stackmap_check.Scratch × alloc.vec.Vec Usize × Usize × Bool × Usize) =>
      p.2.2.2.2.2.val ≤ nb.val ∧
      (p.2.2.2.2.1 = true → Fresh f p.1 p.2.2.2.2.2.val ∧ ∃ pos : Nat → Nat,
        Tiled f consts.deref webs lv sps p.2.2.2.2.2.val pos ∧ pos p.2.2.2.2.2.val = p.2.2.2.1.val))
    (fun (r : Usize × Bool) => r.2 = true →
      ∃ pos : Nat → Nat, Tiled f consts.deref webs lv sps nb.val pos ∧ pos nb.val = r.1.val)
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ => ⟨fresh, fun _ => 0, ⟨rfl, fun b h => by simp at h⟩, rfl⟩⟩ run rfl
  · rintro ⟨cur, csc, fs, c, flag, b⟩ ⟨cur', csc', fs', c', flag', b'⟩ ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.verify_lower_rt_loop0.body] at step
    split at step
    · rename_i flagT
      split at step
      · rename_i inside
        have bLt : b.val < nb.val := by scalar_tac
        obtain ⟨⟨o, fs1⟩, coverRun, step⟩ := (bind_eq_ok _ _ _).mp step
        cases o with
        | none =>
          obtain ⟨⟨_, _, _, _⟩, sel, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective sel
          obtain ⟨b1, addB, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          exact ⟨by have := add1_ok _ _ addB; omega, fun h => by simp at h⟩
        | some stop =>
          obtain ⟨⟨st1, sc1, c1, ok2⟩, sel, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨ok3, st2, sc2⟩, replayRun, sel⟩ := (bind_eq_ok _ _ _).mp sel
          have e := Result.ok_injective sel
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          obtain ⟨b1, addB, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          have bVal := add1_ok _ _ addB
          refine ⟨by omega, fun ok3T => ?_⟩
          subst ok3T
          obtain ⟨curFresh, pos, ⟨pos0, tiles⟩, posB⟩ := inv flagT
          have coverRun' : lower_rt.stackmap_check.cover_block f consts.deref webs sps b c fs =
              ok (some stop, fs1) := coverRun
          obtain ⟨cov⟩ := cover_block_spec coverRun'
          have replayRun' : lower_rt.stackmap_check.check_block_live f lv sps b fs1.deref cur csc =
              ok (true, st2, sc2) := replayRun
          obtain ⟨inv2, tag2, ⟨rep⟩⟩ := check_block_live_spec curFresh (by omega) replayRun'
          refine ⟨⟨inv2.len, fun j h => by have := inv2.marks j h; omega⟩,
            fun x => if x = b.val + 1 then stop.val else pos x, ⟨?_, ?_⟩, ?_⟩
          · simp [pos0]
          · intro b2 h
            by_cases old : b2 < b.val
            · obtain ⟨bu, hbu, ok⟩ := tiles b2 old
              refine ⟨bu, hbu, ?_⟩
              simp only [show b2 ≠ b.val + 1 by omega, show b2 + 1 ≠ b.val + 1 by omega, ↓reduceIte]
              by_cases last : b2 + 1 = b.val + 1
              · omega
              · exact ok
            · have : b2 = b.val := by omega
              subst this
              refine ⟨b, rfl, ?_⟩
              simp only [show b.val ≠ b.val + 1 by omega, ↓reduceIte, posB]
              exact ⟨fs1.deref, ⟨by simpa using cov⟩, ⟨rep⟩⟩
          · simp [bVal]
      · simp at step
    · simp at step
  · rintro ⟨cur, csc, fs, c, flag, b⟩ ⟨rc, rflag⟩ ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.verify_lower_rt_loop0.body] at step
    split at step
    · rename_i flagT
      split at step
      · exfalso
        obtain ⟨⟨o, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rename_i outside
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        intro _
        have bEq : b.val = nb.val := by
          have : ¬ b.val < nb.val := by scalar_tac
          omega
        obtain ⟨_, pos, tiled, posB⟩ := inv flagT
        exact ⟨pos, bEq ▸ tiled, bEq ▸ posB⟩
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rename_i flagF
      intro h
      exact absurd h flagF

end BeamcProofs.Sim.SsaToMach.StackMapCheck
