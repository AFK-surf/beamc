import BeamcProofs.Opt.FullPassSound.Dce.ParameterSweep
import BeamcProofs.Opt.FullPassSound.Dce.Liveness
import BeamcProofs.Opt.Preserve.Skeleton
/-
  DCE's incoming-edge table and parameter sweep on arbitrary terminators, `Switch` included.

  `opt.ir.term_arms` numbers the arms of a `Switch` as `ARM_CASE0 + k` for case `k` (a
  checked `u32` addition) followed by `ARM_DEFAULT`. When it succeeds, these numbers are
  pairwise distinct, so the incoming entries `(pred, arm)` of one destination stay distinct
  even when several arms of one terminator share that destination; the parameter sweep then
  filters each of those arms.

  This file restates `production_incoming_edges`, `lists_reference_arm`,
  `Selection.edge_input_live` and `parameter_sweep` (from `FullPassSound/Dce`) without their
  switch-free premise. The private helpers they rely on are copied here under new names.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val push_ok vidx_ok termTargets)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.Extracted.InstDce (parameter_keep_mask selectArguments filter_arguments)
open BeamcProofs.Opt.Extracted.InstDceLive (live_parameter_input)

/-! ### Arm numbers -/

/-- The arm number of switch case `k`, `ARM_CASE0 + k`. -/
def caseArm (k : Nat) : U32 := ⟨BitVec.ofNat UScalarTy.U32.numBits (4 + k)⟩

theorem caseArm_val {k : Nat} (h : 4 + k < 2 ^ 32) : (caseArm k).val = 4 + k := by
  have p : (2 : Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 := by rw [UScalarTy.U32_numBits_eq]
  have hk : 4 + k < 2 ^ UScalarTy.U32.numBits := by
    rw [p]
    omega
  change (BitVec.ofNat UScalarTy.U32.numBits (4 + k)).toNat = 4 + k
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hk

theorem arm_default_val : opt.ir.ARM_DEFAULT.val = 3 := by
  simp [opt.ir.ARM_DEFAULT, ssa.TERM_ARM_DEFAULT]

theorem arm_case0_val : opt.ir.ARM_CASE0.val = 4 := by
  simp [opt.ir.ARM_CASE0, ssa.TERM_ARM_CASE0]

theorem caseArm_ne_default {k : Nat} (h : 4 + k < 2 ^ 32) : caseArm k ≠ opt.ir.ARM_DEFAULT := by
  intro e
  have := congrArg UScalar.val e
  rw [caseArm_val h, arm_default_val] at this
  omega

/-- Every normal arm, `Switch` included, with its argument vector. A `Switch` whose case
numbers would overflow `u32` has none (its `term_arms` fails). -/
def referenceArmsAll : ssa.SsaTerm → List (U32 × ssa.BlockId × alloc.vec.Vec ssa.ValId)
  | .Jump target args => [(opt.ir.ARM_JUMP, target, args)]
  | .Branch _ yes ys no ns => [(opt.ir.ARM_THEN, yes, ys), (opt.ir.ARM_ELSE, no, ns)]
  | .Switch _ _ cases d da =>
    if cases.val.length + 4 ≤ 2 ^ 32 then
      cases.val.mapIdx (fun k c => (caseArm k, c.target, c.args)) ++ [(opt.ir.ARM_DEFAULT, d, da)]
    else []
  | _ => []

/-- The `(arm, target)` part of a reference arm. -/
def armEdge (p : U32 × ssa.BlockId × alloc.vec.Vec ssa.ValId) : U32 × ssa.BlockId := (p.1, p.2.1)

theorem switch_case_listed {v : ssa.ValId} {kind : ssa.SwitchKind}
    {cs : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId} {da : alloc.vec.Vec ssa.ValId}
    (fits : cs.val.length + 4 ≤ 2 ^ 32) {i : Nat} (hi : i < cs.val.length) :
    (caseArm i, cs.val[i].target, cs.val[i].args) ∈ referenceArmsAll (.Switch v kind cs d da) := by
  simp only [referenceArmsAll, if_pos fits]
  exact List.mem_append_left _ (List.mem_mapIdx.mpr ⟨i, hi, rfl⟩)

theorem switch_default_listed {v : ssa.ValId} {kind : ssa.SwitchKind}
    {cs : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId} {da : alloc.vec.Vec ssa.ValId}
    (fits : cs.val.length + 4 ≤ 2 ^ 32) :
    (opt.ir.ARM_DEFAULT, d, da) ∈ referenceArmsAll (.Switch v kind cs d da) := by
  simp only [referenceArmsAll, if_pos fits]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (h.1 (e ▸ List.mem_map_of_mem hy')).elim
    · exact (h.1 (e.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih h.2 hx' hy'

/-- The arm numbers of one terminator are pairwise distinct. -/
theorem reference_arm_numbers_nodup (term : ssa.SsaTerm) :
    ((referenceArmsAll term).map Prod.fst).Nodup := by
  cases term
  case Jump => simp [referenceArmsAll]
  case Branch => simp [referenceArmsAll, opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]
  case Switch v kind cs d da =>
    simp only [referenceArmsAll]
    split
    · rename_i fits
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, by simp, ?_⟩
      · rw [List.nodup_iff_eq_of_getElem_eq]
        intro i j hi hj same
        simp only [List.length_map, List.length_mapIdx] at hi hj
        have e : (caseArm i).val = (caseArm j).val := by
          have := congrArg UScalar.val same
          simpa only [List.getElem_map, List.getElem_mapIdx] using this
        rw [caseArm_val (by omega), caseArm_val (by omega)] at e
        omega
      · intro a ha b hb
        have hb' : b = opt.ir.ARM_DEFAULT := by simpa using hb
        subst hb'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
        exact caseArm_ne_default (by omega)
    · exact List.nodup_nil
  all_goals simp [referenceArmsAll]

/-- A numbered arm has at most one destination and argument vector. -/
theorem reference_arm_unique {term : ssa.SsaTerm}
    {arm : U32} {first next : ssa.BlockId} {args later : alloc.vec.Vec ssa.ValId}
    (left : (arm, first, args) ∈ referenceArmsAll term)
    (right : (arm, next, later) ∈ referenceArmsAll term) : first = next ∧ args = later := by
  have same := nodup_map_inj (reference_arm_numbers_nodup term) left right rfl
  exact Prod.mk.inj (Prod.mk.inj same).2

theorem reference_arm_destination_all {term : ssa.SsaTerm}
    {arm : U32} {first next : ssa.BlockId} {args later : alloc.vec.Vec ssa.ValId}
    (left : (arm, first, args) ∈ referenceArmsAll term)
    (right : (arm, next, later) ∈ referenceArmsAll term) : first = next :=
  (reference_arm_unique left right).1

/-! ### `term_arms` -/

private theorem term_arms_loop_spec {cs : alloc.vec.Vec ssa.SwitchCase}
    {start out : alloc.vec.Vec (U32 × ssa.BlockId)} (empty : start.val = [])
    (run : opt.ir.term_arms_loop cs start 0#usize = ok out) :
    cs.val.length + 4 ≤ 2 ^ 32 ∧
      out.val = cs.val.mapIdx (fun k c => (caseArm k, c.target)) := by
  unfold opt.ir.term_arms_loop at run
  refine Extracted.loop_partial _
    (fun (acc, k) => k.val ≤ cs.val.length ∧ k.val + 4 ≤ 2 ^ 32 ∧
      acc.val = (cs.val.take k.val).mapIdx (fun j c => (caseArm j, c.target)))
    (fun result => cs.val.length + 4 ≤ 2 ^ 32 ∧
      result.val = cs.val.mapIdx (fun k c => (caseArm k, c.target))) ?_ _ ?_ _ run
  swap
  · refine ⟨by simp, by simp, ?_⟩
    rw [empty]
    simp
  rintro ⟨acc, k⟩ ⟨bound, room, prior⟩
  constructor
  · intro result done
    simp only [opt.ir.term_arms_loop.body] at done
    split at done
    · simp [bind_eq_ok, lift] at done
    · rename_i stopped
      cases Result.ok_injective done
      have full : cs.val.length ≤ k.val := Nat.le_of_not_gt (by simpa using stopped)
      have eq : k.val = cs.val.length := by omega
      rw [eq] at room prior
      exact ⟨room, by simpa using prior⟩
  · rintro ⟨acc', k'⟩ step
    simp only [opt.ir.term_arms_loop.body] at step
    split at step
    · rename_i inside
      have kin : k.val < cs.val.length := by simpa using inside
      rw [bind_eq_ok] at step
      obtain ⟨sc, hsc, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i1, hi1, step⟩ := step
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      rw [bind_eq_ok] at step
      obtain ⟨i2, hadd, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨out1, hpush, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨k1, hk1, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨_, hscv⟩ := vidx_ok _ _ _ hsc
      have hk1v := add1_ok _ _ hk1
      have kfit : k.val < 2 ^ 32 := by omega
      have castv : (UScalar.cast .U32 k).val = k.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
        exact Nat.mod_eq_of_lt kfit
      have i2v : i2.val = 4 + k.val := by
        have := UScalar.add_equiv ssa.TERM_ARM_CASE0 (UScalar.cast .U32 k)
        rw [hadd] at this
        simp at this
        rw [this.2.1, show ssa.TERM_ARM_CASE0.val = 4 from by simp [ssa.TERM_ARM_CASE0]]
        first
          | rw [Nat.mod_eq_of_lt (show k.val < 4294967296 by omega)]
          | rw [castv]
      have i2lt : i2.val < 2 ^ 32 := by
        have := i2.hBounds
        simpa only [UScalarTy.U32_numBits_eq] using this
      have i2eq : i2 = caseArm k.val := UScalar.eq_of_val_eq (i2v.trans (caseArm_val (by omega)).symm)
      refine ⟨by omega, by omega, ?_⟩
      rw [push_ok _ _ _ hpush, prior, hk1v, List.take_succ_eq_append_getElem kin,
        List.mapIdx_concat, hscv, i2eq]
      simp [Nat.min_eq_left kin.le]
    · simp at step

/-- The arms `term_arms` lists are the reference arms, in order. -/
theorem term_arms_all {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    arms.val = (referenceArmsAll term).map armEdge := by
  cases term <;> simp only [opt.ir.term_arms, referenceArmsAll] at listed ⊢
  all_goals try (rw [← Result.ok_injective listed]; rfl)
  case Jump =>
    rw [push_ok _ _ _ listed]
    simp [opt.ir.ARM_JUMP, armEdge]
  case Branch =>
    rw [bind_eq_ok] at listed
    obtain ⟨first, pushedFirst, pushedSecond⟩ := listed
    rw [push_ok _ _ _ pushedSecond, push_ok _ _ _ pushedFirst]
    simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE, armEdge]
  case Switch v kind cs d da =>
    rw [bind_eq_ok] at listed
    obtain ⟨first, loopRun, pushed⟩ := listed
    obtain ⟨fits, firstVal⟩ := term_arms_loop_spec rfl loopRun
    rw [if_pos fits, push_ok _ _ _ pushed, firstVal, List.map_append]
    simp only [opt.ir.ARM_DEFAULT, List.map_cons, List.map_nil, armEdge]
    congr 1
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases cs.val[i]? <;> rfl

/-- A successful `term_arms` on a `Switch` bounds its case count. -/
theorem switch_arms_fit {v : ssa.ValId} {kind : ssa.SwitchKind}
    {cs : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId} {da : alloc.vec.Vec ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms (.Switch v kind cs d da) (alloc.vec.Vec.new _) = ok arms) :
    cs.val.length + 4 ≤ 2 ^ 32 := by
  simp only [opt.ir.term_arms] at run
  rw [bind_eq_ok] at run
  obtain ⟨first, loopRun, _⟩ := run
  exact (term_arms_loop_spec rfl loopRun).1

/-- A successful `term_arms` bounds the verifier's target list. -/
theorem termTargets_small_all {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    (termTargets term).length ≤ Usize.max := by
  have hlen : arms.val.length = (termTargets term).length := by
    rw [term_arms_all run, List.length_map]
    cases term
    case Switch v kind cs d da =>
      simp only [referenceArmsAll, termTargets]
      rw [if_pos (switch_arms_fit run)]
      simp
    all_goals rfl
  rw [← hlen]
  exact arms.property

/-- The extracted helper and the reference list name the same arms. -/
theorem listed_reference_arm_all {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms)
    {arm : U32} {target : ssa.BlockId} :
    (arm, target) ∈ arms.val ↔ ∃ args, (arm, target, args) ∈ referenceArmsAll term := by
  rw [term_arms_all listed, List.mem_map]
  constructor
  · rintro ⟨⟨a, t, args⟩, seen, same⟩
    simp only [armEdge, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨args, seen⟩
  · rintro ⟨args, seen⟩
    exact ⟨(arm, target, args), seen, rfl⟩

theorem lists_reference_arm_all {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms)
    {arm : U32} {target : ssa.BlockId} :
    ListsArm term arm target ↔ ∃ args, (arm, target, args) ∈ referenceArmsAll term := by
  rw [← listed_reference_arm_all run]
  constructor
  · rintro ⟨observed, success, member⟩
    cases Result.ok_injective (success.symm.trans run)
    exact member
  · intro member
    exact ⟨arms, run, member⟩

private theorem arms_numbers_nodup {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    (arms.val.map Prod.fst).Nodup := by
  rw [term_arms_all listed, List.map_map]
  have : (Prod.fst ∘ armEdge) = Prod.fst := by funext p; rfl
  rw [this]
  exact reference_arm_numbers_nodup term

/-! ### The incoming-edge table (copied from `IncomingEdges`, switch-general) -/

private def incomingPushSw (count dest : Nat) (pred : U32) (arm : U32 × ssa.BlockId) :
    List (U32 × U32) :=
  if dest = arm.2.val ∧ dest < count then [(pred, arm.1)] else []

private theorem push_incoming_sw {e after : IncomingEdges} {pred : Usize} {arm : U32}
    {target : ssa.BlockId}
    (write : (if UScalar.cast .Usize target < e.len then do
        let (row, save) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (U32 × U32))) e
          (UScalar.cast .Usize target)
        let row' ← row.push (UScalar.cast .U32 pred, arm)
        ok (save row')
      else ok e) = ok after) :
    after.val.length = e.val.length ∧
      ∀ dest, incomingAt after dest =
        incomingAt e dest ++ incomingPushSw e.val.length dest (UScalar.cast .U32 pred) (arm, target) := by
  split at write
  · rename_i inBounds
    rw [bind_eq_ok] at write
    obtain ⟨⟨row, save⟩, read, write⟩ := write
    change Std.bind (row.push (UScalar.cast .U32 pred, arm)) _ = _ at write
    rw [bind_eq_ok] at write
    obtain ⟨next, pushed, written⟩ := write
    obtain ⟨inside, value, rfl⟩ := vidx_mut_ok _ _ _ _ read
    have targetAt : e.val[target.val]? = some row := by
      simpa only [cast_usize] using
        (List.getElem?_eq_getElem inside).trans (congrArg some value.symm)
    have targetInside : target.val < e.val.length := by simpa only [cast_usize] using inside
    cases Result.ok_injective written
    refine ⟨by simp [alloc.vec.Vec.set_val_eq], ?_⟩
    intro dest
    unfold incomingAt incomingPushSw
    rw [alloc.vec.Vec.set_val_eq, cast_usize]
    by_cases atTarget : dest = target.val
    · subst dest
      rw [List.getElem?_set_self targetInside, targetAt]
      simp only [Option.map_some, Option.getD_some, targetInside, and_true, eq_self,
        ite_true, push_ok _ _ _ pushed]
    · simp [List.getElem?_set_ne (Ne.symm atTarget), atTarget]
  · rename_i outOfBounds
    cases Result.ok_injective write
    refine ⟨rfl, ?_⟩
    intro dest
    have impossible : ¬ (dest = target.val ∧ dest < e.val.length) := by
      rintro ⟨rfl, lt⟩
      exact outOfBounds (by simpa only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val] using lt)
    simp [incomingPushSw, impossible]

private theorem scan_incoming_arms_sw {before after : IncomingEdges} {pred : Usize}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {cursor : Usize}
    (run : opt.rewrite.in_edges_loop1_loop0 before pred arms cursor = ok after) :
    after.val.length = before.val.length ∧
      ∀ dest, incomingAt after dest =
        incomingAt before dest ++ (arms.val.drop cursor.val).flatMap
          (incomingPushSw before.val.length dest (UScalar.cast .U32 pred)) := by
  let expected := fun dest => incomingAt before dest ++ (arms.val.drop cursor.val).flatMap
    (incomingPushSw before.val.length dest (UScalar.cast .U32 pred))
  unfold opt.rewrite.in_edges_loop1_loop0 at run
  refine Extracted.loop_partial _
    (fun (current, index) => current.val.length = before.val.length ∧
      ∀ dest, incomingAt current dest ++ (arms.val.drop index.val).flatMap
        (incomingPushSw before.val.length dest (UScalar.cast .U32 pred)) = expected dest)
    (fun result => result.val.length = before.val.length ∧
      ∀ dest, incomingAt result dest = expected dest) ?_ _ ⟨rfl, fun _ => rfl⟩ _ run
  rintro ⟨current, index⟩ ⟨width, prior⟩
  constructor
  · intro result finished
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok, lift, bind_ok] at finished
    · rename_i stopped
      cases Result.ok_injective finished
      have full : arms.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using stopped)
      exact ⟨width, fun dest => by simpa [List.drop_eq_nil_of_le full] using prior dest⟩
  · rintro ⟨following, later⟩ step
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at step
    split at step
    · simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨⟨arm, target⟩, read, step⟩ := step
      change Std.bind (if UScalar.cast .Usize target < current.len then _ else _) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨pushed, written, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨next, bumped, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨inside, readArm⟩ := vidx_ok _ _ _ read
      obtain ⟨keptWidth, wroteEdges⟩ := push_incoming_sw written
      refine ⟨keptWidth.trans width, ?_⟩
      intro dest
      have earlier := prior dest
      rw [List.drop_eq_getElem_cons inside, ← readArm, List.flatMap_cons] at earlier
      rw [wroteEdges, width, List.append_assoc, add1_ok _ _ bumped]
      exact earlier
    · simp at step

private theorem allocate_incoming_sw {blocks : alloc.vec.Vec ssa.SsaBlock}
    {before after : IncomingEdges} {cursor : Usize}
    (width : before.val.length = cursor.val)
    (inside : cursor.val ≤ blocks.val.length)
    (empty : ∀ row ∈ before.val, row.val = [])
    (run : opt.rewrite.in_edges_loop0 blocks before cursor = ok after) :
    after.val.length = blocks.val.length ∧ ∀ row ∈ after.val, row.val = [] := by
  unfold opt.rewrite.in_edges_loop0 at run
  refine Extracted.loop_partial _
    (fun (rows, position) => rows.val.length = position.val ∧ position.val ≤ blocks.val.length ∧
      ∀ row ∈ rows.val, row.val = [])
    (fun result => result.val.length = blocks.val.length ∧
      ∀ row ∈ result.val, row.val = []) ?_ _ ⟨width, inside, empty⟩ _ run
  rintro ⟨rows, position⟩ ⟨length, inside, allEmpty⟩
  constructor
  · intro result done
    simp only [opt.rewrite.in_edges_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i stopped
      cases Result.ok_injective done
      have full : blocks.val.length ≤ position.val := Nat.le_of_not_gt (by simpa using stopped)
      exact ⟨by omega, allEmpty⟩
  · rintro ⟨result, next⟩ step
    simp only [opt.rewrite.in_edges_loop0.body] at step
    split at step
    · rename_i bounded
      rw [bind_eq_ok] at step
      obtain ⟨extended, push, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨position', bump, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have active : position.val < blocks.val.length := by simpa using bounded
      have content := push_ok _ _ _ push
      change extended.val.length = position'.val ∧ position'.val ≤ blocks.val.length ∧
        ∀ row ∈ extended.val, row.val = []
      rw [content, List.length_append, List.length_singleton, add1_ok _ _ bump, length]
      refine ⟨rfl, by omega, ?_⟩
      intro row member
      rcases List.mem_append.mp member with old | fresh
      · exact allEmpty row old
      · cases List.mem_singleton.mp fresh
        rfl
    · simp at step

private theorem empty_arm_scratch_sw {before after : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId)) before 0#usize
      (0#u32, 0#u32) = ok after) :
    after = alloc.vec.Vec.new _ := by
  have spec := alloc.vec.Vec.resize_spec (BuiltinClone (U32 × ssa.BlockId)) before
    0#usize (0#u32, 0#u32) rfl
  rw [run] at spec
  apply alloc.vec.Vec.ext
  simpa [List.resize] using ((WP.spec_ok after).mp spec)

private theorem same_pred_index_sw {blocks : alloc.vec.Vec ssa.SsaBlock} {idx : Usize}
    (block : idx.val < blocks.val.length) (fit : blocks.val.length ≤ 2 ^ 32) :
    (UScalar.cast .U32 idx).val = idx.val := by
  have inside : idx.val < 4294967296 := block.trans_le fit
  simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt inside]

private theorem add_incoming_block_sw {blocks : alloc.vec.Vec ssa.SsaBlock}
    {idx : Usize} {block : ssa.SsaBlock} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    {edges next : IncomingEdges}
    (fit : blocks.val.length ≤ 2 ^ 32)
    (found : blocks.val[idx.val]? = some block)
    (listed : opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (width : edges.val.length = blocks.val.length)
    (prior : ∀ dest edge, edge ∈ incomingAt edges dest ↔ IncomingOrigin blocks.val idx.val dest edge)
    (appended : ∀ dest, incomingAt next dest =
      incomingAt edges dest ++ arms.val.flatMap
        (incomingPushSw edges.val.length dest (UScalar.cast .U32 idx))) :
    ∀ dest edge, edge ∈ incomingAt next dest ↔ IncomingOrigin blocks.val (idx.val + 1) dest edge := by
  have predAt := same_pred_index_sw (List.getElem?_eq_some_iff.mp found).1 fit
  intro dest edge
  rw [appended, List.mem_append, prior]
  constructor
  · rintro (⟨destIn, earlier, source⟩ | fresh)
    · exact ⟨destIn, by omega, source⟩
    · obtain ⟨⟨arm, target⟩, recorded, fresh⟩ := List.mem_flatMap.mp fresh
      unfold incomingPushSw at fresh
      split at fresh
      · rename_i atTarget
        have eq := List.mem_singleton.mp fresh
        subst edge
        exact ⟨atTarget.2.trans_le width.le, by simp [predAt], block, target,
          by simpa only [predAt] using found, atTarget.1.symm, arms, listed, recorded⟩
      · simp at fresh
  · rintro ⟨destIn, cursor, old, target, oldAt, sameDest, emitted⟩
    by_cases earlier : edge.1.val < idx.val
    · exact .inl ⟨destIn, earlier, old, target, oldAt, sameDest, emitted⟩
    · have here : edge.1.val = idx.val := by omega
      have same : old = block := by rw [here, found] at oldAt; exact (Option.some.inj oldAt).symm
      subst old
      obtain ⟨actual, actualRun, member⟩ := emitted
      cases Result.ok_injective (listed.symm.trans actualRun)
      refine .inr (List.mem_flatMap.mpr ⟨(edge.2, target), member, ?_⟩)
      have predEq : edge.1 = UScalar.cast .U32 idx := UScalar.eq_of_val_eq (here.trans predAt.symm)
      have sameEdge : edge = (UScalar.cast .U32 idx, edge.2) := Prod.ext predEq rfl
      unfold incomingPushSw
      rw [ite_eq_left ⟨sameDest.symm, width.symm ▸ destIn⟩]
      exact List.mem_singleton.mpr sameEdge

private theorem push_entry_sw {count dest : Nat} {pred : U32} {arm : U32 × ssa.BlockId}
    {e : U32 × U32} (h : e ∈ incomingPushSw count dest pred arm) : e = (pred, arm.1) := by
  unfold incomingPushSw at h
  split at h
  · exact List.mem_singleton.mp h
  · simp at h

/-- Distinct arm numbers give distinct incoming entries, even when several arms of one
predecessor reach the same destination. -/
private theorem flatMap_push_nodup_sw (count dest : Nat) (pred : U32) :
    ∀ arms : List (U32 × ssa.BlockId), (arms.map Prod.fst).Nodup →
      (arms.flatMap (incomingPushSw count dest pred)).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, flatMap_push_nodup_sw count dest pred rest h.2, ?_⟩
    · unfold incomingPushSw
      split <;> simp
    · intro x hx y hy same
      subst same
      rw [push_entry_sw hx] at hy
      obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      have hyb := push_entry_sw hy
      exact h.1 (List.mem_map.mpr ⟨b, hb, (Prod.mk.inj hyb).2.symm⟩)

private theorem no_duplicate_appends_sw {blocks : alloc.vec.Vec ssa.SsaBlock}
    {idx : Usize} {block : ssa.SsaBlock} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    {edges next : IncomingEdges} (fit : blocks.val.length ≤ 2 ^ 32)
    (found : blocks.val[idx.val]? = some block)
    (listed : opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (prior : ∀ dest edge, edge ∈ incomingAt edges dest ↔ IncomingOrigin blocks.val idx.val dest edge)
    (distinct : ∀ dest, (incomingAt edges dest).Nodup)
    (appended : ∀ dest, incomingAt next dest =
      incomingAt edges dest ++ arms.val.flatMap
        (incomingPushSw edges.val.length dest (UScalar.cast .U32 idx))) :
    ∀ dest, (incomingAt next dest).Nodup := by
  intro dest
  rw [appended]
  refine List.nodup_append.mpr ⟨distinct dest,
    flatMap_push_nodup_sw _ _ _ _ (arms_numbers_nodup listed), ?_⟩
  intro older oldMember edge edgeMember same
  subst edge
  have priorIndex := ((prior dest older).mp oldMember).2.1
  obtain ⟨⟨arm, target⟩, _, emitted⟩ := List.mem_flatMap.mp edgeMember
  unfold incomingPushSw at emitted
  split at emitted
  · obtain rfl := List.mem_singleton.mp emitted
    have predAt := same_pred_index_sw (List.getElem?_eq_some_iff.mp found).1 fit
    change (UScalar.cast .U32 idx).val < idx.val at priorIndex
    omega
  · simp at emitted

private theorem scan_incoming_blocks_sw {blocks : alloc.vec.Vec ssa.SsaBlock}
    {before after : IncomingEdges} {cursor : Usize} {scratch : alloc.vec.Vec (U32 × ssa.BlockId)}
    (fit : blocks.val.length ≤ 2 ^ 32)
    (width : before.val.length = blocks.val.length)
    (prior : ∀ dest edge, edge ∈ incomingAt before dest ↔
      IncomingOrigin blocks.val cursor.val dest edge)
    (distinct : ∀ dest, (incomingAt before dest).Nodup)
    (ran : ∀ i block, i < cursor.val → blocks.val[i]? = some block →
      ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (run : opt.rewrite.in_edges_loop1 blocks before cursor scratch = ok after) :
    after.val.length = blocks.val.length ∧ (∀ dest, (incomingAt after dest).Nodup) ∧
      (∀ dest edge, edge ∈ incomingAt after dest ↔
        IncomingOrigin blocks.val blocks.val.length dest edge) ∧
      ∀ block ∈ blocks.val, ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms := by
  unfold opt.rewrite.in_edges_loop1 at run
  refine Extracted.loop_partial _
    (fun (current, index, _) => current.val.length = blocks.val.length ∧
      (∀ dest, (incomingAt current dest).Nodup) ∧
      (∀ dest edge, edge ∈ incomingAt current dest ↔ IncomingOrigin blocks.val index.val dest edge) ∧
      ∀ i block, i < index.val → blocks.val[i]? = some block →
        ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (fun result => result.val.length = blocks.val.length ∧ (∀ dest, (incomingAt result dest).Nodup) ∧
      (∀ dest edge, edge ∈ incomingAt result dest ↔
        IncomingOrigin blocks.val blocks.val.length dest edge) ∧
      ∀ block ∈ blocks.val, ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    ?_ _ ⟨width, distinct, prior, ran⟩ _ run
  rintro ⟨current, index, arms⟩ ⟨width, distinct, prior, ran⟩
  constructor
  · intro result done
    simp only [opt.rewrite.in_edges_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i stopped
      cases Result.ok_injective done
      have full : blocks.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using stopped)
      refine ⟨width, distinct, fun dest edge => (prior dest edge).trans ?_, ?_⟩
      · unfold IncomingOrigin
        constructor
        · rintro ⟨inRange, _, block, target, found, same, member⟩
          exact ⟨inRange, (List.getElem?_eq_some_iff.mp found).1, block, target, found, same, member⟩
        · rintro ⟨inRange, sourceIn, source⟩
          exact ⟨inRange, sourceIn.trans_le full, source⟩
      · intro block member
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
        exact ran i _ (by omega) (List.getElem?_eq_getElem hi)
  · rintro ⟨following, later, newArms⟩ step
    simp only [opt.rewrite.in_edges_loop1.body] at step
    split at step
    · simp only [bind_eq_ok] at step
      obtain ⟨scratch, cleared, block, read, actual, listed, next, inserted, index', bumped, step⟩ := step
      obtain ⟨rfl, rest⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      rw [empty_arm_scratch_sw cleared] at listed
      obtain ⟨inside, contents⟩ := vidx_ok _ _ _ read
      have found : blocks.val[index.val]? = some block :=
        (List.getElem?_eq_getElem inside).trans (congrArg some contents.symm)
      obtain ⟨sameWidth, actualWrites⟩ := scan_incoming_arms_sw inserted
      have appended := fun dest => by
        simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using actualWrites dest
      have origins := add_incoming_block_sw fit found listed width prior appended
      have unique := no_duplicate_appends_sw fit found listed prior distinct appended
      have hidx := add1_ok _ _ bumped
      refine ⟨sameWidth.trans width, unique, by simpa only [hidx] using origins, ?_⟩
      intro i b hi hb
      rw [hidx] at hi
      by_cases here : i = index.val
      · subst here
        rw [found] at hb
        cases hb
        exact ⟨actual, listed⟩
      · exact ran i b (by omega) hb
    · simp at step

private theorem production_incoming_edges_core {f : ssa.SsaFunction} {edges : IncomingEdges}
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (run : opt.rewrite.in_edges f = ok edges) :
    edges.val.length = f.blocks.val.length ∧ (∀ dest, (incomingAt edges dest).Nodup) ∧
      (∀ dest edge, edge ∈ incomingAt edges dest ↔
        IncomingOrigin f.blocks.val f.blocks.val.length dest edge) ∧
      ∀ block ∈ f.blocks.val, ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms := by
  unfold opt.rewrite.in_edges at run
  rw [bind_eq_ok] at run
  obtain ⟨empty, allocated, scanned⟩ := run
  obtain ⟨width, noEdges⟩ := allocate_incoming_sw rfl (Nat.zero_le _) (by
    change ∀ row ∈ ([] : List (alloc.vec.Vec (U32 × U32))), row.val = []
    simp) allocated
  have noInput (dest : Nat) : incomingAt empty dest = [] := by
    unfold incomingAt
    cases found : empty.val[dest]? with
    | none => rfl
    | some row => exact noEdges row (List.mem_of_getElem? found)
  apply scan_incoming_blocks_sw fit width _ _ _ scanned
  · intro dest edge
    simp [noInput, IncomingOrigin]
  · intro dest
    simp [noInput]
  · intro i block hi
    simp at hi

/-- The extracted incoming-edge table lists exactly the source terminator arms, indexed by
their destinations, with no duplicate entry. No switch-free premise. -/
theorem production_incoming_edges_all {f : ssa.SsaFunction} {edges : IncomingEdges}
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (run : opt.rewrite.in_edges f = ok edges) :
    edges.val.length = f.blocks.val.length ∧ (∀ dest, (incomingAt edges dest).Nodup) ∧
      ∀ dest edge, edge ∈ incomingAt edges dest ↔
        IncomingOrigin f.blocks.val f.blocks.val.length dest edge :=
  let r := production_incoming_edges_core fit run
  ⟨r.1, r.2.1, r.2.2.1⟩

/-- A successful `in_edges` ran `term_arms` successfully on every block. -/
theorem in_edges_term_arms {f : ssa.SsaFunction} {edges : IncomingEdges}
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (run : opt.rewrite.in_edges f = ok edges) :
    ∀ block ∈ f.blocks.val, ∃ arms, opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms :=
  (production_incoming_edges_core fit run).2.2.2

/-- Every block's verifier target list fits a `usize` vector after a DCE selection. -/
theorem term_targets_fit {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32) :
    ∀ block ∈ f.blocks.val, (termTargets block.term).length ≤ Usize.max := by
  intro block member
  obtain ⟨arms, run⟩ := in_edges_term_arms fit sel.incoming block member
  exact termTargets_small_all run

/-! ### Edge arguments -/

private theorem index_mut_ok_sw {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, back⟩, run, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).mp
    (alloc.vec.Vec.index_mut_usize_spec v i (by simpa using h))
  have run' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (x, back) := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    exact run
  obtain ⟨_, hx, hb⟩ := vidx_mut_ok _ _ _ _ run'
  rw [run', hx, hb]

/-- Switch case arithmetic as the extracted code performs it. -/
private theorem case_index {arm : U32} (four : 4 ≤ arm.val) :
    ∃ z : U32, arm - opt.ir.ARM_CASE0 = ok z ∧ z.val = arm.val - 4 ∧
      (UScalar.cast .Usize z).val = arm.val - 4 := by
  obtain ⟨z, hz, hzv, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).mp
    (UScalar.sub_spec (x := arm) (y := opt.ir.ARM_CASE0) (by rw [arm_case0_val]; exact four))
  have zi : z.val = arm.val - 4 := by rw [hzv, arm_case0_val]
  exact ⟨z, hz, zi, by rw [cast_usize, zi]⟩

theorem reference_arm_args_all {term : ssa.SsaTerm} {arm : U32} {dest : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, dest, args) ∈ referenceArmsAll term) :
    opt.ir.arm_args term arm = ok (some args) := by
  cases term
  case Jump =>
    simp [referenceArmsAll] at listed
    obtain ⟨rfl, _, rfl⟩ := listed
    simp [opt.ir.arm_args]
  case Branch =>
    simp [referenceArmsAll] at listed
    have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
    rcases listed with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [opt.ir.arm_args]
    · simp [opt.ir.arm_args, distinct]
  case Switch v kind cs d da =>
    simp only [referenceArmsAll] at listed
    split at listed
    · rename_i fits
      rcases List.mem_append.mp listed with listed | listed
      · obtain ⟨i, hi, same⟩ := List.mem_mapIdx.mp listed
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        have hv : (caseArm i).val = 4 + i := caseArm_val (by omega)
        have hne : caseArm i ≠ opt.ir.ARM_DEFAULT := caseArm_ne_default (k := i) (by omega)
        obtain ⟨z, hz, -, zc⟩ := case_index (arm := caseArm i) (by omega)
        have hge : caseArm i ≥ opt.ir.ARM_CASE0 := by
          show opt.ir.ARM_CASE0 ≤ caseArm i
          rw [UScalar.le_equiv, hv, arm_case0_val]
          omega
        have zi : (UScalar.cast .Usize z).val = i := by rw [zc, hv]; omega
        have hlt : UScalar.cast .Usize z < alloc.vec.Vec.len cs := by
          rw [UScalar.lt_equiv, zi]
          simpa using hi
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SwitchCase) cs
            (UScalar.cast .Usize z) = ok cs.val[i] := by
          rw [vec_index_ok cs _ (by rw [zi]; exact hi)]
          simp only [zi]
        simp only [opt.ir.arm_args]
        rw [if_neg hne, if_pos hge]
        refine (bind_eq_ok _ _ _).mpr ⟨z, hz, ?_⟩
        refine (bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize z, rfl, ?_⟩
        try dsimp only
        rw [if_pos hlt]
        refine (bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize z, rfl, ?_⟩
        refine (bind_eq_ok _ _ _).mpr ⟨cs.val[i], hidx, rfl⟩
      · have e := List.mem_singleton.mp listed
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp [opt.ir.arm_args]
    · cases listed
  all_goals simp [referenceArmsAll] at listed

theorem edge_arg_at_all {f : ssa.SsaFunction} {block : ssa.SsaBlock} {pred arm : U32}
    {index : Usize} {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {input : ssa.ValId}
    (atBlock : f.blocks.val[pred.val]? = some block)
    (listed : (arm, dest, args) ∈ referenceArmsAll block.term)
    (atInput : args.val[index.val]? = some input) :
    opt.rewrite.edge_arg f pred arm index = ok (some input) := by
  have atPred : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks (UScalar.cast .Usize pred) = ok block := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atBlock]
  have atArg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
        args index = ok input := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atInput]
  have bounded : index < alloc.vec.Vec.len args := by
    simpa using (List.getElem?_eq_some_iff.mp atInput).1
  simp only [opt.rewrite.edge_arg, lift, bind_ok, atPred, reference_arm_args_all listed,
    ite_eq_left bounded, atArg]

/-- Every argument selected by a destination's live-parameter mask is marked live, on any
normal arm (a `Switch` case or default included). -/
theorem edge_input_live_all {source target : ssa.SsaFunction}
    (selection : Selection source target) (locations : ProductionDefinitions source selection.defs)
    (fit : source.blocks.val.length ≤ 2 ^ 32)
    {pred arm index : U32} {dest : ssa.BlockId} {block destination : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {parameter input : ssa.ValId}
    (atBlock : source.blocks.val[pred.val]? = some block)
    (atDest : source.blocks.val[dest.val]? = some destination)
    (listed : (arm, dest, args) ∈ referenceArmsAll block.term)
    (atParameter : destination.params.val[index.val]? = some parameter)
    (atInput : args.val[index.val]? = some input)
    (needed : bmem selection.live parameter.val = true) :
    bmem selection.live input.val = true := by
  obtain ⟨width, _, origins⟩ := production_incoming_edges_all fit selection.incoming
  obtain ⟨arms, ran⟩ := in_edges_term_arms fit selection.incoming block
    (List.mem_of_getElem? atBlock)
  have destInside := (List.getElem?_eq_some_iff.mp atDest).1
  have member := (origins dest.val (pred, arm)).mpr
    ⟨destInside, (List.getElem?_eq_some_iff.mp atBlock).1, block, dest, atBlock, rfl,
      (lists_reference_arm_all ran).mpr ⟨args, listed⟩⟩
  have within : dest.val < selection.edges.val.length := width.symm ▸ destInside
  let incoming := selection.edges.val[dest.val]
  have rowAt : selection.edges.val[dest.val]? = some incoming :=
    List.getElem?_eq_getElem within
  exact live_parameter_input selection.exactLive (locations.param atDest atParameter) rowAt
    (by simpa only [incomingAt, rowAt, Option.map_some, Option.getD_some] using member)
    (edge_arg_at_all atBlock listed (by simpa only [BeamcProofs.Ssa.cast_usize] using atInput)) needed

/-! ### Terminator shapes and arm arguments, `Switch` included -/

def eraseCase (c : ssa.SwitchCase) : ssa.SwitchCase := { c with args := alloc.vec.Vec.new _ }

/-- Remove every vector a normal-edge sweep may change. -/
def termShapeAll : ssa.SsaTerm → ssa.SsaTerm
  | .Jump target _ => .Jump target (alloc.vec.Vec.new _)
  | .Branch cond yes _ no _ =>
    .Branch cond yes (alloc.vec.Vec.new _) no (alloc.vec.Vec.new _)
  | .Switch v kind cases d _ =>
    .Switch v kind (alloc.vec.Vec.from (cases.val.map eraseCase) (by simpa using cases.property)) d
      (alloc.vec.Vec.new _)
  | term => term

def armArgumentsAll (term : ssa.SsaTerm) (arm : U32) : Option (List ssa.ValId) :=
  match term with
  | .Jump _ values => if arm = opt.ir.ARM_JUMP then some values.val else none
  | .Branch _ _ ys _ ns =>
    if arm = opt.ir.ARM_THEN then some ys.val
    else if arm = opt.ir.ARM_ELSE then some ns.val else none
  | .Switch _ _ cases _ da =>
    if arm = opt.ir.ARM_DEFAULT then some da.val
    else if 4 ≤ arm.val then (cases.val[arm.val - 4]?).map (fun c => c.args.val)
    else none
  | _ => none

theorem termTargets_shape_all (t : ssa.SsaTerm) :
    termTargets (termShapeAll t) = termTargets t := by
  cases t
  case Switch v kind cs d da =>
    simp [termShapeAll, termTargets, eraseCase, Function.comp_def]
  all_goals rfl

/-- The arguments of a listed arm. -/
theorem reference_arm_arguments_all {term : ssa.SsaTerm} {arm : U32} {dest : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, dest, args) ∈ referenceArmsAll term) :
    armArgumentsAll term arm = some args.val := by
  cases term
  case Jump =>
    simp [referenceArmsAll] at listed
    obtain ⟨rfl, _, rfl⟩ := listed
    simp [armArgumentsAll]
  case Branch =>
    simp [referenceArmsAll] at listed
    have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
    rcases listed with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [armArgumentsAll]
    · simp [armArgumentsAll, distinct]
  case Switch v kind cs d da =>
    simp only [referenceArmsAll] at listed
    split at listed
    · rename_i fits
      rcases List.mem_append.mp listed with listed | listed
      · obtain ⟨i, hi, same⟩ := List.mem_mapIdx.mp listed
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        have hv : (caseArm i).val = 4 + i := caseArm_val (by omega)
        have four : 4 ≤ (caseArm i).val := by omega
        have idx : (caseArm i).val - 4 = i := by omega
        have hne : caseArm i ≠ opt.ir.ARM_DEFAULT := caseArm_ne_default (k := i) (by omega)
        simp only [armArgumentsAll, hne, four, idx, ↓reduceIte,
          List.getElem?_eq_getElem hi, Option.map_some]
      · have e := List.mem_singleton.mp listed
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp [armArgumentsAll]
    · cases listed
  all_goals simp [referenceArmsAll] at listed

private theorem filter_result_sw {before after : ssa.SsaTerm} {selected : U32} {mask : Slice Bool}
    {args : alloc.vec.Vec ssa.ValId} {write : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm}
    (read : opt.ir.arm_args_mut before selected = ok (some args, write))
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) :
    ∃ kept : alloc.vec.Vec ssa.ValId, after = write (some kept) ∧
      kept.val = selectArguments args.val mask.val args.val.length := by
  simp only [opt.rewrite.filter_edge_args, read, bind_ok] at run
  change Std.bind (opt.rewrite.filter args.deref mask) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨kept, selected, result⟩ := run
  refine ⟨kept, (Result.ok_injective result).symm, ?_⟩
  simpa only [BeamcProofs.Ssa.deref_val] using filter_arguments (args := args.deref) selected

private theorem no_arguments_to_filter_sw {before after : ssa.SsaTerm} {selected : U32}
    {mask : Slice Bool} (missing : opt.ir.arm_args_mut before selected = ok (none, fun _ => before))
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) : after = before := by
  simp only [opt.rewrite.filter_edge_args, missing, bind_ok] at run
  exact (Result.ok_injective run).symm

private theorem yes_ne_no_sw : opt.ir.ARM_THEN ≠ opt.ir.ARM_ELSE := by
  simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]

private theorem map_set_same {α β : Type} (f : α → β) (l : List α) (i : Nat) (a : α)
    (hi : i < l.length) (h : f a = f l[i]) : (l.set i a).map f = l.map f := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hk : i = k
  · subst hk
    rw [List.getElem?_set_self hi, List.getElem?_eq_getElem hi]
    simp [h]
  · rw [List.getElem?_set_ne hk]

/-- Rewriting one arm (of any terminator) preserves the terminator shape and every other
arm. The selected argument vector is exactly the production filter output. -/
theorem filter_reference_arm_all {before after : ssa.SsaTerm}
    {selected : U32} {mask : Slice Bool}
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) :
    termShapeAll after = termShapeAll before ∧ ∀ queried,
      armArgumentsAll after queried = (armArgumentsAll before queried).map
        (fun args => if queried = selected then selectArguments args mask.val args.length else args) := by
  cases before
  case Jump target args =>
    by_cases selectedJump : selected = opt.ir.ARM_JUMP
    · subst selected
      obtain ⟨kept, rfl, retained⟩ := filter_result_sw (args := args)
        (write := fun replacement => .Jump target (match replacement with
          | some value => value
          | none => args))
        (by
          simp only [opt.ir.arm_args_mut, eq_self, ite_true, Result.ok.injEq, Prod.mk.injEq, true_and]
          funext input
          cases input <;> rfl) run
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_JUMP <;> simp [armArgumentsAll, here, retained]
    · have same := no_arguments_to_filter_sw (by simp [opt.ir.arm_args_mut, selectedJump]) run
      subst after
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_JUMP
      · subst queried
        simp [armArgumentsAll, Ne.symm selectedJump]
      · simp [armArgumentsAll, here]
  case Branch cond yes ys no ns =>
    by_cases selectedYes : selected = opt.ir.ARM_THEN
    · subst selected
      obtain ⟨kept, rfl, retained⟩ := filter_result_sw (args := ys)
        (write := fun replacement => .Branch cond yes (match replacement with
          | some value => value
          | none => ys) no ns)
        (by
          simp only [opt.ir.arm_args_mut, eq_self, ite_true, Result.ok.injEq, Prod.mk.injEq, true_and]
          funext input
          cases input <;> rfl) run
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_THEN <;> simp [armArgumentsAll, here, retained]
    · by_cases selectedNo : selected = opt.ir.ARM_ELSE
      · subst selected
        obtain ⟨kept, rfl, retained⟩ := filter_result_sw (args := ns)
          (write := fun replacement => .Branch cond yes ys no (match replacement with
            | some value => value
            | none => ns))
          (by
            simp only [opt.ir.arm_args_mut, selectedYes, eq_self, ite_true, ite_false,
              Result.ok.injEq, Prod.mk.injEq, true_and]
            funext input
            cases input <;> rfl) run
        refine ⟨rfl, ?_⟩
        intro queried
        by_cases yes : queried = opt.ir.ARM_THEN
        · subst queried
          simp [armArgumentsAll, yes_ne_no_sw]
        · by_cases no : queried = opt.ir.ARM_ELSE <;>
            simp [armArgumentsAll, yes, no, selectedYes, retained]
      · have same := no_arguments_to_filter_sw
          (by simp [opt.ir.arm_args_mut, selectedYes, selectedNo]) run
        subst after
        refine ⟨rfl, ?_⟩
        intro queried
        by_cases here : queried = selected
        · simp [armArgumentsAll, here, selectedYes, selectedNo]
        · simp [here]
  case Switch v kind cs d da =>
    by_cases selDefault : selected = opt.ir.ARM_DEFAULT
    · subst selected
      obtain ⟨kept, rfl, retained⟩ := filter_result_sw (args := da)
        (write := fun replacement => .Switch v kind cs d (match replacement with
          | some value => value
          | none => da))
        (by
          simp only [opt.ir.arm_args_mut, eq_self, ite_true, Result.ok.injEq, Prod.mk.injEq, true_and]
          funext input
          cases input <;> rfl) run
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_DEFAULT
      · subst queried
        simp [armArgumentsAll, retained]
      · simp [armArgumentsAll, here]
    · by_cases selCase : 4 ≤ selected.val ∧ selected.val - 4 < cs.val.length
      · obtain ⟨four, inside⟩ := selCase
        obtain ⟨z, hz, zv, zc⟩ := case_index four
        have hge : selected ≥ opt.ir.ARM_CASE0 := by
          show opt.ir.ARM_CASE0 ≤ selected
          rw [UScalar.le_equiv, arm_case0_val]
          exact four
        have jin : (UScalar.cast .Usize z).val < cs.val.length := by rw [zc]; exact inside
        have hlt : UScalar.cast .Usize z < alloc.vec.Vec.len cs := by
          rw [UScalar.lt_equiv]
          simpa using jin
        have hmut := index_mut_ok_sw cs (UScalar.cast .Usize z) jin
        obtain ⟨kept, rfl, retained⟩ := filter_result_sw (args := cs.val[(UScalar.cast .Usize z).val].args)
          (write := fun replacement => .Switch v kind
            (cs.set (UScalar.cast .Usize z) { cs.val[(UScalar.cast .Usize z).val] with
              args := match replacement with
                | some value => value
                | none => cs.val[(UScalar.cast .Usize z).val].args }) d da)
          (by
            simp only [opt.ir.arm_args_mut]
            rw [if_neg selDefault, if_pos hge]
            refine (bind_eq_ok _ _ _).mpr ⟨z, hz, ?_⟩
            refine (bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize z, rfl, ?_⟩
            try dsimp only
            rw [if_pos hlt]
            refine (bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize z, rfl, ?_⟩
            refine (bind_eq_ok _ _ _).mpr ⟨_, hmut, ?_⟩
            refine congrArg ok (Prod.ext rfl ?_)
            funext input
            cases input <;> rfl) run
        refine ⟨?_, ?_⟩
        · simp only [termShapeAll]
          congr 1
          apply alloc.vec.Vec.ext
          simp only [alloc.vec.Vec.from_val, alloc.vec.Vec.set_val_eq]
          exact map_set_same _ _ _ _ jin rfl
        · intro queried
          simp only [armArgumentsAll]
          by_cases qD : queried = opt.ir.ARM_DEFAULT
          · subst qD
            have ne : opt.ir.ARM_DEFAULT ≠ selected := fun e => selDefault e.symm
            simp [ne]
          · by_cases qc : 4 ≤ queried.val
            · simp only [qD, qc, ↓reduceIte, alloc.vec.Vec.set_val_eq]
              by_cases atSel : (UScalar.cast .Usize z).val = queried.val - 4
              · have qs : queried = selected := UScalar.eq_of_val_eq (by omega)
                subst qs
                rw [← atSel, List.getElem?_set_self jin, List.getElem?_eq_getElem jin]
                simp [retained]
              · have qs : queried ≠ selected := fun e => atSel (by rw [e, zc])
                rw [List.getElem?_set_ne atSel]
                cases cs.val[queried.val - 4]? <;> simp [qs]
            · simp [qD, qc]
      · have notCase : ¬ (4 ≤ selected.val ∧ selected.val - 4 < cs.val.length) := selCase
        have missing : opt.ir.arm_args_mut (.Switch v kind cs d da) selected =
            ok (none, fun _ => .Switch v kind cs d da) := by
          simp only [opt.ir.arm_args_mut]
          rw [if_neg selDefault]
          by_cases four : 4 ≤ selected.val
          · have hge : selected ≥ opt.ir.ARM_CASE0 := by
              show opt.ir.ARM_CASE0 ≤ selected
              rw [UScalar.le_equiv, arm_case0_val]
              exact four
            obtain ⟨z, hz, zv, zc⟩ := case_index four
            have hnlt : ¬ UScalar.cast .Usize z < alloc.vec.Vec.len cs := by
              rw [UScalar.lt_equiv]
              have : cs.val.length ≤ selected.val - 4 := Nat.le_of_not_lt (fun h => notCase ⟨four, h⟩)
              have hn : ¬ (UScalar.cast .Usize z).val < cs.val.length := by rw [zc]; omega
              simpa using hn
            rw [if_pos hge]
            refine (bind_eq_ok _ _ _).mpr ⟨z, hz, ?_⟩
            refine (bind_eq_ok _ _ _).mpr ⟨UScalar.cast .Usize z, rfl, ?_⟩
            try dsimp only
            rw [if_neg hnlt]
          · have hnge : ¬ selected ≥ opt.ir.ARM_CASE0 := by
              show ¬ opt.ir.ARM_CASE0 ≤ selected
              rw [UScalar.le_equiv, arm_case0_val]
              exact four
            rw [if_neg hnge]
        have same := no_arguments_to_filter_sw missing run
        subst after
        refine ⟨rfl, ?_⟩
        intro queried
        by_cases here : queried = selected
        · subst here
          have none_ : armArgumentsAll (.Switch v kind cs d da) queried = none := by
            simp only [armArgumentsAll, selDefault, ↓reduceIte]
            split
            · rename_i four
              rw [List.getElem?_eq_none (Nat.le_of_not_lt (fun h => notCase ⟨four, h⟩))]
              rfl
            · rfl
          rw [none_]
          rfl
        · simp [here]
  all_goals
    have same := no_arguments_to_filter_sw rfl run
    subst after
    exact ⟨rfl, fun _ => rfl⟩

/-! ### The edge sweep (copied from `EdgeSweep`, switch-general) -/

def shapesAll (blocks : Blocks) : List ssa.SsaTerm :=
  blocks.val.map (termShapeAll ∘ ssa.SsaBlock.term)

def argumentsAllAt (blocks : Blocks) (pred : Nat) (arm : U32) : Option (List ssa.ValId) :=
  blocks.val[pred]?.bind fun block => armArgumentsAll block.term arm

private theorem sweptArm_append_sw {visited : List (U32 × U32)} {pred : Nat}
    {index arm written : U32} :
    sweptArm (visited ++ [(index, written)]) pred arm =
      (sweptArm visited pred arm || (index.val == pred && written == arm)) := by
  simp [sweptArm, List.any_append]

private def EdgeSweepAll (initial current : Blocks) (mask : List Bool)
    (visited : List (U32 × U32)) : Prop :=
  shapesAll current = shapesAll initial ∧
  ∀ pred arm, argumentsAllAt current pred arm = if sweptArm visited pred arm then
    (argumentsAllAt initial pred arm).map (fun args => selectArguments args mask args.length)
  else argumentsAllAt initial pred arm

private theorem edge_sweep_step_sw {initial current : Blocks} {mask : Slice Bool}
    {visited : List (U32 × U32)} {index arm : U32} {old : ssa.SsaBlock} {term : ssa.SsaTerm}
    (prior : EdgeSweepAll initial current mask.val visited) (fresh : (index, arm) ∉ visited)
    (inside : index.val < current.val.length) (read : current.val[index.val]? = some old)
    (run : opt.rewrite.filter_edge_args old.term arm mask = ok term) :
    EdgeSweepAll initial (current.set (UScalar.cast .Usize index) { old with term })
      mask.val (visited ++ [(index, arm)]) := by
  classical
  obtain ⟨shape, readArgs⟩ := filter_reference_arm_all run
  constructor
  · unfold shapesAll
    simp only [alloc.vec.Vec.set_val_eq, cast_usize, List.map_set, Function.comp_apply, shape]
    have oldAt : current.val[index.val] = old :=
      (List.getElem?_eq_some_iff.mp read).2
    have mappedInside : index.val < (current.val.map (termShapeAll ∘ ssa.SsaBlock.term)).length :=
      by simpa only [List.length_map] using inside
    have mappedAt : (current.val.map (termShapeAll ∘ ssa.SsaBlock.term))[index.val]'mappedInside =
        termShapeAll old.term := by
      rw [List.getElem_map, oldAt]
      rfl
    rw [← mappedAt, List.set_getElem_self]
    exact prior.1
  · intro pred queried
    rw [sweptArm_append_sw]
    by_cases atPred : pred = index.val
    · subst pred
      have previous := prior.2 index.val queried
      simp only [argumentsAllAt, alloc.vec.Vec.set_val_eq, cast_usize,
        List.getElem?_set_self inside, Option.bind_some, read] at previous ⊢
      change armArgumentsAll term queried = _
      rw [readArgs, previous]
      by_cases atArm : queried = arm
      · subst queried
        have unseen : sweptArm visited index.val arm = false := by
          cases wasSeen : sweptArm visited index.val arm with
          | false => rfl
          | true =>
            obtain ⟨⟨seen, tag⟩, member, same⟩ := List.any_eq_true.mp wasSeen
            simp only [Bool.and_eq_true, beq_iff_eq] at same
            obtain ⟨indexEq, tagEq⟩ := same
            cases (UScalar.eq_of_val_eq indexEq : seen = index)
            subst tag
            exact (fresh member).elim
        simp [unseen]
      · simp [atArm, Ne.symm atArm]
    · simp only [argumentsAllAt, alloc.vec.Vec.set_val_eq, cast_usize,
        List.getElem?_set_ne (Ne.symm atPred)]
      simpa [argumentsAllAt, Ne.symm atPred] using prior.2 pred queried

private theorem new_edge_is_fresh_sw {edges : List (U32 × U32)} {cursor : Nat}
    (distinct : edges.Nodup) (inside : cursor < edges.length) :
    edges[cursor] ∉ edges.take cursor := by
  have visited := (List.take_sublist (cursor + 1) edges).nodup distinct
  rw [List.take_succ_eq_append_getElem inside] at visited
  intro earlier
  exact (List.nodup_append.mp visited).2.2 _ earlier _ (by simp) rfl

/-- The real incoming-arm loop filters exactly the edges in the selected destination row,
on any terminators. Every other argument and the terminator shapes stay intact. -/
theorem filter_incoming_row_all {before after : Blocks} {mask : alloc.vec.Vec Bool}
    {edges : alloc.vec.Vec (U32 × U32)} (distinct : edges.val.Nodup)
    (run : opt.rewrite.dce_loop4_loop2 before mask edges 0#usize = ok after) :
    shapesAll after = shapesAll before ∧ ∀ pred arm,
      argumentsAllAt after pred arm = if sweptArm edges.val pred arm then
        (argumentsAllAt before pred arm).map (fun args => selectArguments args mask.val args.length)
      else argumentsAllAt before pred arm := by
  classical
  unfold opt.rewrite.dce_loop4_loop2 at run
  refine Extracted.loop_partial _
    (fun (current, cursor) => EdgeSweepAll before current mask.val (edges.val.take cursor.val))
    (fun result => EdgeSweepAll before result mask.val edges.val) ?_ _ ?_ _ run
  swap
  · exact ⟨rfl, by intro pred arm; simp [sweptArm]⟩
  rintro ⟨current, cursor⟩ earlier
  constructor
  · intro result done
    simp only [opt.rewrite.dce_loop4_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      have passed : edges.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using finished)
      simpa only [List.take_of_length_le passed] using earlier
  · rintro ⟨next, index⟩ written
    simp only [opt.rewrite.dce_loop4_loop2.body] at written
    split at written
    · rw [bind_eq_ok] at written
      obtain ⟨⟨pred, arm⟩, edgeRead, written⟩ := written
      change (do
        let idx ← lift (UScalar.cast .Usize pred)
        let (block, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) current idx
        let term ← opt.rewrite.filter_edge_args block.term arm mask.deref
        let following ← cursor + 1#usize
        ok (cont (put { block with term }, following))) = ok (cont (next, index)) at written
      simp only [lift, bind_ok] at written
      rw [bind_eq_ok] at written
      obtain ⟨⟨old, save⟩, read, written⟩ := written
      obtain ⟨inside, atOld, rfl⟩ := vidx_mut_ok _ _ _ _ read
      change (do
        let term ← opt.rewrite.filter_edge_args old.term arm mask.deref
        let following ← cursor + 1#usize
        ok (cont (current.set (UScalar.cast .Usize pred) { old with term }, following))) =
          ok (cont (next, index)) at written
      rw [bind_eq_ok] at written
      obtain ⟨term, filtered, written⟩ := written
      rw [bind_eq_ok] at written
      obtain ⟨cursor', bumped, written⟩ := written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective written))
      obtain ⟨edgeInside, edgeAt⟩ := vidx_ok _ _ _ edgeRead
      have currentAt : current.val[pred.val]? = some old := by
        simpa only [cast_usize] using
          (List.getElem?_eq_getElem inside).trans (congrArg some atOld.symm)
      have currentBound : pred.val < current.val.length := by simpa only [cast_usize] using inside
      have fresh := new_edge_is_fresh_sw distinct edgeInside
      rw [← edgeAt] at fresh
      change EdgeSweepAll before _ mask.val (edges.val.take cursor'.val)
      rw [add1_ok _ _ bumped, List.take_succ_eq_append_getElem edgeInside, ← edgeAt]
      simpa only [deref_val] using edge_sweep_step_sw (mask := mask.deref)
        (by simpa only [deref_val] using earlier) fresh currentBound currentAt filtered
    · simp at written

/-! ### The parameter sweep (copied from `ParameterSweep`, switch-general) -/

private def parametersAtSw (blocks : Blocks) (index : Nat) : Option (List ssa.ValId) :=
  blocks.val[index]?.map (·.params.val)

private theorem param_update_frame_sw {blocks : Blocks} {cursor : Usize}
    {old : ssa.SsaBlock} (inside : cursor.val < blocks.val.length)
    (read : old = blocks.val[cursor.val]) (params : alloc.vec.Vec ssa.ValId) :
    let updated := blocks.set cursor { old with params }
    shapesAll updated = shapesAll blocks ∧
      (∀ pred arm, argumentsAllAt updated pred arm = argumentsAllAt blocks pred arm) ∧
      (∀ i, cursor.val ≠ i → parametersAtSw updated i = parametersAtSw blocks i) := by
  constructor
  · simp only [shapesAll, alloc.vec.Vec.set_val_eq, List.map_set, Function.comp_apply]
    have bound : cursor.val < (shapesAll blocks).length := by simpa [shapesAll] using inside
    have previous : (shapesAll blocks)[cursor.val]'bound = termShapeAll old.term := by
      simp only [shapesAll, List.getElem_map, ← read, Function.comp_apply]
    change (shapesAll blocks).set cursor.val (termShapeAll old.term) = shapesAll blocks
    rw [← previous, List.set_getElem_self]
  · refine ⟨?_, ?_⟩
    · intro pred arm
      by_cases same : cursor.val = pred
      · subst pred
        simp only [argumentsAllAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside,
          List.getElem?_eq_getElem inside, ← read, Option.bind_some]
      · simp only [argumentsAllAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne same]
    · intro i other
      simp only [parametersAtSw, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other]

private theorem sweptArm_iff_sw {f : ssa.SsaFunction} {edges : IncomingEdges}
    (origin : ∀ dest edge, edge ∈ incomingAt edges dest ↔
      IncomingOrigin f.blocks.val f.blocks.val.length dest edge)
    {pred : Nat} {block : ssa.SsaBlock} (read : f.blocks.val[pred]? = some block)
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (ran : opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    {arm : U32} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (numbered : (arm, target, args) ∈ referenceArmsAll block.term)
    (fit : f.blocks.val.length ≤ 2 ^ 32) (dest : Nat) (destInside : dest < f.blocks.val.length) :
    sweptArm (incomingAt edges dest) pred arm = true ↔ dest = target.val := by
  constructor
  · intro used
    obtain ⟨⟨i, a⟩, member, same⟩ := List.any_eq_true.mp used
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨index, tag⟩ := same
    subst a
    obtain ⟨_, _, found, destination, atFound, atDest, listed⟩ := (origin dest (i, arm)).mp member
    change f.blocks.val[i.val]? = some found at atFound
    rw [index, read] at atFound
    cases Option.some.inj atFound
    obtain ⟨values, atArm⟩ := (lists_reference_arm_all ran).mp listed
    rw [reference_arm_destination_all atArm numbered] at atDest
    exact atDest.symm
  · intro same
    have within := (List.getElem?_eq_some_iff.mp read).1
    have bound : pred < 2 ^ UScalarTy.U32.numBits := by
      change pred < 2 ^ 32
      omega
    let i : U32 := UScalar.ofNatCore pred bound
    have index : i.val = pred := UScalar.ofNatCore_val_eq bound
    refine List.any_eq_true.mpr ⟨(i, arm), (origin _ _).mpr ?_, ?_⟩
    · refine ⟨destInside, by simpa only [index] using within, block, target, ?_, same.symm, ?_⟩
      · change f.blocks.val[i.val]? = some block
        rwa [index]
      · exact (lists_reference_arm_all ran).mpr ⟨args, numbered⟩
    · simp [index]

/-- A numbered normal edge (of any terminator) with its original parameter row. -/
structure NormalArmAll (f : ssa.SsaFunction) where
  pred : Nat
  predecessor : ssa.SsaBlock
  predAt : f.blocks.val[pred]? = some predecessor
  arm : U32
  dest : ssa.BlockId
  args : alloc.vec.Vec ssa.ValId
  listed : (arm, dest, args) ∈ referenceArmsAll predecessor.term
  destination : ssa.SsaBlock
  destAt : f.blocks.val[dest.val]? = some destination

abbrev usesMaskAll {f : ssa.SsaFunction} (live : opt.util.BitSet) (query : NormalArmAll f) : Prop :=
  query.destination.params.val.any (fun id => !bmem live id.val) = true

/-- The parameter pass preserves each control instruction except for its normal edge
arguments, on any terminators (`Switch` included). A destination's original parameter row
determines the argument mask, which is applied to every arm into that destination. -/
theorem parameter_sweep_all {source target : ssa.SsaFunction} (selection : Selection source target)
    (fit : source.blocks.val.length ≤ 2 ^ 32) :
    shapesAll target.blocks = shapesAll source.blocks ∧
      ∀ query : NormalArmAll source, argumentsAllAt target.blocks query.pred query.arm =
        if query.dest.val ≠ 0 ∧ usesMaskAll selection.live query
        then filteredAt selection.live query.destination.params.val
          (argumentsAllAt source.blocks query.pred query.arm)
        else argumentsAllAt source.blocks query.pred query.arm := by
  classical
  obtain ⟨_, unique, origins⟩ := production_incoming_edges_all fit selection.incoming
  have ranAll := in_edges_term_arms fit selection.incoming
  have stage := Extracted.InstDce.sweep_blocks selection.instructions
  have sweptShape : shapesAll selection.swept = shapesAll source.blocks := by
    apply List.ext_getElem?
    intro i
    simp only [shapesAll, List.getElem?_map]
    cases read : source.blocks.val[i]? with
    | none =>
      have absent : selection.swept.val[i]? = none :=
        List.getElem?_eq_none (stage.1 ▸ List.getElem?_eq_none_iff.mp read)
      simp [absent]
    | some block =>
      obtain ⟨next, atNext, same, _⟩ := stage.2 i block read
      rw [atNext, Option.map_some, Option.map_some, same]
      rfl
  have sweptParams (i : Nat) :
      parametersAtSw selection.swept i = parametersAtSw source.blocks i := by
    unfold parametersAtSw
    cases read : source.blocks.val[i]? with
    | none =>
      have absent : selection.swept.val[i]? = none :=
        List.getElem?_eq_none (stage.1 ▸ List.getElem?_eq_none_iff.mp read)
      simp [absent]
    | some block =>
      obtain ⟨next, atNext, same, _⟩ := stage.2 i block read
      rw [atNext, Option.map_some, Option.map_some, same]
  have sweptArgs (query : NormalArmAll source) :
      argumentsAllAt selection.swept query.pred query.arm =
        argumentsAllAt source.blocks query.pred query.arm := by
    obtain ⟨next, atNext, same, _⟩ := stage.2 query.pred query.predecessor query.predAt
    simp only [argumentsAllAt, query.predAt, atNext, Option.bind_some]
    rw [same]
  let live := selection.live
  let expected (query : NormalArmAll source) (cursor : Nat) :=
    if query.dest.val ≠ 0 ∧ query.dest.val < cursor ∧ usesMaskAll live query
    then filteredAt live query.destination.params.val
      (argumentsAllAt source.blocks query.pred query.arm)
    else argumentsAllAt source.blocks query.pred query.arm
  let invariant (current : Blocks) (cursor : Nat) : Prop :=
    shapesAll current = shapesAll source.blocks ∧ 0 < cursor ∧
      (∀ i, cursor ≤ i → parametersAtSw current i = parametersAtSw source.blocks i) ∧
      ∀ query : NormalArmAll source,
        argumentsAllAt current query.pred query.arm = expected query cursor
  have noUpdate (query : NormalArmAll source) (cursor : Nat) (other : cursor ≠ query.dest.val) :
      expected query (cursor + 1) = expected query cursor := by
    have equiv : query.dest.val < cursor + 1 ↔ query.dest.val < cursor := by omega
    simp only [expected, equiv]
  have full := selection.parameters
  unfold opt.rewrite.dce_loop4 at full
  refine Extracted.loop_partial _
    (fun (current, cursor, _) => invariant current cursor.val)
    (fun output => shapesAll output = shapesAll source.blocks ∧
      ∀ query : NormalArmAll source, argumentsAllAt output query.pred query.arm =
        if query.dest.val ≠ 0 ∧ usesMaskAll live query then
          filteredAt live query.destination.params.val
            (argumentsAllAt source.blocks query.pred query.arm)
        else argumentsAllAt source.blocks query.pred query.arm) ?_ _ ?_ _ full
  swap
  · refine ⟨sweptShape, by simp, fun i _ => sweptParams i, ?_⟩
    intro query
    rw [sweptArgs]
    have unprocessed : ¬ (query.dest.val ≠ 0 ∧ query.dest.val < 1 ∧ usesMaskAll live query) := by
      omega
    change _ = expected query 1
    exact (ite_eq_right unprocessed).symm
  rintro ⟨current, cursor, flags⟩ ⟨sameShape, positive, unread, previous⟩
  have lengthEq : current.val.length = source.blocks.val.length := by
    simpa [shapesAll] using congrArg List.length sameShape
  constructor
  · intro output step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨dead, _, step⟩ := step
      cases dead <;> simp [bind_eq_ok] at step
    · rename_i finished
      cases Result.ok_injective step
      have reached : current.val.length ≤ cursor.val := by simpa using finished
      refine ⟨sameShape, ?_⟩
      intro query
      have inside := (List.getElem?_eq_some_iff.mp query.destAt).1
      have processed : query.dest.val < cursor.val := by omega
      simpa only [expected, processed, true_and] using previous query
  · rintro ⟨output, next, flags'⟩ step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rename_i started
      have inside : cursor.val < current.val.length := by simpa using started
      rw [bind_eq_ok] at step
      obtain ⟨dead, scan, step⟩ := step
      have atCurrent : current.val[cursor.val]? = some current.val[cursor.val] :=
        List.getElem?_eq_getElem inside
      have readCursor : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          current cursor = ok current.val[cursor.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atCurrent]
      have priorParams := unread cursor.val (Nat.le_refl _)
      have sameDestParams (query : NormalArmAll source) (same : cursor.val = query.dest.val) :
          current.val[cursor.val].params.val = query.destination.params.val := by
        dsimp [parametersAtSw] at priorParams
        have sourceRead : source.blocks.val[cursor.val]? = some query.destination := by
          rw [same]
          exact query.destAt
        rw [atCurrent, sourceRead] at priorParams
        exact Option.some.inj priorParams
      cases dead
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨following, bumped, rest⟩ := step
        have sameNext := ControlFlow.cont.inj (Result.ok_injective rest)
        simp only [Prod.mk.injEq] at sameNext
        obtain ⟨rfl, rfl, rfl⟩ := sameNext
        have nextAt := add1_ok _ _ bumped
        change invariant current following.val
        rw [nextAt]
        refine ⟨sameShape, by omega, fun i after => unread i (by omega), ?_⟩
        intro query
        rw [previous query]
        by_cases same : cursor.val = query.dest.val
        · have allLive := Extracted.InstDce.any_dead_parameter readCursor scan
          rw [sameDestParams query same] at allLive
          have notUsed : ¬ usesMaskAll live query := by
            change ¬ (query.destination.params.val.any (fun id => !bmem live id.val) = true)
            rw [← allLive]
            decide
          simp only [expected, notUsed, and_false, ite_false]
        · exact (noUpdate query _ same).symm
      · simp only [↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨block, put⟩, read, step⟩ := step
        obtain ⟨bounded, atBlock, rfl⟩ := vidx_mut_ok _ _ _ _ read
        let cleared := current.set cursor { block with params := alloc.vec.Vec.new ssa.ValId }
        change (do
          let empty ← alloc.vec.Vec.resize core.clone.CloneBool flags 0#usize false
          let (mask, params) ← opt.rewrite.dce_loop4_loop1 live empty 0#usize block.params
            (alloc.vec.Vec.new ssa.ValId)
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared cursor
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨empty, reset, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨⟨mask, params⟩, prune, step⟩ := step
        change (do
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared cursor
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨b, put⟩, reread, step⟩ := step
        obtain ⟨bounded', atCleared, rfl⟩ := vidx_mut_ok _ _ _ _ reread
        let rebound := cleared.set cursor { b with params }
        change (do
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 rebound mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨incoming, readEdges, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨updated, rewrite, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨following, bumped, rest⟩ := step
        have sameNext := ControlFlow.cont.inj (Result.ok_injective rest)
        simp only [Prod.mk.injEq] at sameNext
        obtain ⟨rfl, rfl, rfl⟩ := sameNext
        obtain ⟨rowBound, rowAt⟩ := vidx_ok _ _ _ readEdges
        have contents : incomingAt selection.edges cursor.val = incoming.val := by
          simp only [incomingAt, List.getElem?_eq_getElem rowBound, ← rowAt, Option.map_some,
            Option.getD_some]
        obtain ⟨firstShape, firstArgs, firstParams⟩ :=
          param_update_frame_sw bounded atBlock (alloc.vec.Vec.new ssa.ValId)
        obtain ⟨secondShape, secondArgs, secondParams⟩ :=
          param_update_frame_sw bounded' atCleared params
        have reboundShape : shapesAll rebound = shapesAll source.blocks :=
          secondShape.trans (firstShape.trans sameShape)
        obtain ⟨finalShape, finalArgs⟩ := filter_incoming_row_all
          (contents ▸ unique cursor.val) rewrite
        have finalParams :=
          Extracted.InstDce.edge_rewrite_projection (fun a => a.params.val) (fun _ _ => rfl) rewrite
        change invariant updated following.val
        rw [add1_ok _ _ bumped]
        refine ⟨finalShape.trans reboundShape, by omega, ?_, ?_⟩
        · intro i later
          have stable : parametersAtSw updated i = parametersAtSw rebound i := by
            simpa only [parametersAtSw, List.getElem?_map] using
              congrArg (fun rows : List (List ssa.ValId) => rows[i]?) finalParams
          rw [stable, secondParams i (by omega), firstParams i (by omega)]
          exact unread i (by omega)
        · intro query
          specialize finalArgs query.pred query.arm
          rw [secondArgs, firstArgs, ← contents, previous query] at finalArgs
          obtain ⟨arms, ran⟩ := ranAll query.predecessor (List.mem_of_getElem? query.predAt)
          have test := sweptArm_iff_sw origins query.predAt ran query.listed fit cursor.val
            (by omega)
          by_cases same : cursor.val = query.dest.val
          · have found := Extracted.InstDce.any_dead_parameter readCursor scan
            rw [sameDestParams query same] at found
            have used : usesMaskAll live query := found.symm
            have emptyMask : empty.val = [] := by
              have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool flags 0#usize false rfl
              rw [reset] at spec
              simpa [List.resize] using (WP.spec_ok empty).mp spec
            have sameParams : block.params.val = query.destination.params.val :=
              (congrArg (fun b : ssa.SsaBlock => b.params.val) atBlock).trans
                (sameDestParams query same)
            have maskBits := (parameter_keep_mask live block.params emptyMask prune).1
            rw [sameParams] at maskBits
            have notEntry : query.dest.val ≠ 0 := by omega
            have hit := test.mpr same
            rw [hit, ite_eq_left rfl, maskBits] at finalArgs
            have beforeMask : ¬ (query.dest.val ≠ 0 ∧ query.dest.val < cursor.val ∧
                usesMaskAll live query) := by omega
            have afterMask : query.dest.val ≠ 0 ∧ query.dest.val < cursor.val + 1 ∧
                usesMaskAll live query := ⟨notEntry, by omega, used⟩
            unfold expected at finalArgs ⊢
            rw [ite_eq_right beforeMask] at finalArgs
            rw [ite_eq_left afterMask]
            exact finalArgs
          · have missed : sweptArm (incomingAt selection.edges cursor.val) query.pred query.arm ≠ true :=
              fun hit => same (test.mp hit)
            simpa [missed, noUpdate query _ same] using finalArgs
    · simp at step

end BeamcProofs.Opt.Preserve
