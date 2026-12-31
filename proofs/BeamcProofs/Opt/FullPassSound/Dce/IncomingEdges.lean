import BeamcProofs.Opt.FullPassSound.Dce.Selection
import BeamcProofs.ScalarEval

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

abbrev IncomingEdges := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))

/-- Incoming normal edge occurrences at one destination index. -/
def incomingAt (edges : IncomingEdges) (dest : Nat) : List (U32 × U32) :=
  (edges.val[dest]?.map (·.val)).getD []

private def incomingPush (count dest : Nat) (pred : U32) (arm : U32 × ssa.BlockId) :
    List (U32 × U32) :=
  if dest = arm.2.val ∧ dest < count then [(pred, arm.1)] else []

private theorem push_incoming {e after : IncomingEdges} {pred : Usize} {arm : U32}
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
        incomingAt e dest ++ incomingPush e.val.length dest (UScalar.cast .U32 pred) (arm, target) := by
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
    unfold incomingAt incomingPush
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
    simp [incomingPush, impossible]

private theorem scan_incoming_arms {before after : IncomingEdges} {pred : Usize}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {cursor : Usize}
    (run : opt.rewrite.in_edges_loop1_loop0 before pred arms cursor = ok after) :
    after.val.length = before.val.length ∧
      ∀ dest, incomingAt after dest =
        incomingAt before dest ++ (arms.val.drop cursor.val).flatMap
          (incomingPush before.val.length dest (UScalar.cast .U32 pred)) := by
  let expected := fun dest => incomingAt before dest ++ (arms.val.drop cursor.val).flatMap
    (incomingPush before.val.length dest (UScalar.cast .U32 pred))
  unfold opt.rewrite.in_edges_loop1_loop0 at run
  refine Extracted.loop_partial _
    (fun (current, index) => current.val.length = before.val.length ∧
      ∀ dest, incomingAt current dest ++ (arms.val.drop index.val).flatMap
        (incomingPush before.val.length dest (UScalar.cast .U32 pred)) = expected dest)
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
      obtain ⟨keptWidth, wroteEdges⟩ := push_incoming written
      refine ⟨keptWidth.trans width, ?_⟩
      intro dest
      have earlier := prior dest
      rw [List.drop_eq_getElem_cons inside, ← readArm, List.flatMap_cons] at earlier
      rw [wroteEdges, width, List.append_assoc, add1_ok _ _ bumped]
      exact earlier
    · simp at step

private theorem allocate_incoming {blocks : alloc.vec.Vec ssa.SsaBlock}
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

/-- A normal arm enumerated by the same extracted helper that DCE calls. -/
def ListsArm (term : ssa.SsaTerm) (arm : U32) (target : ssa.BlockId) : Prop :=
  ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms ∧ (arm, target) ∈ arms.val

def IncomingOrigin (blocks : List ssa.SsaBlock) (cursor dest : Nat)
    (edge : U32 × U32) : Prop :=
  dest < blocks.length ∧ edge.1.val < cursor ∧
    ∃ block target, blocks[edge.1.val]? = some block ∧
      target.val = dest ∧ ListsArm block.term edge.2 target

private theorem empty_arm_scratch {before after : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId)) before 0#usize
      (0#u32, 0#u32) = ok after) :
    after = alloc.vec.Vec.new _ := by
  have spec := alloc.vec.Vec.resize_spec (BuiltinClone (U32 × ssa.BlockId)) before
    0#usize (0#u32, 0#u32) rfl
  rw [run] at spec
  apply alloc.vec.Vec.ext
  simpa [List.resize] using ((WP.spec_ok after).mp spec)

private theorem same_pred_index {blocks : alloc.vec.Vec ssa.SsaBlock} {idx : Usize}
    (block : idx.val < blocks.val.length) (fit : blocks.val.length ≤ 2 ^ 32) :
    (UScalar.cast .U32 idx).val = idx.val := by
  have inside : idx.val < 4294967296 := block.trans_le fit
  simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt inside]

private theorem add_incoming_block {blocks : alloc.vec.Vec ssa.SsaBlock}
    {idx : Usize} {block : ssa.SsaBlock} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    {edges next : IncomingEdges}
    (fit : blocks.val.length ≤ 2 ^ 32)
    (found : blocks.val[idx.val]? = some block)
    (listed : opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (width : edges.val.length = blocks.val.length)
    (prior : ∀ dest edge, edge ∈ incomingAt edges dest ↔ IncomingOrigin blocks.val idx.val dest edge)
    (appended : ∀ dest, incomingAt next dest =
      incomingAt edges dest ++ arms.val.flatMap
        (incomingPush edges.val.length dest (UScalar.cast .U32 idx))) :
    ∀ dest edge, edge ∈ incomingAt next dest ↔ IncomingOrigin blocks.val (idx.val + 1) dest edge := by
  have predAt := same_pred_index (List.getElem?_eq_some_iff.mp found).1 fit
  intro dest edge
  rw [appended, List.mem_append, prior]
  constructor
  · rintro (⟨destIn, earlier, source⟩ | fresh)
    · exact ⟨destIn, by omega, source⟩
    · obtain ⟨⟨arm, target⟩, recorded, fresh⟩ := List.mem_flatMap.mp fresh
      unfold incomingPush at fresh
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
      unfold incomingPush
      rw [ite_eq_left ⟨sameDest.symm, width.symm ▸ destIn⟩]
      exact List.mem_singleton.mpr sameEdge

/-- The reference bridge currently supports normal exits with zero, one or
two arms. The outgoing argument vectors stay attached to their arm numbers. -/
def referenceArms : ssa.SsaTerm → List (U32 × ssa.BlockId × alloc.vec.Vec ssa.ValId)
  | .Jump target args => [(opt.ir.ARM_JUMP, target, args)]
  | .Branch _ yes ys no ns => [(opt.ir.ARM_THEN, yes, ys), (opt.ir.ARM_ELSE, no, ns)]
  | _ => []

def noSwitch : ssa.SsaTerm → Prop
  | .Switch .. => False
  | _ => True

private theorem reference_arms_match {term : ssa.SsaTerm} (supported : noSwitch term)
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    arms.val = (referenceArms term).map (fun (arm, target, _) => (arm, target)) := by
  cases term <;> simp only [opt.ir.term_arms, referenceArms] at listed ⊢
  all_goals try (rw [← Result.ok_injective listed]; rfl)
  case Jump =>
    rw [push_ok _ _ _ listed]
    simp [opt.ir.ARM_JUMP]
  case Branch =>
    rw [bind_eq_ok] at listed
    obtain ⟨first, pushedFirst, pushedSecond⟩ := listed
    rw [push_ok _ _ _ pushedSecond, push_ok _ _ _ pushedFirst]
    simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE]
  case Switch => contradiction

private theorem one_source_no_duplicate {term : ssa.SsaTerm} (supported : noSwitch term)
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms)
    (count dest : Nat) (pred : U32) :
    (arms.val.flatMap (incomingPush count dest pred)).Nodup := by
  rw [reference_arms_match supported listed]
  cases term <;> simp only [referenceArms, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
  all_goals try exact List.nodup_nil
  case Jump target args =>
    unfold incomingPush
    split <;> simp
  case Branch cond yes ys no ns =>
    have tags : opt.ir.ARM_THEN ≠ opt.ir.ARM_ELSE := by simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]
    rw [List.append_nil]
    change ((if dest = yes.val ∧ dest < count then [(pred, opt.ir.ARM_THEN)] else []) ++
      if dest = no.val ∧ dest < count then [(pred, opt.ir.ARM_ELSE)] else []).Nodup
    by_cases takeYes : dest = yes.val ∧ dest < count
    · rw [ite_eq_left takeYes]
      by_cases takeNo : dest = no.val ∧ dest < count
      · rw [ite_eq_left takeNo]
        simp [tags]
      · rw [ite_eq_right takeNo]
        simp
    · rw [ite_eq_right takeYes]
      split <;> simp

private theorem no_duplicate_appends {blocks : alloc.vec.Vec ssa.SsaBlock}
    {idx : Usize} {block : ssa.SsaBlock} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    {edges next : IncomingEdges} (fit : blocks.val.length ≤ 2 ^ 32)
    (found : blocks.val[idx.val]? = some block) (supported : noSwitch block.term)
    (listed : opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms)
    (prior : ∀ dest edge, edge ∈ incomingAt edges dest ↔ IncomingOrigin blocks.val idx.val dest edge)
    (distinct : ∀ dest, (incomingAt edges dest).Nodup)
    (appended : ∀ dest, incomingAt next dest =
      incomingAt edges dest ++ arms.val.flatMap
        (incomingPush edges.val.length dest (UScalar.cast .U32 idx))) :
    ∀ dest, (incomingAt next dest).Nodup := by
  intro dest
  rw [appended]
  refine List.nodup_append.mpr ⟨distinct dest, one_source_no_duplicate supported listed _ _ _, ?_⟩
  intro older oldMember edge edgeMember same
  subst edge
  have priorIndex := ((prior dest older).mp oldMember).2.1
  obtain ⟨⟨arm, target⟩, _, emitted⟩ := List.mem_flatMap.mp edgeMember
  unfold incomingPush at emitted
  split at emitted
  · obtain rfl := List.mem_singleton.mp emitted
    have predAt := same_pred_index (List.getElem?_eq_some_iff.mp found).1 fit
    change (UScalar.cast .U32 idx).val < idx.val at priorIndex
    omega
  · simp at emitted

private theorem scan_incoming_blocks {blocks : alloc.vec.Vec ssa.SsaBlock}
    {before after : IncomingEdges} {cursor : Usize} {scratch : alloc.vec.Vec (U32 × ssa.BlockId)}
    (fit : blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ blocks.val, noSwitch block.term)
    (width : before.val.length = blocks.val.length)
    (prior : ∀ dest edge, edge ∈ incomingAt before dest ↔
      IncomingOrigin blocks.val cursor.val dest edge)
    (distinct : ∀ dest, (incomingAt before dest).Nodup)
    (run : opt.rewrite.in_edges_loop1 blocks before cursor scratch = ok after) :
    after.val.length = blocks.val.length ∧ (∀ dest, (incomingAt after dest).Nodup) ∧
      ∀ dest edge, edge ∈ incomingAt after dest ↔ IncomingOrigin blocks.val blocks.val.length dest edge := by
  unfold opt.rewrite.in_edges_loop1 at run
  refine Extracted.loop_partial _
    (fun (current, index, _) => current.val.length = blocks.val.length ∧
      (∀ dest, (incomingAt current dest).Nodup) ∧
      ∀ dest edge, edge ∈ incomingAt current dest ↔ IncomingOrigin blocks.val index.val dest edge)
    (fun result => result.val.length = blocks.val.length ∧ (∀ dest, (incomingAt result dest).Nodup) ∧
      ∀ dest edge, edge ∈ incomingAt result dest ↔ IncomingOrigin blocks.val blocks.val.length dest edge)
    ?_ _ ⟨width, distinct, prior⟩ _ run
  rintro ⟨current, index, arms⟩ ⟨width, distinct, prior⟩
  constructor
  · intro result done
    simp only [opt.rewrite.in_edges_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i stopped
      cases Result.ok_injective done
      have full : blocks.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using stopped)
      refine ⟨width, distinct, fun dest edge => (prior dest edge).trans ?_⟩
      unfold IncomingOrigin
      constructor
      · rintro ⟨inRange, _, block, target, found, same, member⟩
        exact ⟨inRange, (List.getElem?_eq_some_iff.mp found).1, block, target, found, same, member⟩
      · rintro ⟨inRange, sourceIn, source⟩
        exact ⟨inRange, sourceIn.trans_le full, source⟩
  · rintro ⟨following, later, newArms⟩ step
    simp only [opt.rewrite.in_edges_loop1.body] at step
    split at step
    · simp only [bind_eq_ok] at step
      obtain ⟨scratch, cleared, block, read, actual, listed, next, inserted, index', bumped, step⟩ := step
      obtain ⟨rfl, rest⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      rw [empty_arm_scratch cleared] at listed
      obtain ⟨inside, contents⟩ := vidx_ok _ _ _ read
      have found : blocks.val[index.val]? = some block :=
        (List.getElem?_eq_getElem inside).trans (congrArg some contents.symm)
      obtain ⟨sameWidth, actualWrites⟩ := scan_incoming_arms inserted
      have appended := fun dest => by
        simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using actualWrites dest
      have origins := add_incoming_block fit found listed width prior appended
      have unique := no_duplicate_appends fit found (supported block (List.mem_of_getElem? found))
        listed prior distinct appended
      exact ⟨sameWidth.trans width, unique, by simpa only [add1_ok _ _ bumped] using origins⟩
    · simp at step

/-- The extracted incoming-edge table lists exactly the source terminator arms,
indexed by their destinations. -/
theorem production_incoming_edges {f : ssa.SsaFunction} {edges : IncomingEdges}
    (fit : f.blocks.val.length ≤ 2 ^ 32) (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (run : opt.rewrite.in_edges f = ok edges) :
    edges.val.length = f.blocks.val.length ∧ (∀ dest, (incomingAt edges dest).Nodup) ∧
      ∀ dest edge, edge ∈ incomingAt edges dest ↔
        IncomingOrigin f.blocks.val f.blocks.val.length dest edge := by
  unfold opt.rewrite.in_edges at run
  rw [bind_eq_ok] at run
  obtain ⟨empty, allocated, scanned⟩ := run
  obtain ⟨width, noEdges⟩ := allocate_incoming rfl (Nat.zero_le _) (by
    change ∀ row ∈ ([] : List (alloc.vec.Vec (U32 × U32))), row.val = []
    simp) allocated
  have noInput (dest : Nat) : incomingAt empty dest = [] := by
    unfold incomingAt
    cases found : empty.val[dest]? with
    | none => rfl
    | some row => exact noEdges row (List.mem_of_getElem? found)
  apply scan_incoming_blocks fit supported width _ _ scanned
  · intro dest edge
    simp [noInput, IncomingOrigin]
  · intro dest
    simp [noInput]

private theorem small_arm_push {edges : alloc.vec.Vec (U32 × ssa.BlockId)}
    (room : edges.val.length < 2) (edge : U32 × ssa.BlockId) :
    ∃ result, edges.push edge = ok result ∧ result.val = edges.val ++ [edge] := by
  have maximum := BeamcProofs.usize_max_ge
  rw [UScalar.max_USize_eq] at maximum
  exact (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).mp
    (alloc.vec.Vec.push_spec edges edge (by omega))

private theorem reference_arms_run {term : ssa.SsaTerm} (supported : noSwitch term) :
    ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms := by
  cases term <;> simp only [opt.ir.term_arms]
  all_goals try exact ⟨_, rfl⟩
  case Jump dest _ =>
    obtain ⟨arms, run, _⟩ := small_arm_push (edges := alloc.vec.Vec.new _) (by decide)
      (ssa.TERM_ARM_JUMP, dest)
    exact ⟨arms, run⟩
  case Branch _ yes _ no _ =>
    obtain ⟨first, pushFirst, contents⟩ :=
      small_arm_push (edges := alloc.vec.Vec.new _) (by decide) (ssa.TERM_ARM_THEN, yes)
    obtain ⟨arms, pushSecond, _⟩ := small_arm_push (edges := first)
      (by simp [contents, alloc.vec.Vec.new]) (ssa.TERM_ARM_ELSE, no)
    exact ⟨arms, by rw [pushFirst, bind_ok]; exact pushSecond⟩
  case Switch => contradiction

/-- The extracted incoming table and the reference lowerer's numbered
normal arms use exactly the same edge identities. -/
theorem lists_reference_arm {term : ssa.SsaTerm} (supported : noSwitch term)
    {arm : U32} {target : ssa.BlockId} :
    ListsArm term arm target ↔ ∃ args, (arm, target, args) ∈ referenceArms term := by
  obtain ⟨arms, run⟩ := reference_arms_run supported
  have pointwise : (arm, target) ∈ arms.val ↔
      ∃ args, (arm, target, args) ∈ referenceArms term := by
    rw [reference_arms_match supported run, List.mem_map]
    constructor
    · rintro ⟨⟨tag, dest, args⟩, seen, same⟩
      cases same
      exact ⟨args, seen⟩
    · rintro ⟨args, seen⟩
      exact ⟨(arm, target, args), seen, rfl⟩
  constructor
  · rintro ⟨observed, success, member⟩
    have same := Result.ok_injective (success.symm.trans run)
    exact pointwise.mp (same ▸ member)
  · intro member
    exact ⟨arms, run, pointwise.mpr member⟩

/-- A numbered arm has at most one destination. -/
theorem reference_arm_destination {term : ssa.SsaTerm}
    {arm : U32} {first next : ssa.BlockId} {args later : alloc.vec.Vec ssa.ValId}
    (left : (arm, first, args) ∈ referenceArms term)
    (right : (arm, next, later) ∈ referenceArms term) : first = next := by
  cases term <;> simp [referenceArms] at left right
  · exact left.2.1.trans right.2.1.symm
  · have distinct : opt.ir.ARM_THEN ≠ opt.ir.ARM_ELSE := by simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]
    rcases left with left | left <;> rcases right with right | right
    · exact left.2.1.trans right.2.1.symm
    · exact (distinct (left.1.symm.trans right.1)).elim
    · exact (distinct (right.1.symm.trans left.1)).elim
    · exact left.2.1.trans right.2.1.symm

/-- Each normal edge in a lowered terminator has the same numbered
destination and corresponding argument vector in the Rust input. -/
theorem listed_reference_arm {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : Extracted.CoreToFullSsa.Link}
    {term : ssa.SsaTerm} {actual : Spec.FullSsa.Term}
    (lowered : Extracted.CoreToFullSsa.term f base entry resolve term link = some actual)
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (listed : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) {arm : U32} {target : ssa.BlockId} :
    (arm, target) ∈ arms.val ↔ ∃ args, (arm, target, args) ∈ referenceArms term := by
  have supported : noSwitch term := by cases term <;> trivial
  apply Iff.trans ?_ (lists_reference_arm supported)
  constructor
  · intro member
    exact ⟨arms, listed, member⟩
  · rintro ⟨observed, run, member⟩
    have same := Result.ok_injective (run.symm.trans listed)
    exact same ▸ member

end BeamcProofs.Opt.FullPassSound.Dce
