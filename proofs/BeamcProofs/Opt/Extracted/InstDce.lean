import BeamcProofs.Opt.Interf.Base
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.PassSound.Dce

namespace BeamcProofs.Opt.Extracted.InstDce

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind sidx_ok vidx_ok)

private theorem keeps_scan (live : opt.util.BitSet) (defs : alloc.vec.Vec ssa.ValId)
    {keep : Bool}
    (run : opt.rewrite.dce_keeps_loop live defs false 0#usize = ok keep) :
    keep = defs.val.any (fun id => bmem live id.val) := by
  unfold opt.rewrite.dce_keeps_loop at run
  refine loop_ind _ (fun (state : Bool × Std.Usize) => defs.val.length - state.2.val)
    (fun (seen, i) => i.val ≤ defs.val.length ∧
      seen = (defs.val.take i.val).any (fun id => bmem live id.val))
    (fun seen => seen = defs.val.any (fun id => bmem live id.val)) ?_ _ _
    (by simp) run
  rintro ⟨seen, i⟩ ⟨bound, hPrefix⟩
  constructor
  · intro out step
    simp only [opt.rewrite.dce_keeps_loop.body] at step
    split at step
    · simp [bind_eq_ok, contains_eq] at step
    · rename_i finished
      have endBound : defs.val.length ≤ i.val := by simpa using finished
      have atEnd := Nat.le_antisymm bound endBound
      have eq : seen = out := by simpa using step
      simpa [← eq, atEnd] using hPrefix
  · rintro ⟨nextSeen, nextI⟩ step
    simp only [opt.rewrite.dce_keeps_loop.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨id, get, step⟩ := step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ get
      simp only [lift, bind_ok, contains_eq, BeamcProofs.Ssa.cast_usize] at step
      cases hit : bmem live defs.val[i.val].val <;> simp only [hit, Bool.false_eq_true,
        ↓reduceIte, bind_ok, bind_eq_ok, Result.ok.injEq, cont.injEq, Prod.mk.injEq] at step
      all_goals
        obtain ⟨j, advance, rfl, rfl⟩ := step
        have jv := add1_ok _ _ advance
        refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
        simp only [jv, List.take_succ_eq_append_getElem inside, List.any_append,
          List.any_cons, List.any_nil, hit, Bool.or_false, Bool.or_true, hPrefix]
    · simp at step

/-- Exact decision of the production DCE instruction sweep. The scratch
definition vector is initialized empty before the extracted def enumeration. -/
theorem keep_decision (types : Slice ssa.ValType) (ins : ssa.SsaInstr)
    (live : opt.util.BitSet) (scratch out : alloc.vec.Vec ssa.ValId) (keep : Bool)
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (keep, out)) :
    (opt.rewrite.removable_with_types types ins = ok false ∧ keep = true) ∨
      (opt.rewrite.removable_with_types types ins = ok true ∧
        opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok out ∧
        keep = out.val.any (fun id => bmem live id.val)) := by
  unfold opt.rewrite.dce_keeps at run
  rw [bind_eq_ok] at run
  obtain ⟨removable, classify, run⟩ := run
  cases removable
  · exact .inl ⟨classify, by simpa using congrArg Prod.fst (Result.ok_injective run).symm⟩
  · simp only [↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨empty, resized, run⟩ := run
    have h := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone scratch
      0#usize (0#u32 : ssa.ValId) (by rfl)
    obtain ⟨v, success, contents⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp h
    have eq := Result.ok_injective (resized.symm.trans success)
    subst v
    have eq : empty = alloc.vec.Vec.new ssa.ValId := by
      apply alloc.vec.Vec.ext
      simpa [alloc.vec.Vec.new, List.resize] using contents
    subst empty
    rw [bind_eq_ok] at run
    obtain ⟨defs, enumerate, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨found, scan, run⟩ := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .inr ⟨classify, enumerate, keeps_scan live defs scan⟩

theorem nonremovable_is_kept {types ins live scratch keep out}
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (keep, out))
    (effect : opt.rewrite.removable_with_types types ins = ok false) : keep = true := by
  rcases keep_decision types ins live scratch out keep run with keep | ⟨removed, _⟩
  · exact keep.2
  · simp [effect] at removed

theorem live_result_is_kept {types ins live scratch keep out defs}
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (keep, out))
    (enumerate : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs)
    {id : ssa.ValId} (defined : id ∈ defs.val) (used : bmem live id.val = true) : keep = true := by
  rcases keep_decision types ins live scratch out keep run with kept | ⟨_, enumerated, eq⟩
  · exact kept.2
  · have same := Result.ok_injective (enumerated.symm.trans enumerate)
    cases same
    rw [eq]
    exact List.any_eq_true.mpr ⟨id, defined, used⟩

/-- A discarded instruction has a positive Rust purity decision and no live
definitions, even when it defines multiple values. -/
theorem discarded_definitions {types ins live scratch out}
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (false, out)) :
    opt.rewrite.removable_with_types types ins = ok true ∧
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok out ∧
      ∀ id ∈ out.val, bmem live id.val = false := by
  rcases keep_decision types ins live scratch out false run with ⟨_, impossible⟩ |
    ⟨pure, enumeration, decision⟩
  · contradiction
  · refine ⟨pure, enumeration, ?_⟩
    intro id defined
    cases le : bmem live id.val
    · rfl
    · have : out.val.any (fun i => bmem live i.val) = true := List.any_eq_true.mpr ⟨id, defined, le⟩
      rw [this] at decision
      contradiction

/-- An instruction is required when it has an effect or defines a live value.
The def enumeration is the same Rust function used by the sweep. -/
def Required (types : Slice ssa.ValType) (live : opt.util.BitSet) (ins : ssa.SsaInstr) : Prop :=
  opt.rewrite.removable_with_types types ins = ok false ∨
    ∃ defs id, opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs ∧
      id ∈ defs.val ∧ bmem live id.val = true

theorem required_is_kept {types ins live scratch keep out}
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (keep, out))
    (required : Required types live ins) : keep = true := by
  rcases required with effect | ⟨defs, id, enumeration, defined, used⟩
  · exact nonremovable_is_kept run effect
  · exact live_result_is_kept run enumeration defined used

private theorem kept_is_required {types ins live scratch out}
    (run : opt.rewrite.dce_keeps types ins live scratch = ok (true, out)) :
    Required types live ins := by
  rcases keep_decision types ins live scratch out true run with ⟨effect, _⟩ |
    ⟨_, enumerate, hasLive⟩
  · exact .inl effect
  · obtain ⟨id, defined, marked⟩ := List.any_eq_true.mp hasLive.symm
    exact .inr ⟨out, id, enumerate, defined, marked⟩

private def MaskDecisions (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instructions : List ssa.SsaInstr) (flags : List Bool) (cursor : Nat) : Prop :=
  ∀ j, j < cursor → ∀ ins, instructions[j]? = some ins →
    (flags[j]? = some false ↔ Required types live ins)

private theorem scan_mask {types live} (instrs : alloc.vec.Vec ssa.SsaInstr)
    (scratch defs : alloc.vec.Vec ssa.ValId) (empty mask : alloc.vec.Vec Bool)
    (count : Std.Usize) (emptyMask : empty.val = [])
    (run : opt.rewrite.dce_instrs_loop0 types instrs live scratch empty
      instrs.len 0#usize 0#usize = ok (defs, mask, count)) :
    mask.val.length = instrs.val.length ∧ count.val = mask.val.count true ∧
      MaskDecisions types live instrs.val mask.val instrs.val.length := by
  unfold opt.rewrite.dce_instrs_loop0 at run
  refine loop_ind _ (fun (_, _, _, i) => instrs.val.length - i.val)
    (fun (_, flags, deadCount, i) => i.val ≤ instrs.val.length ∧ flags.val.length = i.val ∧
      deadCount.val = flags.val.count true ∧ MaskDecisions types live instrs.val flags.val i.val)
    (fun (_, flags, deadCount) => flags.val.length = instrs.val.length ∧
      deadCount.val = flags.val.count true ∧
        MaskDecisions types live instrs.val flags.val instrs.val.length)
    ?_ _ _ (by simp [emptyMask, MaskDecisions]) run
  rintro ⟨ds, flags, deadCount, i⟩ ⟨bound, hLen, countBits, seen⟩
  constructor
  · intro out step
    simp only [opt.rewrite.dce_instrs_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨_, _⟩, _, step⟩ := step
      simp [bind_eq_ok] at step
    · rename_i doneAt
      have hEnd : i.val = instrs.val.length := by
        have : instrs.val.length ≤ i.val := by simpa using doneAt
        omega
      have eq : (ds, flags, deadCount) = out := by simpa using step
      subst out
      exact ⟨hLen.trans hEnd, countBits, hEnd ▸ seen⟩
  · intro next step
    simp only [opt.rewrite.dce_instrs_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨ins, atIns, step⟩ := step
      obtain ⟨inside, eq⟩ := vidx_ok _ _ _ atIns
      rw [bind_eq_ok] at step
      obtain ⟨⟨keep, ds'⟩, decision, step⟩ := step
      change (do
        let flags' ← alloc.vec.Vec.push flags (decide (¬ keep = true))
        let count' ← if keep then ok deadCount else deadCount + 1#usize
        let i' ← i + 1#usize
        ok (cont (ds', flags', count', i'))) = ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨flags', push, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨count', countStep, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i', advance, step⟩ := step
      simp at step
      subst next
      have nextIndex := add1_ok _ _ advance
      have newMask := BeamcProofs.Ssa.push_ok _ _ _ push
      refine ⟨⟨by omega, by simp [newMask, hLen, nextIndex], ?_, ?_⟩, by simp only; omega⟩
      · cases keep
        · have countNext := add1_ok _ _ countStep
          simp [newMask, List.count_append, countNext, countBits]
        · have same : deadCount = count' := Result.ok_injective countStep
          subst count'
          simp [newMask, List.count_append, countBits]
      intro k hk j hAt
      have hk' : k < i.val + 1 := by simpa only [nextIndex] using hk
      by_cases earlier : k < i.val
      · rw [newMask, List.getElem?_append_left (by omega)]
        exact seen k earlier j hAt
      · have atCursor : k = i.val := by omega
        subst k
        have eqIns : ins = j := by
          rw [eq]
          exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hAt)
        subst j
        rw [newMask, ← hLen, List.getElem?_concat_length]
        constructor
        · intro kept
          have yes : keep = true := by simpa using kept
          subst keep
          exact kept_is_required decision
        · intro required
          simp [required_is_kept decision required]
    · simp at step

private def selected (source : List ssa.SsaInstr) (mask : List Bool) (n : Nat) :
    List ssa.SsaInstr :=
  (List.range n).filterMap (fun j => if mask[j]? = some false then source[j]? else none)

private theorem selected_cons (instructions : List ssa.SsaInstr) (flags : List Bool)
    (ins : ssa.SsaInstr) (drop : Bool) (n : Nat) :
    selected (ins :: instructions) (drop :: flags) (n + 1) =
      (if drop then [] else [ins]) ++ selected instructions flags n := by
  unfold selected
  rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  cases drop <;> simp

/-- The specification of the compactor. This is used only in the proof,
where the predicate is expressed with the executable Rust def enumeration. -/
noncomputable def requiredInstructions (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instructions : List ssa.SsaInstr) : List ssa.SsaInstr := by
  classical
  exact instructions.filter (fun ins => decide (Required types live ins))

private theorem selected_exact {types live} {instructions : List ssa.SsaInstr} {flags : List Bool}
    (lengths : flags.length = instructions.length)
    (decisions : MaskDecisions types live instructions flags instructions.length) :
    selected instructions flags instructions.length = requiredInstructions types live instructions := by
  classical
  induction instructions generalizing flags with
  | nil => rfl
  | cons ins rest ih =>
    cases flags with
    | nil => simp at lengths
    | cons bit flags =>
      have head : bit = false ↔ Required types live ins := by
        simpa using decisions 0 (by simp) ins rfl
      have tail : MaskDecisions types live rest flags rest.length := by
        intro j inside next read
        exact decisions (j + 1) (by simpa using inside) next read
      have same := ih (by simpa using lengths) tail
      rw [List.length_cons, selected_cons, same]
      cases bit
      · have keep := head.mp rfl
        simp [requiredInstructions, keep]
      · have drop : ¬ Required types live ins := by
          intro keep
          cases head.mpr keep
        simp [requiredInstructions, drop]

private theorem compact_mask (instrs : alloc.vec.Vec ssa.SsaInstr) (mask : alloc.vec.Vec Bool)
    (capacity : Std.Usize) {output : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.rewrite.dce_instrs_loop1 mask instrs.len 0#usize instrs
      (alloc.vec.Vec.with_capacity _ capacity) = ok output) :
    output.val = selected instrs.val mask.val instrs.val.length := by
  unfold opt.rewrite.dce_instrs_loop1 at run
  refine loop_ind _ (fun (i, _, _) => instrs.val.length - i.val)
    (fun (i, old, kept) => i.val ≤ instrs.val.length ∧
      (∀ j, i.val ≤ j → old.val[j]? = instrs.val[j]?) ∧
      kept.val = selected instrs.val mask.val i.val)
    (fun kept => kept.val = selected instrs.val mask.val instrs.val.length)
    ?_ _ _ (by simp [selected, alloc.vec.Vec.with_capacity]) run
  rintro ⟨i, old, kept⟩ ⟨bound, unread, prior⟩
  constructor
  · intro out advance
    simp only [opt.rewrite.dce_instrs_loop1.body] at advance
    split at advance
    · rw [bind_eq_ok] at advance
      obtain ⟨bit, _, advance⟩ := advance
      cases bit <;> simp [bind_eq_ok] at advance
    · rename_i noNext
      have finish : i.val = instrs.val.length := by
        have : instrs.val.length ≤ i.val := by simpa using noNext
        omega
      have eq : kept = out := by simpa using advance
      subst out
      simpa only [finish] using prior
  · intro next advance
    simp only [opt.rewrite.dce_instrs_loop1.body] at advance
    split at advance
    · rename_i hasNext
      have cursor : i.val < instrs.val.length := by simpa using hasNext
      rw [bind_eq_ok] at advance
      obtain ⟨bit, getBit, advance⟩ := advance
      obtain ⟨bitIndex, bitValue⟩ := vidx_ok _ _ _ getBit
      have maskAt : mask.val[i.val]? = some bit :=
        (List.getElem?_eq_getElem bitIndex).trans (congrArg some bitValue.symm)
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at advance
        rw [bind_eq_ok] at advance
        obtain ⟨⟨old', kept'⟩, move, advance⟩ := advance
        rw [bind_eq_ok] at move
        obtain ⟨⟨ins, put⟩, index, move⟩ := move
        obtain ⟨inside, eqIns, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ index
        change (do
          let kept' ← alloc.vec.Vec.push kept ins
          ok (old.set i .RecvRemove, kept')) = ok (old', kept') at move
        rw [bind_eq_ok] at move
        obtain ⟨out, push, move⟩ := move
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective move)
        change (do
          let i' ← i + 1#usize
          ok (cont (i', _, _))) = ok (cont next) at advance
        rw [bind_eq_ok] at advance
        obtain ⟨i', incr, advance⟩ := advance
        simp at advance
        subst next
        have nextIndex := add1_ok _ _ incr
        refine ⟨⟨by omega, ?_, ?_⟩, by simp only; omega⟩
        · intro j hj
          have different : i.val ≠ j := by omega
          simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set, different, ↓reduceIte]
            using unread j (by omega)
        · have read : instrs.val[i.val]? = some ins :=
            (unread i.val (Nat.le_refl _)).symm.trans
              ((List.getElem?_eq_getElem inside).trans (congrArg some eqIns.symm))
          simp [BeamcProofs.Ssa.push_ok _ _ _ push, prior, nextIndex, selected, List.range_succ,
            List.filterMap_append, maskAt, read]
      · simp only [↓reduceIte, bind_ok] at advance
        change (do
          let i' ← i + 1#usize
          ok (cont (i', _, _))) = ok (cont next) at advance
        rw [bind_eq_ok] at advance
        obtain ⟨i', incr, advance⟩ := advance
        simp at advance
        subst next
        have nextIndex := add1_ok _ _ incr
        refine ⟨⟨by omega, fun j hj => unread j (by omega), ?_⟩, by simp only; omega⟩
        simpa [nextIndex, selected, List.range_succ, List.filterMap_append, maskAt] using prior
    · simp at advance

/-- The production instruction compactor retains every required instruction
and emits the kept instructions in source order. -/
theorem sweep_output {types live} {instrs result : alloc.vec.Vec ssa.SsaInstr}
    {scratch defs : alloc.vec.Vec ssa.ValId} {flags mask : alloc.vec.Vec Bool}
    (run : opt.rewrite.dce_instrs types instrs live scratch flags = ok (result, defs, mask)) :
    result.val = requiredInstructions types live instrs.val ∧
      ∀ (j : Nat) ins, instrs.val[j]? = some ins → Required types live ins → ins ∈ result.val := by
  unfold opt.rewrite.dce_instrs at run
  rw [bind_eq_ok] at run
  obtain ⟨empty, reset, run⟩ := run
  have h := alloc.vec.Vec.resize_spec core.clone.CloneBool flags 0#usize false (by rfl)
  obtain ⟨v, success, contents⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp h
  have eq := Result.ok_injective (reset.symm.trans success)
  subst v
  have noFlags : empty.val = [] := by simpa [List.resize] using contents
  rw [bind_eq_ok] at run
  obtain ⟨⟨scannedDefs, scannedFlags, count⟩, scan, run⟩ := run
  have keptFlags := scan_mask instrs scratch scannedDefs empty scannedFlags count noFlags scan
  change (if count > 0#usize then do
      let cap ← instrs.len - count
      let kept ← opt.rewrite.dce_instrs_loop1 scannedFlags instrs.len 0#usize instrs
        (alloc.vec.Vec.with_capacity _ cap)
      ok (kept, scannedDefs, scannedFlags)
    else ok (instrs, scannedDefs, scannedFlags)) = ok (result, defs, mask) at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨capacity, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨kept, compacted, run⟩ := run
    simp at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    have output := compact_mask instrs scannedFlags capacity compacted
    refine ⟨output.trans (selected_exact keptFlags.1 keptFlags.2.2), ?_⟩
    intro j ins atIns required
    rw [output, selected, List.mem_filterMap]
    exact ⟨j, List.mem_range.mpr ((List.getElem?_eq_some_iff.mp atIns).1),
      by simp [(keptFlags.2.2 j ((List.getElem?_eq_some_iff.mp atIns).1) ins atIns).mpr required,
        atIns]⟩
  · rename_i zeroCount
    simp at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    refine ⟨?_, fun _ _ atIns _ => List.mem_of_getElem? atIns⟩
    have zero : count.val = 0 := by
      have : ¬ 0 < count.val := by simpa using zeroCount
      omega
    have noDead : true ∉ scannedFlags.val := by
      apply List.not_mem_of_count_eq_zero
      rw [← keptFlags.2.1, zero]
    classical
    symm
    unfold requiredInstructions
    apply List.filter_eq_self.mpr
    intro ins member
    obtain ⟨i, atIns⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp atIns).1
    have bitInside : i < scannedFlags.val.length := by rwa [keptFlags.1]
    have bit := List.getElem?_eq_getElem bitInside
    cases checked : scannedFlags.val[i] with
    | false => simpa using (keptFlags.2.2 i inside ins atIns).mp (bit.trans (congrArg some checked))
    | true => exact (noDead (by simpa only [checked] using List.getElem_mem bitInside)).elim

/-- The instruction phase of the production pass sweeps each original block
at its original index. Any block rebuilt by the sweep changes only its
instruction vector. -/
theorem sweep_blocks {source out : alloc.vec.Vec ssa.SsaBlock} {types live scratch flags}
    (run : opt.rewrite.dce_loop3 source types live 0#usize scratch flags = ok out) :
    out.val.length = source.val.length ∧
      ∀ (i : Nat) b, source.val[i]? = some b →
        ∃ swept, out.val[i]? = some swept ∧
          swept = { b with instrs := swept.instrs } ∧
          swept.instrs.val = requiredInstructions types.deref live b.instrs.val := by
  unfold opt.rewrite.dce_loop3 at run
  let post (blocks : alloc.vec.Vec ssa.SsaBlock) (cursor : Nat) : Prop :=
    ∀ (i : Nat), i < cursor → ∀ b, source.val[i]? = some b →
      ∃ swept, blocks.val[i]? = some swept ∧
        swept = { b with instrs := swept.instrs } ∧
        swept.instrs.val = requiredInstructions types.deref live b.instrs.val
  suffices complete : out.val.length = source.val.length ∧ post out source.val.length by
    refine ⟨complete.1, ?_⟩
    intro i b read
    exact complete.2 i (List.getElem?_eq_some_iff.mp read).1 b read
  refine loop_ind _ (fun (_, i, _, _) => source.val.length - i.val)
    (fun (blocks, i, _, _) => i.val ≤ source.val.length ∧
      blocks.val.length = source.val.length ∧
      (∀ j, i.val ≤ j → blocks.val[j]? = source.val[j]?) ∧ post blocks i.val)
    (fun result => result.val.length = source.val.length ∧ post result source.val.length)
    ?_ _ _ (by simp [post]) run
  rintro ⟨blocks, i, ds, mask⟩ ⟨cursor, sameLength, unread, prior⟩
  constructor
  · intro result step
    simp only [opt.rewrite.dce_loop3.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have reachedEnd : i.val = source.val.length := by
        have : blocks.val.length ≤ i.val := by simpa using pastEnd
        omega
      have eq : blocks = result := by simpa using step
      subst result
      exact ⟨sameLength, reachedEnd ▸ prior⟩
  · intro next step
    simp only [opt.rewrite.dce_loop3.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨block, put⟩, read, step⟩ := step
      obtain ⟨inside, eq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
      change (do
        let (updated, ds', flags') ← opt.rewrite.dce_instrs types.deref block.instrs live ds mask
        let i' ← i + 1#usize
        ok (cont (blocks.set i { block with instrs := updated }, i', ds', flags'))) =
          ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨instrs, ds', mask'⟩, sweep, step⟩ := step
      change (do
        let i' ← i + 1#usize
        ok (cont (blocks.set i { block with instrs }, i', ds', mask'))) = ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨i', advance, step⟩ := step
      simp at step
      subst next
      have iVal := add1_ok _ _ advance
      refine ⟨⟨by omega, by simp [alloc.vec.Vec.set_val_eq, sameLength], ?_, ?_⟩,
        by simp only; omega⟩
      · intro j hj
        have different : i.val ≠ j := by omega
        simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different] using unread j (by omega)
      · intro j hj b read
        by_cases earlier : j < i.val
        · obtain ⟨before, get, rel, required⟩ := prior j earlier b read
          have different : i.val ≠ j := by omega
          exact ⟨before, by simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]
            using get, rel, required⟩
        · have atCursor : j = i.val := by omega
          subst j
          have bEq : block = b := Option.some.inj ((congrArg some eq).trans
            ((List.getElem?_eq_getElem inside).symm.trans ((unread _ (Nat.le_refl _)).trans read)))
          subst b
          refine ⟨{ block with instrs }, ?_, rfl, (sweep_output sweep).1⟩
          simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
    · simp at step

/-- A successful run reaches the verified instruction sweep with one completed
live set. The last Rust loop rewrites the block parameters and incoming edges
using that same set. -/
theorem dce_sweep_stage {source out : ssa.SsaFunction}
    (run : opt.rewrite.dce source = ok out) :
    ∃ (live : opt.util.BitSet) (edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32)))
      (swept : alloc.vec.Vec ssa.SsaBlock),
      opt.rewrite.in_edges source = ok edges ∧
      (swept.val.length = source.blocks.val.length ∧
        ∀ (i : Nat) b, source.blocks.val[i]? = some b →
          ∃ kept, swept.val[i]? = some kept ∧
            kept = { b with instrs := kept.instrs } ∧
            kept.instrs.val = requiredInstructions source.val_types.deref live b.instrs.val) ∧
      opt.rewrite.dce_loop4 swept edges live 1#usize (alloc.vec.Vec.new Bool) = ok out.blocks ∧
      out = { source with blocks := out.blocks } := by
  unfold opt.rewrite.dce at run
  rw [bind_eq_ok] at run
  obtain ⟨defs, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨edges, edgeRun, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨initial, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨stack, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨roots, pending, scratch⟩, _, run⟩ := run
  change (do
    let (initial, pending) ← opt.rewrite.dce_loop1 source.blocks roots pending 0#usize
    let live ← opt.rewrite.dce_loop2 source.id source.mod_atom source.fun_atom source.arity
      source.conv source.param_types source.ret_types source.blocks source.val_types
      defs edges initial pending scratch
    let sweep ← opt.rewrite.dce_loop3 source.blocks source.val_types live 0#usize
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool)
    let result ← opt.rewrite.dce_loop4 sweep edges live 1#usize (alloc.vec.Vec.new Bool)
    ok { source with blocks := result }) = ok out at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨seeded, work⟩, _, run⟩ := run
  change (do
    let live ← opt.rewrite.dce_loop2 source.id source.mod_atom source.fun_atom source.arity
      source.conv source.param_types source.ret_types source.blocks source.val_types
      defs edges seeded work scratch
    let sweep ← opt.rewrite.dce_loop3 source.blocks source.val_types live 0#usize
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool)
    let result ← opt.rewrite.dce_loop4 sweep edges live 1#usize (alloc.vec.Vec.new Bool)
    ok { source with blocks := result }) = ok out at run
  rw [bind_eq_ok] at run
  obtain ⟨live, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨swept, sweep, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨result, params, run⟩ := run
  have frame := Result.ok_injective run
  subst out
  exact ⟨live, edges, swept, edgeRun, sweep_blocks sweep, params, rfl⟩

private theorem any_dead_parameter {blocks : alloc.vec.Vec ssa.SsaBlock}
    {b : Std.Usize} {block : ssa.SsaBlock} {live : opt.util.BitSet} {anyDead : Bool}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks b =
      ok block)
    (run : opt.rewrite.dce_loop4_loop0 blocks live b false 0#usize = ok anyDead) :
    anyDead = block.params.val.any (fun id => !bmem live id.val) := by
  unfold opt.rewrite.dce_loop4_loop0 at run
  refine loop_ind _ (fun (state : Bool × Std.Usize) => block.params.val.length - state.2.val)
    (fun (seen, cursor) => cursor.val ≤ block.params.val.length ∧
      seen = (block.params.val.take cursor.val).any (fun id => !bmem live id.val))
    (fun seen => seen = block.params.val.any (fun id => !bmem live id.val)) ?_ _ _ (by simp) run
  rintro ⟨seen, i⟩ ⟨bound, scanned⟩
  constructor
  · intro out step
    simp only [opt.rewrite.dce_loop4_loop0.body, read, bind_ok] at step
    split at step
    · simp [bind_eq_ok, contains_eq] at step
    · rename_i finish
      have beyond : block.params.val.length ≤ i.val := by simpa using finish
      have atEnd : i.val = block.params.val.length := by omega
      have same : seen = out := by simpa using step
      simpa only [same, atEnd, List.take_length] using scanned
  · rintro ⟨nextSeen, j⟩ step
    simp only [opt.rewrite.dce_loop4_loop0.body, read, bind_ok] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨id, get, step⟩ := step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ get
      simp only [lift, bind_ok, contains_eq, BeamcProofs.Ssa.cast_usize] at step
      cases hit : bmem live block.params.val[i.val].val <;>
        simp only [hit, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_eq_ok,
          Result.ok.injEq, cont.injEq, Prod.mk.injEq] at step
      all_goals
        obtain ⟨next, advance, rfl, rfl⟩ := step
        have nextIndex := add1_ok _ _ advance
        refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
        simp only [nextIndex, List.take_succ_eq_append_getElem inside, List.any_append,
          List.any_cons, List.any_nil, hit, Bool.not_false, Bool.not_true,
          Bool.or_false, Bool.or_true, scanned]
    · simp at step

/-- Skipping the parameter rewrite is valid precisely when every
destination parameter is already live. -/
theorem all_parameters_live {blocks : alloc.vec.Vec ssa.SsaBlock}
    {b : Std.Usize} {block : ssa.SsaBlock} {live : opt.util.BitSet}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks b =
      ok block)
    (run : opt.rewrite.dce_loop4_loop0 blocks live b false 0#usize = ok false) :
    block.params.val.filter (fun id => bmem live id.val) = block.params.val := by
  apply List.filter_eq_self.mpr
  intro id member
  cases marked : bmem live id.val
  · have found : block.params.val.any (fun id => !bmem live id.val) = true :=
      List.any_eq_true.mpr ⟨id, member, by simp [marked]⟩
    have exactScan := any_dead_parameter read run
    rw [found] at exactScan
    contradiction
  · rfl

/-- The Rust parameter sweep selects live destinations in their original
order and emits a corresponding mask for incoming arguments. -/
theorem parameter_keep_mask (live : opt.util.BitSet) (params : alloc.vec.Vec ssa.ValId)
    {scratch mask : alloc.vec.Vec Bool} {kept : alloc.vec.Vec ssa.ValId}
    (empty : scratch.val = [])
    (run : opt.rewrite.dce_loop4_loop1 live scratch 0#usize params
      (alloc.vec.Vec.new ssa.ValId) = ok (mask, kept)) :
    mask.val = params.val.map (fun id => bmem live id.val) ∧
      kept.val = params.val.filter (fun id => bmem live id.val) := by
  unfold opt.rewrite.dce_loop4_loop1 at run
  refine loop_ind _ (fun (_, i, _) => params.val.length - i.val)
    (fun (mask, i, output) => i.val ≤ params.val.length ∧
      mask.val = (params.val.take i.val).map (fun id => bmem live id.val) ∧
      output.val = (params.val.take i.val).filter (fun id => bmem live id.val))
    (fun (mask, output) => mask.val = params.val.map (fun id => bmem live id.val) ∧
      output.val = params.val.filter (fun id => bmem live id.val))
    ?_ _ _ (by simp [empty, alloc.vec.Vec.new]) run
  rintro ⟨flags, i, output⟩ ⟨bound, flagsPrefix, outputPrefix⟩
  constructor
  · intro result step
    simp only [opt.rewrite.dce_loop4_loop1.body] at step
    split at step
    · simp [bind_eq_ok, contains_eq] at step
    · rename_i pastEnd
      have finished : i.val = params.val.length := by
        have : params.val.length ≤ i.val := by simpa using pastEnd
        omega
      have eq : (flags, output) = result := by simpa using step
      subst result
      simpa only [finished, List.take_length] using And.intro flagsPrefix outputPrefix
  · intro result step
    simp only [opt.rewrite.dce_loop4_loop1.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨id, read, step⟩ := step
      obtain ⟨inside, eq⟩ := vidx_ok _ _ _ read
      simp only [lift, bind_ok, contains_eq, BeamcProofs.Ssa.cast_usize] at step
      rw [bind_eq_ok] at step
      obtain ⟨flags', pushFlag, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨output', update, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i', incr, step⟩ := step
      simp at step
      subst result
      have next := add1_ok _ _ incr
      have prefixNext : params.val.take i'.val = params.val.take i.val ++ [id] := by
        rw [next, List.take_succ_eq_append_getElem inside, ← eq]
      refine ⟨⟨by omega, ?_, ?_⟩, by simp only; omega⟩
      · simp [BeamcProofs.Ssa.push_ok _ _ _ pushFlag, flagsPrefix, prefixNext]
      · cases keep : bmem live id.val
        · simp [keep] at update
          subst output'
          simp [prefixNext, keep, outputPrefix]
        · simp only [keep, ↓reduceIte] at update
          simp [BeamcProofs.Ssa.push_ok _ _ _ update, prefixNext, keep, outputPrefix]
    · simp at step

/-- The arguments retained at positions selected by the destination mask. -/
def selectArguments (args : List ssa.ValId) (keep : List Bool) (len : Nat) :
    List ssa.ValId :=
  (List.range len).filterMap fun j => if keep[j]? = some true then args[j]? else none

private theorem selectArguments_succ (args : List ssa.ValId) (keep : List Bool) (i : Nat) :
    selectArguments args keep (i + 1) =
      selectArguments args keep i ++
        (if keep[i]? = some true then args[i]? else none).toList := by
  unfold selectArguments
  rw [List.range_succ, List.filterMap_append]
  cases h : (if keep[i]? = some true then args[i]? else none) <;> simp [h]

/-- The executable edge filter reads original argument positions until the
end of the argument vector, preserving the order of all chosen arguments. -/
theorem filter_arguments {args : Slice ssa.ValId} {keep : Slice Bool}
    {out : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.filter args keep = ok out) :
    out.val = selectArguments args.val keep.val args.val.length := by
  unfold opt.rewrite.filter opt.rewrite.filter_loop at run
  refine loop_ind _ (fun (_, i) => args.val.length - i.val)
    (fun (kept, i) => i.val ≤ args.val.length ∧
      kept.val = selectArguments args.val keep.val i.val)
    (fun output => output.val = selectArguments args.val keep.val args.val.length)
    ?_ _ _ (by simp [selectArguments, alloc.vec.Vec.new]) run
  rintro ⟨kept, i⟩ ⟨bound, selected⟩
  constructor
  · intro result step
    simp only [opt.rewrite.filter_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i finished
      have enough : args.val.length ≤ i.val := by simpa using finished
      have equal : i.val = args.val.length := by omega
      have same : kept = result := Result.ok_injective (by simpa using step)
      simpa only [same, equal] using selected
  · intro result step
    simp only [opt.rewrite.filter_loop.body] at step
    split at step
    · rename_i more
      have inside : i.val < args.val.length := by simpa using more
      rw [bind_eq_ok] at step
      obtain ⟨next, update, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨j, incr, step⟩ := step
      simp at step
      subst result
      have advance := add1_ok _ _ incr
      refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
      rw [advance, selectArguments_succ]
      split at update
      · rw [bind_eq_ok] at update
        obtain ⟨bit, atBit, update⟩ := update
        obtain ⟨hasBit, bitEq⟩ := sidx_ok _ _ _ atBit
        have readBit : keep.val[i.val]? = some bit :=
          (List.getElem?_eq_getElem hasBit).trans (congrArg some bitEq.symm)
        cases bit
        · simp at update
          subst next
          simp [selected, readBit]
        · simp only [↓reduceIte] at update
          rw [bind_eq_ok] at update
          obtain ⟨value, atArg, push⟩ := update
          obtain ⟨hasArg, argEq⟩ := sidx_ok _ _ _ atArg
          have readArg : args.val[i.val]? = some value :=
            (List.getElem?_eq_getElem hasArg).trans (congrArg some argEq.symm)
          simp [BeamcProofs.Ssa.push_ok _ _ _ push, selected, readBit, readArg]
      · rename_i pastMask
        have past : keep.val.length ≤ i.val := by simpa using pastMask
        have same := Result.ok_injective update
        subst next
        simp [selected, List.getElem?_eq_none past]
    · simp at step

private theorem selectArguments_cons (args : List ssa.ValId) (keep : List Bool)
    (arg : ssa.ValId) (head : Bool) (n : Nat) :
    selectArguments (arg :: args) (head :: keep) (n + 1) =
      (if head then [arg] else []) ++ selectArguments args keep n := by
  unfold selectArguments
  rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  cases head <;> simp

/-- Applying the Rust mask to the source edge produces exactly the same
ordered argument/parameter pairs as filtering the original bindings. -/
theorem filter_edge_bindings (live : opt.util.BitSet)
    {params : List ssa.ValId} {args : Slice ssa.ValId} {mask : Slice Bool}
    {out : alloc.vec.Vec ssa.ValId}
    (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => bmem live id.val))
    (run : opt.rewrite.filter args mask = ok out) :
    (params.filter (fun id => bmem live id.val)).zip out.val =
      (params.zip args.val).filter (fun pair => bmem live pair.1.val) := by
  rw [filter_arguments run, maskBits]
  clear run maskBits
  generalize args.val = values at *
  induction params generalizing values with
  | nil =>
    cases values with
    | nil => rfl
    | cons => simp at arity
  | cons param rest ih =>
    cases values with
    | nil => simp at arity
    | cons arg tail =>
      have h : rest.length = tail.length := by simpa using arity
      simp only [List.length_cons, List.map_cons, selectArguments_cons, List.zip_cons_cons]
      cases marked : bmem live param.val <;> simp [marked, ih tail h]

/-- Every editable Rust edge arm uses its destination's mask. This
preserves argument order for jumps, branches and switch arms. -/
theorem filter_arm_bindings (live : opt.util.BitSet)
    {params : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {mask : Slice Bool}
    {before out : ssa.SsaTerm} {arm : Std.U32}
    {set : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm}
    (selected : opt.ir.arm_args_mut before arm = ok (some args, set))
    (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => bmem live id.val))
    (run : opt.rewrite.filter_edge_args before arm mask = ok out) :
    ∃ kept : alloc.vec.Vec ssa.ValId, out = set (some kept) ∧
      (params.filter (fun id => bmem live id.val)).zip kept.val =
        (params.zip args.val).filter (fun pair => bmem live pair.1.val) := by
  simp only [opt.rewrite.filter_edge_args, selected, bind_ok] at run
  change Std.bind (opt.rewrite.filter args.deref mask)
    (fun kept => ok (set (some kept))) = ok out at run
  rw [bind_eq_ok] at run
  obtain ⟨kept, filtered, equal⟩ := run
  have arity' : params.length = args.deref.val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using arity
  refine ⟨kept, (Result.ok_injective equal).symm, ?_⟩
  simpa only [BeamcProofs.Ssa.deref_val] using filter_edge_bindings live arity' maskBits filtered

/-- On a direct jump the selected setter leaves the destination unchanged. -/
theorem filter_jump_bindings (live : opt.util.BitSet) {target : ssa.BlockId}
    {params : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {mask : Slice Bool}
    {out : ssa.SsaTerm} (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => bmem live id.val))
    (run : opt.rewrite.filter_edge_args (.Jump target args) opt.ir.ARM_JUMP mask = ok out) :
    ∃ kept : alloc.vec.Vec ssa.ValId, out = .Jump target kept ∧
      (params.filter (fun id => bmem live id.val)).zip kept.val =
        (params.zip args.val).filter (fun pair => bmem live pair.1.val) := by
  have selected :
      opt.ir.arm_args_mut (.Jump target args) opt.ir.ARM_JUMP =
        ok (some args, fun input => .Jump target (match input with
          | some kept => kept
          | none => args)) := by
    simp only [opt.ir.arm_args_mut, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and]
    funext input
    cases input <;> rfl
  exact filter_arm_bindings live selected arity maskBits run

private def instructionRows (blocks : alloc.vec.Vec ssa.SsaBlock) :=
  blocks.val.map fun b => (b.id, b.instrs)

private theorem instructionRows_set {blocks : alloc.vec.Vec ssa.SsaBlock} {i : Std.Usize}
    {old next : ssa.SsaBlock} (inside : i.val < blocks.val.length)
    (read : old = blocks.val[i.val]) (same : (next.id, next.instrs) = (old.id, old.instrs)) :
    instructionRows (blocks.set i next) = instructionRows blocks := by
  unfold instructionRows
  rw [alloc.vec.Vec.set_val_eq, List.map_set, same]
  have idx : i.val < (blocks.val.map (fun b => (b.id, b.instrs))).length := by simpa using inside
  have shape : (old.id, old.instrs) =
      (blocks.val.map (fun b => (b.id, b.instrs)))[i.val] := by
    simp only [List.getElem_map, read]
  rw [shape, List.set_getElem_self idx]

private theorem edge_rewrite_projection {α : Type}
    (project : ssa.SsaBlock → α)
    (frame : ∀ b term, project { b with term } = project b)
    {source out : alloc.vec.Vec ssa.SsaBlock}
    {mask : alloc.vec.Vec Bool} {edges : alloc.vec.Vec (Std.U32 × Std.U32)}
    (run : opt.rewrite.dce_loop4_loop2 source mask edges 0#usize = ok out) :
    out.val.map project = source.val.map project := by
  unfold opt.rewrite.dce_loop4_loop2 at run
  refine loop_ind _ (fun (_, i) => edges.val.length - i.val)
    (fun (blocks, _) => blocks.val.map project = source.val.map project)
    (fun blocks => blocks.val.map project = source.val.map project) ?_ _ _ rfl run
  rintro ⟨blocks, i⟩ prior
  constructor
  · intro result step
    simp only [opt.rewrite.dce_loop4_loop2.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · have eq : blocks = result := by simpa using step
      exact eq ▸ prior
  · intro next step
    simp only [opt.rewrite.dce_loop4_loop2.body] at step
    split at step
    · rename_i hit
      have hlt : i.val < edges.val.length := by simpa using hit
      rw [bind_eq_ok] at step
      obtain ⟨⟨pred, arm⟩, _, step⟩ := step
      change (do
        let idx ← lift (UScalar.cast .Usize pred)
        let (b, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks idx
        let term ← opt.rewrite.filter_edge_args b.term arm mask.deref
        let i' ← i + 1#usize
        ok (cont (put { b with term }, i'))) = ok (cont next) at step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨block, put⟩, read, step⟩ := step
      obtain ⟨inside, eq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
      change (do
        let term ← opt.rewrite.filter_edge_args block.term arm mask.deref
        let i' ← i + 1#usize
        ok (cont (blocks.set (UScalar.cast .Usize pred) { block with term }, i'))) =
          ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨term, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i', incr, step⟩ := step
      simp at step
      subst next
      have nextIndex := add1_ok _ _ incr
      refine ⟨?_, by simp only; omega⟩
      simp only [alloc.vec.Vec.set_val_eq, List.map_set, frame]
      have index : (UScalar.cast .Usize pred).val < (blocks.val.map project).length := by
        simpa using inside
      have atBlock := congrArg project eq
      rw [atBlock, ← List.getElem_map project (h := index), List.set_getElem_self]
      exact prior
    · simp at step

private def parameterRow (live : opt.util.BitSet) (cursor index : Nat) (block : ssa.SsaBlock) :
    List ssa.ValId :=
  if index = 0 ∨ cursor ≤ index then block.params.val
  else block.params.val.filter (fun id => bmem live id.val)

private def ParameterRows (live : opt.util.BitSet) (source out : alloc.vec.Vec ssa.SsaBlock)
    (cursor : Nat) : Prop :=
  ∀ index, (out.val[index]?).map (·.params.val) =
    (source.val[index]?).map (parameterRow live cursor index)

private theorem ParameterRows.advance {live source current next cursor}
    (positive : 0 < cursor)
    (prior : ParameterRows live source current cursor)
    (replacement : (next.val[cursor]?).map (·.params.val) =
      ((current.val[cursor]?).map (·.params.val)).map (List.filter (fun id => bmem live id.val)))
    (other : ∀ i, i ≠ cursor →
      (next.val[i]?).map (·.params.val) = (current.val[i]?).map (·.params.val)) :
    ParameterRows live source next (cursor + 1) := by
  intro index
  by_cases same : index = cursor
  · subst index
    rw [replacement, prior cursor]
    cases source.val[cursor]? <;> simp [parameterRow, Nat.ne_of_gt positive]
  · rw [other index same, prior index]
    have beyond : cursor ≤ index ↔ cursor + 1 ≤ index := by omega
    cases source.val[index]? <;> simp [parameterRow, beyond]

/-- Rewriting parameters and incoming arguments preserves the instruction
list and filters exactly the non-ABI parameter rows. -/
private theorem parameter_rewrite_layout {source out : alloc.vec.Vec ssa.SsaBlock}
    {edges live flags}
    (run : opt.rewrite.dce_loop4 source edges live 1#usize flags = ok out) :
    instructionRows out = instructionRows source ∧
      ParameterRows live source out source.val.length := by
  unfold opt.rewrite.dce_loop4 at run
  refine loop_ind _ (fun (blocks, i, _) => blocks.val.length - i.val)
    (fun (blocks, i, _) => instructionRows blocks = instructionRows source ∧
      0 < i.val ∧ ParameterRows live source blocks i.val)
    (fun blocks => instructionRows blocks = instructionRows source ∧
      ParameterRows live source blocks source.val.length) ?_ _ _ ?_ run
  swap
  · refine ⟨rfl, by simp, ?_⟩
    intro index
    have present : index = 0 ∨ 1 ≤ index := by omega
    cases source.val[index]? <;> simp [parameterRow, present]
  rintro ⟨blocks, i, mask⟩ ⟨prior, positive, rows⟩
  have lengthEq : blocks.val.length = source.val.length :=
    by simpa [instructionRows] using congrArg List.length prior
  constructor
  · intro result step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨dead, _, step⟩ := step
      cases dead <;> simp [bind_eq_ok] at step
    · rename_i finish
      have eq : blocks = result := by simpa using step
      subst result
      have endBound : blocks.val.length ≤ i.val := by simpa using finish
      refine ⟨prior, ?_⟩
      intro index
      rw [rows index]
      cases atSource : source.val[index]? with
      | none => rfl
      | some old =>
        have inside := (List.getElem?_eq_some_iff.mp atSource).1
        have processed : ¬ i.val ≤ index := by omega
        simp [parameterRow, processed, Nat.not_le.mpr inside]
  · intro next step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rename_i hit
      have hlt : i.val < blocks.val.length := by simpa using hit
      rw [bind_eq_ok] at step
      obtain ⟨dead, scan, step⟩ := step
      cases dead
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨i', incr, step⟩ := step
        simp at step
        subst next
        have nextIndex := add1_ok _ _ incr
        let block := blocks.val[i.val]
        have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
            blocks i = ok block := by
          simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
            List.getElem?_eq_getElem hlt, block]
        have allLive := all_parameters_live read scan
        refine ⟨⟨prior, by omega, ?_⟩, by simp only; omega⟩
        rw [nextIndex]
        apply ParameterRows.advance positive rows _ (fun _ _ => rfl)
        simp only [List.getElem?_eq_getElem hlt, Option.map_some]
        exact congrArg some allLive.symm
      · simp only [↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨block, put⟩, read, step⟩ := step
        obtain ⟨inside, eq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
        let cleared := blocks.set i { block with params := alloc.vec.Vec.new ssa.ValId }
        change (do
          let empty ← alloc.vec.Vec.resize core.clone.CloneBool mask 0#usize false
          let (flags', params) ← opt.rewrite.dce_loop4_loop1 live empty 0#usize block.params
            (alloc.vec.Vec.new ssa.ValId)
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared i
          let incoming ← alloc.vec.Vec.index _ edges i
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) flags' incoming 0#usize
          let i' ← i + 1#usize
          ok (cont (out, i', flags'))) = ok (cont next) at step
        rw [bind_eq_ok] at step
        obtain ⟨empty, reset, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨⟨mask', params⟩, prune, step⟩ := step
        change (do
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared i
          let incoming ← alloc.vec.Vec.index _ edges i
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) mask' incoming 0#usize
          let i' ← i + 1#usize
          ok (cont (out, i', mask'))) = ok (cont next) at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨b, put⟩, read, step⟩ := step
        obtain ⟨inside', eq', rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
        let rebound := cleared.set i { b with params }
        change (do
          let incoming ← alloc.vec.Vec.index _ edges i
          let out ← opt.rewrite.dce_loop4_loop2 rebound mask' incoming 0#usize
          let i' ← i + 1#usize
          ok (cont (out, i', mask'))) = ok (cont next) at step
        rw [bind_eq_ok] at step
        obtain ⟨incoming, _, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨updated, rewrite, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨i', incr, step⟩ := step
        simp at step
        subst next
        have nextIndex := add1_ok _ _ incr
        have frame := (edge_rewrite_projection (fun b => (b.id, b.instrs))
            (fun _ _ => rfl) rewrite).trans
          ((instructionRows_set (next := { b with params }) inside' eq' rfl).trans
            (instructionRows_set (next := { block with params := alloc.vec.Vec.new ssa.ValId })
              inside eq rfl))
        have sameLength : updated.val.length = blocks.val.length := by
          simpa [instructionRows] using congrArg List.length frame
        have emptyMask : empty.val = [] := by
          have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool mask 0#usize false rfl
          rw [reset] at spec
          simpa [List.resize] using (WP.spec_ok empty).mp spec
        have filtered := (parameter_keep_mask live block.params emptyMask prune).2
        have argsFrame := edge_rewrite_projection (fun b => b.params.val) (fun _ _ => rfl) rewrite
        have atIndex (j : Nat) : (updated.val[j]?).map (·.params.val) =
            (rebound.val[j]?).map (·.params.val) := by
          simpa only [List.getElem?_map] using congrArg (fun ls : List (List ssa.ValId) => ls[j]?) argsFrame
        refine ⟨⟨frame.trans prior, by omega, ?_⟩, by simp only; omega⟩
        rw [nextIndex]
        apply ParameterRows.advance positive rows
        · rw [atIndex]
          simp only [rebound, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside',
            List.getElem?_eq_getElem inside, Option.map_some, ← eq, filtered]
        · intro j other
          rw [atIndex]
          have away : i.val ≠ j := Ne.symm other
          simp only [rebound, cleared, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne away]
    · simp at step

/-- Rewriting parameters and incoming arguments preserves the instruction
list at every block index. -/
theorem parameter_rewrite_frame {source out : alloc.vec.Vec ssa.SsaBlock} {edges live flags}
    (run : opt.rewrite.dce_loop4 source edges live 1#usize flags = ok out) :
    instructionRows out = instructionRows source :=
  (parameter_rewrite_layout run).1

theorem rewritten_parameter_row {source out : alloc.vec.Vec ssa.SsaBlock} {edges live flags}
    (run : opt.rewrite.dce_loop4 source edges live 1#usize flags = ok out)
    {index : Nat} {old : ssa.SsaBlock} (atSource : source.val[index]? = some old) :
    (out.val[index]?).map (·.params.val) = some
      (if index = 0 then old.params.val else old.params.val.filter (fun id => bmem live id.val)) := by
  have inRange := (List.getElem?_eq_some_iff.mp atSource).1
  have same := (parameter_rewrite_layout run).2 index
  simpa [atSource, parameterRow, Nat.not_le.mpr inRange] using same

/-- Parameter filtering preserves the instruction compactor's output at
each block index. -/
theorem parameters_keep_instruction_row {swept out : alloc.vec.Vec ssa.SsaBlock}
    {edges live flags} {i : Nat} {kept : ssa.SsaBlock}
    (run : opt.rewrite.dce_loop4 swept edges live 1#usize flags = ok out)
    (atSweep : swept.val[i]? = some kept) :
    ∃ final, out.val[i]? = some final ∧ final.instrs = kept.instrs := by
  have rows := parameter_rewrite_frame run
  have eq := congrArg (fun (entries : List (ssa.BlockId × alloc.vec.Vec ssa.SsaInstr)) =>
    entries[i]?) rows
  simp only [instructionRows, List.getElem?_map, atSweep, Option.map_some] at eq
  cases seen : out.val[i]? with
  | none => simp [seen] at eq
  | some final =>
    have instructionsEq : final.instrs = kept.instrs := by
      rw [seen] at eq
      exact congrArg Prod.snd (Option.some.inj eq)
    exact ⟨final, rfl, instructionsEq⟩

/-- The actual DCE result retains required instructions at their original
block index. This includes side-effecting instructions and every definition
selected by the completed live set. -/
theorem dce_keeps_required {source out : ssa.SsaFunction}
    (run : opt.rewrite.dce source = ok out) :
    ∃ live : opt.util.BitSet,
      ∀ (i : Nat) b, source.blocks.val[i]? = some b →
        ∃ final, out.blocks.val[i]? = some final ∧
          ∀ (j : Nat) ins, b.instrs.val[j]? = some ins → Required source.val_types.deref live ins →
            ins ∈ final.instrs.val := by
  obtain ⟨live, _, _, _, sweep, params, _⟩ := dce_sweep_stage run
  refine ⟨live, ?_⟩
  intro i b atSource
  obtain ⟨kept, atSweep, _, retained⟩ := sweep.2 i b atSource
  obtain ⟨final, atFinal, instructionsEq⟩ := parameters_keep_instruction_row params atSweep
  refine ⟨final, atFinal, fun j ins atIns required => ?_⟩
  rw [instructionsEq, retained]
  classical
  exact List.mem_filter.mpr ⟨List.mem_of_getElem? atIns, by simp [required]⟩

section Execution

open Spec PassSound Sim.SsaToMach

/-- A pruned parameter binding removes the matching argument at each dead
slot. Kept slots retain their original order and the values read before the
edge commits any writes. -/
inductive PrunedBindings (live : Nat → Prop) :
    List Ssa.ValId → List Val → List Ssa.ValId → List Val → Prop
  | nil : PrunedBindings live [] [] [] []
  | keep (rest : PrunedBindings live ps vs qs ws) :
      PrunedBindings live (p :: ps) (v :: vs) (p :: qs) (v :: ws)
  | drop (dead : ¬ live p) (rest : PrunedBindings live ps vs qs ws) :
      PrunedBindings live (p :: ps) (v :: vs) qs ws

/-- Removing several dead parameter bindings preserves every live register
on the target edge, including registers unaffected by the edge. -/
theorem pruned_bindings_refine {live : Nat → Prop} {ps qs : List Ssa.ValId}
    {vs ws : List Val} {src dst src' : Ssa.Env}
    (pruning : PrunedBindings live ps vs qs ws)
    (env : EnvRefines live src dst) (source : Ssa.setVs src ps vs = some src') :
    ∃ dst', Ssa.setVs dst qs ws = some dst' ∧ EnvRefines live src' dst' := by
  induction pruning generalizing src dst with
  | nil =>
    have eq : src = src' := Option.some.inj source
    subst src'
    exact ⟨dst, rfl, env⟩
  | @keep ps vs qs ws p v _ ih =>
    apply ih (src := Ssa.setV src p v) (dst := Ssa.setV dst p v) _ source
    intro x value hx read
    by_cases hm : x = p
    · simpa [Ssa.setV, hm] using read
    · simp only [Ssa.setV, hm, ↓reduceIte] at read ⊢
      exact env x value hx read
  | @drop p ps vs qs ws v dead _ ih =>
    apply ih (src := Ssa.setV src p v) _ source
    intro x value hx read
    have hm : x ≠ p := fun eq => dead (eq ▸ hx)
    exact env x value hx (by simpa [Ssa.setV, hm] using read)

/-- A dead write advances only the source instruction pointer and preserves
agreement on every register read by the compacted code. -/
theorem dead_instruction_stutters {p : Ssa.Program} {live : Nat → Prop}
    {i : Ssa.Instr} {s next : Ssa.State} {t : Ssa.Env} {event : Option Ssa.Event}
    (dead : DeadEffect live p i)
    (related : EnvRefines live s.env t)
    (step : Ssa.stepInstr p s i = .next event next) :
    event = none ∧ next = { s with ip := s.ip + 1, env := next.env } ∧
      EnvRefines live next.env t := by
  rw [← instr_exec] at step
  rcases dead s.env with stuck | ⟨ds, vs, write, deadOutputs⟩
  · rw [stuck] at step
    cases step
  · rw [write] at step
    simp only [sourceExecute] at step
    cases updated : Ssa.setVs s.env ds vs with
    | none => simp [updated] at step
    | some env =>
      simp only [updated, Ssa.StepRes.next.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      exact ⟨rfl, rfl, related.ignoreWrites updated deadOutputs⟩

end Execution

end BeamcProofs.Opt.Extracted.InstDce
