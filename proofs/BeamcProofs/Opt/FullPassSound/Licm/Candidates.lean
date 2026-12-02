import BeamcProofs.Opt.FullPassSound.Licm.MotionRows
import BeamcProofs.Opt.FullPassSound.Licm.Production
import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok deref_val)
open Extracted (loop_partial)

private abbrev Values := alloc.vec.Vec ssa.ValId
private abbrev Sites := alloc.vec.Vec opt.cfg.DefSite
private abbrev Position := U32 × U32

private theorem mark_destinations {values : Values} {moved next : opt.util.BitSet}
    (run : opt.licm.licm_loop0_loop1_loop0_loop0 moved values 0#usize = ok next) :
    ∀ v : ssa.ValId, bmem next v.val = true ↔ bmem moved v.val = true ∨ v ∈ values.val := by
  unfold opt.licm.licm_loop0_loop1_loop0_loop0 at run
  refine loop_partial _
    (fun (s, i) => ∀ v : ssa.ValId, bmem s v.val = true ↔
      bmem moved v.val = true ∨ v ∈ values.val.take i.val)
    (fun s => ∀ v : ssa.ValId, bmem s v.val = true ↔ bmem moved v.val = true ∨ v ∈ values.val)
    ?_ _ (by simp) _ run
  rintro ⟨s, i⟩ inv
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop1_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i past
      cases Result.ok_injective done
      have past' : values.val.length ≤ i.val := by simpa using past
      simpa only [List.take_of_length_le past'] using inv
  · rintro ⟨output, next⟩ step
    simp only [opt.licm.licm_loop0_loop1_loop0_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [lift, bind_ok, bind_eq_ok] at step
    obtain ⟨v, lookup, ⟨flag, marks⟩, inserted, step⟩ := step
    change Std.bind (i + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨nextIndex, increment, step⟩ := step
    cases Result.ok_injective step
    obtain ⟨set, insert, property⟩ := insert_spec s (UScalar.cast .Usize v)
    have agreed : output = set := congrArg Prod.snd (Result.ok_injective (inserted.symm.trans insert))
    obtain ⟨inside, located⟩ := vidx_ok _ _ _ lookup
    intro id
    rw [agreed, property, Bool.or_eq_true, inv, cast_usize, decide_eq_true_eq,
      add1_ok _ _ increment, List.take_succ_eq_append_getElem inside, ← located,
      List.mem_append, List.mem_singleton]
    have same : id.val = v.val ↔ id = v := ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    rw [same]
    tauto

/-- A selected instruction writes one of the recorded value IDs. -/
def DefinesAt (f : ssa.SsaFunction) (position : Position) (value : ssa.ValId) : Prop :=
  ∃ instruction destinations, instructionAt f position = some instruction ∧
    opt.ir.instr_defs instruction (alloc.vec.Vec.new _) = ok destinations ∧ value ∈ destinations.val

private def MovedBy (f : ssa.SsaFunction) (positions : List Position) (value : ssa.ValId) : Prop :=
  ∃ position ∈ positions, DefinesAt f position value

/-- Every operand of an actual candidate comes from a definition outside
the natural loop or from a candidate earlier in the same insertion list. -/
def HoistCandidate (p : ssa.SsaProgram) (fi : Usize) (fx : opt.facts.Facts)
    (f : ssa.SsaFunction) (body : opt.util.BitSet) (defs : Sites)
    (prior : List Position) (position : Position) : Prop :=
  ∃ instruction, instructionAt f position = some instruction ∧
    bmem body position.1.val = true ∧
    opt.licm.speculatable p fi fx instruction = ok true ∧
    opt.ir.instr_side_exit instruction = ok none ∧
    ∃ uses, opt.ir.instr_uses instruction (alloc.vec.Vec.new _) = ok uses ∧
      ∀ value ∈ uses.val, MovedBy f prior value ∨
        ∃ defn, defs.val[value.val]? = some defn ∧
          opt.licm.defined_in_loop defn body = ok false

/-- The production candidate list, in the same order in which the
instructions execute at the preheader. -/
inductive CandidatesInOrder (p : ssa.SsaProgram) (fi : Usize) (fx : opt.facts.Facts)
    (f : ssa.SsaFunction) (body : opt.util.BitSet) (defs : Sites) : List Position → Prop where
  | nil : CandidatesInOrder p fi fx f body defs []
  | append {prior : List Position} {position : Position}
      (earlier : CandidatesInOrder p fi fx f body defs prior)
      (valid : HoistCandidate p fi fx f body defs prior position) :
      CandidatesInOrder p fi fx f body defs (prior ++ [position])

private theorem moved_by_append {f : ssa.SsaFunction} {prior : List Position}
    {position : Position} {value : ssa.ValId} :
    MovedBy f (prior ++ [position]) value ↔ MovedBy f prior value ∨ DefinesAt f position value := by
  simp only [MovedBy, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨pos, prev | rfl, defined⟩
    · exact .inl ⟨pos, prev, defined⟩
    · exact .inr defined
  · rintro (⟨pos, prev, defined⟩ | defined)
    · exact ⟨pos, .inl prev, defined⟩
    · exact ⟨position, .inr rfl, defined⟩

private theorem candidate_selected {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {loopBody moved added : opt.util.BitSet} {defs : Sites}
    {row col next : Usize} {before after : CandidatePositions}
    (step : opt.licm.licm_loop0_loop1_loop0.body p.atom_table p.functions p.exports p.literals
      p.on_load p.records fi fx loopBody defs row f moved before col =
        ok (cont (added, after, next))) :
    next.val = col.val + 1 ∧
      ((added = moved ∧ after = before) ∨
      ∃ block instr values,
        f.blocks.val[row.val]? = some block ∧ block.instrs.val[col.val]? = some instr ∧
        opt.licm.speculatable p fi fx instr = ok true ∧
        opt.licm.operands_invariant defs.deref loopBody moved instr = ok true ∧
        opt.ir.instr_defs instr (alloc.vec.Vec.new _) = ok values ∧
        opt.licm.licm_loop0_loop1_loop0_loop0 moved values 0#usize = ok added ∧
        after.val = before.val ++ [(UScalar.cast .U32 row, UScalar.cast .U32 col)]) := by
  have unchanged (result : Std.bind (col + 1#usize)
      (fun index => ok (.cont (moved, before, index))) =
      ok (.cont (added, after, next) : ControlFlow (opt.util.BitSet × CandidatePositions × Usize)
        (opt.util.BitSet × CandidatePositions))) :
      next.val = col.val + 1 ∧ added = moved ∧ after = before := by
    rw [bind_eq_ok] at result
    obtain ⟨cursor, advance, result⟩ := result
    cases Result.ok_injective result
    exact ⟨add1_ok _ _ advance, rfl, rfl⟩
  simp only [opt.licm.licm_loop0_loop1_loop0.body] at step
  rw [bind_eq_ok] at step
  obtain ⟨block, blockRead, step⟩ := step
  split at step
  swap
  · cases Result.ok_injective step
  rw [bind_eq_ok] at step
  obtain ⟨instruction, instrRead, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨allowed, candidate, step⟩ := step
  cases allowed with
  | false => exact ⟨(unchanged step).1, .inl (unchanged step).2⟩
  | true =>
    change Std.bind (opt.licm.operands_invariant defs.deref loopBody moved instruction) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨invariant, checked, step⟩ := step
    cases invariant with
    | false => exact ⟨(unchanged step).1, .inl (unchanged step).2⟩
    | true =>
      change Std.bind (opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId)) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨values, defs, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨marks, mark, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨positions, pushed, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨cursor, advance, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨bounded, located⟩ := vidx_ok _ _ _ blockRead
      obtain ⟨inside, atColumn⟩ := vidx_ok _ _ _ instrRead
      exact ⟨add1_ok _ _ advance, .inr ⟨block, instruction, values,
        List.getElem?_eq_some_iff.mpr ⟨bounded, located.symm⟩,
        List.getElem?_eq_some_iff.mpr ⟨inside, atColumn.symm⟩,
        candidate, checked, defs, mark, push_ok _ _ _ pushed⟩⟩


private structure ValidSelection (p : ssa.SsaProgram) (fi : Usize) (fx : opt.facts.Facts)
    (f : ssa.SsaFunction) (body : opt.util.BitSet) (defs : Sites)
    (moved : opt.util.BitSet) (positions : List Position) : Prop where
  ordered : CandidatesInOrder p fi fx f body defs positions
  distinct : positions.Nodup
  marks : ∀ v : ssa.ValId, bmem moved v.val = true ↔ MovedBy f positions v

private theorem u32_index_fits {index : Usize} (bound : index.val < 2 ^ 32) :
    (UScalar.cast .U32 index).val = index.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt bound]

private theorem scan_one_block {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {body start final : opt.util.BitSet} {defs : Sites}
    {raw : U32} {old new : CandidatePositions}
    (columnsFit : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ 2 ^ 32)
    (selected : bmem body raw.val = true)
    (freshRow : ∀ pos ∈ old.val, pos.1 ≠ raw)
    (initial : ValidSelection p fi fx f body defs start old.val)
    (run : opt.licm.licm_loop0_loop1_loop0 p.atom_table p.functions p.exports p.literals
      p.on_load p.records fi fx body defs start old (UScalar.cast .Usize raw) f 0#usize =
        ok (final, new)) :
    ValidSelection p fi fx f body defs final new.val ∧
      ∀ pos ∈ new.val, pos ∈ old.val ∨ pos.1 = raw := by
  let row := UScalar.cast .Usize raw
  have rowValue : row.val = raw.val := cast_usize raw
  have castRow : UScalar.cast .U32 row = raw := by
    apply UScalar.eq_of_val_eq
    rw [u32_index_fits, rowValue]
    rw [rowValue, ← UScalarTy.U32_numBits_eq]
    exact raw.bv.isLt
  unfold opt.licm.licm_loop0_loop1_loop0 at run
  refine loop_partial _
    (fun (moved, coords, cursor) => ValidSelection p fi fx f body defs moved coords.val ∧
      (∀ pos ∈ coords.val, pos ∈ old.val ∨ pos.1 = raw) ∧
      (∀ pos ∈ coords.val, pos.1 = raw → pos.2.val < cursor.val))
    (fun (moved, coords) => ValidSelection p fi fx f body defs moved coords.val ∧
      (∀ pos ∈ coords.val, pos ∈ old.val ∨ pos.1 = raw)) ?_ _
    ⟨initial, fun _ reached => .inl reached, fun _ reached here => (freshRow _ reached here).elim⟩ _ run
  rintro ⟨moved, coords, cursor⟩ ⟨valid, rows, earlier⟩
  constructor
  · rintro ⟨output, results⟩ finished
    simp only [opt.licm.licm_loop0_loop1_loop0.body, bind_eq_ok] at finished
    obtain ⟨_, _, finished⟩ := finished
    split at finished
    · simp only [bind_eq_ok] at finished
      obtain ⟨_, _, candidate, _, finished⟩ := finished
      cases candidate
      · simp [bind_eq_ok] at finished
      · change Std.bind (opt.licm.operands_invariant defs.deref body moved _) _ = _ at finished
        rw [bind_eq_ok] at finished
        obtain ⟨available, _, finished⟩ := finished
        cases available <;> simp [bind_eq_ok] at finished
    · cases Result.ok_injective finished
      exact ⟨valid, rows⟩
  · rintro ⟨marks, collected, index⟩ stepped
    obtain ⟨next, noChange | changed⟩ := candidate_selected stepped
    · obtain ⟨rfl, rfl⟩ := noChange
      exact ⟨valid, rows, fun pos reached atRow =>
        (earlier pos reached atRow).trans_le (by omega)⟩
    · obtain ⟨block, instruction, dests, atBlock, atInstr, speculates, qualified, writes, mark, positions⟩ :=
        changed
      have castCol : (UScalar.cast .U32 cursor).val = cursor.val :=
        u32_index_fits ((List.getElem?_eq_some_iff.mp atInstr).1.trans_le
          (columnsFit block (List.mem_of_getElem? atBlock)))
      let pos : Position := (raw, UScalar.cast .U32 cursor)
      have atPosition : instructionAt f pos = some instruction := by
        have oldRow : f.blocks.val[raw.val]? = some block := by simpa only [cast_usize] using atBlock
        simpa only [instructionAt, pos, oldRow, Option.bind_some, castCol] using atInstr
      have extend : collected.val = coords.val ++ [pos] := by
        change _ = _ ++ [(UScalar.cast .U32 row, UScalar.cast .U32 cursor)] at positions
        simpa only [castRow, pos] using positions
      obtain ⟨uses, needed, independent⟩ := Extracted.Licm.invariant_operands qualified
      have candidate : HoistCandidate p fi fx f body defs coords.val pos := by
        refine ⟨instruction, atPosition, selected, speculates, Extracted.Licm.speculatable_no_side_exit speculates,
          uses, needed, ?_⟩
        intro v read
        rcases independent v read with marked | outside
        · exact .inl ((valid.marks v).mp marked)
        · exact .inr (by simpa only [deref_val] using outside)
      have new : pos ∉ coords.val := by
        intro found
        have impossible := earlier pos found (by rfl)
        change (UScalar.cast .U32 cursor).val < cursor.val at impossible
        simp [castCol] at impossible
      change ValidSelection p fi fx f body defs marks collected.val ∧
        (∀ pos ∈ collected.val, pos ∈ old.val ∨ pos.1 = raw) ∧
        (∀ pos ∈ collected.val, pos.1 = raw → pos.2.val < index.val)
      rw [extend]
      refine ⟨⟨valid.ordered.append candidate, List.nodup_append.mpr ⟨valid.distinct, by simp, ?_⟩, ?_⟩,
        ?_, ?_⟩
      · intro a atA b atB same
        have equal : b = pos := List.mem_singleton.mp atB
        have atPos : a = pos := same.trans equal
        exact new (atPos ▸ atA)
      · intro v
        rw [mark_destinations mark, valid.marks, moved_by_append]
        have exactDefinition : DefinesAt f pos v ↔ v ∈ dests.val := by
          constructor
          · rintro ⟨i, values, observed, enumerated, member⟩
            have same : i = instruction := Option.some.inj (observed.symm.trans atPosition)
            subst i
            have output : values = dests := Result.ok_injective (enumerated.symm.trans writes)
            exact output ▸ member
          · exact fun member => ⟨instruction, dests, atPosition, writes, member⟩
        rw [exactDefinition]
      · intro p atP
        rcases List.mem_append.mp atP with prior | here
        · exact rows p prior
        · cases List.mem_singleton.mp here
          exact .inr rfl
      · intro p atP fromRow
        rcases List.mem_append.mp atP with prior | here
        · exact (earlier p prior fromRow).trans_le (by omega)
        · cases List.mem_singleton.mp here
          change (UScalar.cast .U32 cursor).val < index.val
          rw [castCol, next]
          exact Nat.lt_succ_self _


private theorem current_not_in_prior {order : List U32} {i : Nat} {raw : U32}
    (distinct : order.Nodup) (found : order[i]? = some raw) :
    raw ∉ order.take i := by
  obtain ⟨bounded, equal⟩ := List.getElem?_eq_some_iff.mp found
  intro before
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp before
  have jPast : j < i := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atJ).1
    (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt jPast] at atJ
  obtain ⟨jBound, jValue⟩ := List.getElem?_eq_some_iff.mp atJ
  have same := distinct.getElem_inj_iff.mp (equal.trans jValue.symm)
  omega

/-- The extracted scan yields distinct original instructions in dependency
order. The size bound keeps the extracted column casts exact. -/
theorem HoistRound.candidate_order {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    (columnsFit : ∀ block ∈ round.source.blocks.val, block.instrs.val.length ≤ 2 ^ 32) :
    ∃ defs, opt.cfg.def_sites round.source = ok defs ∧
      round.candidates.val.Nodup ∧
      CandidatesInOrder p fi fx round.source round.body defs round.candidates.val := by
  have nodup := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo round.built)
  have run := round.selected
  simp only [scanCandidates, round.sourceRead, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨defs, defined, run⟩ := run
  obtain ⟨empty, allocated, emptyMarks⟩ := new_spec round.source.val_types.len
  rw [allocated, bind_ok, bind_eq_ok] at run
  obtain ⟨scan, actual, completed⟩ := run
  have agrees := Result.ok_injective completed
  let IsValid := ValidSelection p fi fx round.source round.body defs
  have done :
      scan.2.2.2.2.2.2.2.val.Nodup ∧
        CandidatesInOrder p fi fx round.source round.body defs scan.2.2.2.2.2.2.2.val := by
    unfold opt.licm.licm_loop0_loop1 at actual
    refine loop_partial _
      (fun (moved, coords, i) => IsValid moved coords.val ∧
        ∀ pos ∈ coords.val, pos.1 ∈ round.graph.rpo.val.take i.val)
      (fun result => result.2.2.2.2.2.2.2.val.Nodup ∧
        CandidatesInOrder p fi fx round.source round.body defs result.2.2.2.2.2.2.2.val) ?_ _
      ⟨⟨.nil, by simp, by simp [emptyMarks, MovedBy]⟩, by simp⟩ _ actual
    rintro ⟨marked, coords, i⟩ ⟨valid, prior⟩
    constructor
    · intro output finished
      simp only [opt.licm.licm_loop0_loop1.body] at finished
      split at finished
      · simp only [lift, bind_ok, bind_eq_ok] at finished
        obtain ⟨_, _, member, _, finished⟩ := finished
        cases member
        · simp [bind_eq_ok] at finished
        · simp only [ite_true, round.sourceRead, bind_ok, bind_eq_ok] at finished
          obtain ⟨⟨newSet, newCoords⟩, _, finished⟩ := finished
          change Std.bind (i + 1#usize) _ = _ at finished
          simp [bind_eq_ok] at finished
      · cases Result.ok_injective finished
        exact ⟨valid.distinct, valid.ordered⟩
    · rintro ⟨after, results, next⟩ step
      simp only [opt.licm.licm_loop0_loop1.body] at step
      split at step
      swap
      · cases Result.ok_injective step
      simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨raw, read, member, inBody, step⟩ := step
      obtain ⟨inside, atRaw⟩ := vidx_ok _ _ _ read
      have atIndex : round.graph.rpo.val[i.val]? = some raw :=
        List.getElem?_eq_some_iff.mpr ⟨inside, atRaw.symm⟩
      have oldRows : ∀ pos ∈ coords.val, pos.1 ≠ raw := by
        intro pos reaches equal
        exact current_not_in_prior nodup atIndex (equal ▸ prior pos reaches)
      have extendRows (j : Usize) (advanced : i + 1#usize = ok j) :
          round.graph.rpo.val.take j.val = round.graph.rpo.val.take i.val ++ [raw] := by
        rw [add1_ok _ _ advanced, List.take_succ_eq_append_getElem inside, ← atRaw]
      cases member with
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at step
        obtain ⟨j, inc, step⟩ := step
        cases Result.ok_injective step
        refine ⟨valid, fun pos reaches => ?_⟩
        rw [extendRows _ inc]
        exact List.mem_append_left _ (prior pos reaches)
      | true =>
        simp only [ite_true, round.sourceRead, bind_ok, bind_eq_ok] at step
        obtain ⟨⟨newSet, newCoords⟩, scanned, step⟩ := step
        change Std.bind (i + 1#usize) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨j, inc, step⟩ := step
        cases Result.ok_injective step
        have bit : bmem round.body raw.val = true := by
          simpa only [BeamcCore.Opt.InterfProofs.contains_eq, cast_usize, Result.ok.injEq] using inBody
        obtain ⟨certified, rows⟩ := scan_one_block columnsFit bit oldRows valid scanned
        refine ⟨certified, fun pos reaches => ?_⟩
        rw [extendRows _ inc]
        rcases rows pos reaches with earlier | current
        · exact List.mem_append_left _ (prior pos earlier)
        · exact List.mem_append_right _ (List.mem_singleton.mpr current)
  exact ⟨defs, defined, agrees ▸ done⟩

end BeamcProofs.Opt.FullPassSound.Licm
