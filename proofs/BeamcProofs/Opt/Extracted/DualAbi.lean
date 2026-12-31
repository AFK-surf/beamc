import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize loop_ind push_ok sidx_ok spec_iff_ok vidx_ok)

/-- The parameter check used by the real witness validator accepts exactly
the original representation or a boxed Term specialized to a raw number. -/
theorem param_change_spec (old new : ssa.ValType) :
    (opt.dualabi.param_change old new = ok (true, false) ↔ old = new) ∧
    (opt.dualabi.param_change old new = ok (true, true) ↔
      old = .Term ∧ (new = .I64 ∨ new = .F64)) := by
  cases old <;> cases new <;> simp [opt.dualabi.param_change, opt.dualabi.same_val_type]

private theorem boxed_ne (conv : ssa.CallConv) :
    core.cmp.PartialEq.ne.trait_default ssa.CallConv.Insts.CoreCmpPartialEqCallConv
      conv .Boxed = ok (match conv with | .Boxed => false | .UnboxedWorker => true) := by
  cases conv <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ssa.CallConv.Insts.CoreCmpPartialEqCallConv.eq, ssa.CallConv.read_discriminant]

/-- An accepted witness has an in-range original entry using the boxed
convention. Both arities agree and the original code is outside the NIF path. -/
theorem valid_signature {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    {w : witness.FuncTypeWitness} (accepted : opt.dualabi.valid p facts w = ok true) :
    w.specialize_unboxed = true ∧ ∃ f,
      p.functions.val[w.func.val]? = some f ∧ opt.callgraph.is_nif_stub f = ok false ∧
      f.conv = .Boxed ∧ w.param_types.val.length = f.param_types.val.length ∧
      w.ret_types.val.length = f.ret_types.val.length := by
  unfold opt.dualabi.valid at accepted
  simp only [lift, bind_ok] at accepted
  split at accepted
  · rename_i requested
    split at accepted
    · simp at accepted
    · rw [bind_eq_ok] at accepted
      obtain ⟨f, read, accepted⟩ := accepted
      obtain ⟨bound, loaded⟩ := vidx_ok _ _ _ read
      rw [bind_eq_ok] at accepted
      obtain ⟨nif, stub, accepted⟩ := accepted
      cases nif
      · simp only [Bool.false_eq_true, ↓reduceIte] at accepted
        have boxed : f.conv = .Boxed := by
          cases conv : f.conv
          · rfl
          · simp [conv, boxed_ne] at accepted
        simp only [boxed, boxed_ne, bind_ok, Bool.false_eq_true, ↓reduceIte] at accepted
        split at accepted
        · simp at accepted
        · rename_i params
          split at accepted
          · simp at accepted
          · rename_i rets
            have actual : p.functions.val[w.func.val]? = some f := by
              have selected := (List.getElem?_eq_getElem bound).trans (congrArg some loaded.symm)
              simpa only [cast_usize] using selected
            exact ⟨requested, f, actual, stub, boxed, by simpa using params, by simpa using rets⟩
      · simp at accepted
  · simp at accepted

theorem val_types_clone (v : alloc.vec.Vec ssa.ValType) :
    alloc.vec.CloneVec.clone ssa.ValType.Insts.CoreCloneClone v = ok v := by
  have hclone := Slice.clone_spec (s := v.slice)
    (clone := ssa.ValType.Insts.CoreCloneClone.clone) (fun _ _ => rfl)
  obtain ⟨s, hs, he⟩ := (spec_iff_ok _ _).mp hclone
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValType.Insts.CoreCloneClone.clone v.slice) _ = _
  rw [hs, bind_ok]

/-- The specialization record states the original and new signatures in the
actual result of the Rust pass's witness dispatcher. -/
theorem apply_witness_signatures {p q : ssa.SsaProgram} {facts finalFacts : opt.facts.Facts}
    {fi : Std.Usize} {w : witness.FuncTypeWitness} {spec : opt.dualabi.Spec}
    (run : opt.dualabi.apply_witness p facts fi w = ok (spec, q, finalFacts)) :
    ∃ original,
      p.functions.val[fi.val]? = some original ∧ spec.wrapper = fi ∧
      spec.params = w.param_types ∧ spec.rets = w.ret_types ∧
      spec.orig_params = original.param_types ∧ spec.orig_rets = original.ret_types := by
  unfold opt.dualabi.apply_witness at run
  rw [bind_eq_ok] at run
  obtain ⟨original, source, run⟩ := run
  obtain ⟨inside, read⟩ := vidx_ok _ _ _ source
  simp only [val_types_clone, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨worker, program, updated⟩, _, run⟩ := run
  change Std.bind (p.functions.len + 1#usize) (fun next =>
    Std.bind (if program.functions.len > next then ok (some next) else ok none) (fun generic =>
      ok (({
        wrapper := fi
        worker := worker
        params := w.param_types
        rets := w.ret_types
        orig_params := original.param_types
        orig_rets := original.ret_types
        generic := generic
      } : opt.dualabi.Spec), program, updated))) = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨next, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨generic, _, run⟩ := run
  have record := congrArg Prod.fst (Result.ok_injective run)
  change _ = spec at record
  subst spec
  exact ⟨original, (List.getElem?_eq_getElem inside).trans (congrArg some read.symm),
    rfl, rfl, rfl, rfl, rfl⟩

/-- Every specialization recorded by the pass came from a witness examined
against the program and facts at its own iteration, after earlier updates. -/
def Applied (ws : Slice witness.FuncTypeWitness) (spec : opt.dualabi.Spec) : Prop :=
  ∃ w ∈ ws.val, ∃ (p q : ssa.SsaProgram) (facts finalFacts : opt.facts.Facts)
    (fi : Std.Usize) (marks : opt.util.BitSet),
    fi.val = w.func.val ∧ opt.util.BitSet.contains marks fi = ok false ∧
    opt.dualabi.valid p facts w = ok true ∧
    opt.dualabi.apply_witness p facts fi w = ok (spec, q, finalFacts)

/-- A production iteration skips the witness or appends exactly its new
specialization, using the program and facts left by preceding iterations. -/
inductive WitnessStep (ws : Slice witness.FuncTypeWitness) (index : Nat)
    (p : ssa.SsaProgram) (start : List opt.dualabi.Spec) :
    ssa.SsaProgram → List opt.dualabi.Spec → Prop where
  | skip : WitnessStep ws index p start p start
  | apply {w : witness.FuncTypeWitness} {facts updated : opt.facts.Facts}
      {marked : opt.util.BitSet} {q : ssa.SsaProgram} {spec : opt.dualabi.Spec} :
      ws.val[index]? = some w →
      opt.util.BitSet.contains marked (UScalar.cast .Usize w.func) = ok false →
      opt.dualabi.valid p facts w = ok true →
      opt.dualabi.apply_witness p facts (UScalar.cast .Usize w.func) w = ok (spec, q, updated) →
      WitnessStep ws index p start q (start ++ [spec])

private theorem scan_body {ws : Slice witness.FuncTypeWitness} {p q : ssa.SsaProgram}
    {facts finalFacts : opt.facts.Facts} {marks finalMarks : opt.util.BitSet}
    {start finish : alloc.vec.Vec opt.dualabi.Spec} {index nextIndex : Std.Usize}
    (run : opt.dualabi.dual_abi_loop.body ws p facts marks start index =
      ok (.cont (q, finalFacts, finalMarks, finish, nextIndex))) :
    nextIndex.val = index.val + 1 ∧
      WitnessStep ws index.val p start.val q finish.val ∧
      ∀ entry ∈ finish.val, entry ∈ start.val ∨ Applied ws entry := by
  unfold opt.dualabi.dual_abi_loop.body at run
  dsimp only at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨w, read, run⟩ := run
    obtain ⟨within, atWitness⟩ := sidx_ok _ _ _ read
    have selected := (List.getElem?_eq_getElem within).trans (congrArg some atWitness.symm)
    have member : w ∈ ws.val := List.mem_of_getElem? selected
    simp only [lift, bind_ok] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨p', facts', marks', out⟩, changes, run⟩ := run
    change Std.bind (index + 1#usize) (fun next =>
      ok (ControlFlow.cont (p', facts', marks', out, next))) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨inc, increment, run⟩ := run
    have indexEq := add1_ok _ _ increment
    have final := Result.ok_injective run
    cases final
    refine ⟨indexEq, ?_⟩
    split at changes
    · rw [bind_eq_ok] at changes
      obtain ⟨already, contains, changes⟩ := changes
      cases already
      · simp only [Bool.false_eq_true, ↓reduceIte] at changes
        rw [bind_eq_ok] at changes
        obtain ⟨accepted, check, changes⟩ := changes
        cases accepted
        · simp at changes
          obtain ⟨rfl, _, _, rfl⟩ := changes
          exact ⟨.skip, fun _ listed => .inl listed⟩
        · simp only [↓reduceIte] at changes
          rw [bind_eq_ok] at changes
          obtain ⟨⟨_, changedMarks⟩, _, changes⟩ := changes
          change Std.bind (opt.dualabi.apply_witness p facts (UScalar.cast .Usize w.func) w)
            (fun (spec, result, updatedFacts) => Std.bind (alloc.vec.Vec.push start spec)
              (fun recorded => ok (result, updatedFacts, changedMarks, recorded))) = _ at changes
          rw [bind_eq_ok] at changes
          obtain ⟨⟨spec, result, updatedFacts⟩, applied, changes⟩ := changes
          change Std.bind (alloc.vec.Vec.push start spec)
            (fun recorded => ok (result, updatedFacts, changedMarks, recorded)) = _ at changes
          rw [bind_eq_ok] at changes
          obtain ⟨recorded, pushed, changes⟩ := changes
          cases Result.ok_injective changes
          have appended := push_ok _ _ _ pushed
          refine ⟨appended.symm ▸ .apply selected contains check applied, ?_⟩
          intro entry listed
          rw [appended, List.mem_append, List.mem_singleton] at listed
          refine listed.imp_right fun same => ?_
          subst entry
          exact ⟨w, member, p, _, facts, _, UScalar.cast .Usize w.func, marks,
            cast_usize _, contains, check, applied⟩
      · simp at changes
        obtain ⟨rfl, _, _, rfl⟩ := changes
        exact ⟨.skip, fun _ listed => .inl listed⟩
    · simp at changes
      obtain ⟨rfl, _, _, rfl⟩ := changes
      exact ⟨.skip, fun _ listed => .inl listed⟩
  · simp at run

theorem dual_abi_applies_only_valid_witnesses {p q : ssa.SsaProgram} {facts finalFacts : opt.facts.Facts}
    {ws : Slice witness.FuncTypeWitness} {marks finalMarks : opt.util.BitSet}
    {out : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marks = ok (out, q, finalFacts, finalMarks)) :
    ∀ spec ∈ out.val, Applied ws spec := by
  unfold opt.dualabi.dual_abi opt.dualabi.dual_abi_loop at run
  let invariant (results : alloc.vec.Vec opt.dualabi.Spec) := ∀ spec ∈ results.val, Applied ws spec
  refine loop_ind _ (fun state => ws.val.length - state.2.2.2.2.val)
    (fun (state : ssa.SsaProgram × opt.facts.Facts × opt.util.BitSet ×
      alloc.vec.Vec opt.dualabi.Spec × Std.Usize) => invariant state.2.2.2.1)
    (fun result => invariant result.1) ?_ _ _ (by simp [invariant]) run
  rintro ⟨p, facts, marks, start, k⟩ prior
  constructor
  · rintro ⟨out, q, finalFacts, finalMarks⟩ done
    simp only [opt.dualabi.dual_abi_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact prior
  · rintro ⟨q, finalFacts, finalMarks, finish, nextIndex⟩ step
    obtain ⟨indexEq, _, listed⟩ := scan_body step
    have notDone : k.val < ws.val.length := by
      by_contra! beyond
      have endLoop : ¬ k < Slice.len ws := by simpa using beyond
      simp [opt.dualabi.dual_abi_loop.body, endLoop] at step
    refine ⟨?_, ?_⟩
    · intro spec member
      exact (listed spec member).elim (prior spec) id
    · change ws.val.length - nextIndex.val < ws.val.length - k.val
      omega

/-- The witness list is traversed from left to right, recording the
specializations in the order in which their edits take effect. -/
inductive WitnessSequence (ws : Slice witness.FuncTypeWitness) (source : ssa.SsaProgram) :
    Nat → ssa.SsaProgram → List opt.dualabi.Spec → Prop where
  | initial : WitnessSequence ws source 0 source []
  | advance {index : Nat} {p q : ssa.SsaProgram} {start finish : List opt.dualabi.Spec} :
      WitnessSequence ws source index p start → WitnessStep ws index p start q finish →
      WitnessSequence ws source (index + 1) q finish

theorem production_sequence {p q : ssa.SsaProgram} {facts finalFacts : opt.facts.Facts}
    {ws : Slice witness.FuncTypeWitness} {marks finalMarks : opt.util.BitSet}
    {out : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marks = ok (out, q, finalFacts, finalMarks)) :
    WitnessSequence ws p ws.val.length q out.val := by
  unfold opt.dualabi.dual_abi opt.dualabi.dual_abi_loop at run
  refine loop_partial _
    (fun (cur, _, _, specs, index) =>
      index.val ≤ ws.val.length ∧ WitnessSequence ws p index.val cur specs.val)
    (fun (specs, cur, _, _) => WitnessSequence ws p ws.val.length cur specs.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨cur, known, seen, specs, index⟩ ⟨within, prior⟩
  constructor
  · intro result stop
    simp only [opt.dualabi.dual_abi_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i endOfList
      cases Result.ok_injective stop
      have endIndex : index.val = ws.val.length := le_antisymm within (by simpa using endOfList)
      exact endIndex ▸ prior
  · rintro ⟨cur', known', seen', specs', next⟩ step
    obtain ⟨increment, action, _⟩ := scan_body step
    have inside : index.val < ws.val.length := by
      by_contra! beyond
      have endOfList : ¬ index < Slice.len ws := by simpa using beyond
      simp [opt.dualabi.dual_abi_loop.body, endOfList] at step
    exact ⟨by omega, increment.symm ▸ .advance prior action⟩

/-- The extracted scan has checked every block before `n`. A positive `seen`
records at least one accepted return. -/
def FloatChecks (f : ssa.SsaFunction) (cf : opt.util.BitSet) (k : Std.Usize)
    (n : Nat) (seen : Bool) : Prop :=
  (∀ i < n, ∀ row, f.blocks.val[i]? = some row →
    opt.dualabi.return_float row.term cf k = ok none ∨
    opt.dualabi.return_float row.term cf k = ok (some true)) ∧
  (seen = true → ∃ i < n, ∃ row, f.blocks.val[i]? = some row ∧
    opt.dualabi.return_float row.term cf k = ok (some true))

/-- A successful scan finds a return and cannot pass a return without the
corresponding float certificate. Non-return blocks impose no requirement. -/
theorem returns_float_checked {f : ssa.SsaFunction} {cf : opt.util.BitSet} {k : Std.Usize}
    (run : opt.dualabi.returns_float f cf k = ok true) :
    FloatChecks f cf k f.blocks.val.length true := by
  unfold opt.dualabi.returns_float opt.dualabi.returns_float_loop at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨passed, seen⟩, walked, decision⟩ := run
  have result : passed = true ∧ seen = true := by cases passed <;> cases seen <;> simp_all
  refine loop_ind _ (fun state : Bool × Bool × Std.Usize => f.blocks.val.length - state.2.2.val)
    (fun state => state.1 = true → FloatChecks f cf k state.2.2.val state.2.1)
    (fun out => out.1 = true → out.2 = true → FloatChecks f cf k f.blocks.val.length true)
    ?_ _ _ (by simp [FloatChecks]) walked result.1 result.2
  rintro ⟨all, any, i⟩ prior
  change all = true → FloatChecks f cf k i.val any at prior
  constructor
  · rintro ⟨checked, found⟩ finished
    simp only [opt.dualabi.returns_float_loop.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i limit
      cases Result.ok_injective finished
      intro good seen
      have reached : f.blocks.val.length ≤ i.val := by simpa using limit
      obtain ⟨each, witness⟩ := prior good
      refine ⟨fun j hj row read => each j (Nat.lt_of_lt_of_le hj reached) row read, ?_⟩
      intro _
      obtain ⟨j, _, row, found, check⟩ := witness seen
      have inside : j < f.blocks.val.length := by
        by_contra! outside
        simp [List.getElem?_eq_none outside] at found
      exact ⟨j, inside, row, found, check⟩
  · rintro ⟨checked, found, next⟩ progressed
    simp only [opt.dualabi.returns_float_loop.body] at progressed
    split at progressed
    · rw [bind_eq_ok] at progressed
      obtain ⟨row, read, progressed⟩ := progressed
      obtain ⟨inside, value⟩ := vidx_ok _ _ _ read
      have readAt := (List.getElem?_eq_getElem inside).trans (congrArg some value.symm)
      rw [bind_eq_ok] at progressed
      obtain ⟨verdict, check, progressed⟩ := progressed
      cases verdict with
      | none =>
        simp only [bind_ok] at progressed
        change Std.bind (i + 1#usize) (fun j => ok (ControlFlow.cont (all, any, j))) = _ at progressed
        rw [bind_eq_ok] at progressed
        obtain ⟨j, increase, done⟩ := progressed
        cases Result.ok_injective done
        have bigger : next.val = i.val + 1 := add1_ok _ _ increase
        refine ⟨?_, by change f.blocks.val.length - next.val < f.blocks.val.length - i.val; omega⟩
        intro good
        change FloatChecks f cf k next.val any
        obtain ⟨earlier, witness⟩ := prior good
        refine ⟨?_, ?_⟩
        · intro b hb old atOld
          by_cases current : b = i.val
          · subst b
            rw [readAt] at atOld
            cases atOld
            exact .inl check
          · exact earlier b (by omega) old atOld
        · intro marked
          obtain ⟨b, before, old, atOld, certified⟩ := witness marked
          exact ⟨b, by omega, old, atOld, certified⟩
      | some verified =>
        simp only [bind_ok] at progressed
        change Std.bind (i + 1#usize) (fun j =>
          ok (ControlFlow.cont (all && verified, true, j))) = _ at progressed
        rw [bind_eq_ok] at progressed
        obtain ⟨j, increase, done⟩ := progressed
        cases Result.ok_injective done
        have bigger : next.val = i.val + 1 := add1_ok _ _ increase
        refine ⟨?_, by change f.blocks.val.length - next.val < f.blocks.val.length - i.val; omega⟩
        intro good
        have both : all = true ∧ verified = true := by simpa only [Bool.and_eq_true] using good
        obtain ⟨goodPrefix, rfl⟩ := both
        change FloatChecks f cf k next.val true
        refine ⟨?_, fun _ => ⟨i.val, by omega, row, readAt, check⟩⟩
        intro b hb old atOld
        by_cases current : b = i.val
        · subst b
          rw [readAt] at atOld
          cases atOld
          exact .inr check
        · exact (prior goodPrefix).1 b (by omega) old atOld
    · simp at progressed

/-- A changing redirection iteration selects a real specialization other than
the current wrapper's own specialization. The recorded index is in bounds. -/
theorem redirect_iteration_selected {specs : Slice opt.dualabi.Spec} {caller self index next : Std.Usize}
    {callers : Slice Std.U32} {p q : ssa.SsaProgram} {facts finalFacts : opt.facts.Facts}
    (run : opt.dualabi.redirect_all_loop0_loop0.body specs caller self callers p facts index =
      ok (.cont (q, finalFacts, next))) :
    (q = p ∧ finalFacts = facts) ∨
      ∃ (selected : Std.Usize) (spec : opt.dualabi.Spec), selected ≠ self ∧
        specs.val[selected.val]? = some spec ∧
        opt.dualabi.redirect_calls p facts caller spec = ok (q, finalFacts) := by
  simp only [opt.dualabi.redirect_all_loop0_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨selected, _, run⟩ := run
    simp only [lift, bind_ok] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨program, updated⟩, update, run⟩ := run
    change Std.bind (index + 1#usize) (fun j => ok (ControlFlow.cont (program, updated, j))) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    split at update
    · rename_i different
      split at update
      · rw [bind_eq_ok] at update
        obtain ⟨spec, read, redirected⟩ := update
        obtain ⟨inside, value⟩ := sidx_ok _ _ _ read
        exact .inr ⟨UScalar.cast .Usize selected, spec, by simpa using different,
          (List.getElem?_eq_getElem inside).trans (congrArg some value.symm), redirected⟩
      · cases Result.ok_injective update
        exact .inl ⟨rfl, rfl⟩
    · cases Result.ok_injective update
      exact .inl ⟨rfl, rfl⟩
  · simp at run

end BeamcProofs.Opt.Extracted.DualAbi
