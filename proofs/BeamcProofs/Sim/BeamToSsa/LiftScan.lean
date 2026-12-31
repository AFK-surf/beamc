import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Sim.BeamToSsa.LiftScan

open Aeneas Aeneas.Std Result ControlFlow beamc_core
open BeamcProofs.Ssa (loop_ind bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcCore.Lift beam

private abbrev ScanRow := Usize × Usize
private abbrev ScanRows := alloc.vec.Vec ScanRow

/-- Read the opcode at a code index using the decoder's instruction vector. -/
def opcodeAt (code : alloc.vec.Vec BeamInstr) (i : Nat) : Option U16 :=
  code.val[i]?.map BeamInstr.opcode

private abbrev noLabel : Usize := UScalar.cast .Usize ssa.program.NONE

/-- A returned predecessor is an actual label preceding the function marker. -/
private theorem predecessor_label {code : alloc.vec.Vec BeamInstr} {info start : Usize}
    (run : ssa.program.scan_functions_loop0_loop0 code info noLabel = ok start)
    (found : start ≠ noLabel) :
    start.val < info.val ∧ opcodeAt code start.val = some opcodes.OP_LABEL := by
  unfold ssa.program.scan_functions_loop0_loop0 at run
  refine (loop_ind _ (fun state : Usize × Usize => state.1.val)
    (fun state => state.1.val ≤ info.val ∧
      (state.2 ≠ noLabel →
        state.2.val < info.val ∧ opcodeAt code state.2.val = some opcodes.OP_LABEL))
    (fun out => out ≠ noLabel →
      out.val < info.val ∧ opcodeAt code out.val = some opcodes.OP_LABEL)
    ?_ _ _ ⟨Nat.le_refl _, by simp⟩ run) found
  rintro ⟨j, previous⟩ ⟨bound, label⟩
  simp only at bound label ⊢
  constructor
  · intro out step
    simp only [ssa.program.scan_functions_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · split at step
      · obtain ⟨j', _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ins, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · simp at step
        · split at step
          · split at step
            · split at step <;> simp at step
            · simp at step
          · simp at step
      · simp at step
        subst out
        exact label
    · simp at step
      subst out
      exact label
  · intro next step
    simp only [ssa.program.scan_functions_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · rename_i positive
      split at step
      · obtain ⟨j', subtract, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ins, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
        have arithmetic := UScalar.sub_equiv j 1#usize
        rw [subtract] at arithmetic
        have smaller : j'.val < j.val := by simp at positive arithmetic; omega
        have lower : j'.val ≤ info.val := by omega
        split at step
        · rename_i isLabel
          simp at step
          subst next
          refine ⟨⟨lower, fun _ => ⟨by change j'.val < info.val; omega, ?_⟩⟩, smaller⟩
          simp [opcodeAt, List.getElem?_eq_getElem inside, isLabel]
        · have unchanged : previous = noLabel := by assumption
          split at step
          · split at step
            · split at step <;> simp at step <;> subst next
              · refine ⟨⟨by simp, ?_⟩, by simpa using positive⟩
                exact fun notMissing => (notMissing unchanged).elim
              · exact ⟨⟨lower, label⟩, smaller⟩
            · simp at step
              subst next
              exact ⟨⟨lower, label⟩, smaller⟩
          · simp at step
            subst next
            exact ⟨⟨lower, label⟩, smaller⟩
      · simp at step
    · simp at step

/-- The source-order indices of the function markers in the first i instructions. -/
def functionMarkers (code : alloc.vec.Vec BeamInstr) (i : Nat) : List Nat :=
  (List.range i).filter fun index => opcodeAt code index == some opcodes.OP_FUNC_INFO

private def ScanPrefix (code : alloc.vec.Vec BeamInstr) (rows : ScanRows) (i : Nat) : Prop :=
  i ≤ code.val.length ∧
  rows.val.map (·.2.val) = functionMarkers code i ∧
  ∀ row ∈ rows.val, row.1.val < row.2.val ∧ opcodeAt code row.1.val = some opcodes.OP_LABEL

private def ScanOutput (code : alloc.vec.Vec BeamInstr) :
    core.result.Result ScanRows CompileError → Prop
  | .Ok rows => ScanPrefix code rows code.val.length
  | .Err _ => True

private theorem functionMarkers_succ (code : alloc.vec.Vec BeamInstr) (i : Nat) :
    functionMarkers code (i + 1) = functionMarkers code i ++
      if opcodeAt code i = some opcodes.OP_FUNC_INFO then [i] else [] := by
  by_cases marked : opcodeAt code i = some opcodes.OP_FUNC_INFO <;>
    simp [functionMarkers, List.range_succ, List.filter_append, marked]

/-- A successful production scan contains every function marker in order, paired
with a preceding label in the same decoded instruction vector. -/
theorem scan_functions_sound {m : BeamModule} {rows : ScanRows}
    (run : ssa.program.scan_functions m = ok (.Ok rows)) :
    rows.val.map (·.2.val) = functionMarkers m.code m.code.val.length ∧
      ∀ row ∈ rows.val, row.1.val < row.2.val ∧ opcodeAt m.code row.1.val = some opcodes.OP_LABEL := by
  unfold ssa.program.scan_functions ssa.program.scan_functions_loop0 at run
  have scanned := loop_ind _ (fun state : ScanRows × Usize => m.code.val.length - state.2.val)
    (fun state => ScanPrefix m.code state.1 state.2.val) (ScanOutput m.code) ?_ _ _
    (by simp [ScanPrefix, functionMarkers]) run
  exact scanned.2
  rintro ⟨out, i⟩ inv
  obtain ⟨bound, markers, labels⟩ := inv
  simp only at bound markers labels ⊢
  constructor
  · intro result step
    simp only [ssa.program.scan_functions_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨ins, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨start, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨moduleName, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨err, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
          subst result
          trivial
        · simp [bind_eq_ok] at step
      · simp [bind_eq_ok] at step
    · rename_i finished
      have iEq : i.val = m.code.val.length := by simp at finished; omega
      simp at step
      subst result
      exact ⟨Nat.le_refl _, iEq ▸ markers, labels⟩
  · intro next step
    simp only [ssa.program.scan_functions_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨ins, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
      have atI : opcodeAt m.code i.val = some m.code.val[i.val].opcode := by
        simp [opcodeAt, List.getElem?_eq_getElem inside]
      split at step
      · rename_i isMarker
        obtain ⟨start, search, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · simp [bind_eq_ok] at step
        · rename_i found
          obtain ⟨rows', push, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
          subst next
          have nextIndex := add1_ok _ _ advance
          have newLabel := predecessor_label search found
          have appendRow := push_ok _ _ _ push
          change ScanPrefix m.code rows' i'.val ∧
            m.code.val.length - i'.val < m.code.val.length - i.val
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · rw [appendRow, List.map_append, markers, nextIndex, functionMarkers_succ]
            simp [atI, isMarker]
          · intro row member
            rw [appendRow, List.mem_append] at member
            rcases member with before | last
            · exact labels row before
            · simp at last
              subst row
              exact newLabel
      · rename_i notMarker
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
        subst next
        have nextIndex := add1_ok _ _ advance
        change ScanPrefix m.code out i'.val ∧
          m.code.val.length - i'.val < m.code.val.length - i.val
        refine ⟨⟨by omega, ?_, labels⟩, by omega⟩
        rw [markers, nextIndex, functionMarkers_succ]
        simp [atI, notMarker]
    · simp at step

/-- Read the local atom and arity from the actual operands used by the Rust lifter. -/
theorem func_info_operands_of_operands {m : BeamModule} {index : Usize} {ins : BeamInstr}
    {atom : U32} {arity : U64}
    (atIndex : m.code.val[index.val]? = some ins)
    (atomOperand : ins.args.val[1]? = some (.Atom atom))
    (arityOperand : ins.args.val[2]? = some (.Unsigned arity)) :
    ssa.program.func_info_operands m index = ok (.Ok (atom, UScalar.cast .U32 arity)) := by
  simp [ssa.program.func_info_operands, alloc.vec.Vec.index_slice_index,
    alloc.vec.Vec.index_usize, atIndex, atomOperand, arityOperand, lift, bind_ok]

/-- Every row produced by the scan points at a function marker, including when
the module comes directly from the production decoder. -/
theorem scanned_function_marker {m : BeamModule} {rows : ScanRows}
    (run : ssa.program.scan_functions m = ok (.Ok rows)) {row : ScanRow}
    (member : row ∈ rows.val) :
    opcodeAt m.code row.2.val = some opcodes.OP_FUNC_INFO := by
  have inMarkers : row.2.val ∈ functionMarkers m.code m.code.val.length := by
    rw [(scan_functions_sound run).1.symm]
    exact List.mem_map_of_mem member
  exact (beq_iff_eq.mp (List.mem_filter.mp inMarkers).2)

/-- The production decoder and scanner share the same module and error types. -/
def decodeAndScan (bytes : Slice U8) : Result (core.result.Result ScanRows CompileError) := do
  let decoded ← beam.decode_module bytes
  match decoded with
  | .Ok m => ssa.program.scan_functions m
  | .Err e => ok (.Err e)

theorem decodeAndScan_sound {bytes : Slice U8} {rows : ScanRows}
    (run : decodeAndScan bytes = ok (.Ok rows)) :
    ∃ m, beam.decode_module bytes = ok (.Ok m) ∧
      rows.val.map (·.2.val) = functionMarkers m.code m.code.val.length ∧
      ∀ row ∈ rows.val, row.1.val < row.2.val ∧
        opcodeAt m.code row.1.val = some opcodes.OP_LABEL := by
  unfold decodeAndScan at run
  obtain ⟨decoded, decode, scan⟩ := (bind_eq_ok _ _ _).mp run
  cases decoded with
  | Err e => simp at scan
  | Ok m => exact ⟨m, decode, scan_functions_sound scan⟩

end BeamcProofs.Sim.BeamToSsa.LiftScan
