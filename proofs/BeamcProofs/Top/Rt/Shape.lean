import BeamcProofs.Top.LiftFamilySites
import BeamcProofs.Top.Rt.Data

/-!
# The lift hop's witness: `ProgramShape`

The decoded `rt.beam` (`Data.beamModule`) meets every clause of `ProgramShape` but `ranges`, `tabled` and `overrides`
(`Top/Rt/Tables.lean`), read off its code. It has a `try` (104) with its `try_case` (106) at the landing, so `tries` is
not met for want of a `try_case`; it has no BIF instruction, no select and no `bs_match`, so `bifImports`, `selectKeys`
and `untyped` hold because nothing meets their hypotheses.
-/

namespace BeamcProofs.Top.Rt.Shape

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr BeamModule)
open BeamcProofs.Top.Rt

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open BeamcProofs.Top.Rt.Data (beamProgram)

theorem module_eq {m : BeamModule} (member : m ∈ beamProgram.modules.val) : m = Data.beamModule := by
  have h : beamProgram.modules.val = [Data.beamModule] := by rfl
  rw [h] at member
  exact List.mem_singleton.mp member

/-- The opcodes, in order. -/
def ops : List Nat := Data.beamModule.code.val.map (·.opcode.val)

theorem ops_eq : ops = [1, 153, 2, 1, 12, 104, 153, 4, 105, 18, 19, 1, 106, 1, 23, 21, 18, 19, 1, 26, 22, 64, 18, 19,
    1, 153, 2, 1, 43, 64, 19, 1, 153, 2, 1, 64, 78, 1, 153, 2, 1, 64, 64, 78, 3] := by rfl

/-- An opcode the code does not have. -/
theorem absent {n : Nat} (no : n ∉ ops) {ins : BeamInstr} (member : ins ∈ Data.beamModule.code.val) :
    ins.opcode.val ≠ n :=
  fun h => no (h ▸ List.mem_map_of_mem member)

theorem plain : LiftCleanEntry.PlainBytecode beamProgram where
  modulesFit := by
    have h : beamProgram.modules.val.length = 1 := by rfl
    omega
  codeFits := fun m member => by
    obtain rfl := module_eq member
    have h : Data.beamModule.code.val.length = 45 := by rfl
    rw [h]
    scalar_tac

theorem bifImports : NarrowBifImports.BifImports beamProgram := by
  intro m member ins inside op
  obtain rfl := module_eq member
  have no : ∀ n ∈ NarrowBifImports.callOpcodes, n ∉ ops := by rw [ops_eq]; decide
  exact absurd rfl (absent (no _ op) inside)

theorem untyped : ∀ m ∈ beamProgram.modules.val, ∀ ins ∈ m.code.val, ins.opcode = 182#u16 →
    ∀ items : alloc.vec.Vec BeamArg, .List items ∈ ins.args.val → ∀ b ∈ items.val, ∀ r isY ty,
      b ≠ .TypedReg r isY ty := by
  intro m member ins inside op
  obtain rfl := module_eq member
  exact absurd (by rw [op]; rfl) (absent (n := 182) (by rw [ops_eq]; decide) inside)

theorem selectKeys : NarrowLiterals.SwitchKeysOk beamProgram := by
  intro m member ins inside op
  obtain rfl := module_eq member
  exfalso
  rcases op with op | op
  · exact absent (n := 59) (by rw [ops_eq]; decide) inside
      (by rw [op]; simp [beamc_core.beam.opcodes.OP_SELECT_VAL])
  · exact absent (n := 60) (by rw [ops_eq]; decide) inside
      (by rw [op]; simp [beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY])

/-- The opcode at an index is the entry of `ops`. -/
theorem op_at {j : Nat} {ins : BeamInstr} (found : Data.beamModule.code.val[j]? = some ins) :
    ops[j]? = some ins.opcode.val := by
  simp [ops, found]

/-- The only `try_case` is instruction 12. -/
theorem try_case_at {j : Nat} {ins : BeamInstr} (found : Data.beamModule.code.val[j]? = some ins)
    (op : ins.opcode = beamc_core.beam.opcodes.OP_TRY_CASE) : j = 12 := by
  have at_ := op_at found
  have v : ins.opcode.val = 106 := by rw [op]; simp [beamc_core.beam.opcodes.OP_TRY_CASE]
  rw [v, ops_eq] at at_
  have inside : j < 45 := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    simpa using this
  have all : ∀ i < 45, ([1, 153, 2, 1, 12, 104, 153, 4, 105, 18, 19, 1, 106, 1, 23, 21, 18, 19, 1, 26, 22, 64, 18, 19,
    1, 153, 2, 1, 43, 64, 19, 1, 153, 2, 1, 64, 78, 1, 153, 2, 1, 64, 64, 78, 3] : List Nat)[i]? = some 106 →
      i = 12 := by decide
  exact all j inside at_

/-- The label at the landing: instruction 11, label 3. -/
theorem landing_label : ∃ lab, Data.beamModule.code.val[11]? = some lab ∧
    lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧ lab.args.val = [.Unsigned 3#u64] :=
  ⟨_, rfl, by simp [beamc_core.beam.opcodes.OP_LABEL], rfl⟩

/-- The labels every instruction but `try` names: none is 3. -/
def namesThree (ins : BeamInstr) : Bool :=
  ins.args.val.any fun
    | .Label l => l.val == 3
    | .List items => items.val.any fun | .Label l => l.val == 3 | _ => false
    | _ => false

theorem others_name_no_three :
    (Data.beamModule.code.val.all fun ins => ins.opcode.val == 104 || !namesThree ins) = true := by decide

theorem tries : LabelNotTryBlock.TryLabels beamProgram where
  landings := by
    intro m member j tc found op
    obtain rfl := module_eq member
    obtain rfl := try_case_at found op
    obtain ⟨lab, at_, isLabel, -⟩ := landing_label
    exact ⟨11, lab, by omega, at_, isLabel, fun i _ h1 h2 => by omega⟩
  labels := by
    intro m member ins inside notTry _ L named landing
    obtain rfl := module_eq member
    obtain ⟨k, j, lab, tc, w, labAt, isLabel, args, wL, kj, between, tcAt, isTry⟩ := landing
    obtain rfl := try_case_at tcAt isTry
    -- the landing's label is the one just before the `try_case`: a label further up has a `return` after it
    have k11 : k = 11 := by
      by_contra ne
      have k10 : k < 11 := by omega
      have len : Data.beamModule.code.val.length = 45 := by rfl
      have marker := between 11 (by omega) k10 (by omega)
      obtain ⟨lab', at', isLabel', -⟩ := landing_label
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp at'
      rw [e, isLabel'] at marker
      revert marker
      simp [NarrowLiterals.SourceMarker, beamc_core.beam.opcodes.OP_LABEL, beamc_core.beam.opcodes.OP_LINE,
        beamc_core.beam.opcodes.OP_EXECUTABLE_LINE, beamc_core.beam.opcodes.OP_DEBUG_LINE]
    subst k11
    obtain ⟨lab', at', -, args'⟩ := landing_label
    obtain rfl := Option.some.inj (labAt.symm.trans at')
    rw [args'] at args
    have w3 : w.val = 3 := by
      have : (3#u64 : U64) = w := by simpa using args
      rw [← this]; rfl
    have L3 : L.val = 3 := by omega
    have row := List.all_eq_true.mp others_name_no_three ins inside
    have not104 : ins.opcode.val ≠ 104 := fun h => notTry (UScalar.eq_of_val_eq (by
      rw [h]; simp [beamc_core.beam.opcodes.OP_TRY]))
    have names : namesThree ins = true := by
      refine List.any_eq_true.mpr ?_
      rcases named with direct | ⟨items, isList, within⟩
      · exact ⟨_, direct, by simp [L3]⟩
      · exact ⟨_, isList, List.any_eq_true.mpr ⟨_, within, by simp [L3]⟩⟩
    simp [names, not104] at row

/-- No builtin call of the lifted program has an exception edge. -/
theorem sends_core : NarrowSends.SendsUncaught Data.core := by
  have none_ : (Data.core.functions.val.all fun f => f.blocks.val.all fun b => b.instrs.val.all fun
      | .CallBif _ _ _ _ (some _) => false
      | _ => true) = true := by decide
  intro f fIn b bIn dst m fn args edge call
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp none_ f fIn) b bIn) _ call
  simp at this

end BeamcProofs.Top.Rt.Shape
