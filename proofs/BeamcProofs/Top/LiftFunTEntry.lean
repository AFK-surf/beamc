import BeamcProofs.Top.LiftHopF0PrepareExports
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
import BeamcProofs.Frontend.LabelsUnique

/-! **The function a FunT entry's label names (FunT switch, `MAKE-FUN-LINK` `functions` input).**

A FunT entry names the entry label `l` of a `func_info` at `i` with arity `n` (the validator's
`is_entry`, `DecodeProj.funs_func_info_of_decoded`). In a program the production lifter compiles,
the module's label table maps `l` to a function `g` other than `NONE` (`prepared_entry_named`),
registered from the `func_info` before the label (`PrepareExports.Shaped`); that `func_info` is the
one at `i`, since its next instruction is a label (`function_ranges_ok`, `RangeOk`) and two label
instructions defining one label are one (`check_labels_defs`). So `g` is the lifted function of
that `func_info`: its id, the module's atom, the boxed convention and `n` parameters
(`LiftFunction.lift_function_emission`). -/

namespace BeamcProofs.Top.LiftFunTEntry

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.PrepareExports (EntryNamed EntryShape prepared_entry_named prepared_export_rows)

private theorem functions_fit {program : ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) : program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

/-- The instruction after a scanned `func_info` of a module that passes `function_ranges_ok` is a
`label`. -/
private theorem label_after {m : beam.BeamModule} (ranges : LiftFuncRows.FunctionRanges m) {i : Nat}
    (marker : LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO) :
    LiftF0Split.opAt m.code (i + 1) = some beam.opcodes.OP_LABEL := by
  obtain ⟨rows, scanned, ok⟩ := ranges
  have inside : i < m.code.val.length := by
    simp only [LiftScan.opcodeAt] at marker
    exact (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp marker).choose_spec.1).1
  have mem : i ∈ LiftScan.functionMarkers m.code m.code.val.length := by
    simp [LiftScan.functionMarkers, inside, marker]
  rw [← (LiftScan.scan_functions_sound scanned).1] at mem
  obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem rowMem
  exact (ok f hf).2.2.2.1

/-- **The function a FunT entry's label names.** Given the `func_info` at `i` of module `k` whose
next instruction is the label `l` and whose arity is `n` (`DecodeProj.funs_func_info_of_decoded`),
the module's label table maps `l` to a function other than `NONE`, the lifted function of that
`func_info`: same id, the module's atom, boxed, `n` parameters. -/
theorem funT_entry_function {prog : beam.BeamProgram} {program : ssa.SsaProgram} {plan : ssa.program.LiftPlan}
    {k : Nat} {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {mode : Std.U64} (compiled : ssa.program.lift_program_mode prog mode = ok (.Ok program))
    (prepared : ssa.program.lift_prepare prog = ok (.Ok plan))
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup)
    (moduleAt : prog.modules.val[k]? = some m) (contextAt : plan.ctx.mods.val[k]? = some mc)
    (small : k < 2 ^ 32)
    (labelDefs : (∀ (k : Nat) (ins : beam.BeamInstr), m.code.val[k]? = some ins →
        ins.opcode = beam.opcodes.OP_LABEL →
        ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < m.label_count.val) ∧
      ∀ (i j : Nat) (ins ins' : beam.BeamInstr) (w : U64),
        m.code.val[i]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
          ins.args.val[0]? = some (.Unsigned w) →
        m.code.val[j]? = some ins' → ins'.opcode = beam.opcodes.OP_LABEL →
          ins'.args.val[0]? = some (.Unsigned w) → i = j)
    (ranges : LiftFuncRows.FunctionRanges m)
    {i : Usize} {ins : beam.BeamInstr} {n : Std.U64} {i1 : Usize} {l : Std.U32}
    (insAt : m.code.val[i.val]? = some ins) (op : ins.opcode = beam.opcodes.OP_FUNC_INFO)
    (arg2 : ins.args.val[2]? = some (.Unsigned n)) (next : i1.val = i.val + 1)
    (labelOf : beam.validate.label_of m i1 = ok (some l)) (nSmall : n.val < 2 ^ 32) :
    ∃ (callee : ssa.FuncId) (g : ssa.SsaFunction),
      mc.label_func.val[l.val]? = some callee ∧ callee ≠ ssa.program.NONE ∧
      program.functions.val[callee.val]? = some g ∧ g.id = callee ∧ g.mod_atom = mc.mod_atom ∧
      g.conv = .Boxed ∧ g.param_types.val.length = n.val := by
  have marker : LiftScan.opcodeAt m.code i.val = some beam.opcodes.OP_FUNC_INFO := by
    simp [LiftScan.opcodeAt, insAt, op]
  -- the label instruction after `i`
  obtain ⟨w, ⟨ins1, ins1At, ins1Op, w', arg0, w'v⟩, lw⟩ := Frontend.label_of_some labelOf
  obtain rfl : w = w' := by
    symm
    apply UScalar.eq_of_val_eq; exact w'v
  rw [next] at ins1At
  -- the label table names a function there
  obtain ⟨callee, named, ne⟩ := prepared_entry_named prepared k mc m contextAt moduleAt i.val marker
    ins1 (.Unsigned w) (UScalar.cast .U32 w) ins1At arg0 rfl
  rw [← lw] at named
  -- registered from a `func_info` before that label
  obtain ⟨m', moduleAt', shaped⟩ := (prepared_export_rows prepared).1 k mc contextAt
  rw [moduleAt] at moduleAt'
  obtain rfl := Option.some.inj moduleAt'
  obtain ⟨j, info, funcAt, wrap, infoModule, ins', x, w2, insNext, a0, lab, infoAt, infoOp, _, _, infoArg2,
    arity, nextAt, nextArg, read, labv⟩ := shaped l.val callee named ne
  -- that `func_info` is the one at `i`
  have infoMarker : LiftScan.opcodeAt m.code info.info_idx.val = some beam.opcodes.OP_FUNC_INFO := by
    simp [LiftScan.opcodeAt, infoAt, infoOp]
  have isLabel := label_after ranges infoMarker
  have nextOp : insNext.opcode = beam.opcodes.OP_LABEL := by
    simp only [LiftF0Split.opAt, nextAt, Option.map_some] at isLabel
    exact Option.some.inj isLabel
  obtain ⟨defs, sameDef⟩ := labelDefs
  obtain ⟨u, uArg, uBound⟩ := defs _ insNext nextAt nextOp
  obtain ⟨v, vArg, vBound⟩ := defs _ ins1 ins1At ins1Op
  rw [arg0] at vArg
  injection (Option.some.inj vArg) with vw
  subst vw
  rw [nextArg] at uArg
  obtain rfl := Option.some.inj uArg
  have countSmall : m.label_count.val < 2 ^ 32 := by scalar_tac
  have sameValue : u = w := by
    apply UScalar.eq_of_val_eq
    have readV : lab = UScalar.cast .U32 u := (Result.ok_injective read).symm
    have h1 : (UScalar.cast .U32 u : U32).val = u.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have h2 : (UScalar.cast .U32 w : U32).val = w.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [readV] at labv
    rw [lw] at labv
    omega
  subst sameValue
  have samePos := sameDef _ _ insNext ins1 u nextAt nextOp nextArg ins1At ins1Op arg0
  have sameInfo : info.info_idx.val = i.val := by omega
  rw [sameInfo, insAt] at infoAt
  obtain rfl := Option.some.inj infoAt
  rw [arg2] at infoArg2
  injection (Option.some.inj infoArg2) with nw
  subst nw
  -- the lifted function of that row
  obtain ⟨plan', prepared', _, lifted, _⟩ := LiftProgram.lift_program_tables compiled
  obtain rfl : plan' = plan := core.result.Result.Ok.inj (Result.ok_injective (prepared'.symm.trans prepared))
  have rows := LiftProgram.lift_program_functions_rows lifted
  have fits := functions_fit unique
  have inside := (List.getElem?_eq_some_iff.mp funcAt).1
  have jv : j = callee.val := by
    rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  have gIn : callee.val < program.functions.val.length := by omega
  let index := UScalar.cast .Usize callee
  have number : index.val = callee.val := BeamcProofs.Ssa.cast_usize callee
  obtain ⟨_, _, run, _⟩ := rows.2 index _ (by rw [number]; exact List.getElem?_eq_getElem gIn)
  obtain ⟨info', _, mc', funcAt', _, modAt', idEq, atomEq, _, _, conv, params, _⟩ :=
    LiftFunction.lift_function_emission run
  have castBack : (UScalar.cast .U32 index : U32).val = callee.val := by
    rw [UScalar.cast_val_eq, number]
    exact Nat.mod_eq_of_lt callee.hBounds
  rw [castBack, ← jv, funcAt] at funcAt'
  obtain rfl := Option.some.inj funcAt'
  rw [infoModule, Nat.mod_eq_of_lt small, contextAt] at modAt'
  obtain rfl := Option.some.inj modAt'
  refine ⟨callee, _, named, ne, List.getElem?_eq_getElem gIn, ?_, atomEq, conv, ?_⟩
  · rw [idEq]
    apply UScalar.eq_of_val_eq
    exact castBack
  · rw [params, List.length_replicate, arity, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa using nSmall)

end BeamcProofs.Top.LiftFunTEntry
