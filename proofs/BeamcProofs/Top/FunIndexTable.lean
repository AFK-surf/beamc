import BeamcProofs.Opt.Extracted.CoreToFullSsaTable
import BeamcProofs.Top.LiftMakeFunLink
import BeamcProofs.Sim.EndToEnd.LiftOptimizerCore
import BeamcProofs.Top.EntriesRun
import BeamcProofs.Top.FunIndexTop

/-! # The lift's translations under the run's FunT index table (FUNINDEX-DEFAULT-DELETE, part (a))

The closed statements read the lifter output `st.core` with the run's table `some st.funIndex`
(`Top/FunIndexTop.lean`). This file states, for any table, the lift-side facts the statements use:
the lifter takes the reference rows (`program_reference_with`), its projection is the full-form
translation (`linked_project_eq_with`, `liftProject_of_program_with`), a booted call has an entry
(`entry_of_run_with`), and a lifted `MakeFun` is accepted under the plan's table
(`refInstr_makeFun_funIndexOf`). `reference_of_run_with` (`Top/General.lean`) is the run's domain fact.
Single source for the lowered chain (C2), the composition layer (V5) and the lift-hop engine
(Front B). -/

namespace BeamcProofs.Top.FunIndexTable

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- The lifter takes the reference rows under a table. -/
theorem program_reference_with {core : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {old : FullSsa.Program}
    (existing : CoreToFullSsa.program core external funIndex = some old) :
    LiftSsaExt.program core external funIndex = some (.reference old) := by
  simp [LiftSsaExt.program, existing]

/-- The lifter's linked output under a table is representable and projects to the reference
translation under that table. -/
theorem linked_project_eq_with {p : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {lifted : LiftSsaExt.Program} {standard : FullSsa.Program}
    (linked : LiftSsaExt.program p external funIndex = some lifted)
    (accepted : CoreToFullSsa.program p external funIndex = some standard) :
    LiftVertical.Representable lifted ∧ LiftVertical.project lifted = standard := by
  have same := Option.some.inj (linked.symm.trans (program_reference_with accepted))
  subst lifted
  exact ⟨LiftVertical.reference_representable standard, rfl⟩

/-- **`LIFT-PROJECT` under a table**, inside the reference translation's domain. -/
theorem liftProject_of_program_with {core : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {lifted : LiftSsaExt.Program} {standard input : FullSsa.Program}
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (accepted : CoreToFullSsa.program core external funIndex = some standard)
    (full : CoreToFullSsa.programExt core external funIndex = some input) :
    LiftVertical.project lifted = input := by
  rw [(linked_project_eq_with linked accepted).2]
  exact Option.some.inj ((CoreToFullSsa.programExt_of_program_with accepted).symm.trans full)

/-- A `MakeFun` row the translation lowers is one `RefInstr` accepts. -/
theorem refInstr_of_instr_makeFun {link : CoreToFullSsa.Link} {f : ssa.SsaFunction} {base : Nat}
    {entryParams : List ssa.ValId} {d : ssa.ValId} {id : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId}
    {x : FullSsa.Block}
    (lowered : CoreToFullSsa.instr f base entryParams (.MakeFun d id free) link = some x) :
    CoreToFullSsa.RefInstr link f (.MakeFun d id free) := by
  cases hc : link.callee id with
  | none => simp [CoreToFullSsa.instr, hc] at lowered
  | some cp =>
    obtain ⟨callee, pc⟩ := cp
    cases hf : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) with
    | none => simp [CoreToFullSsa.instr, hc, hf] at lowered
    | some e =>
      by_cases hcap : e.signature.captures = free.val.length
      · exact ⟨callee, pc, e, hc, hf, hcap⟩
      · simp [CoreToFullSsa.instr, hc, hf, hcap] at lowered

/-- **A lifted `MakeFun` is accepted under the plan's table** (`makeFun_linked`): the row the
reference translation needs for `make_fun3` once the switch admits it into the F0 rows. -/
theorem refInstr_makeFun_funIndexOf {plan : BeamcCore.Lift.ssa.program.LiftPlan} {core : ssa.SsaProgram} {k : Nat}
    {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (labelsDistinct : (m.funs.val.map fun f => f.label.val).Nodup)
    (indicesDistinct : (m.funs.val.map fun f => f.index.val).Nodup)
    (labelInjective : ∀ (l l' : Nat) (id : Std.U32), id ≠ BeamcCore.Lift.ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l')
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : ssa.FuncId} (named : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ BeamcCore.Lift.ssa.program.NONE)
    {g : ssa.SsaFunction} (row : core.functions.val[callee.val]? = some g)
    (same : g.id = callee) (module : g.mod_atom.val = mc.mod_atom.val)
    (boxed : g.conv = .Boxed) (params : g.param_types.val.length = fe.arity.val)
    (freeFits : fe.num_free.val ≤ fe.arity.val)
    {f : ssa.SsaFunction} {d : ssa.ValId} {free : alloc.vec.Vec ssa.ValId}
    (captures : free.val.length = fe.num_free.val) :
    CoreToFullSsa.RefInstr (CoreToFullSsa.programLink core (some (LiftFunIndex.funIndexOf plan))) f
      (.MakeFun d callee free) := by
  have lowered := LiftMakeFunLink.makeFun_linked (f := f) (base := 0) (entryParams := []) (d := d)
    atK first labelsDistinct indicesDistinct labelInjective entry named real row same module boxed
    params freeFits captures
  exact refInstr_of_instr_makeFun lowered

/-- An exported row of the lifter output has an entry in the full-form translation under any
table (`EntriesRun.programExt_export_of_lift`; exports read no table). -/
theorem programExt_export_of_lift_with {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {external : Exports} {funIndex : Option CoreToFullSsa.FunIndexTable} {input : FullSsa.Program}
    (built : CoreToFullSsa.programExt core external funIndex = some input)
    {row : Std.U32 × Std.U32 × Std.U32 × ssa.FuncId} (member : row ∈ core.exports.val)
    {m n a : Nat} (hm : row.1.val = m) (hn : row.2.1.val = n) (ha : row.2.2.1.val = a) :
    ∃ pc, input.exports m n a = .function pc := by
  obtain ⟨id, selected⟩ := EntriesRun.exportId_of_row member hm hn ha
  obtain ⟨f, fAt, sameId, moduleEq⟩ := EntriesRun.export_function_of_lift lifts selected
  obtain ⟨b, placed⟩ :=
    BeamcProofs.Opt.Extracted.CoreToFullSsa.layout_mem_of_mem (List.mem_of_getElem? fAt)
  obtain ⟨pc, found⟩ :=
    BeamcProofs.Opt.Extracted.CoreToFullSsa.findEntry_some_of_mem placed (congrArg (·.val) sameId)
  rw [moduleEq] at found
  refine ⟨pc, ?_⟩
  unfold CoreToFullSsa.programExt at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨code, -, built⟩ := built
  cases built
  have sameExport : (CoreToFullSsa.programLink core funIndex).exportId m n a =
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a := rfl
  simp [sameExport, selected, found]

/-- **A booted call has an entry in the full-form translation under a table**
(`EntriesRun.entry_of_run`; entries and exports read no table). -/
theorem entry_of_run_with {World : Type} {isa : Spec.Mach.LTS} {model : NativeModel isa.St World}
    {prod : Production} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {eR e1 : prod.Ends} {img obj : Image} {pc : isa.St → Nat} {ret : isa.St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64}
    {enteredAt : Nat → List FullVal → Process World → isa.St → Prop} {textLength : Nat}
    (compiled : CompileSpec mode raw target witness extra st)
    (finished : prod.Finished mode eR st.beam st.mach target img e1)
    (agrees : DriverAgrees obj img)
    (booting : model.BootsAtExports pc ret funs bootRet enteredAt textLength)
    {funIndex : Option CoreToFullSsa.FunIndexTable} {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) funIndex = some input)
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ∃ s, call.entry input = some s := by
  obtain ⟨⟨b, bootEq⟩, _⟩ := booting
  rw [bootEq] at booted
  obtain ⟨entry, found, entered, _⟩ := booted
  have accepted : call.args.all (CallRep.accepts .term) = true :=
    List.all_eq_true.mpr fun v inside => EntriesRun.accepts_term_of_valid (b.entered_valid entered v inside)
  rw [agrees.2.2.1] at found
  obtain ⟨out, finishRun, rfl, -⟩ := finished
  obtain ⟨-, exported⟩ := finish_checked_exports prod.ends eR e1 st.mach target _ out finishRun
  obtain ⟨row, member, rowEq⟩ := exported _ _ _ _ found
  simp only [Prod.mk.injEq] at rowEq
  obtain ⟨hm, hn, ha⟩ := rowEq
  have coreMember : row ∈ st.core.exports.val := compiled.exports ▸ member
  obtain ⟨epc, resolved⟩ := programExt_export_of_lift_with compiled.lifted full coreMember hm hn ha
  exact ⟨⟨call.modAtom, epc⟩, by simp [ExportedCall.entry, accepted, resolved]⟩

end BeamcProofs.Top.FunIndexTable
