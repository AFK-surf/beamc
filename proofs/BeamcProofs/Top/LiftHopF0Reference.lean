/-
**`REFERENCE-F0` (C3).** The real lifter output of an F0 program, in the narrow certified build, is
in the domain of the reference translation `CoreToFullSsa.program`. That one fact discharges, for
this output, three parts of the lift hop at once: `LIFT-LINK` (`LiftSsaExt.program_reference`, the
linked program is `.reference std`), G1 (`LiftVertical.reference_representable`) and
`LIFT-PROJECT` / L1 (`Obligations.liftProject_of_program`).

The rows: the lifter's F0 output after compaction has only `F0Emit` instructions and `F0TermOut`
terminators (`LiftF0Rows.lift_function_f0`, under `F0Function`, E1); `verify_function` passed for
every function (`LiftProgram.lift_program_functions_rows`), so each function has an entry block and
every `Jump` passes as many arguments as its target has parameters (`Ssa.verify_struct`); every direct
tail call goes to a linked boxed callee the translation can call (`DirectTailsLinked`: in the caller's
module, or an export under its own id; for the real output, `directTailsLinked_of_real`); and `ConstSmall` destinations are typed `Term` (`constTyped`).
-/
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable
import BeamcProofs.Ssa.VerifyWF

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted

namespace LiftHopGeneric

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- Every direct tail call of the program is one the reference translation accepts under the
program's link (`CoreToFullSsa.DirectTailOk`): a boxed linked callee of the call's arity, in the
caller's module or exported under its own id. -/
def DirectTailsLinked (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ c args, b.term = .TailCallDirect c args →
    CoreToFullSsa.DirectTailOk (CoreToFullSsa.programLink core) f c args.val

/-- Every non-tail direct call of the program (no exception edge) is one the reference translation
accepts under the program's link (`CoreToFullSsa.DirectCallOk`): a callee `DirectTailOk` accepts,
returning one value. -/
def DirectCallsLinked (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts c args,
    BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args none ∈ b.instrs.val →
    CoreToFullSsa.DirectCallOk (CoreToFullSsa.programLink core) f c args.val

/-- A program without direct tail calls (`CompileSpec.tailBifOnly`) has them all linked. -/
theorem directTailsLinked_of_none {core : BeamcCore.Opt.ssa.SsaProgram}
    (none : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ c args, b.term ≠ .TailCallDirect c args) :
    DirectTailsLinked core :=
  fun f fMem b bMem c args h => absurd h (none f fMem b bMem c args)

/-- Every `MakeFun` row names a function whose closure entry captures exactly the free values
given, under the reference link (`MAKE-FUN-LINK`). -/
def MakeFunsLinked (core : BeamcCore.Opt.ssa.SsaProgram) (funIndex : Option CoreToFullSsa.FunIndexTable) :
    Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d id free,
    BeamcCore.Opt.ssa.SsaInstr.MakeFun d id free ∈ b.instrs.val →
    CoreToFullSsa.RefInstr (CoreToFullSsa.programLink core funIndex) f (.MakeFun d id free)

/-- Every `ConstSmall` destination is typed `Term` (the narrow build's fail-closed check). -/
def ConstTyped (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d n, BeamcCore.Opt.ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
    f.val_types.val[d.val]? = some .Term

/-- The functions of the real program have the F0 shape `scan_functions` / `validate_module`
give (`F0Function`, instantiated by E1). -/
def F0Functions {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ (fid : Nat) info m, real.plan.ctx.funcs.val[fid]? = some info →
    real.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info

/-- **`REFERENCE-F0`.** -/
def ReferenceF0 : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core), F0Functions real →
    DirectTailsLinked core → DirectCallsLinked core → MakeFunsLinked core real.funTable → ConstTyped core →
    ∃ std, CoreToFullSsa.program core (linkExternal real.link) real.funTable = some std

theorem verify_code_of_function {f : BeamcCore.Opt.ssa.SsaFunction}
    (verified : BeamcCore.Lift.ssa.verify.verify_function f = ok (.Ok ())) :
    BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8 := by
  unfold BeamcCore.Lift.ssa.verify.verify_function at verified
  obtain ⟨e, run, verified⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp verified
  split at verified
  · rename_i ok; rw [run, ok, BeamcProofs.Ssa.c_ok]
  · obtain ⟨_, _, verified⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp verified
    obtain ⟨_, _, verified⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp verified
    cases Result.ok_injective verified

/-- A verified function whose rows are F0 output rows is accepted by the reference translation. -/
theorem refFunction_of_rows {link : CoreToFullSsa.Link} {f : BeamcCore.Opt.ssa.SsaFunction}
    (verified : BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (rows : ∀ b ∈ f.blocks.val, (∀ ins ∈ b.instrs.val, LiftF0Compact.F0Emit (fun _ _ => True) (fun _ _ => True) ins) ∧
      LiftF0Compact.F0TermOut (fun _ _ => True) b.term)
    (direct : ∀ b ∈ f.blocks.val, ∀ c args, b.term = .TailCallDirect c args →
      CoreToFullSsa.DirectTailOk link f c args.val)
    (calls : ∀ b ∈ f.blocks.val, ∀ dsts c args,
      BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args none ∈ b.instrs.val →
      CoreToFullSsa.DirectCallOk link f c args.val)
    (makeFuns : ∀ b ∈ f.blocks.val, ∀ d id free,
      BeamcCore.Opt.ssa.SsaInstr.MakeFun d id free ∈ b.instrs.val →
      CoreToFullSsa.RefInstr link f (.MakeFun d id free))
    (typed : ∀ b ∈ f.blocks.val, ∀ d n, BeamcCore.Opt.ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term) :
    CoreToFullSsa.RefFunction link f := by
  obtain ⟨⟨nonempty, _⟩, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f verified
  refine ⟨List.ne_nil_of_length_pos nonempty, fun b member => ⟨?_, ?_⟩⟩
  · intro ins inside
    have emit := (rows b member).1 ins inside
    cases ins <;> try simp only [LiftF0Compact.F0Emit] at emit
    all_goals try simp only [CoreToFullSsa.RefInstr]
    case ConstSmall d n => exact typed b member d n inside
    case CallDirect dsts c args exc =>
      cases exc
      · exact ⟨emit.1, calls b member dsts c args inside⟩
      · simp only [LiftF0Compact.F0Emit] at emit
    case MakeFun d id free => exact makeFuns b member d id free inside
    case CallFun d fn args exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
  · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    have termOk := (blocksOk k inside).1
    rw [(List.getElem?_eq_some_iff.mp atK).2] at termOk
    have out := (rows b member).2
    have nd := direct b member
    generalize b.term = t at out termOk nd
    cases t <;> simp only [LiftF0Compact.F0TermOut] at out <;> simp only [CoreToFullSsa.RefTerm]
    case Jump target args =>
      obtain ⟨ht, arity, _⟩ := termOk
      exact ⟨_, List.getElem?_eq_getElem ht, arity⟩
    case TailCallDirect c args => exact nd c args rfl

/-- TODO(FunT switch, Front B, REFERENCE-MAKEFUN): every lifted `MakeFun` row is accepted under the
plan's FunT index table. Per row: `LiftF0Rows.lift_function_f0` with `made` the reference condition,
whose `make_fun3` premise (`CallsDirect`, third conjunct) `FunIndexTable.refInstr_makeFun_funIndexOf`
gives from `LiftFunTEntry.funT_entry_function`, `DecodeProj.funs_func_info_of_decoded` and
`TablesNarrow.makeFunFits`; its `first` premise needs the plan's module atoms distinct
(`check_unique_modules` after `sort_pairs`). WIP stub. -/
theorem makeFunsLinked_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (_lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (_prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (_narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    MakeFunsLinked core (some (LiftFunIndex.funIndexOf plan)) := by
  sorry

/-- **`REFERENCE-F0`, proved.** -/
theorem referenceF0 : ReferenceF0 := by
  intro core real shapes direct calls makeFuns typed
  apply CoreToFullSsa.program_some_with _ real.funTable
  intro f member
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan, prepared, planProg, lifted, _⟩ := LiftProgram.lift_program_tables real.lifts
  obtain rfl : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  have iLt : i < core.functions.val.length := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, run, verified⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  have shape : ∀ info m, real.plan.ctx.funcs.val[(UScalar.cast .U32 index : U32).val]? = some info →
      real.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info := by
    intro info m atInfo atModule
    exact shapes _ info m atInfo atModule
  have rows := LiftF0Rows.lift_function_f0 shape (fun _ _ _ _ _ _ => LiftF0Rows.callsDirect_true _) run
  exact refFunction_of_rows (verify_code_of_function verified) rows (direct f member)
    (calls f member) (makeFuns f member) (typed f member)

end LiftHopGeneric

end BeamcProofs.Top
