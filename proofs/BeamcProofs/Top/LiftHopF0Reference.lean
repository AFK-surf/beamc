/-
**The narrow facts of the real lifter output (C3, D1).** In the narrow certified build every lifted
function carries the facts `LiftVertical.LinksNarrow` asks for (`linksNarrow_of_lift`), so the lift
links the program, `programExt` translates it, the lift's rows project onto `programExt`'s and every
linked row lowers (`LiftVertical.linked_f0`). That discharges `LIFT-LINK`, `OPT-IN-LINK`, G1 and
`LIFT-PROJECT` / L1 for this output, through the reference rows where the reference translation
takes the program and through the extended rows (tests, raises, selects) where it does not.

The facts: the lifter's output after compaction has only `F0Emit` instructions and `F0TermOut`
terminators (`LiftF0Rows.lift_function_f0`, under `F0Function`, E1); `verify_function` passed for
every function (`LiftProgram.lift_program_functions_rows`), so each function has an entry block and
every edge passes as many arguments as its target has parameters (`Ssa.verify_struct`); every direct
call and tail call goes to a linked boxed callee (`DirectCallsLinked`, `DirectTailsLinked`); every
closure creation is linked under the run's FunT index table (`MakeFunsLinked`); `ConstSmall`
destinations are typed `Term` (`ConstTyped`), a module literal's `ConstLiteral` writes a `Term` of a
literal the link resolves (`LiteralsLinked`), and guard destinations are raw Booleans (`GuardsBool`).
-/
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0Ext
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable
import BeamcProofs.Ssa.VerifyWF
import BeamcProofs.Sim.BeamToSsa.LiftProjectExt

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
    CoreToFullSsa.DirectTailOk (CoreToFullSsa.programLink (funIndex := none) core) f c args.val

/-- Every non-tail direct call of the program (no exception edge) is one the reference translation
accepts under the program's link (`CoreToFullSsa.DirectCallOk`): a callee `DirectTailOk` accepts,
returning one value. -/
def DirectCallsLinked (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts c args,
    BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args none ∈ b.instrs.val →
    CoreToFullSsa.DirectCallOk (CoreToFullSsa.programLink (funIndex := none) core) f c args.val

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

/-- Every module literal's constant (`ConstLiteral`, the lift of `move {literal, i}`) writes a
`Term` value of a literal the program's link resolves. -/
def LiteralsLinked (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d id,
    BeamcCore.Opt.ssa.SsaInstr.ConstLiteral d id ∈ b.instrs.val →
    f.val_types.val[d.val]? = some .Term ∧ ((CoreToFullSsa.programLink (funIndex := none) core).literal id.val).isSome

/-- The functions of the real program have the F0 shape `scan_functions` / `validate_module`
give (`F0Function`, instantiated by E1). -/
def F0Functions {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ (fid : Nat) info m, real.plan.ctx.funcs.val[fid]? = some info →
    real.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info

/-- Every guard primitive writes one raw Boolean (the narrow build's fail-closed check,
`NarrowFacts.guardBool_of_narrow`). -/
def GuardsBool (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts op args,
    BeamcCore.Opt.ssa.SsaInstr.Prim dsts op args none ∈ b.instrs.val →
      CoreToFullSsa.boolRep f dsts.val = some false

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

/-- **The narrow facts of every lifted function** (`LiftVertical.LinksNarrow`): its rows are F0 rows
(`LiftF0Rows.lift_function_f0`, under `F0Function`), the verifier passed it (`verify_function`, so
it has blocks and every edge has its target's arity), its constants and guards have their
representations, and its direct calls and tail calls are linked. With them the lift links the
program, `programExt` translates it, and the lift's rows project onto `programExt`'s
(`LiftVertical.linked_f0`). -/
theorem linksNarrow_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (shapes : ∀ (fid : Nat) info m, plan.ctx.funcs.val[fid]? = some info →
      beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info)
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    (direct : DirectTailsLinked core) (calls : DirectCallsLinked core) (makeFuns : MakeFunsLinked core funIndex)
    (typed : ConstTyped core) (literals : LiteralsLinked core) (bools : GuardsBool core) :
    ∀ f ∈ core.functions.val,
      BeamcProofs.Sim.BeamToSsa.LiftVertical.LinksNarrow (fun _ _ => True) (fun _ _ => True)
        (CoreToFullSsa.programLink core funIndex) f := by
  intro f member
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan' = plan := by
    have h := prepared.symm.trans prepares
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  have iLt : i < core.functions.val.length := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, run, verified⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  have rows := LiftF0Rows.lift_function_f0 (fun info m atInfo atModule => shapes _ info m atInfo atModule)
    (fun _ _ _ _ _ _ => LiftF0Rows.callsDirect_true _) run
  obtain ⟨⟨nonempty, _⟩, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f (verify_code_of_function verified)
  refine ⟨List.ne_nil_of_length_pos nonempty, fun b bMem => ⟨(rows b bMem).1,
    fun dsts op args inside => bools f member b bMem dsts op args inside⟩, ?_, ?_,
    fun b bMem c args h => direct f member b bMem c args h⟩
  · intro b bMem ins inside notGuard
    have emit := (rows b bMem).1 ins inside
    cases ins <;> try simp only [LiftF0Compact.F0Emit] at emit
    all_goals try simp only [CoreToFullSsa.RefInstr]
    case ConstSmall d n => exact typed f member b bMem d n inside
    case ConstLiteral d id => exact literals f member b bMem d id inside
    case CallDirect dsts c args exc =>
      cases exc
      · exact ⟨emit.1, calls f member b bMem dsts c args inside⟩
      · simp only [LiftF0Compact.F0Emit] at emit
    case MakeFun d id free => exact makeFuns f member b bMem d id free inside
    case CallFun d fn args exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
  · intro b bMem
    obtain ⟨k, atK⟩ := List.getElem?_of_mem bMem
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    have termOk := (blocksOk k inside).1
    rw [(List.getElem?_eq_some_iff.mp atK).2] at termOk
    exact ⟨(rows b bMem).2, termOk⟩

end LiftHopGeneric

end BeamcProofs.Top
