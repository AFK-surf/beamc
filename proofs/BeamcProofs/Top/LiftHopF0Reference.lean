/-
**`REFERENCE-F0` (C3; `REFERENCE-F0-RAISE`, E1).** Every function of the real lifter output of an
F0 program, in the narrow certified build, is `RefFunctionNif`: rows the reference translation
`CoreToFullSsa.program` accepts, the `-nifs` stub's query rows and the comparison rows (`PrimRows`, `CmpTyped`), plus the
`func_info` block's `Raise EXC_ERROR` row when a jump keeps it. So the output is in the domain of `CoreToFullSsa.programExt`, and `LiftF0ExtLink.f0_ext_link`
discharges three parts of the lift hop at once: `LIFT-LINK` (the linked program, `.reference std`
when no row raises, else `.extended`), G1 (`Representable`) and `LIFT-PROJECT` / L1 (its projection
is `programExt`'s).

The rows: the lifter's F0 output after compaction has only `F0Emit` instructions and `F0TermOut`
terminators (`LiftF0Rows.lift_function_f0`, under `F0Function`, E1); `verify_function` passed for
every function (`LiftProgram.lift_program_functions_rows`), so each function has an entry block and
every `Jump` passes as many arguments as its target has parameters (`Ssa.verify_struct`); every direct
tail call goes to a linked boxed callee the translation can call (`DirectTailsLinked`: in the caller's
module, or an export under its own id; for the real output, `directTailsLinked_of_real`); and `ConstSmall` destinations are typed `Term` (`constTyped`); a module literal's `ConstLiteral`
writes a `Term` of a literal the link resolves (`LiteralsLinked`).
-/
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0Ext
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
    CoreToFullSsa.DirectTailOk (CoreToFullSsa.programLink (funIndex := none) core) f c args.val

/-- Every non-tail direct call of the program (no exception edge) is one the reference translation
accepts under the program's link (`CoreToFullSsa.DirectCallOk`): a callee `DirectTailOk` accepts,
returning one value. -/
def DirectCallsLinked (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts c args,
    BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args none ∈ b.instrs.val →
    CoreToFullSsa.DirectCallOk (CoreToFullSsa.programLink (funIndex := none) core) f c args.val

/-- A program without direct tail calls has them all linked. -/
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

/-- **NIFSTART-EMIT**, comparison and test rows: every primitive row a function keeps is the `-nifs` stub's
query (`CoreToFullSsa.NifStartQuery`: `NifStart` on three operands, no exception edge, one destination
`boolRep` reads), a comparison with no exception edge (the lift of `is_eq_exact`), a type, arity,
tagged-tuple or map-key test into one `Bool` (`CoreToFullSsa.TestRow`) or a map row
(`CoreToFullSsa.MapOp`), `check_narrow`'s `refused_instr` (`nif_query_row`, `cmp_row_ok`). -/
def PrimRows (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
    BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
      CoreToFullSsa.NifStartQuery f (.Prim d op args exc) ∨ ((∃ k, op = .Cmp k) ∧ exc = none) ∨
        CoreToFullSsa.TestRow f (.Prim d op args exc) ∨ CoreToFullSsa.MapOp op exc

/-- Every comparison row (`Prim Cmp`, the lift of `is_eq_exact`) with no exception edge writes one
`Bool` value (the narrow build's fail-closed check `cmp_row_ok`). -/
def CmpTyped (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts k args,
    BeamcCore.Opt.ssa.SsaInstr.Prim dsts (.Cmp k) args none ∈ b.instrs.val →
    ∃ d, dsts.val = [d] ∧ f.val_types.val[d.val]? = some .Bool

/-- Every switch has at least two cases (the narrow build's fail-closed check, `SELECT-ONE-PAIR`). -/
def SwitchTwo (core : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ v k cases d args,
    b.term = .Switch v k cases d args → 2 ≤ cases.val.length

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

/-- Every function has no receive instruction (`RecvRemove` / `RecvPeek` / `RecvWait`). -/
def NoRecv (f : BeamcCore.Opt.ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val,
    ins ≠ .RecvRemove ∧ (∀ d f', ins ≠ .RecvPeek d f') ∧ (∀ t r, ins ≠ .RecvWait t r)

/-- Every function has no float constant instruction (`ConstFloatBits`). -/
def NoFloat (f : BeamcCore.Opt.ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, ∀ d bits, BeamcCore.Opt.ssa.SsaInstr.ConstFloatBits d bits ∉ b.instrs.val

/-- **`REFERENCE-F0`** (`REFERENCE-F0-RAISE`, E1): the real lifter output of an F0 program is in
the domain of the full-form translation `programExt`. Where no `func_info` raise survives
compaction it is `CoreToFullSsa.program`'s (`programExt_eq_program_of_noRaise`). -/
def ReferenceF0 : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core), F0Functions real →
    DirectTailsLinked core → DirectCallsLinked core → MakeFunsLinked core real.funTable → ConstTyped core →
    LiteralsLinked core → PrimRows core → CmpTyped core → SwitchTwo core →
    (∀ f ∈ core.functions.val, NoRecv f) →
    (∀ f ∈ core.functions.val, NoFloat f) →
    ∀ f ∈ core.functions.val, CoreToFullSsa.RefFunctionNif (CoreToFullSsa.programLink core real.funTable) f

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

/-- A verified function whose rows are F0 output rows is accepted by the full-form translation: the
reference translation's rows, the `-nifs` stub's query rows, the comparison, test and map rows, the switches of at
least two cases (`SwitchTerm`), and the `func_info` block's raise of class `error`. -/
theorem refFunctionNif_of_rows {link : CoreToFullSsa.Link} {f : BeamcCore.Opt.ssa.SsaFunction}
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
      f.val_types.val[d.val]? = some .Term)
    (literals : ∀ b ∈ f.blocks.val, ∀ d id, BeamcCore.Opt.ssa.SsaInstr.ConstLiteral d id ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term ∧ (link.literal id.val).isSome)
    (prims : ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        CoreToFullSsa.NifStartQuery f (.Prim d op args exc) ∨ ((∃ k, op = .Cmp k) ∧ exc = none) ∨
          CoreToFullSsa.TestRow f (.Prim d op args exc) ∨ CoreToFullSsa.MapOp op exc)
    (cmps : ∀ b ∈ f.blocks.val, ∀ dsts k args,
      BeamcCore.Opt.ssa.SsaInstr.Prim dsts (.Cmp k) args none ∈ b.instrs.val →
      ∃ d, dsts.val = [d] ∧ f.val_types.val[d.val]? = some .Bool)
    (switches : ∀ b ∈ f.blocks.val, ∀ v k cases d args, b.term = .Switch v k cases d args →
      2 ≤ cases.val.length)
    (noRecv : NoRecv f)
    (noFloat : NoFloat f) :
    CoreToFullSsa.RefFunctionNif link f := by
  obtain ⟨⟨nonempty, _⟩, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f verified
  refine ⟨List.ne_nil_of_length_pos nonempty, fun b member => ⟨?_, ?_⟩⟩
  · intro ins inside
    have emit := (rows b member).1 ins inside
    cases ins
    case Prim d op args exc =>
      rcases prims b member d op args exc inside with query | ⟨⟨k, rfl⟩, rfl⟩ | test | map
      · exact .inr (.inl query)
      · obtain ⟨dd, hd, ty⟩ := cmps b member d k args inside
        exact .inr (.inr (.inl (by simp [CoreToFullSsa.CmpRow, CoreToFullSsa.boxedFor, hd, ty])))
      · exact .inr (.inr (.inr (.inr (.inl test))))
      · refine .inr (.inr (.inr (.inr (.inr (.inl (CoreToFullSsa.MapRow.of_op map fun e he => ?_))))))
        obtain ⟨k, atK⟩ := List.getElem?_of_mem member
        have kIn := (List.getElem?_eq_some_iff.mp atK).1
        obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
        have hb := (List.getElem?_eq_some_iff.mp atK).2
        have ok : BeamcProofs.Ssa.ExcOK f (.Prim d op args exc) := by
          have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
          simp only [hb, atJ] at h
          exact h
        obtain ⟨ht, empty⟩ := ok e he
        exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
    case MakeCons d head tail => exact .inr (.inr (.inr (.inl trivial)))
    case ConstFloatBits d bits => exact (noFloat b member d bits inside).elim
    case RecvRemove => exact ((noRecv b member _ inside).1 rfl).elim
    case RecvPeek d f' => exact ((noRecv b member _ inside).2.1 d f' rfl).elim
    case RecvWait t r => exact ((noRecv b member _ inside).2.2 t r rfl).elim
    case CallBif d m n args exc =>
      cases exc with
      | none => exact .inl trivial
      | some e =>
        refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
        obtain ⟨k, atK⟩ := List.getElem?_of_mem member
        have kIn := (List.getElem?_eq_some_iff.mp atK).1
        obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
        have hb := (List.getElem?_eq_some_iff.mp atK).2
        have ok : BeamcProofs.Ssa.ExcOK f (.CallBif d m n args (some e)) := by
          have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
          simp only [hb, atJ] at h
          exact h
        obtain ⟨ht, empty⟩ := ok e rfl
        exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
    all_goals refine .inl ?_
    all_goals try simp only [LiftF0Compact.F0Emit] at emit
    all_goals try simp only [CoreToFullSsa.RefInstr]
    case ConstSmall d n => exact typed b member d n inside
    case ConstLiteral d id => exact literals b member d id inside
    case CallDirect dsts c args exc =>
      cases exc
      · exact ⟨emit.1, calls b member dsts c args inside⟩
      · simp only [LiftF0Compact.F0Emit] at emit
    case MakeFun d id free => exact makeFuns b member d id free inside
    case CallFun d fn args exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
    case CallApply d m n args exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
    case Add d l r exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
    case Sub d l r exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
    case Mul d l r exc =>
      cases exc
      · trivial
      · simp only [LiftF0Compact.F0Emit] at emit
  · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    have termOk := (blocksOk k inside).1
    rw [(List.getElem?_eq_some_iff.mp atK).2] at termOk
    have out := (rows b member).2
    have nd := direct b member
    have two := switches b member
    generalize b.term = t at out termOk nd two
    cases t <;> simp only [LiftF0Compact.F0TermOut] at out
    case Switch v kind cs d da =>
      obtain ⟨cok, ⟨htd, arityd, _⟩⟩ := termOk
      refine .inr ⟨two v kind cs d da rfl, fun c m => ?_, _, List.getElem?_eq_getElem htd, arityd⟩
      obtain ⟨ht, arity, _⟩ := cok c m
      exact ⟨_, List.getElem?_eq_getElem ht, arity⟩
    all_goals refine .inl ?_
    all_goals simp only [CoreToFullSsa.RefTermExt, CoreToFullSsa.RefTerm, reduceCtorEq, exists_false,
      or_false, true_or, false_or]
    case Jump target args =>
      obtain ⟨ht, arity, _⟩ := termOk
      exact ⟨_, List.getElem?_eq_getElem ht, arity⟩
    case Branch cond yes ys no ns =>
      obtain ⟨_, ⟨ht, arity, _⟩, ⟨ht', arity', _⟩⟩ := termOk
      exact ⟨⟨_, List.getElem?_eq_getElem ht, arity⟩, ⟨_, List.getElem?_eq_getElem ht', arity'⟩⟩
    case TailCallDirect c args => exact nd c args rfl
    case Raise cls reason => exact ⟨reason, by rw [out]⟩

/-- **`REFERENCE-F0`, proved.** -/
theorem referenceF0 : ReferenceF0 := by
  intro core real shapes direct calls makeFuns typed literals prims cmps switches noRecv noFloat f member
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
  exact refFunctionNif_of_rows (verify_code_of_function verified) rows (direct f member)
    (calls f member) (makeFuns f member) (typed f member) (literals f member) (prims f member)
    (cmps f member) (switches f member) (noRecv f member) (noFloat f member)

end LiftHopGeneric

end BeamcProofs.Top
