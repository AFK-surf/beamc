import BeamcProofs.Opt.FullPassSound.TypedNumeric
import BeamcProofs.Opt.FullPassSound.Fold.InstalledMachine
/-!
# Register typing across calls (F1)

`typed_history` (`TypedRegs.lean`) types the registers of one activation along its reference
run. A call's results enter the caller's frame through the callee's return, which that run sees
only as a `FunctionTransfer.resumed` step with unconstrained values. Typing them needs the whole
program: the callee returns values of its result types, and the saved caller expects exactly
those.

This file proves the invariant on the whole machine state (`TypedExecution`): the active frame
is typed (`TypedFrame`), and every saved continuation remembers a typed caller and the result
types it expects (`TypedStack`). Every reachable state of an F1 program satisfies it
(`typed_execution_reachable`).

**Fragment (`F1Program`).** Every function passes `verify_code` and the typed `wf` rules, its
rows are the numeric rows of `TypedNumeric.lean`, `ConstLiteral`, and `CallDirect` to a function
of the same module; its terminators are anything but `TailCallApply` and `TailCallFun`, and a
`TailCallDirect` stays in the module (`Unreachable` lowers to `ret (.param 0)`, which reads
nothing and so never steps). Dynamic and cross-module calls come
with a later fragment.

`F1Program.wf` is discharged by `wf` acceptance: `wfTyped_of_check_program` (`TypedWf.lean`).

**Named premises.**
* `BoxedSigs`: exported functions take and return `Term`s only. `wf` checks it once Front K's
  Boxed-signature rule lands (exported functions are Boxed, `check_program_globals`).
* `DynamicTailsBoxed`: a function ending in a builtin tail call returns exactly `[Term]` (the
  same `wf` change).
* `BifResultsTerm` (R-RT-BIF-TERM): a builtin's result is a `Term` (runtime contract).
-/

namespace BeamcProofs.SsaSym

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.FullPassSound.Fold (InstalledCodePlacement)
open CoreToFullSsa (operand slot blockPc)
open Licm (SourcePoint)

/-! ## The fragment and its premises -/

/-- Rows that are not calls (`F1aRow` admits any row without destinations). -/
def NoCallRow (ins : ssa.SsaInstr) : Prop :=
  (∀ ds c xs fl, ins ≠ .CallDirect ds c xs fl) ∧ (∀ d m n xs fl, ins ≠ .CallBif d m n xs fl) ∧
    (∀ d m n xs fl, ins ≠ .CallApply d m n xs fl) ∧ (∀ d g xs fl, ins ≠ .CallFun d g xs fl) ∧
    ∀ ds b m n xs fl, ins ≠ .Prim ds (.Bif b m n) xs fl

/-- The rows typed so far in a function `f` of `core`. -/
def F1Row (core : ssa.SsaProgram) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) : Prop :=
  (F1aRow ins ∧ NoCallRow ins) ∨ (∃ d l, ins = .ConstLiteral d l) ∨
    ∃ ds c xs g, ins = .CallDirect ds c xs none ∧ core.functions.val[c.val]? = some g ∧
      g.mod_atom.val = f.mod_atom.val

/-- The terminators of F1 programs. -/
def F1Term (core : ssa.SsaProgram) (f : ssa.SsaFunction) : ssa.SsaTerm → Prop
  | .TailCallDirect c _ => ∃ g, core.functions.val[c.val]? = some g ∧ g.mod_atom.val = f.mod_atom.val
  | .TailCallApply .. | .TailCallFun .. => False
  | _ => True

/-- Per-function checks of an F1 program. -/
structure F1Program (core : ssa.SsaProgram) : Prop where
  verified : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ssa.verify.verify_code f = ok 0#u8
  wf : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f → WfTyped (sigsOf core) f
  pending : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f → PrimPendingSound f
  fits : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    instructionCount f.blocks.val < 2 ^ 32
  rows : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    f.blocks.val.length ≤ 2 ^ 32
  edgesFit : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32
  instrs : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, F1Row core f ins
  terms : ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ∀ blk ∈ f.blocks.val, F1Term core f blk.term

/-- **Named premise.** Exported functions take and return `Term`s only. -/
def BoxedSigs (core : ssa.SsaProgram) : Prop :=
  ∀ {m n a : U32} {id : ssa.FuncId} {g : ssa.SsaFunction}, (m, n, a, id) ∈ core.exports.val →
    core.functions.val[id.val]? = some g →
    (∀ t ∈ g.param_types.val, t = .Term) ∧ ∀ t ∈ g.ret_types.val, t = .Term

/-- **Named premise.** A function that ends in a builtin tail call returns exactly one `Term`. -/
def DynamicTailsBoxed (core : ssa.SsaProgram) : Prop :=
  ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ∀ blk ∈ f.blocks.val, ∀ m n xs, blk.term = .TailCallBif m n xs → f.ret_types.val = [.Term]

/-- **Named premise.** A builtin tail call of F1 code is not `erlang:apply/2,3` to the runtime: the
runtime would unwrap it into an arbitrary export or local fun, outside the typed frames. Discharged by
`Top.LiftedNoApply.f1TailBifsNotApply` for a narrow-checked program whose atom table the runtime
names (the narrow check refuses an `erlang:apply/2,3` builtin tail call, `noApplyBif_of_narrow`);
`Top.LiftedNoApply.typed_reachable_f1_narrow` is `typed_reachable_f1` with it discharged. -/
def F1TailBifsNotApply (core : ssa.SsaProgram) (runtime : Runtime World) : Prop :=
  ∀ {i : Nat} {f : ssa.SsaFunction}, core.functions.val[i]? = some f →
    ∀ blk ∈ f.blocks.val, ∀ m n xs, blk.term = .TailCallBif m n xs →
      runtime.isApply m.val n.val xs.val.length = false

/-- **Named premise (R-RT-BIF-TERM).** A builtin's result is a `Term`. -/
def BifResultsTerm (runtime : Runtime World) : Prop :=
  ∀ {process process' : Process World} {caller m n : Nat} {args : List FullVal} {value : FullVal}
    {event : Trace}, runtime.callBif process caller m n args = (.returned value, process', event) →
    ReprOf .Term value

/-! ## The invariant -/

/-- Results `values` have the representation of `rets`, position by position. -/
def RetsTyped (rets : List ssa.ValType) (values : List FullVal) : Prop :=
  ∀ {i : Nat} {t : ssa.ValType} {v : FullVal}, rets[i]? = some t → values[i]? = some v → ReprOf t v

/-- The result types a continuation expects, against the result types of the active function:
the same list, or one `Term` against a function whose results are all `Term`s (a builtin tail
call into an exported function). -/
def RetsFit (expected actual : List ssa.ValType) : Prop :=
  expected = actual ∨ (expected = [.Term] ∧ ∀ t ∈ actual, t = .Term)

/-- Values typed by the active function's results are typed by what the continuation expects. -/
theorem RetsFit.typed {expected actual : List ssa.ValType} {values : List FullVal}
    (fit : RetsFit expected actual) (typed : List.Forall₂ ReprOf actual values) :
    RetsTyped expected values := by
  intro i t v at_t at_v
  rcases fit with rfl | ⟨rfl, allTerm⟩
  · exact forall₂_getElem? typed at_t at_v
  · have inside : i < actual.length := by
      rw [typed.length_eq]
      exact (List.getElem?_eq_some_iff.mp at_v).1
    have at_a : actual[i]? = some actual[i] := List.getElem?_eq_getElem inside
    have rep := forall₂_getElem? typed at_a at_v
    rw [allTerm _ (List.getElem_mem inside)] at rep
    cases i with
    | zero =>
      cases Option.some.inj at_t
      exact rep
    | succ k => simp at at_t

/-- An active frame: a function of `core`, its lowered code, its reference run with the actual
continuation stack, and its typed activation. -/
structure TypedFrame (core : ssa.SsaProgram) (runtime : Runtime World) (program : Program)
    (state : State World) where
  fi : Nat
  fn : ssa.SsaFunction
  base : Nat
  code : ReferenceFunctionCode program fn base
  source : core.functions.val[fi]? = some fn
  codeLink : code.link = CoreToFullSsa.programLink (funIndex := none) core
  codeResolve : code.resolve = fun _ => none
  placed : InstalledCodePlacement core fn base
  initial : Process World
  args : List FullVal
  history : ReachableReferenceRun code.cfg runtime program initial args state.stack state
  active : TypedActivation code state

/-- Saved continuations: each remembers a typed caller frame, the result types it expects, and
how it resumes with typed results. -/
inductive TypedStack (core : ssa.SsaProgram) (runtime : Runtime World) (program : Program) :
    List ssa.ValType → List Continuation → Prop where
  | empty {rets : List ssa.ValType} : TypedStack core runtime program rets []
  | saved {rets expect : List ssa.ValType} {before : State World} {frame : Continuation}
      (caller : TypedFrame core runtime program before)
      (earlier : TypedStack core runtime program expect before.stack)
      (agree : RetsFit expect caller.fn.ret_types.val)
      (savedFrame : frame.frame = before.advance.frame)
      (inside : caller.code.cfg.contains (before.frame.point.pc + 1))
      (resume : ∀ {returning after : State World} {values : List FullVal} {trace : Trace},
        returning.stack = frame :: before.stack →
        returnValues returning values = .next trace after →
        ProgramReachable runtime program after →
        RetsTyped rets values →
        ∃ next : TypedFrame core runtime program after, next.fi = caller.fi ∧ next.fn = caller.fn) :
      TypedStack core runtime program rets (frame :: before.stack)

/-- **The whole-machine invariant.** -/
structure TypedExecution (core : ssa.SsaProgram) (runtime : Runtime World) (program : Program)
    (state : State World) where
  frame : TypedFrame core runtime program state
  expect : List ssa.ValType
  callers : TypedStack core runtime program expect state.stack
  agree : RetsFit expect frame.fn.ret_types.val

/-! ## Local steps -/

section Frames

variable {core : ssa.SsaProgram} {runtime : Runtime World} {program : Program}

/-- A lowered `CallDirect` is a control block that leaves the local fragment. -/
theorem callDirect_nonlocal
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {failure : Option ssa.BlockId} {b : Block}
    (lowered : CoreToFullSsa.instr f base entry (.CallDirect dsts callee args failure) link = some b) :
    ssaLocalBlock b = false := by
  cases b with
  | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
  | prim body =>
    cases failure with
    | none =>
      obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp lowered
      cases impossible
    | some _ => cases lowered
  | control term =>
    obtain ⟨_, _, _, _, shape⟩ := Fold.checked_direct_instruction_code lowered
    cases term <;> first | rfl | cases shape

/-- **One local row step** keeps the frame's typing: the F1 row commits. -/
theorem TypedFrame.commit_local (checks : F1Program core) (fr : TypedFrame core runtime program before)
    {after : State World} {trace : Trace} {writes : List Nat}
    (takes : ssaLocalStep runtime program before = .next trace after)
    (transfer : ReferenceTransfer runtime program before after writes)
    (edge : fr.code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    {opcode : ssa.SsaInstr}
    (found : fr.active.point.block.instrs.val[fr.active.point.column]? = some opcode)
    (adjacent : after.frame.point.pc = fr.active.point.pc fr.base + 1) :
    RegsTyped fr.fn fr.code.entry.params.val after.frame.regs := by
  have current : before.frame.point.pc = fr.active.point.pc fr.base := fr.active.pc.symm
  have rowOk : F1Row core fr.fn opcode :=
    checks.instrs fr.source _ (List.mem_of_getElem? fr.active.point.atRow) _ (List.mem_of_getElem? found)
  have typedRow : RowTyped (sigsOf core) fr.fn opcode :=
    ((checks.wf fr.source).2 _ _ fr.active.point.atRow).1 _ (List.mem_of_getElem? found)
  have pending := checks.pending fr.source
  have cont := Fold.reference_sequential_writes fr.code found current adjacent edge
  subst cont
  have inModule : before.currentModule = fr.fn.mod_atom.val := fr.history.run.functionRun.inModule
  obtain ⟨actual, loaded, lowered⟩ := fr.code.instruction_at fr.active.point.atRow found
  let active := fr.active
  rcases rowOk with ⟨f1a, _⟩ | ⟨d, lit, rfl⟩ | ⟨ds, c, xs, g, rfl, _, _⟩
  · -- the numeric rows (`TypedNumeric.lean`)
    rcases f1a with f0 | ⟨d, l, r, rfl⟩ | ⟨d, l, r, rfl⟩ | ⟨d, l, r, fl, shape⟩ | ⟨d, s, rfl⟩ |
        ⟨d, s, fb, rfl⟩ | ⟨ds, op, xs, fl, rfl, notBif⟩ | ⟨d, l, r, fb, shape⟩ | ⟨d, bits, rfl⟩
    · -- F0 rows
      rcases f0 with ⟨dst, n, rfl⟩ | ⟨dst, a, rfl⟩ | ⟨dst, rfl⟩ | empty
      · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inl ⟨n, rfl⟩) lowered
        exact RegsTyped.commit_const typedRow (.inl ⟨n, rfl⟩) found lowered current adjacent inModule
          edge transfer active.known
      · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inr (.inl ⟨a, rfl⟩)) lowered
        exact RegsTyped.commit_const typedRow (.inr (.inl ⟨a, rfl⟩)) found lowered current adjacent
          inModule edge transfer active.known
      · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inr (.inr rfl)) lowered
        exact RegsTyped.commit_const typedRow (.inr (.inr rfl)) found lowered current adjacent
          inModule edge transfer active.known
      · exact RegsTyped.commit_silent found empty current adjacent edge transfer active.known
    · obtain ⟨_, rfl, _⟩ := cmp_lowering (equality := true) lowered
      exact RegsTyped.commit_cmp (equality := true) found lowered current adjacent inModule edge
        transfer active.known
    · obtain ⟨_, rfl, _⟩ := cmp_lowering (equality := false) lowered
      exact RegsTyped.commit_cmp (equality := false) found lowered current adjacent inModule edge
        transfer active.known
    · have isPrim : ∃ body, actual = .prim body := by
        rcases shape with rfl | rfl | rfl <;> simp only [CoreToFullSsa.instr] at lowered <;>
          (obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp lowered) <;>
          exact ⟨_, (Option.some.inj built).symm⟩
      obtain ⟨body, rfl⟩ := isPrim
      exact RegsTyped.commit_arith typedRow shape found lowered current adjacent inModule edge
        transfer active.known
    · cases Option.some.inj lowered
      exact RegsTyped.commit_box typedRow (.inl rfl) found lowered current adjacent inModule edge
        transfer active.known
    · obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp lowered
      cases Option.some.inj built
      exact RegsTyped.commit_box typedRow (.inr ⟨fb, rfl⟩) found lowered current adjacent inModule
        edge transfer active.known
    · have isPrim : ∃ body, actual = .prim body := by
        simp only [CoreToFullSsa.instr] at lowered
        split at lowered
        · exfalso
          exact notBif _ _ _ rfl
        · obtain ⟨p, _, rest⟩ := Option.bind_eq_some_iff.mp lowered
          obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp rest
          exact ⟨_, (Option.some.inj built).symm⟩
      obtain ⟨body, rfl⟩ := isPrim
      exact RegsTyped.commit_prim_row typedRow pending found lowered current adjacent inModule edge
        transfer active.known
    · rcases shape with rfl | rfl
      · obtain ⟨raw, exit, rfl, _⟩ := CoreToFullSsa.instr_divide_shape (rem := false) lowered
        exact RegsTyped.commit_divide (rem := false) found lowered current adjacent inModule edge
          transfer active.known
      · obtain ⟨raw, exit, rfl, _⟩ := CoreToFullSsa.instr_divide_shape (rem := true) lowered
        exact RegsTyped.commit_divide (rem := true) found lowered current adjacent inModule edge
          transfer active.known
    · rcases CoreToFullSsa.instr_floatBits_shape lowered with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact RegsTyped.commit_floatBits found lowered current adjacent inModule edge transfer
          active.known
  · -- `ConstLiteral`: the production link's literals are `NotRaw`
    obtain ⟨_, _, _, rfl⟩ := CoreToFullSsa.instr_literal_shape lowered
    exact RegsTyped.commit_literal (fun i v found => by
        rw [fr.codeLink] at found
        exact CoreToFullSsa.programLink_literal_notRaw core found)
      found lowered current adjacent inModule edge transfer active.known
  · -- `CallDirect` is not a local step
    have atLocal := (scopedStep_next.mp takes).2.1
    have sourceBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some actual := by
      rw [inModule, current]
      exact loaded
    rw [ssaLocalPoint, sourceBlock, Option.any_some, callDirect_nonlocal lowered] at atLocal
    cases atLocal

/-- **A local step** keeps the whole invariant: the frame moves, the stack is untouched. -/
theorem TypedExecution.local_step {external : Exports} {before after : State World} {trace : Trace}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program) (checks : F1Program core)
    (exec : TypedExecution core runtime program before)
    (reached : ProgramReachable runtime program before)
    (takes : ssaLocalStep runtime program before = .next trace after) :
    Nonempty (TypedExecution core runtime program after) := by
  let fr := exec.frame
  have handlers := empty_reference_handlers built reached
  have next := scopedStep_next.mp takes
  obtain ⟨writes, transfer, edge⟩ := fr.history.run.local_transfer fr.code handlers.1 takes
  have observed : ReferenceBuiltinTransition runtime program before after := fun _ _ _ => ⟨trace, next.1⟩
  have history := fr.history.take reached transfer observed edge
  have keepStack : before.stack = after.stack := next.2.2.1
  obtain ⟨moved⟩ := fr.active.move (checks.verified fr.source) (checks.wf fr.source)
    (checks.fits fr.source) (checks.edgesFit fr.source) fr.history.run edge transfer
    (fun found adjacent => fr.commit_local checks takes transfer edge found adjacent)
  refine ⟨⟨{ fr with history := ?_, active := moved }, exec.expect, ?_, exec.agree⟩⟩
  · rw [← keepStack]
    exact history
  · rw [← keepStack]
    exact exec.callers

end Frames

/-! ## Frames, entries and returns -/

section Calls

variable {core : ssa.SsaProgram} {runtime : Runtime World} {program : Program}

/-- Arguments read from typed registers at operands of the given types have those types. -/
theorem forall₂_typed {f : ssa.SsaFunction} {entry : List ssa.ValId} {regs : RegFile}
    (known : RegsTyped f entry regs) :
    ∀ {xs : List ssa.ValId} {ps : List ssa.ValType} {values : List FullVal},
      List.Forall₂ (TyIs f) xs ps →
      List.Forall₂ (fun x v => (operand entry x).read regs = some v) xs values →
      List.Forall₂ ReprOf ps values
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons ty rest, .cons hv reads => by
    obtain ⟨t, tyt, rep⟩ := known _ _ hv
    cases Option.some.inj (tyt.symm.trans ty)
    exact .cons rep (forall₂_typed known rest reads)

/-- The reads of a lowered operand list, value by value. -/
theorem operand_reads {entry : List ssa.ValId} {regs : RegFile} {xs : List ssa.ValId}
    {values : List FullVal} (reads : (xs.map (operand entry)).mapM (Operand.read regs) = some values) :
    List.Forall₂ (fun x v => (operand entry x).read regs = some v) xs values :=
  List.forall₂_map_left_iff.mp (List.mapM_eq_some_iff_forall₂.mp reads)

/-- Values read at `Term`-typed operands are `Term`s. -/
theorem allTy_typed {f : ssa.SsaFunction} {entry : List ssa.ValId} {regs : RegFile}
    (known : RegsTyped f entry regs) {xs : List ssa.ValId} {values : List FullVal}
    (terms : AllTy f xs .Term)
    (reads : List.Forall₂ (fun x v => (operand entry x).read regs = some v) xs values) :
    ∀ v ∈ values, ReprOf .Term v := by
  induction reads with
  | nil => intro v member; cases member
  | @cons x v xs vs hv _ ih =>
    intro w member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨t, tyt, rep⟩ := known _ _ hv
      cases Option.some.inj (tyt.symm.trans (terms x List.mem_cons_self))
      exact rep
    · exact ih (fun y inside => terms y (List.mem_cons_of_mem _ inside)) w later

/-- `Term` values match an all-`Term` type list of the same length. -/
theorem forall₂_terms {ps : List ssa.ValType} {values : List FullVal}
    (terms : ∀ t ∈ ps, t = .Term) (count : ps.length = values.length)
    (typed : ∀ v ∈ values, ReprOf .Term v) : List.Forall₂ ReprOf ps values := by
  induction ps generalizing values with
  | nil => cases values with
    | nil => exact .nil
    | cons _ _ => cases count
  | cons p ps ih =>
    cases values with
    | nil => cases count
    | cons v vs =>
      rw [terms p List.mem_cons_self]
      exact .cons (typed v List.mem_cons_self)
        (ih (fun t inside => terms t (List.mem_cons_of_mem _ inside)) (by simpa using count)
          (fun w inside => typed w (List.mem_cons_of_mem _ inside)))

/-- An export lookup names a declared export. -/
theorem exportId_member {m n a : Nat} {id : ssa.FuncId}
    (named : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ m' n' a' : U32, (m', n', a', id) ∈ core.exports.val := by
  rw [CoreToFullSsa.programLink_exportId] at named
  obtain ⟨prior, declaration, _, contents, selected, _⟩ := List.findSome?_eq_some_iff.mp named
  rcases declaration with ⟨m', n', a', entry⟩
  dsimp only at selected
  split at selected
  · cases Option.some.inj selected
    exact ⟨m', n', a', contents.symm ▸ List.mem_append_right prior List.mem_cons_self⟩
  · cases selected

/-- Every source point of a function, terminators included, lies in its lowered code. -/
theorem point_inside {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)
    {row index : Nat} {block : ssa.SsaBlock} (blockAt : f.blocks.val[row]? = some block)
    (inside : index ≤ block.instrs.val.length) : code.cfg.contains (blockPc f base row + index) := by
  obtain ⟨rowIn, atIndex⟩ := List.getElem?_eq_some_iff.mp blockAt
  have layout : f.blocks.val = f.blocks.val.take row ++ block :: f.blocks.val.drop (row + 1) := by
    have joined := List.take_append_drop row f.blocks.val
    rw [List.drop_eq_getElem_cons rowIn, atIndex] at joined
    exact joined.symm
  have len : (f.blocks.val.take row).length = row := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt rowIn)]
  have pcEq := lowered_block_pc layout base
  rw [len] at pcEq
  have size := lowered_function_size code.entryRead code.lowered
  have total : instructionCount f.blocks.val = instructionCount (f.blocks.val.take row) +
      block.instrs.val.length + instructionCount (f.blocks.val.drop (row + 1)) := by
    conv_lhs => rw [layout]
    simp only [instructionCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have count : f.blocks.val.length = row + 1 + (f.blocks.val.drop (row + 1)).length := by
    rw [List.length_drop]
    omega
  change base ≤ _ ∧ _ < base + code.compiled.size
  rw [size, pcEq]
  constructor <;> omega

/-- The pc after the last block. -/
theorem blockPc_all (f : ssa.SsaFunction) (base : Nat) :
    blockPc f base f.blocks.val.length = base + instructionCount f.blocks.val + f.blocks.val.length := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_length]
  generalize f.blocks.val = blocks
  induction blocks generalizing base with
  | nil => simp [instructionCount]
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    simp only [instructionCount, List.map_cons, List.sum_cons]
    omega

/-- The code of the active frame at its pc. -/
theorem TypedFrame.location {state : State World} (fr : TypedFrame core runtime program state) :
    ∃ b, (program.blocks state.currentModule)[state.frame.point.pc]? = some b ∧
      ReferenceInstructionAt fr.code state.frame.point.pc b := by
  rw [fr.history.run.functionRun.inModule]
  exact fr.code.instruction_location (fr.history.run.functionRun.inFunction fr.code.closed)

/-- **Entering a function** with arguments of its parameter types starts a typed frame. -/
theorem TypedFrame.entry (checks : F1Program core) {fi : Nat} {g : ssa.SsaFunction} {pc : Nat}
    (code : ReferenceFunctionCode program g pc) (source : core.functions.val[fi]? = some g)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core) (resolver : code.resolve = fun _ => none)
    (placed : InstalledCodePlacement core g pc) {process : Process World} {values : List FullVal}
    {stack : List Continuation} (typed : List.Forall₂ ReprOf g.param_types.val values) :
    ∃ fr : TypedFrame core runtime program
        { State.initial ⟨g.mod_atom.val, pc⟩ process values with stack }, fr.fi = fi ∧ fr.fn = g := by
  have wf := checks.wf source
  have root : g.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have count : values.length = code.entry.params.val.length := by
    obtain ⟨⟨blk, at0, params⟩, _⟩ := wf
    cases Option.some.inj (at0.symm.trans root)
    rw [← typed.length_eq, params.length_eq]
  have known := regsTyped_initial (code := code) wf (point := ⟨g.mod_atom.val, pc⟩)
    (process := process) count typed
  exact ⟨⟨fi, g, pc, code, source, link, resolver, placed, process, values, .entry,
    ⟨⟨0#u32, code.entry, root, 0, Nat.zero_le _⟩, rfl, known⟩⟩, rfl, rfl⟩

/-- **Returning typed results** to the saved continuations keeps the invariant. -/
theorem TypedStack.return_values {rets : List ssa.ValType} {stack : List Continuation}
    (callers : TypedStack core runtime program rets stack)
    {returning after : State World} {values : List FullVal} {trace : Trace}
    (returns : returnValues returning values = .next trace after) (stackEq : returning.stack = stack)
    (afterReached : ProgramReachable runtime program after) (typed : RetsTyped rets values) :
    Nonempty (TypedExecution core runtime program after) := by
  cases callers with
  | empty =>
    simp only [returnValues, stackEq] at returns
    split at returns <;> cases returns
  | saved caller earlier agree _ _ resume =>
    obtain ⟨next, _, sameFn⟩ := resume stackEq returns afterReached typed
    have restored := (returnValues_register_effect returning values stackEq returns).2.1
    refine ⟨⟨next, _, ?_, sameFn ▸ agree⟩⟩
    rw [restored]
    exact earlier

/-- Resuming a direct call: the saved frame takes the typed results at its destinations. -/
theorem TypedFrame.resume_direct (checks : F1Program core) {before : State World}
    (fr : TypedFrame core runtime program before) (reached : ProgramReachable runtime program before)
    {row column : Nat} {block : ssa.SsaBlock} {ds xs : alloc.vec.Vec ssa.ValId} {c : ssa.FuncId}
    {callee : ssa.SsaFunction} {term : Term}
    (atRow : fr.fn.blocks.val[row]? = some block)
    (found : block.instrs.val[column]? = some (.CallDirect ds c xs none))
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some (.keepMany (ds.val.map (slot fr.code.entry.params.val))))
    (native : Fold.NativeDirectTerm term)
    (calleeAt : core.functions.val[c.val]? = some callee)
    {returning after : State World} {values : List FullVal} {trace : Trace}
    (stack : returning.stack =
      ⟨before.advance.frame, 0, some (ds.val.map (slot fr.code.entry.params.val)), none⟩ :: before.stack)
    (returns : returnValues returning values = .next trace after)
    (typedRets : RetsTyped callee.ret_types.val values) :
    ∃ next : TypedFrame core runtime program after, next.fi = fr.fi ∧ next.fn = fr.fn := by
  let dsts := ds.val.map (slot fr.code.entry.params.val)
  have rowTyped : RowTyped (sigsOf core) fr.fn (.CallDirect ds c xs none) :=
    ((checks.wf fr.source).2 _ _ atRow).1 _ (List.mem_of_getElem? found)
  obtain ⟨_, rs, rsAt, dsTyped⟩ := rowTyped
  have rsEq : rs = callee.ret_types.val := by
    simp only [sigsOf, calleeAt, Option.map_some, Option.some.injEq] at rsAt
    exact rsAt.symm
  subst rsEq
  have nonlocal := call_mode_nonlocal modeAt
  have notBuiltin : NoBuiltinImport runtime program term := by
    intro m n ops md isImport _
    subst isImport
    exact (show False from native).elim
  have observed : ReferenceBuiltinTransition runtime program before after :=
    ReferenceBuiltinTransition.no_import read notBuiltin
  have continuation := call_continuation modeAt (dsts := dsts) rfl before.frame.point.pc
  have history := fr.history.resume_call fr.code
    (saved := ⟨before.advance.frame, 0, some dsts, none⟩) reached read nonlocal observed continuation
    stack rfl returns
  have resumption := returnValues_register_effect returning values stack returns
  have restored := resumption.2.1
  have afterPc : after.frame.point.pc = before.frame.point.pc + 1 := by
    rw [congrArg Point.pc resumption.1]
    rfl
  have moduleAt : before.currentModule = fr.fn.mod_atom.val := fr.history.run.functionRun.inModule
  have edge : fr.code.cfg.edge before.frame.point.pc after.frame.point.pc dsts := by
    change (after.frame.point.pc, dsts) ∈
      (FunctionCfg.ofProgram program fr.fn.mod_atom.val fr.base
        (fr.base + fr.code.compiled.size) []).successors before.frame.point.pc
    have loaded := read
    rw [moduleAt] at loaded
    simpa only [FunctionCfg.ofProgram, loaded, afterPc] using continuation
  have transfer : ReferenceTransfer runtime program before after dsts :=
    .controlStep read nonlocal (.resumed stack rfl returns)
  have committed : before.frame.regs.writeMany dsts values = some after.frame.regs := by
    simp only [returnValues, stack, Option.getD_some] at returns
    split at returns
    · rename_i regs written
      cases returns
      exact written
    · cases returns
  obtain ⟨moved⟩ := fr.active.move (checks.verified fr.source) (checks.wf fr.source)
    (checks.fits fr.source) (checks.edgesFit fr.source) fr.history.run edge transfer (by
      intro _ _ _ id x readX
      change after.frame.regs (slot fr.code.entry.params.val id) = some x at readX
      rcases writeMany_read committed _ x readX with old | ⟨i, hs, hv⟩
      · exact fr.active.known id x old
      · rw [List.getElem?_map] at hs
        obtain ⟨d, hd, hslot⟩ := Option.map_eq_some_iff.mp hs
        cases CoreToFullSsa.slot_injective _ hslot
        have inside : i < callee.ret_types.val.length := by
          rw [← dsTyped.length_eq]
          exact (List.getElem?_eq_some_iff.mp hd).1
        have at_t := List.getElem?_eq_getElem inside
        exact ⟨_, forall₂_getElem? dsTyped hd at_t, typedRets at_t hv⟩)
  refine ⟨{ fr with history := ?_, active := moved }, rfl, rfl⟩
  rw [restored]
  exact history

end Calls

/-! ## The machine steps -/

section Steps

variable {core : ssa.SsaProgram} {runtime : Runtime World} {program : Program}

/-- The F1 row at a source coordinate of an active frame. -/
theorem TypedFrame.row (checks : F1Program core) {state : State World}
    (fr : TypedFrame core runtime program state) {row column : Nat} {block : ssa.SsaBlock}
    {source : ssa.SsaInstr} (atRow : fr.fn.blocks.val[row]? = some block)
    (found : block.instrs.val[column]? = some source) : F1Row core fr.fn source :=
  checks.instrs fr.source _ (List.mem_of_getElem? atRow) _ (List.mem_of_getElem? found)

/-- The F1 terminator of a block of an active frame. -/
theorem TypedFrame.terminator (checks : F1Program core) {state : State World}
    (fr : TypedFrame core runtime program state) {row : Nat} {block : ssa.SsaBlock}
    (atRow : fr.fn.blocks.val[row]? = some block) : F1Term core fr.fn block.term :=
  checks.terms fr.source _ (List.mem_of_getElem? atRow)

/-- An F1 row that lowers to a control block is a reduction check or a direct call in the
module. -/
theorem TypedFrame.control_row (checks : F1Program core) {state : State World}
    (fr : TypedFrame core runtime program state) {row column : Nat} {block : ssa.SsaBlock}
    {source : ssa.SsaInstr} {t : Term} (atRow : fr.fn.blocks.val[row]? = some block)
    (found : block.instrs.val[column]? = some source)
    (compiled : CoreToFullSsa.instr fr.fn fr.base fr.code.entry.params.val source fr.code.link =
      some (.control t)) :
    (∃ c, t = .checkReductions c) ∨
      ∃ ds c xs g, source = .CallDirect ds c xs none ∧ core.functions.val[c.val]? = some g ∧
        g.mod_atom.val = fr.fn.mod_atom.val := by
  rcases fr.row checks atRow found with ⟨_, d, b, a, fn, pb⟩ | ⟨d, l, rfl⟩ | ⟨ds, c, xs, g, rfl, at_g, same⟩
  · exact .inl (CoreToFullSsa.instr_control_noncall compiled d b a fn pb)
  · obtain ⟨_, _, _, h⟩ := CoreToFullSsa.instr_literal_shape compiled
    cases h
  · exact .inr ⟨ds, c, xs, g, rfl, at_g, same⟩

/-- A direct call in the module never resolves through the export table. -/
theorem TypedFrame.local_not_import {state : State World} (fr : TypedFrame core runtime program state)
    {c : ssa.FuncId} {g g' : ssa.SsaFunction} {pc : Nat}
    (at_g : core.functions.val[c.val]? = some g) (same : g.mod_atom.val = fr.fn.mod_atom.val)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee c = some (g', pc))
    (remote : g'.mod_atom.val ≠ fr.fn.mod_atom.val) : False := by
  cases Option.some.inj ((Fold.direct_callee_table_row found).symm.trans at_g)
  exact remote same

/-- The entry block's parameters are the function's parameters. -/
theorem entry_width (checks : F1Program core) {fi : Nat} {g : ssa.SsaFunction}
    (source : core.functions.val[fi]? = some g) {pc : Nat} (code : ReferenceFunctionCode program g pc) :
    code.entry.params.val.length = g.param_types.val.length := by
  obtain ⟨⟨blk, at0, params⟩, _⟩ := checks.wf source
  have root : g.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  cases Option.some.inj (at0.symm.trans root)
  exact params.length_eq

/-- A value an exported entry accepts as a term is a `Term`. -/
theorem accepts_term {v : FullVal} (accepted : CallRep.accepts .term v = true) : ReprOf .Term v := by
  cases v <;> trivial

/-- **A direct call or direct tail call** keeps the invariant. -/
theorem TypedExecution.direct {external : Exports} {before after : State World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program) (checks : F1Program core)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (exec : TypedExecution core runtime program before) (reached : ProgramReachable runtime program before)
    {term : Term} {pc : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (origin : term = .callDirect pc args mode ∨
      ∃ reps, term = .callWorker pc reps args mode ∧ CallRep.acceptsAll reps values = true)
    (operands : args.mapM (Operand.read before.frame.regs) = some values)
    (entered : enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ values mode = .next [] after) :
    Nonempty (TypedExecution core runtime program after) := by
  let fr := exec.frame
  have inModule : before.currentModule = fr.fn.mod_atom.val := fr.history.run.functionRun.inModule
  have native : Fold.NativeDirectTerm term := by rcases origin with rfl | ⟨_, rfl, _⟩ <;> trivial
  have modeAt : controlCallMode term = some mode := by rcases origin with rfl | ⟨_, rfl, _⟩ <;> rfl
  obtain ⟨b, loaded, location⟩ := fr.location
  cases Option.some.inj (loaded.symm.trans read)
  cases location with
  | instruction row column block source actual atRow found pcEq compiled =>
    obtain ⟨ds, c, xs, fl, rfl⟩ := (Fold.instruction_control compiled).2 native
    obtain ⟨rfl, _⟩ := CoreToFullSsa.instr_callDirect compiled
    have link := compiled
    rw [fr.codeLink] at link
    obtain ⟨callee, cpc, atFn, _, shape⟩ := Fold.checked_direct_instruction_code link
    rcases origin with rfl | ⟨reps, rfl, _⟩ <;> obtain ⟨sameMod, rfl, rfl, rfl⟩ := shape
    all_goals
      have calleeRow := Fold.direct_callee_table_row atFn
      obtain ⟨code', resolver, link', placed⟩ := Fold.fold_direct_code built indexed atFn
      obtain ⟨⟨ps, psAt, xsTyped⟩, _⟩ :
          RowTyped (sigsOf core) fr.fn (.CallDirect ds c xs none) :=
        ((checks.wf fr.source).2 _ _ atRow).1 _ (List.mem_of_getElem? found)
      have psEq : ps = callee.param_types.val := by
        simp only [sigsOf, calleeRow, Option.map_some, Option.some.injEq] at psAt
        exact psAt.symm
      subst psEq
      have typedArgs := forall₂_typed fr.active.known xsTyped (operand_reads operands)
      rw [inModule, ← sameMod] at entered
      have afterEq := Fold.entered_call_frame entered
      subst afterEq
      obtain ⟨nfr, _, nfn⟩ := TypedFrame.entry (runtime := runtime) checks code' calleeRow link'
        resolver placed (process := (before.charge runtime 1).2.process)
        (stack := Fold.directCallStack (before.charge runtime 1).2 _) typedArgs
      have saved : TypedStack core runtime program callee.ret_types.val
          (⟨before.advance.frame, 0, some (ds.val.map (slot fr.code.entry.params.val)), none⟩ ::
            before.stack) :=
        .saved fr exec.callers exec.agree rfl
          (by
            rw [pcEq, Nat.add_assoc]
            exact point_inside fr.code atRow (List.getElem?_eq_some_iff.mp found).1)
          (fun stack returns _ typed =>
          fr.resume_direct checks reached atRow found read modeAt native calleeRow stack returns typed)
      exact ⟨⟨nfr, _, saved, .inl (by rw [nfn])⟩⟩
  | terminator row block t atRow _ compiled =>
    have lowered := compiled
    rw [fr.codeResolve] at lowered
    obtain ⟨tailMode, ⟨c, xs, hsrc⟩ | dynamic⟩ := Fold.terminator_call lowered modeAt
    · subst tailMode
      rw [hsrc, fr.codeLink] at lowered
      obtain ⟨callee, cpc, atFn, _, shape⟩ := Fold.checked_direct_tail_code lowered
      rcases origin with rfl | ⟨reps, rfl, _⟩ <;> obtain ⟨sameMod, rfl, rfl, _⟩ := shape
      all_goals
        have calleeRow := Fold.direct_callee_table_row atFn
        obtain ⟨code', resolver, link', placed⟩ := Fold.fold_direct_code built indexed atFn
        have typedTerm : TermTyped (sigsOf core) fr.fn block.term := ((checks.wf fr.source).2 _ _ atRow).2
        rw [hsrc] at typedTerm
        obtain ⟨⟨ps, psAt, xsTyped⟩, retsAt⟩ := typedTerm
        have psEq : ps = callee.param_types.val := by
          simp only [sigsOf, calleeRow, Option.map_some, Option.some.injEq] at psAt
          exact psAt.symm
        subst psEq
        have retsEq : callee.ret_types.val = fr.fn.ret_types.val := by
          simpa only [sigsOf, calleeRow, Option.map_some, Option.some.injEq] using retsAt
        have typedArgs := forall₂_typed fr.active.known xsTyped (operand_reads operands)
        rw [inModule, ← sameMod] at entered
        have afterEq := Fold.entered_call_frame entered
        subst afterEq
        obtain ⟨nfr, _, nfn⟩ := TypedFrame.entry (runtime := runtime) checks code' calleeRow link'
          resolver placed (process := (before.charge runtime 1).2.process)
          (stack := Fold.directCallStack (before.charge runtime 1).2 .tail) typedArgs
        have fit : RetsFit exec.expect nfr.fn.ret_types.val := by
          rw [nfn, retsEq]
          exact exec.agree
        exact ⟨⟨nfr, exec.expect, exec.callers, fit⟩⟩
    · exact (dynamic.not_native_direct compiled native).elim

/-- **A builtin tail call** keeps the invariant: into an exported function it starts a frame
that returns `Term`s; a builtin result returns one `Term` to the saved caller. -/
theorem TypedExecution.importCall {external : Exports} {before after : State World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (shapes : Fold.FoldEntryShapes core) (checks : F1Program core) (boxed : BoxedSigs core)
    (tails : DynamicTailsBoxed core) (bifs : BifResultsTerm runtime)
    (exec : TypedExecution core runtime program before)
    (afterReached : ProgramReachable runtime program after)
    {m n : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.callImport m n args mode)))
    (operands : args.mapM (Operand.read before.frame.regs) = some values)
    (tailsApply : F1TailBifsNotApply core runtime)
    (invoked : Fold.ExtExportInvocation runtime program.exports program.funs (before.charge runtime 1).2 m n values
      mode after) :
    Nonempty (TypedExecution core runtime program after) := by
  let fr := exec.frame
  obtain ⟨b, loaded, location⟩ := fr.location
  cases Option.some.inj (loaded.symm.trans read)
  cases location with
  | instruction row column block source actual atRow found _ compiled =>
    rcases fr.control_row checks atRow found compiled with ⟨_, h⟩ | ⟨ds, c, xs, g, rfl, at_g, same⟩
    · cases h
    · rw [fr.codeLink] at compiled
      obtain ⟨g', _, found', remote⟩ := CoreToFullSsa.instr_callDirect_import compiled
      exact (fr.local_not_import at_g same found' remote).elim
  | terminator row block t atRow _ compiled =>
    have lowered := compiled
    rw [fr.codeResolve] at lowered
    obtain ⟨tailMode, ⟨c, xs, hsrc⟩ | dynamic⟩ := Fold.terminator_call lowered rfl
    · have kind := fr.terminator checks atRow
      rw [hsrc] at kind compiled
      obtain ⟨g, at_g, same⟩ := kind
      rw [fr.codeLink] at compiled
      obtain ⟨g', _, found', remote⟩ := CoreToFullSsa.term_tailCallDirect_import compiled
      exact (fr.local_not_import at_g same found' remote).elim
    · subst tailMode
      have kind := fr.terminator checks atRow
      have typedTerm : TermTyped (sigsOf core) fr.fn block.term := ((checks.wf fr.source).2 _ _ atRow).2
      have tailAt := tails fr.source _ (List.mem_of_getElem? atRow)
      generalize hs : block.term = src at dynamic kind compiled typedTerm
      cases dynamic with
      | apply => exact (show False from kind).elim
      | closure => exact (show False from kind).elim
      | @builtin m' n' xs =>
        cases Option.some.inj compiled
        have valuesTerm := allTy_typed fr.active.known typedTerm (operand_reads operands)
        have retsTerm : fr.fn.ret_types.val = [.Term] := tailAt _ _ _ hs
        have expectTerm : exec.expect = [.Term] := by
          rcases exec.agree with h | ⟨h, _⟩
          · exact h.trans retsTerm
          · exact h
        have notApp : runtime.isApply m' n' values.length = false := by
          rw [(List.mapM_eq_some_iff_forall₂.mp operands).length_eq.symm, List.length_map]
          exact tailsApply fr.source _ (List.mem_of_getElem? atRow) m' n' xs hs
        cases invoked with
        | unwrapped isApp _ _ => rw [notApp] at isApp; cases isApp
        | localFun isApp _ _ _ _ _ => rw [notApp] at isApp; cases isApp
        | resolved invoked =>
        cases invoked with
        | enter resolved enteredCall =>
          obtain ⟨id, g, code', named, atFunction, moduleAt, resolver, link', placed, _⟩ :=
            Fold.fold_export_code built closed indexed resolved
          obtain ⟨_, _, _, member⟩ := exportId_member named
          obtain ⟨paramsTerm, retsAllTerm⟩ := boxed member atFunction
          have width := shapes.export_width (code := code') named atFunction
          have typedArgs := forall₂_terms paramsTerm
            (by rw [← entry_width checks atFunction code', width]) valuesTerm
          rw [← moduleAt] at enteredCall
          have afterEq := Fold.entered_call_frame enteredCall
          subst afterEq
          obtain ⟨nfr, _, nfn⟩ := TypedFrame.entry (runtime := runtime) checks code' atFunction link'
            resolver placed (process := (before.charge runtime 1).2.process)
            (stack := Fold.directCallStack (before.charge runtime 1).2 .tail) typedArgs
          exact ⟨⟨nfr, exec.expect, exec.callers, .inr ⟨expectTerm, by rw [nfn]; exact retsAllTerm⟩⟩⟩
        | write _ _ slotAt => cases slotAt
        | tail _ called _ returns =>
          have typed : RetsTyped exec.expect [_] :=
            expectTerm ▸ RetsFit.typed (.inl rfl) (.cons (bifs called) .nil)
          exact exec.callers.return_values returns rfl afterReached typed

/-- **A return** hands the typed results to the saved caller. -/
theorem TypedExecution.returned (checks : F1Program core) {before after : State World}
    (exec : TypedExecution core runtime program before)
    (afterReached : ProgramReachable runtime program after)
    {term : Term} {operands : List Operand} {values : List FullVal} {trace : Trace}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (shape : term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand])
    (reads : operands.mapM (Operand.read before.frame.regs) = some values)
    (returns : returnValues before values = .next trace after) :
    Nonempty (TypedExecution core runtime program after) := by
  let fr := exec.frame
  obtain ⟨b, loaded, location⟩ := fr.location
  cases Option.some.inj (loaded.symm.trans read)
  cases location with
  | instruction _ _ _ _ _ _ _ _ compiled =>
    refine ((Fold.instruction_control compiled).1.not_return ?_).elim
    rcases shape with rfl | ⟨o, rfl, _⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  | terminator row block t atRow _ compiled =>
    rcases shape with rfl | ⟨o, rfl, rfl⟩
    · obtain ⟨vs, hsrc, rfl⟩ := CoreToFullSsa.term_retMany compiled
      have retTyped : TermTyped (sigsOf core) fr.fn block.term := ((checks.wf fr.source).2 _ _ atRow).2
      rw [hsrc] at retTyped
      have typed := forall₂_typed fr.active.known retTyped (operand_reads reads)
      exact exec.callers.return_values returns rfl afterReached (exec.agree.typed typed)
    · rw [CoreToFullSsa.term_ret compiled] at compiled
      simp only [CoreToFullSsa.term, Option.some.injEq, Term.ret.injEq] at compiled
      subst compiled
      simp [Operand.read] at reads

/-- F1 code makes no closure or apply call. -/
theorem TypedExecution.no_dynamic (checks : F1Program core) {before : State World}
    (exec : TypedExecution core runtime program before) {term : Term}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (dyn : (∃ c a md, term = .callClosure c a md) ∨ ∃ m n a md, term = .callApply m n a md) : False := by
  let fr := exec.frame
  obtain ⟨b, loaded, location⟩ := fr.location
  cases Option.some.inj (loaded.symm.trans read)
  obtain ⟨md, modeAt⟩ : ∃ md, controlCallMode term = some md := by
    rcases dyn with ⟨_, _, md, rfl⟩ | ⟨_, _, _, md, rfl⟩ <;> exact ⟨md, rfl⟩
  have fromShape : ((∃ pc ops md', term = .callDirect pc ops md') ∨
      (∃ pc reps ops md', term = .callWorker pc reps ops md') ∨
      ∃ m n ops md', term = .callImport m n ops md') → False := by
    rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;>
      rcases dyn with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  cases location with
  | instruction row column block source actual atRow found _ compiled =>
    rcases fr.control_row checks atRow found compiled with ⟨_, h⟩ | ⟨ds, c, xs, g, rfl, _, _⟩
    · subst h
      cases modeAt
    · exact fromShape (CoreToFullSsa.instr_callDirect_shape compiled)
  | terminator row block t atRow _ compiled =>
    have lowered := compiled
    rw [fr.codeResolve] at lowered
    obtain ⟨_, ⟨c, xs, hsrc⟩ | dynamic⟩ := Fold.terminator_call lowered modeAt
    · rw [hsrc] at compiled
      exact fromShape (CoreToFullSsa.term_tailCallDirect_shape compiled)
    · have kind := fr.terminator checks atRow
      generalize hs : block.term = src at dynamic kind compiled
      cases dynamic with
      | apply => exact (show False from kind).elim
      | closure => exact (show False from kind).elim
      | builtin =>
        cases Option.some.inj compiled
        exact fromShape (.inr (.inr ⟨_, _, _, _, rfl⟩))

/-- **The exported entry** starts the invariant. -/
theorem TypedExecution.root {external : Exports}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (shapes : Fold.FoldEntryShapes core) (checks : F1Program core) (boxed : BoxedSigs core)
    {call : ExportedCall} {process : Process World} {point : Point}
    (entered : call.entry program = some point) :
    Nonempty (TypedExecution core runtime program (State.initial point process call.args)) := by
  have lookup := entered
  unfold ExportedCall.entry at lookup
  split at lookup
  swap
  · cases lookup
  rename_i accepted
  cases resolved : program.exports call.modAtom call.funAtom call.args.length <;> rw [resolved] at lookup
  all_goals try solve | cases lookup
  case function pc =>
    cases Option.some.inj lookup
    obtain ⟨id, g, code, named, atFunction, moduleAt, resolver, link, placed, _⟩ :=
      Fold.fold_export_code built closed indexed resolved
    obtain ⟨_, _, _, member⟩ := exportId_member named
    obtain ⟨paramsTerm, _⟩ := boxed member atFunction
    have width := shapes.export_width (code := code) named atFunction
    have argsTerm : ∀ v ∈ call.args, ReprOf .Term v :=
      fun v inside => accepts_term (List.all_eq_true.mp accepted v inside)
    have typedArgs := forall₂_terms paramsTerm (by rw [← entry_width checks atFunction code, width])
      argsTerm
    obtain ⟨fr, _, _⟩ := TypedFrame.entry (runtime := runtime) checks code atFunction link resolver
      placed (process := process) (stack := []) typedArgs
    rw [← moduleAt]
    exact ⟨⟨fr, _, .empty, .inl rfl⟩⟩

/-- **Every machine step** keeps the invariant. -/
theorem TypedExecution.step {external : Exports} {before after : State World} {trace : Trace}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (shapes : Fold.FoldEntryShapes core) (checks : F1Program core) (boxed : BoxedSigs core)
    (tails : DynamicTailsBoxed core) (bifs : BifResultsTerm runtime)
    (tailsApply : F1TailBifsNotApply core runtime)
    (exec : TypedExecution core runtime program before)
    (reached : ProgramReachable runtime program before)
    (taken : FullSsa.step runtime program before = .next trace after) :
    Nonempty (TypedExecution core runtime program after) := by
  have afterReached : ProgramReachable runtime program after := .next reached taken
  cases Fold.reference_transition_next built reached taken with
  | localStep stepped => exact exec.local_step built checks reached stepped
  | direct read origin operands entered =>
    exact exec.direct built checks indexed reached read origin operands entered
  | importCall read operands invoked =>
    exact exec.importCall built closed indexed shapes checks boxed tails bifs afterReached read
      operands tailsApply invoked
  | closureCall read _ _ _ => exact (exec.no_dynamic checks read (.inl ⟨_, _, _, rfl⟩)).elim
  | applyCall read _ _ _ _ => exact (exec.no_dynamic checks read (.inr ⟨_, _, _, _, rfl⟩)).elim
  | returned read shape reads returns =>
    exact exec.returned checks afterReached read shape reads returns

/-- **Register typing of F1 programs, on every frame.** Every reachable state of an F1
program satisfies `TypedExecution`. -/
theorem typed_execution_reachable {external : Exports} {state : State World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (shapes : Fold.FoldEntryShapes core) (checks : F1Program core) (boxed : BoxedSigs core)
    (tails : DynamicTailsBoxed core) (bifs : BifResultsTerm runtime)
    (tailsApply : F1TailBifsNotApply core runtime)
    (reached : ProgramReachable runtime program state) :
    Nonempty (TypedExecution core runtime program state) := by
  induction reached with
  | entry _ _ _ _ entered => exact TypedExecution.root built closed indexed shapes checks boxed entered
  | next beforeReached taken ih =>
    obtain ⟨running⟩ := ih
    exact running.step built closed indexed shapes checks boxed tails bifs tailsApply beforeReached taken
  | blocked _ taken _ =>
    exact (Licm.reference_step_unblocked built taken).elim

end Steps

/-! ## The statement for `MachRel` (V2) -/

section Statement

variable {core : ssa.SsaProgram} {runtime : Runtime World} {program : Program}

/-- A frame of function `fi` of `core`: its lowered code, its pc inside that code, and typed
registers. -/
structure TypedFrameAt (core : ssa.SsaProgram) (program : Program) (fi : Nat) (frame : Frame) where
  fn : ssa.SsaFunction
  base : Nat
  code : ReferenceFunctionCode program fn base
  source : core.functions.val[fi]? = some fn
  placed : InstalledCodePlacement core fn base
  codeLink : code.link = CoreToFullSsa.programLink (funIndex := none) core
  codeResolve : code.resolve = fun _ => none
  mod : frame.point.modAtom = fn.mod_atom.val
  pc : code.cfg.contains frame.point.pc
  typed : RegsTyped fn code.entry.params.val frame.regs

/-- A frame of some function of `core`. -/
def TypedFrameOf (core : ssa.SsaProgram) (program : Program) (frame : Frame) : Prop :=
  ∃ fi, Nonempty (TypedFrameAt core program fi frame)

/-- The active frame and every saved frame are typed. -/
def TypedState (core : ssa.SsaProgram) (program : Program) (s : State World) : Prop :=
  TypedFrameOf core program s.frame ∧ ∀ c ∈ s.stack, TypedFrameOf core program c.frame

/-- One module pc lies in the code of one function. -/
theorem TypedFrameAt.unique_code {fi fi' : Nat} {frame : Frame} (a : TypedFrameAt core program fi frame)
    (b : TypedFrameAt core program fi' frame) : a.fn = b.fn ∧ a.base = b.base := by
  have sa := lowered_function_size a.code.entryRead a.code.lowered
  have sb := lowered_function_size b.code.entryRead b.code.lowered
  have ia : a.base ≤ frame.point.pc ∧ frame.point.pc < a.base + a.code.compiled.size := a.pc
  have ib : b.base ≤ frame.point.pc ∧ frame.point.pc < b.base + b.code.compiled.size := b.pc
  refine Fold.InstalledCodePlacement.unique_at_pc a.placed b.placed (a.mod.symm.trans b.mod)
    ⟨ia.1, ?_⟩ ⟨ib.1, ?_⟩
  · rw [blockPc_all]
    omega
  · rw [blockPc_all]
    omega

/-- **Uniqueness.** One module pc lies in the code of one function, at one index. -/
theorem TypedFrameAt.unique
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    {fi fi' : Nat} {frame : Frame} (a : TypedFrameAt core program fi frame)
    (b : TypedFrameAt core program fi' frame) : fi = fi' ∧ a.fn = b.fn ∧ a.base = b.base := by
  obtain ⟨sameFn, sameBase⟩ := a.unique_code b
  refine ⟨?_, sameFn, sameBase⟩
  rw [← indexed a.source, ← indexed b.source, sameFn]

/-- The active frame of the invariant. -/
def TypedFrame.toAt {state : State World} (fr : TypedFrame core runtime program state) :
    TypedFrameAt core program fr.fi state.frame :=
  ⟨fr.fn, fr.base, fr.code, fr.source, fr.placed, fr.codeLink, fr.codeResolve,
    fr.history.run.functionRun.inModule,
    fr.history.run.functionRun.inFunction fr.code.closed, fr.active.known⟩

/-- Every saved frame of the invariant's stack is typed. -/
theorem TypedStack.frames {rets : List ssa.ValType} {stack : List Continuation}
    (callers : TypedStack core runtime program rets stack) :
    ∀ c ∈ stack, TypedFrameOf core program c.frame := by
  induction callers with
  | empty => intro c member; cases member
  | @saved _ _ before frame caller _ _ savedFrame inside _ ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · rw [savedFrame]
      exact ⟨caller.fi, ⟨⟨caller.fn, caller.base, caller.code, caller.source, caller.placed,
        caller.codeLink, caller.codeResolve, caller.history.run.functionRun.inModule, inside,
        caller.active.known⟩⟩⟩
    · exact ih c later

/-- **F1 register typing (the statement `MachRel` uses).** In every reachable state of an F1
program, the active frame and every saved frame are frames of functions of `core` with typed
registers. -/
theorem typed_reachable_f1 {external : Exports} {state : State World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (shapes : Fold.FoldEntryShapes core) (checks : F1Program core) (boxed : BoxedSigs core)
    (tails : DynamicTailsBoxed core) (bifs : BifResultsTerm runtime)
    (tailsApply : F1TailBifsNotApply core runtime)
    (reached : ProgramReachable runtime program state) :
    TypedState core program state := by
  obtain ⟨exec⟩ := typed_execution_reachable built closed indexed shapes checks boxed tails bifs tailsApply reached
  exact ⟨⟨exec.frame.fi, ⟨exec.frame.toAt⟩⟩, exec.callers.frames⟩

end Statement

end BeamcProofs.SsaSym
