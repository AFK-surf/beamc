import BeamcProofs.Opt.Extracted.SroaChainFacts
import BeamcProofs.Opt.Extracted.SroaAppendStage
import BeamcProofs.Opt.Extracted.SroaApplicationLowering
import BeamcProofs.Opt.Extracted.SroaScopeInstall
/-
  The call edits of one application are a program stage, and so is the
  whole application.

  Along the caller scans of an application (`ScanChain`, which keeps the
  recorded sites of each scan), every program keeps what the call edit
  stage needs (`AppliedOne.EditReady`): it lowers, its rows carry their
  IDs, the wrapper stays at the original's row, the worker has no tail
  calls, every function is scope-ready and the external entries reach
  functions. Each edit moves the external entries by its layout
  (`CallEdit.moved_entries`); lowering does not depend on them
  (`program_reexport`). So each edit is a stage (`AppliedOne.edit_step`),
  and so is each scan (`AppliedOne.scan_sound`), the chain
  (`AppliedOne.chain_sound`) and, after appending the worker and installing
  the wrapper, the application (`AppliedOne.application_sound`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **Lowering does not depend on the external entries.** -/
theorem program_reexport {p : ssa.SsaProgram} {external : Exports} {code : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) p external = some code) (external' : Exports) :
    ∃ code', CoreToFullSsa.program (funIndex := none) p external' = some code' := by
  unfold CoreToFullSsa.program at lowered ⊢
  simp only [Option.bind_eq_bind, Option.pure_def] at lowered ⊢
  obtain ⟨codes, found, -⟩ := Option.bind_eq_some_iff.mp lowered
  rw [found]
  exact ⟨_, rfl⟩

/-- External entries that never name a PC of the program. -/
def NoFunctionEntries (external : Exports) : Prop := ∀ m n arity pc, external m n arity ≠ .function pc

/-- **Moving such entries by any layout keeps them.** -/
theorem PcLayout.exports_fixed {external : Exports} (none_ : NoFunctionEntries external) (layout : PcLayout) :
    layout.exports external = external := by
  funext m n arity
  unfold PcLayout.exports
  cases found : external m n arity with
  | function pc => exact (none_ m n arity pc found).elim
  | _ => rfl

/-- Substituting uses keeps a terminator without tail calls. -/
theorem no_tail_subst {term term' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (rewrite : opt.ir.term_subst_uses term table = ok term')
    (held : opt.sroa.return_value term = ok (true, none) ∨ ∃ values, term = .Return values) :
    opt.sroa.return_value term' = ok (true, none) ∨ ∃ values, term' = .Return values := by
  cases term
  case Return values =>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    cases Result.ok_injective rewrite
    exact .inr ⟨_, rfl⟩
  case Switch val kind cases defBb defArgs =>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    cases Result.ok_injective rewrite
    exact .inl (by simp [opt.sroa.return_value])
  all_goals simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
  all_goals first
    | (rcases held with held | ⟨_, held⟩ <;> simp [opt.sroa.return_value] at held; done)
    | (cases Result.ok_injective rewrite; exact .inl (by simp [opt.sroa.return_value]))

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

/-- **An edit keeps a caller without tail calls.** -/
theorem CallEdit.no_tail (noTail : NoTail edit.caller) : NoTail edit.updated := by
  intro blk member
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  obtain ⟨_, _, rows⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  obtain ⟨original, originalAt, _, term, _⟩ := rows j blk atJ
  exact no_tail_subst term (noTail original (List.mem_of_getElem? originalAt))

/-- **An edit keeps every row's ID.** -/
theorem CallEdit.function_ids (p0 : ssa.SsaProgram) (ids : FunctionIds { p0 with functions := before }) :
    FunctionIds { p0 with functions := after } := by
  intro i g at_
  change after.val[i]? = some g at at_
  by_cases same : i = gi.val
  · subst same
    rw [edit.updated_at] at at_
    cases Option.some.inj at_
    rw [edit.updated_header.2]
    exact ids _ _ edit.callerAt
  · rw [edit.other_at same] at at_
    exact ids i g at_

/-- **An edit moves the external entries by its layout.** -/
theorem CallEdit.moved_entries (p0 : ssa.SsaProgram) {external : Exports}
    (entries : ReferenceExternalEntries { p0 with functions := before } external) :
    ReferenceExternalEntries { p0 with functions := after } ((edit.layout p0).exports external) :=
  reference_external_relocation (edit.functionEdit p0).replacement
    (fun _ _ placed => FunctionPlacement.entry (run := edit.functionEdit p0) placed) entries

end Edit

variable {p q : ssa.SsaProgram}

theorem len_cast_val (fits : p.functions.val.length < 2 ^ 32) :
    (UScalar.cast .U32 p.functions.len : U32).val = p.functions.val.length := by
  rw [UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val]
  exact Nat.mod_eq_of_lt (by simpa using fits)

/-- What every program along an application's call edits keeps. -/
structure AppliedOne.EditReady (out : AppliedOne p q fi arity) (external : Exports) (fs : Functions) : Prop where
  chain : ChainReady p external fi p.functions.len out.original.mod_atom out.original.param_types arity fs
  ids : FunctionIds { p with functions := fs }
  wrapperRow : fs.val[fi.val]? = some out.wrapper
  workerNoTail : ∀ w, fs.val[(UScalar.cast .U32 p.functions.len : U32).val]? = some w → NoTail w
  scope : AllScopeReady fs
  entries : ReferenceExternalEntries { p with functions := fs } external

section Chain

variable {World : Type} (out : AppliedOne p q fi arity) (runtime : Runtime World)
  (fits : p.functions.val.length < 2 ^ 32)
  (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
    entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
include fits entryArity

omit entryArity in
include out in
theorem AppliedOne.wid_ne : (UScalar.cast .U32 p.functions.len : U32).val ≠ fi.val := by
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  rw [UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val]
  rw [Nat.mod_eq_of_lt (by simpa using fits)]
  have lengths : p.functions.length = p.functions.val.length := rfl
  omega

/-- **One call edit of the chain is a stage**, and keeps what the next one
needs, with the external entries moved by its layout. -/
theorem AppliedOne.edit_step {b c : Functions} {gi : Usize} {tuple : ssa.ValId}
    (edit : CallEdit b c gi fi p.functions.len arity tuple) (other : gi.val ≠ fi.val)
    {external : Exports} {source : Program} (lowS : CoreToFullSsa.program (funIndex := none) { p with functions := b } external = some source)
    (ready : out.EditReady external b) (recorded : Recorded edit.caller tuple arity) (room : Room c) :
    ∃ target, CoreToFullSsa.program (funIndex := none) { p with functions := c } ((edit.layout p).exports external) = some target ∧
      ProgramPipelineSound runtime source target ∧ out.EditReady ((edit.layout p).exports external) c := by
  obtain ⟨⟨_, lowered⟩, terms, local_, worker, fiParams⟩ := ready.chain
  have worker' := edit.worker_at worker
  obtain ⟨after, lowAfter⟩ := edit.lowering lowered terms room local_ worker' fiParams
  obtain ⟨target, lowT⟩ := program_reexport lowAfter ((edit.layout p).exports external)
  obtain ⟨code⟩ := reference_edit_code (edit.functionEdit p) lowS lowT (fun first second firstAt secondAt => by
    have firstAt' : edit.caller.blocks.val[0]? = some first := by rw [← List.head?_eq_getElem?]; exact firstAt
    have secondAt' : edit.updated.blocks.val[0]? = some second := by rw [← List.head?_eq_getElem?]; exact secondAt
    obtain ⟨row, rowAt, params⟩ := edit.updated_row firstAt'
    rw [secondAt'] at rowAt
    cases Option.some.inj rowAt
    exact params)
  have typed := (edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))).2.1
  have callerIn := List.mem_of_getElem? edit.callerAt
  have scopeCaller : ScopeReady edit.caller := ready.scope _ callerIn
  obtain ⟨ids, callee, inOld, toFi⟩ := edit.caller_calls
  have callerModule := local_ edit.caller callerIn edit.old (List.mem_of_getElem? edit.oldAt) ids callee edit.args
    edit.fail inOld toFi
  have wrapperRoom := room.of_grows edit.grows out.wrapper (List.mem_of_getElem? ready.wrapperRow)
  obtain ⟨wB, facts⟩ := edit.wrapper_facts out p lowS rfl code typed ready.ids ready.wrapperRow worker
    ready.workerNoTail callerModule room scopeCaller.2.1 wrapperRoom entryArity
  have sound := edit.edit_sound p lowS lowT ready.entries code room scopeCaller recorded typed facts runtime
  refine ⟨target, lowT, sound, ⟨⟨⟨target, lowT⟩, edit.tuple_term terms room,
    edit.callers_local terms room local_ (out.wid_ne fits), worker', edit.fi_params other fiParams⟩,
    edit.function_ids p ready.ids, ?_, ?_, edit.scope_ready ready.scope recorded room, edit.moved_entries p ready.entries⟩⟩
  · rw [edit.other_at (Ne.symm other)]
    exact ready.wrapperRow
  · intro w at_
    by_cases same : (UScalar.cast .U32 p.functions.len : U32).val = gi.val
    · rw [same, edit.updated_at] at at_
      cases Option.some.inj at_
      exact edit.no_tail (ready.workerNoTail _ (by rw [same]; exact edit.callerAt))
    · rw [edit.other_at same] at at_
      exact ready.workerNoTail w at_

/-- **One caller scan is a stage.** -/
theorem AppliedOne.scan_sound {gi : Usize} {g0 : ssa.SsaFunction} {a c : Functions}
    (scan : CallScan fi p.functions.len arity gi g0 a c) (start : a.val[gi.val]? = some g0) (other : gi.val ≠ fi.val)
    {external : Exports} {source : Program} (lowS : CoreToFullSsa.program (funIndex := none) { p with functions := a } external = some source)
    (ready : out.EditReady external a) (room : Room c) :
    ∃ (external' : Exports) (target : Program), CoreToFullSsa.program (funIndex := none) { p with functions := c } external' = some target ∧
      ProgramPipelineSound runtime source target ∧ out.EditReady external' c ∧
      (NoFunctionEntries external → external' = external) := by
  revert room
  induction scan with
  | refl => exact fun _ => ⟨external, source, lowS, .refl runtime source, ready, fun _ => rfl⟩
  | @edit b c t prior edit site ih =>
    intro room
    have roomB := room.of_grows edit.grows
    obtain ⟨external₁, middle, lowM, soundM, readyB, fixed₁⟩ := ih roomB
    obtain ⟨_, h, atH, _, recordedH⟩ := prior.scope_ready start ready.scope roomB
    rw [edit.callerAt] at atH
    cases Option.some.inj atH
    obtain ⟨target, lowT, soundT, readyC⟩ :=
      out.edit_step runtime fits entryArity edit other lowM readyB (recordedH t site) room
    refine ⟨_, target, lowT, soundM.trans soundT, readyC, fun none_ => ?_⟩
    rw [fixed₁ none_]
    exact PcLayout.exports_fixed none_ _

/-- **The chain of caller scans is a stage.** -/
theorem AppliedOne.chain_sound {a c : Functions} (scans : ScanChain fi p.functions.len arity a c)
    {external : Exports} {source : Program} (lowS : CoreToFullSsa.program (funIndex := none) { p with functions := a } external = some source)
    (ready : out.EditReady external a) (room : Room c) :
    ∃ (external' : Exports) (target : Program), CoreToFullSsa.program (funIndex := none) { p with functions := c } external' = some target ∧
      ProgramPipelineSound runtime source target ∧ out.EditReady external' c ∧
      (NoFunctionEntries external → external' = external) := by
  revert room
  induction scans with
  | refl => exact fun _ => ⟨external, source, lowS, .refl runtime source, ready, fun _ => rfl⟩
  | scan _ start scan other ih =>
    intro room
    obtain ⟨external₁, middle, lowM, soundM, readyB, fixed₁⟩ := ih (room.of_grows (scan.chain other).grows)
    obtain ⟨external₂, target, lowT, soundT, readyC, fixed₂⟩ :=
      out.scan_sound runtime fits entryArity scan start other lowM readyB room
    refine ⟨external₂, target, lowT, soundM.trans soundT, readyC, fun none_ => ?_⟩
    have none' : NoFunctionEntries external₁ := by rw [fixed₁ none_]; exact none_
    rw [fixed₂ none', fixed₁ none_]

end Chain

section Installed

variable (out : AppliedOne p q fi arity)

/-- The worker has no tail calls. -/
theorem AppliedOne.worker_no_tail : NoTail out.worker := by
  intro blk member
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  obtain ⟨rf, atF, _, _, term⟩ := out.worker_rows.rows j blk atJ
  rcases term with same | ret
  · rw [same]
    cases out.candidate.terminators rf (List.mem_of_getElem? atF) with
    | other retained => exact .inl retained
    | tuple returns _ =>
      obtain ⟨_, values, isReturn, _⟩ := return_value_sound returns
      exact .inr ⟨values, isReturn⟩
  · exact .inr ret

/-- **The installed program keeps every row's ID.** -/
theorem AppliedOne.installed_ids (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32) :
    FunctionIds out.installedProgram := by
  intro i g at_
  change out.installed.val[i]? = some g at at_
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  rw [out.installed_val] at at_
  by_cases same : i = fi.val
  · subst same
    rw [List.getElem?_set_self (by rw [out.appended]; simp; omega)] at at_
    cases Option.some.inj at_
    rw [out.wrapper_header.2]
    exact ids _ _ out.originalAt
  · rw [List.getElem?_set_ne (Ne.symm same), out.appended] at at_
    by_cases inside : i < p.functions.val.length
    · rw [List.getElem?_append_left inside] at at_
      exact ids i g at_
    · rw [List.getElem?_append_right (by omega)] at at_
      by_cases last : i = p.functions.val.length
      · subst last
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        exact out.worker_id fits
      · have past : 0 < i - p.functions.val.length := by omega
        simp [past.ne'] at at_

/-- **The installed program is ready for the call edits**, with the
external entries moved by the installation's layout. -/
theorem AppliedOne.installed_edit_ready (ready : ApplicationReady p) (ids : FunctionIds p)
    (terms : TupleTerm p.functions) (local_ : CallersLocal p.functions fi out.original.mod_atom)
    (scope : AllScopeReady p.functions) (room : Room q.functions) {external : Exports} {source : Program}
    (entries : ReferenceExternalEntries p external) (lowered : CoreToFullSsa.program (funIndex := none) p external = some source) :
    out.EditReady (out.layout.exports external) out.installed := by
  have chain := out.installed_ready ready terms local_ lowered
  obtain ⟨⟨_, installedLowered⟩, chainTerms, chainLocal, chainWorker, chainParams⟩ := chain
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  refine ⟨⟨program_reexport installedLowered _, chainTerms, chainLocal, chainWorker, chainParams⟩,
    out.installed_ids ids ready.fits, ?_, ?_, out.installed_scope_ready scope room,
    reference_external_relocation out.replacement out.relocates (out.appended_entries entries)⟩
  · rw [out.installed_val, List.getElem?_set_self (by rw [out.appended]; simp; omega)]
  · intro w at_
    rw [len_cast_val ready.fits, out.worker_installed] at at_
    cases Option.some.inj at_
    exact out.worker_no_tail

end Installed

/-- **One application of `sroa` is a program stage**: appending the worker
and installing the wrapper (S-4e), then the call edits along the caller
scans, lowered with the external entries moved by each step's layout. -/
theorem AppliedOne.application_sound {World : Type} (runtime : Runtime World) (out : AppliedOne p q fi arity)
    (ready : ApplicationReady p) (ids : FunctionIds p) (consistent : CaptureConsistent p)
    (terms : TupleTerm p.functions) (local_ : CallersLocal p.functions fi out.original.mod_atom)
    (scope : AllScopeReady p.functions) (room : Room q.functions) {external : Exports} {source : Program}
    (entries : ReferenceExternalEntries p external) (lowP : CoreToFullSsa.program (funIndex := none) p external = some source) :
    ∃ (external' : Exports) (final : Program), CoreToFullSsa.program (funIndex := none) q external' = some final ∧
      ProgramPipelineSound runtime source final ∧ ReferenceExternalEntries q external' ∧ FunctionIds q ∧
      (NoFunctionEntries external → external' = external) := by
  have originalIn := List.mem_of_getElem? out.originalAt
  have entryArity := ready.entryArity _ originalIn
  obtain ⟨middle, lowS, -, -, -, -⟩ := out.appended_lowering ready.fits ready.exportsKnown lowP
  have installedReady := out.installed_edit_ready ready ids terms local_ scope room entries lowP
  obtain ⟨target, lowT⟩ := installedReady.chain.lowers
  have wrapperRoom := room _ (List.mem_of_getElem? out.wrapperAt)
  have head := out.append_install_sound runtime ready ids wrapperRoom (scope _ originalIn) consistent entries lowP
    lowS lowT
  obtain ⟨external', final, lowQ, edits, readyQ, fixed⟩ :=
    out.chain_sound runtime ready.fits entryArity out.scans lowT installedReady room
  rw [← out.metadata] at lowQ
  have entriesQ := readyQ.entries
  rw [← out.metadata] at entriesQ
  have idsQ := readyQ.ids
  rw [← out.metadata] at idsQ
  refine ⟨external', final, lowQ, head.trans edits, entriesQ, idsQ, fun none_ => ?_⟩
  have installedFixed := PcLayout.exports_fixed none_ out.layout
  have none' : NoFunctionEntries (out.layout.exports external) := by rw [installedFixed]; exact none_
  rw [fixed none', installedFixed]

/-- **Every production application is a program stage.** Along the actual
plan sequence of `sroa`, each plan step leaves the program unchanged or is
an application that, from a ready, lowered input with scope-ready
functions, `Term` projections and local callers, and room for the output's
values, lowers to a program it refines. -/
theorem sroa_application_stages {World : Type} {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {s s' : ssa.SsaProgram}, PlanStep plans callers i s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ (runtime : Runtime World), ApplicationReady s → FunctionIds s → CaptureConsistent s →
            TupleTerm s.functions → CallersLocal s.functions fi out.original.mod_atom →
            AllScopeReady s.functions → Room s'.functions →
            ∀ {external : Exports} {source : Program}, ReferenceExternalEntries s external →
              CoreToFullSsa.program (funIndex := none) s external = some source →
              ∃ (external' : Exports) (final : Program), CoreToFullSsa.program (funIndex := none) s' external' = some final ∧
                ProgramPipelineSound runtime source final ∧ ReferenceExternalEntries s' external' ∧
                FunctionIds s' ∧ (NoFunctionEntries external → external' = external) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    exact .inr ⟨_, _, out, fun runtime ready ids consistent terms local_ scope room _ _ entries lowP =>
      out.application_sound runtime ready ids consistent terms local_ scope room entries lowP⟩

end BeamcProofs.Opt.Extracted.Sroa
