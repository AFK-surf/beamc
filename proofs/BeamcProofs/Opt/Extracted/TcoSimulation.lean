import BeamcProofs.Opt.Extracted.CoreToFullSsaControlFlow
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Opt.Extracted.TcoSimulation

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open CoreToFullSsa ProgramSimulation

private def writeParams (regs : RegFile) (slots : List Nat) (values : List FullVal) : RegFile :=
  (slots.zip values).foldl (fun regs (dest, value) => regs.write dest value) regs

private theorem writeParams_other (slots : List Nat) (values : List FullVal) (regs : RegFile)
    (index : Nat) (outside : index ∉ slots) : writeParams regs slots values index = regs index := by
  induction slots generalizing values regs with
  | nil => rfl
  | cons dest slots ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      have different : index ≠ dest := fun equal => outside (List.mem_cons.mpr (.inl equal))
      have tail : index ∉ slots := fun member => outside (List.mem_cons_of_mem dest member)
      change writeParams (regs.write dest value) slots values index = regs index
      rw [ih values (regs.write dest value) tail]
      simp [RegFile.write, Ne.symm different]

private theorem writeParams_read {slots : List Nat} {values : List FullVal} (regs : RegFile)
    (distinct : slots.Nodup) (arity : slots.length = values.length)
    {index dest : Nat} (selected : slots[index]? = some dest) :
    writeParams regs slots values dest = values[index]? := by
  induction slots generalizing values regs index with
  | nil => simp at selected
  | cons first slots ih =>
    obtain ⟨outside, remaining⟩ := List.nodup_cons.mp distinct
    cases values with
    | nil => simp at arity
    | cons value values =>
      have lengths : slots.length = values.length := by simpa using arity
      cases index with
      | zero =>
        have same : first = dest := by simpa using selected
        subst dest
        change writeParams (regs.write first value) slots values first = some value
        rw [writeParams_other _ _ _ _ outside]
        simp [RegFile.write]
      | succ index =>
        exact ih (regs.write first value) remaining lengths selected

/-- The original call installs arguments in consecutive ABI slots. At the
real Rust header those same values are assigned to the old entry parameters. -/
theorem header_registers {p q : ssa.SsaProgram} {fi : Std.Usize} (output : TcoOutput p q fi)
    {old header : ssa.SsaBlock} (bound : output.original.blocks.val.length ≤ Std.U32.max)
    (oldAt : output.original.blocks.val[0]? = some old)
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (unique : old.params.val.Nodup) {regs : RegFile} {values : List FullVal}
    (arity : old.params.val.length = values.length) (entry : List ssa.ValId) :
    Registers (fun index => old.params.val[index]?.map (slot entry))
      (fun index => values[index]?)
      (writeParams regs (header.params.val.map (slot entry)) values) := by
  have same : header.params = old.params := by
    simpa only [oldAt, headerAt, Option.map_some, Option.some.injEq] using output.header_params bound
  rw [same]
  intro index dest selected
  have reads : (old.params.val.map (slot entry))[index]? = some dest := by
    simpa only [List.getElem?_map] using selected
  exact (writeParams_read regs (unique.map (slot_injective entry)) (by simpa using arity) reads).symm

/-- The real Rust tail edge and the linked code at the two relocated points. -/
structure TailSite (source target : Program) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) (layout : Relocation) (s t : State World) where
  index : Nat
  old : ssa.SsaBlock
  originalEntry : ssa.SsaBlock
  header : ssa.SsaBlock
  args : alloc.vec.Vec ssa.ValId
  sourceArgs : List Operand
  values : List FullVal
  sourcePc : Nat
  base : Nat
  entry : List ssa.ValId
  localEntry : ssa.FuncId → Option Nat
  sourceCode : codeAt source s = some (.control (.callDirect sourcePc sourceArgs .tail))
  sourceRead : sourceArgs.mapM (Operand.read s.frame.regs) = some values
  blockAt : output.relocated.blocks.val[index]? = some old
  selfTail : old.term = .TailCallDirect output.original.id args
  fits : headerFits output.relocated.blocks output.relocated.val_types output.header args = true
  headerAt : output.rewritten.blocks.val[output.header.val]? = some header
  arity : header.params.val.length = args.val.length
  targetRead : (args.val.map (operand entry)).mapM (Operand.read t.frame.regs) = some values
  targetCode : codeAt target t = (output.rewritten.blocks.val[index]?.bind fun b =>
    (term output.rewritten base entry localEntry b.term).map Block.control)
  bound : output.original.blocks.val.length ≤ Std.U32.max
  entryAt : output.original.blocks.val[0]? = some originalEntry
  distinct : originalEntry.params.val.Nodup
  argumentArity : originalEntry.params.val.length = values.length
  points : layout.points ⟨s.currentModule, sourcePc⟩
    ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩
  slots : layout.slots ⟨s.currentModule, sourcePc⟩
    ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩ =
    fun index => originalEntry.params.val[index]?.map (slot entry)

/-- The rewrite preserves the saved continuations and relates the fresh
source frame to the header's parameter assignments. -/
theorem tail_match (runtime : Runtime World) {source target : Program}
    {p q : ssa.SsaProgram} {fi : Std.Usize} {output : TcoOutput p q fi}
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    (site : TailSite source target output layout s t) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  rcases site with ⟨index, old, originalEntry, header, args, sourceArgs, values, sourcePc,
    base, entry, localEntry, sourceCode, sourceRead, blockAt, selfTail, fits, headerAt, arity, targetRead,
    targetCode, bound, entryAt, distinct, argumentArity, points, slots⟩
  obtain ⟨st, tt, sn, tn, oldStep, newStep, observations, oldStack, newStack,
    oldFrame, newFrame, oldProcess, newProcess⟩ :=
    tco_tail_steps runtime source target s t output localEntry sourceCode sourceRead blockAt
      selfTail fits headerAt arity targetRead targetCode
  rw [newStep]
  refine ⟨st, sn, ?_, observations, ?_⟩
  · simpa only [List.append_nil] using Steps.next oldStep (.refl sn)
  · refine ⟨?_, ?_, ?_⟩
    · rw [oldFrame, newFrame]
      refine ⟨points, ?_, rfl, related.frame.targetHandlers, rfl, related.frame.targetCaught⟩
      change Registers (layout.slots ⟨s.currentModule, sourcePc⟩
        ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩)
        (fun index => values[index]?) (writeParams t.frame.regs (header.params.val.map (slot entry)) values)
      rw [slots]
      exact header_registers output bound entryAt headerAt distinct argumentArity entry
    · simpa only [oldStack, newStack] using related.stack
    · dsimp [SameProcess] at *
      let reset := fun process : Process World => { process with reds := 0 }
      exact (congrArg reset oldProcess).trans (related.process.trans (congrArg reset newProcess).symm)

/-- A relocated entry with its actual predecessor ABI and header parameter rows. -/
structure EntrySite (target : Program) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) (layout : Relocation) (s t : State World) where
  header : ssa.SsaBlock
  base : Nat
  values : List FullVal
  localEntry : ssa.FuncId → Option Nat
  bound : output.original.blocks.val.length ≤ Std.U32.max
  pc : t.frame.point.pc = base
  headerAt : output.rewritten.blocks.val[output.header.val]? = some header
  arity : header.params.val.length = output.params.val.length
  evaluated : (output.params.val.map (operand output.params.val)).mapM
    (Operand.read t.frame.regs) = some values
  placed : codeAt target t = (output.rewritten.blocks.val[0]?.bind fun b =>
    (term output.rewritten base output.params.val localEntry b.term).map Block.control)
  originalEntry : ssa.SsaBlock
  entryAt : output.original.blocks.val[0]? = some originalEntry
  distinct : originalEntry.params.val.Nodup
  argumentArity : originalEntry.params.val.length = values.length
  entryRegs : ∀ index, index < values.length → s.frame.regs index = values[index]?
  points : layout.points s.frame.point
    ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩
  slots : layout.slots s.frame.point
    ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩ =
    fun index => originalEntry.params.val[index]?.map (slot output.params.val)

/-- The trampoline installs the ABI values and takes a target-only step. -/
theorem entry_match (runtime : Runtime World) (source : Program) {target : Program}
    {p q : ssa.SsaProgram} {fi : Std.Usize} {output : TcoOutput p q fi}
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    (site : EntrySite target output layout s t) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  rcases site with ⟨header, base, values, localEntry, bound, pc, headerAt, arity, evaluated, placed,
    originalEntry, entryAt, distinct, argumentArity, entryRegs, points, slots⟩
  rw [tco_entry_step runtime target t output localEntry bound pc headerAt arity evaluated placed]
  refine ⟨[], s, .refl s, rfl, ⟨?_, related.stack, related.process⟩⟩
  refine ⟨points, ?_, related.frame.sourceHandlers, related.frame.targetHandlers,
    related.frame.sourceCaught, related.frame.targetCaught⟩
  change Registers (layout.slots s.frame.point
    ⟨t.currentModule, blockPc output.rewritten base output.header.val⟩) s.frame.regs
    (writeParams t.frame.regs (header.params.val.map (slot output.params.val)) values)
  rw [slots]
  intro index dst selected
  have inside : index < values.length := by
    rw [← argumentArity]
    by_contra! outside
    simp [List.getElem?_eq_none outside] at selected
  exact (entryRegs index inside).trans
    (header_registers output bound entryAt headerAt distinct argumentArity output.params.val
      index dst selected)

/-- The transformed function's entry and self-tail sites are distinguished
from the ordinary linked operations used by the rest of the program. -/
inductive TcoSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Std.Usize} (output : TcoOutput p q fi)
    (layout : Relocation) (s t : State World) : Prop where
  | ordinary : Site runtime source target layout s t → TcoSite runtime source target output layout s t
  | entry : EntrySite target output layout s t → TcoSite runtime source target output layout s t
  | tail : TailSite source target output layout s t → TcoSite runtime source target output layout s t

/-- The successful extracted pass yields either the original program or the
entry relocation and actual tail rewrites. The coverage certificate records
linked PCs and argument availability after matching observable prefixes. -/
theorem tco_paired_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Std.Usize} {before after : opt.facts.Facts} {count : Std.U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : Program}
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (initialSame : q = p → s₀ = t₀)
    (covered : ∀ (output : TcoOutput p q fi) s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      TcoSite runtime source target output layout s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) := by
  rcases tco_output run with ⟨_, same, _⟩ | changed
  · have code : source = target := Option.some.inj
      (sourceLink.symm.trans (by simpa only [same] using targetLink))
    rw [code, initialSame same]
    exact fun _ trace => trace
  · obtain ⟨output⟩ := changed
    apply observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start
    intro s t reached related
    cases covered output s t reached related with
    | ordinary site => exact site.match_step related
    | entry site => exact entry_match runtime source related site
    | tail site => exact tail_match runtime related site

theorem tco_reachable_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Std.Usize} {before after : opt.facts.Facts} {count : Std.U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : Program}
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (initialSame : q = p → s₀ = t₀)
    (covered : ∀ (output : TcoOutput p q fi) s t,
      Reachable (FullSsa.step runtime source) s₀ s → Reachable (FullSsa.step runtime target) t₀ t →
      StateAgreement layout s t →
      TcoSite runtime source target output layout s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) :=
  tco_paired_trace_refine runtime run sourceLink targetLink layout s₀ t₀ start initialSame
    (fun output s t paired => covered output s t paired.reachable.1 paired.reachable.2)

theorem tco_program_trace_refine (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Std.Usize} {before after : opt.facts.Facts} {count : Std.U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : Program}
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (initialSame : q = p → s₀ = t₀)
    (covered : ∀ (output : TcoOutput p q fi) s t, StateAgreement layout s t →
      TcoSite runtime source target output layout s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) :=
  tco_reachable_trace_refine runtime run sourceLink targetLink layout s₀ t₀ start initialSame
    (fun output s t _ _ => covered output s t)

end BeamcProofs.Opt.Extracted.TcoSimulation
