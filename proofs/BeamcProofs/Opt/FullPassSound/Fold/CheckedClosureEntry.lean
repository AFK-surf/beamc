import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open FactsCheckProofs (getP)

local elab "referenceHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- The actual reference closure table only binds a function whose ID
occurs in MakeFun. The recorded signature accounts for all its parameters. -/
theorem closure_declared_of_funs {core : ssa.SsaProgram}
    {program : Program} {entry : LocalFunEntry} {m id : Nat}
    (funs : program.funs = (CoreToFullSsa.programLink core).funs)
    (resolved : program.funs m id = some entry) :
    ∃ f : ssa.SsaFunction, core.functions.val[id]? = some f ∧ f.id.val = id ∧ f.mod_atom.val = m ∧
      entry.signature.arity + entry.signature.captures = f.param_types.val.length ∧
      (referenceHelper% findEntry) ((referenceHelper% moduleLayout) core m) f.id = some entry.pc ∧
      ∃ creator ∈ core.functions.val, ∃ block ∈ creator.blocks.val, ∃ dst free,
        .MakeFun dst f.id free ∈ block.instrs.val ∧ free.val.length = entry.signature.captures := by
  rw [funs] at resolved
  let captures := (referenceHelper% captureCounts) core
  let resolve (f : ssa.SsaFunction) : Option LocalFunEntry := do
    if f.id.val ≠ id ∨ f.mod_atom.val ≠ m then none else
      let count ← captures.lookup id
      if count > f.param_types.val.length then none else
        match f.conv with
        | .UnboxedWorker => none
        | .Boxed => do
          let pc ← (referenceHelper% findEntry) ((referenceHelper% moduleLayout) core m) f.id
          return ⟨pc, ⟨f.param_types.val.length - count, count⟩⟩
  change (core.functions.val[id]?.bind resolve) = some entry at resolved
  obtain ⟨f, atFunction, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  unfold resolve at resolved
  split at resolved
  · cases resolved
  rename_i mismatched
  have indexed := Classical.not_not.mp (not_or.mp mismatched).1
  have inModule := Classical.not_not.mp (not_or.mp mismatched).2
  obtain ⟨count, atCount, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  split at resolved
  · cases resolved
  rename_i legal
  cases conv : f.conv
  · rw [conv] at resolved
    obtain ⟨pc, address, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases Option.some.inj resolved
    refine ⟨f, atFunction, indexed, inModule, (by dsimp; omega), address, ?_⟩
    obtain ⟨previous, following, layout, _⟩ := List.lookup_eq_some_iff.mp atCount
    have declared : (id, count) ∈ captures :=
      layout.symm ▸ List.mem_append_right previous List.mem_cons_self
    change (id, count) ∈ core.functions.val.flatMap (fun r => r.blocks.val.flatMap
      (fun block => block.instrs.val.filterMap (fun
        | .MakeFun _ callee free => some (callee.val, free.val.length)
        | _ => none))) at declared
    obtain ⟨creator, creatorAt, declared⟩ := List.mem_flatMap.mp declared
    obtain ⟨block, blockAt, declared⟩ := List.mem_flatMap.mp declared
    obtain ⟨instruction, atInstruction, declared⟩ := List.mem_filterMap.mp declared
    cases instruction <;> try solve | cases declared
    case MakeFun dst callee free =>
      have key := Prod.mk.inj (Option.some.inj declared)
      have same : callee = f.id := UScalar.eq_of_val_eq (key.1.trans indexed.symm)
      subst callee
      exact ⟨creator, creatorAt, block, blockAt, dst, free, atInstruction, key.2⟩
  · rw [conv] at resolved
    cases resolved


theorem fold_linked_closure_declared {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {entry : LocalFunEntry} {m id : Nat}
    (built : CoreToFullSsa.program core external = some program)
    (resolved : program.funs m id = some entry) :
    ∃ f : ssa.SsaFunction, core.functions.val[id]? = some f ∧ f.id.val = id ∧ f.mod_atom.val = m ∧
      entry.signature.arity + entry.signature.captures = f.param_types.val.length ∧
      (referenceHelper% findEntry) ((referenceHelper% moduleLayout) core m) f.id = some entry.pc ∧
      ∃ creator ∈ core.functions.val, ∃ block ∈ creator.blocks.val, ∃ dst free,
        .MakeFun dst f.id free ∈ block.instrs.val ∧ free.val.length = entry.signature.captures :=
  closure_declared_of_funs (CoreToFullSsa.program_tables built).2 resolved

/-- Witness installation does not retain incoming guesses for a function
whose address is taken by MakeFun. -/
def ClosureParameterClaims (core : ssa.SsaProgram) (facts : opt.facts.Facts) : Prop :=
  ∀ {creator f : ssa.SsaFunction} {block entry : ssa.SsaBlock} {dst : ssa.ValId}
    {free : alloc.vec.Vec ssa.ValId},
    creator ∈ core.functions.val → block ∈ creator.blocks.val →
    .MakeFun dst f.id free ∈ block.instrs.val →
    core.functions.val[f.id.val]? = some f → f.blocks.val[0]? = some entry →
    ∀ param ∈ entry.params.val, getP (FactsCheckProofs.valsOf facts f.id.val) param = .Any

theorem ScopedFacts.enter_declared_closure {core : ssa.SsaProgram} {external : Exports}
    {facts : opt.facts.Facts} {program : Program} {f : ssa.SsaFunction}
    {base m id : Nat} {entry : LocalFunEntry} {code : Gvn.ReferenceFunctionCode program f base}
    {table : alloc.vec.Vec witness.ValFact} {args : List FullVal} {process : Process World}
    (built : CoreToFullSsa.program core external = some program)
    (declared : ClosureParameterClaims core facts)
    (resolved : program.funs m id = some entry)
    (atFunction : core.functions.val[id]? = some f)
    (stored : facts.vals.val[id]? = some table) :
    ScopedFacts code table.deref base (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
  obtain ⟨callee, calleeAt, same, _, _, _, creator, creatorAt, block, blockAt, dst, free, makeFun, _⟩ :=
    fold_linked_closure_declared built resolved
  cases Option.some.inj (calleeAt.symm.trans atFunction)
  have atEntry := code.entryRead
  rw [List.head?_eq_getElem?] at atEntry
  intro param value scope _
  have original : core.functions.val[f.id.val]? = some f := by rwa [same]
  have claim := declared creatorAt blockAt makeFun original atEntry param (reference_entry_parameter scope)
  rw [same] at claim
  simp only [FactsCheckProofs.valsOf, stored, Option.map_some, Option.getD_some] at claim
  rw [BeamcProofs.Ssa.deref_val, claim]
  trivial


/-- At an actual local closure entry, the arguments and captures occupy
the complete verified parameter tuple and use the address-taken claims. -/
theorem ScopedFacts.enter_local_closure_call {core : ssa.SsaProgram} {external : Exports}
    {facts : opt.facts.Facts} {program : Program} {f : ssa.SsaFunction}
    {m id arity : Nat} {entry : LocalFunEntry} {code : Gvn.ReferenceFunctionCode program f entry.pc}
    {table : alloc.vec.Vec witness.ValFact} {args captures : List FullVal}
    {before after : State World} {runtime : Runtime World} {trace : Trace} {mode : CallMode}
    (built : CoreToFullSsa.program core external = some program)
    (declared : ClosureParameterClaims core facts)
    (resolved : program.funs m id = some entry)
    (atFunction : core.functions.val[id]? = some f)
    (stored : facts.vals.val[id]? = some table)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (count : args.length = arity) (signature : entry.signature = ⟨arity, captures.length⟩)
    (called : callFun runtime program.exports program.funs before (.fn (.local m id arity) captures) args mode =
      .next trace after) :
    after.currentModule = f.mod_atom.val ∧ after.frame.point.pc = entry.pc ∧
      (args ++ captures).length = code.entry.params.val.length ∧
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  obtain ⟨callee, calleeAt, _, inModule, width, _⟩ := fold_linked_closure_declared built resolved
  cases Option.some.inj (calleeAt.symm.trans atFunction)
  have atEntry := code.entryRead
  rw [List.head?_eq_getElem?] at atEntry
  obtain ⟨root, _, params, arityTypes, _⟩ := (BeamcProofs.Ssa.verify_struct f verified).1
  have entryIs : f.blocks.val[0] = code.entry := by
    exact Option.some.inj ((List.getElem?_eq_getElem root).symm.trans atEntry)
  rw [entryIs] at params
  have fullCount : (args ++ captures).length = code.entry.params.val.length := by
    rw [List.length_append, count, params, ← arityTypes]
    simpa only [signature] using width
  have claims : ScopedFacts code table.deref entry.pc
      (State.initial ⟨f.mod_atom.val, entry.pc⟩ (before.charge runtime 1).2.process (args ++ captures)).frame.regs :=
    fun {_ _} scope read => ScopedFacts.enter_declared_closure (code := code)
      (process := (before.charge runtime 1).2.process)
      built declared resolved atFunction stored scope read
  simp only [callFun, count, ne_eq, not_true, ↓reduceIte, resolved, signature, TracedStep.prepend, enterCall,
    List.append_nil, TracedStep.next.injEq] at called
  obtain ⟨_, rfl⟩ := called
  exact ⟨inModule.symm, rfl, fullCount, claims⟩

end BeamcProofs.Opt.FullPassSound.Fold
