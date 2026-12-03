import BeamcProofs.Opt.FullPassSound.Fold.RederiveInstructions
import BeamcProofs.Opt.FullPassSound.Fold.RederiveParameters

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec (FullVal)

private def FactsPreserved (realized : Nat → Nat → FullVal → Prop)
    (before after : opt.facts.Facts) : Prop :=
  ValueFacts realized after.vals ∧ after.rets = before.rets ∧
    after.exec = before.exec ∧ after.accepted = before.accepted

private theorem FactsPreserved.trans {realized : Nat → Nat → FullVal → Prop}
    {a b c : opt.facts.Facts} (first : FactsPreserved realized a b)
    (second : FactsPreserved realized b c) : FactsPreserved realized a c :=
  ⟨second.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1,
    second.2.2.2.trans first.2.2.2⟩

abbrev RederiveIncoming := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))

def rederiveRowStep (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction)
    (cfg : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite) (edges : RederiveIncoming)
    (before after : RederiveCursor) : Prop :=
  opt.fold.rederive_loop0.body p.literals fi f cfg defs edges before.1 before.2.1
    before.2.2.1 before.2.2.2 = ok (.cont after)

/-- The entry row reads the table at its outer-loop cursor. Any other
row first runs the actual parameter-join loop. -/
def rederiveRowEntry (fi : Usize) (f : ssa.SsaFunction)
    (cfg : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite) (edges : RederiveIncoming)
    (row : Usize) (block : ssa.SsaBlock) (before start : RederiveCursor) : Prop :=
  start.2.1 = before.2.1 ∧ start.2.2.1 = before.2.2.1 ∧ start.2.2.2 = 0#usize ∧
    if row = 0#usize then start.1 = before.1 else
      opt.fold.rederive_loop0_loop0 fi before.1 f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
        cfg.idom cfg.dom_pre cfg.dom_last defs edges row block 0#usize = ok (start.1, block.instrs)

/-- An instruction starts with a table obtained by the original CFG scan,
including every earlier row and the current parameter join. -/
def RederiveRowVisit (p : ssa.SsaProgram) (fi : Usize) (initial : opt.facts.Facts)
    (f : ssa.SsaFunction) (row : Usize) (block : ssa.SsaBlock) (start : RederiveCursor) : Prop :=
  ∃ (cfg : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite) (edges : RederiveIncoming)
    (before : RederiveCursor) (id : U32),
    opt.cfg.build f = ok cfg ∧ opt.cfg.def_sites f = ok defs ∧ opt.rewrite.in_edges f = ok edges ∧
    Relation.ReflTransGen (rederiveRowStep p fi f cfg defs edges)
      (initial, alloc.vec.Vec.new witness.ValFact, alloc.vec.Vec.new ssa.ValId, 0#usize) before ∧
    cfg.rpo.val[before.2.2.2.val]? = some id ∧ row = UScalar.cast .Usize id ∧
    rederiveRowEntry fi f cfg defs edges row block before start

/-- Concrete transfer premises are attached to the production rows and
table snapshots this rederivation actually visits. -/
structure RederiveTransfers (realized : Nat → Nat → FullVal → Prop)
    (p : ssa.SsaProgram) (fi : Usize) (initial : opt.facts.Facts) : Prop where
  instructions : ∀ {f : ssa.SsaFunction} {row : Usize} {block : ssa.SsaBlock} {start : RederiveCursor},
    p.functions.val[fi.val]? = some f →
    f.blocks.val[row.val]? = some block →
    RederiveRowVisit p fi initial f row block start →
    InstructionTransfer realized fi f p.literals block.instrs start initial.rets
  parameters : ∀ {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {row : Usize} {block : ssa.SsaBlock},
    p.functions.val[fi.val]? = some f →
    opt.cfg.build f = ok cfg →
    opt.cfg.def_sites f = ok defs →
    opt.rewrite.in_edges f = ok edges →
    row ≠ 0#usize →
    f.blocks.val[row.val]? = some block →
    ParameterTransfer realized fi f cfg defs edges row block

/-- Additional properties of the table can use the exact transfer at a
source instruction and the fact that a parameter join only writes its parameters. -/
structure RederiveInvariant (realized : Nat → Nat → FullVal → Prop)
    (p : ssa.SsaProgram) (fi : Usize) (holds : opt.facts.Facts → Prop) : Prop where
  instructions : ∀ {f : ssa.SsaFunction} {row : Usize} {block : ssa.SsaBlock} {a b : RederiveCursor},
    p.functions.val[fi.val]? = some f → f.blocks.val[row.val]? = some block →
    rederiveInstructionStep fi f p.literals block.instrs a b →
    ValueFacts realized a.1.vals → holds a.1 → holds b.1
  parameters : ∀ {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : RederiveIncoming} {row : Usize} {block : ssa.SsaBlock} {a b : opt.facts.Facts},
    p.functions.val[fi.val]? = some f → f.blocks.val[row.val]? = some block →
    opt.fold.rederive_loop0_loop0 fi a f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index cfg.idom cfg.dom_pre cfg.dom_last
      defs edges row block 0#usize = ok (b, block.instrs) →
    (∀ id, id ∉ block.params.val → storedValueFact b fi id = storedValueFact a fi id) →
    holds a → holds b

private theorem rederive_row {realized : Nat → Nat → FullVal → Prop} {holds : opt.facts.Facts → Prop}
    {p : ssa.SsaProgram} {fi r next : Usize}
    {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {before after initial : opt.facts.Facts}
    {out out' : TransferOutputs} {destinations destinations' : TransferDestinations}
    (valid : RederiveTransfers realized p fi initial) (located : p.functions.val[fi.val]? = some f)
    (built : opt.cfg.build f = ok cfg) (computedDefs : opt.cfg.def_sites f = ok defs)
    (computedEdges : opt.rewrite.in_edges f = ok edges)
    (visited : Relation.ReflTransGen (rederiveRowStep p fi f cfg defs edges)
      (initial, alloc.vec.Vec.new witness.ValFact, alloc.vec.Vec.new ssa.ValId, 0#usize)
      (before, out, destinations, r))
    (sound : ValueFacts realized before.vals) (returnTable : before.rets = initial.rets)
    (current : holds before) (invariant : RederiveInvariant realized p fi holds)
    (run : opt.fold.rederive_loop0.body p.literals fi f cfg defs edges before out destinations r =
      ok (.cont (after, out', destinations', next))) :
    FactsPreserved realized before after ∧ holds after := by
  simp only [opt.fold.rederive_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨number, numbered, run⟩ := run
  simp only [lift, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨block, stored, run⟩ := run
  let index : Usize := UScalar.cast .Usize number
  have blockAt : f.blocks.val[index.val]? = some block := vector_index.mp stored
  by_cases entry : index = 0#usize
  · have test : (index != 0#usize) = false := by simp [entry]
    change (if (index != 0#usize) = true then _ else _) = _ at run
    rw [test] at run
    simp only [Bool.false_eq_true, ↓reduceIte, rederive_entry_loop] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨learned, outputs, written⟩, scanned, run⟩ := run
    change Std.bind (r + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    have atStart : RederiveRowVisit p fi initial f index block (before, out, destinations, 0#usize) := by
      refine ⟨cfg, defs, edges, _, number, built, computedDefs, computedEdges, visited,
        vector_index.mp numbered, rfl, rfl, rfl, rfl, ?_⟩
      rw [ite_eq_left entry]
    obtain ⟨facts, checked, _⟩ := rederive_instructions_keep
      (valid.instructions located blockAt atStart) sound returnTable current
      (invariant.instructions located blockAt) scanned
    exact ⟨facts, checked⟩
  · have test : (index != 0#usize) = true := by simp [entry]
    change (if (index != 0#usize) = true then _ else _) = _ at run
    rw [test, ite_eq_left (rfl : true = true), bind_eq_ok] at run
    obtain ⟨⟨updated, code⟩, parameters, run⟩ := run
    obtain ⟨localFacts, untouched⟩ := rederive_parameters_with_untouched_slots
      (valid.parameters located built computedDefs computedEdges entry blockAt) sound parameters
    have codeIs := localFacts.2.2.2.2
    subst code
    change Std.bind (opt.fold.rederive_loop0_loop1 p.literals fi updated f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.blocks f.val_types out destinations block.instrs 0#usize) _ =
      _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨learned, outputs, written⟩, scanned, run⟩ := run
    change Std.bind (r + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    have afterParams : FactsPreserved realized before updated :=
      ⟨localFacts.1, localFacts.2.1, localFacts.2.2.1, localFacts.2.2.2.1⟩
    have atStart : RederiveRowVisit p fi initial f index block (updated, out, destinations, 0#usize) := by
      refine ⟨cfg, defs, edges, _, number, built, computedDefs, computedEdges, visited,
        vector_index.mp numbered, rfl, rfl, rfl, rfl, ?_⟩
      rw [ite_eq_right entry]
      exact parameters
    have updatedInvariant := invariant.parameters (cfg := cfg) located blockAt parameters untouched current
    obtain ⟨facts, checked, _⟩ := rederive_instructions_keep
      (valid.instructions located blockAt atStart) localFacts.1 (localFacts.2.1.trans returnTable)
      updatedInvariant (invariant.instructions located blockAt) scanned
    exact ⟨afterParams.trans facts, checked⟩

/-- The recorded outer sweep reaches the exact table returned by the
production invocation. -/
def RederiveHistory (p : ssa.SsaProgram) (fi : Usize) (before after : opt.facts.Facts) : Prop :=
  ∃ (f : ssa.SsaFunction) (cfg : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : RederiveIncoming) (out : TransferOutputs) (destinations : TransferDestinations) (cursor : Usize),
    p.functions.val[fi.val]? = some f ∧ opt.cfg.build f = ok cfg ∧
    opt.cfg.def_sites f = ok defs ∧ opt.rewrite.in_edges f = ok edges ∧
    cfg.rpo.val.length ≤ cursor.val ∧
    Relation.ReflTransGen (rederiveRowStep p fi f cfg defs edges)
      (before, alloc.vec.Vec.new witness.ValFact, alloc.vec.Vec.new ssa.ValId, 0#usize)
      (after, out, destinations, cursor)

/-- The real rederivation preserves concrete value facts through its exact
production scan. -/
theorem production_rederive_keep {realized : Nat → Nat → FullVal → Prop} {holds : opt.facts.Facts → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    (valid : RederiveTransfers realized p fi before)
    (initial : ValueFacts realized before.vals)
    (initialInvariant : holds before) (invariant : RederiveInvariant realized p fi holds)
    (run : opt.fold.rederive p fi before = ok after) :
    (ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted) ∧
    holds after ∧ RederiveHistory p fi before after := by
  unfold opt.fold.rederive at run
  rw [bind_eq_ok] at run
  obtain ⟨f, read, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨cfg, built, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨defs, computedDefs, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨edges, computedEdges, run⟩ := run
  unfold opt.fold.rederive_loop0 at run
  refine Extracted.loop_partial _ (fun state => FactsPreserved realized before state.1 ∧ holds state.1 ∧
    Relation.ReflTransGen (rederiveRowStep p fi f cfg defs edges)
      (before, alloc.vec.Vec.new witness.ValFact, alloc.vec.Vec.new ssa.ValId, 0#usize) state)
    (fun result => FactsPreserved realized before result ∧ holds result ∧ RederiveHistory p fi before result)
    ?_ _ ⟨⟨initial, rfl, rfl, rfl⟩, initialInvariant, .refl⟩ _ run
  rintro ⟨current, outputFacts, written, cursor⟩ ⟨preserved, currentInvariant, visited⟩
  constructor
  · intro result ended
    change opt.fold.rederive_loop0.body p.literals fi f cfg defs edges current outputFacts written cursor =
      ok (.done result) at ended
    simp only [opt.fold.rederive_loop0.body] at ended
    split at ended
    · simp only [lift, bind_ok, bind_eq_ok] at ended
      obtain ⟨row, _, block, _, ended⟩ := ended
      split at ended <;> simp [bind_eq_ok] at ended
    · rename_i finished
      change ¬ cursor.val < cfg.rpo.val.length at finished
      cases Result.ok_injective ended
      exact ⟨preserved, currentInvariant, f, cfg, defs, edges, outputFacts, written, cursor, vector_index.mp read,
        built, computedDefs, computedEdges, Nat.le_of_not_gt finished, visited⟩
  · rintro ⟨learned, outputs, updated, next⟩ step
    obtain ⟨facts, checked⟩ := rederive_row valid (vector_index.mp read) built computedDefs computedEdges
      visited preserved.1 preserved.2.1 currentInvariant invariant step
    exact ⟨preserved.trans facts, checked, visited.tail step⟩

theorem production_rederive_with_history {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    (valid : RederiveTransfers realized p fi before)
    (initial : ValueFacts realized before.vals)
    (run : opt.fold.rederive p fi before = ok after) :
    (ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted) ∧
    RederiveHistory p fi before after := by
  have invariant : RederiveInvariant realized p fi (fun _ => True) :=
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  obtain ⟨facts, _, history⟩ := production_rederive_keep valid initial trivial invariant run
  exact ⟨facts, history⟩

theorem production_rederive {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    (valid : RederiveTransfers realized p fi before)
    (initial : ValueFacts realized before.vals)
    (run : opt.fold.rederive p fi before = ok after) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted :=
  (production_rederive_with_history valid initial run).1

/-- Rederivation only writes the value facts, for any input table. -/
theorem production_rederive_tables {p : ssa.SsaProgram} {fi : Usize}
    {before after : opt.facts.Facts} (run : opt.fold.rederive p fi before = ok after) :
    after.rets = before.rets ∧ after.exec = before.exec ∧ after.accepted = before.accepted := by
  have valid : RederiveTransfers (fun _ _ _ => False) p fi before := by
    constructor
    · intro f row block start atFunction atRow rowVisit cursor instruction table out destinations
        columnVisit known returnTable atInstruction atFacts transferred defined
      exact fun _ _ impossible => False.elim impossible
    · intro f cfg defs edges row block atFunction built definitions computed nonentry atRow
        facts k param incoming known atEdges atParam
      exact ⟨fun _ _ => False, fun _ _ impossible => False.elim impossible,
        fun impossible => False.elim impossible⟩
  exact (production_rederive valid (fun _ _ impossible => False.elim impossible) run).2

end BeamcProofs.Opt.FullPassSound.Fold
