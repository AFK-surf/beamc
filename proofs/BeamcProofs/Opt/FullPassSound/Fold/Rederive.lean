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

/-- Local semantic transfer premises are attached to actual rows of the
production program, CFG, definition table, and input-edge table. -/
structure RederiveTransfers (realized : Nat → Nat → FullVal → Prop)
    (p : ssa.SsaProgram) (fi : Usize) : Prop where
  instructions : ∀ {f : ssa.SsaFunction} {row : Usize} {block : ssa.SsaBlock},
    p.functions.val[fi.val]? = some f →
    f.blocks.val[row.val]? = some block →
    InstructionTransfer realized fi f p.literals block.instrs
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

private theorem rederive_row {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi r next : Usize}
    {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {before after : opt.facts.Facts}
    {out out' : TransferOutputs} {destinations destinations' : TransferDestinations}
    (valid : RederiveTransfers realized p fi) (located : p.functions.val[fi.val]? = some f)
    (built : opt.cfg.build f = ok cfg) (computedDefs : opt.cfg.def_sites f = ok defs)
    (computedEdges : opt.rewrite.in_edges f = ok edges)
    (sound : ValueFacts realized before.vals)
    (run : opt.fold.rederive_loop0.body p.literals fi f cfg defs edges before out destinations r =
      ok (.cont (after, out', destinations', next))) :
    FactsPreserved realized before after := by
  simp only [opt.fold.rederive_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨number, _, run⟩ := run
  simp only [lift, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨block, stored, run⟩ := run
  let index : Usize := UScalar.cast .Usize number
  have blockAt : f.blocks.val[index.val]? = some block := vector_index.mp stored
  have instructionTransfer : InstructionTransfer realized fi f p.literals block.instrs :=
    valid.instructions located blockAt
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
    exact rederive_instructions instructionTransfer sound scanned
  · have test : (index != 0#usize) = true := by simp [entry]
    change (if (index != 0#usize) = true then _ else _) = _ at run
    rw [test, ite_eq_left (rfl : true = true), bind_eq_ok] at run
    obtain ⟨⟨updated, code⟩, parameters, run⟩ := run
    have localFacts := rederive_parameters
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
    exact afterParams.trans (rederive_instructions instructionTransfer localFacts.1 scanned)

/-- The real one-pass rederivation keeps all facts valid provided the
local transfers have their concrete runtime interpretations. -/
theorem production_rederive {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    (valid : RederiveTransfers realized p fi)
    (initial : ValueFacts realized before.vals)
    (run : opt.fold.rederive p fi before = ok after) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted := by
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
  refine Extracted.loop_partial _ (fun state => FactsPreserved realized before state.1)
    (FactsPreserved realized before) ?_ _ ⟨initial, rfl, rfl, rfl⟩ _ run
  rintro ⟨current, outputFacts, written, cursor⟩ preserved
  constructor
  · intro result ended
    change opt.fold.rederive_loop0.body p.literals fi f cfg defs edges current outputFacts written cursor =
      ok (.done result) at ended
    simp only [opt.fold.rederive_loop0.body] at ended
    split at ended
    · simp only [lift, bind_ok, bind_eq_ok] at ended
      obtain ⟨row, _, block, _, ended⟩ := ended
      split at ended <;> simp [bind_eq_ok] at ended
    · cases Result.ok_injective ended
      exact preserved
  · rintro ⟨learned, outputs, updated, next⟩ step
    exact preserved.trans (rederive_row valid (vector_index.mp read) built computedDefs computedEdges
      preserved.1 step)

/-- Rederivation only writes the value facts, for any input table. -/
theorem production_rederive_tables {p : ssa.SsaProgram} {fi : Usize}
    {before after : opt.facts.Facts} (run : opt.fold.rederive p fi before = ok after) :
    after.rets = before.rets ∧ after.exec = before.exec ∧ after.accepted = before.accepted := by
  have valid : RederiveTransfers (fun _ _ _ => False) p fi := by
    constructor
    · intro f row block atFunction atRow facts index instruction table out destinations known atInstruction
        atFacts transferred defined
      exact fun _ _ impossible => False.elim impossible
    · intro f cfg defs edges row block atFunction built definitions computed nonentry atRow
        facts k param incoming known atEdges atParam
      exact ⟨fun _ _ => False, fun _ _ impossible => False.elim impossible,
        fun impossible => False.elim impossible⟩
  exact (production_rederive valid (fun _ _ impossible => False.elim impossible) run).2

end BeamcProofs.Opt.FullPassSound.Fold
