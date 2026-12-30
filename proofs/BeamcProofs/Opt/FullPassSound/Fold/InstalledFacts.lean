import BeamcProofs.Opt.FullPassSound.Fold.CheckedClosureEntry
import BeamcProofs.Opt.FullPassSound.Fold.CheckedFactHistory
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open FactsCheckProofs (Exec CallsOK retsOf getP)

/-- The roots of the production fact checker are exports, on-load
functions, and all declared closure targets. -/
inductive FactRoot (core : ssa.SsaProgram) : Nat → Prop where
  | exported {m n arity : U32} {id : ssa.FuncId} :
      (m, n, arity, id) ∈ core.exports.val → FactRoot core id.val
  | onLoad {id : ssa.FuncId} : id ∈ core.on_load.val → FactRoot core id.val
  | closure {source : ssa.SsaFunction} {body : ssa.SsaBlock}
      {dst : ssa.ValId} {id : ssa.FuncId} {captures : alloc.vec.Vec ssa.ValId} :
      source ∈ core.functions.val → body ∈ source.blocks.val →
      .MakeFun dst id captures ∈ body.instrs.val → FactRoot core id.val

/-- The production live-function walk follows only direct calls from
marked blocks. Address-taken roots are added before the walk. -/
inductive FactLive (core : ssa.SsaProgram) (facts : opt.facts.Facts) : Nat → Prop where
  | root {fi : Nat} : fi < core.functions.val.length → FactRoot core fi → FactLive core facts fi
  | direct {caller row : Nat} {f : ssa.SsaFunction} {block : ssa.SsaBlock}
      {callee : ssa.FuncId} {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} :
      FactLive core facts caller → core.functions.val[caller]? = some f →
      f.blocks.val[row]? = some block → Exec facts caller row →
      .CallDirect dsts callee args fail ∈ block.instrs.val →
      callee.val < core.functions.val.length → FactLive core facts callee.val
  | tail {caller row : Nat} {f : ssa.SsaFunction} {block : ssa.SsaBlock}
      {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId} :
      FactLive core facts caller → core.functions.val[caller]? = some f →
      f.blocks.val[row]? = some block → Exec facts caller row →
      block.term = .TailCallDirect callee args →
      callee.val < core.functions.val.length → FactLive core facts callee.val

/-- Static guarantees of the production check at its stable iteration.
Outgoing calls are checked for every live function, including rejected rows. -/
structure StableInstalledFacts (core : ssa.SsaProgram) (facts : opt.facts.Facts) : Prop where
  exports : ExportParameterClaims core facts
  closures : ClosureParameterClaims core facts
  valsFit : FactRowsWellFormed facts.vals
  retsFit : FactRowsWellFormed facts.rets
  rows : ∀ {fi : Nat} {f : ssa.SsaFunction}, core.functions.val[fi]? = some f →
    ∃ (table : alloc.vec.Vec witness.ValFact), facts.vals.val[fi]? = some table ∧ table.val.length = f.val_types.val.length
  downgraded : ∀ {fi : Nat} {f : ssa.SsaFunction} {table : alloc.vec.Vec witness.ValFact}, core.functions.val[fi]? = some f →
    facts.vals.val[fi]? = some table → InterfProofs.bmem facts.accepted fi = false →
    (∀ fact ∈ table.val, fact = .Any) ∧ (∀ fact ∈ retsOf facts fi, fact = .Any) ∧
    ∀ row < f.blocks.val.length, Exec facts fi row
  accepted : ∀ {fi : Usize} {f table}, FactLive core facts fi.val →
    core.functions.val[fi.val]? = some f → facts.vals.val[fi.val]? = some table →
    InterfProofs.bmem facts.accepted fi.val = true →
    ∃ defs, Nonempty (CheckedFactTable core facts fi f table defs)
  callsChecked : ∀ {fi : Usize} {f} {row : Nat} {block : ssa.SsaBlock},
    FactLive core facts fi.val → core.functions.val[fi.val]? = some f →
    f.blocks.val[row]? = some block → Exec facts fi.val row → CallsOK core fi.val block facts

/-- The per-function replay can supply the outgoing-call certificate. -/
theorem calls_of_check_function
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize} {f : ssa.SsaFunction}
    {row : Nat} {block : ssa.SsaBlock} {defs : Slice opt.cfg.DefSite} {before after : opt.facts.Marks}
    (checked : opt.facts.check_function core fi defs facts before = ok (false, after))
    (located : core.functions.val[fi.val]? = some f)
    (atRow : f.blocks.val[row]? = some block) (exec : Exec facts fi.val row) :
    CallsOK core fi.val block facts := by
  obtain ⟨actual, actualAt, covers⟩ := FactsCheckProofs.check_function_calls core fi defs facts before after checked
  cases Option.some.inj (actualAt.symm.trans located)
  have position := List.getElem?_eq_some_iff.mp atRow
  exact position.2 ▸ covers row position.1 exec

/-- Replay-based callers can still supply their original check equations. -/
theorem StableInstalledFacts.of_check_functions
    {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    (exports : ExportParameterClaims core facts)
    (closures : ClosureParameterClaims core facts)
    (valsFit : FactRowsWellFormed facts.vals)
    (retsFit : FactRowsWellFormed facts.rets)
    (rows : ∀ {fi : Nat} {f : ssa.SsaFunction}, core.functions.val[fi]? = some f →
      ∃ table : alloc.vec.Vec witness.ValFact,
        facts.vals.val[fi]? = some table ∧ table.val.length = f.val_types.val.length)
    (downgraded : ∀ {fi : Nat} {f : ssa.SsaFunction} {table : alloc.vec.Vec witness.ValFact},
      core.functions.val[fi]? = some f → facts.vals.val[fi]? = some table →
      InterfProofs.bmem facts.accepted fi = false →
      (∀ fact ∈ table.val, fact = .Any) ∧ (∀ fact ∈ retsOf facts fi, fact = .Any) ∧
      ∀ row < f.blocks.val.length, Exec facts fi row)
    (accepted : ∀ {fi : Usize} {f table}, FactLive core facts fi.val →
      core.functions.val[fi.val]? = some f → facts.vals.val[fi.val]? = some table →
      InterfProofs.bmem facts.accepted fi.val = true →
      ∃ defs, Nonempty (CheckedFactTable core facts fi f table defs))
    (checked : ∀ {fi : Usize} {f}, FactLive core facts fi.val →
      core.functions.val[fi.val]? = some f →
      ∃ defs before after, opt.cfg.def_sites f = ok defs ∧
        opt.facts.check_function core fi defs.deref facts before = ok (false, after)) :
    StableInstalledFacts core facts := by
  refine ⟨exports, closures, valsFit, retsFit, rows, downgraded, accepted, ?_⟩
  intro fi f row block live located atRow exec
  obtain ⟨_, _, _, _, replay⟩ := checked live located
  exact calls_of_check_function replay located atRow exec

/-- A skipped witness contributes only Any at every observed destination,
including missing slots, just as the production default lookup does. -/
theorem ScopedFacts.any {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {table : alloc.vec.Vec witness.ValFact}
    {regs : RegFile} (unrestricted : ∀ fact ∈ table.val, fact = .Any) :
    ScopedFacts code table.deref pc regs := by
  intro id _ _ _
  rw [FactsCheckProofs.deref_val, getP, List.getD_eq_getElem?_getD]
  cases found : table.val[id.val]? with
  | none => trivial
  | some fact =>
    rw [unrestricted fact (List.mem_of_getElem? found)]
    trivial

/-- The production checker validates outgoing calls even when it has
discarded the current function's own facts. -/
theorem StableInstalledFacts.calls_from
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize} {f : ssa.SsaFunction}
    {row : Nat} {block : ssa.SsaBlock} (installed : StableInstalledFacts core facts)
    (live : FactLive core facts fi.val) (located : core.functions.val[fi.val]? = some f)
    (atRow : f.blocks.val[row]? = some block) (exec : Exec facts fi.val row) :
    CallsOK core fi.val block facts :=
  installed.callsChecked live located atRow exec

end BeamcProofs.Opt.FullPassSound.Fold
