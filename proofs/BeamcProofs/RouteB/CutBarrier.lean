import BeamcProofs.RouteB.CutRow
import BeamcProofs.Opt.FullPassSound.Licm.Budget

/-!
# Cut engine: a paired primitive barrier

A barrier row of `g` and the `f` row it is paired with are the same operation (same shape,
edges erased) on operands of equal symbols. Lowered, both are primitive rows with the same
primitive (`lowered_prim_same`: the reference translation of a `Prim` row depends on the function
only through its destinations' representation, `resultRep_of_boxedFor`). Run from the same
process in the same module on equal operand values, they have the same outcome
(`barrier_prim`): both write the same values into their own destinations, or both fail with the
same exception (each then takes its own failure edge or raises), with the same trace and the same
new process. The results are what the validator's fresh symbols stand for.
-/

namespace BeamcProofs.RouteB.Cut

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type}

/-- The step of a primitive row once its outcome `o` is known (`none`: an operand is unset). -/
def primStep (runtime : Runtime World) (s : State World) (block : PrimBlock)
    (o : Option (PrimOutcome World)) : TracedStep (State World) :=
  match o with
  | none => .stuck
  | some .malformed => .stuck
  | some (.values defs process tr) =>
    let next := { s with process }
    match bindResults next.frame.regs block.replacements defs with
    | some params => .next tr (next.advance.withRegs params)
    | none => .stuck
  | some (.failed exception process tr) =>
    let next := { s with process }
    let transition := match block.failBlock with
      | some target => jump runtime next target
      | none => next.raise exception
    transition.prepend tr

theorem execPrim_eq (runtime : Runtime World) (s : State World) (block : PrimBlock) :
    execPrim runtime s block =
      primStep runtime s block ((block.args.mapM (Operand.read s.frame.regs)).map
        (block.op.eval runtime s.currentModule s.process)) := by
  unfold execPrim primStep
  cases block.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    simp only [Option.map_some]
    cases block.op.eval runtime s.currentModule s.process args <;> rfl

/-- **A paired primitive barrier.** Two primitive rows with the same primitive, run in the same
module from the same process on equal operand values, have one common outcome. -/
theorem barrier_prim (runtime : Runtime World) {sg sf : State World} {bg bf : PrimBlock}
    (op : bg.op = bf.op) (module : sg.currentModule = sf.currentModule)
    (process : sg.process = sf.process)
    (reads : bg.args.mapM (Operand.read sg.frame.regs) = bf.args.mapM (Operand.read sf.frame.regs)) :
    ∃ o : Option (PrimOutcome World),
      execPrim runtime sg bg = primStep runtime sg bg o ∧
        execPrim runtime sf bf = primStep runtime sf bf o := by
  refine ⟨(bf.args.mapM (Operand.read sf.frame.regs)).map
    (bf.op.eval runtime sf.currentModule sf.process), ?_, execPrim_eq runtime sf bf⟩
  rw [execPrim_eq, reads, op, module, process]

open BeamcProofs.Opt.Extracted.CoreToFullSsa (instr prim resultRep boxedFor resultRep_of_boxedFor
  operand slot Link) in
/-- A `Prim` row lowered to a primitive row: its primitive is the reference primitive of the
operation in the representation of its destinations, its operands and destinations the
operation's. -/
theorem lowered_prim {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {dsts : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {b : PrimBlock}
    (lowered : instr f base entry (.Prim dsts op args fail) link = some (.prim b)) :
    ∃ t, prim op = some t ∧ b.op = resultRep f dsts.val t ∧
      b.args = args.val.map (operand entry) ∧ b.replacements = dsts.val.map (slot entry) := by
  simp only [instr] at lowered
  split at lowered
  · split at lowered <;> simp at lowered
  · cases hp : prim op with
    | none => simp [hp] at lowered
    | some t =>
      simp only [hp] at lowered
      simp [Option.bind_eq_some_iff] at lowered
      obtain ⟨exit, -, hb⟩ := lowered
      subst hb
      exact ⟨t, rfl, rfl, rfl, rfl⟩

open BeamcProofs.Opt.Extracted.CoreToFullSsa (instr resultRep_of_boxedFor boxedFor Link) in
/-- **Paired `Prim` rows lower to the same primitive** when their destinations take the same
representation. -/
theorem lowered_prim_same {fg ff : ssa.SsaFunction} {baseG baseF : Nat}
    {entryG entryF : List ssa.ValId} {linkG linkF : Link}
    {dg df : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {ag af : alloc.vec.Vec ssa.ValId}
    {failG failF : Option ssa.BlockId} {bg bf : PrimBlock}
    (hg : instr fg baseG entryG (.Prim dg op ag failG) linkG = some (.prim bg))
    (hf : instr ff baseF entryF (.Prim df op af failF) linkF = some (.prim bf))
    (boxed : boxedFor fg dg.val = boxedFor ff df.val) :
    bg.op = bf.op := by
  obtain ⟨t, ht, hopg, -, -⟩ := lowered_prim hg
  obtain ⟨t', ht', hopf, -, -⟩ := lowered_prim hf
  rw [ht] at ht'
  cases ht'
  rw [hopg, hopf]
  -- `resultRep` reads the function only through `boxedFor`
  cases t <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep, boxed]

open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot) in
/-- **A barrier that succeeds** writes the common results into its own destinations, in order,
with the common trace and process; with the results bound to fresh symbols that denote them, the
side's invariant holds after it (`EnvInv.writeMany`). -/
theorem barrier_values (runtime : Runtime World) (s : State World) (b : PrimBlock)
    {entry : List ssa.ValId} {dsts : List ssa.ValId} {defs : List FullVal}
    {process : Process World} {tr : Trace}
    (repl : b.replacements = dsts.map (slot entry)) (len : dsts.length = defs.length) :
    primStep runtime s b (some (.values defs process tr)) =
      .next tr ({ s with process }.advance.withRegs
        (((dsts.map (slot entry)).zip defs).foldl (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2) s.frame.regs)) := by
  simp only [primStep, bindResults, repl, List.length_map, len, if_true]

/-- **A barrier that fails** takes, on each side, that side's own failure edge, or raises the
common exception in that side's frame, after the common trace and with the common process. -/
theorem barrier_failed (runtime : Runtime World) (s : State World) (b : PrimBlock)
    {exception : Exception} {process : Process World} {tr : Trace} :
    primStep runtime s b (some (.failed exception process tr)) =
      (match b.failBlock with
        | some target => jump runtime { s with process } target
        | none => ({ s with process } : State World).raise exception).prepend tr := rfl

open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess) in
open BeamcProofs.Opt.FullPassSound.Licm (outcomeBudget primitive_budget) in
/-- **A paired primitive barrier, processes equal up to the reduction budget.** The two sides
run different numbers of `RedsCheck` markers (stutters), so their processes agree only up to
`reds` (`SameProcess`). The primitive machine does not read the budget (`primitive_budget`):
the `f` side's outcome is the `g` side's with `f`'s own budget. -/
theorem barrier_prim_same (runtime : Runtime World) {sg sf : State World} {bg bf : PrimBlock}
    (op : bg.op = bf.op) (module : sg.currentModule = sf.currentModule)
    (process : SameProcess sg.process sf.process)
    (reads : bg.args.mapM (Operand.read sg.frame.regs) = bf.args.mapM (Operand.read sf.frame.regs)) :
    ∃ o : Option (PrimOutcome World),
      execPrim runtime sg bg = primStep runtime sg bg o ∧
        execPrim runtime sf bf = primStep runtime sf bf (o.map (outcomeBudget sf.process.reds)) := by
  have hf : sf.process = { sg.process with reds := sf.process.reds } := by
    have h := process
    simp only [SameProcess] at h
    cases hsg : sg.process; cases hsf : sf.process
    rw [hsg, hsf] at h
    simp only [Process.mk.injEq] at h ⊢
    obtain ⟨h1, -, h3, h4, h5⟩ := h
    exact ⟨h1.symm, rfl, h3.symm, h4.symm, h5.symm⟩
  refine ⟨(bg.args.mapM (Operand.read sg.frame.regs)).map
    (bg.op.eval runtime sg.currentModule sg.process), execPrim_eq runtime sg bg, ?_⟩
  rw [execPrim_eq, ← reads, ← op, ← module, Option.map_map]
  congr 1
  cases bg.args.mapM (Operand.read sg.frame.regs) with
  | none => rfl
  | some args =>
    simp only [Option.map_some, Function.comp]
    rw [hf, primitive_budget]

open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess) in
open BeamcProofs.Opt.Extracted.CoreToFullSsa (instr Link) in
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents) in
/-- **A marker row, sharpened** (`Line` / `RedsCheck` / `HeapCheck`): it steps to the next row
with the registers unchanged, a process equal up to the reduction budget, and a trace of
scheduler / GC events only (erased). -/
theorem marker_step (runtime : Runtime World) (code : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {row : Block}
    (marker : (∃ n, ins = .Line n) ∨ (∃ n, ins = .RedsCheck n) ∨ (∃ n, ins = .HeapCheck n))
    (lowered : instr f base entry ins link = some row)
    (placed : (code.blocks s.currentModule)[s.frame.point.pc]? = some row) :
    ∃ tr process, step runtime code s = .next tr { s.advance with process } ∧
      SameProcess process s.process ∧ eraseRuntimeEvents tr = [] := by
  have stepEq : step runtime code s = exec runtime code s row := by
    simp [step, placed]
  rw [stepEq]
  rcases marker with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · unfold instr at lowered
    dsimp only at lowered
    simp only [Option.some.injEq] at lowered
    subst lowered
    exact ⟨[], s.process, rfl, rfl, rfl⟩
  · unfold instr at lowered
    dsimp only at lowered
    simp only [Option.some.injEq] at lowered
    subst lowered
    refine ⟨(s.charge runtime n.val).1, (s.charge runtime n.val).2.process, ?_, ?_, ?_⟩
    · rcases s with ⟨f₀, st₀, pr₀⟩
      rfl
    · simp only [SameProcess, State.charge]
    · simp only [State.charge]
      unfold Spec.charge
      split <;> simp [Spec.yieldTrace, eraseRuntimeEvents]
  · unfold instr at lowered
    dsimp only at lowered
    simp only [Option.some.injEq] at lowered
    subst lowered
    exact ⟨[.evGcSafepoint n.val], s.process, rfl, rfl, by simp [eraseRuntimeEvents]⟩

end BeamcProofs.RouteB.Cut
