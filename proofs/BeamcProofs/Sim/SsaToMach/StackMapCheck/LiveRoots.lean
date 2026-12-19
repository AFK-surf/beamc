/-
Bridge between the liveness simulation (`LiveStep.lean`) and the GC roots (`GC.lean`).

`StateRel` compares, for the active frame stopped at instruction `k`, the registers live before
`k` (`ProgLive`), and for every suspended caller, the registers live after its call other than the
call's return slots (`contLive`). A collection at a safepoint keeps the values of the registers
live *across* the instruction of each frame (`LiveAcross`; its tagged part is `LiveRootFull`, the
roots `gc_preserves_full` is about):

* `active_live_cover`: a register the active frame is compared on is live across its instruction
  or holds one of the instruction's own operands (premise `P-OPND`);
* `cont_live_cover`: a register a caller is compared on is live across its call instruction;
* `reachable_caller_sites`: in a reachable state every saved caller sits one past a call
  instruction of a placed function and excludes exactly that call's result slots;
* `stateRel_of_rootsKept`: a state whose every frame keeps the registers live across its
  instruction (`AcrossSlot`), and whose active frame keeps its instruction's operands, is related
  to the original by `StateRel` — so `LiveStep.liveHop` runs it like the original.

* `stateRel_of_rootsKept_term`: the same at a terminator safepoint (`Raise`, `TailCallApply` /
  `TailCallFun` / `TailCallBif`, `lower_rt::term_safepoint_count`), where the frame's row has no
  roots and the terminator's operands are in `x_regs` (`term_live_cover`: there the frame is
  compared only on them, premise `P-OPND`).

Where collections happen (production, checked 2026-12-10). A collection walks the compiled frames
from `saved_pc` with `StackMap[pc]` (`beamrt::gc::walk_frames`), and stack-map rows exist only at
safepoints: `instr_safepoint_count_w` rows per instruction, `term_safepoint_count` rows per
terminator (the ones above). The paths into the collector:
* synchronous, `beamrt_gc_alloc` (`exports.rs:837` `gc_alloc_impl` → `gc::collect`), called from a
  `HeapCheck` instruction or an allocating runtime helper (instruction safepoints; `live_x = 0`,
  every live value in mapped frame slots or `Process::cs_regs`);
* at a suspension, `gc::collect_at_suspend`, which collects only when the stack is mapped
  (`mapped_stack`: a stack map at `saved_pc`) and the suspension is a reduction yield (the
  `RedsCheck` *instruction* `hoist_reds` puts first in a block), a suspended receive (`RecvWait`,
  an instruction; also the only idle-heap trigger) or a hibernating call whose arguments are in
  `x_regs`; otherwise it defers to the next safepoint;
* at a dynamic call (`beamrt_apply_mfa` and the terminator safepoints), with the arguments in
  `x_regs`.
At an unmapped pc the collector gives up or defers, so every frame a collection sees is stopped
at an instruction point (`InstrPoint`, `stateRel_of_rootsKept`) or, the active frame only, at a
terminator safepoint (`stateRel_of_rootsKept_term`).

Registers only: the heap is `gc_preserves_full`'s (both states here have the same process). The
proofs use the reachability invariants of the current `CoreToFullSsa` image (`reachable_quiet`);
see `L-LIVE-D1`.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep
import BeamcProofs.Sim.SsaToMach.GC

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Sim.SsaToMach.StackMapCheck (LiveAt LiveAcross newVals newBlocks ids)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.FullSsaShape
open BeamcProofs.Sim.SsaToMach (InstrPoint entryOf)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand blockPc ModuleFunctionAt)
open BeamcProofs.Opt.FullPassSound (ProgramReachable)
open BeamcProofs.Opt.FullPassSound.Gvn (NoReferenceHandlers controlCallMode)

variable {World : Type}

open Lean Elab in
local elab "machinePrivate%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- `FullMachine.returnCall` (private there). -/
private abbrev returnCallM {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

/-- Erasing every frame's dead registers keeps the relation, for a reachable state. -/
theorem StateRel.eraseAll_reachable {core : ssa.SsaProgram} {external : Exports}
    {code : FullSsa.Program} {runtime : Runtime World} {s : State World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (reached : ProgramReachable runtime code s) : StateRel core s (LiveStep.eraseAll core s) :=
  StateRel.eraseAll core s (reachable_quiet run reached)

theorem mem_of_ids {x : ssa.ValId} {vs : List ssa.ValId} (h : x.val ∈ ids vs) : x ∈ vs := by
  unfold ids at h
  simp only [List.mem_toFinset, List.mem_map] at h
  obtain ⟨y, hy, hyx⟩ := h
  have same : y = x := UScalar.eq_of_val_eq hyx
  subst same
  exact hy

theorem entryOf_eq {f : ssa.SsaFunction} {e : ssa.SsaBlock} (head : f.blocks.val.head? = some e) :
    entryOf f = e.params.val := by
  simp [entryOf, head]

section Cover

variable {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}

/-- A register the active frame is compared on, stopped at instruction `k`, holds a value live
across `k` or one of `k`'s own operands. -/
theorem active_live_cover (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {f : ssa.SsaFunction} {base b k : Nat} {blk e : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {uses : alloc.vec.Vec ssa.ValId}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (usesRun : lower_rt.instr_uses ins newVals = ok uses) {r : Nat}
    (h : ProgLive core ⟨f.mod_atom.val, blockPc f base b + k⟩ r) :
    ∃ x : ssa.ValId, r = slot e.params.val x ∧ (LiveAcross f b k x.val ∨ x ∈ uses.val) := by
  have hkL : k < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head hb (Nat.le_of_lt hkL) h
  refine ⟨x, rfl, ?_⟩
  generalize hv : x.val = v at lx
  cases lx with
  | use hb' hk' ur hm =>
    right
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [hk] at hk'
    cases Option.some.inj hk'
    rw [usesRun] at ur
    cases Result.ok_injective ur
    subst hv
    exact mem_of_ids hm
  | term hb' _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    exact absurd hkL (Nat.lt_irrefl _)
  | fall hb' hk' defsRun nd lnext =>
    left
    subst hv
    exact ⟨_, _, hb', hk', Or.inl ⟨_, defsRun, nd, lnext⟩⟩
  | side hb' hk' sideRun htb lt np =>
    left
    subst hv
    exact ⟨_, _, hb', hk', Or.inr ⟨_, _, sideRun, htb, lt, np⟩⟩
  | succ hb' _ _ _ _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    exact absurd hkL (Nat.lt_irrefl _)

/-- A register a saved caller is compared on holds a value live across its call. -/
theorem cont_live_cover (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {f : ssa.SsaFunction} {base b k : Nat} {blk e : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {defs : alloc.vec.Vec ssa.ValId}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (defsRun : lower_rt.instr_defs ins newVals = ok defs) {c : Continuation}
    (pt : c.frame.point = ⟨f.mod_atom.val, blockPc f base b + (k + 1)⟩)
    (excl : c.workerDsts.getD [c.dst] = defs.val.map (slot e.params.val)) {r : Nat}
    (h : contLive core c r) :
    ∃ x : ssa.ValId, r = slot e.params.val x ∧ LiveAcross f b k x.val := by
  have hkL : k < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨hl, hn⟩ := h
  rw [pt] at hl
  obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head hb (Nat.succ_le_of_lt hkL) hl
  have nd : x.val ∉ ids defs.val := not_mem_ids_of_slot (by rw [← excl]; exact hn)
  exact ⟨x, rfl, blk, ins, hb, hk, Or.inl ⟨defs, defsRun, nd, lx⟩⟩

end Cover

/-! ### Saved callers sit after call instructions -/

/-- `c` was saved by the call at instruction `k` of block `b` of a placed function: it resumes
one past the call and excludes exactly the call's result slots. -/
def CallerSite (core : ssa.SsaProgram) (c : Continuation) : Prop :=
  ∃ (f : ssa.SsaFunction) (base b k : Nat) (blk e : ssa.SsaBlock) (ins : ssa.SsaInstr)
    (defs : alloc.vec.Vec ssa.ValId),
    ModuleFunctionAt core f base ∧ f.blocks.val.head? = some e ∧ f.blocks.val[b]? = some blk ∧
    blk.instrs.val[k]? = some ins ∧ lower_rt.instr_defs ins newVals = ok defs ∧
    c.frame.point = ⟨f.mod_atom.val, blockPc f base b + (k + 1)⟩ ∧
    c.workerDsts.getD [c.dst] = defs.val.map (slot e.params.val)

/-- How a step changes the call stack: it drops a prefix, or (only for a kept call with mode
`mode`) pushes one caller resuming at the next row that excludes `mode.writes`. -/
def Grow (s : State World) (mode : CallMode) (t : State World) : Prop :=
  (∃ l, s.stack = l ++ t.stack) ∨
    (mode ≠ .tail ∧ ∃ c, t.stack = c :: s.stack ∧
      c.frame.point = ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ ∧
      c.workerDsts.getD [c.dst] = mode.writes)

def GrowResult (s : State World) (mode : CallMode) : TracedStep (State World) → Prop
  | .next _ t | .blocked _ t => Grow s mode t
  | _ => True

section Grow

variable {s : State World} {mode : CallMode}

theorem grow_same {t : State World} (h : t.stack = s.stack) : Grow s mode t :=
  Or.inl ⟨[], by rw [h]; rfl⟩

theorem GrowResult.prepend {r : TracedStep (State World)} (h : GrowResult s mode r) (trace : Trace) :
    GrowResult s mode (r.prepend trace) := by
  cases r <;> exact h

/-- Results computed from a state with the same point and stack. -/
theorem GrowResult.transfer {s' : State World} {r : TracedStep (State World)}
    (h : GrowResult s' mode r) (stack : s'.stack = s.stack) (point : s'.frame.point = s.frame.point) :
    GrowResult s mode r := by
  have tr : ∀ t, Grow s' mode t → Grow s mode t := by
    intro t h
    rcases h with ⟨l, hl⟩ | ⟨kept, c, hc, hp, hw⟩
    · exact Or.inl ⟨l, stack ▸ hl⟩
    · exact Or.inr ⟨kept, c, stack ▸ hc, point ▸ hp, hw⟩
  cases r with
  | next _ t => exact tr t h
  | blocked _ t => exact tr t h
  | done => trivial
  | stuck => trivial

theorem grow_raise (q : NoReferenceHandlers s) (e : Exception) : GrowResult s mode (s.raise e) := by
  rw [raise_done q]
  trivial

theorem grow_raise' (q : NoReferenceHandlers s) (p : Process World) (e : Exception) :
    GrowResult s mode ({ s with process := p }.raise e) := by
  rw [raise_done (s := { s with process := p }) q e]
  trivial

theorem grow_jump (runtime : Runtime World) (t : Nat) : GrowResult s mode (jump runtime s t) := by
  unfold jump
  split
  · rw [charge_eq]
    exact grow_same rfl
  · exact grow_same rfl

theorem grow_edge (runtime : Runtime World) (e : Edge) : GrowResult s mode (execEdge runtime s e) := by
  unfold execEdge
  split
  · trivial
  · exact (grow_jump (s := s.withRegs _) runtime _).transfer rfl rfl

theorem grow_return (values : List FullVal) :
    GrowResult s mode (FullMachine.returnValues s values) := by
  unfold FullMachine.returnValues
  split
  · split <;> trivial
  · rename_i caller rest hst
    split
    · exact Or.inl ⟨[caller], by rw [hst]; rfl⟩
    · trivial

theorem grow_enter (pt : FullMachine.Point) (args : List FullVal) :
    GrowResult s mode (enterCall s pt args mode) := by
  cases mode with
  | tail => exact grow_same rfl
  | keep d => exact Or.inr ⟨by simp, _, rfl, rfl, rfl⟩
  | keepMany ds => exact Or.inr ⟨by simp, _, rfl, rfl, rfl⟩

theorem grow_returnCall (value : FullVal) : GrowResult s mode (returnCallM s mode value) := by
  cases mode with
  | tail => exact grow_return [value]
  | keep d => exact grow_same rfl
  | keepMany ds =>
    match ds with
    | [] => trivial
    | [d] => exact grow_same rfl
    | _ :: _ :: _ => trivial

theorem grow_resolved (q : NoReferenceHandlers s) (runtime : Runtime World) (exports : Exports)
    (ma fa : Nat) (args : List FullVal) :
    GrowResult s mode (invokeResolved runtime exports s ma fa args mode) := by
  unfold invokeResolved
  split
  · exact grow_enter _ _
  · apply GrowResult.prepend
    split
    · exact (grow_returnCall (s := { s with process := _ }) _).transfer rfl rfl
    · exact grow_raise' q _ _
  · exact grow_raise q _

theorem grow_localFun {runtime : Runtime World} (q : NoReferenceHandlers s) (funs : FunEntries) (funVal : FullVal)
    (m index arity : Nat) (captures args : List FullVal) :
    GrowResult s mode (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact grow_raise q _
  · split
    · split
      · exact grow_enter _ _
      · exact grow_raise q _
    · exact grow_raise q _

/-- An external call, `erlang:apply/2,3` unwrapping included. -/
theorem grow_invoke (q : NoReferenceHandlers s) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (ma fa : Nat) (args : List FullVal) :
    GrowResult s mode (invokeExport runtime exports funs s ma fa args mode) := by
  unfold invokeExport
  split
  · cases unwrapApply runtime ma fa args with
    | call m f xs evs cost =>
      dsimp only
      rw [charge_eq]
      dsimp only
      exact (((grow_resolved (s := { s with process := { s.process with
        reds := (Spec.charge runtime.sliceReds s.process.reds cost).2 } }) q runtime exports m f xs).transfer
        rfl rfl).prepend _).prepend _
    | localFun funVal m index arity captures xs evs cost =>
      dsimp only
      rw [charge_eq]
      dsimp only
      exact (((grow_localFun (s := { s with process := { s.process with
        reds := (Spec.charge runtime.sliceReds s.process.reds cost).2 } }) q funs funVal m index arity
        captures xs).transfer rfl rfl).prepend _).prepend _
    | raise exc evs cost =>
      dsimp only
      rw [charge_eq]
      dsimp only
      exact ((grow_raise' q _ exc).prepend _).prepend _
  · exact grow_resolved q runtime exports ma fa args

theorem grow_callLocal (runtime : Runtime World) (pc : Nat) (args : List FullVal) :
    GrowResult s mode (FullMachine.callLocal runtime s pc args mode) := by
  unfold FullMachine.callLocal
  rw [charge_eq]
  refine GrowResult.prepend ?_ _
  exact GrowResult.transfer (grow_enter _ _) rfl rfl

theorem grow_callExt (q : NoReferenceHandlers s) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (ma fa : Nat) (args : List FullVal) :
    GrowResult s mode (FullMachine.callExt runtime exports funs s ma fa args mode) := by
  unfold FullMachine.callExt
  rw [charge_eq]
  refine GrowResult.prepend ?_ _
  exact ((grow_invoke (s := { s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } }) q runtime exports funs ma fa args).transfer rfl rfl)

theorem grow_apply (q : NoReferenceHandlers s) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (mv fv : FullVal) (args : List FullVal) :
    GrowResult s mode (FullMachine.apply runtime exports funs s mv fv args mode) := by
  unfold FullMachine.apply
  rw [charge_eq]
  dsimp only
  apply GrowResult.prepend
  split
  · exact (((grow_invoke (s := { s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } }) q runtime exports funs _ _ args).transfer rfl rfl)).prepend _
  · exact grow_raise' q _ _

theorem grow_callFun (q : NoReferenceHandlers s) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (fv : FullVal) (args : List FullVal) :
    GrowResult s mode (FullMachine.callFun runtime exports funs s fv args mode) := by
  unfold FullMachine.callFun
  rw [charge_eq]
  dsimp only
  apply GrowResult.prepend
  split
  · apply GrowResult.prepend
    split
    · split
      · exact grow_raise' q _ _
      · split
        · split
          · exact (grow_enter (s := { s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } }) _ _).transfer rfl rfl
          · exact grow_raise' q _ _
        · exact grow_raise' q _ _
    · split
      · exact (grow_invoke (s := { s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } }) q runtime exports funs _ _ args).transfer rfl rfl
      · exact grow_raise' q _ _
    · exact grow_raise' q _ _
  · exact grow_raise' q _ _

/-- Every control term: only a kept call (with its own mode) pushes. -/
theorem grow_term (q : NoReferenceHandlers s) (runtime : Runtime World) (p : FullSsa.Program)
    (t : Term) (hmode : ∀ m, controlCallMode t = some m → m = mode)
    (ref : BeamcProofs.Opt.FullPassSound.Gvn.ReferenceBlock (.control t)) :
    GrowResult s mode (execTerm runtime p s t) := by
  cases t
  case callDirect target args m =>
    cases hmode m rfl
    simp only [execTerm]
    split
    · exact grow_callLocal runtime target _
    · trivial
  case callWorker target params args m =>
    cases hmode m rfl
    simp only [execTerm]
    split
    · split
      · exact grow_callLocal runtime target _
      · trivial
    · trivial
  case callImport ma fa args m =>
    cases hmode m rfl
    simp only [execTerm]
    split
    · exact grow_callExt q runtime p.exports p.funs ma fa _
    · trivial
  case callClosure fo args m =>
    cases hmode m rfl
    simp only [execTerm]
    split
    · exact grow_callFun q runtime p.exports p.funs _ _
    · trivial
  case callApply mo fo args m =>
    cases hmode m rfl
    simp only [execTerm]
    split
    · exact grow_apply q runtime p.exports p.funs _ _ _
    · trivial
  case condBr c yes no =>
    simp only [execTerm]
    split
    · exact grow_edge runtime _
    · trivial
  case checkReductions cost =>
    simp only [execTerm]
    rw [charge_eq]
    exact grow_same rfl
  case ret o =>
    simp only [execTerm]
    split
    · exact grow_return _
    · trivial
  case retMany os =>
    simp only [execTerm]
    split
    · exact grow_return _
    · trivial
  all_goals exact absurd ref id

theorem grow_prim (q : NoReferenceHandlers s) (runtime : Runtime World) (pb : PrimBlock) :
    GrowResult s mode (execPrim runtime s pb) := by
  unfold execPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact grow_same rfl
      · trivial
    · apply GrowResult.prepend
      split
      · exact (grow_jump (s := { s with process := _ }) runtime _).transfer rfl rfl
      · exact grow_raise' q _ _

end Grow

theorem tail_mode_of {t : Term} (h : controlCallMode t = none ∨ controlCallMode t = some .tail) :
    ∀ m, controlCallMode t = some m → m = .tail := by
  intro m hm
  rcases h with h | h
  · rw [h] at hm
    cases hm
  · rw [h] at hm
    exact (Option.some.inj hm).symm

/-- **In a reachable state every saved caller sits after a call instruction** of a placed function
and excludes exactly that call's result slots. -/
theorem reachable_caller_sites {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    {runtime : Runtime World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) {s : State World}
    (reached : ProgramReachable runtime code s) : ∀ c ∈ s.stack, CallerSite core c := by
  -- One step keeps the saved callers, drops some, or pushes one from a call instruction.
  have stepped : ∀ (before : State World), ProgramReachable runtime code before →
      (∀ c ∈ before.stack, CallerSite core c) → ∀ (after : State World),
      (∃ trace, FullSsa.step runtime code before = .next trace after ∨
        FullSsa.step runtime code before = .blocked trace after) →
      ∀ c ∈ after.stack, CallerSite core c := by
    intro before reach sites after ⟨trace, taken⟩ c member
    have q := reachable_quiet run reach
    have kept (l : List Continuation) (hl : before.stack = l ++ after.stack) : CallerSite core c :=
      sites c (by rw [hl]; exact List.mem_append_right _ member)
    obtain ⟨blk, hread⟩ : ∃ blk, (code.blocks before.currentModule)[before.frame.point.pc]? = some blk := by
      cases h : (code.blocks before.currentModule)[before.frame.point.pc]? with
      | none => simp [FullSsa.step, h] at taken
      | some blk => exact ⟨blk, rfl⟩
    simp only [FullSsa.step, hread] at taken
    obtain ⟨f, base, rc, fMem, fMod, fAt, resolve, link, baseLe, compiled⟩ :=
      BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_pc_origin run hread
    have size : before.frame.point.pc - base < rc.compiled.size :=
      (Array.getElem?_eq_some_iff.mp compiled).1
    have inside : rc.cfg.contains before.frame.point.pc := by
      change base ≤ before.frame.point.pc ∧ before.frame.point.pc < base + rc.compiled.size
      omega
    obtain ⟨actual, read', loc⟩ := rc.instruction_location inside
    have same : actual = blk := by
      rw [fMod, hread] at read'
      exact (Option.some.inj read').symm
    subst actual
    have fMod' : f.mod_atom.val = before.frame.point.modAtom := fMod
    have fAt' : ModuleFunctionAt core f base := by
      show (f, base) ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core f.mod_atom.val
      rw [fMod]
      exact fAt
    have ref := BeamcProofs.Opt.FullPassSound.Gvn.reference_code_shape run hread
    -- The result's stack shape for a block with call mode `mode`.
    have finish : ∀ mode, GrowResult before mode (exec runtime code before blk) →
        (mode ≠ .tail → ∀ c', c'.frame.point = ⟨before.frame.point.modAtom, before.frame.point.pc + 1⟩ →
          c'.workerDsts.getD [c'.dst] = mode.writes → CallerSite core c') →
        CallerSite core c := by
      intro mode grow push
      have g : Grow before mode after := by
        rcases taken with h | h <;> (rw [h] at grow; exact grow)
      rcases g with ⟨l, hl⟩ | ⟨kept', c', hc, hp, hw⟩
      · exact kept l hl
      · rw [hc] at member
        rcases List.mem_cons.mp member with rfl | m
        · exact push kept' c hp hw
        · exact sites c m
    cases loc with
    | instruction row column block source _ hrow hcol hpc lowered =>
      cases blk with
      | ext body => exact absurd lowered BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_not_ext
      | prim pb =>
        exact finish .tail (grow_prim q runtime pb) (fun h => absurd rfl h)
      | control ct =>
        obtain ⟨insTot, _⟩ := total f fMem row block hrow
        obtain ⟨_, ⟨defs, defsRun⟩, _⟩ := insTot source (List.mem_of_getElem? hcol)
        have writesEq := instr_defs_faithful f base rc.entry.params.val rc.link source _ defs lowered defsRun
        have info := (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_control_info lowered).2
        have pushAt : ∀ mode, controlCallMode ct = some mode → mode ≠ .tail → CallerSite core c := by
          intro mode hmode _
          refine finish mode (grow_term q runtime code ct
            (fun m hm => Option.some.inj (hm.symm.trans hmode)) ref) ?_
          intro _ c' hp hw
          refine ⟨f, base, row, column, block, rc.entry, source, defs, fAt', rc.entryRead, hrow, hcol,
            defsRun, ?_, ?_⟩
          · rw [hp, ← fMod', hpc, Nat.add_assoc]
          · rw [hw, ← call_writes hmode]
            exact writesEq
        rcases info with ⟨cost, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · exact finish .tail (grow_term q runtime code _ (tail_mode_of (by simp [controlCallMode])) ref)
            (fun h => absurd rfl h)
        all_goals exact pushAt _ rfl (by simp)
    | terminator row block term hrow hpc lowered =>
      rw [resolve] at lowered
      rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.term_shape_of_some lowered with
        ⟨vs, rfl⟩ | ⟨v, rfl⟩ | ⟨cnd, y, n, rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      all_goals
        exact finish .tail (grow_term q runtime code _ (tail_mode_of (by simp [controlCallMode])) ref)
          (fun h => absurd rfl h)
  induction reached with
  | entry call process point _ _ => intro c m; simp [State.initial] at m
  | next prev taken ih => exact stepped _ prev ih _ ⟨_, Or.inl taken⟩
  | blocked prev taken ih => exact stepped _ prev ih _ ⟨_, Or.inr taken⟩

/-! ### A collection that keeps the registers live across each frame's instruction -/

/-- Register `r` holds a value live across the instruction a frame at `pt` is stopped in. -/
def AcrossSlot (core : ssa.SsaProgram) (pt : FullMachine.Point) (r : Nat) : Prop :=
  ∃ f base b k x, InstrPoint core pt f base b k ∧ LiveAcross f b k x.val ∧ r = slot (entryOf f) x

/-- Register `r` holds an operand of the instruction the active frame is stopped in
(premise `P-OPND`: these are not GC roots). -/
def OperandSlot (core : ssa.SsaProgram) (pt : FullMachine.Point) (r : Nat) : Prop :=
  ∃ f base b k blk ins uses x, InstrPoint core pt f base b k ∧ f.blocks.val[b]? = some blk ∧
    blk.instrs.val[k]? = some ins ∧ lower_rt.instr_uses ins newVals = ok uses ∧ x ∈ uses.val ∧
    r = slot (entryOf f) x

/-- Register `r` holds an operand of the terminator the active frame is stopped at (premise
`P-OPND`; a terminator safepoint passes its operands to the runtime in `x_regs`). -/
def TermOperandSlot (core : ssa.SsaProgram) (pt : FullMachine.Point) (r : Nat) : Prop :=
  ∃ f base b blk tuses x, ModuleFunctionAt core f base ∧ pt.modAtom = f.mod_atom.val ∧
    f.blocks.val[b]? = some blk ∧ pt.pc = blockPc f base b + blk.instrs.val.length ∧
    lower_rt.term_uses blk.term newVals = ok tuses ∧ x ∈ tuses.val ∧ r = slot (entryOf f) x

/-- `s'` is `s` after a collection that kept, in every frame, the registers live across the
frame's instruction (a suspended caller's instruction is its call, one before its return point,
as `GC.callPoint` has it), and the active instruction's own operands; everything else equal. -/
structure RootsKept (core : ssa.SsaProgram) (s s' : State World) : Prop where
  point : s.frame.point = s'.frame.point
  handlers : s.frame.handlers = s'.frame.handlers
  caught : s.frame.caught = s'.frame.caught
  process : s.process = s'.process
  regs : Agree (fun r => AcrossSlot core s.frame.point r ∨ OperandSlot core s.frame.point r ∨
    TermOperandSlot core s.frame.point r) s.frame.regs s'.frame.regs
  stack : List.Forall₂ (fun c c' => c.dst = c'.dst ∧ c.workerDsts = c'.workerDsts ∧
    c.callHandler = c'.callHandler ∧ c.frame.point = c'.frame.point ∧
    c.frame.handlers = c'.frame.handlers ∧ c.frame.caught = c'.frame.caught ∧
    Agree (AcrossSlot core { c.frame.point with pc := c.frame.point.pc - 1 }) c.frame.regs c'.frame.regs)
    s.stack s'.stack

theorem stack_rel_of_kept {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {l1 l2 : List Continuation}
    (hst : List.Forall₂ (fun c c' => c.dst = c'.dst ∧ c.workerDsts = c'.workerDsts ∧
      c.callHandler = c'.callHandler ∧ c.frame.point = c'.frame.point ∧
      c.frame.handlers = c'.frame.handlers ∧ c.frame.caught = c'.frame.caught ∧
      Agree (AcrossSlot core { c.frame.point with pc := c.frame.point.pc - 1 }) c.frame.regs c'.frame.regs)
      l1 l2)
    (q : ∀ c ∈ l1, c.frame.handlers = [] ∧ c.callHandler = none)
    (sites : ∀ c ∈ l1, CallerSite core c) : List.Forall₂ (ContRel core) l1 l2 := by
  induction hst with
  | nil => exact .nil
  | @cons c c' rest rest' hc _ ih =>
    obtain ⟨hd, hw, hh, hp, hhs, hcg, hregs⟩ := hc
    have qc := q c List.mem_cons_self
    refine .cons ⟨hd, hw, hh, hp, hhs, hcg, ?_, ?_, ?_⟩
      (ih (fun c m => q c (List.mem_cons_of_mem _ m)) (fun c m => sites c (List.mem_cons_of_mem _ m)))
    · intro r hr
      obtain ⟨g, gbase, gb, gk, gblk, ge, gins, gdefs, gAt, ghead, ghb, ghk, gdefsRun, gpt, gexcl⟩ :=
        sites c List.mem_cons_self
      obtain ⟨x, rfl, across⟩ := cont_live_cover run gAt ghead ghb ghk gdefsRun gpt gexcl hr
      apply hregs
      refine ⟨g, gbase, gb, gk, x, ⟨gAt, ?_, gblk, ghb, (List.getElem?_eq_some_iff.mp ghk).1, ?_⟩,
        across, ?_⟩
      · rw [gpt]
      · rw [gpt]
        simp only
        omega
      · rw [entryOf_eq ghead]
    · intro h m
      rw [qc.1] at m
      cases m
    · intro h e
      rw [qc.2] at e
      cases e

/-- At a terminator without in-function successors (return, tail call, raise: every terminator
with a safepoint), the active frame is compared only on the terminator's own operands. -/
theorem term_live_cover {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {f : ssa.SsaFunction} {base b : Nat} {blk e : ssa.SsaBlock}
    {tuses : alloc.vec.Vec ssa.ValId} {succs : alloc.vec.Vec ssa.BlockId}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk)
    (tusesRun : lower_rt.term_uses blk.term newVals = ok tuses)
    (succsRun : lower_rt.term_succs blk.term newBlocks = ok succs) (noSucc : succs.val = [])
    {r : Nat} (h : ProgLive core ⟨f.mod_atom.val, blockPc f base b + blk.instrs.val.length⟩ r) :
    ∃ x : ssa.ValId, r = slot e.params.val x ∧ x ∈ tuses.val := by
  obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head hb (Nat.le_refl _) h
  refine ⟨x, rfl, ?_⟩
  generalize hv : x.val = v at lx
  generalize hn : blk.instrs.val.length = n at lx
  cases lx with
  | use hb' hk' _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [← hn, List.getElem?_eq_none (Nat.le_refl _)] at hk'
    cases hk'
  | term hb' tr hm =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [tusesRun] at tr
    cases Result.ok_injective tr
    subst hv
    exact mem_of_ids hm
  | fall hb' hk' _ _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [← hn, List.getElem?_eq_none (Nat.le_refl _)] at hk'
    cases hk'
  | side hb' hk' _ _ _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [← hn, List.getElem?_eq_none (Nat.le_refl _)] at hk'
    cases hk'
  | succ hb' sr hs _ _ _ =>
    rw [hb] at hb'
    cases Option.some.inj hb'
    rw [succsRun] at sr
    cases Result.ok_injective sr
    rw [noSucc] at hs
    cases hs

/-- **A collection that keeps every frame's live-across registers keeps `StateRel`**, for a
reachable state stopped at an instruction. With `LiveStep.liveHop` the collected state then runs
like the original. -/
theorem stateRel_of_rootsKept {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    {runtime : Runtime World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) {s s' : State World}
    (reached : ProgramReachable runtime code s)
    {f : ssa.SsaFunction} {base b k : Nat} (at_ : InstrPoint core s.frame.point f base b k)
    (kept : RootsKept core s s') : StateRel core s s' := by
  have q := reachable_quiet run reached
  have sites := reachable_caller_sites run total reached
  obtain ⟨fAt, hm, blk, hb, hkL, hpc⟩ := at_
  have fMem := (BeamcProofs.Opt.FullPassSound.Gvn.layout_member (show (f, base) ∈
    BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core f.mod_atom.val from fAt)).1
  obtain ⟨e, head⟩ : ∃ e, f.blocks.val.head? = some e := by
    cases h : f.blocks.val.head? with
    | none =>
      have : f.blocks.val = [] := List.head?_eq_none_iff.mp h
      rw [this] at hb
      cases hb
    | some e => exact ⟨e, rfl⟩
  have hk : blk.instrs.val[k]? = some (blk.instrs.val[k]'hkL) := List.getElem?_eq_getElem hkL
  obtain ⟨insTot, _⟩ := total f fMem b blk hb
  obtain ⟨⟨uses, usesRun⟩, _, _⟩ := insTot _ (List.getElem_mem hkL)
  have here : s.frame.point = ⟨f.mod_atom.val, blockPc f base b + k⟩ := point_eq hm hpc
  have instrAt : InstrPoint core s.frame.point f base b k := ⟨fAt, hm, blk, hb, hkL, hpc⟩
  refine ⟨⟨kept.point, kept.handlers, kept.caught, kept.process, ?_, ?_⟩, ?_⟩
  · exact stack_rel_of_kept run kept.stack q.2 sites
  · -- Active frame.
    intro r hr
    rw [here] at hr
    obtain ⟨x, rfl, across | operand⟩ := active_live_cover run fAt head hb hk usesRun hr
    · exact kept.regs _ (Or.inl ⟨f, base, b, k, x, instrAt, across, by rw [entryOf_eq head]⟩)
    · exact kept.regs _ (Or.inr <| Or.inl ⟨f, base, b, k, blk, _, uses, x, instrAt, hb, hk, usesRun, operand,
        by rw [entryOf_eq head]⟩)
  · intro h m
    rw [q.1] at m
    cases m

/-- **The same at a terminator safepoint** (return, tail call or raise: no in-function successor).
The active frame need only keep the terminator's operands, which the runtime holds in `x_regs`
while it resolves the call or raise; the frame's own stack-map row has no roots there. -/
theorem stateRel_of_rootsKept_term {core : ssa.SsaProgram} {external : Exports}
    {code : FullSsa.Program} {runtime : Runtime World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) {s s' : State World}
    (reached : ProgramReachable runtime code s)
    {f : ssa.SsaFunction} {base b : Nat} {blk : ssa.SsaBlock} {succs : alloc.vec.Vec ssa.BlockId}
    (fAt : ModuleFunctionAt core f base) (hm : s.frame.point.modAtom = f.mod_atom.val)
    (hb : f.blocks.val[b]? = some blk) (hpc : s.frame.point.pc = blockPc f base b + blk.instrs.val.length)
    (succsRun : lower_rt.term_succs blk.term newBlocks = ok succs) (noSucc : succs.val = [])
    (kept : RootsKept core s s') : StateRel core s s' := by
  have q := reachable_quiet run reached
  have sites := reachable_caller_sites run total reached
  have fMem := (BeamcProofs.Opt.FullPassSound.Gvn.layout_member (show (f, base) ∈
    BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core f.mod_atom.val from fAt)).1
  obtain ⟨e, head⟩ : ∃ e, f.blocks.val.head? = some e := by
    cases h : f.blocks.val.head? with
    | none =>
      have : f.blocks.val = [] := List.head?_eq_none_iff.mp h
      rw [this] at hb
      cases hb
    | some e => exact ⟨e, rfl⟩
  obtain ⟨_, ⟨tuses, tusesRun⟩, _⟩ := total f fMem b blk hb
  have here : s.frame.point = ⟨f.mod_atom.val, blockPc f base b + blk.instrs.val.length⟩ :=
    point_eq hm hpc
  refine ⟨⟨kept.point, kept.handlers, kept.caught, kept.process, ?_, ?_⟩, ?_⟩
  · exact stack_rel_of_kept run kept.stack q.2 sites
  · intro r hr
    rw [here] at hr
    obtain ⟨x, rfl, operand⟩ := term_live_cover run fAt head hb tusesRun succsRun noSucc hr
    exact kept.regs _ (Or.inr <| Or.inr ⟨f, base, b, blk, tuses, x, fAt, hm, hb, hpc, tusesRun, operand,
      by rw [entryOf_eq head]⟩)
  · intro h m
    rw [q.1] at m
    cases m

/-- Two placed positions at the same code point are the same position. -/
theorem site_unique {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {f g : ssa.SsaFunction} {base bg b b' k k' : Nat} {blk blk' : ssa.SsaBlock}
    (fAt : ModuleFunctionAt core f base) (gAt : ModuleFunctionAt core g bg)
    (sameMod : f.mod_atom.val = g.mod_atom.val)
    (hb : f.blocks.val[b]? = some blk) (hb' : g.blocks.val[b']? = some blk')
    (hk : k ≤ blk.instrs.val.length) (hk' : k' ≤ blk'.instrs.val.length)
    (pcEq : blockPc f base b + k = blockPc g bg b' + k') :
    g = f ∧ bg = base ∧ b' = b ∧ k' = k := by
  have fAt' : (f, base) ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core f.mod_atom.val := fAt
  have gAt' : (g, bg) ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core f.mod_atom.val := by
    rw [sameMod]; exact gAt
  obtain ⟨hbL, hbE⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hbL', hbE'⟩ := List.getElem?_eq_some_iff.mp hb'
  have fEnd := BeamcProofs.Opt.FullPassSound.Gvn.blockPc_gap' f base (row := b)
    (row' := f.blocks.val.length) hbL (Nat.le_refl _)
  have gEnd := BeamcProofs.Opt.FullPassSound.Gvn.blockPc_gap' g bg (row := b')
    (row' := g.blocks.val.length) hbL' (Nat.le_refl _)
  rw [hbE] at fEnd
  rw [hbE'] at gEnd
  have fStart := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_eq_add_zero_local f base b
  have gStart := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_eq_add_zero_local g bg b'
  have same : g = f ∧ bg = base := by
    by_cases order : bg ≤ base
    · exact BeamcProofs.Opt.FullPassSound.Gvn.placeFunctions_owner gAt' fAt'
        (BeamcProofs.Opt.FullPassSound.Gvn.layout_nonempty run fAt') order (by omega)
    · obtain ⟨h1, h2⟩ := BeamcProofs.Opt.FullPassSound.Gvn.placeFunctions_owner fAt' gAt'
        (BeamcProofs.Opt.FullPassSound.Gvn.layout_nonempty run gAt') (by omega) (by omega)
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨hg, hbg⟩ := same
  subst g
  subst bg
  have hkk : k ≤ (f.blocks.val[b]'hbL).instrs.val.length := by rw [hbE]; exact hk
  have hkk' : k' ≤ (f.blocks.val[b']'hbL').instrs.val.length := by rw [hbE']; exact hk'
  obtain ⟨hrow, hcol⟩ := BeamcProofs.Opt.FullPassSound.Gvn.position_eq f base hbL hbL' hkk hkk' pcEq
  exact ⟨rfl, rfl, hrow.symm, hcol.symm⟩

/-- At an instruction point no register is a terminator operand slot: the terminator of a block
owns `blockPc + length` alone. So at an instruction point `RootsKept.regs` asks only for the
live-across registers and the instruction's operands (`RootsKept.ofInstr`). -/
theorem not_termOperandSlot {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {pt : FullMachine.Point} {f : ssa.SsaFunction} {base b k : Nat}
    (at_ : InstrPoint core pt f base b k) (r : Nat) : ¬ TermOperandSlot core pt r := by
  rintro ⟨g, bg, gb, gblk, _, _, gAt, gm, ghb, gpc, _, _, _⟩
  obtain ⟨fAt, fm, blk, hb, hkL, hpc⟩ := at_
  obtain ⟨rfl, rfl, rfl, hk⟩ := site_unique run fAt gAt (fm.symm.trans gm) hb ghb (Nat.le_of_lt hkL)
    (Nat.le_refl _) (hpc.symm.trans gpc)
  rw [hb] at ghb
  cases Option.some.inj ghb
  omega

/-- Build `RootsKept` at an instruction point from agreement on the live-across registers and
the instruction's operands only. -/
theorem RootsKept.ofInstr {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {s s' : State World} {f : ssa.SsaFunction} {base b k : Nat}
    (at_ : InstrPoint core s.frame.point f base b k)
    (point : s.frame.point = s'.frame.point) (handlers : s.frame.handlers = s'.frame.handlers)
    (caught : s.frame.caught = s'.frame.caught) (process : s.process = s'.process)
    (regs : Agree (fun r => AcrossSlot core s.frame.point r ∨ OperandSlot core s.frame.point r)
      s.frame.regs s'.frame.regs)
    (stack : List.Forall₂ (fun c c' => c.dst = c'.dst ∧ c.workerDsts = c'.workerDsts ∧
      c.callHandler = c'.callHandler ∧ c.frame.point = c'.frame.point ∧
      c.frame.handlers = c'.frame.handlers ∧ c.frame.caught = c'.frame.caught ∧
      Agree (AcrossSlot core { c.frame.point with pc := c.frame.point.pc - 1 }) c.frame.regs c'.frame.regs)
      s.stack s'.stack) :
    RootsKept core s s' :=
  ⟨point, handlers, caught, process, fun r hr => by
    rcases hr with h | h | h
    · exact regs r (Or.inl h)
    · exact regs r (Or.inr h)
    · exact absurd h (not_termOperandSlot run at_ r), stack⟩

end BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep
