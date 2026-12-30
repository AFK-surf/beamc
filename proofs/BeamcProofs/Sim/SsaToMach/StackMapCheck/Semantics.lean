/-
Grounding the checker's liveness in the SSA step semantics.

`LiveAt` / `LiveAcross` / `Undef` (`Live.lean`, `Defined.lean`) are stated with the extracted
`lower_rt` transfer functions `instr_uses` / `instr_defs` / `instr_side_exit` / `term_uses` /
`term_succs`. The production step semantics of CoreSSA is `FullSsa.step` on the image of
`CoreToFullSsa.program`. Proved here, for every instruction / terminator that `CoreToFullSsa`
translates:

* `instr_uses_faithful`: the translated block reads only `instr_uses` (or constants);
* `instr_defs_faithful`: it writes exactly the slots of `instr_defs`;
* `instr_side_exit_faithful`: its failure target is `instr_side_exit`, whose block has no
  parameters (so the `side` rules, which treat target parameters as killed / defined, are
  vacuous on translated code);
* `term_uses_faithful`: a terminator reads only `term_uses` (edge arguments included);
* `term_succs_faithful`: its in-function edges go to `term_succs` and write exactly the target's
  parameters; every other terminator leaves the function.

`ProgLive` (the registers live at a code point of the translated program) is defined here for
the liveness simulation and the GC bridge, which are not in this file.

`CoreToFullSsa` is partial (no `MakeCons`, `RecvPeek`, `RecvWait`, calls with an exception edge,
`Switch`, `Raise`); the lemmas say nothing about those.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Sound
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Sim.SsaToMach.StackMapCheck (LiveAt newVals newBlocks)

/- The projections below describe the blocks `CoreToFullSsa` emits. They are not total over
`FullSsa.Block`: they ignore the jump targets of `.branch`, `.installHandler`, `.recvWait` and
`.landingPad`, which `CoreToFullSsa` never emits. Extended rows (`.ext`, also never emitted) are
projected by `extReads` (a protected call reads its call's operands), `extWrites`, `failTarget`
(failure or handler exit), `extEdges` (select / wait edges with their parameter writes) and
`extExits` (every non-fall-through target, ⊆ `ExtBlock.targets`); extending the translation to
them must keep these exact. -/
namespace FullSsaShape

/-- Operands a control block reads (edge arguments included). -/
def termReads : Term → List Operand
  | .branch _ => []
  | .condBr c yes no => c :: (yes.arguments.map (·.2) ++ no.arguments.map (·.2))
  | .installHandler .. => []
  | .removeTry _ => []
  | .landingPad _ => []
  | .raiseTryClause o => [o]
  | .finishCatch _ => []
  | .throwException _ r s => [r, s]
  | .callDirect _ args _ => args
  | .reenterLocal _ args => args
  | .callWorker _ _ args _ => args
  | .callImport _ _ args _ => args
  | .callClosure f args _ => f :: args
  | .callApply m f args _ => m :: f :: args
  | .recvWait _ t => [t]
  | .recvWaitForever _ => []
  | .checkReductions _ => []
  | .ret o => [o]
  | .retMany os => os

/-- Slots a call writes when it returns. -/
def modeWrites : CallMode → List Nat
  | .keep d => [d]
  | .keepMany ds => ds
  | .tail => []

def termWrites : Term → List Nat
  | .callDirect _ _ m | .callWorker _ _ _ m | .callImport _ _ _ m | .callClosure _ _ m
  | .callApply _ _ _ m => modeWrites m
  | _ => []

/-- Control-flow edges inside the function (parameter writes are `Edge.arguments`). -/
def termEdges : Term → List Edge
  | .condBr _ yes no => [yes, no]
  | _ => []

/-- Operands an extended row reads. A protected call reads the operands of the call it wraps
(`ExtBlock.operands` lists none for it; compare `Layout.extOperands`). -/
def extReads : ExtBlock → List Operand
  | .caughtCall call _ => termReads call
  | b => b.operands

def reads : Block → List Operand
  | .prim b => b.args
  | .control t => termReads t
  | .ext b => extReads b

/-- Slots an extended row writes **on its success (fall-through) path only**. A `primitive`,
`caughtPrimitive` or `caughtCall` that leaves through its failure target or handler writes none of
these slots (`execExtPrimitive` binds results only on `.values`; `finishCaughtCall` writes the
call's return slots only when the call returns), so a liveness rule for that exit must not treat
them as killed: `LiveAt.side` keeps them (it removes only the target's parameters), and
`LiveStep.instr_step` re-establishes the relation at the failure target with the registers
unchanged. -/
def extWrites : ExtBlock → List Nat
  | .primitive _ _ writes _ | .landing _ writes | .caughtPrimitive _ _ writes _ => writes
  | .caughtCall call _ => termWrites call
  | .recvPeek message flag => [message, flag]
  | .nifStart _ _ _ _ writes _ => writes
  | .select .. | .recvWait .. | .recvWaitForever _ => []

def writes : Block → List Nat
  | .prim b => b.replacements
  | .control t => termWrites t
  | .ext b => extWrites b

/-- The failure or handler exit of a block (the side exit of `instr_side_exit`). Wait timeouts
and select / wait edges are not failure exits: they are in `extExits` / `extEdges`. -/
def failTarget : Block → Option Nat
  | .prim b => b.failBlock
  | .control _ => none
  | .ext (.primitive _ _ _ failure) => failure
  | .ext (.caughtPrimitive _ _ _ handler) | .ext (.caughtCall _ handler) => some handler.pc
  | .ext _ => none

/-- The in-function edges of an extended row that write target parameters (`Edge.arguments`):
select cases and fallback, a wait's resume edge. -/
def extEdges : ExtBlock → List Edge
  | .select _ _ cases fallback => fallback :: cases.map Prod.snd
  | .recvWait _ _ resume | .recvWaitForever resume => [resume]
  | _ => []

/-- Every control target of an extended row other than the next row: its failure or handler
exit, a wait's timeout, and the targets of `extEdges`. Together with the next row this is
`ExtBlock.targets`. -/
def extExits : ExtBlock → List Nat
  | .primitive _ _ _ failure => failure.toList
  | .caughtPrimitive _ _ _ handler | .caughtCall _ handler => [handler.pc]
  | .recvWait _ timedOut resume => [timedOut, resume.target]
  | b => (extEdges b).map (·.target)

theorem extExits_targets (pc : Nat) (b : ExtBlock) :
    ∀ t ∈ extExits b, t ∈ b.targets pc := by
  intro t mem
  cases b <;> simp_all [extExits, extEdges, ExtBlock.targets]

theorem targets_extExits (pc : Nat) (b : ExtBlock) :
    ∀ t ∈ b.targets pc, t = pc + 1 ∨ t ∈ extExits b := by
  intro t mem
  cases b <;> simp_all [extExits, extEdges, ExtBlock.targets] <;> omega

end FullSsaShape

open FullSsaShape
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand blockPc Link)

/-- An operand that reads SSA value `x` of `uses`, a constant, or the reserved stuck slot. -/
def ReadOf (entry : List ssa.ValId) (uses : List ssa.ValId) (o : Operand) : Prop :=
  (∃ x ∈ uses, o = operand entry x) ∨ (∃ c, o = .constant c) ∨ o = .param 0

/-- (1) A translated instruction reads only `instr_uses`. -/
def InstrUsesFaithful : Prop :=
  ∀ (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : Link)
    (ins : ssa.SsaInstr) (blk : Block) (uses : alloc.vec.Vec ssa.ValId),
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link = some blk →
    lower_rt.instr_uses ins newVals = ok uses →
    ∀ o ∈ reads blk, ReadOf entry uses.val o

/-- (2) A translated instruction writes exactly the slots of `instr_defs`. -/
def InstrDefsFaithful : Prop :=
  ∀ (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : Link)
    (ins : ssa.SsaInstr) (blk : Block) (defs : alloc.vec.Vec ssa.ValId),
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link = some blk →
    lower_rt.instr_defs ins newVals = ok defs →
    writes blk = defs.val.map (slot entry)

/-- (3) A translated instruction leaves the fall-through only to `instr_side_exit`, whose
target has no parameters (so the `side` rules of `LiveAt` / `Undef`, which treat the
target's parameters as killed / defined, are vacuous there). -/
def InstrSideExitFaithful : Prop :=
  ∀ (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : Link)
    (ins : ssa.SsaInstr) (blk : Block) (t : Option ssa.BlockId),
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link = some blk →
    lower_rt.instr_side_exit ins = ok t →
    failTarget blk = t.map (fun tb => blockPc f base tb.val) ∧
    ∀ tb, t = some tb → ∃ tblk, f.blocks.val[tb.val]? = some tblk ∧ tblk.params.val = []

/-- (4) A translated terminator reads only `term_uses` (edge arguments included). -/
def TermUsesFaithful : Prop :=
  ∀ (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : Link)
    (t : ssa.SsaTerm) (tt : Term) (uses : alloc.vec.Vec ssa.ValId),
    BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base entry localEntry t link = some tt →
    lower_rt.term_uses t newVals = ok uses →
    ∀ o ∈ termReads tt, ReadOf entry uses.val o

/-- (5) A translated terminator's in-function edges go to `term_succs` and write exactly the
target's parameters; it writes no return slot (call-like terminators are tail calls); every
other terminator leaves the function. -/
def TermSuccsFaithful : Prop :=
  ∀ (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : Link)
    (t : ssa.SsaTerm) (tt : Term) (succs : alloc.vec.Vec ssa.BlockId),
    BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base entry localEntry t link = some tt →
    lower_rt.term_succs t newBlocks = ok succs →
    (∀ e ∈ termEdges tt, ∃ s ∈ succs.val, ∃ sblk, f.blocks.val[s.val]? = some sblk ∧
      e.target = blockPc f base s.val ∧ e.arguments.map (·.1) = sblk.params.val.map (slot entry)) ∧
    (∀ target, tt ≠ .branch target) ∧ termWrites tt = [] ∧ (termEdges tt = [] → succs.val = [])

/-! ### Live registers of the translated program -/

/-- The registers live at a code point of the translated program: point `pc` of module `m` is
position `k` of block `b` of some placed function `f`, and the slot holds a value live there. -/
def ProgLive (p : ssa.SsaProgram) (pt : FullMachine.Point) (r : Nat) : Prop :=
  ∃ f base, BeamcProofs.Opt.Extracted.CoreToFullSsa.ModuleFunctionAt p f base ∧
    pt.modAtom = f.mod_atom.val ∧ ∃ entry, f.blocks.val.head?.map (·.params.val) = some entry ∧
    ∃ b blk k, f.blocks.val[b]? = some blk ∧ k ≤ blk.instrs.val.length ∧
      pt.pc = blockPc f base b + k ∧ ∃ x : ssa.ValId, LiveAt f b k x.val ∧ r = slot entry x

/-! ### Proofs -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa (instr Internal.continuation Internal.arith Internal.divide
  Internal.valueType)

theorem continuation_spec {f : ssa.SsaFunction} {base : Nat} {fail : Option ssa.BlockId}
    {exit : Option Nat} (h : Internal.continuation f base fail = some exit) :
    exit = fail.map (fun tb => blockPc f base tb.val) ∧
      ∀ tb, fail = some tb → ∃ tblk, f.blocks.val[tb.val]? = some tblk ∧ tblk.params.val = [] := by
  cases fail with
  | none =>
    simp only [Internal.continuation, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ e => by cases e⟩
  | some tb =>
    unfold Internal.continuation at h
    cases hb : f.blocks.val[tb.val]? with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb, Bind.bind, Option.bind] at h
      split at h
      · rename_i emp
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, fun tb' e => by cases e; exact ⟨blk, hb, List.isEmpty_iff.mp emp⟩⟩
      · cases h

private theorem none_exit {f : ssa.SsaFunction} {base : Nat} {blk : Block} (h : failTarget blk = none) :
    failTarget blk = (none : Option ssa.BlockId).map (fun tb => blockPc f base tb.val) ∧
      ∀ tb, (none : Option ssa.BlockId) = some tb →
        ∃ tblk, f.blocks.val[tb.val]? = some tblk ∧ tblk.params.val = [] :=
  ⟨h, fun _ e => by cases e⟩

theorem instr_side_exit_faithful : InstrSideExitFaithful := by
  intro f base entry link ins blk t htr hse
  cases ins with
  | UnboxI64 dst src fail =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Bind.bind, Option.bind] at htr
    cases hc : Internal.continuation f base (some fail) with
    | none => rw [hc] at htr; cases htr
    | some ot =>
      rw [hc] at htr
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact continuation_spec hc
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Internal.arith, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · rename_i ot hc
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact continuation_spec hc
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Internal.divide, Bind.bind, Option.bind] at htr
    split at htr
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact continuation_spec hc
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact continuation_spec hc
    · cases htr
  | Prim dsts op args fail =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr] at htr
    split at htr
    · split at htr
      · simp only [Option.some.injEq] at htr
        subst htr
        exact none_exit rfl
      · cases htr
    · simp only [Bind.bind, Option.bind] at htr
      cases hp : BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op with
      | none => rw [hp] at htr; cases htr
      | some tr =>
        rw [hp] at htr
        cases hc : Internal.continuation f base fail with
        | none => rw [hc] at htr; cases htr
        | some ot =>
          rw [hc] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact continuation_spec hc
  | CallDirect _ _ _ exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_side_exit, ok.injEq] at hse
      subst hse
      simp only [instr, Option.map_eq_some_iff] at htr
      obtain ⟨_, _, rfl⟩ := htr
      exact none_exit rfl
    | some _ => simp [instr] at htr
  | CallBif _ _ _ _ exc | CallApply _ _ _ _ exc | CallFun _ _ _ exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_side_exit, ok.injEq] at hse
      subst hse
      simp only [instr, Option.some.injEq] at htr
      subst htr
      exact none_exit rfl
    | some _ => simp [instr] at htr
  | RecvWait _ _ | MakeCons _ _ _ | RecvPeek _ _ => simp [instr] at htr
  | MakeFun dst id free =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : link.callee id with
    | none => rw [h1] at htr; cases htr
    | some p =>
      rcases p with ⟨callee, _⟩
      rw [h1] at htr; dsimp only at htr
      cases h2 : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) with
      | none => rw [h2] at htr; cases htr
      | some fe =>
        rw [h2] at htr; dsimp only at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact none_exit rfl
        · cases htr
  | ConstSmall _ _ =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · simp only [Option.pure_def, Option.some.injEq] at htr; subst htr; exact none_exit rfl
  | ConstLiteral dst id =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : Internal.valueType f dst with
    | none => rw [h1] at htr; cases htr
    | some vt =>
      cases vt with
      | Term =>
        rw [h1] at htr; dsimp only at htr
        cases h2 : link.literal id.val with
        | none => rw [h2] at htr; cases htr
        | some v =>
          rw [h2] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact none_exit rfl
      | _ => rw [h1] at htr; cases htr
  | ConstFloatBits dst _ =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr] at htr
    split at htr <;> first
      | (simp only [Option.some.injEq] at htr; subst htr; exact none_exit rfl)
      | cases htr
  | CmpEq _ _ _ | CmpLt _ _ _ =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr] at htr
    split at htr
    · simp only [Option.map_eq_some_iff] at htr
      obtain ⟨_, _, rfl⟩ := htr
      exact none_exit rfl
    · cases htr
  | ConstAtom _ _ | ConstNil _ | BoxI64 _ _ | MakeTuple _ _ _ | TupleGet _ _ _ | ConsHead _ _
  | ConsTail _ _ | Send _ _ _ _ | RecvRemove | HeapCheck _ | Line _ | RedsCheck _ =>
    simp only [lower_rt.instr_side_exit, ok.injEq] at hse
    subst hse
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact none_exit rfl

theorem push_all_val {sl : Slice ssa.ValId} {init out : alloc.vec.Vec ssa.ValId}
    (hrun : lower_rt.push_all init sl = ok out) : out.val = init.val ++ sl.val := by
  unfold lower_rt.push_all lower_rt.push_all_loop at hrun
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (o, k) => o.val ++ sl.val.drop k.val = init.val ++ sl.val)
    (fun o => o.val = init.val ++ sl.val) ?_ ?_ _ _ (by simp) hrun
  · rintro ⟨o, k⟩ ⟨o1, k1⟩ hinv hstep
    simp only [lower_rt.push_all_loop.body] at hstep
    split at hstep
    · obtain ⟨v, hv, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hpush, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hadd, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      obtain ⟨hkLt, hvEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
      change o1.val ++ sl.val.drop k1.val = _
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, BeamcProofs.Ssa.add1_ok _ _ hadd,
        List.append_assoc, List.singleton_append, hvEq, ← List.drop_eq_getElem_cons hkLt]
      exact hinv
    · cases Result.ok_injective hstep
  · rintro ⟨o, k⟩ fin hinv hstep
    simp only [lower_rt.push_all_loop.body] at hstep
    split at hstep
    · iterate 3
        obtain ⟨_, _, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
    · rename_i hge
      cases Result.ok_injective hstep
      change ¬ k.val < sl.val.length at hge
      simpa only [List.drop_of_length_le (Nat.le_of_not_lt hge), List.append_nil] using hinv

private theorem single_def {entry : List ssa.ValId} {dst : ssa.ValId} {defs : alloc.vec.Vec ssa.ValId}
    (hd : alloc.vec.Vec.push newVals dst = ok defs) : [slot entry dst] = defs.val.map (slot entry) := by
  rw [BeamcProofs.Ssa.push_ok _ _ _ hd]; rfl

private theorem many_def {entry : List ssa.ValId} {dsts defs : alloc.vec.Vec ssa.ValId}
    (hd : lower_rt.push_all newVals dsts.deref = ok defs) :
    dsts.val.map (slot entry) = defs.val.map (slot entry) := by
  rw [push_all_val hd]; simp [newVals, alloc.vec.Vec.new]

theorem instr_defs_faithful : InstrDefsFaithful := by
  intro f base entry link ins blk defs htr hd
  cases ins with
  | UnboxI64 dst src fail =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Bind.bind, Option.bind] at htr
    cases hc : Internal.continuation f base (some fail) with
    | none => rw [hc] at htr; cases htr
    | some ot =>
      rw [hc] at htr
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact single_def hd
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Internal.arith, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact single_def hd
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Internal.divide, Bind.bind, Option.bind] at htr
    split at htr
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact single_def hd
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact single_def hd
    · cases htr
  | Prim dsts op args fail =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr] at htr
    split at htr
    · split at htr
      · rename_i dst hdst
        simp only [Option.some.injEq] at htr
        subst htr
        rw [← many_def (entry := entry) hd, hdst]
        rfl
      · cases htr
    · simp only [Bind.bind, Option.bind] at htr
      cases hp : BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op with
      | none => rw [hp] at htr; cases htr
      | some tr =>
        rw [hp] at htr
        cases hc : Internal.continuation f base fail with
        | none => rw [hc] at htr; cases htr
        | some ot =>
          rw [hc] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact many_def hd
  | CallDirect dsts id args exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_defs] at hd
      simp only [instr, Option.map_eq_some_iff] at htr
      obtain ⟨tt, hdc, rfl⟩ := htr
      rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
        (Rel := fun _ _ _ _ => True) hdc hdc
        (fun _ fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl) with ⟨_, _, reps, e, _, _⟩ | ⟨_, _, e, _⟩
      · subst e
        cases reps <;> exact many_def hd
      · subst e
        exact many_def hd
    | some _ => simp [instr] at htr
  | CallBif _ _ _ _ exc | CallApply _ _ _ _ exc | CallFun _ _ _ exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_defs] at hd
      simp only [instr, Option.some.injEq] at htr
      subst htr
      exact single_def hd
    | some _ => simp [instr] at htr
  | RecvWait _ _ | MakeCons _ _ _ | RecvPeek _ _ => simp [instr] at htr
  | MakeFun dst id free =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : link.callee id with
    | none => rw [h1] at htr; cases htr
    | some p =>
      rcases p with ⟨callee, _⟩
      rw [h1] at htr; dsimp only at htr
      cases h2 : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) with
      | none => rw [h2] at htr; cases htr
      | some fe =>
        rw [h2] at htr; dsimp only at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact single_def hd
        · cases htr
  | ConstSmall _ _ =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · simp only [Option.pure_def, Option.some.injEq] at htr; subst htr; exact single_def hd
  | ConstLiteral dst id =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : Internal.valueType f dst with
    | none => rw [h1] at htr; cases htr
    | some vt =>
      cases vt with
      | Term =>
        rw [h1] at htr; dsimp only at htr
        cases h2 : link.literal id.val with
        | none => rw [h2] at htr; cases htr
        | some v =>
          rw [h2] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact single_def hd
      | _ => rw [h1] at htr; cases htr
  | ConstFloatBits dst _ =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr] at htr
    split at htr <;> first
      | (simp only [Option.some.injEq] at htr; subst htr; exact single_def hd)
      | cases htr
  | CmpEq _ _ _ | CmpLt _ _ _ =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr] at htr
    split at htr
    · simp only [Option.map_eq_some_iff] at htr
      obtain ⟨_, _, rfl⟩ := htr
      exact single_def hd
    · cases htr
  | ConstAtom _ _ | ConstNil _ | BoxI64 _ _ | MakeTuple _ _ _ | TupleGet _ _ _ | ConsHead _ _
  | ConsTail _ _ | Send _ _ _ _ =>
    simp only [lower_rt.instr_defs] at hd
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact single_def hd
  | RecvRemove | HeapCheck _ | Line _ | RedsCheck _ =>
    simp only [lower_rt.instr_defs, ok.injEq] at hd
    simp only [instr, Option.some.injEq] at htr
    subst htr hd
    rfl

private theorem rd {entry : List ssa.ValId} {uses : alloc.vec.Vec ssa.ValId} {xs : List ssa.ValId}
    (h : uses.val = xs) : ∀ o ∈ xs.map (operand entry), ReadOf entry uses.val o := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
  exact Or.inl ⟨x, h ▸ hx, rfl⟩

private theorem rc {entry : List ssa.ValId} {uses : List ssa.ValId} (c : FullVal) :
    ∀ o ∈ [Operand.constant c], ReadOf entry uses o := by
  intro o ho
  simp only [List.mem_singleton] at ho
  exact Or.inr (Or.inl ⟨c, ho⟩)

private theorem u1 {x : ssa.ValId} {u : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.push newVals x = ok u) : u.val = [x] := by
  rw [BeamcProofs.Ssa.push_ok _ _ _ h]; rfl

private theorem u2 {a b : ssa.ValId} {u : alloc.vec.Vec ssa.ValId}
    (h : (do let o ← alloc.vec.Vec.push newVals a; alloc.vec.Vec.push o b) = ok u) :
    u.val = [a, b] := by
  obtain ⟨o, h1, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.Ssa.push_ok _ _ _ h2, BeamcProofs.Ssa.push_ok _ _ _ h1]; rfl

private theorem uAllV {v : alloc.vec.Vec ssa.ValId} {u : alloc.vec.Vec ssa.ValId}
    (h : lower_rt.push_all newVals v.deref = ok u) : u.val = v.val := by
  rw [push_all_val h]; simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]

theorem instr_uses_faithful : InstrUsesFaithful := by
  intro f base entry link ins blk uses htr hu
  cases ins with
  | UnboxI64 dst src fail =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Bind.bind, Option.bind] at htr
    cases hc : Internal.continuation f base (some fail) with
    | none => rw [hc] at htr; cases htr
    | some ot =>
      rw [hc] at htr
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact rd (u1 hu)
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Internal.arith, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      exact rd (u2 hu)
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Internal.divide, Bind.bind, Option.bind] at htr
    split at htr
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact rd (u2 hu)
    · cases hc : Internal.continuation f base (some fail) with
      | none => rw [hc] at htr; cases htr
      | some ot =>
        rw [hc] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        exact rd (u2 hu)
    · cases htr
  | Prim dsts op args fail =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr] at htr
    split at htr
    · split at htr
      · simp only [Option.some.injEq] at htr
        subst htr
        exact rd (uAllV hu)
      · cases htr
    · simp only [Bind.bind, Option.bind] at htr
      cases hp : BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op with
      | none => rw [hp] at htr; cases htr
      | some tr =>
        rw [hp] at htr
        cases hc : Internal.continuation f base fail with
        | none => rw [hc] at htr; cases htr
        | some ot =>
          rw [hc] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact rd (uAllV hu)
  | CallDirect dsts id args exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_uses] at hu
      simp only [instr, Option.map_eq_some_iff] at htr
      obtain ⟨tt, hdc, rfl⟩ := htr
      rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
        (Rel := fun _ _ _ _ => True) hdc hdc
        (fun _ fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl) with ⟨_, _, reps, e, _, _⟩ | ⟨_, _, e, _⟩
      · subst e
        cases reps <;> exact rd (uAllV hu)
      · subst e
        exact rd (uAllV hu)
    | some _ => simp [instr] at htr
  | CallBif _ _ _ _ exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_uses] at hu
      simp only [instr, Option.some.injEq] at htr
      subst htr
      exact rd (uAllV hu)
    | some _ => simp [instr] at htr
  | CallApply dst m fn args exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_uses] at hu
      simp only [instr, Option.some.injEq] at htr
      subst htr
      obtain ⟨o1, h1, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
      obtain ⟨o2, h2, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
      refine rd (xs := m :: fn :: args.val) ?_
      rw [push_all_val hu, BeamcProofs.Ssa.push_ok _ _ _ h2, BeamcProofs.Ssa.push_ok _ _ _ h1]
      simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]
    | some _ => simp [instr] at htr
  | CallFun dst fn args exc =>
    cases exc with
    | none =>
      simp only [lower_rt.instr_uses] at hu
      simp only [instr, Option.some.injEq] at htr
      subst htr
      obtain ⟨o1, h1, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
      refine rd (xs := fn :: args.val) ?_
      rw [push_all_val hu, BeamcProofs.Ssa.push_ok _ _ _ h1]
      simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]
    | some _ => simp [instr] at htr
  | RecvWait _ _ | MakeCons _ _ _ | RecvPeek _ _ => simp [instr] at htr
  | MakeFun dst id free =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : link.callee id with
    | none => rw [h1] at htr; cases htr
    | some p =>
      rcases p with ⟨callee, _⟩
      rw [h1] at htr; dsimp only at htr
      cases h2 : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) with
      | none => rw [h2] at htr; cases htr
      | some fe =>
        rw [h2] at htr; dsimp only at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact rd (uAllV hu)
        · cases htr
  | ConstSmall _ _ =>
    simp only [instr, Bind.bind, Option.bind] at htr
    split at htr
    · cases htr
    · simp only [Option.pure_def, Option.some.injEq] at htr; subst htr; exact rc _
  | ConstLiteral dst id =>
    simp only [instr, Bind.bind, Option.bind] at htr
    cases h1 : Internal.valueType f dst with
    | none => rw [h1] at htr; cases htr
    | some vt =>
      cases vt with
      | Term =>
        rw [h1] at htr; dsimp only at htr
        cases h2 : link.literal id.val with
        | none => rw [h2] at htr; cases htr
        | some v =>
          rw [h2] at htr
          simp only [Option.pure_def, Option.some.injEq] at htr
          subst htr
          exact rc _
      | _ => rw [h1] at htr; cases htr
  | ConstFloatBits dst _ =>
    simp only [instr] at htr
    split at htr <;> first
      | (simp only [Option.some.injEq] at htr; subst htr; exact rc _)
      | cases htr
  | CmpEq _ _ _ | CmpLt _ _ _ =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr] at htr
    split at htr
    · simp only [Option.map_eq_some_iff] at htr
      obtain ⟨_, _, rfl⟩ := htr
      exact rd (u2 hu)
    · cases htr
  | ConstAtom _ _ | ConstNil _ | Line _ =>
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact rc _
  | BoxI64 _ _ | TupleGet _ _ _ | ConsHead _ _ | ConsTail _ _ =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact rd (u1 hu)
  | Send _ _ _ _ =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact rd (u2 hu)
  | MakeTuple _ _ _ =>
    simp only [lower_rt.instr_uses] at hu
    simp only [instr, Option.some.injEq] at htr
    subst htr
    exact rd (uAllV hu)
  | RecvRemove | HeapCheck _ | RedsCheck _ =>
    simp only [instr, Option.some.injEq] at htr
    subst htr
    intro o ho
    cases ho

theorem edge_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {t : ssa.BlockId}
    {args : List ssa.ValId} {e : Edge}
    (h : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry t args = some e) :
    e.target = blockPc f base t.val ∧
    (∃ blk, f.blocks.val[t.val]? = some blk ∧ e.arguments.map (·.1) = blk.params.val.map (slot entry)) ∧
    ∀ o ∈ e.arguments.map (·.2), ∃ a ∈ args, o = operand entry a := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at h
  cases hb : f.blocks.val[t.val]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Bind.bind, Option.bind] at h
    split at h
    · rename_i hlen
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ⟨blk, rfl, ?_⟩, ?_⟩
      · have z := List.map_fst_zip (l₁ := blk.params.val) (l₂ := args) (by omega)
        conv => rhs; rw [← z]
        simp only [List.map_map]
        rfl
      · intro o ho
        simp only [List.map_map, List.mem_map] at ho
        obtain ⟨pr, hm, rfl⟩ := ho
        exact ⟨pr.2, (List.of_mem_zip hm).2, rfl⟩
    · cases h

private theorem edge_reads {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {t : ssa.BlockId} {args uses : List ssa.ValId} {e : Edge}
    (h : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry t args = some e)
    (sub : ∀ x ∈ args, x ∈ uses) : ∀ o ∈ e.arguments.map (·.2), ReadOf entry uses o := by
  intro o ho
  obtain ⟨a, ha, rfl⟩ := (edge_spec h).2.2 o ho
  exact Or.inl ⟨a, sub a ha, rfl⟩

private theorem tail_call_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {callee : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {tt : Term}
    (htr : BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base entry localEntry
      (.TailCallDirect callee args) link = some tt) :
    (∃ pc, tt = .callDirect pc (args.val.map (operand entry)) .tail) ∨
    (∃ pc reps, tt = .callWorker pc reps (args.val.map (operand entry)) .tail) ∨
    (∃ m n, tt = .callImport m n (args.val.map (operand entry)) .tail) := by
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term] at htr
  split at htr
  · rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
      (Rel := fun _ _ _ _ => True) htr htr
      (fun _ fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
      (fun _ _ _ => rfl) with ⟨sp, _, reps, e, _, _⟩ | ⟨m, n, e, _⟩
    · cases reps with
      | none => exact Or.inl ⟨sp, e⟩
      | some r => exact Or.inr (Or.inl ⟨sp, r, e⟩)
    · exact Or.inr (Or.inr ⟨m, n, e⟩)
  · simp only [Option.map_eq_some_iff] at htr
    obtain ⟨pc, _, rfl⟩ := htr
    exact Or.inl ⟨pc, rfl⟩

theorem term_uses_faithful : TermUsesFaithful := by
  intro f base entry localEntry link t tt uses htr hu
  cases t with
  | Return vs =>
    simp only [lower_rt.term_uses] at hu
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    exact rd (uAllV hu)
  | Jump dst args =>
    simp only [lower_rt.term_uses] at hu
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Bind.bind, Option.bind] at htr
    cases he : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry dst args.val with
    | none => rw [he] at htr; cases htr
    | some e =>
      rw [he] at htr
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      have sub : ∀ x ∈ args.val, x ∈ uses.val := fun x hx => by rw [uAllV hu]; exact hx
      intro o ho
      simp only [termReads, List.mem_cons, List.mem_append] at ho
      rcases ho with rfl | ho | ho
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact edge_reads he sub o ho
      · exact edge_reads he sub o ho
  | Branch cond yes ys no ns =>
    simp only [lower_rt.term_uses] at hu
    obtain ⟨o1, h1, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, h2, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    have huv : uses.val = [cond] ++ ys.val ++ ns.val := by
      rw [push_all_val hu, push_all_val h2, BeamcProofs.Ssa.push_ok _ _ _ h1]
      simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Bind.bind, Option.bind] at htr
    cases hy : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry yes ys.val with
    | none => rw [hy] at htr; cases htr
    | some ey =>
      rw [hy] at htr
      cases hn : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry no ns.val with
      | none => rw [hn] at htr; cases htr
      | some en =>
        rw [hn] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        intro o ho
        simp only [termReads, List.mem_cons, List.mem_append] at ho
        rcases ho with rfl | ho | ho
        · exact Or.inl ⟨cond, by rw [huv]; simp, rfl⟩
        · exact edge_reads hy (fun x hx => by rw [huv]; simp [hx]) o ho
        · exact edge_reads hn (fun x hx => by rw [huv]; simp [hx]) o ho
  | TailCallDirect callee args =>
    simp only [lower_rt.term_uses] at hu
    rcases tail_call_shape htr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact rd (uAllV hu)
  | TailCallBif _ _ args =>
    simp only [lower_rt.term_uses] at hu
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    exact rd (uAllV hu)
  | TailCallFun fn args =>
    simp only [lower_rt.term_uses] at hu
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    obtain ⟨o1, h1, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    refine rd (xs := fn :: args.val) ?_
    rw [push_all_val hu, BeamcProofs.Ssa.push_ok _ _ _ h1]
    simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]
  | TailCallApply m fn args =>
    simp only [lower_rt.term_uses] at hu
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    obtain ⟨o1, h1, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, h2, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    refine rd (xs := m :: fn :: args.val) ?_
    rw [push_all_val hu, BeamcProofs.Ssa.push_ok _ _ _ h2, BeamcProofs.Ssa.push_ok _ _ _ h1]
    simp [newVals, alloc.vec.Vec.new, alloc.vec.Vec.deref]
  | Unreachable =>
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    intro o ho
    simp only [termReads, List.mem_singleton] at ho
    exact Or.inr (Or.inr ho)
  | Raise _ _ | Switch _ _ _ _ _ => simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.term] at htr

theorem term_succs_faithful : TermSuccsFaithful := by
  intro f base entry localEntry link t tt succs htr hs
  cases t with
  | Jump dst args =>
    simp only [lower_rt.term_succs] at hs
    have hsv : succs.val = [dst] := by rw [BeamcProofs.Ssa.push_ok _ _ _ hs]; rfl
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Bind.bind, Option.bind] at htr
    cases he : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry dst args.val with
    | none => rw [he] at htr; cases htr
    | some e =>
      rw [he] at htr
      simp only [Option.pure_def, Option.some.injEq] at htr
      subst htr
      obtain ⟨tgt, ⟨blk, hb, prm⟩, _⟩ := edge_spec he
      refine ⟨fun e' he' => ?_, fun _ h => Term.noConfusion h, rfl, fun h => (by simp [termEdges] at h)⟩
      simp only [termEdges, List.mem_cons, List.not_mem_nil, or_false, or_self] at he'
      subst he'
      exact ⟨dst, by rw [hsv]; simp, blk, hb, tgt, prm⟩
  | Branch cond yes ys no ns =>
    simp only [lower_rt.term_succs] at hs
    obtain ⟨o1, h1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
    have hsv : succs.val = [yes, no] := by
      rw [BeamcProofs.Ssa.push_ok _ _ _ hs, BeamcProofs.Ssa.push_ok _ _ _ h1]; rfl
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Bind.bind, Option.bind] at htr
    cases hy : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry yes ys.val with
    | none => rw [hy] at htr; cases htr
    | some ey =>
      rw [hy] at htr
      cases hn : BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry no ns.val with
      | none => rw [hn] at htr; cases htr
      | some en =>
        rw [hn] at htr
        simp only [Option.pure_def, Option.some.injEq] at htr
        subst htr
        obtain ⟨ty, ⟨by', hby, py⟩, _⟩ := edge_spec hy
        obtain ⟨tn, ⟨bn, hbn, pn⟩, _⟩ := edge_spec hn
        refine ⟨fun e' he' => ?_, fun _ h => Term.noConfusion h, rfl, fun h => (by simp [termEdges] at h)⟩
        simp only [termEdges, List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · exact ⟨yes, by rw [hsv]; simp, by', hby, ty, py⟩
        · exact ⟨no, by rw [hsv]; simp, bn, hbn, tn, pn⟩
  | Return _ =>
    simp only [lower_rt.term_succs, ok.injEq] at hs
    subst hs
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    exact ⟨fun _ h => (by simp [termEdges] at h), fun _ h => Term.noConfusion h, rfl, fun _ => rfl⟩
  | TailCallDirect callee args =>
    simp only [lower_rt.term_succs, ok.injEq] at hs
    subst hs
    rcases tail_call_shape htr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ h => (by simp [termEdges] at h), fun _ h => Term.noConfusion h, rfl, fun _ => rfl⟩
  | TailCallBif _ _ _ | TailCallFun _ _ | TailCallApply _ _ _ | Unreachable =>
    simp only [lower_rt.term_succs, ok.injEq] at hs
    subst hs
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at htr
    subst htr
    exact ⟨fun _ h => (by simp [termEdges] at h), fun _ h => Term.noConfusion h, rfl, fun _ => rfl⟩
  | Raise _ _ | Switch _ _ _ _ _ => simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.term] at htr

end BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
