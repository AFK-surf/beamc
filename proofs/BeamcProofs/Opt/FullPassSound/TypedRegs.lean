import BeamcProofs.SsaSym.Typed
import BeamcProofs.Opt.FullPassSound.Fold.CheckedParameterWrite
import BeamcProofs.Opt.FullPassSound.Fold.CheckedSequential
import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit
/-!
# Register typing along a reference run

`SsaSym.RegsTyped f entry regs` holds when every slot an SSA value reads has the representation
of the value's type. This file shows it holds at every state of a reachable reference run of
`f`, the execution of its CoreToFullSsa-lowered code. The consumer is V2's `MachRel`, which
relates each typed register to its machine word.

**One step at a time.** `TypedActivation.move` carries the invariant across one transfer:
* **terminator edges** write block parameters from arguments of the same type (`EdgeTyped`,
  via `Fold.reference_parameter_input`);
* **side exits** write nothing;
* **sequential row steps** are the caller's obligation (`commits`). Each uses only the executed
  row: its `RowTyped` and the registers before the step.

**The pieces.**
* `typed_history` is the induction over `ReachableReferenceRun`.
* `regsTyped_initial`: the entry registers, given typed arguments of the right number.
* Row commits:
  * `RegsTyped.commit_primitive`, the generic lowered-primitive row;
  * `RegsTyped.commit_silent`, rows without destinations;
  * `RegsTyped.commit_const`, constants in both lanes.

**F0.** `typed_reachable_f0` assembles them for functions made of F0 rows (`F0Row`): constants,
plus rows without destinations. The lifted F0 output ends its blocks in `Return`, `Jump`,
`TailCallDirect`, `TailCallBif`, `TailCallApply` or `Unreachable`
(`LiftF0Rows.lift_function_f0_terms`); none writes a register of the current frame, and jump edges
are covered by `TypedActivation.move`.

**Later fragments.** F1 adds branches, type tests, tuple/cons and local calls. Local calls need
the invariant on every frame of the continuation stack.
-/

namespace BeamcProofs.SsaSym

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.FullPassSound.Fold (reference_parameter_input)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Opt.FullPassSound (RegisterEffect)
open BeamcProofs.SsaSym
open CoreToFullSsa (blockPc operand slot)
open Licm (SourcePoint)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- A register write keeps `RegsTyped` when every written slot that some SSA value reads gets a
value of that value's type. -/
theorem regsTyped_move {entry : List ssa.ValId} {before after : RegFile} {writes : List Nat}
    (typed : RegsTyped f entry before) (effect : RegisterEffect before after writes)
    (updated : ∀ (id : ssa.ValId) x, slot entry id ∈ writes →
      (operand entry id).read after = some x → TypedVal f id x) :
    RegsTyped f entry after := by
  intro id x read
  by_cases wrote : slot entry id ∈ writes
  · exact updated id x wrote read
  · change after (slot entry id) = some x at read
    rw [effect.unchanged _ wrote] at read
    exact typed id x read

/-- The source point of a running activation, with its typing invariant. -/
structure TypedActivation (code : ReferenceFunctionCode program f base) (state : State World) where
  point : SourcePoint f
  pc : point.pc base = state.frame.point.pc
  known : RegsTyped f code.entry.params.val state.frame.regs

/-- Related lists relate their entries at the same index. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {i : Nat} {a : α} {b : β},
      l₁[i]? = some a → l₂[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons r _, 0, _, _, h₁, h₂ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂; exact r
  | _, _, .cons _ rest, i + 1, _, _, h₁, h₂ => by
    simp only [List.getElem?_cons_succ] at h₁ h₂
    exact forall₂_getElem? rest h₁ h₂

/-- The arguments of an arm listed by `Dce.referenceArms` are typed by the terminator rule. -/
private theorem arm_edge_typed {sigs : Sigs} {t : ssa.SsaTerm} (typed : TermTyped sigs f t) {arm : U32}
    {row : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (listed : (arm, row, args) ∈ Dce.referenceArms t) : EdgeTyped f row args.val := by
  cases t <;> simp [Dce.referenceArms] at listed
  · obtain ⟨_, rfl, rfl⟩ := listed
    exact typed
  · rcases listed with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact typed.2.1
    · exact typed.2.2

/-- **One transfer.** Block parameters written by a terminator edge keep the typing; a side
exit writes nothing; a sequential instruction step is the caller's `commits`. -/
theorem TypedActivation.move {sigs : Sigs}
    {before after : State World} {writes : List Nat} {process : Process World}
    {args : List FullVal} {callers : List Continuation}
    (active : TypedActivation code before)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (wf : WfTyped sigs f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun code.cfg runtime program process args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (commits : ∀ {opcode : ssa.SsaInstr},
      active.point.block.instrs.val[active.point.column]? = some opcode →
      after.frame.point.pc = active.point.pc base + 1 →
      RegsTyped f code.entry.params.val after.frame.regs) :
    Nonempty (TypedActivation code after) := by
  have exactEdge : code.cfg.edge (active.point.pc base) after.frame.point.pc writes := by
    rw [active.pc]
    exact edge
  obtain ⟨next, nextPc, shape⟩ := Licm.ReferenceFunctionCode.source_transfer code active.point exactEdge
  refine ⟨⟨next, nextPc, ?_⟩⟩
  rcases shape with ⟨row, column, opcode, atOpcode, _⟩ |
      ⟨entry, emptyWrites, _, _, _, noParams⟩ | ⟨entry, terminal, normal, written⟩
  · have adjacent : after.frame.point.pc = active.point.pc base + 1 := by
      rw [← nextPc]
      simp only [SourcePoint.pc, row, column, Nat.add_assoc]
    exact commits atOpcode adjacent
  · refine regsTyped_move active.known transfer.registers.registers ?_
    intro id value wrote _
    simp [emptyWrites] at wrote
  · have sourceAddress : before.frame.point.pc =
        blockPc f base active.point.row.val + active.point.block.instrs.val.length := by
      rw [← active.pc, SourcePoint.pc, terminal]
    have targetAddress : after.frame.point.pc = blockPc f base next.row.val := by
      rw [← nextPc, SourcePoint.pc, entry, Nat.add_zero]
    refine regsTyped_move active.known transfer.registers.registers ?_
    intro id value stored observed
    have parameter : id ∈ next.block.params.val := by
      rw [written] at stored
      obtain ⟨other, member, found⟩ := List.mem_map.mp stored
      cases CoreToFullSsa.slot_injective code.entry.params.val found
      exact member
    obtain ⟨index, inside, found⟩ := List.mem_iff_getElem.mp parameter
    have indexFits := next.block.params.slice.property
    let k : Usize := UScalar.ofNatCore index (by scalar_tac)
    have kAt : k.val = index := UScalar.ofNatCore_val_eq ..
    have atParam : next.block.params.val[k.val]? = some id := by
      rw [kAt]; exact List.getElem?_eq_some_iff.mpr ⟨inside, found⟩
    obtain ⟨arm, arguments, input, listed, _, inputAt, read, scope, _⟩ :=
      reference_parameter_input (code := code) (origin := active.point) verified fits edgesFit
        history.functionRun.inModule sourceAddress next.atRow targetAddress normal transfer atParam
        observed
    obtain ⟨_, termOk⟩ := wf
    have edgeOk := arm_edge_typed ((termOk _ _ active.point.atRow).2) listed
    obtain ⟨blk, atBlk, pairs⟩ := edgeOk
    cases Option.some.inj (atBlk.symm.trans next.atRow)
    obtain ⟨t, ht, rep⟩ := active.known input value read
    obtain ⟨t', hin, hparam⟩ := forall₂_getElem? pairs inputAt atParam
    cases Option.some.inj (ht.symm.trans hin)
    exact ⟨t, hparam, rep⟩

/-- **The typing invariant along a reference run.** From typed entry registers, given that each
sequential instruction step keeps the typing (`commits`), every state the run reaches has
`TypedScope`. -/
theorem typed_history {sigs : Sigs}
    (verified : ssa.verify.verify_code f = ok 0#u8) (wf : WfTyped sigs f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (entry : RegsTyped f code.entry.params.val
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs)
    (commits : ∀ {before after : State World} {writes : List Nat}
      (active : TypedActivation code before),
      ReachableReferenceRun code.cfg runtime program process args callers before →
      ProgramReachable runtime program before →
      ReferenceTransfer runtime program before after writes →
      code.cfg.edge before.frame.point.pc after.frame.point.pc writes →
      ∀ {opcode : ssa.SsaInstr},
        active.point.block.instrs.val[active.point.column]? = some opcode →
        after.frame.point.pc = active.point.pc base + 1 →
        RegsTyped f code.entry.params.val after.frame.regs)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    Nonempty (TypedActivation code state) := by
  induction history with
  | entry =>
    have root : f.blocks.val[0]? = some code.entry := by
      simpa only [List.head?_eq_getElem?] using code.entryRead
    exact ⟨⟨⟨0#u32, code.entry, root, 0, Nat.zero_le _⟩, rfl, entry⟩⟩
  | take prior beforeReached transfer _ edge ih =>
    obtain ⟨active⟩ := ih
    exact active.move verified wf fits edgesFit prior.run edge transfer
      (fun found adjacent => commits active prior beforeReached transfer edge found adjacent)

/-! ## Row commits -/

/-- What `writeMany` leaves in a slot: the old value, or the value written at some index. -/
theorem writeMany_read : ∀ {slots : List Nat} {vals : List FullVal} {regs out : RegFile},
    regs.writeMany slots vals = some out →
      ∀ s x, out s = some x → regs s = some x ∨ ∃ i : Nat, slots[i]? = some s ∧ vals[i]? = some x
  | [], [], regs, out, h, s, x, hx => by
    simp only [RegFile.writeMany, Option.some.injEq] at h
    subst h
    exact .inl hx
  | d :: ds, v :: vs, regs, out, h, s, x, hx => by
    simp only [RegFile.writeMany] at h
    rcases writeMany_read h s x hx with old | ⟨i, hs, hv⟩
    · by_cases e : d = s
      · subst e
        right
        refine ⟨0, by simp, ?_⟩
        simp only [RegFile.write, ite_true] at old
        simpa using old
      · left
        simpa [RegFile.write, e] using old
    · right
      exact ⟨i + 1, by simpa using hs, by simpa using hv⟩
  | [], _ :: _, _, _, h, _, _, _ => by simp [RegFile.writeMany] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [RegFile.writeMany] at h

/-- A row with no destinations keeps the typing. -/
theorem RegsTyped.commit_silent {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {before after : State World} {writes : List Nat}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (empty : verifierDestinations opcode = [])
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  have cont := Fold.reference_sequential_writes code found current adjacent edge
  rw [empty] at cont
  subst cont
  exact regsTyped_move known transfer.registers.registers (fun _ _ wrote _ => by simp at wrote)

/-- The step from `before` runs the primitive row `body`, which commits exactly `writes`. It is
what a row commit needs of the code it runs in (`ReferenceFunctionCode.prim_site` for reference
code). -/
def PrimSite (program : Program) (before : State World) (body : PrimBlock) (writes : List Nat) : Prop :=
  (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) ∧
    writes = body.replacements

/-- In reference code, a sequential edge out of a primitive row is a `PrimSite`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.Gvn.ReferenceFunctionCode.prim_site
    (code : ReferenceFunctionCode program f base)
    {site : SourcePoint f} {opcode : ssa.SsaInstr} {before after : State World} {writes : List Nat}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    {body : PrimBlock}
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body)) :
    PrimSite program before body writes := by
  obtain ⟨actual, loaded, translated⟩ := code.instruction_at site.atRow found
  cases Option.some.inj (translated.symm.trans lowered)
  refine ⟨by rw [inModule, current]; exact loaded, ?_⟩
  rw [current, adjacent] at edge
  exact code.primitive_edge_commits site.atRow found loaded lowered edge

/-- A lowered primitive row keeps the typing when each result it can bind has the type of its
destination. -/
theorem RegsTyped.commit_primitive {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {site : SourcePoint f} {opcode : ssa.SsaInstr} {body : PrimBlock}
    {before after : State World}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some (.prim body))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : PrimSite program before body ((verifierDestinations opcode).map (slot entry)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot entry)))
    (known : RegsTyped f entry before.frame.regs)
    (outcomes : ∀ {args results : List FullVal} {process : Process World} {trace : Trace},
      body.args.mapM (Operand.read before.frame.regs) = some args →
      body.op.eval runtime before.currentModule before.process args = .values results process trace →
        ∀ {index : Nat} {id : ssa.ValId} {value : FullVal},
          (verifierDestinations opcode)[index]? = some id → results[index]? = some value →
          TypedVal f id value) :
    RegsTyped f entry after.frame.regs := by
  have atBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) :=
    edge.1
  obtain ⟨trace, handlers, localStep⟩ := transfer.primitive atBlock
  obtain ⟨takes, _, stack, _⟩ := scopedStep_next.mp localStep
  rw [FullSsa.step, atBlock] at takes
  obtain ⟨args, results, process, reads, evaluated, write⟩ :=
    Fold.sequential_primitive_bind found lowered adjacent handlers stack.symm takes
  rw [← edge.2] at write
  intro id x read
  rcases writeMany_read write _ x read with old | ⟨i, hs, hv⟩
  · exact known id x old
  · rw [List.getElem?_map] at hs
    obtain ⟨d, hd, hslot⟩ := Option.map_eq_some_iff.mp hs
    cases CoreToFullSsa.slot_injective entry hslot
    exact outcomes reads evaluated hd hv

/-- A constant row's lowering: one `move` of the constant its destination's type selects. -/
theorem const_lowering {sigs : Sigs} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {opcode : ssa.SsaInstr} {actual : Block} {dst : ssa.ValId}
    (row : RowTyped sigs f opcode)
    (kind : (∃ n, opcode = .ConstSmall dst n) ∨ (∃ a, opcode = .ConstAtom dst a) ∨
      opcode = .ConstNil dst)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some actual) :
    ∃ v, actual = .prim ⟨.move, [.constant v], [slot entry dst], none⟩ ∧ TypedVal f dst v := by
  rcases kind with ⟨n, rfl⟩ | ⟨a, rfl⟩ | rfl
  · obtain ⟨t, intLike, ty⟩ := row
    rcases intLike with rfl | rfl
    · rw [CoreToFullSsa.instr_term_small ty] at lowered
      exact ⟨_, (Option.some.inj lowered).symm, .Term, ty, trivial⟩
    · rw [CoreToFullSsa.instr_i64_small ty] at lowered
      exact ⟨_, (Option.some.inj lowered).symm, .I64, ty, trivial⟩
  · cases Option.some.inj lowered
    exact ⟨_, rfl, .Term, row, trivial⟩
  · cases Option.some.inj lowered
    exact ⟨_, rfl, .Term, row, trivial⟩

/-- **F0: constant rows** (`ConstSmall` in both lanes, `ConstAtom`, `ConstNil`) keep the typing. -/
theorem RegsTyped.commit_const {sigs : Sigs} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {body : PrimBlock} {dst : ssa.ValId} {before after : State World}
    (row : RowTyped sigs f opcode)
    (kind : (∃ n, opcode = .ConstSmall dst n) ∨ (∃ a, opcode = .ConstAtom dst a) ∨
      opcode = .ConstNil dst)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some (.prim body))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : PrimSite program before body ((verifierDestinations opcode).map (slot entry)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot entry)))
    (known : RegsTyped f entry before.frame.regs) :
    RegsTyped f entry after.frame.regs := by
  obtain ⟨v, shape, typed⟩ := const_lowering row kind lowered
  cases Block.prim.inj shape
  have dests : verifierDestinations opcode = [dst] := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl
  refine RegsTyped.commit_primitive found lowered adjacent edge transfer known ?_
  intro args results process trace reads evaluated index id value hd hv
  have argsEq : args = [v] := by simpa [Operand.read] using reads.symm
  subst argsEq
  have resultsEq : results = [v] := (PrimOutcome.values.inj evaluated).1.symm
  subst resultsEq
  rw [dests] at hd
  cases index with
  | zero =>
    cases Option.some.inj hd
    cases Option.some.inj hv
    exact typed
  | succ i => simp at hd

/-! ## The F0 fragment -/

/-- The rows of the F0 fragment: constants in both lanes, and rows without destinations
(`Line`, `RedsCheck`, `HeapCheck`, …). Terminators write no register of the current frame, and
edges are covered by `TypedActivation.move`. -/
def F0Row (ins : ssa.SsaInstr) : Prop :=
  (∃ dst n, ins = .ConstSmall dst n) ∨ (∃ dst a, ins = .ConstAtom dst a) ∨
    (∃ dst, ins = .ConstNil dst) ∨ verifierDestinations ins = []

/-- The entry registers are typed when the arguments have the parameter types and their number
is the entry block's parameter count. -/
theorem regsTyped_initial {sigs : Sigs} (wf : WfTyped sigs f) {point : Point}
    {process : Process World} {args : List FullVal}
    (count : args.length = code.entry.params.val.length)
    (argsTyped : List.Forall₂ ReprOf f.param_types.val args) :
    RegsTyped f code.entry.params.val (State.initial point process args).frame.regs := by
  intro id x read
  change args[slot code.entry.params.val id]? = some x at read
  obtain ⟨⟨blk, at0, params⟩, _⟩ := wf
  have entryAt : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  cases Option.some.inj (at0.symm.trans entryAt)
  unfold slot at read
  cases hidx : code.entry.params.val.idxOf? id with
  | none =>
    simp only [hidx] at read
    have := (List.getElem?_eq_some_iff.mp read).1
    omega
  | some i =>
    simp only [hidx] at read
    obtain ⟨inside, atI, _⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hp : code.entry.params.val[i]? = some id := List.getElem?_eq_some_iff.mpr ⟨inside, atI⟩
    have hlen := params.length_eq
    have hi' : i < f.param_types.val.length := by omega
    have ht : f.param_types.val[i]? = some f.param_types.val[i] := List.getElem?_eq_getElem hi'
    exact ⟨_, forall₂_getElem? params hp ht, forall₂_getElem? argsTyped ht read⟩

/-- **F0: register typing at every reachable state.** For a function whose rows are all F0
rows, with typed entry arguments, every state of a reachable reference run has `RegsTyped`. -/
theorem typed_reachable_f0 {sigs : Sigs}
    (verified : ssa.verify.verify_code f = ok 0#u8) (wf : WfTyped sigs f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (f0 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, F0Row ins)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (count : args.length = code.entry.params.val.length)
    (argsTyped : List.Forall₂ ReprOf f.param_types.val args)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    RegsTyped f code.entry.params.val state.frame.regs := by
  refine Nonempty.elim (typed_history (sigs := sigs) verified wf fits edgesFit
    (regsTyped_initial wf count argsTyped) ?_ history) (fun active => active.known)
  intro before after writes active prior _ transfer edge opcode found adjacent
  have current : before.frame.point.pc = active.point.pc base := active.pc.symm
  have rowOk : F0Row opcode :=
    f0 _ (List.mem_of_getElem? active.point.atRow) _ (List.mem_of_getElem? found)
  have typedRow : RowTyped sigs f opcode :=
    (wf.2 _ _ active.point.atRow).1 _ (List.mem_of_getElem? found)
  have cont := Fold.reference_sequential_writes code found current adjacent edge
  subst cont
  have inModule := prior.run.functionRun.inModule
  have constCase {dst : ssa.ValId}
      (kind : (∃ n, opcode = .ConstSmall dst n) ∨ (∃ a, opcode = .ConstAtom dst a) ∨
        opcode = .ConstNil dst) :
      RegsTyped f code.entry.params.val after.frame.regs := by
    obtain ⟨actual, _, lowered⟩ := code.instruction_at active.point.atRow found
    obtain ⟨v, shape, _⟩ := const_lowering typedRow kind lowered
    subst shape
    exact RegsTyped.commit_const typedRow kind found lowered adjacent
      (code.prim_site found current adjacent inModule edge lowered) transfer active.known
  rcases rowOk with ⟨dst, n, rfl⟩ | ⟨dst, a, rfl⟩ | ⟨dst, rfl⟩ | empty
  · exact constCase (.inl ⟨n, rfl⟩)
  · exact constCase (.inr (.inl ⟨a, rfl⟩))
  · exact constCase (.inr (.inr rfl))
  · exact RegsTyped.commit_silent found empty current adjacent edge transfer active.known

end BeamcProofs.SsaSym
