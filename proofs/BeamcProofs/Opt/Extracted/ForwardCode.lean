import BeamcProofs.Opt.Extracted.ForwardShape
import BeamcProofs.Opt.Extracted.MergeBlocksCode
/-
  The forwarded function in place.

  `f_F` is the substituted source `fs` with the chosen blocks' parameters and
  the arm arguments into them dropped. Rows and instructions stay in place, so
  `f → f_F` keeps every PC. Its lowered instructions are the lowered source
  instructions with operands resolved; its lowered terminators also filter
  the bindings of the dropped parameters.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open BeamcProofs.Ssa (bind_eq_ok edgeOf)
open MergeBlocksPreds
open MergeBlocksEntry

/-! ### Chosen blocks -/

/-- The facts of the forwarding scan that the in-place stage uses. -/
structure DropShape (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32) (drop : Nat → Bool) : Prop where
  counted : opt.rewrite.pred_counts f = ok preds
  single : SingleEntry f preds (fun c => drop c = true)
  arm : ∀ c, drop c = true → ∃ (o : Nat) (blkO : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId), o ≠ c ∧ f.blocks.val[o]? = some blkO ∧ ArmTo blkO.term c args

variable {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {drop : Nat → Bool}

/-- A chosen block is entered only by its arm: no other block names it, and
the arm's block has no side exit to it. -/
theorem DropShape.incoming (shape : DropShape f preds drop) {c : Nat} (inside : c < f.blocks.val.length)
    (gone : drop c = true) :
    c ≠ 0 ∧ ∃ (o : Nat) (blkO : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
      o ≠ c ∧ f.blocks.val[o]? = some blkO ∧ ArmTo blkO.term c args ∧
      (∀ x blk, f.blocks.val[x]? = some blk → x ≠ o → c ∉ blockTargets blk) ∧ c ∉ exitTargets blkO ∧
      (armTargets blkO.term).count c = 1 := by
  obtain ⟨nonEntry, hb, one⟩ := shape.single c gone inside
  obtain ⟨o, blkO, args, distinct, atO, arm⟩ := shape.arm c gone
  obtain ⟨others, noExit, once⟩ := single_incoming shape.counted hb one atO arm.member
  exact ⟨nonEntry, o, blkO, args, distinct, atO, arm, others, noExit, once⟩

/-- No side exit enters a chosen block. -/
theorem DropShape.exit_kept (shape : DropShape f preds drop) {x c : Nat} {blk : ssa.SsaBlock}
    (atX : f.blocks.val[x]? = some blk) (exit : c ∈ exitTargets blk) (inside : c < f.blocks.val.length) :
    drop c = false := by
  cases gone : drop c
  · rfl
  obtain ⟨_, o, blkO, _, _, atO, _, others, noExit, _⟩ := shape.incoming inside gone
  by_cases same : x = o
  · subst same
    cases Option.some.inj (atX.symm.trans atO)
    exact (noExit exit).elim
  · exact (others x blk atX same (List.mem_append_left _ exit)).elim

/-- The entry block is never chosen. -/
theorem DropShape.entry_kept (shape : DropShape f preds drop) (inside : 0 < f.blocks.val.length) :
    drop 0 = false := by
  cases gone : drop 0
  · rfl
  exact ((shape.single 0 gone inside).1 rfl).elim

/-- An arm names a chosen block only from that block's own predecessor, and
then the arm is the one recorded for it. -/
theorem DropShape.arm_owner (shape : DropShape f preds drop) {x c : Nat} {blk : ssa.SsaBlock}
    (atX : f.blocks.val[x]? = some blk) (arm : c ∈ armTargets blk.term) (inside : c < f.blocks.val.length)
    (gone : drop c = true) :
    x ≠ c ∧ (armTargets blk.term).count c = 1 := by
  obtain ⟨_, o, blkO, _, distinct, atO, _, others, _, once⟩ := shape.incoming inside gone
  by_cases same : x = o
  · subst same
    cases Option.some.inj (atX.symm.trans atO)
    exact ⟨distinct, once⟩
  · exact (others x blk atX same (List.mem_append_right _ arm)).elim

/-! ### The table is a scoped alias table -/

/-- A verified arm passes arguments of its parameters' value types. -/
theorem arm_types (accepted : ssa.verify.verify_code f = ok 0#u8)
    {o : Nat} {blk dst : ssa.SsaBlock} {c : Nat} {args : alloc.vec.Vec ssa.ValId}
    (atO : f.blocks.val[o]? = some blk) (arm : ArmTo blk.term c args)
    (atDst : f.blocks.val[c]? = some dst) {k : Nat} {p x : ssa.ValId}
    (param : dst.params.val[k]? = some p) (argAt : args.val[k]? = some x) :
    f.val_types.val[p.val]? = f.val_types.val[x.val]? := by
  obtain ⟨_, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f accepted
  have oInside := (List.getElem?_eq_some_iff.mp atO).1
  have termOk := (blocksOk o oInside).1
  rw [(List.getElem?_eq_some_iff.mp atO).2] at termOk
  have edge : ∃ t : ssa.BlockId, t.val = c ∧ BeamcProofs.Ssa.EdgeOK f t args.val := by
    generalize blk.term = term at arm termOk
    cases arm with
    | jump => exact ⟨_, rfl, termOk⟩
    | yes => exact ⟨_, rfl, termOk.2.1⟩
    | no => exact ⟨_, rfl, termOk.2.2⟩
  obtain ⟨t, named, dstInside, lengths, types⟩ := edge
  subst named
  have dstEq : f.blocks.val[t.val] = dst := Option.some.inj
    ((List.getElem?_eq_getElem dstInside).symm.trans atDst)
  obtain ⟨kParam, rfl⟩ := List.getElem?_eq_some_iff.mp param
  obtain ⟨kArg, rfl⟩ := List.getElem?_eq_some_iff.mp argAt
  obtain ⟨argSlot, paramSlot, same⟩ := types k kArg (by rw [dstEq]; exact kParam)
  simp only [dstEq] at paramSlot same
  rw [List.getElem?_eq_getElem paramSlot, List.getElem?_eq_getElem argSlot]
  exact congrArg some same.symm

/-- Verification fixes the arity of every arm. -/
theorem arm_arity (accepted : ssa.verify.verify_code f = ok 0#u8) : ArmArity f := by
  intro o blkO c blkC args atO arm atC
  obtain ⟨_, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f accepted
  have oInside := (List.getElem?_eq_some_iff.mp atO).1
  have termOk := (blocksOk o oInside).1
  rw [(List.getElem?_eq_some_iff.mp atO).2] at termOk
  have edge : ∃ t : ssa.BlockId, t.val = c ∧ BeamcProofs.Ssa.EdgeOK f t args.val := by
    generalize blkO.term = term at arm termOk
    cases arm with
    | jump => exact ⟨_, rfl, termOk⟩
    | yes => exact ⟨_, rfl, termOk.2.1⟩
    | no => exact ⟨_, rfl, termOk.2.2⟩
  obtain ⟨t, named, inside, lengths, _⟩ := edge
  subst named
  rw [← lengths]
  exact congrArg (fun b : ssa.SsaBlock => b.params.val.length)
    (Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atC)).symm

/-- **Forwarding table.** Every entry of a forwarding table of a verified
function is a GVN reference alias with the same value type. -/
theorem forward_scoped_aliases {World : Type} {program : Program} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (shape : DropShape f preds drop) {table : alloc.vec.Vec ssa.ValId}
    (bindings : ArmTable f (fun c => drop c = true) table) (runtime : Runtime World) :
    ScopedAliases code runtime table.deref := by
  intro v w found
  simp only [alloc.vec.Vec.deref, Slice.from_val] at found
  by_cases same : w = v
  · subst same
    exact ⟨rfl, ReferenceValueAlias.refl w⟩
  obtain ⟨b, o, k, blkO, blkB, args, gone, inside, distinct, atO, arm, atB, param, argAt⟩ :=
    bindings.moved v w found same
  obtain ⟨nonEntry, hb, one⟩ := shape.single b gone inside
  exact ⟨arm_types accepted atO arm atB param argAt,
    arm_value_alias code accepted fits edgesFit shape.counted hb one nonEntry atO arm atB distinct
      param argAt runtime⟩


/-! ### The in-place function -/

theorem dropRows_length (drop : Nat → Bool) (blocks : alloc.vec.Vec ssa.SsaBlock) :
    (dropRows drop blocks).val.length = blocks.val.length := by
  simp [dropRows]

theorem dropRows_at (drop : Nat → Bool) (blocks : alloc.vec.Vec ssa.SsaBlock) (c : Nat) :
    (dropRows drop blocks).val[c]? = (blocks.val[c]?).map (dropRow drop c) := by
  simp [dropRows, List.getElem?_mapIdx]

/-- The in-place forwarded function. -/
def forwardFunction (drop : Nat → Bool) (fs : ssa.SsaFunction) : ssa.SsaFunction :=
  { fs with blocks := dropRows drop fs.blocks }

theorem keepRows_all (blocks : List ssa.SsaBlock) (offset : Nat) :
    RowCompaction.keepRows (fun _ _ => true) blocks offset = true := by
  induction blocks generalizing offset with
  | nil => rfl
  | cons block rest ih =>
    simp only [RowCompaction.keepRows]
    split
    · rfl
    · split
      · rfl
      · exact ih _

/-- A row-preserving edit that keeps every instruction keeps every PC. -/
theorem FunctionEdit.pcLayout_all {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) (keepAll : edit.keep = fun _ _ => true) (modAtom pc : Nat) :
    edit.pcLayout modAtom pc = pc := by
  unfold FunctionEdit.pcLayout
  apply RowCompaction.position_all_retained
  intro index _
  unfold FunctionEdit.keepPc
  split
  · rw [keepAll]; exact keepRows_all _ _
  · rfl

/-- The function edit `f → f_A`, in place. -/
def forwardEdit {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction}
    {drop : Nat → Bool} {aliases : Slice ssa.ValId}
    (sourceAt : input.functions.val[fi.val]? = some f) (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : FullPassSound.Gvn.RewrittenBlocks aliases f.blocks fs.blocks) :
    FunctionEdit input { input with functions := input.functions.set fi (forwardFunction drop fs) } fi where
  original := f
  updated := forwardFunction drop fs
  sourceAt := sourceAt
  output := rfl
  header := by
    rw [sameHeader]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  keep := fun _ _ => true
  block_count := by
    change (dropRows drop fs.blocks).val.length = _
    rw [dropRows_length, rewritten.1]
  row_width := by
    intro row block found
    obtain ⟨out, outAt, same⟩ := rewritten.2 row block found
    refine ⟨dropRow drop row out, ?_, ?_⟩
    · change (dropRows drop fs.blocks).val[row]? = _
      rw [dropRows_at, outAt, Option.map_some]
    · rw [RowCompaction.position_all_retained _ _ (fun _ _ => rfl)]
      exact same.code.1

section Absorbed

variable {f fs : ssa.SsaFunction} {drop : Nat → Bool} {resolved : Slice ssa.ValId}

theorem forward_row (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat} {blk : ssa.SsaBlock}
    (atC : f.blocks.val[c]? = some blk) :
    ∃ out, fs.blocks.val[c]? = some out ∧ RewrittenBlock resolved blk out ∧
      (forwardFunction drop fs).blocks.val[c]? = some (dropRow drop c out) := by
  obtain ⟨out, outAt, same⟩ := rewritten.2 c blk atC
  refine ⟨out, outAt, same, ?_⟩
  change (dropRows drop fs.blocks).val[c]? = _
  rw [dropRows_at, outAt, Option.map_some]

theorem forward_row_none (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat}
    (atC : f.blocks.val[c]? = none) : (forwardFunction drop fs).blocks.val[c]? = none := by
  change (dropRows drop fs.blocks).val[c]? = _
  rw [dropRows_at]
  have outside := List.getElem?_eq_none_iff.mp atC
  rw [List.getElem?_eq_none_iff.mpr (rewritten.1 ▸ outside), Option.map_none]

theorem forward_widths (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    (forwardFunction drop fs).blocks.val.map (·.instrs.val.length) =
      f.blocks.val.map (·.instrs.val.length) := by
  apply List.ext_getElem?
  intro c
  simp only [List.getElem?_map]
  cases atC : f.blocks.val[c]? with
  | none => rw [forward_row_none rewritten atC]
  | some blk =>
    obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atC
    rw [atA, Option.map_some, Option.map_some]
    exact congrArg some same.code.1

theorem forward_blockPc (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (base row : Nat) :
    blockPc (forwardFunction drop fs) base row = blockPc f base row :=
  blockPc_congr (forward_widths rewritten) base row

theorem forward_params (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat}
    (kept : c < f.blocks.val.length → drop c = false) :
    ((forwardFunction drop fs).blocks.val[c]?).map (·.params) = (f.blocks.val[c]?).map (·.params) := by
  cases atC : f.blocks.val[c]? with
  | none => rw [forward_row_none rewritten atC]
  | some blk =>
    obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atC
    rw [atA, Option.map_some, Option.map_some, dropRow, kept (List.getElem?_eq_some_iff.mp atC).1]
    simp only [Bool.false_eq_true, ite_false]
    rw [same.params]

private theorem continuation_congr {g h : ssa.SsaFunction} {base : Nat} {e : ssa.BlockId}
    (params : (g.blocks.val[e.val]?).map (·.params) = (h.blocks.val[e.val]?).map (·.params))
    (pc : blockPc g base e.val = blockPc h base e.val) :
    referenceContinuation g base (some e) = referenceContinuation h base (some e) := by
  unfold referenceContinuation
  change (do
      let row ← g.blocks.val[e.val]?
      if row.params.val.isEmpty then some (some (blockPc g base e.val)) else none) =
    (do
      let row ← h.blocks.val[e.val]?
      if row.params.val.isEmpty then some (some (blockPc h base e.val)) else none)
  rw [pc]
  cases atG : g.blocks.val[e.val]? <;> cases atH : h.blocks.val[e.val]? <;>
    simp only [atG, atH, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at params
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, params]

theorem edge_congr {g h : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {d : ssa.BlockId}
    {args : List ssa.ValId}
    (params : (g.blocks.val[d.val]?).map (·.params) = (h.blocks.val[d.val]?).map (·.params))
    (pc : blockPc g base d.val = blockPc h base d.val) :
    CoreToFullSsa.edge g base entry d args = CoreToFullSsa.edge h base entry d args := by
  unfold CoreToFullSsa.edge
  rw [pc]
  cases atG : g.blocks.val[d.val]? <;> cases atH : h.blocks.val[d.val]? <;>
    simp only [atG, atH, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at params
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, params]

/-- A lowered instruction of `f_A` is the relocation of the lowered
substituted instruction of `f`: no side exit enters an absorbed row. -/
theorem forward_instruction_lowering {preds : alloc.vec.Vec U32}
    (shape : DropShape f preds drop)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (types : (forwardFunction drop fs).val_types = f.val_types)
    {layout : PcLayout} {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation layout f (forwardFunction drop fs) link newLink)
    (identity : layout f.mod_atom.val = id)
    {x k : Nat} {blk : ssa.SsaBlock} {i out : ssa.SsaInstr}
    (atX : f.blocks.val[x]? = some blk) (atI : blk.instrs.val[k]? = some i)
    (rewrite : opt.ir.instr_subst_uses i resolved = ok out) (base : Nat) (entry : List ssa.ValId) :
    CoreToFullSsa.instr (forwardFunction drop fs) base entry out newLink =
      (CoreToFullSsa.instr f base entry out link).map (rewriteBlock (layout f.mod_atom.val) id) := by
  apply moved.instruction entry out types
  rw [edgeOf_substitution rewrite, identity]
  cases exit : edgeOf i with
  | none => rfl
  | some e =>
    have kept (inside : e.val < f.blocks.val.length) : drop e.val = false := by
      apply shape.exit_kept atX _ inside
      refine List.mem_filterMap.mpr ⟨i, List.mem_of_getElem? atI, ?_⟩
      rw [← edgeOf_sideExit, exit]
      rfl
    rw [continuation_congr (forward_params rewritten kept) (forward_blockPc rewritten base e.val)]
    cases referenceContinuation f base (some e) with
    | none => rfl
    | some target => cases target <;> rfl

/-- A lowered terminator of `f_F` exists wherever the source terminator is
lowered: an arm into a chosen block now passes no arguments, and every
other arm enters a block that keeps its parameters. -/
theorem forward_terminator_lowering {preds : alloc.vec.Vec U32}
    (shape : DropShape f preds drop)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    {layout : PcLayout} {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation layout f (forwardFunction drop fs) link newLink)
    {x : Nat} {blk : ssa.SsaBlock} {ft : ssa.SsaTerm}
    (atX : f.blocks.val[x]? = some blk) (rewrite : opt.ir.term_subst_uses blk.term resolved = ok ft)
    (base : Nat) (entry : List ssa.ValId) {old : Spec.FullSsa.Term}
    (lowered : CoreToFullSsa.term f base entry (fun _ => none) blk.term link = some old) :
    ∃ new, CoreToFullSsa.term (forwardFunction drop fs) base entry (fun _ => none)
      (dropArms drop ft) newLink = some new := by
  have substituted := FullPassSound.Gvn.lower_terminator_substitution (f := f) (base := base)
    (entry := entry) (localEntry := fun _ => none) (link := link) rewrite
  rw [lowered] at substituted
  obtain ⟨mid, midLowered⟩ : ∃ mid, CoreToFullSsa.term f base entry (fun _ => none) ft link = some mid := by
    cases h : CoreToFullSsa.term f base entry (fun _ => none) ft link with
    | none => rw [h] at substituted; cases substituted
    | some mid => exact ⟨mid, rfl⟩
  have armEdge (d : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) {e : Edge}
      (built : CoreToFullSsa.edge f base entry d args.val = some e) :
      ∃ e', CoreToFullSsa.edge (forwardFunction drop fs) base entry d
        (if drop d.val then alloc.vec.Vec.new ssa.ValId else args).val = some e' := by
    have inside : d.val < f.blocks.val.length := by
      by_contra outside
      have missing : f.blocks.val[d.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt outside)
      simp [CoreToFullSsa.edge, missing] at built
    by_cases gone : drop d.val = true
    · obtain ⟨blkD, atD⟩ : ∃ blkD, f.blocks.val[d.val]? = some blkD := ⟨_, List.getElem?_eq_getElem inside⟩
      obtain ⟨out, _, _, atF⟩ := forward_row (drop := drop) rewritten atD
      refine ⟨⟨blockPc (forwardFunction drop fs) base d.val, []⟩, ?_⟩
      simp [CoreToFullSsa.edge, atF, dropRow, gone]
    · have keep : d.val < f.blocks.val.length → drop d.val = false := fun _ => by simpa using gone
      rw [if_neg gone, edge_congr (forward_params rewritten keep) (forward_blockPc rewritten base d.val)]
      exact ⟨e, built⟩
  cases hT : ft with
  | Jump d args =>
    rw [hT] at midLowered
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff] at midLowered
    obtain ⟨e, built, _⟩ := midLowered
    obtain ⟨e', built'⟩ := armEdge d args built
    refine ⟨.condBr (.constant (.bool true)) e' e', ?_⟩
    simp only [dropArms, CoreToFullSsa.term, built', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | Branch cond yes ys no ns =>
    rw [hT] at midLowered
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff] at midLowered
    obtain ⟨ey, builtY, en, builtN, _⟩ := midLowered
    obtain ⟨ey', builtY'⟩ := armEdge yes ys builtY
    obtain ⟨en', builtN'⟩ := armEdge no ns builtN
    refine ⟨.condBr (operand entry cond) ey' en', ?_⟩
    simp only [dropArms, CoreToFullSsa.term, builtY', builtN', Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  | Switch => rw [hT] at midLowered; simp [CoreToFullSsa.term] at midLowered
  | Raise => rw [hT] at midLowered; simp [CoreToFullSsa.term] at midLowered
  | _ =>
    rw [← hT]
    have noEdges : BeamcProofs.Ssa.termTargets ft = [] := by
      rw [hT]; rfl
    have same : dropArms drop ft = ft := by
      rw [hT]; rfl
    have relocated := moved.exit (base := base) (relocated := base) entry ft noEdges
    rw [midLowered, same] at *
    cases h : CoreToFullSsa.term (forwardFunction drop fs) base entry (fun _ => none) ft newLink with
    | none => rw [h] at relocated; cases relocated
    | some new => exact ⟨new, rfl⟩

private def makeFunKey : ssa.SsaInstr → Option (Nat × Nat)
  | .MakeFun _ id free => some (id.val, free.val.length)
  | _ => none

private theorem makeFunKey_substitution (aliases : Slice ssa.ValId) (instruction : ssa.SsaInstr) :
    makeFunKey (substInstr aliases instruction) = makeFunKey instruction := by
  have key : makeFunKey = FullPassSound.Gvn.closureCapture := by
    funext i; cases i <;> rfl
  rw [key]
  exact FullPassSound.Gvn.closureCapture_substitution (substInstr_spec aliases instruction)

/-- `f_A` has the closure captures of `f`, row by row. -/
theorem forward_captures (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    ((forwardFunction drop fs).blocks.val.flatMap fun b => b.instrs.val.filterMap makeFunKey) =
      (f.blocks.val.flatMap fun b => b.instrs.val.filterMap makeFunKey) := by
  have rows : ((forwardFunction drop fs).blocks.val.map fun b => b.instrs.val.filterMap makeFunKey) =
      (f.blocks.val.map fun b => b.instrs.val.filterMap makeFunKey) := by
    apply List.ext_getElem?
    intro c
    simp only [List.getElem?_map]
    cases atC : f.blocks.val[c]? with
    | none => rw [forward_row_none rewritten atC]
    | some blk =>
      obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atC
      rw [atA, Option.map_some, Option.map_some]
      simp only [dropRow, RewrittenInstructions.map_eq same.code, List.filterMap_map,
        Function.comp_def, makeFunKey_substitution]
  rw [List.flatMap_def, List.flatMap_def, rows]

end Absorbed

/-! ### The lowered program after `f → f_A` -/

section Program

open FullPassSound.Gvn (ReferenceFunctionCode ScopedAliases)

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {drop : Nat → Bool}
  {resolved : Slice ssa.ValId}

/-- The program with `f` replaced by `f_A`. -/
abbrev forwardProgram (input : ssa.SsaProgram) (fi : Usize) (drop : Nat → Bool) (fs : ssa.SsaFunction) :
    ssa.SsaProgram :=
  { input with functions := input.functions.set fi (forwardFunction drop fs) }

theorem forward_closures (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    (CoreToFullSsa.programLink (funIndex := none) (forwardProgram input fi drop fs)).funs =
      (forwardEdit (drop := drop) sourceAt sameHeader rewritten).pcLayout.closures
        (CoreToFullSsa.programLink (funIndex := none) input).funs := by
  let edit := forwardEdit (drop := drop) sourceAt sameHeader rewritten
  apply reference_closures_of_preserved_counts edit.pcLayout
    (fun _ _ found => edit.paired_functions found) (fun _ absent => edit.no_function_lookup absent)
    edit.linked_entry
  intro index _ _ _ _
  exact CoreToFullSsa.captureCounts_set_lookup_eq sourceAt rfl
    (fun idx => congrArg (List.lookup idx) (forward_captures rewritten)) index

theorem forward_link_relocation (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    ReferenceLinkRelocation (forwardEdit (drop := drop) sourceAt sameHeader rewritten).pcLayout
      f (forwardFunction drop fs)
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) (forwardProgram input fi drop fs)) := by
  let edit := forwardEdit (drop := drop) sourceAt sameHeader rewritten
  refine ⟨edit.header.modAtom, edit.linked_callee, edit.linked_export_ids, ?_, edit.linked_literals, rfl⟩
  rw [forward_closures]
  exact edit.pcLayout.closure_signatures _

/-- `f_A` lowers wherever `f` lowers. -/
theorem forward_function_lowering {preds : alloc.vec.Vec U32}
    (shape : DropShape f preds drop)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {source : Spec.FullSsa.Program}
    (code : ReferenceFunctionCode source f (forwardEdit (drop := drop) sourceAt sameHeader rewritten).referenceBase)
    (resolve : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?) :
    ∃ body, CoreToFullSsa.function (forwardFunction drop fs)
      (forwardEdit (drop := drop) sourceAt sameHeader rewritten).referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) (forwardProgram input fi drop fs)) = some body := by
  let edit := forwardEdit (drop := drop) sourceAt sameHeader rewritten
  have moved := forward_link_relocation (drop := drop) sourceAt sameHeader rewritten
  have identity : edit.pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all edit rfl _)
  have types : (forwardFunction drop fs).val_types = f.val_types := by
    change fs.val_types = f.val_types
    rw [sameHeader]
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  have entryInside : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp first).1
  obtain ⟨entryOut, _, entrySame, entryAt⟩ := forward_row (drop := drop) rewritten first
  have entryParams : (dropRow drop 0 entryOut).params = code.entry.params := by
    simp only [dropRow, shape.entry_kept entryInside, Bool.false_eq_true, ite_false]
    exact entrySame.params
  have located (row : ssa.SsaBlock) (member : row ∈ (forwardFunction drop fs).blocks.val) :
      ∃ x blk out, f.blocks.val[x]? = some blk ∧ RewrittenBlock resolved blk out ∧
        row = dropRow drop x out := by
    obtain ⟨x, atRow⟩ := List.getElem?_of_mem member
    cases atX : f.blocks.val[x]? with
    | none => rw [forward_row_none rewritten atX] at atRow; cases atRow
    | some blk =>
      obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atX
      exact ⟨x, blk, out, atX, same, (Option.some.inj (atA.symm.trans atRow)).symm⟩
  refine FullPassSound.Gvn.reference_function_success (entry := dropRow drop 0 entryOut)
    (by rw [List.head?_eq_getElem?]; exact entryAt) ?_ ?_
  · intro row member i present
    obtain ⟨x, blk, out, atX, same, rfl⟩ := located row member
    obtain ⟨k, atK⟩ := List.getElem?_of_mem present
    change out.instrs.val[k]? = some i at atK
    rw [RewrittenInstructions.map_eq same.code, List.getElem?_map] at atK
    cases atI : blk.instrs.val[k]? with
    | none => rw [atI] at atK; cases atK
    | some original =>
      rw [atI, Option.map_some] at atK
      cases Option.some.inj atK
      rw [entryParams]
      rw [forward_instruction_lowering shape rewritten types moved identity atX atI
        (substInstr_spec resolved original),
        FullPassSound.Gvn.lower_instruction_substitution (substInstr_spec resolved original) typed]
      obtain ⟨_, _, lowered⟩ := code.instruction_at atX atI
      rw [link] at lowered
      rw [lowered]
      exact ⟨_, rfl⟩
  · intro row member
    obtain ⟨x, blk, out, atX, same, rfl⟩ := located row member
    obtain ⟨_, _, lowered⟩ := code.terminator_at atX
    rw [resolve, link] at lowered
    rw [entryParams]
    exact forward_terminator_lowering shape rewritten moved atX same.term _ _ lowered

end Program

end BeamcProofs.Opt.Extracted.ForwardAlias
