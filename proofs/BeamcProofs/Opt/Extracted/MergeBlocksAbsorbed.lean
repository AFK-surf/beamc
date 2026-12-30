import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksSubstituted
import BeamcProofs.Opt.FullPassSound.Dce.Lowering
/-
  The in-place half of the merge: the function `f_A`.

  `f_A` is the substituted source `fs` in which every absorbed row (a row
  with an empty chain) loses its parameters, and every `Jump` into an
  absorbed row loses its arguments. Rows and instructions stay in place, so
  `f → f_A` is a `FunctionEdit` that keeps every PC.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound
open Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds
open BeamcProofs.Ssa (bind_eq_ok edgeOf)
open FullPassSound.Gvn (RewrittenBlocks RewrittenBlock referenceContinuation ReferenceLinkRelocation)

/-- Row `c` was spliced into another chain. -/
def absorbed (chains : Nat → List Nat) (c : Nat) : Bool := (chains c).isEmpty

/-- A `Jump` into an absorbed row passes no arguments. -/
def dropTerm (chains : Nat → List Nat) : ssa.SsaTerm → ssa.SsaTerm
  | .Jump target args => if absorbed chains target.val then .Jump target (alloc.vec.Vec.new _) else .Jump target args
  | term => term

/-- An absorbed row has no parameters. -/
def dropBlock (chains : Nat → List Nat) (c : Nat) (blk : ssa.SsaBlock) : ssa.SsaBlock :=
  { blk with
    params := if absorbed chains c then alloc.vec.Vec.new _ else blk.params
    term := dropTerm chains blk.term }

def dropBlocks (chains : Nat → List Nat) (blocks : alloc.vec.Vec ssa.SsaBlock) :
    alloc.vec.Vec ssa.SsaBlock :=
  alloc.vec.Vec.from (blocks.val.mapIdx (fun c blk => dropBlock chains c blk))
    (by simpa only [List.length_mapIdx] using blocks.property)

theorem dropBlocks_length (chains : Nat → List Nat) (blocks : alloc.vec.Vec ssa.SsaBlock) :
    (dropBlocks chains blocks).val.length = blocks.val.length := by
  simp [dropBlocks]

theorem dropBlocks_at (chains : Nat → List Nat) (blocks : alloc.vec.Vec ssa.SsaBlock) (c : Nat) :
    (dropBlocks chains blocks).val[c]? = (blocks.val[c]?).map (dropBlock chains c) := by
  simp [dropBlocks, List.getElem?_mapIdx]

/-- The in-place intermediate function of a merge. -/
def absorbedFunction (chains : Nat → List Nat) (fs : ssa.SsaFunction) : ssa.SsaFunction :=
  { fs with blocks := dropBlocks chains fs.blocks }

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
def absorbedEdit {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction}
    {chains : Nat → List Nat} {aliases : Slice ssa.ValId}
    (sourceAt : input.functions.val[fi.val]? = some f) (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : FullPassSound.Gvn.RewrittenBlocks aliases f.blocks fs.blocks) :
    FunctionEdit input { input with functions := input.functions.set fi (absorbedFunction chains fs) } fi where
  original := f
  updated := absorbedFunction chains fs
  sourceAt := sourceAt
  output := rfl
  header := by
    rw [sameHeader]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  keep := fun _ _ => true
  block_count := by
    change (dropBlocks chains fs.blocks).val.length = _
    rw [dropBlocks_length, rewritten.1]
  row_width := by
    intro row block found
    obtain ⟨out, outAt, same⟩ := rewritten.2 row block found
    refine ⟨dropBlock chains row out, ?_, ?_⟩
    · change (dropBlocks chains fs.blocks).val[row]? = _
      rw [dropBlocks_at, outAt, Option.map_some]
    · rw [RowCompaction.position_all_retained _ _ (fun _ _ => rfl)]
      exact same.code.1

/-! ### Edges into absorbed rows -/

/-- An absorbed row is entered only by the `Jump` that ends its chain
predecessor: no other block names it, and that block has no side exit to it. -/
theorem Spliced.absorbed_incoming {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {c : Nat} (inside : c < f.blocks.val.length)
    (gone : absorbed chains c = true) :
    c ≠ 0 ∧ ∃ (p : Nat) (blkP : ssa.SsaBlock) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
      f.blocks.val[p]? = some blkP ∧ blkP.term = .Jump target args ∧ target.val = c ∧
      (∀ x blk, f.blocks.val[x]? = some blk → x ≠ p → c ∉ blockTargets blk) ∧ c ∉ exitTargets blkP := by
  have empty : chains c = [] := List.isEmpty_iff.mp gone
  obtain ⟨r, member⟩ := held.cover c inside
  have rInside := (held.inside r c member).1
  obtain ⟨row, atRow⟩ : ∃ row, rows.val[r]? = some row :=
    ⟨_, List.getElem?_eq_getElem (held.length ▸ rInside)⟩
  rcases held.shape r row atRow with ⟨emptyR, _⟩ | ⟨rest, _, _, _, chain, _⟩
  · rw [emptyR] at member; cases member
  have notHead : c ≠ r := by rintro rfl; rw [empty] at member; cases member
  have inRest : c ∈ rest := by
    rw [chain] at member
    rcases List.mem_cons.mp member with same | found
    · exact (notHead same).elim
    · exact found
  have linked := held.links r
  rw [chain] at linked
  obtain ⟨_, p, _, _, ⟨blkP, target, args, atP, jump, named, one, nonEntry⟩⟩ :=
    predecessor_in_chain linked inRest
  have hb : c < preds.val.length := (List.getElem?_eq_some_iff.mp one).1
  have oneVal : (preds.val[c]'hb).val = 1 := by
    rw [(List.getElem?_eq_some_iff.mp one).2]; rfl
  have arm : c ∈ armTargets blkP.term := by
    rw [jump, armTargets_jump, named]; exact List.mem_singleton_self _
  obtain ⟨others, noExit, _⟩ := single_incoming counted hb oneVal atP arm
  exact ⟨nonEntry, p, blkP, target, args, atP, jump, named, others, noExit⟩

/-- No side exit enters an absorbed row. -/
theorem Spliced.exit_kept {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {x c : Nat} {blk : ssa.SsaBlock}
    (atX : f.blocks.val[x]? = some blk) (exit : c ∈ exitTargets blk) (inside : c < f.blocks.val.length) :
    absorbed chains c = false := by
  cases gone : absorbed chains c
  · rfl
  obtain ⟨_, p, blkP, _, _, atP, _, _, others, noExit⟩ := held.absorbed_incoming counted inside gone
  by_cases same : x = p
  · subst same
    cases Option.some.inj (atX.symm.trans atP)
    exact (noExit exit).elim
  · exact (others x blk atX same (List.mem_append_left _ exit)).elim

/-- The only arm that enters an absorbed row is a `Jump`. -/
theorem Spliced.arm_absorbed {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {x c : Nat} {blk : ssa.SsaBlock}
    (atX : f.blocks.val[x]? = some blk) (arm : c ∈ armTargets blk.term) (inside : c < f.blocks.val.length)
    (gone : absorbed chains c = true) :
    ∃ (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId), blk.term = .Jump target args ∧ target.val = c := by
  obtain ⟨_, p, blkP, target, args, atP, jump, named, others, _⟩ := held.absorbed_incoming counted inside gone
  by_cases same : x = p
  · subst same
    cases Option.some.inj (atX.symm.trans atP)
    exact ⟨target, args, jump, named⟩
  · exact (others x blk atX same (List.mem_append_right _ arm)).elim

/-! ### Lowering `f_A` -/

theorem edgeOf_substitution {source target : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    (run : opt.ir.instr_subst_uses source aliases = ok target) : edgeOf target = edgeOf source := by
  cases source <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  case' RecvWait timeout destination => cases timeout <;> simp only [bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals rfl

theorem termTargets_substitution {source target : ssa.SsaTerm} {aliases : Slice ssa.ValId}
    (run : opt.ir.term_subst_uses source aliases = ok target)
    (notSwitch : ∀ value kind cases fallback args, source ≠ .Switch value kind cases fallback args) :
    BeamcProofs.Ssa.termTargets target = BeamcProofs.Ssa.termTargets source := by
  cases source
  case Switch value kind cases fallback args => exact (notSwitch value kind cases fallback args rfl).elim
  all_goals simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals rfl

theorem edgeOf_sideExit (instruction : ssa.SsaInstr) : edgeOf instruction = sideExit instruction := by
  cases instruction <;> rfl

private theorem fold_congr : ∀ (l1 l2 : List ssa.SsaBlock),
    l1.map (·.instrs.val.length) = l2.map (·.instrs.val.length) → ∀ (base row : Nat),
    (l1.take row).foldl (fun pc b => pc + b.instrs.val.length + 1) base =
      (l2.take row).foldl (fun pc b => pc + b.instrs.val.length + 1) base
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l1, b :: l2, h, base, row => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases row with
    | zero => rfl
    | succ row =>
      simp only [List.take_succ_cons, List.foldl_cons, h.1]
      exact fold_congr l1 l2 h.2 _ row

/-- Two functions whose rows have the same instruction counts place their rows
at the same PCs. -/
theorem blockPc_congr {f g : ssa.SsaFunction}
    (widths : g.blocks.val.map (·.instrs.val.length) = f.blocks.val.map (·.instrs.val.length))
    (base row : Nat) : blockPc g base row = blockPc f base row :=
  fold_congr _ _ widths base row

section Absorbed

variable {f fs : ssa.SsaFunction} {chains : Nat → List Nat} {resolved : Slice ssa.ValId}

theorem absorbed_row (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat} {blk : ssa.SsaBlock}
    (atC : f.blocks.val[c]? = some blk) :
    ∃ out, fs.blocks.val[c]? = some out ∧ RewrittenBlock resolved blk out ∧
      (absorbedFunction chains fs).blocks.val[c]? = some (dropBlock chains c out) := by
  obtain ⟨out, outAt, same⟩ := rewritten.2 c blk atC
  refine ⟨out, outAt, same, ?_⟩
  change (dropBlocks chains fs.blocks).val[c]? = _
  rw [dropBlocks_at, outAt, Option.map_some]

theorem absorbed_row_none (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat}
    (atC : f.blocks.val[c]? = none) : (absorbedFunction chains fs).blocks.val[c]? = none := by
  change (dropBlocks chains fs.blocks).val[c]? = _
  rw [dropBlocks_at]
  have outside := List.getElem?_eq_none_iff.mp atC
  rw [List.getElem?_eq_none_iff.mpr (rewritten.1 ▸ outside), Option.map_none]

theorem absorbed_widths (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    (absorbedFunction chains fs).blocks.val.map (·.instrs.val.length) =
      f.blocks.val.map (·.instrs.val.length) := by
  apply List.ext_getElem?
  intro c
  simp only [List.getElem?_map]
  cases atC : f.blocks.val[c]? with
  | none => rw [absorbed_row_none rewritten atC]
  | some blk =>
    obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atC
    rw [atA, Option.map_some, Option.map_some]
    exact congrArg some same.code.1

theorem absorbed_blockPc (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (base row : Nat) :
    blockPc (absorbedFunction chains fs) base row = blockPc f base row :=
  blockPc_congr (absorbed_widths rewritten) base row

theorem absorbed_params (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {c : Nat}
    (kept : c < f.blocks.val.length → absorbed chains c = false) :
    ((absorbedFunction chains fs).blocks.val[c]?).map (·.params) = (f.blocks.val[c]?).map (·.params) := by
  cases atC : f.blocks.val[c]? with
  | none => rw [absorbed_row_none rewritten atC]
  | some blk =>
    obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atC
    rw [atA, Option.map_some, Option.map_some, dropBlock, kept (List.getElem?_eq_some_iff.mp atC).1]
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
theorem absorbed_instruction_lowering {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
    (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (types : (absorbedFunction chains fs).val_types = f.val_types)
    {layout : PcLayout} {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation layout f (absorbedFunction chains fs) link newLink)
    (identity : layout f.mod_atom.val = id)
    {x k : Nat} {blk : ssa.SsaBlock} {i out : ssa.SsaInstr}
    (atX : f.blocks.val[x]? = some blk) (atI : blk.instrs.val[k]? = some i)
    (rewrite : opt.ir.instr_subst_uses i resolved = ok out) (base : Nat) (entry : List ssa.ValId) :
    CoreToFullSsa.instr (absorbedFunction chains fs) base entry out newLink =
      (CoreToFullSsa.instr f base entry out link).map (rewriteBlock (layout f.mod_atom.val) id) := by
  apply moved.instruction entry out types
  rw [edgeOf_substitution rewrite, identity]
  cases exit : edgeOf i with
  | none => rfl
  | some e =>
    have kept (inside : e.val < f.blocks.val.length) : absorbed chains e.val = false := by
      apply held.exit_kept counted atX _ inside
      refine List.mem_filterMap.mpr ⟨i, List.mem_of_getElem? atI, ?_⟩
      rw [← edgeOf_sideExit, exit]
      rfl
    rw [continuation_congr (absorbed_params rewritten kept) (absorbed_blockPc rewritten base e.val)]
    cases referenceContinuation f base (some e) with
    | none => rfl
    | some target => cases target <;> rfl

/-- A lowered terminator of `f_A` exists wherever the source terminator is
lowered: its edges enter rows that keep their parameters, except the one
`Jump` into an absorbed row, which now passes no arguments. -/
theorem absorbed_terminator_lowering {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
    (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    {layout : PcLayout} {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation layout f (absorbedFunction chains fs) link newLink)
    {x : Nat} {blk : ssa.SsaBlock} {ft : ssa.SsaTerm}
    (atX : f.blocks.val[x]? = some blk) (rewrite : opt.ir.term_subst_uses blk.term resolved = ok ft)
    (base : Nat) (entry : List ssa.ValId) {old : Spec.FullSsa.Term}
    (lowered : CoreToFullSsa.term f base entry (fun _ => none) blk.term link = some old) :
    ∃ new, CoreToFullSsa.term (absorbedFunction chains fs) base entry (fun _ => none)
      (dropTerm chains ft) newLink = some new := by
  have substituted := FullPassSound.Gvn.lower_terminator_substitution (f := f) (base := base)
    (entry := entry) (localEntry := fun _ => none) (link := link) rewrite
  rw [lowered] at substituted
  obtain ⟨mid, midLowered⟩ : ∃ mid, CoreToFullSsa.term f base entry (fun _ => none) ft link = some mid := by
    cases h : CoreToFullSsa.term f base entry (fun _ => none) ft link with
    | none => rw [h] at substituted; cases substituted
    | some mid => exact ⟨mid, rfl⟩
  have keptAt (d : ssa.BlockId) (notJump : ∀ target args, blk.term = .Jump target args → target.val ≠ d.val)
      (arm : d.val ∈ armTargets blk.term) :
      d.val < f.blocks.val.length → absorbed chains d.val = false := by
    intro inside
    cases gone : absorbed chains d.val
    · rfl
    obtain ⟨target, args, jump, named⟩ := held.arm_absorbed counted atX arm inside gone
    exact (notJump target args jump named).elim
  have edges (d : ssa.BlockId) (keep : d.val < f.blocks.val.length → absorbed chains d.val = false)
      (args : List ssa.ValId) :
      CoreToFullSsa.edge (absorbedFunction chains fs) base entry d args = CoreToFullSsa.edge f base entry d args :=
    edge_congr (absorbed_params rewritten keep) (absorbed_blockPc rewritten base d.val)
  cases hT : blk.term with
  | Jump d args =>
    rw [hT] at rewrite
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    obtain ⟨args', _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    cases Result.ok_injective rewrite
    simp only [dropTerm]
    split
    · rename_i gone
      have inside : d.val < f.blocks.val.length := by
        by_contra outside
        have missing : f.blocks.val[d.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt outside)
        simp [CoreToFullSsa.term, CoreToFullSsa.edge, missing] at midLowered
      obtain ⟨blkD, atD⟩ : ∃ blkD, f.blocks.val[d.val]? = some blkD := ⟨_, List.getElem?_eq_getElem inside⟩
      obtain ⟨out, _, _, atA⟩ := absorbed_row (chains := chains) rewritten atD
      refine ⟨.condBr (.constant (.bool true)) ⟨blockPc (absorbedFunction chains fs) base d.val, []⟩
        ⟨blockPc (absorbedFunction chains fs) base d.val, []⟩, ?_⟩
      simp [CoreToFullSsa.term, CoreToFullSsa.edge, atA, dropBlock, gone]
    · rename_i kept
      have keep : d.val < f.blocks.val.length → absorbed chains d.val = false := fun _ => by simpa using kept
      refine ⟨mid, ?_⟩
      rw [← midLowered]
      simp only [CoreToFullSsa.term, edges d keep]
  | Branch cond yes ys no ns =>
    rw [hT] at rewrite
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    obtain ⟨cond', _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨ys', _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨ns', _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    cases Result.ok_injective rewrite
    have notJump : ∀ target args, blk.term = .Jump target args → False := by
      intro target args jump; rw [hT] at jump; cases jump
    have keepYes := keptAt yes (fun t a j => (notJump t a j).elim)
      (by rw [hT, armTargets_branch]; simp)
    have keepNo := keptAt no (fun t a j => (notJump t a j).elim)
      (by rw [hT, armTargets_branch]; simp)
    refine ⟨mid, ?_⟩
    rw [← midLowered]
    simp only [dropTerm, CoreToFullSsa.term, edges yes keepYes, edges no keepNo]
  | Switch => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | Raise => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | _ =>
    rw [hT] at rewrite
    have noEdges : BeamcProofs.Ssa.termTargets ft = [] := by
      rw [termTargets_substitution rewrite (by intros; simp)]
      rfl
    have same : dropTerm chains ft = ft := by
      cases ft <;> first | rfl | simp [BeamcProofs.Ssa.termTargets] at noEdges
    have relocated := moved.exit (base := base) (relocated := base) entry ft noEdges
    rw [midLowered, same] at *
    cases h : CoreToFullSsa.term (absorbedFunction chains fs) base entry (fun _ => none) ft newLink with
    | none => rw [h] at relocated; cases relocated
    | some new => exact ⟨new, rfl⟩

/-- The entry row is never absorbed: a chain link never enters row `0`. -/
theorem Spliced.entry_kept {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
    (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (inside : 0 < f.blocks.val.length) : absorbed chains 0 = false := by
  cases gone : absorbed chains 0
  · rfl
  exact ((held.absorbed_incoming counted inside gone).1 rfl).elim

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
theorem absorbed_captures (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    ((absorbedFunction chains fs).blocks.val.flatMap fun b => b.instrs.val.filterMap makeFunKey) =
      (f.blocks.val.flatMap fun b => b.instrs.val.filterMap makeFunKey) := by
  have rows : ((absorbedFunction chains fs).blocks.val.map fun b => b.instrs.val.filterMap makeFunKey) =
      (f.blocks.val.map fun b => b.instrs.val.filterMap makeFunKey) := by
    apply List.ext_getElem?
    intro c
    simp only [List.getElem?_map]
    cases atC : f.blocks.val[c]? with
    | none => rw [absorbed_row_none rewritten atC]
    | some blk =>
      obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atC
      rw [atA, Option.map_some, Option.map_some]
      simp only [dropBlock, RewrittenInstructions.map_eq same.code, List.filterMap_map,
        Function.comp_def, makeFunKey_substitution]
  rw [List.flatMap_def, List.flatMap_def, rows]

end Absorbed

/-! ### The lowered program after `f → f_A` -/

section Program

open FullPassSound.Gvn (ReferenceFunctionCode ScopedAliases)

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {chains : Nat → List Nat}
  {resolved : Slice ssa.ValId}

/-- The program with `f` replaced by `f_A`. -/
abbrev absorbedProgram (input : ssa.SsaProgram) (fi : Usize) (chains : Nat → List Nat) (fs : ssa.SsaFunction) :
    ssa.SsaProgram :=
  { input with functions := input.functions.set fi (absorbedFunction chains fs) }

theorem absorbed_closures (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)).funs =
      (absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout.closures
        (CoreToFullSsa.programLink (funIndex := none) input).funs := by
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  apply reference_closures_of_preserved_counts edit.pcLayout
    (fun _ _ found => edit.paired_functions found) (fun _ absent => edit.no_function_lookup absent)
    edit.linked_entry
  intro index _ _ _ _
  exact CoreToFullSsa.captureCounts_set_lookup_eq sourceAt rfl
    (fun idx => congrArg (List.lookup idx) (absorbed_captures rewritten)) index

theorem absorbed_link_relocation (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) :
    ReferenceLinkRelocation (absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout
      f (absorbedFunction chains fs)
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)) := by
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  refine ⟨edit.header.modAtom, edit.linked_callee, edit.linked_export_ids, ?_, edit.linked_literals, rfl⟩
  rw [absorbed_closures]
  exact edit.pcLayout.closure_signatures _

/-- `f_A` lowers wherever `f` lowers. -/
theorem absorbed_function_lowering {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
    (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {source : Spec.FullSsa.Program}
    (code : ReferenceFunctionCode source f (absorbedEdit (chains := chains) sourceAt sameHeader rewritten).referenceBase)
    (resolve : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?) :
    ∃ body, CoreToFullSsa.function (absorbedFunction chains fs)
      (absorbedEdit (chains := chains) sourceAt sameHeader rewritten).referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)) = some body := by
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  have moved := absorbed_link_relocation (chains := chains) sourceAt sameHeader rewritten
  have identity : edit.pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all edit rfl _)
  have types : (absorbedFunction chains fs).val_types = f.val_types := by
    change fs.val_types = f.val_types
    rw [sameHeader]
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  have entryInside : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp first).1
  obtain ⟨entryOut, _, entrySame, entryAt⟩ := absorbed_row (chains := chains) rewritten first
  have entryParams : (dropBlock chains 0 entryOut).params = code.entry.params := by
    simp only [dropBlock, held.entry_kept counted entryInside, Bool.false_eq_true, ite_false]
    exact entrySame.params
  have located (row : ssa.SsaBlock) (member : row ∈ (absorbedFunction chains fs).blocks.val) :
      ∃ x blk out, f.blocks.val[x]? = some blk ∧ RewrittenBlock resolved blk out ∧
        row = dropBlock chains x out := by
    obtain ⟨x, atRow⟩ := List.getElem?_of_mem member
    cases atX : f.blocks.val[x]? with
    | none => rw [absorbed_row_none rewritten atX] at atRow; cases atRow
    | some blk =>
      obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atX
      exact ⟨x, blk, out, atX, same, (Option.some.inj (atA.symm.trans atRow)).symm⟩
  refine FullPassSound.Gvn.reference_function_success (entry := dropBlock chains 0 entryOut)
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
      rw [absorbed_instruction_lowering held counted rewritten types moved identity atX atI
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
    exact absorbed_terminator_lowering held counted rewritten moved atX same.term _ _ lowered

end Program

/-- **`f_A` of a merge.** A splicing production run of `merge_blocks` on a
function of a lowered program yields `f_A` beside the merge output, and the
program with `f_A` in place lowers, through a `FunctionEdit` that keeps every
PC. The output rows are chains of the blocks of the substituted source `fs`. -/
theorem merge_absorbed_lowering {World : Type} {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Spec.FullMachine.Exports} {source : Spec.FullSsa.Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Spec.Runtime World) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId) (sameHeader : fs = { f with blocks := fs.blocks })
      (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (target : Spec.FullSsa.Program),
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced fs plan.preds output.blocks chains ∧
      CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs)
        ((absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout.exports external) =
          some target := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, fs, resolved, applied, own, held, rewritten, spliced⟩ := merge_substituted_source plan merged
  have sameHeader := (RewriteSubst.apply_subst_rows own).2.1
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  obtain ⟨code, resolve, link⟩ := FullPassSound.Gvn.linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit.selected_locations.1
  have aliases := (merge_resolved_aliases code accepted fits edgesFit run plan runtime applied).1
  obtain ⟨body, lowered⟩ := absorbed_function_lowering held plan.predCounts sourceAt sameHeader rewritten
    code resolve link (fun change => (aliases.rewrite_operand change).1)
  obtain ⟨target, after⟩ := FullPassSound.Gvn.reference_program_after_edit edit before
    (absorbed_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  exact ⟨plan, chains, fs, resolved, sameHeader, rewritten, target, own, spliced, after⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
