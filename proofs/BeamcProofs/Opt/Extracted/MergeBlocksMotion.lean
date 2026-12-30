import BeamcProofs.Opt.Extracted.MergeBlocksReplay
/-
  The code-motion half of the merge: `f_A → output`.

  Every source block `c` of `f_A` lies in exactly one chain `r`, and the
  output row `r` holds the chain's instructions back to back. So the PC of
  instruction `i` of `c` moves to the PC of row `r` plus the instruction
  count of the chain before `c`, plus `i`. The `Jump` that ends a non-last
  chain block lands on the same target PC as the next block's first
  instruction: it becomes a hidden source step.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open MergeBlocksPreds
open BeamcProofs.Ssa (bind_eq_ok edgeOf)

/-- The number of instructions of the chain blocks before `c`. -/
def chainOffset (width : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | d :: rest, c => if d = c then 0 else width d + chainOffset width rest c

theorem flatMap_at_offset {α : Type} (g : Nat → List α) :
    ∀ (l : List Nat) (c i : Nat), c ∈ l → i < (g c).length →
      (l.flatMap g)[chainOffset (fun d => (g d).length) l c + i]? = (g c)[i]?
  | [], _, _, member, _ => by cases member
  | d :: rest, c, i, member, inside => by
    simp only [chainOffset, List.flatMap_cons]
    by_cases same : d = c
    · subst same
      simp only [ite_true, Nat.zero_add]
      rw [List.getElem?_append_left inside]
    · simp only [same, ite_false]
      have inRest : c ∈ rest := by
        rcases List.mem_cons.mp member with h | h
        · exact (same h.symm).elim
        · exact h
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact flatMap_at_offset g rest c i inRest inside

/-- The next chain block starts where the previous one ends. -/
theorem chainOffset_next (width : Nat → Nat) :
    ∀ (l₁ : List Nat) (c d : Nat) (l₂ : List Nat), (l₁ ++ c :: d :: l₂).Nodup →
      chainOffset width (l₁ ++ c :: d :: l₂) d = chainOffset width (l₁ ++ c :: d :: l₂) c + width c
  | [], c, d, l₂, distinct => by
    have ne : c ≠ d := by
      intro h; subst h; simp at distinct
    simp [chainOffset, ne]
  | e :: l₁, c, d, l₂, distinct => by
    have eNotC : e ≠ c := by
      intro h; subst h; simp at distinct
    have eNotD : e ≠ d := by
      intro h; subst h; simp at distinct
    have tail : (l₁ ++ c :: d :: l₂).Nodup := (List.nodup_cons.mp distinct).2
    simp only [List.cons_append, chainOffset, eNotC, eNotD, ite_false]
    rw [chainOffset_next width l₁ c d l₂ tail]
    omega

/-- A PC inside a function names one row and one position of that row. -/
theorem position_unique (g : ssa.SsaFunction) (base : Nat) {c c' i i' : Nat}
    (inside : c < g.blocks.val.length) (inside' : c' < g.blocks.val.length)
    (within : i ≤ (g.blocks.val[c]'inside).instrs.val.length)
    (within' : i' ≤ (g.blocks.val[c']'inside').instrs.val.length)
    (same : blockPc g base c + i = blockPc g base c' + i') : c = c' ∧ i = i' := by
  rcases Nat.lt_trichotomy c c' with smaller | equal | larger
  · have gap := blockPc_gap g base smaller (Nat.le_of_lt inside') inside
    omega
  · subst equal
    exact ⟨rfl, by omega⟩
  · have gap := blockPc_gap g base larger (Nat.le_of_lt inside) inside'
    omega

/-- The instruction count of a source row. -/
def rowWidth (g : ssa.SsaFunction) (c : Nat) : Nat := (sourceInstrs g c).length

section Motion

variable (g out : ssa.SsaFunction) (chains : Nat → List Nat) (base : Nat)

/-- A position `(c, i)` of row `c` of `g`, with `i` up to its terminator. -/
def RowPosition (pc c i : Nat) : Prop :=
  ∃ inside : c < g.blocks.val.length, i ≤ (g.blocks.val[c]'inside).instrs.val.length ∧
    pc = blockPc g base c + i

/-- `(c, i, r)`: the PC is position `i` of row `c`, which lies in the chain of `r`. -/
def ChainPosition (pc : Nat) (p : Nat × Nat × Nat) : Prop :=
  RowPosition g base pc p.1 p.2.1 ∧ p.1 ∈ chains p.2.2

open Classical in
/-- The moved PC: position `(c, i)` of the chain of row `r` moves to row `r`
after the chain blocks before `c`. Other PCs stay put. -/
noncomputable def motionPc (pc : Nat) : Nat :=
  if h : ∃ p, ChainPosition g chains base pc p then
    blockPc out base h.choose.2.2 + chainOffset (rowWidth g) (chains h.choose.2.2) h.choose.1 + h.choose.2.1
  else pc

variable {g out chains base}

/-- Position `i` of chain member `c` of row `r` moves past the chain blocks
before `c` in row `r`: the decomposition of a PC is unique. -/
theorem motionPc_at (unique : ∀ c r r', c ∈ chains r → c ∈ chains r' → r = r') {c i r : Nat}
    (inside : c < g.blocks.val.length)
    (within : i ≤ (g.blocks.val[c]'inside).instrs.val.length) (member : c ∈ chains r) :
    motionPc g out chains base (blockPc g base c + i) =
      blockPc out base r + chainOffset (rowWidth g) (chains r) c + i := by
  have exists_ : ∃ p, ChainPosition g chains base (blockPc g base c + i) p :=
    ⟨(c, i, r), ⟨inside, within, rfl⟩, member⟩
  unfold motionPc
  rw [dif_pos exists_]
  have spec := exists_.choose_spec
  generalize exists_.choose = p at spec ⊢
  obtain ⟨c', i', r'⟩ := p
  obtain ⟨⟨inside', within', at'⟩, member'⟩ := spec
  obtain ⟨rfl, rfl⟩ := position_unique g base inside inside' within within' at'
  cases unique c r r' member member'
  rfl

end Motion

/-! ### Chain structure of absorbed rows -/

section Chains

variable {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
  {chains : Nat → List Nat}

/-- A chain member is the head of its own chain or absorbed. -/
theorem Spliced.member_absorbed (held : Spliced f preds rows chains) {r d : Nat} (member : d ∈ chains r)
    (notHead : d ≠ r) : chains d = [] := by
  cases chain : chains d with
  | nil => rfl
  | cons first rest =>
    have inside := (held.inside r d member).2
    obtain ⟨row, atRow⟩ : ∃ row, rows.val[d]? = some row :=
      ⟨_, List.getElem?_eq_getElem (held.length ▸ inside)⟩
    rcases held.shape d row atRow with ⟨empty, _⟩ | ⟨rest', _, _, _, own, _⟩
    · rw [empty] at chain; cases chain
    · exact (notHead (held.unique d r d member (by rw [own]; exact List.mem_cons_self)).symm).elim

/-- A block whose `Jump` enters an absorbed row is followed by that row in
its own chain. -/
theorem Spliced.absorbed_follows (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {c r : Nat} {blk : ssa.SsaBlock}
    (member : c ∈ chains r) (atC : f.blocks.val[c]? = some blk) {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (jump : blk.term = .Jump target args)
    (inside : target.val < f.blocks.val.length) (gone : chains target.val = []) :
    ∃ l₁ l₂, chains r = l₁ ++ c :: target.val :: l₂ := by
  obtain ⟨r', member'⟩ := held.cover target.val inside
  have rInside := (held.inside r' target.val member').1
  obtain ⟨row, atRow⟩ : ∃ row, rows.val[r']? = some row :=
    ⟨_, List.getElem?_eq_getElem (held.length ▸ rInside)⟩
  rcases held.shape r' row atRow with ⟨emptyR, _⟩ | ⟨rest, _, _, _, chain, _⟩
  · rw [emptyR] at member'; cases member'
  have notHead : target.val ≠ r' := by
    rintro same; rw [same] at gone; rw [gone] at chain; cases chain
  have inRest : target.val ∈ rest := by
    rw [chain] at member'
    rcases List.mem_cons.mp member' with same | found
    · exact (notHead same).elim
    · exact found
  have linked := held.links r'
  rw [chain] at linked
  obtain ⟨l₁, p, l₂, split, ⟨blkP, target', args', atP, jumpP, named, one, _⟩⟩ :=
    predecessor_in_chain linked inRest
  have hb : target.val < preds.val.length := (List.getElem?_eq_some_iff.mp one).1
  have oneVal : (preds.val[target.val]'hb).val = 1 := by
    rw [(List.getElem?_eq_some_iff.mp one).2]; rfl
  have arm : target.val ∈ armTargets blkP.term := by
    rw [jumpP, armTargets_jump, named]; exact List.mem_singleton_self _
  obtain ⟨others, _, _⟩ := single_incoming counted hb oneVal atP arm
  have sameBlock : c = p := by
    by_contra different
    apply others c blk atC different
    apply List.mem_append_right
    rw [jump, armTargets_jump]
    exact List.mem_singleton_self _
  subst sameBlock
  have inR' : c ∈ chains r' := by rw [chain, split]; simp
  cases held.unique c r r' member inR'
  exact ⟨l₁, l₂, chain.trans split⟩

/-- The last block of a chain does not jump into an absorbed row. -/
theorem Spliced.last_jump_kept (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {r last : Nat} {blk : ssa.SsaBlock}
    (lastOf : (chains r).getLast? = some last) (atLast : f.blocks.val[last]? = some blk)
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} (jump : blk.term = .Jump target args)
    (inside : target.val < f.blocks.val.length) : chains target.val ≠ [] := by
  intro gone
  obtain ⟨l₁, l₂, split⟩ := held.absorbed_follows counted (List.mem_of_getLast? lastOf) atLast jump inside gone
  have distinct := held.distinct r
  rw [split] at distinct lastOf
  have lastTail : (l₁ ++ last :: target.val :: l₂).getLast? = (target.val :: l₂).getLast? := by
    rw [show l₁ ++ last :: target.val :: l₂ = (l₁ ++ [last]) ++ (target.val :: l₂) by simp,
      List.getLast?_append_of_ne_nil _ (by simp)]
  rw [lastTail] at lastOf
  have inTail : last ∈ target.val :: l₂ := List.mem_of_getLast? lastOf
  have parts := List.nodup_append.mp (show (l₁ ++ [last] ++ target.val :: l₂).Nodup by simpa using distinct)
  exact parts.2.2 last (by simp) last inTail rfl

end Chains

theorem jump_of_term_subst {term : ssa.SsaTerm} {aliases : Slice ssa.ValId} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (rewrite : opt.ir.term_subst_uses term aliases = ok (.Jump target args)) :
    ∃ original, term = .Jump target original := by
  cases term <;>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, _, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
  all_goals first
    | (cases Result.ok_injective rewrite; exact ⟨_, rfl⟩)
    | (have := Result.ok_injective rewrite; cases this)

theorem branch_of_term_subst {term : ssa.SsaTerm} {aliases : Slice ssa.ValId} {cond : ssa.ValId}
    {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (rewrite : opt.ir.term_subst_uses term aliases = ok (.Branch cond yes ys no ns)) :
    ∃ cond' ys' ns', term = .Branch cond' yes ys' no ns' := by
  cases term <;>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, _, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
  all_goals first
    | (cases Result.ok_injective rewrite; exact ⟨_, _, _, rfl⟩)
    | (have := Result.ok_injective rewrite; cases this)

/-- No `Branch` arm enters an absorbed row. -/
theorem Spliced.branch_kept {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds) {x : Nat} {blk : ssa.SsaBlock}
    (atX : f.blocks.val[x]? = some blk) {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId} (branch : blk.term = .Branch cond yes ys no ns) :
    ∀ d ∈ [yes, no], d.val < f.blocks.val.length → chains d.val ≠ [] := by
  intro d member inside gone
  have arm : d.val ∈ armTargets blk.term := by
    rw [branch, armTargets_branch]
    rcases List.mem_pair.mp member with rfl | rfl <;> simp
  obtain ⟨_, _, jump, _⟩ := held.arm_absorbed counted atX arm inside (by simp [absorbed, gone])
  rw [branch] at jump
  cases jump

/-! ### The output rows in terms of `f_A` -/

/-- Move the edges of a conditional terminator. -/
def moveEdge (pc : Nat → Nat) (edge : Edge) : Edge := ⟨pc edge.target, edge.arguments⟩

def moveTerm (pc : Nat → Nat) : Term → Term
  | .condBr condition yes no => .condBr condition (moveEdge pc yes) (moveEdge pc no)
  | term => term

section Code

variable {f fs out : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
  {chains : Nat → List Nat} {resolved : Slice ssa.ValId}

local notation "fA" => absorbedFunction chains fs

theorem absorbed_sourceInstrs (c : Nat) : sourceInstrs fA c = sourceInstrs fs c := by
  unfold sourceInstrs
  change (((dropBlocks chains fs.blocks).val[c]?).map (·.instrs.val)).getD [] = _
  rw [dropBlocks_at]
  cases fs.blocks.val[c]? <;> rfl

theorem absorbed_length : (fA).blocks.val.length = fs.blocks.val.length :=
  dropBlocks_length chains fs.blocks

theorem motion_instrs (spliced : Spliced fs preds out.blocks chains) {r : Nat} {row : ssa.SsaBlock}
    (atRow : out.blocks.val[r]? = some row) : row.instrs.val = (chains r).flatMap (sourceInstrs fA) := by
  rw [spliced.instrs r row atRow]
  congr 1
  funext c
  exact (absorbed_sourceInstrs c).symm

theorem motion_params (spliced : Spliced fs preds out.blocks chains) (e : Nat) :
    (out.blocks.val[e]?).map (·.params) = ((fA).blocks.val[e]?).map (·.params) := by
  change _ = ((dropBlocks chains fs.blocks).val[e]?).map (·.params)
  rw [dropBlocks_at]
  cases atRow : out.blocks.val[e]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp atRow
    rw [spliced.length] at outside
    rw [List.getElem?_eq_none_iff.mpr outside]
    rfl
  | some row =>
    have inside := (List.getElem?_eq_some_iff.mp atRow).1
    rw [spliced.length] at inside
    obtain ⟨blk, atE⟩ : ∃ blk, fs.blocks.val[e]? = some blk := ⟨_, List.getElem?_eq_getElem inside⟩
    rw [atE]
    simp only [Option.map_some, Option.some.injEq, dropBlock]
    rcases spliced.shape e row atRow with ⟨empty, emptied⟩ | ⟨rest, _, _, blk', own, _, _, _, atE', params, _⟩
    · have gone : absorbed chains e = true := by simp [absorbed, empty]
      rw [if_pos gone]
      exact alloc.vec.Vec.ext _ _ (by rw [emptied.1]; rfl)
    · have kept : absorbed chains e = false := by simp [absorbed, own]
      rw [if_neg (by simp [kept]), params, Option.some.inj (atE'.symm.trans atE)]

theorem absorbed_width : width (fA).blocks.val = width fs.blocks.val := by
  change width (dropBlocks chains fs.blocks).val = _
  unfold width
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, dropBlocks_at]
  cases fs.blocks.val[i]? <;> rfl

theorem motion_end (spliced : Spliced fs preds out.blocks chains) (base : Nat) :
    blockPc out base out.blocks.val.length = blockPc fA base (fA).blocks.val.length := by
  rw [blockPc_end, blockPc_end, spliced.width_eq, absorbed_width]

/-- A kept row of `f_A` starts its own output row. -/
theorem motionPc_head (spliced : Spliced fs preds out.blocks chains) (base : Nat) {e : Nat}
    (inside : e < (fA).blocks.val.length) (kept : chains e ≠ []) :
    motionPc fA out chains base (blockPc fA base e) = blockPc out base e := by
  rw [absorbed_length, ← spliced.length] at inside
  obtain ⟨row, atRow⟩ : ∃ row, out.blocks.val[e]? = some row := ⟨_, List.getElem?_eq_getElem inside⟩
  rcases spliced.shape e row atRow with ⟨empty, _⟩ | ⟨rest, _, _, _, own, _⟩
  · exact (kept empty).elim
  have member : e ∈ chains e := by rw [own]; exact List.mem_cons_self
  have insideA : e < (fA).blocks.val.length := by rw [absorbed_length, ← spliced.length]; exact inside
  have at0 := motionPc_at (g := fA) (out := out) (base := base) spliced.unique (i := 0) insideA
    (Nat.zero_le _) member
  rw [Nat.add_zero] at at0
  rw [at0, own]
  simp [chainOffset]

/-- The `Jump` that ends a non-last chain block lands where the next
block's first instruction moved. -/
theorem motionPc_next (spliced : Spliced fs preds out.blocks chains) (base : Nat) {r c d : Nat}
    {l₁ l₂ : List Nat} (split : chains r = l₁ ++ c :: d :: l₂) {blkA : ssa.SsaBlock}
    (atC : (fA).blocks.val[c]? = some blkA) :
    motionPc fA out chains base (blockPc fA base c + blkA.instrs.val.length) =
      motionPc fA out chains base (blockPc fA base d) := by
  have memberC : c ∈ chains r := by rw [split]; simp
  have memberD : d ∈ chains r := by rw [split]; simp
  have insideD : d < (fA).blocks.val.length := by
    rw [absorbed_length]; exact (spliced.inside r d memberD).2
  obtain ⟨insideC, sameC⟩ := List.getElem?_eq_some_iff.mp atC
  have atC' := motionPc_at (g := fA) (out := out) (base := base) spliced.unique insideC
    (by rw [sameC]) memberC
  have atD := motionPc_at (g := fA) (out := out) (base := base) spliced.unique (i := 0) insideD
    (Nat.zero_le _) memberD
  simp only [Nat.add_zero] at atD
  rw [atC', atD]
  have distinct := spliced.distinct r
  rw [split] at distinct ⊢
  rw [chainOffset_next (rowWidth fA) l₁ c d l₂ distinct]
  have width : rowWidth fA c = blkA.instrs.val.length := by
    simp [rowWidth, sourceInstrs, atC]
  rw [width, Nat.add_assoc]

/-- Inside a chain, the follower of a block is absorbed. -/
theorem Spliced.follower_absorbed {g : ssa.SsaFunction} {rows' : alloc.vec.Vec ssa.SsaBlock}
    (held : Spliced g preds rows' chains) {r c d : Nat} {l₁ l₂ : List Nat}
    (split : chains r = l₁ ++ c :: d :: l₂) : chains d = [] := by
  have memberD : d ∈ chains r := by rw [split]; simp
  apply held.member_absorbed memberD
  rintro rfl
  have rInside := (held.inside d d memberD).1
  obtain ⟨row, atRow⟩ : ∃ row, rows'.val[d]? = some row :=
    ⟨_, List.getElem?_eq_getElem (held.length ▸ rInside)⟩
  rcases held.shape d row atRow with ⟨empty, _⟩ | ⟨rest, _, _, _, own, _⟩
  · rw [empty] at memberD; cases memberD
  have distinct := held.distinct d
  rw [own] at split distinct
  cases l₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at split
    obtain ⟨rfl, rfl⟩ := split
    simp at distinct
  | cons x l₁ =>
    simp only [List.cons_append, List.cons.injEq] at split
    obtain ⟨rfl, rfl⟩ := split
    simp at distinct

/-- The hidden `Jump` of `f_A`: a non-last chain block ends in an argument-free
`Jump` to its follower. -/
theorem motion_hidden_jump (spliced : Spliced fs preds out.blocks chains) {r c d : Nat}
    {l₁ l₂ : List Nat} (split : chains r = l₁ ++ c :: d :: l₂) :
    ∃ (blkA : ssa.SsaBlock) (target : ssa.BlockId), (fA).blocks.val[c]? = some blkA ∧
      target.val = d ∧ blkA.term = .Jump target (alloc.vec.Vec.new _) ∧
      ∀ base entry link, CoreToFullSsa.term fA base entry (fun _ => none) blkA.term link =
        some (.condBr (.constant (.bool true)) ⟨blockPc fA base d, []⟩ ⟨blockPc fA base d, []⟩) := by
  have linked := spliced.links r
  rw [split] at linked
  obtain ⟨blk, target, args, atC, jump, named, _⟩ :=
    List.isChain_iff_forall_rel_of_append_cons_cons.mp linked rfl
  have gone : chains d = [] := spliced.follower_absorbed split
  have absorbedD : absorbed chains target.val = true := by simp [absorbed, named, gone]
  have memberD : d ∈ chains r := by rw [split]; simp
  have insideD := (spliced.inside r d memberD).2
  obtain ⟨blkD, atD⟩ : ∃ blkD, fs.blocks.val[d]? = some blkD := ⟨_, List.getElem?_eq_getElem insideD⟩
  have atA : (fA).blocks.val[c]? = some (dropBlock chains c blk) := by
    change (dropBlocks chains fs.blocks).val[c]? = _
    rw [dropBlocks_at, atC, Option.map_some]
  have atAD : (fA).blocks.val[d]? = some (dropBlock chains d blkD) := by
    change (dropBlocks chains fs.blocks).val[d]? = _
    rw [dropBlocks_at, atD, Option.map_some]
  have absorbedD' : absorbed chains d = true := by simp [absorbed, gone]
  refine ⟨_, target, atA, named, ?_, ?_⟩
  · simp only [dropBlock, jump, dropTerm, absorbedD, ite_true]
  · intro base entry link
    simp [dropBlock, jump, dropTerm, CoreToFullSsa.term, CoreToFullSsa.edge, named, atAD, absorbedD']

/-- An edge into a kept row moves to that row's output PC. -/
theorem motion_edge (spliced : Spliced fs preds out.blocks chains) (base : Nat) (entry : List ssa.ValId)
    {d : ssa.BlockId} (args : List ssa.ValId) (kept : d.val < (fA).blocks.val.length → chains d.val ≠ []) :
    CoreToFullSsa.edge out base entry d args =
      (CoreToFullSsa.edge fA base entry d args).map (moveEdge (motionPc fA out chains base)) := by
  unfold CoreToFullSsa.edge
  have params := motion_params spliced d.val
  cases atO : out.blocks.val[d.val]? <;> cases atA : (fA).blocks.val[d.val]? <;>
    simp only [atO, atA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at params
  · rfl
  · have inside := (List.getElem?_eq_some_iff.mp atA).1
    simp only [Option.bind_eq_bind, Option.bind_some, params]
    split
    · simp [moveEdge, motionPc_head spliced base inside (kept inside)]
    · rfl

/-- A side exit into a kept row moves to that row's output PC. -/
theorem motion_continuation (spliced : Spliced fs preds out.blocks chains) (base : Nat)
    {e : ssa.BlockId} (kept : e.val < (fA).blocks.val.length → chains e.val ≠ []) :
    FullPassSound.Gvn.referenceContinuation out base (some e) =
      (FullPassSound.Gvn.referenceContinuation fA base (some e)).map
        (Option.map (motionPc fA out chains base)) := by
  unfold FullPassSound.Gvn.referenceContinuation
  change (do
      let row ← out.blocks.val[e.val]?
      if row.params.val.isEmpty then some (some (blockPc out base e.val)) else none) =
    (do
      let row ← (fA).blocks.val[e.val]?
      if row.params.val.isEmpty then some (some (blockPc fA base e.val)) else none).map _
  have params := motion_params spliced e.val
  cases atO : out.blocks.val[e.val]? <;> cases atA : (fA).blocks.val[e.val]? <;>
    simp only [atO, atA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at params
  · rfl
  · have inside := (List.getElem?_eq_some_iff.mp atA).1
    simp only [Option.bind_eq_bind, Option.bind_some, params]
    split
    · simp [motionPc_head spliced base inside (kept inside)]
    · rfl

/-- A `Jump` past the last row lowers nowhere. -/
theorem term_jump_outside {g : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {d : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (outside : g.blocks.val.length ≤ d.val) :
    CoreToFullSsa.term g base entry resolve (.Jump d args) link = none := by
  simp [CoreToFullSsa.term, CoreToFullSsa.edge, List.getElem?_eq_none outside]

/-- A `Jump` into a kept row moves to that row's output PC. -/
theorem motion_jump_lowering (spliced : Spliced fs preds out.blocks chains) (base : Nat)
    (entry : List ssa.ValId) (resolve : ssa.FuncId → Option Nat) (link newLink : CoreToFullSsa.Link)
    {d : ssa.BlockId} (args : alloc.vec.Vec ssa.ValId)
    (kept : d.val < (fA).blocks.val.length → chains d.val ≠ []) :
    CoreToFullSsa.term out base entry resolve (.Jump d args) newLink =
      (CoreToFullSsa.term fA base entry resolve (.Jump d args) link).map
        (moveTerm (motionPc fA out chains base)) := by
  simp only [CoreToFullSsa.term]
  rw [motion_edge spliced base entry _ kept]
  cases CoreToFullSsa.edge fA base entry d args.val <;> rfl

/-- A `Branch` into kept rows moves to their output PCs. -/
theorem motion_branch_lowering (spliced : Spliced fs preds out.blocks chains) (base : Nat)
    (entry : List ssa.ValId) (resolve : ssa.FuncId → Option Nat) (link newLink : CoreToFullSsa.Link)
    {cond : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (kept : ∀ d ∈ [yes, no], d.val < (fA).blocks.val.length → chains d.val ≠ []) :
    CoreToFullSsa.term out base entry resolve (.Branch cond yes ys no ns) newLink =
      (CoreToFullSsa.term fA base entry resolve (.Branch cond yes ys no ns) link).map
        (moveTerm (motionPc fA out chains base)) := by
  simp only [CoreToFullSsa.term]
  rw [motion_edge spliced base entry _ (kept yes (by simp)), motion_edge spliced base entry _ (kept no (by simp))]
  cases CoreToFullSsa.edge fA base entry yes ys.val <;> cases CoreToFullSsa.edge fA base entry no ns.val <;> rfl

end Code

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
