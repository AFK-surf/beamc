import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksMotionCode
/-
  The whole lowered program after a merge, relative to `f_A`.

  Only the PCs of `f_A` move. Every other function keeps its place and its
  code, and every function entry, local call target, closure entry and export
  entry is a placed function base, which `motionPc` fixes.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout placeFunctions)

/-- The program-wide PC map of the merge: `motionPc` in the module of `f`. -/
def motionPoint (moduleAtom : Nat) (pc : Nat → Nat) (m p : Nat) : Nat :=
  if m = moduleAtom then pc p else p

section Outside

variable {g out : ssa.SsaFunction} {chains : Nat → List Nat} {base : Nat}

/-- A PC outside the function does not move. -/
theorem motionPc_outside {pc : Nat} (outside : pc < base ∨ blockPc g base g.blocks.val.length ≤ pc) :
    motionPc g out chains base pc = pc := by
  unfold motionPc
  rw [dif_neg]
  rintro ⟨⟨c, i, r⟩, ⟨inside, within, at_⟩, _⟩
  change c < g.blocks.val.length at inside
  change pc = blockPc g base c + i at at_
  change i ≤ (g.blocks.val[c]'inside).instrs.val.length at within
  have low : base ≤ blockPc g base c := by rw [FullPassSound.reference_blockPc_add_base]; omega
  have high := blockPc_gap g base (j := g.blocks.val.length) inside (Nat.le_refl _) inside
  omega

end Outside

theorem forall₂_member {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ r xs ys) {x : α} (found : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction paired with
  | nil => cases found
  | @cons a b _ _ head _ ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨b, List.mem_cons_self, head⟩
    · obtain ⟨y, member, related⟩ := ih later
      exact ⟨y, List.mem_cons_of_mem _ member, related⟩

theorem forall₂_member_right {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ r xs ys) {y : β} (found : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction paired with
  | nil => cases found
  | @cons a b _ _ head _ ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨a, List.mem_cons_self, head⟩
    · obtain ⟨x, member, related⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ member, related⟩

theorem moduleLayout_member {p : ssa.SsaProgram} {m : Nat} {g : ssa.SsaFunction} {b : Nat}
    (located : (g, b) ∈ moduleLayout p m) : g ∈ p.functions.val ∧ g.mod_atom.val = m := by
  change (g, b) ∈ placeFunctions (p.functions.val.filter (fun f => f.mod_atom.val == m)) 0 at located
  have member := List.mem_filter.mp (CoreToFullSsa.placeFunctions_fst_mem located)
  exact ⟨member.1, beq_iff_eq.mp member.2⟩

/-- A function lowered against two linker tables that agree by the identity
has the same code in both programs. -/
theorem identical_code {source target : Program} {g : ssa.SsaFunction} {base : Nat}
    {link newLink : CoreToFullSsa.Link} (moved : ReferenceLinkRelocation (fun _ => id) g g link newLink)
    (before : ReferenceFunctionCode source g base) (after : ReferenceFunctionCode target g base)
    (resolveBefore : before.resolve = fun _ => none) (resolveAfter : after.resolve = fun _ => none)
    (linkBefore : before.link = link) (linkAfter : after.link = newLink)
    {pc : Nat} (inside : before.cfg.contains pc) :
    (target.blocks g.mod_atom.val)[pc]? = (source.blocks g.mod_atom.val)[pc]? := by
  have relocation : ReferenceRelocation (fun _ => id) g g base base link newLink :=
    ⟨moved.moduleAtom, rfl, fun _ => rfl, fun _ _ => rfl, moved.callees, moved.exports, moved.closures,
      moved.literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  have entry : after.entry = before.entry := Option.some.inj (after.entryRead.symm.trans before.entryRead)
  obtain ⟨blk, read, located⟩ := before.instruction_location inside
  rw [read]
  cases located with
  | instruction row column b instruction actual rowAt columnAt position lowered =>
    obtain ⟨actual', placed, decoded⟩ := after.instruction_at rowAt columnAt
    rw [linkAfter, entry, relocation.instruction, ← linkBefore, lowered] at decoded
    rw [position, placed]
    simpa [rewriteBlock_identity] using decoded.symm
  | terminator row b term rowAt position lowered =>
    obtain ⟨term', placed, decoded⟩ := after.terminator_at rowAt
    have relocated := relocation.terminator before.entry.params.val b.term
    rw [resolveBefore, linkBefore] at lowered
    rw [resolveAfter, linkAfter, entry] at decoded
    rw [decoded, lowered] at relocated
    simp only [Option.map_some, rewriteBlock_identity, Option.some.injEq] at relocated
    rw [position, placed, relocated]

theorem identity_closures (funs : FunEntries) : PcLayout.closures (fun _ => id) funs = funs := by
  funext m n
  unfold PcLayout.closures
  cases funs m n <;> rfl

/-- The local call targets of a block are fixed by a PC map. -/
def CallsFixed (pc : Nat → Nat → Nat) (m : Nat) : Block → Prop
  | .control (.callDirect target ..) | .control (.callWorker target ..) => pc m target = target
  | .ext _ => False
  | _ => True

/-- The local control targets of a block are fixed by a PC map. -/
def TargetsFixed (pc : Nat → Nat → Nat) (m : Nat) : Block → Prop
  | .prim body => ∀ exit, body.failBlock = some exit → pc m exit = exit
  | .control (.condBr _ yes no) => pc m yes.target = yes.target ∧ pc m no.target = no.target
  | _ => True

/-- The code of `f_A`'s program reads its local call targets from placed entries. -/
theorem lowered_direct_entry {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some program) {m pc : Nat} {blk : Block}
    (read : (program.blocks m)[pc]? = some blk) : DirectEntry core m blk := by
  obtain ⟨g, b, code, _, moduleG, _, resolve, link, low, atOffset⟩ := linked_reference_pc_origin lowered read
  have contains : code.cfg.contains pc := by
    change b ≤ pc ∧ pc < b + code.compiled.size
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  obtain ⟨blk', read', located⟩ := code.instruction_location contains
  rw [moduleG, read] at read'
  cases Option.some.inj read'
  exact moduleG ▸ located.direct_entry link resolve

section Program

variable {input : ssa.SsaProgram} {fi : Usize} {f fs out : ssa.SsaFunction} {chains : Nat → List Nat}
  {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock} {resolved : Slice ssa.ValId}

local notation "fA" => absorbedFunction chains fs

/-- Every function placement of the replacement `f_A → output` keeps its
place, except the selected one, which holds `f_A` and then the output. -/
theorem motion_placement (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {x y : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement (motionReplacement (chains := chains) sourceAt sameHeader outHeader) x y)
    {base : Nat} (based : (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase = base) :
    (x = (fA, base) ∧ y = (out, base)) ∨
      (y = x ∧ (x.1.mod_atom.val ≠ (fA).mod_atom.val ∨ blockPc x.1 x.2 x.1.blocks.val.length ≤ base ∨
        blockPc fA base (fA).blocks.val.length ≤ x.2)) := by
  subst based
  cases paired with
  | otherModule other => exact .inr ⟨rfl, .inl other⟩
  | before prior => exact .inr ⟨rfl, .inr (.inl prior)⟩
  | @after g b _ later =>
    refine .inr ⟨?_, .inr (.inr later)⟩
    have same := motion_end spliced (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase
    change blockPc (absorbedFunction chains fs) _ (absorbedFunction chains fs).blocks.val.length ≤ b at later
    show (g, blockPc out _ out.blocks.val.length +
      (b - blockPc (absorbedFunction chains fs) _ (absorbedFunction chains fs).blocks.val.length)) = (g, b)
    rw [same]
    congr 1
    omega
  | selected => exact .inl ⟨rfl, rfl⟩

/-- The base of `f_A` does not move. -/
theorem motionPc_base (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs preds out.blocks chains)
    (base : Nat) : motionPc fA out chains base base = base := by
  by_cases entry : 0 < (fA).blocks.val.length
  · have kept : chains 0 ≠ [] := by
      have inside : 0 < f.blocks.val.length := by rwa [absorbed_length, rewritten.1] at entry
      have := held.entry_kept counted inside
      intro gone
      simp [absorbed, gone] at this
    have head := motionPc_head spliced base entry kept
    simpa [blockPc] using head
  · apply motionPc_outside (.inr ?_)
    have empty : (fA).blocks.val.length = 0 := by omega
    simp [blockPc, empty]

/-- Every placed function base of the program with `f_A` in place is fixed. -/
theorem motion_entry_fixed (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {point : Point}
    (entry : ReferenceEntry (absorbedProgram input fi chains fs) point)
    {base : Nat} (based : (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase = base) :
    motionPoint (fA).mod_atom.val (motionPc fA out chains base) point.modAtom point.pc = point.pc := by
  obtain ⟨g, located⟩ := entry
  have inModule := (moduleLayout_member located).2
  obtain ⟨y, _, paired⟩ := forall₂_member
    ((motionReplacement (chains := chains) sourceAt sameHeader outHeader).located_functions point.modAtom) located
  unfold motionPoint
  split
  · rename_i sameModule
    rcases motion_placement sourceAt sameHeader outHeader spliced paired based with ⟨same, _⟩ | ⟨_, where_⟩
    · rw [(Prod.mk.inj same).2]
      exact motionPc_base held counted rewritten spliced _
    · rcases where_ with other | before | after
      · exact (other (inModule.trans sameModule)).elim
      · have low : point.pc ≤ blockPc g point.pc g.blocks.val.length := by
          rw [FullPassSound.reference_blockPc_add_base]; omega
        change blockPc g point.pc g.blocks.val.length ≤ base at before
        rcases Nat.lt_or_ge point.pc base with smaller | equal
        · exact motionPc_outside (.inl smaller)
        · have : point.pc = base := by omega
          rw [this]
          exact motionPc_base held counted rewritten spliced _
      · exact motionPc_outside (.inr after)
  · rfl

/-- The linker tables of the two programs agree by the identity for every
function. -/
theorem motion_program_link (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA)
    (g : ssa.SsaFunction) :
    ReferenceLinkRelocation (fun _ => id) g g
      (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs))
      (CoreToFullSsa.programLink (funIndex := none) (mergedProgram input fi out)) := by
  let run := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  have relocates := motion_relocates sourceAt sameHeader outHeader spliced
  refine ⟨rfl, run.linked_callee relocates, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [motion_closures sourceAt sameHeader outHeader spliced lowered]
  exact PcLayout.closure_signatures _ _

/-- The calls, closures and exports of the program with `f_A` in place
enter placed functions, so the merge does not move them. -/
theorem motion_calls_fixed (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA : Program}
    (afterA : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA)
    {base : Nat} (based : (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase = base)
    {m pc : Nat} {blk : Block} (read : (sourceA.blocks m)[pc]? = some blk) :
    CallsFixed (motionPoint (fA).mod_atom.val (motionPc fA out chains base)) m blk := by
  have direct := lowered_direct_entry afterA read
  have fixed (target : Nat) (entry : ReferenceEntry (absorbedProgram input fi chains fs) ⟨m, target⟩) :=
    motion_entry_fixed held counted rewritten sourceAt sameHeader outHeader spliced entry based
  cases blk with
  | ext _ => first
    | exact False.elim (Gvn.reference_code_shape afterA read)
    | exact False.elim (FullPassSound.Gvn.reference_code_shape afterA read)
  | prim => trivial
  | control term =>
    cases term
    case callDirect target _ _ => exact fixed target direct
    case callWorker target _ _ _ => exact fixed target direct
    all_goals trivial

/-- Outside the PCs of `f_A`, the code stays within its own function, so the
merge does not move its failure exits and branch targets. -/
theorem motion_outside_targets (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA : Program}
    (afterA : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA)
    {base : Nat} (based : (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase = base)
    {m pc : Nat} {blk : Block}
    (outside : ¬ (m = (fA).mod_atom.val ∧ base ≤ pc ∧ pc < blockPc fA base (fA).blocks.val.length))
    (read : (sourceA.blocks m)[pc]? = some blk) :
    TargetsFixed (motionPoint (fA).mod_atom.val (motionPc fA out chains base)) m blk := by
  let run := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  obtain ⟨g, b, code, _, moduleG, located, _, _, low, atOffset⟩ := linked_reference_pc_origin afterA read
  obtain ⟨y, _, paired⟩ := forall₂_member (run.located_functions m) located
  have contains : code.cfg.contains pc := by
    change b ≤ pc ∧ pc < b + code.compiled.size
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  -- Every successor stays in the placed function, which lies outside `f_A`.
  have fixed (next : Nat) (writes : List Nat) (edge : code.cfg.edge pc next writes) :
      motionPoint (fA).mod_atom.val (motionPc fA out chains base) m next = next := by
    have within := code.closed.successor contains edge
    change b ≤ next ∧ next < b + code.compiled.size at within
    rw [← code.end_pc] at within
    unfold motionPoint
    split
    · rename_i sameModule
      rcases motion_placement sourceAt sameHeader outHeader spliced paired based with ⟨same, _⟩ | ⟨_, where_⟩
      · obtain ⟨sameG, sameB⟩ := Prod.mk.inj same
        rw [sameG, sameB] at within
        have bound : pc < blockPc fA base (fA).blocks.val.length := by
          rw [← sameG, ← sameB, code.end_pc]
          have := (Array.getElem?_eq_some_iff.mp atOffset).1
          omega
        rw [sameB] at low
        exact (outside ⟨sameModule, low, bound⟩).elim
      · rcases where_ with other | before | after
        · exact (other (moduleG.trans sameModule)).elim
        · exact motionPc_outside (.inl (by change blockPc g b g.blocks.val.length ≤ base at before; omega))
        · exact motionPc_outside (.inr (by change _ ≤ b at after; omega))
    · rfl
  have successors : code.cfg.successors pc = match (sourceA.blocks m)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control term) => controlSuccessors pc [] term
      | some (.ext body) => extSuccessors pc [] body := by
    rw [← moduleG]
    rfl
  rw [read] at successors
  cases blk with
  | ext _ => first
    | exact False.elim (Gvn.reference_code_shape afterA read)
    | exact False.elim (FullPassSound.Gvn.reference_code_shape afterA read)
  | prim body =>
    intro exit failing
    apply fixed exit []
    change (exit, []) ∈ code.cfg.successors pc
    rw [successors]
    simp [primitiveSuccessors, failing]
  | control term =>
    cases term
    case condBr condition yes no =>
      refine ⟨fixed yes.target (yes.arguments.map Prod.fst) ?_, fixed no.target (no.arguments.map Prod.fst) ?_⟩ <;>
        (change (_, _) ∈ code.cfg.successors pc; rw [successors]; simp [controlSuccessors])
    all_goals trivial

/-- Outside the PCs of `f_A`, the two programs have the same code. -/
theorem motion_outside_code (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA targetOut : Program}
    (afterA : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA)
    (afterOut : CoreToFullSsa.program (funIndex := none) (mergedProgram input fi out) external = some targetOut)
    {base : Nat} (based : (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase = base)
    {m pc : Nat}
    (outside : ¬ (m = (fA).mod_atom.val ∧ base ≤ pc ∧ pc < blockPc fA base (fA).blocks.val.length)) :
    (targetOut.blocks m)[pc]? = (sourceA.blocks m)[pc]? := by
  let run := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  have sameEnd := motion_end spliced base
  -- The unchanged placements of either program carry the same code.
  have unchanged {g : ssa.SsaFunction} {b : Nat} (inA : (g, b) ∈ moduleLayout (absorbedProgram input fi chains fs) m)
      (inOut : (g, b) ∈ moduleLayout (mergedProgram input fi out) m)
      (inside : b ≤ pc ∧ pc < blockPc g b g.blocks.val.length) :
      (targetOut.blocks m)[pc]? = (sourceA.blocks m)[pc]? := by
    obtain ⟨memberA, moduleA⟩ := moduleLayout_member inA
    obtain ⟨memberOut, _⟩ := moduleLayout_member inOut
    obtain ⟨codeA, resolveA, linkA⟩ := linked_reference_function_at afterA memberA (moduleA ▸ inA)
    obtain ⟨codeOut, resolveOut, linkOut⟩ := linked_reference_function_at afterOut memberOut (moduleA ▸ inOut)
    have contains : codeA.cfg.contains pc := by
      change b ≤ pc ∧ pc < b + codeA.compiled.size
      rw [← codeA.end_pc]
      exact inside
    rw [← moduleA]
    exact identical_code (motion_program_link sourceAt sameHeader outHeader spliced afterA g) codeA codeOut
      resolveA resolveOut linkA linkOut contains
  cases readA : (sourceA.blocks m)[pc]? with
  | some blk =>
    obtain ⟨g, b, code, _, moduleG, located, _, _, low, atOffset⟩ := linked_reference_pc_origin afterA readA
    obtain ⟨y, inOut, paired⟩ := forall₂_member (run.located_functions m) located
    have bound : pc < blockPc g b g.blocks.val.length := by
      rw [code.end_pc]
      have := (Array.getElem?_eq_some_iff.mp atOffset).1
      omega
    rcases motion_placement sourceAt sameHeader outHeader spliced paired based with ⟨same, _⟩ | ⟨rfl, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (outside ⟨moduleG.symm, low, bound⟩).elim
    · rw [← readA]
      exact unchanged located inOut ⟨low, bound⟩
  | none =>
    cases readOut : (targetOut.blocks m)[pc]? with
    | none => rfl
    | some blk =>
      obtain ⟨g, b, code, _, moduleG, located, _, _, low, atOffset⟩ := linked_reference_pc_origin afterOut readOut
      obtain ⟨x, inA, paired⟩ := forall₂_member_right (run.located_functions m) located
      have bound : pc < blockPc g b g.blocks.val.length := by
        rw [code.end_pc]
        have := (Array.getElem?_eq_some_iff.mp atOffset).1
        omega
      rcases motion_placement sourceAt sameHeader outHeader spliced paired based with ⟨_, same⟩ | ⟨rfl, _⟩
      · obtain ⟨sameG, sameB⟩ := Prod.mk.inj same
        rw [sameG, sameB, sameEnd] at bound
        rw [sameB] at low
        have moduleOut : out.mod_atom.val = (fA).mod_atom.val := by
          rw [outHeader, sameHeader]; rfl
        rw [sameG] at moduleG
        exact (outside ⟨moduleG.symm.trans moduleOut, low, bound⟩).elim
      · rw [← readOut, ← readA]
        exact (unchanged inA located ⟨low, bound⟩)

end Program

/-- The lowered program with the merge output in place, relative to the one
with `f_A` in place: the code at the moved PCs of `f_A`, the same code
elsewhere, and the same tables, whose entries do not move. -/
structure MotionProgram (source target : Program) (fA out : ssa.SsaFunction) (chains : Nat → List Nat)
    (base : Nat) : Prop where
  code : MotionCode source target fA out chains base
  outside : ∀ m pc : Nat, ¬ (m = fA.mod_atom.val ∧ base ≤ pc ∧ pc < blockPc fA base fA.blocks.val.length) →
    (target.blocks m)[pc]? = (source.blocks m)[pc]?
  inside : ∀ pc : Nat, base ≤ pc → pc < blockPc fA base fA.blocks.val.length →
    ∃ (c i : Nat) (blkA : ssa.SsaBlock), fA.blocks.val[c]? = some blkA ∧ i ≤ blkA.instrs.val.length ∧
      pc = blockPc fA base c + i
  calls : ∀ (m pc : Nat) (blk : Block), (source.blocks m)[pc]? = some blk →
    CallsFixed (motionPoint fA.mod_atom.val (motionPc fA out chains base)) m blk
  closures : ∀ (m i : Nat) (entry : LocalFunEntry), source.funs m i = some entry →
    motionPoint fA.mod_atom.val (motionPc fA out chains base) m entry.pc = entry.pc
  exports : ∀ m n arity pc : Nat, source.exports m n arity = .function pc →
    motionPoint fA.mod_atom.val (motionPc fA out chains base) m pc = pc
  sameExports : target.exports = source.exports
  sameFuns : target.funs = source.funs
  sameAtoms : target.atomTable = source.atomTable
  baseFixed : motionPc fA out chains base base = base
  shape : ∀ (m pc : Nat) (blk : Block), (source.blocks m)[pc]? = some blk → ReferenceBlock blk
  targets : ∀ (m pc : Nat) (blk : Block),
    ¬ (m = fA.mod_atom.val ∧ base ≤ pc ∧ pc < blockPc fA base fA.blocks.val.length) →
    (source.blocks m)[pc]? = some blk → TargetsFixed (motionPoint fA.mod_atom.val (motionPc fA out chains base)) m blk
  cover : ∀ c, c < fA.blocks.val.length → ∃ r, c ∈ chains r
  distinct : ∀ r, (chains r).Nodup
  unique : ∀ c r r', c ∈ chains r → c ∈ chains r' → r = r'
  rows : ∀ r c, c ∈ chains r → ∃ row, out.blocks.val[r]? = some row
  members : ∀ r c, c ∈ chains r → c < fA.blocks.val.length

/-- The two lowered programs around the code motion of a merge, for given
chains of the plan and the substituted source. -/
theorem merge_motion_program {World : Type} {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (plan : MergeBlocks.Output f output count)
    {chains : Nat → List Nat} (held : Spliced f plan.preds plan.rows chains)
    {fs : ssa.SsaFunction} {resolved : Slice ssa.ValId}
    (applied : opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved))
    (own : opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved))
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs plan.preds output.blocks chains)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    ∃ (targetA targetOut : Program) (base : Nat),
      CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some targetA ∧
      CoreToFullSsa.program (funIndex := none) (mergedProgram input fi output) external = some targetOut ∧
      MotionProgram targetA targetOut (absorbedFunction chains fs) output chains base := by
  have sameHeader := (RewriteSubst.apply_subst_rows own).2.1
  have outHeader : output = { f with blocks := output.blocks } := (RewriteSubst.apply_subst_rows applied).2.1
  -- `f → f_A`: the program with `f_A` in place lowers, with the same exports.
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  have still (m pc : Nat) : edit.pcLayout m pc = pc := FunctionEdit.pcLayout_all edit rfl m pc
  have sameExternal : edit.pcLayout.exports external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> simp [still]
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit.selected_locations.1
  have aliases := (merge_resolved_aliases code accepted fits edgesFit run plan runtime applied).1
  obtain ⟨body, lowered⟩ := absorbed_function_lowering held plan.predCounts sourceAt sameHeader rewritten
    code resolve link (fun change => (aliases.rewrite_operand change).1)
  obtain ⟨targetA, afterA⟩ := reference_program_after_edit edit before
    (absorbed_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  rw [sameExternal] at afterA
  have entriesA : ReferenceExternalEntries (absorbedProgram input fi chains fs) external := by
    intro m n a pc found
    obtain ⟨g, located⟩ := entries m n a pc found
    obtain ⟨⟨g', pc'⟩, inA, paired⟩ := forall₂_member (edit.located_functions m) located
    have moved : pc' = pc := (FunctionPlacement.entry (run := edit) paired).trans (by
      change edit.pcLayout g.mod_atom.val pc = pc
      exact still _ pc)
    exact ⟨g', moved ▸ inA⟩
  -- `f_A → output`: the program with the output in place lowers.
  let motion := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  have relocates := motion_relocates sourceAt sameHeader outHeader spliced
  have moved := motion_link_relocation sourceAt sameHeader outHeader spliced afterA
  have closures := motion_closures sourceAt sameHeader outHeader spliced afterA
  obtain ⟨codeA, resolveA, linkA⟩ := linked_reference_function_at afterA
    (List.mem_of_getElem? motion.sourceAt) motion.selected_locations.1
  have types : output.val_types = (absorbedFunction chains fs).val_types := by
    rw [outHeader, sameHeader]; rfl
  obtain ⟨bodyOut, loweredOut⟩ := motion_function_lowering held plan.predCounts rewritten spliced types codeA
    resolveA (linkA ▸ moved)
  obtain ⟨targetOut, afterOut⟩ := reference_program_after_replacement motion relocates
    (fun {_ _ _} paired _ _ => by cases relocates _ _ paired; rfl) afterA closures ⟨bodyOut, loweredOut⟩
  have tables := motion.reference_tables relocates closures afterA afterOut
  rw [identity_exports] at afterOut tables
  rw [identity_closures] at tables
  have outAt : (mergedProgram input fi output).functions.val[fi.val]? = some output := by
    have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  obtain ⟨codeOut, resolveOut, linkOut⟩ := linked_reference_function_at afterOut
    (List.mem_of_getElem? outAt) motion.selected_locations.2
  have fixed {point : Point} (entry : ReferenceEntry (absorbedProgram input fi chains fs) point) :=
    motion_entry_fixed held plan.predCounts rewritten sourceAt sameHeader outHeader spliced entry rfl
  refine ⟨targetA, targetOut, motion.referenceBase, afterA, afterOut,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, tables.1, tables.2.1, tables.2.2,
      motionPc_base held plan.predCounts rewritten spliced _,
      fun _ _ _ read => reference_code_shape afterA read,
      fun _ _ _ outside read => motion_outside_targets sourceAt sameHeader outHeader spliced afterA rfl outside read,
      fun c inside => spliced.cover c (absorbed_length (chains := chains) ▸ inside), spliced.distinct,
      spliced.unique, fun r c member => ?_,
      fun r c member => by rw [absorbed_length]; exact (spliced.inside r c member).2⟩⟩
  · exact motion_code held plan.predCounts rewritten spliced types codeA resolveA codeOut resolveOut
      (by rw [linkA, linkOut]; exact moved)
  · intro m pc outside
    exact motion_outside_code sourceAt sameHeader outHeader spliced afterA afterOut rfl outside
  · intro pc low high
    have contains : codeA.cfg.contains pc := by
      change _ ≤ pc ∧ pc < _ + codeA.compiled.size
      rw [← codeA.end_pc]
      exact ⟨low, high⟩
    obtain ⟨_, _, located⟩ := codeA.instruction_location contains
    cases located with
    | instruction row column b _ _ rowAt columnAt position _ =>
      exact ⟨row, column, b, rowAt, Nat.le_of_lt (List.getElem?_eq_some_iff.mp columnAt).1, position⟩
    | terminator row b _ rowAt position _ => exact ⟨row, b.instrs.val.length, b, rowAt, Nat.le_refl _, position⟩
  · intro m pc blk read
    exact motion_calls_fixed held plan.predCounts rewritten sourceAt sameHeader outHeader spliced afterA rfl read
  · intro m i entry lookup
    exact fixed (linked_reference_closure_entry afterA lookup)
  · intro m n arity pc lookup
    exact fixed (linked_reference_function_entry afterA entriesA lookup)
  · have inside := (spliced.inside r c member).1
    rw [← spliced.length] at inside
    exact ⟨_, List.getElem?_eq_getElem inside⟩

/-- **Code motion of a merge.** A splicing production run of `merge_blocks`
on a function of a lowered program yields `f_A` and the output side by side:
the program with `f_A` in place and the program with the output in place
both lower with the source's own export resolver, and `MotionProgram` relates
them. -/
theorem merge_blocks_motion {World : Type} {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId) (targetA targetOut : Program) (base : Nat),
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced fs plan.preds output.blocks chains ∧
      CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some targetA ∧
      CoreToFullSsa.program (funIndex := none) (mergedProgram input fi output) external = some targetOut ∧
      MotionProgram targetA targetOut (absorbedFunction chains fs) output chains base := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, fs, resolved, applied, own, held, rewritten, spliced⟩ := merge_substituted_source plan merged
  obtain ⟨targetA, targetOut, base, afterA, afterOut, program⟩ := merge_motion_program run plan held applied own
    rewritten spliced sourceAt before entries accepted fits edgesFit runtime
  exact ⟨plan, chains, fs, resolved, targetA, targetOut, base, own, spliced, afterA, afterOut, program⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
