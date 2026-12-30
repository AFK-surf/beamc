import BeamcProofs.Opt.Extracted.RelocatedCodeRegion
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Opt.Extracted.TcoStepCore

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open TcoConcrete.TcoEnv (blockPc_strict_mono blockPc_succ)
open BeamcProofs.Ssa (termTargets)
open private rewriteControl rewriteEdge from BeamcProofs.Opt.FullPassSound.Layout

private def containsPc (f : ssa.SsaFunction) (base pc index : Nat) : Prop :=
  ∃ block, f.blocks.val[index]? = some block ∧
    CoreToFullSsa.blockPc f base index ≤ pc ∧
    pc ≤ CoreToFullSsa.blockPc f base index + block.instrs.val.length

theorem blockPc_after_block {f : ssa.SsaFunction} {base first second : Nat} {block : ssa.SsaBlock}
    (atFirst : f.blocks.val[first]? = some block) (before : first < second)
    (bound : second ≤ f.blocks.val.length) :
    CoreToFullSsa.blockPc f base first + block.instrs.val.length < CoreToFullSsa.blockPc f base second := by
  have next := blockPc_succ f base first atFirst
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt before) with strict | same
  · change first + 1 < second at strict
    have later := blockPc_strict_mono f base strict bound
    omega
  · rw [← same, next]
    omega

/-- Each retained instruction and terminator keeps its offset within the
block selected by the extracted dense map. Other PCs use the fallback. -/
noncomputable def Layout.regionPc {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) : PcLayout := by
  classical
  exact fun m pc =>
    if m = f.mod_atom.val then
      if h : ∃ index, containsPc f base pc index ∧ Reaches layout.graph index then
        match layout.ids.val[h.choose]? with
        | some dense =>
          CoreToFullSsa.blockPc g base dense.val + (pc - CoreToFullSsa.blockPc f base h.choose)
        | none => fallback m pc
      else fallback m pc
    else fallback m pc

theorem Layout.regionPc_offset {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) {index offset : Nat} {dense : U32} {block : ssa.SsaBlock}
    (atBlock : f.blocks.val[index]? = some block) (reach : Reaches layout.graph index)
    (mapped : layout.ids.val[index]? = some dense) (offsetFits : offset ≤ block.instrs.val.length) :
    layout.regionPc base fallback f.mod_atom.val (CoreToFullSsa.blockPc f base index + offset) =
      CoreToFullSsa.blockPc g base dense.val + offset := by
  classical
  let pc := CoreToFullSsa.blockPc f base index + offset
  have found : ∃ other, containsPc f base pc other ∧ Reaches layout.graph other :=
    ⟨index, ⟨block, atBlock, by dsimp [pc]; omega, by dsimp [pc]; omega⟩, reach⟩
  obtain ⟨⟨other, atOther, lower, upper⟩, _⟩ := found.choose_spec
  have chosen : found.choose = index := by
    rcases lt_trichotomy found.choose index with lt | eq | gt
    · have earlier := blockPc_after_block (base := base) atOther lt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atBlock).1)
      dsimp [pc] at upper
      omega
    · exact eq
    · have later := blockPc_after_block (base := base) atBlock gt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atOther).1)
      dsimp [pc] at lower
      omega
  change layout.regionPc base fallback f.mod_atom.val pc = _
  simp only [Layout.regionPc, ite_true, dite_eq_left found, chosen, mapped]
  simp [pc]

theorem Layout.regionPc_entry {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) {index : Nat} {dense : U32} {block : ssa.SsaBlock}
    (atBlock : f.blocks.val[index]? = some block) (reach : Reaches layout.graph index)
    (mapped : layout.ids.val[index]? = some dense) :
    layout.regionPc base fallback f.mod_atom.val (CoreToFullSsa.blockPc f base index) =
      CoreToFullSsa.blockPc g base dense.val := by
  simpa only [Nat.add_zero] using layout.regionPc_offset base fallback atBlock reach mapped (Nat.zero_le _)

theorem Layout.regionPc_other_module {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) {m pc : Nat} (other : m ≠ f.mod_atom.val) :
    layout.regionPc base fallback m pc = fallback m pc := by
  simp only [Layout.regionPc, ite_eq_right other]

theorem Layout.regionPc_of_unretained {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) {m pc : Nat}
    (unretained : ∀ index block, f.blocks.val[index]? = some block →
      CoreToFullSsa.blockPc f base index ≤ pc →
      pc ≤ CoreToFullSsa.blockPc f base index + block.instrs.val.length → ¬ Reaches layout.graph index) :
    layout.regionPc base fallback m pc = fallback m pc := by
  have missing : ¬ ∃ index, containsPc f base pc index ∧ Reaches layout.graph index := by
    rintro ⟨index, ⟨block, atBlock, lo, hi⟩, reach⟩
    exact unretained index block atBlock lo hi reach
  simp only [Layout.regionPc, dite_eq_right missing, ite_self]

/-- A PC outside the edited function uses the module placement's shift. -/
theorem Layout.regionPc_outside {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) {m pc : Nat}
    (outside : m = f.mod_atom.val → pc < base ∨ CoreToFullSsa.blockPc f base f.blocks.val.length ≤ pc) :
    layout.regionPc base fallback m pc = fallback m pc := by
  by_cases same : m = f.mod_atom.val
  · refine layout.regionPc_of_unretained base fallback ?_
    intro index block atBlock lo hi _
    rcases outside same with earlier | later
    · cases index with
      | zero => simp [CoreToFullSsa.blockPc] at lo; omega
      | succ index =>
        have start := CoreToFullSsa.blockPc_pos (base := base) (by omega : 0 < index + 1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atBlock).1)
        omega
    · have separated := blockPc_after_block (base := base) atBlock (List.getElem?_eq_some_iff.mp atBlock).1 le_rfl
      omega
  · exact layout.regionPc_other_module base fallback same

/-- The direction of a jump to another block compares block indices even
when the current PC points into the instruction body. -/
theorem block_before_offset {f : ssa.SsaFunction} {base index dest offset : Nat}
    {block : ssa.SsaBlock} (atBlock : f.blocks.val[index]? = some block)
    (destination : dest < f.blocks.val.length) (offsetFits : offset ≤ block.instrs.val.length) :
    CoreToFullSsa.blockPc f base dest ≤ CoreToFullSsa.blockPc f base index + offset ↔ dest ≤ index := by
  constructor
  · intro ordered
    by_contra later
    have separated := blockPc_after_block (base := base) atBlock (by omega : index < dest) (by omega)
    omega
  · intro before
    rcases Nat.lt_or_eq_of_le before with earlier | rfl
    · have order := blockPc_strict_mono f base earlier
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atBlock).1)
      omega
    · omega

def RegionLocalTerm : ssa.SsaTerm → Prop
  | .Jump .. | .Branch .. | .Return .. | .Unreachable => True
  | _ => False

/-- CoreToFullSsa lowers all four production tail-call forms. -/
def RegionTailTerm : ssa.SsaTerm → Prop
  | .TailCallDirect .. | .TailCallBif .. | .TailCallFun .. | .TailCallApply .. => True
  | _ => False

/-- A retained successor row or a dead suffix lets the layout compute the
next PC required by the relocated call-row check. -/
def RegionTailPosition {f g : ssa.SsaFunction} (layout : Layout f g) (index : Nat) : Prop :=
  (∃ next, f.blocks.val[index + 1]? = some next ∧ Reaches layout.graph (index + 1)) ∨
    ∀ later, index < later → ¬ Reaches layout.graph later

def RegionTerm {f g : ssa.SsaFunction} (layout : Layout f g) (index : Nat) (term : ssa.SsaTerm) :
    Prop :=
  RegionLocalTerm term ∨ (RegionTailTerm term ∧ RegionTailPosition layout index)

def RegionSite {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (source : Program) (point : Point) : Prop :=
  ∃ index block offset,
    point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + offset⟩ ∧
    f.blocks.val[index]? = some block ∧ Reaches layout.graph index ∧
    offset ≤ block.instrs.val.length ∧
    (offset = block.instrs.val.length → RegionTerm layout index block.term) ∧
    (offset < block.instrs.val.length → ∃ body,
      (source.blocks point.modAtom)[point.pc]? = some (.prim body))

private theorem edge_source {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {label : U32} {args : List ssa.ValId} {edge : Edge}
    (lowered : CoreToFullSsa.edge f base entry label args = some edge) :
    ∃ block, f.blocks.val[label.val]? = some block ∧ block.params.val.length = args.length ∧
      edge.target = CoreToFullSsa.blockPc f base label.val := by
  unfold CoreToFullSsa.edge at lowered
  cases atBlock : f.blocks.val[label.val]? with
  | none => simp [atBlock] at lowered
  | some block =>
    by_cases same : block.params.val.length = args.length
    · simp only [atBlock, Option.bind_eq_bind, Option.bind_some, ite_eq_left same,
        Option.pure_def, Option.some.injEq] at lowered
      exact ⟨block, rfl, same, congrArg Edge.target lowered.symm⟩
    · simp [atBlock, same] at lowered

theorem relocated_term {f g : ssa.SsaFunction} (layout : Layout f g)
    (base : Nat) (fallback : PcLayout) (entry : List ssa.ValId)
    {links linkt : CoreToFullSsa.Link} {index : Nat} {original output : ssa.SsaBlock} {dense : U32}
    (bounded : f.blocks.val.length ≤ U32.max)
    (atBlock : f.blocks.val[index]? = some original) (reachable : Reaches layout.graph index)
    (atMap : layout.ids.val[index]? = some dense) (placed : g.blocks.val[dense.val]? = some output)
    (width : output.instrs.val.length = original.instrs.val.length)
    (remapped : ssa.verify.remap_term original.term layout.ids.deref = ok output.term)
    (supported : RegionLocalTerm original.term) {before after : Term}
    (lowerS : CoreToFullSsa.term f base entry (fun _ => none) original.term links = some before)
    (lowerT : CoreToFullSsa.term g base entry (fun _ => none) output.term linkt = some after) :
    .control after = rewriteBlock (layout.regionPc base fallback f.mod_atom.val) id (.control before) ∧
      RelocatedCodeRegion.RowLayout (layout.regionPc base fallback)
        ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + original.instrs.val.length⟩ (.control before) := by
  obtain ⟨outIndex, outBlock, used, outAt, _, checkEdge⟩ := layout.control_site base entry atBlock reachable
  have sameIndex := Option.some.inj (used.symm.trans atMap)
  subst outIndex
  have sameBlock := Option.some.inj (outAt.symm.trans placed)
  subst outBlock
  have relocateEdge {dest : U32} {args : List ssa.ValId} {left : Edge}
      (occurs : dest ∈ termTargets original.term)
      (lowered : CoreToFullSsa.edge f base entry dest args = some left) :
      ∃ newDest, layout.ids.val[dest.val]? = some newDest ∧
        CoreToFullSsa.edge g base entry newDest args =
          some (rewriteEdge (layout.regionPc base fallback f.mod_atom.val) id left) ∧
        (layout.regionPc base fallback f.mod_atom.val left.target ≤
          layout.regionPc base fallback f.mod_atom.val
            (CoreToFullSsa.blockPc f base index + original.instrs.val.length) ↔
          left.target ≤ CoreToFullSsa.blockPc f base index + original.instrs.val.length) := by
    obtain ⟨block, atDest, arity, leftPc⟩ := edge_source lowered
    have destBound := (List.getElem?_eq_some_iff.mp atDest).1
    have range : dest < UScalar.cast .U32 f.blocks.len := by scalar_tac
    have reach := layout.edge_reachable atBlock reachable range (.inr occurs)
    obtain ⟨newDest, oldEdge, newEdge, newAt, oldCode, newCode, argsEq, pcEq, directions⟩ :=
      checkEdge dest block args atDest reach arity
    have sameLeft := Option.some.inj (oldCode.symm.trans lowered)
    subst oldEdge
    have oldMapped : layout.regionPc base fallback f.mod_atom.val left.target =
        CoreToFullSsa.blockPc g base newDest.val := by
      rw [leftPc, layout.regionPc_entry base fallback atDest reach newAt]
    have edges : newEdge = rewriteEdge (layout.regionPc base fallback f.mod_atom.val) id left := by
      cases newEdge
      cases left
      simp only [rewriteEdge] at *
      simp [argsEq, pcEq, oldMapped]
    rw [edges] at newCode
    refine ⟨newDest, newAt, newCode, ?_⟩
    rw [oldMapped, layout.regionPc_offset base fallback atBlock reachable atMap le_rfl]
    simpa only [pcEq, width] using directions
  cases shape : original.term <;> rw [shape] at supported lowerS remapped <;> try contradiction
  case Jump dest args =>
    obtain ⟨newDest, mapped, changed⟩ := LiftEdges.remap_jump remapped
    rw [changed] at lowerT
    simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at lowerS
    obtain ⟨left, leftAt, rfl⟩ := lowerS
    obtain ⟨new, newAt, rightAt, direction⟩ :=
      relocateEdge (by simp [shape, termTargets]) leftAt
    simp only [alloc.vec.Vec.deref, Slice.from_val] at mapped
    have newEq := Option.some.inj (mapped.symm.trans newAt)
    subst new
    simp only [CoreToFullSsa.term, rightAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at lowerT
    subst after
    refine ⟨rfl, fun impossible => impossible.elim, ?_, fun _ h => by cases h⟩
    intro pc isJump
    change pc = left.target ∨ pc = left.target at isJump
    rcases isJump with rfl | rfl <;> exact direction
  case Branch condition yes ys no ns =>
    obtain ⟨newYes, newNo, yesAt, noAt, changed⟩ := LiftEdges.remap_branch remapped
    rw [changed] at lowerT
    simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at lowerS
    obtain ⟨left, leftAt, right, rightAt, rfl⟩ := lowerS
    obtain ⟨y, yAt, yesCode, yesDirection⟩ :=
      relocateEdge (by simp [shape, termTargets]) leftAt
    obtain ⟨n, nAt, noCode, noDirection⟩ :=
      relocateEdge (by simp [shape, termTargets]) rightAt
    simp only [alloc.vec.Vec.deref, Slice.from_val] at yesAt noAt
    have yesEq := Option.some.inj (yesAt.symm.trans yAt)
    have noEq := Option.some.inj (noAt.symm.trans nAt)
    subst y
    subst n
    simp only [CoreToFullSsa.term, yesCode, noCode, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at lowerT
    subst after
    refine ⟨rfl, fun impossible => impossible.elim, ?_, fun _ h => by cases h⟩
    intro pc isJump
    change pc = left.target ∨ pc = right.target at isJump
    rcases isJump with rfl | rfl
    · exact yesDirection
    · exact noDirection
  case Return values =>
    have same : output.term = .Return values := (ok_injective remapped).symm
    rw [same] at lowerT
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowerS lowerT
    subst before
    subst after
    exact ⟨by simp [rewriteBlock, rewriteControl], fun impossible => impossible.elim,
      fun _ impossible => impossible.elim, fun _ h => by cases h⟩
  case Unreachable =>
    have same : output.term = .Unreachable := (ok_injective remapped).symm
    rw [same] at lowerT
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowerS lowerT
    subst before
    subst after
    exact ⟨rfl, fun impossible => impossible.elim, fun _ impossible => impossible.elim, fun _ h => by cases h⟩

end BeamcProofs.Opt.Extracted.RemoveUnreachable
