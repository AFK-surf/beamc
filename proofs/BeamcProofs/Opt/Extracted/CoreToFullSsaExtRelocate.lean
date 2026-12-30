import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution

/-!
# Relocating the rows of `programExt`

A function whose blocks keep their parameters, value types and handler shapes
and whose block starts move by a layout `pc` translates to the rows of the
original, each moved by `rewriteBlock pc id`. This is the row-level part of
the relocation the reference translation has in
`Gvn.ReferenceRelocation.instruction` / `.terminator`; the extended rows add
handler targets, select edges and wait edges.

The premises are `Gvn.ReferenceRelocation` plus `handlers`: both functions
see the same handler kind at each block (`handlerAt`). A select row also needs
the row after it to stay the row after it (`termBlockExt_relocated`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (continuation)
open BeamcProofs.Opt.FullPassSound (PcLayout rewriteBlock)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceRelocation referenceRelocatedContinuation)

variable {layout : PcLayout} {source target : ssa.SsaFunction} {base relocated : Nat}
  {link newLink : Link}

/-! ## Edges, handlers and continuations -/

theorem edge_relocated (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (destination : ssa.BlockId) (args : List ssa.ValId) :
    edge target relocated entry destination args =
      (edge source base entry destination args).map
        (Edge.relocate (layout source.mod_atom.val) id) := by
  have params := moved.blockParams destination.val
  unfold edge
  cases found : source.blocks.val[destination.val]? with
  | none =>
    cases other : target.blocks.val[destination.val]? with
    | none => rfl
    | some _ => simp [other, found] at params
  | some original =>
    cases other : target.blocks.val[destination.val]? with
    | none => simp [other, found] at params
    | some updated =>
      have same : updated.params = original.params := by simpa [other, found] using params
      have pc := moved.blockLocation destination.val (List.getElem?_eq_some_iff.mp found).1
      simp only [Option.bind_eq_bind, Option.bind_some, same, pc]
      split
      · simp [Edge.relocate]
      · rfl

private theorem handlerAt_row {f : ssa.SsaFunction} {e : ssa.BlockId} {kind : HandlerKind}
    (found : handlerAt f e = some kind) : e.val < f.blocks.val.length := by
  unfold handlerAt at found
  cases row : f.blocks.val[e.val]? with
  | none => simp [row] at found
  | some _ => exact (List.getElem?_eq_some_iff.mp row).1

theorem exceptionTarget_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (handlers : ∀ e : ssa.BlockId, handlerAt target e = handlerAt source e) (e : ssa.BlockId) :
    exceptionTarget target relocated e =
      (exceptionTarget source base e).map (ExceptionTarget.relocate (layout source.mod_atom.val)) := by
  unfold exceptionTarget
  rw [handlers e]
  cases found : handlerAt source e with
  | none => rfl
  | some kind =>
    have pc : blockPc target relocated e.val = layout source.mod_atom.val (blockPc source base e.val) :=
      moved.blockLocation e.val (handlerAt_row found)
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rw [pc]
    rfl

theorem continuation_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (destination : Option ssa.BlockId) :
    continuation target relocated destination =
      (continuation source base destination).map (Option.map (layout source.mod_atom.val)) :=
  referenceRelocatedContinuation layout moved.blockParams moved.blockLocation destination

theorem boolRep_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (dsts : List ssa.ValId) : boolRep target dsts = boolRep source dsts := by
  unfold boolRep
  rw [moved.valueTypes]

theorem boxedFor_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink) :
    boxedFor target = boxedFor source := by
  funext dsts
  unfold boxedFor
  rw [moved.valueTypes]

theorem boxResult_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink) :
    boxResult target = boxResult source := by
  funext dsts p
  cases p
  case reference op =>
    simp only [boxResult]
    rw [resultRep_of_boxedFor (congrFun (boxedFor_relocated moved) dsts)]
  all_goals simp only [boxResult, boxedFor_relocated moved]

/-! ## Primitive rows -/

theorem lowerPrimitive_relocated (pc : Nat → Nat) (op : ExtPrim) (args : List Operand)
    (writes : List Nat) (failure : Option Nat) :
    lowerPrimitive op args writes (failure.map pc) =
      rewriteBlock pc id (lowerPrimitive op args writes failure) := by
  cases failure <;> cases op <;> simp only [lowerPrimitive, Option.map_none, Option.map_some] <;>
    (try rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩) <;>
    first | rfl | simp [rewriteBlock, ExtBlock.relocate]

theorem primitiveBlock_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (handlers : ∀ e : ssa.BlockId, handlerAt target e = handlerAt source e)
    (op : ExtPrim) (args : List Operand) (writes : List Nat) (raw : Option ssa.BlockId)
    (lowered : Option Nat) :
    primitiveBlock target relocated op args writes raw (lowered.map (layout source.mod_atom.val)) =
      rewriteBlock (layout source.mod_atom.val) id (primitiveBlock source base op args writes raw lowered) := by
  unfold primitiveBlock
  cases raw with
  | none => exact lowerPrimitive_relocated _ op args writes lowered
  | some e =>
    simp only [Option.bind_some, exceptionTarget_relocated moved handlers e]
    cases exceptionTarget source base e with
    | none => exact lowerPrimitive_relocated _ op args writes lowered
    | some handler => simp [rewriteBlock, ExtBlock.relocate]

/-- The fail-label BIF row moves with its failure exit. -/
theorem bifFailure_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (ordinary : ssa.SsaInstr) (e : ssa.BlockId) :
    bifFailure target relocated entry ordinary e =
      (bifFailure source base entry ordinary e).map (rewriteBlock (layout source.mod_atom.val) id) := by
  unfold bifFailure
  simp only [continuation_relocated moved]
  cases ordinary <;> try rfl
  case CallBif dst m n args fail =>
    cases continuation source base (some e) <;> simp [rewriteBlock]
  case Prim dsts op args fail =>
    cases op <;> try rfl
    case Bif kind m n =>
      try dsimp only
      cases hd : dsts.val with
      | nil => rfl
      | cons dst rest =>
        cases rest with
        | nil => cases continuation source base (some e) <;> simp [rewriteBlock]
        | cons _ _ => rfl

/-! ## Instructions -/

/-- Each production instruction translates to the moved row. -/
theorem instrExt_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (handlers : ∀ e : ssa.BlockId, handlerAt target e = handlerAt source e)
    (nifs : ∀ dsts : List ssa.ValId, nifArgs target dsts = nifArgs source dsts)
    (names : ExtCtx) (entry : List ssa.ValId) (i : ssa.SsaInstr) (resume : Option Edge) :
    instrExt names target relocated entry i newLink
        (resume.map (Edge.relocate (layout source.mod_atom.val) id)) =
      (instrExt names source base entry i link resume).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  have row := moved.instruction entry
  unfold instrExt
  cases call : callEdge i with
  | some pair =>
    obtain ⟨ordinary, e⟩ := pair
    dsimp only
    rw [exceptionTarget_relocated moved handlers e]
    cases exceptionTarget source base e with
    | none => exact bifFailure_relocated moved entry ordinary e
    | some handler =>
      dsimp only [Option.map_some]
      rw [row ordinary]
      cases instr source base entry ordinary link with
      | none => rfl
      | some lowered =>
        cases lowered with
        | control call => rfl
        | prim _ => rfl
        | ext _ => rfl
  | none =>
    dsimp only
    rw [row i]
    cases translated : instr source base entry i link with
    | some lowered =>
      cases lowered with
      | prim body =>
        simp only [Option.map_some]
        rw [← primitiveBlock_relocated moved handlers]
        cases body
        simp [rewriteBlock]
      | control term => rfl
      | ext body => rfl
    | none =>
      simp only [Option.map_none]
      cases i <;> try dsimp only
      case Prim dsts op args fail =>
        rw [continuation_relocated moved, boolRep_relocated moved, boxResult_relocated moved]
        try simp only [nifs]
        generalize args.val = xs
        cases continuation source base fail with
        | none =>
          cases op
          case TypeTest t => cases t <;> first | rfl | (cases xs <;> cases fail <;> rfl) | simp
          case NifStart =>
            rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases fail <;>
              by_cases empty : dsts.val = [] <;>
              simp [empty, rewriteBlock, boolRep, ExtBlock.relocate, Option.map_map, Function.comp_def,
                primitiveWithOperands, primExt, prim, nifs] <;>
              (try cases nifArgs source dsts.val) <;>
              simp [rewriteBlock, ExtBlock.relocate] <;> done
          all_goals
            first
            | rfl
            | (simp; done)
            | (cases xs <;> cases fail <;>
                first
                | rfl
                | (simp; done)
                | (by_cases empty : dsts.val = [] <;> simp [empty, rewriteBlock] <;> done))
            | (rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases fail <;>
                by_cases empty : dsts.val = [] <;>
                simp [empty, rewriteBlock, boolRep, ExtBlock.relocate, Option.map_map, Function.comp_def] <;> done)
        | some failure =>
          cases op
          case TypeTest t =>
            cases t <;>
              first
              | rfl
              | (simp [Option.map_map, Function.comp_def, primitiveBlock_relocated moved handlers]; done)
              | (cases boolRep source dsts.val <;>
                  simp [Option.map_map, Function.comp_def, primitiveBlock_relocated moved handlers, testPrim] <;>
                  done)
          case NifStart =>
            rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases fail <;>
              by_cases empty : dsts.val = [] <;>
              simp [empty, rewriteBlock, boolRep, ExtBlock.relocate, Option.map_map, Function.comp_def,
                primitiveWithOperands, primExt, prim, nifs] <;>
              (try cases nifArgs source dsts.val) <;>
              simp [rewriteBlock, ExtBlock.relocate] <;> done
          all_goals
            first
            | rfl
            | (simp [Option.map_map, Function.comp_def, primitiveBlock_relocated moved handlers]; done)
            | (cases boolRep source dsts.val <;>
                simp [Option.map_map, Function.comp_def, primitiveBlock_relocated moved handlers, testPrim] <;>
                done)
            | (cases xs <;> cases fail <;>
                first
                | rfl
                | (simp [Option.map_map, Function.comp_def, primitiveBlock_relocated moved handlers]; done)
                | (by_cases empty : dsts.val = [] <;> simp [empty, rewriteBlock] <;> done))
            | (rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases fail <;>
                by_cases empty : dsts.val = [] <;>
                simp [empty, rewriteBlock, boolRep, ExtBlock.relocate, Option.map_map, Function.comp_def] <;> done)
      case RecvPeek msg flag =>
        rw [moved.valueTypes]
        split <;> rfl
      case RecvWait duration timedOut =>
        cases duration <;> cases timedOut <;> try dsimp only
        all_goals try rfl
        · cases resume <;> rfl
        · rw [edge_relocated moved entry]
          cases edge source base entry _ [] with
          | none => rfl
          | some expired => cases resume <;> rfl
      all_goals rfl

/-- Only a wait reads the resume edge. -/
theorem instrExt_resume_irrelevant {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {i : ssa.SsaInstr}
    (notWait : ∀ duration timedOut, i ≠ .RecvWait duration timedOut) (resume other : Option Edge) :
    instrExt names f base entry i link resume = instrExt names f base entry i link other := by
  cases i
  case RecvWait duration timedOut => exact absurd rfl (notWait duration timedOut)
  all_goals rfl

/-- A wait translates only with a resume edge. -/
theorem instrExt_wait_resume {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {duration : Option ssa.ValId} {timedOut : Option ssa.BlockId}
    {row : Block} (run : instrExt names f base entry (.RecvWait duration timedOut) link none = some row) :
    False := by
  cases duration <;> cases timedOut <;> simp [instrExt, callEdge, instr] at run

/-- Relocated functions have as many blocks. -/
theorem ReferenceRelocation.length_eq
    (moved : ReferenceRelocation layout source target base relocated link newLink) :
    target.blocks.val.length = source.blocks.val.length := by
  have same : target.blocks.val.map ssa.SsaBlock.params = source.blocks.val.map ssa.SsaBlock.params := by
    apply List.ext_getElem?
    intro row
    simpa only [List.getElem?_map] using moved.blockParams row
  simpa only [List.length_map] using congrArg List.length same

/-! ## Terminators -/

theorem resumeEdge_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (term : ssa.SsaTerm) :
    resumeEdge target relocated entry term =
      (resumeEdge source base entry term).map (Edge.relocate (layout source.mod_atom.val) id) := by
  cases term <;> try rfl
  exact edge_relocated moved entry _ _

/-- A select row stays a select row or the same guard when the row after it
stays the row after it: an edge of the row targets the next row before the
move exactly when it does after it. -/
theorem lowerSelect_relocated (pc : Nat → Nat) (kind : SelectKind) (value : Operand)
    (cases : List (FullVal × Edge)) (fallback : Edge) (here there : Nat)
    (next : ∀ edge ∈ fallback :: cases.map Prod.snd, pc edge.target = there + 1 ↔ edge.target = here + 1) :
    lowerSelect kind value (cases.map fun (key, edge) => (key, edge.relocate pc id))
        (fallback.relocate pc id) there =
      rewriteBlock pc id (lowerSelect kind value cases fallback here) := by
  unfold lowerSelect
  cases value with
  | constant v =>
    simp only [selectDestination_map (Edge.relocate pc id)]
    rfl
  | _ =>
    cases kind with
    | tupleArity => rfl
    | exact =>
      rcases cases with _ | ⟨⟨key, yes⟩, _ | ⟨second, rest⟩⟩
      · rfl
      · have hy := next yes (by simp)
        have hf := next fallback (by simp)
        simp only [List.map_cons, List.map_nil, Edge.relocate, List.map_eq_nil_iff, hy, hf]
        split_ifs <;> simp [rewriteBlock, ExtBlock.relocate, Edge.relocate]
      · rfl

private theorem edge_target {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {destination : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (found : edge f base entry destination args = some e) :
    destination.val < f.blocks.val.length ∧ e.target = blockPc f base destination.val := by
  unfold edge at found
  cases row : f.blocks.val[destination.val]? with
  | none => simp [row] at found
  | some b =>
    simp only [row, Option.bind_eq_bind, Option.bind_some] at found
    split at found
    · cases found
      exact ⟨(List.getElem?_eq_some_iff.mp row).1, rfl⟩
    · cases found

private theorem switch_edges_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (cases : List ssa.SwitchCase) :
    (cases.mapM fun c => (edge target relocated entry c.target c.args.val).map (switchKey c.key, ·)) =
      (cases.mapM fun c => (edge source base entry c.target c.args.val).map (switchKey c.key, ·)).map
        (List.map fun (key, e) => (key, e.relocate (layout source.mod_atom.val) id)) := by
  induction cases with
  | nil => rfl
  | cons c rest ih =>
    rw [List.mapM_cons, List.mapM_cons, ih, edge_relocated moved]
    cases edge source base entry c.target c.args.val <;>
      cases (rest.mapM fun c => (edge source base entry c.target c.args.val).map (switchKey c.key, ·)) <;>
      rfl

private theorem switch_edges_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {cases : List ssa.SwitchCase} {lowered : List (FullVal × Edge)}
    (run : (cases.mapM fun c => (edge f base entry c.target c.args.val).map (switchKey c.key, ·)) =
      some lowered) :
    ∀ e ∈ lowered.map Prod.snd, ∃ row < f.blocks.val.length, e.target = blockPc f base row := by
  induction cases generalizing lowered with
  | nil =>
    cases run
    simp
  | cons c rest ih =>
    simp only [List.mapM_cons] at run
    cases first : edge f base entry c.target c.args.val with
    | none => simp [first] at run
    | some e =>
      cases others : (rest.mapM fun c => (edge f base entry c.target c.args.val).map (switchKey c.key, ·)) with
      | none => simp [first, others] at run
      | some tail =>
        simp [first, others] at run
        subst run
        intro x member
        simp only [List.map_cons, List.mem_cons] at member
        rcases member with same | later
        · subst same
          exact ⟨_, (edge_target first).1, (edge_target first).2⟩
        · exact ih others x later

/-- A terminator row moves with its block. The select row also needs its next
row to stay next (`next`). -/
theorem termBlockExt_relocated
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (term : ssa.SsaTerm) (here there : Nat)
    (next : ∀ row < source.blocks.val.length,
      blockPc target relocated row = there + 1 ↔ blockPc source base row = here + 1) :
    termBlockExt target relocated entry term newLink there =
      (termBlockExt source base entry term link here).map (rewriteBlock (layout source.mod_atom.val) id) := by
  cases term
  case Switch value kind cases fallback args =>
    unfold termBlockExt
    dsimp only
    rw [switch_edges_relocated moved, edge_relocated moved]
    simp only [Option.bind_eq_bind]
    cases run : (cases.val.mapM fun c =>
        (edge source base entry c.target c.args.val).map (switchKey c.key, ·)) with
    | none => rfl
    | some lowered =>
      cases otherwise : edge source base entry fallback args.val with
      | none => simp
      | some e =>
        simp only [Option.map_some, Option.bind_some, Option.pure_def]
        congr 1
        apply lowerSelect_relocated
        intro x member
        have located : ∃ row < source.blocks.val.length, x.target = blockPc source base row := by
          simp only [List.mem_cons] at member
          rcases member with same | later
          · subst same
            exact ⟨_, (edge_target otherwise).1, (edge_target otherwise).2⟩
          · exact switch_edges_targets run x later
        obtain ⟨row, inside, at_⟩ := located
        have pc : blockPc target relocated row = layout source.mod_atom.val (blockPc source base row) :=
          moved.blockLocation row inside
        rw [at_, ← pc]
        exact next row inside
  case Raise tag reason =>
    simp only [termBlockExt, termExt]
    cases exceptionClass tag <;> rfl
  all_goals
    unfold termBlockExt termExt
    simpa only [Option.map_map, Function.comp_def] using moved.terminator entry _

end BeamcProofs.Opt.Extracted.CoreToFullSsa
