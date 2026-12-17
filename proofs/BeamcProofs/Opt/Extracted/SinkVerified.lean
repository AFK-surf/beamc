import BeamcProofs.Opt.Extracted.SinkScope
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.Extracted.VerifyValueBounds
/-
  A verified function keeps its instruction reads in scope at block level.

  The verifier puts every read in the scope of its definition on the PCs of
  the lowered function: every PC path from the entry to the read passes the
  definition. A block path lifts to a PC path that walks through each block
  and leaves by the same edge. So a definition in another block dominates
  the reading block, and a definition in the reading block comes before the
  read.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets armTargets_eq)

theorem sideExit_eq_edgeOf (instr : ssa.SsaInstr) : sideExit instr = BeamcProofs.Ssa.edgeOf instr := by
  cases instr <;> rfl

/-- The block-level arms of a terminator are among its targets. -/
theorem armTargets_sub {term : ssa.SsaTerm} {target : Nat} (member : target ∈ armTargets term)
    (lowers : ∀ selector kind cases default args, term ≠ .Switch selector kind cases default args) :
    ∃ id ∈ BeamcProofs.Ssa.termTargets term, id.val = target := by
  unfold armTargets at member
  split at member
  · rename_i found
    have run := found.choose_spec
    generalize found.choose = arms at run member
    cases term
    case Switch selector kind cases default args => exact (lowers selector kind cases default args rfl).elim
    case Jump destination args =>
      simp only [opt.ir.term_arms] at run
      rw [BeamcProofs.Ssa.push_ok _ _ _ run] at member
      simp [alloc.vec.Vec.new] at member
      exact ⟨destination, by simp [BeamcProofs.Ssa.termTargets], member.symm⟩
    case Branch condition yes ys no ns =>
      simp only [opt.ir.term_arms] at run
      obtain ⟨first, pushed, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      rw [BeamcProofs.Ssa.push_ok _ _ _ run, BeamcProofs.Ssa.push_ok _ _ _ pushed] at member
      simp [alloc.vec.Vec.new] at member
      rcases member with same | same
      · exact ⟨yes, by simp [BeamcProofs.Ssa.termTargets], same.symm⟩
      · exact ⟨no, by simp [BeamcProofs.Ssa.termTargets], same.symm⟩
    all_goals
      simp only [opt.ir.term_arms] at run
      cases Result.ok_injective run
      simp [alloc.vec.Vec.new] at member
  · cases member

section Paths

variable {program : Program} {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)

/-- PC steps of the function that avoid one PC. -/
def AvoidStep (avoided a b : Nat) : Prop := (∃ writes, code.cfg.edge a b writes) ∧ b ≠ avoided

theorem edge_of_successor {pc next : Nat} {writes : List Nat} {actual : Block}
    (read : (program.blocks f.mod_atom.val)[pc]? = some actual)
    (member : (next, writes) ∈ referenceSuccessors pc actual) : code.cfg.edge pc next writes := by
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term
    | some (.ext body) => extSuccessors pc [] body)
  rw [read]
  cases actual <;> exact member

/-- A walk through the instructions of one block. -/
theorem walk_block {row : Nat} {blk : ssa.SsaBlock} (rowAt : f.blocks.val[row]? = some blk) {avoided i j : Nat}
    (le : i ≤ j) (within : j ≤ blk.instrs.val.length)
    (clear : ∀ t, i < t → t ≤ j → blockPc f base row + t ≠ avoided) :
    Relation.ReflTransGen (AvoidStep code avoided) (blockPc f base row + i) (blockPc f base row + j) := by
  induction j, le using Nat.le_induction with
  | base => exact .refl
  | succ j le ih =>
    refine (ih (by omega) fun t below above => clear t below (by omega)).tail ⟨?_, clear (j + 1) (by omega) le_rfl⟩
    obtain ⟨instr, atJ⟩ : ∃ instr, blk.instrs.val[j]? = some instr := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨actual, read, lowered⟩ := code.instruction_at rowAt atJ
    exact ⟨_, by rw [← Nat.add_assoc]; exact edge_of_successor code read (lowered_instruction_cfg_edges lowered).1⟩

/-- A block edge leaves its block from some PC of the block. -/
theorem leave_block {row : Nat} {blk : ssa.SsaBlock} (rowAt : f.blocks.val[row]? = some blk) {z : Nat}
    (member : z ∈ blockTargets blk) :
    ∃ t ≤ blk.instrs.val.length, ∃ writes, code.cfg.edge (blockPc f base row + t) (blockPc f base z) writes := by
  rcases List.mem_append.mp member with exit | arm
  · obtain ⟨instr, instrMem, exitIs⟩ := List.mem_filterMap.mp exit
    obtain ⟨t, atT⟩ := List.getElem?_of_mem instrMem
    obtain ⟨d, exitAt, rfl⟩ := Option.map_eq_some_iff.mp exitIs
    obtain ⟨actual, read, lowered⟩ := code.instruction_at rowAt atT
    refine ⟨t, Nat.le_of_lt (List.getElem?_eq_some_iff.mp atT).1, [], edge_of_successor code read ?_⟩
    exact (lowered_instruction_cfg_edges lowered).2 d (by rw [← sideExit_eq_edgeOf]; exact exitAt)
  · obtain ⟨actual, read, lowered⟩ := code.terminator_at rowAt
    have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
      intro selector kind cases default args same
      rw [same] at lowered
      simp [CoreToFullSsa.term] at lowered
    obtain ⟨id, idMem, rfl⟩ := armTargets_sub arm notSwitch
    obtain ⟨writes, edge⟩ := lowered_terminator_cfg_edge lowered idMem
    exact ⟨blk.instrs.val.length, le_rfl, writes, edge_of_successor code read edge⟩

theorem contains_at {row t : Nat} (inside : row < f.blocks.val.length)
    (within : t ≤ (f.blocks.val[row]'inside).instrs.val.length) : code.cfg.contains (blockPc f base row + t) := by
  change base ≤ blockPc f base row + t ∧ blockPc f base row + t < base + code.compiled.size
  rw [← code.end_pc]
  have low := Extracted.CoreToFullSsa.blockPc_mono_for_replacement f base 0 row (Nat.zero_le _) (Nat.le_of_lt inside)
  have start : blockPc f base 0 = base := by simp [blockPc]
  have high := blockPc_gap' f base (row := row) (row' := f.blocks.val.length) inside le_rfl
  omega

theorem target_inside {pc z : Nat} {writes : List Nat} (from_ : code.cfg.contains pc)
    (edge : code.cfg.edge pc (blockPc f base z) writes) : z < f.blocks.val.length := by
  have arrived := code.closed.successor from_ edge
  change base ≤ blockPc f base z ∧ blockPc f base z < base + code.compiled.size at arrived
  rw [← code.end_pc] at arrived
  by_contra outside
  have whole : blockPc f base z = blockPc f base f.blocks.val.length := by
    unfold blockPc
    rw [List.take_of_length_le (by omega), List.take_length]
  omega

theorem same_place {row row' t t' : Nat} (inside : row < f.blocks.val.length) (inside' : row' < f.blocks.val.length)
    (within : t ≤ (f.blocks.val[row]'inside).instrs.val.length)
    (within' : t' ≤ (f.blocks.val[row']'inside').instrs.val.length)
    (same : blockPc f base row + t = blockPc f base row' + t') : row = row' :=
  (position_eq f base inside inside' within within' same).1

/-- A block path that avoids one block lifts to a PC path that avoids any
PC of that block. -/
theorem lift_avoiding {c : Nat} (nonentry : c ≠ 0) {avoided : Nat}
    (inC : ∀ row (inside : row < f.blocks.val.length) t, t ≤ (f.blocks.val[row]'inside).instrs.val.length →
      blockPc f base row + t = avoided → row = c)
    {y : Nat} (path : PathAvoids (BlockEdge f) c 0 y) :
    Relation.ReflTransGen (AvoidStep code avoided) base (blockPc f base y) := by
  induction path with
  | refl =>
    have start : blockPc f base 0 = base := by simp [blockPc]
    rw [start]
  | @tail x z prior step ih =>
    obtain ⟨⟨blk, atX, member⟩, notC⟩ := step
    have xNotC : x ≠ c := by
      rcases Relation.ReflTransGen.cases_tail prior with same | ⟨_, _, _, last⟩
      · rw [same]; exact Ne.symm nonentry
      · exact last
    have xInside := (List.getElem?_eq_some_iff.mp atX).1
    have xIs := (List.getElem?_eq_some_iff.mp atX).2
    obtain ⟨t, tWithin, writes, edge⟩ := leave_block code atX member
    have walked := walk_block code atX (i := 0) (j := t) (avoided := avoided) (Nat.zero_le _) tWithin
      (fun s _ sWithin same => xNotC (inC x xInside s (by rw [xIs]; omega) same))
    have zInside : z < f.blocks.val.length :=
      target_inside code (contains_at code xInside (by rw [xIs]; exact tWithin)) edge
    have arrive : blockPc f base z ≠ avoided := fun same =>
      notC (inC z zInside 0 (Nat.zero_le _) (by simpa using same))
    have start : blockPc f base x + 0 = blockPc f base x := by simp
    rw [start] at walked
    exact (ih.trans walked).tail ⟨⟨writes, edge⟩, arrive⟩

end Paths

theorem arrival_or_avoids {R : Nat → Nat → Prop} {s t e : Nat} (path : Relation.ReflTransGen R s t) :
    PathAvoids R e s t ∨ ∃ x, PathAvoids R e s x ∧ R x e := by
  induction path with
  | refl => exact .inl .refl
  | @tail a b _ step ih =>
    rcases ih with avoids | found
    · by_cases same : b = e
      · exact .inr ⟨a, avoids, same ▸ step⟩
      · exact .inl (avoids.tail ⟨step, same⟩)
    · exact .inr found

theorem first_arrival {R : Nat → Nat → Prop} {s y : Nat} (path : Relation.ReflTransGen R s y) (different : y ≠ s) :
    ∃ x, PathAvoids R y s x ∧ R x y := by
  rcases arrival_or_avoids (e := y) path with avoids | found
  · rcases Relation.ReflTransGen.cases_tail avoids with same | ⟨_, _, _, last⟩
    · exact (different same).elim
    · exact (last rfl).elim
  · exact found

/-- A verified write site whose writer comes before a position of a reached
block, on every path from the entry, is a block-level definition before
that position. -/
theorem def_before_of_writer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {b k : Nat} {blk : ssa.SsaBlock}
    (atB : f.blocks.val[b]? = some blk) (kWithin : k ≤ blk.instrs.val.length) (reached : Reach f b)
    {v : ssa.ValId} {writer : Nat} (written : ReferenceWriteSite f base v writer)
    (scope : writer = base ∨ ¬Relation.ReflTransGen (fun before next =>
      (∃ writes, code.cfg.edge before next writes) ∧ next ≠ writer) base (blockPc f base b + k)) :
    DefBefore f v b k := by
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have bIs := (List.getElem?_eq_some_iff.mp atB).2
  obtain ⟨row, offset, block, dests, rowAt, atOffset, isDest, writerAt⟩ := written
  change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some dests at atOffset
  have offsetWithin := definition_site_width atOffset
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have rowIs := (List.getElem?_eq_some_iff.mp rowAt).2
  -- The definition as a block-level site.
  have defines : Defines f v row (if offset = 0 then none else some (offset - 1)) := by
    cases offset with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atOffset
      subst atOffset
      exact ⟨block, rowAt, isDest⟩
    | succ kw =>
      simp only [List.getElem?_cons_succ, List.getElem?_map] at atOffset
      obtain ⟨y, yAt, rfl⟩ := Option.map_eq_some_iff.mp atOffset
      exact ⟨block, y, rowAt, by simpa using yAt, isDest⟩
  have inC (c' : Nat) (cIs : c' = row) : ∀ row' (inside : row' < f.blocks.val.length) t,
      t ≤ (f.blocks.val[row']'inside).instrs.val.length → blockPc f base row' + t = writer → row' = c' := by
    intro row' inside t within same
    rw [cIs]
    exact same_place inside rowInside within (by rw [rowIs]; exact offsetWithin) (same.trans writerAt)
  rcases scope with atBase | forced
  · -- The entry parameters of the first block.
    have start : blockPc f base 0 + 0 = base := by simp [blockPc]
    have zeroInside : 0 < f.blocks.val.length := by omega
    have places := position_eq f base rowInside zeroInside (by rw [rowIs]; exact offsetWithin) (Nat.zero_le _)
      (writerAt.symm.trans (atBase.trans start.symm))
    obtain ⟨rowZero, offsetZero⟩ := places
    subst rowZero offsetZero
    refine ⟨0, none, by simpa using defines, ?_⟩
    by_cases entry : b = 0
    · exact .inl ⟨entry.symm, fun _ none => by cases none⟩
    · exact .inr ⟨Ne.symm entry, .inl rfl⟩
  · by_cases sameRow : row = b
    · subst sameRow
      have sameBlock : block = blk := Option.some.inj (rowAt.symm.trans atB)
      subst sameBlock
      refine ⟨row, _, defines, .inl ⟨rfl, fun k' at_ => ?_⟩⟩
      split at at_
      · cases at_
      · cases at_
        by_contra late
        apply forced
        -- A path to the read that stays before the definition in its block.
        have clearBlock : ∀ t, t ≤ k → blockPc f base row + t ≠ writer := by
          intro t below same
          have := (position_eq f base rowInside rowInside (by rw [rowIs]; omega) (by rw [rowIs]; exact offsetWithin)
            (same.trans writerAt)).2
          omega
        by_cases entry : row = 0
        · subst entry
          have start : blockPc f base 0 + 0 = base := by simp [blockPc]
          have path := walk_block code rowAt (i := 0) (j := k) (avoided := writer) (Nat.zero_le _)
            kWithin (fun t _ below => clearBlock t below)
          rw [start] at path
          exact path
        · obtain ⟨x, prior, ⟨blkX, atX, memberX⟩⟩ := first_arrival reached entry
          have intoX := lift_avoiding code entry (inC row rfl) prior
          have xNotRow : x ≠ row := by
            rcases Relation.ReflTransGen.cases_tail prior with same | ⟨_, _, _, last⟩
            · rw [same]; exact Ne.symm entry
            · exact last
          have xInside := (List.getElem?_eq_some_iff.mp atX).1
          have xIs := (List.getElem?_eq_some_iff.mp atX).2
          obtain ⟨t, tWithin, writes, edge⟩ := leave_block code atX memberX
          have walkX := walk_block code atX (i := 0) (j := t) (avoided := writer) (Nat.zero_le _) tWithin
            (fun s _ sWithin same => xNotRow (inC row rfl x xInside s (by rw [xIs]; omega) same))
          have entered : blockPc f base row ≠ writer := by
            have := clearBlock 0 (Nat.zero_le _)
            simpa using this
          have walkRow := walk_block code rowAt (i := 0) (j := k) (avoided := writer) (Nat.zero_le _)
            kWithin (fun t _ below => clearBlock t below)
          simp only [Nat.add_zero] at walkX walkRow
          exact ((intoX.trans walkX).tail ⟨⟨writes, edge⟩, entered⟩).trans walkRow
    · refine ⟨row, _, defines, .inr ⟨sameRow, ?_⟩⟩
      by_cases entry : row = 0
      · exact .inl entry
      · refine .inr fun blockPath => forced ?_
        have intoB := lift_avoiding code entry (inC row rfl) blockPath
        have walkB := walk_block code atB (i := 0) (j := k) (avoided := writer) (Nat.zero_le _)
          kWithin
          (fun t _ within => fun same => sameRow (inC row rfl b bInside t (by rw [bIs]; omega) same).symm)
        simp only [Nat.add_zero] at walkB
        exact intoB.trans walkB

/-- **A verified function keeps its instruction reads in scope.** -/
theorem verified_scoped {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    Scoped f := by
  intro b blk atB reached k x us atK listed v member
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have bIs := (List.getElem?_eq_some_iff.mp atB).2
  have kInside := (List.getElem?_eq_some_iff.mp atK).1
  have kIs := (List.getElem?_eq_some_iff.mp atK).2
  obtain ⟨vuses, verifierRun, _⟩ :=
    (BeamcProofs.Opt.Preserve.use_lists_of_facts accepted blk (List.mem_of_getElem? atB)).1 x (List.mem_of_getElem? atK)
  have sameUses := Result.ok_injective (listed.symm.trans (Dce.production_instruction_uses verifierRun))
  subst sameUses
  let r : Std.Usize := UScalar.ofNatCore b (vector_index_fits bInside)
  let c : Std.Usize := UScalar.ofNatCore k (vector_index_fits (values := blk.instrs) kInside)
  have rVal : r.val = b := UScalar.ofNatCore_val_eq ..
  have cVal : c.val = k := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ bInside
  have cInside : c.val < f.blocks.val[r.val].instrs.val.length := by
    simp only [rVal, bIs, cVal]; exact kInside
  have reads : ssa.verify.instr_uses f.blocks.val[r.val].instrs.val[c.val] (alloc.vec.Vec.new ssa.ValId) =
      ok us := by
    simp only [rVal, cVal, bIs, kIs]; exact verifierRun
  obtain ⟨writer, written, scope⟩ := code.verified_operand_writer accepted fits edgesFit r rInside c cInside reads member
  rw [rVal, cVal] at scope
  exact def_before_of_writer code atB (Nat.le_of_lt kInside) reached written scope

/-- Every function in a sweep history keeps its instruction reads in scope. -/
theorem Sweeps.scoped {start g : ssa.SsaFunction} {count : U32} (history : Sweeps start g count)
    (bound : start.blocks.val.length < 2 ^ 32) (inScope : Scoped start) :
    g.blocks.val.length < 2 ^ 32 ∧ Scoped g := by
  induction history with
  | initial => exact ⟨bound, inScope⟩
  | next _ sweep _ ih =>
    obtain ⟨bound', inScope'⟩ := ih
    exact ⟨by rw [sweep.sameRows.length]; exact bound', sweep.scoped bound' inScope'⟩

/-- **A production sink run keeps reads in scope.** For a verified function
of a lowered program, every function along the actual sweep history of
`sink_boxes`, its output included, keeps its instruction reads in scope. -/
theorem sink_boxes_scoped {input : ssa.SsaProgram} {external : Exports} {source : Program}
    {f out : ssa.SsaFunction} {moves : U32} (run : opt.sink.sink_boxes f = ok (moves, out))
    (member : f ∈ input.functions.val) (lowered : CoreToFullSsa.program (funIndex := none) input external = some source)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    Scoped out ∧ ∀ {g : ssa.SsaFunction} {count : U32}, Sweeps f g count → Scoped g := by
  obtain ⟨base, code, _, _⟩ := linked_reference_function lowered member
  have inScope := verified_scoped code accepted fits edgesFit
  have bound := accepted.blocks
  exact ⟨((sweeps run).scoped bound inScope).2, fun history => (history.scoped bound inScope).2⟩

end BeamcProofs.Opt.Extracted.SinkLayout
