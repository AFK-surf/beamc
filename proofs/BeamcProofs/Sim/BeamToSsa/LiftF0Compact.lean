import BeamcProofs.Opt.Extracted.LiftLayout

/-! Rows of the F0 shape survive `compact_and_mark_loops`, and a block that no
edge enters other than the entry is dropped by it: every retained block is
reachable from the entry, and reachability never enters such a block. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Compact

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val marked none_val push_ok slot vidx_ok)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank compactId rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftReachability (Reachable Successor)
open BeamcProofs.Opt.Extracted.LiftLayout (RemappedBlock compact_and_mark_loop_layout)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- The rows the lifter emits for the F0 fragment. A non-tail direct call (`call`, 4) has one
result, no exception edge, and meets `direct` (callee, argument count) like a direct tail call.
A closure creation (`make_fun3`, 171) meets `made` (callee, capture count), and a non-tail
closure call with no exception edge (`call_fun` / `call_fun2`, 75 / 178) is a row too; a caller that
needs nothing of closure creations takes `fun _ _ => True`. -/
def F0Emit (direct made : ssa.FuncId → Nat → Prop) : ssa.SsaInstr → Prop
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .Line _ | .RedsCheck _
  | .HeapCheck _ => True
  | .CallDirect dsts c args none => dsts.val.length = 1 ∧ direct c args.val.length
  | .MakeFun _ id free => made id free.val.length
  | .CallFun _ _ _ none => True
  | _ => False

/-- The terminators the lifter emits for the F0 fragment. A jump never enters
the block `avoid`, only that block raises, and a direct tail call meets `direct` (callee,
argument count); a caller that needs nothing of direct tail calls takes `fun _ _ => True`. -/
def F0TermOk (direct : ssa.FuncId → Nat → Prop) (avoid here : Nat) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Return _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _ | .Unreachable => True
  | .Jump target _ => target.val ≠ avoid
  | .Raise _ _ => here = avoid
  | _ => False

/-- Every row of the lifter's output before compaction has the F0 shape. -/
def RowsOk (direct made : ssa.FuncId → Nat → Prop) (avoid : Nat) (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, F0Emit direct made ins) ∧ F0TermOk direct avoid k blk.term

theorem instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) : ssa.verify.instr_edge ins = ok none := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]

theorem set_instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) (map : Slice U32) :
    ssa.verify.set_instr_edge ins map = ok ins := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]

/-- With F0 rows the instruction scan of `block_succs` adds no edge. -/
private theorem succs_scan {b : ssa.SsaBlock} (rows : ∀ ins ∈ b.instrs.val, F0Emit direct made ins)
    {out : alloc.vec.Vec U32} {k : Usize} {result : ssa.SsaTerm × alloc.vec.Vec U32}
    (run : ssa.verify.block_succs_loop0 b out k = ok result) : result = (b.term, out) := by
  unfold ssa.verify.block_succs_loop0 at run
  refine loop_success _ (fun state : alloc.vec.Vec U32 × Usize => state.1 = out)
    (fun result => result = (b.term, out)) ?_ ?_ _ _ rfl run
  · rintro ⟨cur, j⟩ next same step
    simp only [ssa.verify.block_succs_loop0.body] at step
    split at step
    · obtain ⟨si, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ siAt
      obtain ⟨o, edge, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [instr_edge_f0 (rows _ (List.getElem_mem inside))] at edge
      obtain rfl := Result.ok_injective edge
      obtain ⟨cur', curRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective curRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact same
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final same step
    simp only [ssa.verify.block_succs_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      change cur = out at same
      rw [same]

/-- The edge copy of `block_succs` appends the targets it is given. -/
private theorem succs_copy {ts : alloc.vec.Vec (ssa.BlockId × Usize)} {out result : alloc.vec.Vec U32}
    {k : Usize} (run : ssa.verify.block_succs_loop1 out k ts = ok result) :
    ∀ id ∈ result.val, id ∈ out.val ∨ ∃ p ∈ ts.val, p.1 = id := by
  unfold ssa.verify.block_succs_loop1 at run
  refine loop_success _ (fun state : alloc.vec.Vec U32 × Usize =>
      ∀ id ∈ state.1.val, id ∈ out.val ∨ ∃ p ∈ ts.val, p.1 = id)
    (fun result => ∀ id ∈ result.val, id ∈ out.val ∨ ∃ p ∈ ts.val, p.1 = id) ?_ ?_ _ _
    (fun id member => .inl member) run
  · rintro ⟨cur, j⟩ next held step
    simp only [ssa.verify.block_succs_loop1.body] at step
    split at step
    · obtain ⟨⟨bi, n⟩, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, biEq⟩ := vidx_ok _ _ _ biAt
      obtain ⟨cur', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      intro id member
      change id ∈ cur'.val at member
      rw [push_ok _ _ _ pushed] at member
      rcases List.mem_append.mp member with old | new
      · exact held id old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr ⟨_, biEq ▸ List.getElem_mem inside, rfl⟩
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final held step
    simp only [ssa.verify.block_succs_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held

/-- A block of F0 rows has no successor `avoid`. -/
theorem succ_avoid {avoid : Nat} {blocks : alloc.vec.Vec ssa.SsaBlock} (rows : RowsOk direct made avoid blocks.val)
    {origin target : Nat} (edge : Successor blocks origin target) : target ≠ avoid := by
  obtain ⟨blk, edges, id, atOrigin, succs, member, rfl⟩ := edge
  obtain ⟨instrs, term⟩ := rows origin blk atOrigin
  unfold ssa.verify.block_succs at succs
  obtain ⟨scan, scanRun, succs⟩ := (bind_eq_ok _ _ _).mp succs
  obtain rfl := succs_scan instrs scanRun
  obtain ⟨ts, termRun, succs⟩ := (bind_eq_ok _ _ _).mp succs
  rcases succs_copy succs id member with fresh | ⟨p, inTs, same⟩
  · simp at fresh
  · intro hit
    generalize blk.term = t at term termRun
    cases t
    all_goals simp only [ssa.verify.term_succs, F0TermOk] at termRun term
    all_goals first
      | (obtain rfl := Result.ok_injective termRun; simp at inTs)
      | (rw [push_ok _ _ _ termRun] at inTs
         simp at inTs
         subst inTs
         rw [← same] at hit
         exact term hit)

/-- Reachability from the entry never enters a block without predecessors. -/
theorem reachable_avoid {avoid : Nat} {blocks : alloc.vec.Vec ssa.SsaBlock} (rows : RowsOk direct made avoid blocks.val)
    (entry : avoid ≠ 0) {i : Nat} (reached : Reachable blocks i) : i ≠ avoid := by
  induction reached with
  | entry => exact entry.symm
  | edge _ step _ => exact succ_avoid rows step

private theorem remap_instrs_f0 {map : alloc.vec.Vec U32} {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, F0Emit direct made ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    result.val = instrs.val := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _ (fun state : alloc.vec.Vec ssa.SsaInstr × Usize => state.1.val = instrs.val)
    (fun result => result.val = instrs.val) ?_ ?_ _ _ rfl run
  · rintro ⟨cur, j⟩ next same step
    change cur.val = instrs.val at same
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [set_instr_edge_f0 (rows _ (same ▸ List.getElem_mem inside))] at edgeRun
      obtain rfl := Result.ok_injective edgeRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      change (cur.set j cur.val[j.val]).val = instrs.val
      rw [alloc.vec.Vec.set_val_eq, List.set_getElem_self, same]
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final same step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact same

/-- The terminators left after compaction: everything `F0TermOk` allows but `Raise`. -/
def F0TermOut (direct : ssa.FuncId → Nat → Prop) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Return _ | .Jump _ _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _ | .Unreachable => True
  | _ => False

theorem F0TermOut.not_raise {t : ssa.SsaTerm} (out : F0TermOut direct t) (cls : U64) (reason : ssa.ValId) :
    t ≠ .Raise cls reason := by
  rintro rfl
  exact out

/-- Remapping keeps the terminator's kind, so a non-raising F0 terminator stays one. -/
theorem remap_term_out {avoid here : Nat} {t moved : ssa.SsaTerm} {map : Slice U32}
    (run : ssa.verify.remap_term t map = ok moved) (allowed : F0TermOk direct avoid here t) (away : here ≠ avoid) :
    F0TermOut direct moved := by
  cases t with
  | Return _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | Jump _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallDirect _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    exact allowed
  | Raise _ _ => exact absurd allowed away
  | Unreachable =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallApply _ _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallBif _ _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | Branch _ _ _ _ _ => exact allowed.elim
  | Switch _ _ _ _ _ => exact allowed.elim
  | TailCallFun _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial

theorem header_f0 {flag : Bool} {instrs : List ssa.SsaInstr} (rows : ∀ ins ∈ instrs, F0Emit direct made ins) :
    ∀ ins ∈ headerInstructions flag instrs, F0Emit direct made ins := by
  unfold headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction of F0 rows whose only raising block has no predecessor keeps
F0 rows, and leaves only non-raising F0 terminators. -/
theorem compacted_f0 {avoid : Nat} {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : RowsOk direct made avoid source.val) (entry : avoid ≠ 0) :
    ∀ final ∈ output.val, (∀ ins ∈ final.instrs.val, F0Emit direct made ins) ∧ F0TermOut direct final.term := by
  obtain ⟨visited, ids, count, beforeHeaders, headers, size, _, correct, number, layout, _, marks⟩ :=
    compact_and_mark_loop_layout fits run
  intro final member
  obtain ⟨r, atR⟩ := List.getElem?_of_mem member
  have rInside := (List.getElem?_eq_some_iff.mp atR).1
  obtain ⟨idsLength, _, assigned⟩ := compact_ids_rank number
  rw [deref_val] at idsLength assigned
  have beforeInside : r < beforeHeaders.val.length := by rw [← marks.1]; exact rInside
  have rankBound : r < reachableRank ids.val ids.val.length := by
    rw [idsLength, size, ← layout.1]; exact beforeInside
  obtain ⟨k, _, kInside, present, rank⟩ := rank_origin ids.val ids.val.length (le_refl _) r rankBound
  cases idAt : ids.val[k]? with
  | none => simp [idAt] at present
  | some id =>
    have idPresent : id ≠ ssa.verify.NONE := by simpa [idAt] using present
    have kSource : k < source.val.length := by rw [← size, ← idsLength]; exact kInside
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 k (by rw [← size, ← idsLength]; exact kInside) id source.val[k] idAt idPresent
        (List.getElem?_eq_getElem kSource)
    rw [rank] at atMoved
    obtain ⟨result, flag, atResult, _, shape, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = final := Option.some.inj (atResult.symm.trans atR)
    -- the retained source block is reachable, hence not `avoid`
    have visitedK : visited.val[k]? ≠ some ssa.verify.NONE := by
      intro sentinel
      have := assigned k (by rw [← idsLength]; exact kInside)
      rw [idAt, compactId, ite_eq_left sentinel] at this
      exact idPresent (UScalar.eq_of_val_eq (by simpa [none_val] using this))
    have seen : marked visited.val k := by
      unfold marked slot
      have kVisited : k < visited.val.length := by rw [size]; exact kSource
      rw [List.getElem?_eq_getElem kVisited] at visitedK ⊢
      simpa using visitedK
    have away := reachable_avoid rows entry ((correct k).mp seen)
    obtain ⟨instrsOk, termOk⟩ := rows k source.val[k] (List.getElem?_eq_getElem kSource)
    obtain ⟨_, _, instrsRun, termRun⟩ := remapped
    refine ⟨?_, ?_⟩
    · rw [instructions, remap_instrs_f0 instrsOk instrsRun]
      exact header_f0 instrsOk
    · rw [shape]
      exact remap_term_out termRun termOk away
