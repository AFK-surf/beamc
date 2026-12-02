import BeamcProofs.Opt.FullPassSound.Fold.Rows

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- The successors inserted by the production executable-block walk.
Instruction side exits are inserted unconditionally. Normal successors
are inserted only when the extracted refinement of that arm is feasible. -/
def ExecutableEdge (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (values : Slice witness.ValFact) (sourceRow target : Nat) : Prop :=
  target < f.blocks.val.length ∧
    ∃ block, f.blocks.val[sourceRow]? = some block ∧
      ((∃ instruction ∈ block.instrs.val, ∃ destination : ssa.BlockId,
        destination.val = target ∧ opt.ir.instr_side_exit instruction = ok (some destination)) ∨
      (∃ (arm : U32) (destination : ssa.BlockId) (arms : alloc.vec.Vec (U32 × ssa.BlockId))
        (refined : opt.facts.EdgeRefine),
        destination.val = target ∧
        opt.ir.term_arms block.term (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms ∧
        (arm, destination) ∈ arms.val ∧
        opt.facts.refine_arm f defs values block.term arm = ok refined ∧ refined.feasible = true))

/-- The worklist transitions of Rust `opt::facts::executable` expressed
with set membership for the bitmap and the pending stack. The walk itself
is outside the Opt extraction. Each popped row inserts exactly its bounded
side exits and feasible arms, pushing a row only on its first insertion. -/
inductive ExecutableRun (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (values : Slice witness.ValFact) : (Nat → Prop) → List Nat → Prop where
  | empty : f.blocks.val.length = 0 → ExecutableRun f defs values (fun _ => False) []
  | entry : 0 < f.blocks.val.length → ExecutableRun f defs values (· = 0) [0]
  | pop {seen seen' : Nat → Prop} {row : Nat} {rest next : List Nat} :
      ExecutableRun f defs values seen (row :: rest) →
      (∀ b, seen' b ↔ seen b ∨ ExecutableEdge f defs values row b) →
      (∀ b, b ∈ next ↔ b ∈ rest ∨ (ExecutableEdge f defs values row b ∧ ¬ seen b)) →
      ExecutableRun f defs values seen' next

private theorem ExecutableRun.processed_closed {f defs values seen pending}
    (run : ExecutableRun f defs values seen pending) :
    ∀ sourceRow, seen sourceRow → sourceRow ∉ pending →
      ∀ target, ExecutableEdge f defs values sourceRow target → seen target := by
  induction run with
  | empty => exact fun _ impossible => False.elim impossible
  | entry =>
    intro sourceRow atEntry processed
    change sourceRow = 0 at atEntry
    subst sourceRow
    exact (processed List.mem_cons_self).elim
  | @pop old new row rest next prior inserted waiting ih =>
    intro sourceRow marked processed target edge
    have notWaiting : sourceRow ∉ rest := fun found =>
      processed ((waiting sourceRow).mpr (.inl found))
    have earlier : old sourceRow := by
      by_contra absent
      have discovered := ((inserted sourceRow).mp marked).resolve_left absent
      exact processed ((waiting sourceRow).mpr (.inr ⟨discovered, absent⟩))
    apply (inserted target).mpr
    by_cases current : sourceRow = row
    · exact .inr (current ▸ edge)
    · exact .inl (ih sourceRow earlier (by simp [current, notWaiting]) target edge)

private theorem ExecutableRun.marks_entry {f defs values seen pending}
    (run : ExecutableRun f defs values seen pending) (nonempty : 0 < f.blocks.val.length) :
    seen 0 := by
  induction run with
  | empty size => omega
  | entry => rfl
  | pop _ inserted _ ih => exact (inserted 0).mpr (.inl ih)

/-- Exhausting the executable stack covers every path of the precise
production side-exit and feasible-normal-edge relation. -/
theorem ExecutableRun.covers {f defs values seen} (run : ExecutableRun f defs values seen [])
    (nonempty : 0 < f.blocks.val.length) {target : Nat}
    (path : Relation.ReflTransGen (ExecutableEdge f defs values) 0 target) :
    seen target := by
  induction path with
  | refl => exact run.marks_entry nonempty
  | tail _ edge ih => exact run.processed_closed _ ih (List.not_mem_nil) _ edge

theorem ExecutableRun.execContains {f defs values seen}
    (run : ExecutableRun f defs values seen []) {facts : opt.facts.Facts}
    {fi target : Usize} {bits : opt.util.BitSet}
    (nonempty : 0 < f.blocks.val.length)
    (stored : facts.exec.val[fi.val]? = some bits)
    (marks : ∀ b, seen b ↔ BeamcCore.Opt.InterfProofs.bmem bits b = true)
    (path : Relation.ReflTransGen (ExecutableEdge f defs values) 0 target.val) :
    execContains facts fi target true := by
  refine ⟨bits, stored, ?_⟩
  rw [BeamcCore.Opt.InterfProofs.contains_eq]
  exact congrArg ok ((marks _).mp (run.covers nonempty path))

end BeamcProofs.Opt.FullPassSound.Fold
