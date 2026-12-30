import BeamcProofs.Opt.Extracted.SinkWindow
/-
  Facts a sink sweep reads off the function it scans.

  A reference run reaches a PC of a row only along block edges from the
  entry (`ReferenceRun.reach`). The use scan computes the uses of every
  instruction and terminator (`use_blocks_visits`), and they are the operands
  the verifier lists (`opt_instr_uses_eq`, `opt_term_uses_eq`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets)

/-- **A reached PC lies in a reached row.** A reference run of a lowered
function reaches a PC of a row only along block edges from the entry. -/
theorem ReferenceRun.reach {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun code.cfg runtime program process args callers state)
    {r k : Nat} {blk : ssa.SsaBlock} (rowAt : f.blocks.val[r]? = some blk) (within : k ≤ blk.instrs.val.length)
    (at_ : state.frame.point.pc = blockPc f base r + k) : Reach f r := by
  induction run generalizing r k blk with
  | entry =>
    obtain ⟨zeroBlk, zeroAt⟩ : ∃ blk, f.blocks.val[0]? = some blk := by
      have head := code.entryRead
      rw [List.head?_eq_getElem?] at head
      exact ⟨_, head⟩
    have startPc : blockPc f base 0 = base := rfl
    obtain ⟨rfl, _⟩ := pc_eq zeroAt rowAt (i := 0) (Nat.zero_le _) within (by rw [startPc, ← at_]; rfl)
    exact .refl
  | @take before after writes reached _ edge ih =>
    have inside := reached.functionRun.inFunction code.closed
    rcases edge_shape code inside edge with
      ⟨row, col, rowBlk, instr, rowAt', colAt, position, ⟨advance, _⟩ | ⟨target, exit, targetInside, landed, _⟩⟩ |
      ⟨row, rowBlk, rowAt', position, id, member, tblk, targetAt, landed, _, notSwitch⟩
    · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      obtain ⟨rfl, _⟩ := pc_eq rowAt' rowAt (i := col + 1) (by omega) within
        (by rw [← at_, advance, position, Nat.add_assoc])
      exact ih rowAt' (Nat.le_of_lt colInside) position
    · obtain ⟨targetBlk, targetAt⟩ : ∃ blk, f.blocks.val[target.val]? = some blk :=
        ⟨_, List.getElem?_eq_getElem targetInside⟩
      obtain ⟨rfl, _⟩ := pc_eq targetAt rowAt (i := 0) (Nat.zero_le _) within (by rw [← at_, landed]; rfl)
      have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      exact (ih rowAt' (Nat.le_of_lt colInside) position).tail
        ⟨rowBlk, rowAt', List.mem_append_left _ (exitTargets_mem colAt exit)⟩
    · obtain ⟨rfl, _⟩ := pc_eq targetAt rowAt (i := 0) (Nat.zero_le _) within (by rw [← at_, landed]; rfl)
      exact (ih rowAt' (Nat.le_refl _) position).tail
        ⟨rowBlk, rowAt', List.mem_append_right _ (termTargets_arms member notSwitch)⟩

open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok) in
/-- The use scan of one block lists the uses of each of its instructions. -/
theorem block_scan_visits {b : Usize} {blk : ssa.SsaBlock} {site site' : alloc.vec.Vec U32}
    {us us' : alloc.vec.Vec ssa.ValId} {term : ssa.SsaTerm}
    (run : opt.sink.use_blocks_loop0_loop0 site us b blk 0#usize = ok (site', us', term)) :
    term = blk.term ∧ ∀ (k : Nat) ins, blk.instrs.val[k]? = some ins →
      ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses := by
  unfold opt.sink.use_blocks_loop0_loop0 at run
  refine Extracted.loop_partial _ (fun (state : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × Usize) =>
      ∀ (k : Nat) ins, k < state.2.2.val → blk.instrs.val[k]? = some ins →
        ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (fun (result : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × ssa.SsaTerm) => result.2.2 = blk.term ∧
      ∀ (k : Nat) ins, blk.instrs.val[k]? = some ins →
        ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses)
    ?_ _ (fun k _ below _ => by simp at below) _ run
  rintro ⟨current, buffer, k⟩ invariant
  simp only at invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      refine ⟨rfl, fun i ins at_ => invariant i ins ?_ at_⟩
      have := (List.getElem?_eq_some_iff.mp at_).1
      change ¬k.val < blk.instrs.val.length at exhausted
      omega
  · rintro ⟨next, buffer', k'⟩ advancing
    simp only [opt.sink.use_blocks_loop0_loop0.body] at advancing
    split at advancing
    · obtain ⟨cleared, clear, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨ins, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨uses, listed, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      have empty := BeamcProofs.Opt.Escape.uses_buffer_empty _ _ clear
      subst empty
      obtain ⟨inside, insAt⟩ := vidx_ok _ _ _ read
      have nextIndex := add1_ok _ _ increment
      intro i ins' below at_
      simp only at below
      by_cases last : i = k.val
      · subst last
        rw [List.getElem?_eq_getElem inside, ← insAt] at at_
        cases Option.some.inj at_
        exact ⟨_, listed⟩
      · exact invariant i ins' (by omega) at_
    · simp at advancing

open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok) in
/-- **The use scan lists every instruction's and terminator's uses.** -/
theorem use_blocks_visits {f : ssa.SsaFunction} {site : alloc.vec.Vec U32} (run : opt.sink.use_blocks f = ok site) :
    ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (∀ (k : Nat) ins, blk.instrs.val[k]? = some ins →
        ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) ∧
      ∃ uses, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses := by
  unfold opt.sink.use_blocks at run
  obtain ⟨initial, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.sink.use_blocks_loop0 at run
  refine Extracted.loop_partial _ (fun (state : alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × Usize) =>
      ∀ (b : Nat) (blk : ssa.SsaBlock), b < state.2.2.val → f.blocks.val[b]? = some blk →
        (∀ (k : Nat) ins, blk.instrs.val[k]? = some ins →
          ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) ∧
        ∃ uses, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (fun _ => ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (∀ (k : Nat) ins, blk.instrs.val[k]? = some ins →
        ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) ∧
      ∃ uses, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    ?_ _ (fun b _ below => by simp at below) _ run
  rintro ⟨current, buffer, b⟩ invariant
  simp only at invariant
  constructor
  · intro result finished
    simp only [opt.sink.use_blocks_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i exhausted
      intro b' blk at_
      refine invariant b' blk ?_ at_
      have := (List.getElem?_eq_some_iff.mp at_).1
      change ¬b.val < f.blocks.val.length at exhausted
      omega
  · rintro ⟨next, buffer', b'⟩ advancing
    simp only [opt.sink.use_blocks_loop0.body] at advancing
    split at advancing
    · obtain ⟨blk, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨⟨scanned, buffer1, term⟩, scan, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨cleared, clear, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨termUses, listed, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨noted, note, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      obtain ⟨inside, blkAt⟩ := vidx_ok _ _ _ read
      have rowAt : f.blocks.val[b.val]? = some blk := by rw [List.getElem?_eq_getElem inside, blkAt]
      obtain ⟨sameTerm, visited⟩ := block_scan_visits scan
      subst sameTerm
      have empty := BeamcProofs.Opt.Escape.uses_buffer_empty _ _ clear
      subst empty
      have nextIndex := add1_ok _ _ increment
      intro b'' blk' below at_
      simp only at below
      by_cases last : b'' = b.val
      · subst last
        cases Option.some.inj (at_.symm.trans rowAt)
        exact ⟨visited, _, listed⟩
      · exact invariant b'' blk' (by omega) at_
    · simp at advancing

open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok push_ok) in
theorem push_all_result {args : Slice ssa.ValId} {out result : alloc.vec.Vec ssa.ValId}
    (run : opt.ir.push_all_loop args out 0#usize = ok result) : result.val = out.val ++ args.val := by
  unfold opt.ir.push_all_loop at run
  refine Extracted.loop_partial _ (fun (state : alloc.vec.Vec ssa.ValId × Usize) =>
      state.2.val ≤ args.val.length ∧ state.1.val ++ args.val.drop state.2.val = out.val ++ args.val)
    (fun final => final.val = out.val ++ args.val) ?_ _ ⟨Nat.zero_le _, by simp⟩ _ run
  rintro ⟨current, k⟩ ⟨bounded, invariant⟩
  simp only at bounded invariant
  constructor
  · intro final finished
    simp only [opt.ir.push_all_loop.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i exhausted
      cases Result.ok_injective finished
      have done : args.val.length ≤ k.val := by simpa using exhausted
      rw [← invariant, List.drop_eq_nil_of_le done, List.append_nil]
  · rintro ⟨next, k'⟩ advancing
    simp only [opt.ir.push_all_loop.body] at advancing
    split at advancing
    · rename_i active
      obtain ⟨item, read, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨pushed, push, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      obtain ⟨following, increment, advancing⟩ := (bind_eq_ok _ _ _).mp advancing
      cases Result.ok_injective advancing
      have inside : k.val < args.val.length := by simpa using active
      obtain ⟨_, itemAt⟩ := vidx_ok _ _ _ read
      have nextIndex := add1_ok _ _ increment
      refine ⟨by simp only; omega, ?_⟩
      simp only
      rw [push_ok _ _ _ push, nextIndex, ← invariant, itemAt]
      simp only [List.append_assoc, List.singleton_append]
      congr 1
      exact (List.drop_eq_getElem_cons inside).symm
    · simp at advancing

open BeamcProofs.Ssa (bind_eq_ok push_ok) in
/-- The production use list of an instruction is its verifier operand list. -/
theorem opt_instr_uses_eq {instruction : ssa.SsaInstr} {values : alloc.vec.Vec ssa.ValId}
    (computed : opt.ir.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierInstructionUses instruction := by
  cases instruction <;> simp only [verifierInstructionUses, opt.ir.instr_uses] at computed ⊢
  case' RecvWait timeout _ => cases timeout
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        replace more := push_ok _ _ _ more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | (unfold opt.ir.push_all at computed; replace computed := push_all_result computed)
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append, Option.toList, alloc.vec.Vec.deref]

open BeamcProofs.Ssa (bind_eq_ok push_ok) in
/-- The production use list of a lowered terminator is its verifier operand list. -/
theorem opt_term_uses_eq {term : ssa.SsaTerm} {values : alloc.vec.Vec ssa.ValId}
    (lowers : ∀ selector kind cases default args, term ≠ .Switch selector kind cases default args)
    (computed : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierTerminatorUses term := by
  cases term
  case Switch selector kind cases default args => exact (lowers selector kind cases default args rfl).elim
  all_goals simp only [verifierTerminatorUses, opt.ir.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := push_ok _ _ _ more
        | (unfold opt.ir.push_all at more; replace more := push_all_result more)
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | (unfold opt.ir.push_all at computed; replace computed := push_all_result computed)
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append, alloc.vec.Vec.deref]

end BeamcProofs.Opt.Extracted.SinkLayout
