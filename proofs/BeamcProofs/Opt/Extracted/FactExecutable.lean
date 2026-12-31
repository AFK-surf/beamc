import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.LocalInductiveChecks
import BeamcProofs.Opt.FullPassSound.Fold.Executable

namespace BeamcProofs.Opt.Extracted.FactExecutable

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun)
open LocalInductive (slice_read)

private abbrev Stack := opt.util.Stack U32

private def stackRows (s : Stack) : List Nat :=
  (Extracted.pending s).reverse.map UScalar.val

private def onStack (s : Stack) (i : Nat) : Prop :=
  i ∈ stackRows s

private structure Delta (old now : opt.util.BitSet) (work next : Stack)
    (added : Nat → Prop) : Prop where
  bound : next.len.val ≤ next.items.val.length
  bitmap : ∀ i, bmem now i = true ↔ bmem old i = true ∨ added i
  pending : ∀ i, onStack next i ↔ onStack work i ∨ (added i ∧ bmem old i = false)

private theorem Delta.none {bits : opt.util.BitSet} {s : Stack} {P : Nat → Prop}
    (bounded : s.len.val ≤ s.items.val.length) (absent : ∀ i, ¬P i) : Delta bits bits s s P :=
  ⟨bounded, fun i => by simp [absent i], fun i => by simp [absent i]⟩

private theorem Delta.congr {old now : opt.util.BitSet} {work next : Stack} {P Q : Nat → Prop}
    (step : Delta old now work next P) (same : ∀ i, P i ↔ Q i) :
    Delta old now work next Q :=
  ⟨step.bound, fun i => by rw [step.bitmap, same], fun i => by rw [step.pending, same]⟩

private theorem Delta.trans {a b c : opt.util.BitSet} {s t u : Stack} {P Q : Nat → Prop}
    (before : Delta a b s t P) (after : Delta b c t u Q) :
    Delta a c s u (fun i => P i ∨ Q i) := by
  refine ⟨after.bound, fun i => by rw [after.bitmap, before.bitmap, or_assoc], fun i => ?_⟩
  rw [after.pending, before.pending]
  have known := before.bitmap i
  cases old : bmem a i <;> cases middle : bmem b i <;> simp_all

private theorem insert_delta {old now : opt.util.BitSet} {work next : Stack} {id : U32} {inserted : Bool}
    (bounded : work.len.val ≤ work.items.val.length)
    (ran : old.insert (UScalar.cast .Usize id) = ok (inserted, now))
    (pushed : (if inserted then opt.util.Stack.push core.marker.CopyU32 work id else ok work) = ok next) :
    Delta old now work next (· = id.val) := by
  obtain ⟨_, run, update⟩ := insert_spec old (UScalar.cast .Usize id)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (ran.symm.trans run))
  have membership : ∀ i, bmem now i = true ↔ bmem old i = true ∨ i = id.val := by
    intro i
    simp only [update, cast_usize, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, membership, ?_⟩
  · cases marked : bmem old id.val
    · simp only [cast_usize, marked, Bool.not_false, ite_true] at pushed
      exact (stack_push_pending bounded pushed).1
    · simp only [cast_usize, marked, Bool.not_true, Bool.false_eq_true, ite_false] at pushed
      cases Result.ok_injective pushed
      exact bounded
  · intro i
    cases marked : bmem old id.val
    · simp only [cast_usize, marked, Bool.not_false, ite_true] at pushed
      unfold onStack stackRows
      rw [(stack_push_pending bounded pushed).2, List.reverse_append, List.map_append, List.mem_append]
      simp only [List.reverse_singleton, List.map_singleton, List.mem_singleton]
      exact ⟨fun found => found.elim (fun same => .inr ⟨same, same.symm ▸ marked⟩) Or.inl,
        fun found => found.elim Or.inr (fun added => .inl added.1)⟩
    · simp only [cast_usize, marked, Bool.not_true, Bool.false_eq_true, ite_false] at pushed
      cases Result.ok_injective pushed
      exact ⟨Or.inl, fun present => present.elim (fun old => old) (fun ⟨same, absent⟩ =>
        False.elim (Bool.noConfusion (marked.symm.trans (same ▸ absent))))⟩

private def SideExit (n : Nat) (ins : ssa.SsaInstr) (i : Nat) : Prop :=
  ∃ target : U32, opt.ir.instr_side_exit ins = ok (some target) ∧ target.val < n ∧ target.val = i

private theorem side_delta {n : Usize} {ins : ssa.SsaInstr} {old now : opt.util.BitSet} {s t : Stack}
    (bounded : s.len.val ≤ s.items.val.length)
    (ran : opt.facts.queue_executable_side_exit ins n old s = ok (now, t)) :
    Delta old now s t (SideExit n.val ins) := by
  unfold opt.facts.queue_executable_side_exit at ran
  obtain ⟨out, side, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases out
  · cases Result.ok_injective ran
    exact Delta.none bounded (by intro i claim; simp [SideExit, side] at claim)
  · rename_i target
    simp only [lift, bind_ok] at ran
    split at ran
    · rename_i inside
      obtain ⟨⟨inserted, bits⟩, put, ran⟩ := (bind_eq_ok _ _ _).mp ran
      have ⟨same, pushed⟩ : bits = now ∧
          (if inserted then opt.util.Stack.push core.marker.CopyU32 s target else ok s) = ok t := by
        cases inserted
        · cases Result.ok_injective ran
          exact ⟨rfl, rfl⟩
        · obtain ⟨_, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
          cases Result.ok_injective ran
          exact ⟨rfl, pushed⟩
      subst now
      have grew := insert_delta bounded put pushed
      refine grew.congr (fun i => ⟨?_, ?_⟩)
      · intro here
        exact ⟨target, side, by simpa using inside, here.symm⟩
      · rintro ⟨other, same, _, here⟩
        rw [side] at same
        exact here.symm.trans (congrArg UScalar.val (Option.some.inj (Result.ok_injective same))).symm
    · rename_i outside
      cases Result.ok_injective ran
      exact Delta.none bounded (by
        rintro i ⟨q, exitAt, fit, _⟩
        rw [side] at exitAt
        cases Option.some.inj (Result.ok_injective exitAt)
        exact outside (by simpa using fit))


private def NormalExit (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (vals : Slice witness.ValFact) (term : ssa.SsaTerm) (site : U32 × U32) (i : Nat) : Prop :=
  site.2.val < f.blocks.val.length ∧ site.2.val = i ∧
    ∃ refined, opt.facts.refine_arm f defs vals term site.1 = ok refined ∧ refined.feasible = true

private theorem arm_delta {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {term : ssa.SsaTerm} {arm target : U32}
    {old now : opt.util.BitSet} {s t : Stack}
    (bounded : s.len.val ≤ s.items.val.length)
    (ran : opt.facts.queue_executable_arm f defs vals term (arm, target) old s = ok (now, t)) :
    Delta old now s t (NormalExit f defs vals term (arm, target)) := by
  simp only [opt.facts.queue_executable_arm, lift, bind_ok] at ran
  change (if UScalar.cast .Usize target < f.blocks.len then do
      let refined ← opt.facts.refine_arm f defs vals term arm
      if refined.feasible then do
        let (inserted, bits) ← old.insert (UScalar.cast .Usize target)
        if inserted then
          let stack ← opt.util.Stack.push core.marker.CopyU32 s target
          ok (bits, stack)
        else ok (bits, s)
      else ok (old, s)
    else ok (old, s)) = ok (now, t) at ran
  split at ran
  · rename_i inside
    obtain ⟨refined, formed, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran
    · rename_i feasible
      obtain ⟨⟨inserted, bits⟩, put, ran⟩ := (bind_eq_ok _ _ _).mp ran
      have ⟨same, pushed⟩ : bits = now ∧
          (if inserted then opt.util.Stack.push core.marker.CopyU32 s target else ok s) = ok t := by
        cases inserted
        · cases Result.ok_injective ran
          exact ⟨rfl, rfl⟩
        · obtain ⟨_, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
          cases Result.ok_injective ran
          exact ⟨rfl, pushed⟩
      subst now
      refine (insert_delta bounded put pushed).congr (fun i => ⟨?_, ?_⟩)
      · intro here
        exact ⟨by simpa using inside, here.symm, refined, formed, feasible⟩
      · exact fun exit => exit.2.1.symm
    · rename_i infeasible
      cases Result.ok_injective ran
      exact Delta.none bounded (by
        rintro i ⟨_, _, other, same, yes⟩
        cases Result.ok_injective (formed.symm.trans same)
        exact infeasible yes)
  · rename_i outside
    cases Result.ok_injective ran
    exact Delta.none bounded (by
      intro i exit
      exact outside (by simpa using exit.1))

private def Visited {T : Type} (entries : List T) (edge : T → Nat → Prop) (cursor : Nat) (i : Nat) : Prop :=
  ∃ x ∈ entries.take cursor, edge x i

private theorem sweep {T : Type} (entries : List T) (edge : T → Nat → Prop)
    (body : (opt.util.BitSet × Stack × Usize) →
      Result (ControlFlow (opt.util.BitSet × Stack × Usize) (opt.util.BitSet × Stack)))
    {old now : opt.util.BitSet} {work next : Stack} (bounded : work.len.val ≤ work.items.val.length)
    (stop : ∀ bits stack i out, body (bits, stack, i) = ok (done out) →
      out = (bits, stack) ∧ entries.length ≤ i.val)
    (step : ∀ bits stack i bitsNext stackNext j, stack.len.val ≤ stack.items.val.length →
      body (bits, stack, i) = ok (cont (bitsNext, stackNext, j)) →
      ∃ x, entries[i.val]? = some x ∧ j.val = i.val + 1 ∧
        Delta bits bitsNext stack stackNext (edge x))
    (ran : loop body (old, work, 0#usize) = ok (now, next)) :
    Delta old now work next (fun i => ∃ x ∈ entries, edge x i) := by
  refine loop_partial _ (fun state => Delta old state.1 work state.2.1 (Visited entries edge state.2.2.val))
    (fun out => Delta old out.1 work out.2 (fun i => ∃ x ∈ entries, edge x i))
    ?_ _ (Delta.none bounded (by intro i; simp [Visited])) _ ran
  rintro ⟨bits, stack, cursor⟩ scanned
  constructor
  · intro out stopped
    obtain ⟨rfl, finished⟩ := stop bits stack cursor out stopped
    exact scanned.congr (fun i => by simp [Visited, List.take_of_length_le finished])
  · rintro ⟨bitsNext, stackNext, j⟩ advanced
    obtain ⟨x, found, moved, changeBits⟩ := step bits stack cursor bitsNext stackNext j scanned.bound advanced
    apply (scanned.trans changeBits).congr
    intro target
    change _ ↔ Visited entries edge j.val target
    rw [moved]
    unfold Visited
    rw [List.take_add_one, found]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨prior, read, exits⟩ | new)
      · exact ⟨prior, .inl read, exits⟩
      · exact ⟨x, .inr rfl, new⟩
    · rintro ⟨site, before | here, exits⟩
      · exact .inl ⟨site, before, exits⟩
      · exact .inr (here ▸ exits)

private theorem side_exits {ins : Slice ssa.SsaInstr} {n : Usize}
    {old now : opt.util.BitSet} {s t : Stack} (bounded : s.len.val ≤ s.items.val.length)
    (ran : opt.facts.queue_executable_side_exits ins n old s = ok (now, t)) :
    Delta old now s t (fun i => ∃ instr ∈ ins.val, SideExit n.val instr i) := by
  unfold opt.facts.queue_executable_side_exits opt.facts.queue_executable_side_exits_loop at ran
  refine sweep ins.val (SideExit n.val) _ bounded ?_ ?_ ran
  · intro bits stack i out stopped
    simp only [opt.facts.queue_executable_side_exits_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      exact ⟨rfl, by simpa using outside⟩
  · intro bits stack i bitsNext stackNext j within advanced
    simp only [opt.facts.queue_executable_side_exits_loop.body] at advanced
    split at advanced
    · obtain ⟨_, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, queued, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact ⟨_, slice_read read, add1_ok _ _ moved, side_delta within queued⟩
    · cases Result.ok_injective advanced

private theorem normal_arms {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {term : ssa.SsaTerm}
    {old now : opt.util.BitSet} {s t : Stack} (bounded : s.len.val ≤ s.items.val.length)
    (ran : opt.facts.queue_executable_arms f defs vals term old s = ok (now, t)) :
    ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new (U32 × U32)) = ok arms ∧
      Delta old now s t (fun i => ∃ site ∈ arms.val, NormalExit f defs vals term site i) := by
  unfold opt.facts.queue_executable_arms at ran
  obtain ⟨arms, walked, ran⟩ := (bind_eq_ok _ _ _).mp ran
  unfold opt.facts.queue_executable_arms_loop at ran
  refine ⟨arms, walked, sweep arms.val (NormalExit f defs vals term) _ bounded ?_ ?_ ran⟩
  · intro bits stack i out stopped
    simp only [opt.facts.queue_executable_arms_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      exact ⟨rfl, by simpa using outside⟩
  · intro bits stack i bitsNext stackNext j within advanced
    simp only [opt.facts.queue_executable_arms_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨arm, target⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, queued, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
      exact ⟨(arm, target), List.getElem?_eq_some_iff.mpr ⟨inside, found.symm⟩,
        add1_ok _ _ moved, arm_delta within queued⟩
    · cases Result.ok_injective advanced


private theorem block_exits {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {row : U32} {blk : ssa.SsaBlock}
    {old middle now : opt.util.BitSet} {work pending next : Stack}
    (found : f.blocks.val[row.val]? = some blk) (bounded : work.len.val ≤ work.items.val.length)
    (side : opt.facts.queue_executable_side_exits blk.instrs.deref f.blocks.len old work = ok (middle, pending))
    (normal : opt.facts.queue_executable_arms f defs vals blk.term middle pending = ok (now, next)) :
    Delta old now work next (ExecutableEdge f defs vals row.val) := by
  have failed := side_exits bounded side
  obtain ⟨arms, armRows, selected⟩ := normal_arms failed.bound normal
  refine (failed.trans selected).congr (fun target => ⟨?_, ?_⟩)
  · rintro (⟨ins, member, id, exits, within, rfl⟩ | ⟨⟨arm, id⟩, member, within, rfl, refined, view, yes⟩)
    · exact ⟨by simpa using within, blk, found, .inl ⟨ins, by simpa only [BeamcProofs.Ssa.deref_val] using member, id, rfl, exits⟩⟩
    · exact ⟨within, blk, found, .inr ⟨arm, id, arms, refined, rfl, armRows, member, view, yes⟩⟩
  · rintro ⟨within, other, atRow, exit⟩
    cases Option.some.inj (atRow.symm.trans found)
    rcases exit with ⟨ins, member, id, index, splitAt⟩ |
      ⟨arm, id, actual, refined, index, list, member, view, yes⟩
    · exact .inl ⟨ins, by simpa only [BeamcProofs.Ssa.deref_val] using member, id, splitAt, by simpa [index] using within, index⟩
    · cases Result.ok_injective (list.symm.trans armRows)
      exact .inr ⟨(arm, id), member, by simpa [index] using within, index, refined, view, yes⟩

private theorem run_loop {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : alloc.vec.Vec witness.ValFact} {initial final : opt.util.BitSet} {work : Stack}
    (bounded : work.len.val ≤ work.items.val.length)
    (initialRun : ExecutableRun f defs vals.deref (fun i => bmem initial i = true) (stackRows work))
    (ran : opt.facts.executable_loop defs f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types f.blocks.len initial vals work = ok final) :
    ExecutableRun f defs vals.deref (fun i => bmem final i = true) [] := by
  unfold opt.facts.executable_loop at ran
  refine loop_partial _
    (fun state : opt.util.BitSet × Stack => state.2.len.val ≤ state.2.items.val.length ∧
      ExecutableRun f defs vals.deref (fun i => bmem state.1 i = true) (stackRows state.2))
    (fun final => ExecutableRun f defs vals.deref (fun i => bmem final i = true) [])
    ?_ _ ⟨bounded, initialRun⟩ _ ran
  rintro ⟨seen, stack⟩ ⟨bounded, walked⟩
  constructor
  · intro out stopped
    simp only [opt.facts.executable_loop.body, opt.util.Stack.is_empty, bind_ok] at stopped
    split at stopped
    · rename_i empty
      cases Result.ok_injective stopped
      have zero : stack.len = 0#usize := of_decide_eq_true empty
      have pendingEmpty : stackRows stack = [] := by simp [stackRows, Extracted.pending, zero]
      exact pendingEmpty ▸ walked
    · simp [bind_eq_ok, lift, bind_ok] at stopped
  · rintro ⟨seenNext, stackNext⟩ advanced
    simp only [opt.facts.executable_loop.body, opt.util.Stack.is_empty, bind_ok] at advanced
    split at advanced
    · cases Result.ok_injective advanced
    · obtain ⟨⟨row, rest⟩, popped, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨block, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, side, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, normal, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨_, shape⟩ := stack_take_pending popped
      have pendingPop : stackRows stack = row.val :: stackRows rest := by
        simp [stackRows, shape]
      obtain ⟨inside, blockAt⟩ := vidx_ok _ _ _ read
      have found : f.blocks.val[row.val]? = some block := by
        rw [← cast_usize row]
        exact List.getElem?_eq_some_iff.mpr ⟨inside, blockAt.symm⟩
      have grew := block_exits found (stack_take_pending popped).1 side normal
      refine ⟨grew.bound, .pop (pendingPop ▸ walked) grew.bitmap (fun i => ?_)⟩
      rw [show i ∈ stackRows stackNext ↔ _ from grew.pending i]
      rw [Bool.eq_false_iff]
      rfl

/-- The exact production bitmap is the result of the existing executable-row
walk over the side-exit and feasible-arm relation. -/
theorem executable_run {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {defs : Slice opt.cfg.DefSite} {bits : opt.util.BitSet}
    (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.executable p fi defs facts = ok bits) :
    (f.blocks.val.length = 0 ∧ ∀ i, bmem bits i = false) ∨
    ∃ vals, facts.vals.val[fi.val]? = some vals ∧
      ExecutableRun f defs vals.deref (fun i => bmem bits i = true) [] := by
  simp only [opt.facts.executable] at ran
  obtain ⟨_, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex] at found
  cases Option.some.inj found
  obtain ⟨_, created, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, made, markEmpty⟩ := new_spec f.blocks.len
  cases Result.ok_injective (created.symm.trans made)
  split at ran
  · rename_i noBlocks
    cases Result.ok_injective ran
    exact .inl ⟨by simpa using congrArg UScalar.val noBlocks, markEmpty⟩
  · rename_i inFunction
    obtain ⟨vals, valueRow, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, createdStack, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, seen⟩, marked, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨stack, queued, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨valid, atRow⟩ := vidx_ok _ _ _ valueRow
    have nonempty : 0 < f.blocks.val.length := by
      by_contra! no
      apply inFunction
      apply UScalar.eq_of_val_eq
      simpa using Nat.eq_zero_of_le_zero no
    simp only [opt.util.Stack.new] at createdStack
    cases Result.ok_injective createdStack
    obtain ⟨_, setEntry, update⟩ := insert_spec _ (0#usize)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (marked.symm.trans setEntry))
    obtain ⟨bounded, shape⟩ := stack_push_pending (by simp) queued
    have rootOnly : (fun i => bmem seen i = true) = (· = 0) := by
      funext i
      apply propext
      simp [update, markEmpty]
    have rootStack : stackRows stack = [0] := by
      unfold stackRows
      rw [shape]
      simp [Extracted.pending]
    simp only [queued, bind_ok] at ran
    exact .inr ⟨vals, List.getElem?_eq_some_iff.mpr ⟨valid, atRow.symm⟩,
      run_loop bounded (rootStack.symm ▸ rootOnly.symm ▸ ExecutableRun.entry nonempty) ran⟩

end BeamcProofs.Opt.Extracted.FactExecutable
