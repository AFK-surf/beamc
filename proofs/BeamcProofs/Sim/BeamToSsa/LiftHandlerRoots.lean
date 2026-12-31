import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin
import BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry
import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
import Batteries.Tactic.OpenPrivate

/-! # The recorded stack at a handler's label is the stack that ends in its row

The lifter's handler analysis records one handler stack per block. A `try` or `catch` records at its label the stack
with its own row on top, and every later stack that still has the row grew over that one: pops only drop rows from the
top, and a `trim` fits only an empty stack. So at any cursor, each prefix of the handler stack that ends in a row is
the stack recorded at the row's label (`walked_rooted`). An exception that enters the innermost
handler therefore finds, at the handler's block, the handler stack of the cursor it came from. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerRoots

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open LiftHandlerAnalysis (Stack Recorded LabelBlock Grows AnalysisWalk)
open LiftHandlerOrigin (Rows RecP Same)
open LiftMixed (analysisTables)

open private copied_handler_prefix from BeamcProofs.Sim.BeamToSsa.LiftMixed

set_option maxHeartbeats 1000000

/-- Each prefix of `st` that ends in a row is recorded in `s` at the block of the row's label. -/
def Rooted (s : FnLift) (st : Rows) : Prop :=
  ∀ (pre : List (U32 × U32 × Bool)) (y lab : U32) (isCatch : Bool) (target : Usize),
    pre ++ [(y, lab, isCatch)] <+: st.val → LabelBlock s lab target →
      ∃ full : Rows, full.val = pre ++ [(y, lab, isCatch)] ∧ Recorded s target.val full

theorem Rooted.empty {s : FnLift} {st : Rows} (none : st.val = []) : Rooted s st := by
  intro pre y lab isCatch target below
  rw [none] at below
  have := below.length_le
  simp at this

theorem Rooted.mono {s t : FnLift} {st : Rows} (held : Rooted s st) (grows : Grows s t) : Rooted t st := by
  intro pre y lab isCatch target below named
  obtain ⟨full, shape, recorded⟩ := held pre y lab isCatch target below (named.frozen grows)
  exact ⟨full, shape, grows.kept _ _ recorded⟩

theorem Rooted.shrink {s : FnLift} {st st' : Rows} (held : Rooted s st) (below : st'.val <+: st.val) :
    Rooted s st' :=
  fun pre y lab isCatch target inner => held pre y lab isCatch target (inner.trans below)

/-- A stack with one more row, itself recorded at the row's label. -/
theorem Rooted.push {s : FnLift} {st st' : Rows} {y lab : U32} {isCatch : Bool} (held : Rooted s st)
    (grown : st'.val = st.val ++ [(y, lab, isCatch)])
    (recorded : ∀ target, LabelBlock s lab target → Recorded s target.val st') : Rooted s st' := by
  intro pre y' lab' isCatch' target below named
  rw [grown] at below
  rcases List.prefix_concat_iff.mp below with whole | inner
  · obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    obtain ⟨rfl, rfl, rfl⟩ : y' = y ∧ lab' = lab ∧ isCatch' = isCatch := by simpa using same
    exact ⟨st', grown, recorded target named⟩
  · exact held pre y' lab' isCatch' target inner named

/-- A stack transition that fits drops rows from the top or pushes one. -/
theorem apply_stack_shape {st st' : Rows} {e : BeamcCore.Lift.ssa.lift.Eff}
    (run : FnLift.apply_stack st e = ok (true, st')) :
    st'.val <+: st.val ∨ ∃ row, e.push = some row ∧ st'.val = st.val ++ [row] := by
  unfold FnLift.apply_stack at run
  obtain ⟨st1, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first : (e.push = none ∧ st1.val = st.val) ∨ ∃ row, e.push = some row ∧ st1.val = st.val ++ [row] := by
    cases push : e.push with
    | none =>
      rw [push] at pushRun
      exact .inl ⟨rfl, by rw [Result.ok_injective pushRun]⟩
    | some row =>
      rw [push] at pushRun
      exact .inr ⟨row, rfl, BeamcProofs.Ssa.push_ok _ _ _ pushRun⟩
  have trimmed {st2 : Rows} {k : Usize}
      (run : (if k = alloc.vec.Vec.len st2 then do
          let b ← alloc.vec.Vec.is_empty st2
          ok (b, st2)
        else ok (false, st2)) = ok (true, st')) : st'.val = [] := by
    split at run
    · obtain ⟨b, isEmpty, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have none : decide (st2.val.length = 0) = true := Result.ok_injective isEmpty
      exact List.length_eq_zero_iff.mp (of_decide_eq_true none)
    · cases Result.ok_injective run
  cases pop : e.pop with
  | none =>
    rw [pop] at run
    dsimp only at run
    split at run
    · obtain ⟨⟨st2, k⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      left
      rw [trimmed (st2 := st2) (k := k) run]
      exact List.nil_prefix
    · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
      rcases first with ⟨_, same⟩ | pushed
      · exact .inl (by rw [same])
      · exact .inr pushed
  | some y =>
    left
    rw [pop] at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    split at run
    · cases Result.ok_injective run
    · rename_i filled
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨slot, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      change (if (slot != y) = true then ok (false, st1) else _) = _ at run
      by_cases different : (slot != y) = true
      · simp only [ite_eq_left different] at run
        cases Result.ok_injective run
      · simp only [ite_eq_right different] at run
        obtain ⟨n, computed, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨copied, copiedRun, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨⟨st2, k⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
          simp only [Aeneas.Std.uncurry_apply_pair] at run
          split at run
          · obtain ⟨isEmpty, same⟩ := Prod.mk.inj (Result.ok_injective run)
            have none : st2.val.length = 0 := of_decide_eq_true isEmpty
            rw [← same, List.length_eq_zero_iff.mp none]
            exact List.nil_prefix
          · cases Result.ok_injective run
        · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
          have h := UScalar.sub_equiv (alloc.vec.Vec.len st1) 1#usize
          rw [computed] at h
          have index := h.2.1
          change st1.val.length = n.val + 1 at index
          rw [copied_handler_prefix copiedRun]
          rcases first with ⟨_, same⟩ | ⟨row, _, grown⟩
          · rw [same]
            exact List.take_prefix _ _
          · have size : n.val = st.val.length := by
              rw [grown, List.length_append, List.length_singleton] at index
              omega
            rw [grown, size, List.take_left]

/-! ## The analysis -/

/-- Every recorded stack is rooted. -/
def AllRooted (s : FnLift) : Prop := RecP (Rooted s) s

/-- One analysed instruction keeps every recorded stack, and the stack it leaves, rooted. -/
theorem instruction_rooted {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {st : Rows} {i : Usize}
    {out} {live : Bool} (run : FnLift.handler_instruction self input work st i = ok out) (success : out.1 = .Ok live)
    (all : AllRooted self) (here : Rooted self st) :
    AllRooted out.2.1 ∧ Rooted out.2.1 out.2.2.2 ∧ Grows self out.2.1 := by
  obtain ⟨keeps, result⟩ := LiftHandlerAnalysis.handler_instruction_facts run
  obtain ⟨e, _, apply, _, _, _, pushes⟩ := result live success
  have next : Rooted out.2.1 out.2.2.2 := by
    rcases apply_stack_shape apply with below | ⟨⟨y, lab, isCatch⟩, pushed, grown⟩
    · exact (here.mono keeps.grows).shrink below
    · exact (here.mono keeps.grows).push grown fun target named =>
        pushes y lab isCatch target pushed (named.frozen keeps.grows)
  refine ⟨?_, next, keeps.grows⟩
  exact LiftHandlerOrigin.handler_instruction_rec run success
    (fun b x recorded => (all b x recorded).mono keeps.grows) next

theorem reaches_rooted {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {st : Rows} {i stop : Usize} {out}
    (run : FnLift.handler_reaches_block_end_loop self s a bm mc s1 work st i stop = ok out)
    (all : AllRooted self) (here : Rooted self st) :
    ∀ live, out.1 = .Ok live → AllRooted out.2.1 ∧ Rooted out.2.1 out.2.2.2 := by
  let Inv (c : FnLift × alloc.vec.Vec U32 × Rows × Usize) : Prop := AllRooted c.1 ∧ Rooted c.1 c.2.2.1
  let Post (o : (core.result.Result Bool CompileError) × FnLift × alloc.vec.Vec U32 × Rows) : Prop :=
    ∀ live, o.1 = .Ok live → AllRooted o.2.1 ∧ Rooted o.2.1 o.2.2.2
  unfold FnLift.handler_reaches_block_end_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, st, i) out ⟨all, here⟩ run
  · rintro ⟨cur, curWork, stc, ic⟩ ⟨next, nextWork, stn, inext⟩ ⟨rec', rooted⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err _ => simp at step
      | Ok live =>
        obtain ⟨rec2, rooted2, _⟩ := instruction_rooted instr rfl rec' rooted
        cases live with
        | false => simp at step
        | true =>
          obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (s2, w2, st2, i1) = (next, nextWork, stn, inext) := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          exact ⟨rec2, rooted2⟩
  · rintro ⟨cur, curWork, stc, ic⟩ o ⟨rec', rooted⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact fun _ _ => ⟨rec', rooted⟩
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err _ =>
        try simp only at step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact fun _ ok => by cases ok
      | Ok live =>
        obtain ⟨rec2, rooted2, _⟩ := instruction_rooted instr rfl rec' rooted
        cases live with
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact fun _ _ => ⟨rec2, rooted2⟩
        | true =>
          try simp only [ite_true] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step

/-- A successful propagation of a rooted stack keeps every recorded stack rooted. -/
theorem propagate_rooted {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize} {st : Rows}
    {«at» : Usize} {out} (small : b.val ≤ U32.max) (run : FnLift.propagate self input work b st «at» = ok out)
    (all : AllRooted self) (here : Rooted self st) : AllRooted out.2.1 := by
  have grows := (LiftHandlerAnalysis.propagate_keeps small run).1.grows
  exact (LiftHandlerOrigin.propagate_rec run (P := Rooted out.2.1)
    (fun k x recorded => (all k x recorded).mono grows) (here.mono grows)).1

theorem block_rooted {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize} {out}
    (small : b.val + 1 ≤ U32.max) (run : FnLift.handler_block self input work b = ok out)
    (success : out.1 = .Ok ()) (all : AllRooted self) : AllRooted out.2.1 := by
  unfold FnLift.handler_block at run
  obtain ⟨entry, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases entry with
  | none => obtain rfl := (Result.ok_injective run).symm; exact all
  | some st0 =>
    dsimp only at run
    rw [LiftHandlerOrigin.clone_rows, bind_ok] at run
    have rooted0 : Rooted self st0 := by
      obtain ⟨inside, val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      exact all b.val st0 (by unfold Recorded; rw [List.getElem?_eq_getElem inside, val])
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, self1, work1, st1⟩, walkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      cases success
    | Ok live =>
      obtain ⟨all1, rooted1⟩ := reaches_rooted walkRun all rooted0 live rfl
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases live with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain rfl := (Result.ok_injective run).symm
        exact all1
      | true =>
        simp only [ite_true] at run
        obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
        have nextVal := BeamcProofs.Ssa.add1_ok _ _ advance
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          have all2 := propagate_rooted (by omega) prop all1 rooted1
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            cases success
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            exact all2
        · obtain rfl := (Result.ok_injective run).symm
          exact all1

theorem loop_rooted {self : FnLift} {s : Slice String} {a : Array U32 7#usize} {s1 : String}
    {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec beam.ExportEntry} {v2 : alloc.vec.Vec beam.ImportEntry}
    {v3 : alloc.vec.Vec beam.FunEntry} {v4 : alloc.vec.Vec (alloc.vec.Vec U8)}
    {v5 : alloc.vec.Vec beam.NativeRecordDef} {v6 : alloc.vec.Vec beam.LineEntry} {v7 : alloc.vec.Vec U8}
    {v8 : alloc.vec.Vec beam.BeamInstr} {i i1 i2 : U32} {v9 : alloc.vec.Vec beam.ExportEntry}
    {v10 : alloc.vec.Vec U8} {v11 : alloc.vec.Vec String} {v12 v13 v14 : alloc.vec.Vec U8}
    {o : Option (U32 × U32)} {v15 : alloc.vec.Vec (U32 × U32)} {i3 : U32} {mc : ssa.program.ModCtx}
    {s2 : Slice ssa.LitNode} {work : alloc.vec.Vec U32} {wi : Usize} {out}
    (width : self.entry_state.val.length ≤ U32.max) (pending : LiftHandlerAnalysis.Pending self work)
    (run : FnLift.handler_analysis_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14
      o v15 i3 mc s2 work wi = ok out)
    (all : AllRooted self) : out.1 = .Ok () → AllRooted out.2 := by
  let Inv (c : FnLift × alloc.vec.Vec U32 × Usize) : Prop :=
    c.1.entry_state.val.length ≤ U32.max ∧ LiftHandlerAnalysis.Pending c.1 c.2.1 ∧ AllRooted c.1
  unfold FnLift.handler_analysis_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv (fun r => r.1 = .Ok () → AllRooted r.2) ?_ ?_ (self, work, wi) out
    ⟨width, pending, all⟩ run
  · rintro ⟨cur, curWork, ci⟩ ⟨next, nextWork, ni⟩ ⟨width', pending', rooted⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, wRead, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨ci1, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have small : (UScalar.cast .Usize w).val + 1 ≤ U32.max := by
        obtain ⟨inside, val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ wRead
        obtain ⟨st0, recorded⟩ := pending' ci.val w (by rw [List.getElem?_eq_getElem inside, val])
        have below : w.val < cur.entry_state.val.length := (List.getElem?_eq_some_iff.mp recorded).1
        rw [BeamcProofs.Ssa.cast_usize]
        change cur.entry_state.val.length ≤ U32.max at width'
        omega
      obtain ⟨keeps, _⟩ := LiftHandlerAnalysis.handler_block_facts small blockRun
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok _ =>
        have rooted3 := block_rooted small blockRun rfl rooted
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨rfl, rfl, rfl⟩ : (s3, w3, ci1) = (next, nextWork, ni) := by
          simpa using (ControlFlow.cont.inj (Result.ok_injective step))
        refine ⟨?_, keeps.pending pending', rooted3⟩
        have same := keeps.grows.width
        dsimp only at same ⊢
        rw [same]
        exact width'
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, ci⟩ r ⟨_, _, rooted⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', s3, w3⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r' with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        exact fun ok => by cases ok
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact fun _ => rooted

/-- **After a successful handler analysis every recorded stack is rooted.** -/
theorem analysis_rooted {self fin : FnLift} {input : LiftInput} (fresh : self.entry_state.val = [])
    (width : self.bstart.val.length ≤ U32.max)
    (run : FnLift.handler_analysis self input = ok (.Ok (), fin)) : AllRooted fin := by
  unfold FnLift.handler_analysis at run
  obtain ⟨v, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v', resized, vVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec (BuiltinClone (U32 × U32 × Bool)))) self.entry_state
      (alloc.vec.Vec.len self.bstart) none (by
        simp [core.option.Option.Insts.CoreCloneClone.clone]))
  obtain rfl := Result.ok_injective (resize.symm.trans resized)
  rw [fresh] at vVal
  let start : FnLift := { self with entry_state := v }
  have startWidth : start.entry_state.val.length ≤ U32.max := by
    change v.val.length ≤ U32.max
    rw [vVal]
    simpa [List.resize] using width
  have empty : AllRooted start := by
    intro b st held
    change v.val[b]? = some (some st) at held
    rw [vVal] at held
    simp [List.resize, List.getElem?_replicate] at held
  have pending0 : LiftHandlerAnalysis.Pending start (alloc.vec.Vec.new U32) := fun j w at' => by simp at at'
  obtain ⟨⟨r, self1, work⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  have zero : (0#usize : Usize).val ≤ U32.max := by simp [U32.max]
  have keeps1 := (LiftHandlerAnalysis.propagate_keeps zero first).1
  have all1 := propagate_rooted zero first empty (.empty rfl)
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨result, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok target =>
      simp only [bind_ok] at run
      obtain ⟨⟨r2, self2, work2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, small⟩ := LiftHandlerAnalysis.block_of_label_ok blockRun
      have keeps2 := (LiftHandlerAnalysis.propagate_keeps small second).1
      have all2 := propagate_rooted small second all1 (.empty rfl)
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        have keeps := keeps1.trans keeps2
        have width2 : self2.entry_state.val.length ≤ U32.max := by
          rw [keeps.grows.width]; exact startWidth
        exact loop_rooted width2 (keeps.pending pending0) run all2 rfl

/-! ## On a linked lift -/

open LiftMixed in
/-- Every stack recorded at the start of the emission is rooted. -/
theorem LinkedLift.entries_rooted {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) (width : lifted.start.bstart.val.length ≤ U32.max) : AllRooted lifted.start := by
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := lifted.prepared
  have splitEntries : split.entry_state = (alloc.vec.Vec.new _ : alloc.vec.Vec (Option Stack)) := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitEntries]
    rfl
  have liveShape : lifted.ready = { handlers with live := lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have readyTables : analysisTables lifted.ready = analysisTables handlers := by
    rw [liveShape]
    rfl
  have startTables := lifted.startTables.trans readyTables
  have bounds := LiftBoundsFields.analysis_bounds handlerRun
  have starts : lifted.start.bstart = pruned.bstart :=
    (congrArg (fun x => x.2.2.1) startTables).trans (congrArg (fun x => x.1) bounds)
  have all := analysis_rooted fresh (by rw [← starts]; exact width) handlerRun
  have entries : lifted.start.entry_state = handlers.entry_state := congrArg (fun x => x.2.2.2.2.2.1) startTables
  intro b st held pre y lab isCatch target below named
  have held' : Recorded handlers b st := by unfold Recorded at held ⊢; rw [← entries]; exact held
  obtain ⟨full, shape, recorded⟩ :=
    all b st held' pre y lab isCatch target below (LiftEdgeProduction.label_tables startTables named)
  exact ⟨full, shape, by unfold Recorded at recorded ⊢; rw [entries]; exact recorded⟩

/-- Equal analysis tables: a rooted stack stays rooted. -/
theorem Rooted.tables {s t : FnLift} {st : Rows} (same : analysisTables s = analysisTables t) (held : Rooted s st) :
    Rooted t st := by
  have entries : s.entry_state = t.entry_state := congrArg (fun x => x.2.2.2.2.2.1) same
  intro pre y lab isCatch target below named
  obtain ⟨full, shape, recorded⟩ :=
    held pre y lab isCatch target below (LiftEdgeProduction.label_tables same.symm named)
  exact ⟨full, shape, by unfold Recorded at recorded ⊢; rw [← entries]; exact recorded⟩

/-- The analysis walk through a finished block keeps the stack rooted. -/
theorem walk_rooted {fin : FnLift} {stop : Usize} {start : Stack × Usize} {finish : Stack × Usize}
    (edges : ∀ (stj : Stack) (j : Usize), AnalysisWalk fin stop start (stj, j) → j.val < stop.val →
      LiftHandlerAnalysis.EdgesRecorded fin fin stj j)
    (first : Rooted fin start.1) (walk : AnalysisWalk fin stop start finish) : Rooted fin finish.1 := by
  induction walk with
  | refl => exact first
  | @step st st' i next e before inside read apply _ _ ih =>
    have here : Rooted fin st := ih
    rcases apply_stack_shape apply with below | ⟨⟨y, lab, isCatch⟩, pushed, grown⟩
    · exact here.shrink below
    · exact here.push grown fun target named =>
        ((edges st i before (by scalar_tac)).2 e st' read apply).2 y lab isCatch target pushed named

open LiftMixed Spec FullMachine BeamcProofs.Opt.Extracted in
/-- The handler stack at a site of an analysed block is rooted. -/
theorem walked_rooted {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} {stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop) (inside : site.bytecode.val ≤ stop.val)
    (all : AllRooted site.lifted.start) : Rooted site.lifted.start site.state.hstack := by
  obtain ⟨fin, _, label, analysed, same, _, recorded, finStart, finStop, labelPlain, continues⟩ :=
    LiftEdgeProduction.site_analysis site width entered sourceStop inside
  have atSite := LiftEdgeProduction.site_tables site.lifted site.emission
  have tables : analysisTables site.lifted.start = analysisTables fin := atSite.symm.trans same
  have sameEntries : site.lifted.start.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2.1) tables
  have sameStarts : site.lifted.start.bstart = fin.bstart := congrArg (fun x => x.2.2.1) tables
  have startRecorded : Recorded site.lifted.start site.block.val st0 := by
    unfold Recorded; rw [sameEntries]; exact recorded
  have labelAt : site.lifted.start.bstart.val[site.block.val]? = some label := by rw [sameStarts]; exact finStart
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, steps, _, _⟩ := _root_.id site.emission
  obtain ⟨_, label2, _, hstack, _, labelAt', startIndex, shape, entry⟩ := LiftMixed.block_start_shape started
  have frame := LiftEmissionEffects.function_emission_frame path
  rw [frame.starts, labelAt] at labelAt'
  obtain rfl := Option.some.inj labelAt'
  have startI : start.2.val = label.val + 1 := startIndex
  have startH : start.1.hstack = st0 := by
    rw [shape]
    exact entry st0 (by rw [frame.entries]; exact startRecorded)
  have walk := LiftHandlerStack.block_walk_stack site.lifted path started steps open'
  rw [startH] at walk
  have dispatched := LiftHandlerEntry.open_dispatches steps open'
  obtain ⟨_, done⟩ := analysed _ _ recorded
  have blockDone := (done st0 label stop recorded finStart finStop).1
  obtain ⟨eLabel, readLabel, fieldsLabel, termLabel⟩ := labelPlain
  have labelLt : label < stop := by
    have := LiftHandlerEntry.walk_index_le walk
    change start.2.val ≤ site.bytecode.val at this
    scalar_tac
  have first : AnalysisWalk fin stop (st0, label) (st0, start.2) :=
    .step (.refl _) labelLt readLabel (LiftHandlerStack.apply_stack_default fieldsLabel) termLabel startI
  have walked := LiftHandlerEntry.walk_to_analysis
    ((LiftEdgeProduction.handlers_tables tables).symm.trans (by rfl)) first walk
    (fun stj j walkJ high => (blockDone stj j walkJ high).1.imp fun _ => .imp fun _ held => ⟨held.1, held.2.1⟩)
    (fun j e' lo hi read' => by
      obtain ⟨ins, atIndex, term⟩ := dispatched j lo hi
      exact continues j e' ins (by change start.2.val ≤ j.val at lo; omega) hi read' atIndex term)
    inside
  exact (walk_rooted blockDone ((all _ _ startRecorded).tables tables) walked).tables tables.symm

open LiftMixed Spec FullMachine BeamcProofs.Opt.Extracted in
/-- **The stack recorded at the innermost handler's label is the placement's own handler stack.** -/
theorem FramePlacement.handler_entry {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} {stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop) (inside : site.bytecode.val ≤ stop.val)
    {y lab : U32} {isCatch : Bool} (top : site.state.hstack.val.getLast? = some (y, lab, isCatch))
    {target : Usize} (named : LabelBlock site.state lab target) :
    site.lifted.start.entry_state.val[target.val]? = some (some site.state.hstack) := by
  have atSite := LiftEdgeProduction.site_tables site.lifted site.emission
  have starts : site.state.bstart = site.lifted.start.bstart := congrArg (fun x => x.2.2.1) atSite
  have all := LinkedLift.entries_rooted site.lifted (by rw [← starts]; exact width)
  have rooted : Rooted site.lifted.start site.state.hstack :=
    walked_rooted site width entered sourceStop inside all
  obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp top
  obtain ⟨full, same, recorded⟩ := rooted pre y lab isCatch target (by rw [shape])
    (LiftEdgeProduction.label_tables atSite named)
  have : full = site.state.hstack := alloc.vec.Vec.ext _ _ (same.trans shape.symm)
  rw [← this]
  exact recorded

end BeamcProofs.Sim.BeamToSsa.LiftHandlerRoots
