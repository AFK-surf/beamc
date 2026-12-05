import BeamcCore.Mach.Funs
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoves

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach beamc_core
open BeamcProofs.Ssa (bind_eq_ok push_ok spec_iff_ok)
open BeamcProofs.Opt.Escape (loop_success)

private abbrev Ops := alloc.vec.Vec mach.MachOp

def MoveOp : mach.MachOp → Prop
  | .Load .. | .Store .. | .MovRR .. => True
  | _ => False

/-- Move selection only appends loads, stores and register copies. -/
def MoveExtension (before after : Ops) : Prop :=
  ∃ emitted, after.val = before.val ++ emitted ∧ ∀ op ∈ emitted, MoveOp op

private theorem MoveExtension.refl (ops : Ops) : MoveExtension ops ops :=
  ⟨[], by simp, by simp⟩

private theorem MoveExtension.trans {a b c : Ops}
    (ab : MoveExtension a b) (bc : MoveExtension b c) : MoveExtension a c := by
  obtain ⟨x, bx, movesX⟩ := ab
  obtain ⟨y, cy, movesY⟩ := bc
  refine ⟨x ++ y, by rw [cy, bx, List.append_assoc], ?_⟩
  intro op member
  exact (List.mem_append.mp member).elim (movesX op) (movesY op)

private theorem MoveExtension.push {a b : Ops} {op : mach.MachOp}
    (pushed : alloc.vec.Vec.push a op = ok b) (move : MoveOp op) : MoveExtension a b := by
  refine ⟨[op], push_ok _ _ _ pushed, ?_⟩
  intro other mem
  obtain rfl := List.mem_singleton.mp mem
  exact move

private theorem store_extra_extension {a b : Ops} {ctx temp src : U8} {off : I32}
    (run : mach.store_x_extra_into a ctx temp src off = ok b) : MoveExtension a b := by
  simp only [mach.store_x_extra_into] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, load, store⟩ := (bind_eq_ok _ _ _).mp run
  exact (MoveExtension.push load trivial).trans (MoveExtension.push store trivial)

theorem emit_move_into_extension {a b : Ops} {regs : mach.MoveRegs} {src dst : mach.MLoc}
    (run : mach.emit_move_into a regs src dst = ok b) : MoveExtension a b := by
  cases src <;> cases dst <;> simp only [mach.emit_move_into] at run
  all_goals
    first
    | exact MoveExtension.push run trivial
    | exact store_extra_extension run
    | split at run
      · exact MoveExtension.push run trivial
      · cases Result.ok_injective run
        exact MoveExtension.refl _
    | obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      apply (MoveExtension.push pushed trivial).trans
      first
      | exact MoveExtension.push run trivial
      | exact store_extra_extension run
    | obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, load, run⟩ := (bind_eq_ok _ _ _).mp run
      apply (MoveExtension.push load trivial).trans
      first
      | exact MoveExtension.push run trivial
      | obtain ⟨_, value, run⟩ := (bind_eq_ok _ _ _).mp run
        apply (MoveExtension.push value trivial).trans
        first | exact MoveExtension.push run trivial | exact store_extra_extension run

/-- The offsets and scratch register of a stack-to-stack move come from the
production emitter's actual load and store. -/
theorem emit_slot_move {a b : Ops} {regs : mach.MoveRegs} {src dst : I32}
    (run : mach.emit_move_into a regs (.Slot src) (.Slot dst) = ok b) :
    b.val = a.val ++ [.Load regs.s0 regs.sp src, .Store regs.s0 regs.sp dst] := by
  simp only [mach.emit_move_into] at run
  obtain ⟨_, load, store⟩ := (bind_eq_ok _ _ _).mp run
  rw [push_ok _ _ _ store, push_ok _ _ _ load, List.append_assoc]
  rfl

private theorem xExtraOffset : abi.CTX_OFF_X_EXTRA = ok 232#i32 := by
  have spec : abi.CTX_OFF_X_EXTRA ⦃ offset => offset.val = 232 ⦄ := by
    simp only [abi.CTX_OFF_X_EXTRA, abi.CTX_X_REG_COUNT]
    step*
  obtain ⟨offset, run, value⟩ := (spec_iff_ok _ _).mp spec
  have equal : offset = 232#i32 := IScalar.eq_of_val_eq (by simpa using value)
  rwa [equal] at run

def extraAddress (regs : mach.MoveRegs) (scratch : U8) : mach.MachOp :=
  .Load scratch regs.ctx 232#i32

def putMove (regs : mach.MoveRegs) (src : U8) : mach.MLoc → List mach.MachOp
  | .Reg dst => if dst = src then [] else [.MovRR dst src]
  | .Slot off => [.Store src regs.sp off]
  | .Ctx off => [.Store src regs.ctx off]
  | .XExtra off => [extraAddress regs regs.s1, .Store src regs.s1 off]

def loadMove (regs : mach.MoveRegs) (base : U8) (off : I32)
    (dst : mach.MLoc) : List mach.MachOp :=
  match dst with
  | .Reg out => [.Load out base off]
  | _ => .Load regs.s0 base off :: putMove regs regs.s0 dst

/-- The instruction sequence emitted by a single production move. -/
def moveOps (regs : mach.MoveRegs) (src dst : mach.MLoc) : List mach.MachOp :=
  match src with
  | .Reg reg => putMove regs reg dst
  | .Slot off => loadMove regs regs.sp off dst
  | .Ctx off => loadMove regs regs.ctx off dst
  | .XExtra off =>
    match dst with
    | .Reg out =>
      let base := if mach.FPR_BASE ≤ out then regs.s0 else out
      [extraAddress regs base, .Load out base off]
    | _ => extraAddress regs regs.s0 :: .Load regs.s0 regs.s0 off :: putMove regs regs.s0 dst

private theorem store_extra_ops {a b : Ops} {ctx temp src : U8} {off : I32}
    (run : mach.store_x_extra_into a ctx temp src off = ok b) :
    b.val = a.val ++ [.Load temp ctx 232#i32, .Store src temp off] := by
  simp only [mach.store_x_extra_into, xExtraOffset, bind_ok] at run
  obtain ⟨_, load, store⟩ := (bind_eq_ok _ _ _).mp run
  rw [push_ok _ _ _ store, push_ok _ _ _ load, List.append_assoc]
  rfl

/-- Successful extraction gives the exact loads, stores and register operands
used for all register, spill, context and XExtra moves. -/
theorem emit_move_into_ops {a b : Ops} {regs : mach.MoveRegs} {src dst : mach.MLoc}
    (run : mach.emit_move_into a regs src dst = ok b) :
    b.val = a.val ++ moveOps regs src dst := by
  cases src <;> cases dst <;> simp only [mach.emit_move_into, moveOps, putMove, loadMove,
    extraAddress, xExtraOffset, bind_ok, mach.is_fpr] at run ⊢
  case' Reg.Reg src dst =>
    by_cases same : dst = src
    · simp [same] at run ⊢
      exact congrArg alloc.vec.Vec.val run.symm
    · simp only [ite_eq_right same]
      have different : (dst != src) = true := by simp [same]
      rw [ite_eq_left different] at run
      exact push_ok _ _ _ run
  case' XExtra.Reg off dst =>
    by_cases fp : mach.FPR_BASE ≤ dst
    · simp [fp] at run ⊢
      obtain ⟨_, address, loaded⟩ := (bind_eq_ok _ _ _).mp run
      rw [push_ok _ _ _ loaded, push_ok _ _ _ address, List.append_assoc]
      rfl
    · simp [fp] at run ⊢
      obtain ⟨_, address, loaded⟩ := (bind_eq_ok _ _ _).mp run
      rw [push_ok _ _ _ loaded, push_ok _ _ _ address, List.append_assoc]
      rfl
  all_goals
    first
    | exact push_ok _ _ _ run
    | exact store_extra_ops run
    | obtain ⟨_, load, rest⟩ := (bind_eq_ok _ _ _).mp run
      first
      | rw [push_ok _ _ _ rest, push_ok _ _ _ load, List.append_assoc]
        rfl
      | rw [store_extra_ops rest, push_ok _ _ _ load, List.append_assoc]
        rfl
      | obtain ⟨_, loadValue, rest⟩ := (bind_eq_ok _ _ _).mp rest
        first
        | rw [push_ok _ _ _ rest, push_ok _ _ _ loadValue, push_ok _ _ _ load]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        | rw [store_extra_ops rest, push_ok _ _ _ loadValue, push_ok _ _ _ load]
          simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem loop_extension {α β : Type} {body : α → Result (ControlFlow α β)}
    (before : α → Ops) (after : β → Ops)
    (step : ∀ input result, body input = ok result → MoveExtension (before input)
      (match result with | .cont continuing => before continuing | .done finished => after finished))
    {input : α} {result : β} (run : loop body input = ok result) :
    MoveExtension (before input) (after result) := by
  apply loop_success body (fun state => MoveExtension (before input) (before state))
    (fun output => MoveExtension (before input) (after output)) _ _ _ _ (MoveExtension.refl _) run
  · intro state next emitted taken
    exact emitted.trans (step state (.cont next) taken)
  · intro state final emitted taken
    exact emitted.trans (step state (.done final) taken)

private theorem extra_writes_extension {ops output : Ops} {regs : mach.MoveRegs}
    {dst : Slice mach.MLoc} {n index : Usize} {src : alloc.vec.Vec mach.MLoc}
    {done nextDone : alloc.vec.Vec Bool} {remaining nextRemaining : I32}
    (run : mach.parallel_move_into_loop1 ops regs dst n src done remaining index =
      ok (output, nextDone, nextRemaining)) : MoveExtension ops output := by
  unfold mach.parallel_move_into_loop1 at run
  refine loop_extension Prod.fst Prod.fst ?_ run
  rintro ⟨current, done, remaining, index⟩ result step
  simp only [mach.parallel_move_into_loop1.body] at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨next, _, _⟩, move, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective finished
    split at move
    · cases Result.ok_injective move
      exact MoveExtension.refl _
    · obtain ⟨_, _, move⟩ := (bind_eq_ok _ _ _).mp move
      obtain ⟨_, _, move⟩ := (bind_eq_ok _ _ _).mp move
      split at move
      · obtain ⟨_, _, move⟩ := (bind_eq_ok _ _ _).mp move
        obtain ⟨_, emitted, move⟩ := (bind_eq_ok _ _ _).mp move
        obtain ⟨⟨_, _⟩, _, move⟩ := (bind_eq_ok _ _ _).mp move
        obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp move
        cases Result.ok_injective finished
        exact emit_move_into_extension emitted
      · cases Result.ok_injective move
        exact MoveExtension.refl _
  · cases Result.ok_injective step
    exact MoveExtension.refl _

private theorem sweep_extension {ops output : Ops} {sp ctx scratch temp : U8}
    {dst : Slice mach.MLoc} {n index : Usize} {src : alloc.vec.Vec mach.MLoc}
    {done nextDone : alloc.vec.Vec Bool} {remaining nextRemaining : I32}
    {blockers nextBlockers : alloc.vec.Vec U32} {progress nextProgress : Bool}
    (run : mach.parallel_move_into_loop4_loop0_loop0 ops sp ctx scratch temp dst n src
      done remaining blockers progress index =
      ok (output, nextDone, nextRemaining, nextBlockers, nextProgress)) :
    MoveExtension ops output := by
  unfold mach.parallel_move_into_loop4_loop0_loop0 at run
  refine loop_extension Prod.fst Prod.fst ?_ run
  rintro ⟨current, done, remaining, blockers, progress, index⟩ result step
  simp only [mach.parallel_move_into_loop4_loop0_loop0.body] at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finished
      exact MoveExtension.refl _
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · iterate 2
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, emitted, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        iterate 3
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        exact emit_move_into_extension emitted
      · obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective finished
        exact MoveExtension.refl _
  · cases Result.ok_injective step
    exact MoveExtension.refl _

private theorem ready_moves_extension {ops output : Ops} {sp ctx scratch temp : U8}
    {dst : Slice mach.MLoc} {n : Usize} {src : alloc.vec.Vec mach.MLoc}
    {done nextDone : alloc.vec.Vec Bool} {remaining nextRemaining : I32}
    {blockers nextBlockers : alloc.vec.Vec U32} {progress : Bool}
    (run : mach.parallel_move_into_loop4_loop0 ops sp ctx scratch temp dst n src
      done remaining blockers progress = ok (output, nextDone, nextRemaining, nextBlockers)) :
    MoveExtension ops output := by
  unfold mach.parallel_move_into_loop4_loop0 at run
  refine loop_extension Prod.fst Prod.fst ?_ run
  rintro ⟨current, done, remaining, blockers, progress⟩ result step
  simp only [mach.parallel_move_into_loop4_loop0.body] at step
  split at step
  · obtain ⟨⟨_, _, _, _, _⟩, swept, finished⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective finished
    exact sweep_extension swept
  · cases Result.ok_injective step
    exact MoveExtension.refl _

private theorem cycles_extension {ops output : Ops} {sp ctx scratch temp : U8}
    {dst : Slice mach.MLoc} {n : Usize} {src nextSrc : alloc.vec.Vec mach.MLoc}
    {done : alloc.vec.Vec Bool} {remaining : I32} {blockers : alloc.vec.Vec U32}
    (run : mach.parallel_move_into_loop4 ops sp ctx scratch temp dst n src
      done remaining temp blockers = ok (output, nextSrc)) : MoveExtension ops output := by
  unfold mach.parallel_move_into_loop4 at run
  refine loop_extension Prod.fst Prod.fst ?_ run
  rintro ⟨current, src, done, remaining, blockers⟩ result step
  simp only [mach.parallel_move_into_loop4.body] at step
  split at step
  · obtain ⟨⟨readyOps, readyDone, readyRemaining, readyBlockers⟩, ready, step⟩ :=
      (bind_eq_ok _ _ _).mp step
    change (if readyRemaining > 0#i32 then _ else _) = _ at step
    by_cases work : readyRemaining > 0#i32
    · simp only [ite_eq_left work] at step
      iterate 2
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, saved, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finished
      exact (ready_moves_extension ready).trans (emit_move_into_extension saved)
    · simp only [ite_eq_right work] at step
      cases Result.ok_injective step
      exact ready_moves_extension ready
  · cases Result.ok_injective step
    exact MoveExtension.refl _

private theorem extra_reads_extension {ops output : Ops} {sp ctx scratch temp : U8}
    {dst : Slice mach.MLoc} {src : alloc.vec.Vec mach.MLoc}
    {deferred : alloc.vec.Vec Usize} {index : Usize}
    (run : mach.parallel_move_into_loop5 ops sp ctx scratch temp dst src deferred index =
      ok output) : MoveExtension ops output := by
  unfold mach.parallel_move_into_loop5 at run
  refine loop_extension Prod.fst id ?_ run
  rintro ⟨current, index⟩ result step
  simp only [mach.parallel_move_into_loop5.body] at step
  split at step
  · iterate 3
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, emitted, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective finished
    exact emit_move_into_extension emitted
  · cases Result.ok_injective step
    exact MoveExtension.refl _

theorem parallel_move_into_extension {ops output : Ops} {regs : mach.MoveRegs}
    {src dst : Slice mach.MLoc}
    (run : mach.parallel_move_into ops regs src dst = ok output) : MoveExtension ops output := by
  simp only [mach.parallel_move_into] at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, writes, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  iterate 2
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, cycles, reads⟩ := (bind_eq_ok _ _ _).mp run
  exact (extra_writes_extension writes).trans
    ((cycles_extension cycles).trans (extra_reads_extension reads))

/-- Only the active instruction buffer changes when a parallel move succeeds. -/
theorem parallel_move_extension {before after : mach.Sel} {src dst : Slice mach.MLoc}
    (run : mach.parallel_move before src dst = ok after) :
    if before.in_cold then
      after = { before with cold := after.cold } ∧ MoveExtension before.cold after.cold
    else after = { before with ops := after.ops } ∧ MoveExtension before.ops after.ops := by
  simp only [mach.parallel_move] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases cold : before.in_cold = true
  · simp only [ite_eq_left cold] at run ⊢
    obtain ⟨_, moved, finished⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finished
    exact ⟨rfl, parallel_move_into_extension moved⟩
  · simp only [ite_eq_right cold] at run ⊢
    obtain ⟨_, moved, finished⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finished
    exact ⟨rfl, parallel_move_into_extension moved⟩

end BeamcProofs.Sim.SsaToMach.MachLowerMoves
