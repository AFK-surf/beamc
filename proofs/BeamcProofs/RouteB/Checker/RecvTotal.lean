import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.Sim.MachEvFrameChain

/-! # A receive's `recvNext` / `recvRemove` call has an outcome (DEAD-RECV-TOTAL)

These two rows cannot exhaust, so no `Halts` covers a call to them: `CutDead.not_dead` needs a successor.
Both only read and move the mailbox, so the successor is the calling state with the row's word in the return
register, the row's mailbox, and the pc at the next op (`recvSt`); memory, stack, heap and `ctx` are as they
were (`rowSat_recvSt`). `recvRemove`'s event needs the removed message to be a term, which the guard's
`PreHere` gives. -/

namespace BeamcProofs.RouteB.Checker.RecvTotal

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W}

/-- The return register is none of the registers a runtime row keeps. -/
structure RetApart (arch : MachEv.Arch) : Prop where
  sp : arch.spReg ≠ arch.retReg
  ctx : arch.ctxReg ≠ arch.retReg
  heap : arch.heapReg ≠ arch.retReg
  csrs : ∀ r ∈ arch.csrs, r ≠ arch.retReg

theorem retApart_x86 : RetApart Arch.x86 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem retApart_a64 : RetApart Arch.a64 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The state after a receive row that only moves the mailbox: `v` returned, the mailbox `mb`. -/
def recvSt (arch : MachEv.Arch) (prog : MachEv.Prog) (s : MachEv.State W) (v : BitVec 64)
    (mb : MailboxW) : MachEv.State W :=
  { s with
    m := { s.m with
      pc := s.m.pc + 1
      regs := Function.update s.m.regs arch.retReg v
      flags := none
      mulOverflow := none
      xflags := none
      env := prog.consts s.func }
    proc := { s.proc with mbox := mb } }

theorem recvSt_ret {s : MachEv.State W} {v : BitVec 64} {mb : MailboxW} :
    (recvSt arch prog s v mb).m.regs arch.retReg = v :=
  Function.update_self ..

theorem recvSt_reg {s : MachEv.State W} {v : BitVec 64} {mb : MailboxW} {r : Nat}
    (h : r ≠ arch.retReg) : (recvSt arch prog s v mb).m.regs r = s.m.regs r :=
  Function.update_of_ne h ..

theorem heapView_recvSt (ap : RetApart arch) {s : MachEv.State W} {v : BitVec 64} {mb : MailboxW} :
    heapView arch prog (recvSt arch prog s v mb) = heapView arch prog s := by
  unfold heapView
  rw [recvSt_reg ap.heap]
  rfl

/-- **Every clause of `RowSat` but the row's own effect** holds at `recvSt`, for a row that neither collects
nor exhausts, resumes at the next op, promises no register, and states its own mailbox. -/
theorem rowSat_recvSt (ap : RetApart arch)
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop}
    {row : AbiRow} {s : MachEv.State W} {tr : Trace} {v : BitVec 64} {mb : MailboxW}
    (hr : s.outcome = .running) (next : row.resumes = .next) (nc : row.collects = false)
    (ne : row.mayExhaust = false) (kept : row.regsKept = []) (owns : row.sem.ownsMailbox = true)
    (holds : RowSem.holds arch abi prog runtime row.sem s tr s.proc.world (recvSt arch prog s v mb)) :
    RowSat arch abi prog runtime signals row s tr (recvSt arch prog s v mb) := by
  have hsp := recvSt_reg (prog := prog) (s := s) (v := v) (mb := mb) ap.sp
  have hheap := recvSt_reg (prog := prog) (s := s) (v := v) (mb := mb) ap.heap
  have hview := heapView_recvSt (prog := prog) ap (s := s) (v := v) (mb := mb)
  unfold RowSat
  refine ⟨?_, hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, recvSt_reg ap.ctx, ?_, fun _ _ _ => .inl rfl,
    fun _ _ _ _ => .inr (.inl rfl), ?_, s.proc.world, holds, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, ?_,
    fun _ h => h, fun _ h => h, fun _ _ _ _ => .inl rfl, fun h => h.1, fun h => h, ?_⟩
  · rw [next]
    exact ⟨rfl, rfl, rfl, rfl, hsp⟩
  · rw [kept]
    intro r h
    cases h
  · rw [nc, ite_eq_right Bool.false_ne_true]
    refine ⟨fun r h => recvSt_reg (ap.csrs r h), rfl, fun _ => ⟨fun w x h => ?_, fun _ _ h => h⟩, rfl, rfl,
      fun h => ?_, fun _ => ?_⟩
    · rw [hview]
      exact h
    · rw [owns] at h
      cases h
    · rw [hview]
      exact HeapView.Le.refl _
  · rw [ite_eq_right (by rw [ne]; exact fun h => Bool.false_ne_true h.1)]
    refine ⟨rfl, fun h => ?_⟩
    rw [owns] at h
    cases h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, ?_⟩
    · rw [hheap]
      exact h1
    · rw [hheap]
      exact h4
  · intro h
    rw [hheap]
    exact h

section Table

variable {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- Only `CallFunc RecvNext` has the row `recvNext`. -/
theorem callee_recvNext {c : Callee}
    (h : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvNext) :
    c = .thunk .recvNext := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first
    | rfl
    | (exfalso; simp [abiTable, rowOf, entryOf, osBodyRow, unmodeledRow] at h)

/-- Only `CallRt RecvRemove` has the row `recvRemove`. -/
theorem callee_recvRemove {c : Callee}
    (h : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvRemove) :
    c = .rt .RecvRemove := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first
    | rfl
    | (exfalso; simp [abiTable, rowOf, entryOf, osBodyRow, unmodeledRow] at h)

/-- The called row's domain at a call the pc is at (`PreHere`, which reads past labels). -/
theorem pre_at_call {tbl : AbiTable W} {s : MachEv.State W} {c : Callee}
    (pre : PreHere arch abi prog tbl s) (hr : s.outcome = .running)
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) : (tbl.row c).sem.pre arch abi prog s := by
  cases hf : prog.funcs[s.func]? with
  | none => simp [AbiTable.calleeAt, Prog.opAt, hf] at hc
  | some ops =>
    have hop : prog.opAt s.func s.m.pc = ops[s.m.pc]? := by simp [Prog.opAt, hf]
    have hn : nextNonLabel ops s.m.pc = s.m.pc := by
      cases ho : ops[s.m.pc]? with
      | none => simp [AbiTable.calleeAt, hop, ho] at hc
      | some op =>
        refine nextNonLabel_of_not_label ho fun l hl => ?_
        subst hl
        simp [AbiTable.calleeAt, hop, ho] at hc
    exact pre hr ops hf c (by rw [hn]; exact hc)

/-- **DEAD-RECV-TOTAL**: a running state at a `recvNext` / `recvRemove` call that is in the row's domain
(`PreHere`, part of the guard) has an outcome of the row. -/
theorem recv_total (ap : RetApart arch) {s : MachEv.State W} {c : Callee}
    (pre : PreHere arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s)
    (hr : s.outcome = .running)
    (hc : (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc = some c)
    (hs : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvNext ∨
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvRemove) :
    ∃ tr s', RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c) s tr s' := by
  rcases hs with hs | hs
  · have hc' := callee_recvNext hs
    subst hc'
    have holds : RowSem.holds arch abi prog runtime .recvNext s [] s.proc.world
        (recvSt arch prog s 0 s.proc.mbox.advance) := by
      unfold RowSem.holds
      exact ⟨rfl, rfl, rfl, rfl, recvSt_ret⟩
    exact ⟨_, _, rowSat_recvSt ap hr rfl rfl rfl rfl rfl holds⟩
  · have hp := pre_at_call pre hr hc
    have hc' := callee_recvRemove hs
    subst hc'
    cases hm : s.proc.mbox.remove with
    | none =>
      have holds : RowSem.holds arch abi prog runtime .recvRemove s [] s.proc.world
          (recvSt arch prog s theNonValue s.proc.mbox) := by
        unfold RowSem.holds
        refine ⟨rfl, rfl, ?_⟩
        rw [hm]
        exact ⟨rfl, recvSt_ret, rfl⟩
      exact ⟨_, _, rowSat_recvSt ap hr rfl rfl rfl rfl rfl holds⟩
    | some p =>
      obtain ⟨w, mb⟩ := p
      have hp' : RowSem.pre arch abi prog .recvRemove s := hp
      unfold RowSem.pre at hp'
      obtain ⟨v, hv⟩ := hp' w mb hm
      have holds : RowSem.holds arch abi prog runtime .recvRemove s [.evRecv s.proc.pid v]
          s.proc.world (recvSt arch prog s w mb) := by
        unfold RowSem.holds
        refine ⟨rfl, rfl, ?_⟩
        rw [hm]
        exact ⟨v, rfl, recvSt_ret, hv, rfl⟩
      exact ⟨_, _, rowSat_recvSt ap hr rfl rfl rfl rfl rfl holds⟩

end Table

end BeamcProofs.RouteB.Checker.RecvTotal
