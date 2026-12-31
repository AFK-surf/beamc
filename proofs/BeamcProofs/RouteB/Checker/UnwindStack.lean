import BeamcProofs.RouteB.Checker.EntryCsrOf
import BeamcProofs.RouteB.Checker.PlainStay
import BeamcProofs.RouteB.Checker.RetClause
import BeamcProofs.RouteB.Checker.UnwindPos

/-!
# The stack relation while an exception unwinds (CUT-WORLD-AHEAD, STEP-RAISED; LV)

`CutWhole.UnwStacked` along the propagation code, at `StackR`: `unw_stay`, `unwStep_of_M`'s `stay`. The source waits at
its raise; what moves is `g`, the source with the frames the machine has left already gone.

* a step of the code but its `Ret` (`unw_op`): local ops and the `FrameExit`. The machine keeps its memory, process,
  frames and heap register (`code_keep`), so the callers and the worlds' relation are kept as at any step that stays
  (`AheadStay.kept_step`), and `UnwFrame` goes from the homes to the registers at the `FrameExit` (`home_exit`);
* the `Ret` into the next frame (`unw_ret`): the registers hold the entry words (`regs_back`: past the `FrameExit`, or
  in a function without a frame), so the return is the caller's (`RetMach.ret_into`), and `g` pops the call
  (`RaiseFrom.RaisesFrom.pop`: no call has a handler, `NoHandlers`).

Consumer: `WholeStep.unwStep_at`.
-/

namespace BeamcProofs.RouteB.Checker.UnwindStack

open Aeneas Aeneas.Std Result
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers StaysAt)
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom)
open BeamcProofs.RouteB.Checker.RetClause (RetAbi)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## One op of the code -/

/-- **What an op of the code but its `Ret` keeps**, and the two kinds: a local op, which writes no register but the
return register, and the `FrameExit`. -/
structure OpKeep (P : WProg World) (s s' : MachEv.State World) : Prop where
  off : P.tbl.calleeAt P.prog s.func s.m.pc = none
  frames : s'.frames = s.frames
  outcome : s'.outcome = s.outcome
  entered : s'.entered = s.entered
  func : s'.func = s.func
  proc : s'.proc = s.proc
  mem : s'.m.mem = s.m.mem
  heap : s'.m.regs P.arch.heapReg = s.m.regs P.arch.heapReg
  kind : (∀ r, r ≠ P.arch.retReg → s'.m.regs r = s.m.regs r) ∨
    ∃ f : U32, P.prog.opAt s.func s.m.pc = some (.FrameExit f) ∧ f.val = P.prog.frameSize s.func ∧
      MachEv.FrameExitPost P.arch (P.prog.saved P.arch s.func) f.val s.m s'.m

theorem code_keep (A : UnwArch P.arch P.prog) {s s' : MachEv.State World} {tr : Trace}
    {ops : List beamc_core.mach.MachOp} {b : Nat} (hops : P.prog.funcs[s.func]? = some ops)
    (o : PropOp P.arch P.prog s.func ops s.m.pc b)
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') : OpKeep P s s' := by
  have hopAt : ∀ op, ops[s.m.pc]? = some op → P.prog.opAt s.func s.m.pc = some op := by
    intro op h
    simp [MachEv.Prog.opAt, hops, h]
  have loc : ∀ op, ops[s.m.pc]? = some op → LocalOp op →
      (∀ m', MachStep ops s.m m' → m'.mem = s.m.mem ∧ ∀ r, r ≠ P.arch.retReg → m'.regs r = s.m.regs r) →
      OpKeep P s s' := by
    intro op h hl hm
    obtain ⟨-, ops2, m', hf2, ms, rfl⟩ := localOp_step hs (hopAt _ h) hl
    rw [hops] at hf2
    cases hf2
    obtain ⟨h1, h2⟩ := hm m' ms
    exact ⟨PProp.calleeAt_none (hopAt _ h) (fun _ _ e => by subst e; exact hl) (fun _ e => by subst e; exact hl)
      (fun _ _ e => by subst e; exact hl), rfl, rfl, rfl, rfl, rfl, h1, h2 _ A.retHeap.symm, .inl h2⟩
  generalize hp : s.m.pc = a at o
  cases o with
  | cmp h _ _ =>
    subst hp
    exact loc _ h trivial fun m' ms => by rw [ms_cmpRI ms h]; exact ⟨rfl, fun _ _ => rfl⟩
  | jcc h _ _ =>
    subst hp
    exact loc _ h trivial fun m' ms => by
      rcases ms_jcc ms h with ⟨-, k, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, fun _ _ => rfl⟩
  | label h =>
    subst hp
    exact loc _ h trivial fun m' ms => by rw [ms_label ms h]; exact ⟨rfl, fun _ _ => rfl⟩
  | jmp h _ _ =>
    subst hp
    exact loc _ h trivial fun m' ms => by
      obtain ⟨k, -, rfl⟩ := ms_jmp ms h
      exact ⟨rfl, fun _ _ => rfl⟩
  | @movNV d imm h hd _ =>
    subst hp
    exact loc _ h trivial fun m' ms => by
      rw [ms_movRI ms h]
      refine ⟨rfl, fun r hr => ?_⟩
      show Function.update s.m.regs d.val imm.bv r = _
      exact Function.update_of_ne (by rw [hd]; exact hr) _ _
  | @frameExit fr h hf hnz =>
    subst hp
    obtain ⟨-, m', post, rfl⟩ := frameExit_step hs (hopAt _ h) hnz
    exact ⟨PProp.calleeAt_none (hopAt _ h) nofun nofun nofun, rfl, rfl, rfl, rfl, rfl, post.2.2.2.2.1,
      post.2.2.2.1 _ A.heapSp (A.heapSaved _) A.heapLr, .inr ⟨fr, hopAt _ h, hf, post⟩⟩

/-- **The `FrameExit` brings the entry words back** from the homes to the registers. -/
theorem home_exit (A : UnwArch P.arch P.prog) (rk : RetKeeps P.arch) {s : MachEv.State World} {m' : MState} {f : Nat}
    (hf : f = P.prog.frameSize s.func) (up : FrameUp P.arch P.prog s)
    (post : MachEv.FrameExitPost P.arch (P.prog.saved P.arch s.func) f s.m m') :
    ∀ r ∈ P.arch.csrs, m'.regs r = homeCsr P.arch P.prog s r := by
  intro r hr
  subst hf
  obtain ⟨-, saved, -, other, -⟩ := post
  rw [homeCsr_eq up]
  unfold MachEv.saveSlot
  cases hi : (P.prog.saved P.arch s.func).idxOf? r with
  | none =>
    refine other r (rk r (.inl hr)).2.1 (fun hm => ?_) fun lr slot h => A.csrLr lr slot h r hr
    rw [List.idxOf?_eq_none_iff] at hi
    exact hi hm
  | some j =>
    obtain ⟨hlt, hget⟩ := idxOf?_some hi
    have h := saved j hlt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [hget] at h
    exact h

/-- **A frame that is up keeps its place and its homes** over a local op. -/
theorem home_keep (rk : RetKeeps P.arch) (rs : P.arch.spReg ≠ P.arch.retReg) {s s' : MachEv.State World}
    (O : OpKeep P s s') (regs : ∀ r, r ≠ P.arch.retReg → s'.m.regs r = s.m.regs r) (up : FrameUp P.arch P.prog s) :
    FrameUp P.arch P.prog s' ∧ ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog s' r = homeCsr P.arch P.prog s r := by
  have up' : FrameUp P.arch P.prog s' := by
    unfold FrameUp
    rw [O.entered, O.func]
    exact up
  refine ⟨up', fun r hr => ?_⟩
  rw [homeCsr_eq up', homeCsr_eq up, O.func, regs _ rs, O.mem, regs r (rk r (.inl hr)).2.2]

/-- **A frame that is up keeps its place and its homes** over a window op (which leaves `mem`, `sp` and every unsaved
CSR alone). -/
theorem home_keep_free {s s' : MachEv.State World}
    (hent : s'.entered = s.entered) (hfunc : s'.func = s.func) (hmem : s'.m.mem = s.m.mem)
    (hsp : s'.m.regs P.arch.spReg = s.m.regs P.arch.spReg)
    (hcsr : ∀ r ∈ P.arch.csrs, r ∉ P.prog.saved P.arch s.func → s'.m.regs r = s.m.regs r)
    (up : FrameUp P.arch P.prog s) :
    FrameUp P.arch P.prog s' ∧ ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog s' r = homeCsr P.arch P.prog s r := by
  have up' : FrameUp P.arch P.prog s' := by
    unfold FrameUp
    rw [hent, hfunc]
    exact up
  refine ⟨up', fun r hr => ?_⟩
  rw [homeCsr_eq up', homeCsr_eq up, hfunc, hsp, hmem]
  unfold MachEv.saveSlot
  cases hi : (P.prog.saved P.arch s.func).idxOf? r with
  | none => exact hcsr r hr (by rwa [List.idxOf?_eq_none_iff] at hi)
  | some j => rfl

/-- **What a window op (`MovRR`, `Load`, `CmpRI`) keeps**: memory, heap, frame, and every register other than the
destination (none for `CmpRI`). -/
theorem win_keep (A : UnwArch P.arch P.prog) {s s' : MachEv.State World} {tr : Trace}
    {ops : List beamc_core.mach.MachOp} {op : beamc_core.mach.MachOp}
    (hops : P.prog.funcs[s.func]? = some ops) (h : ops[s.m.pc]? = some op) (hw : WinOp op)
    (free : ∀ d : Std.U8, ((∃ s0, op = .MovRR d s0) ∨ ∃ b o, op = .Load d b o) →
      d.val ≠ P.arch.heapReg ∧ d.val ≠ P.arch.spReg ∧ (d.val ∈ P.arch.csrs → d.val ∈ P.prog.saved P.arch s.func))
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    (P.tbl.calleeAt P.prog s.func s.m.pc = none ∧
      s'.frames = s.frames ∧ s'.outcome = s.outcome ∧ s'.entered = s.entered ∧
      s'.func = s.func ∧ s'.proc = s.proc ∧ s'.m.mem = s.m.mem ∧
      s'.m.regs P.arch.heapReg = s.m.regs P.arch.heapReg) ∧
      s'.m.regs P.arch.spReg = s.m.regs P.arch.spReg ∧
      ∀ r ∈ P.arch.csrs, r ∉ P.prog.saved P.arch s.func → s'.m.regs r = s.m.regs r := by
  have hopAt : P.prog.opAt s.func s.m.pc = some op := by simp [MachEv.Prog.opAt, hops, h]
  have hl : LocalOp op := by cases hw <;> trivial
  obtain ⟨-, ops2, m', hf2, ms, rfl⟩ := localOp_step hs hopAt hl
  rw [hops] at hf2
  cases hf2
  have hreg : m'.mem = s.m.mem ∧ m'.regs P.arch.heapReg = s.m.regs P.arch.heapReg ∧
      m'.regs P.arch.spReg = s.m.regs P.arch.spReg ∧
      ∀ r ∈ P.arch.csrs, r ∉ P.prog.saved P.arch s.func → m'.regs r = s.m.regs r := by
    cases hw with
    | @move d s0 =>
      have ⟨hh, hsp, hc⟩ := free d (.inl ⟨s0, rfl⟩)
      have em := ms_movRR ms h
      rw [em]
      refine ⟨rfl, ?_, ?_, fun r hr hn => ?_⟩
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne hh.symm _ _
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne hsp.symm _ _
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne (fun e => hn (by subst e; exact hc hr)) _ _
    | @load d b o =>
      have ⟨hh, hsp, hc⟩ := free d (.inr ⟨b, o, rfl⟩)
      have em := ms_load ms h
      rw [em]
      refine ⟨rfl, ?_, ?_, fun r hr hn => ?_⟩
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne hh.symm _ _
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne hsp.symm _ _
      · show Function.update _ _ _ _ = _; exact Function.update_of_ne (fun e => hn (by subst e; exact hc hr)) _ _
    | @check a imm _ =>
      rw [ms_cmpRI ms h]
      exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have hnc := PProp.calleeAt_none (tbl := P.tbl) hopAt (fun _ _ e => by subst e; exact hl) (fun _ e => by subst e; exact hl)
    (fun _ _ e => by subst e; exact hl)
  exact ⟨⟨hnc, rfl, rfl, rfl, rfl, rfl, hreg.1, hreg.2.1⟩, hreg.2.2.1, hreg.2.2.2⟩

/-- **At a `Ret` with the frame still up** the function has none (`frameSize = 0`), so the homes are the registers. -/
theorem regs_ret (fc : FrameCert P.arch P.prog) {s s' c : MachEv.State World} {tr : Trace}
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (hop : P.prog.opAt s.func s.m.pc = some .Ret)
    {rest : List MachFrame} (hf : s.frames = CalleeRun.frameOf P.arch c :: rest) (at_ : AtCall P.arch P.prog c s) :
    ∀ r, homeCsr P.arch P.prog s r = s.m.regs r := by
  have hsp : s.m.regs P.arch.spReg = c.m.regs P.arch.spReg - BitVec.ofNat 64 P.arch.raPush := by
    cases hs with
    | localOp _ hf' hm _ =>
      have h2 := hop
      simp [MachEv.Prog.opAt, hf'] at h2
      cases hm <;> simp_all
    | rtCall _ hc _ _ => rw [RetMach.ret_off hop] at hc; cases hc
    | ret _ _ hfr sp _ _ =>
      rw [hf] at hfr
      cases hfr
      exact sp
    | retTop _ _ hfr _ => rw [hf] at hfr; cases hfr
    | frameNop _ ho => rcases ho with ho | ho <;> rw [hop] at ho <;> cases ho
    | _ => simp_all
  have h1 := at_.sp
  have h2 := (c.m.regs P.arch.spReg).isLt
  have er : (BitVec.ofNat 64 P.arch.raPush).toNat = P.arch.raPush := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h0 : P.prog.frameSize s.func = 0 := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, er]; omega), er] at h1
    omega
  intro r
  rw [homeCsr_eq at_.up, saveSlot_nil (fc.noSave0 _ h0)]

/-! ## The relation along the run -/

section Run
variable {R : WRun P mabi} {row : MachEv.AbiRow} (hP : P.unw = unwW P mabi) (A : UnwArch P.arch P.prog)
  (ab : RetAbi P row) (hRB : R.B = B P R.T.st)
include A ab hRB

/-- **An op of the code but its `Ret`.** -/
theorem unw_op {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
    {L j n x x' : Nat} {σs : State World} {ev : List (semM P mabi).Ev} (hj : j + 1 < L)
    (hu : unwW P mabi L j σs (R.T.st n)) (hop : R.T.hop R.B R.E (n, x) ev (n + 1, x'))
    (h : UnwStacked P mabi R (StackR P mabi R row) σs n) : UnwStacked P mabi R (StackR P mabi R row) σs (n + 1) := by
  have hin : InLen R.T.len (n + 1) := (WTrace.hop_in hop).2
  have hstep := R.T.step n hin
  obtain ⟨ops, hops, hfn, o⟩ := code_step hj hu hstep
  have hkeep : (P.tbl.calleeAt P.prog (R.T.st n).func (R.T.st n).m.pc = none ∧
      (R.T.st (n + 1)).frames = (R.T.st n).frames ∧ (R.T.st (n + 1)).outcome = (R.T.st n).outcome ∧
      (R.T.st (n + 1)).entered = (R.T.st n).entered ∧ (R.T.st (n + 1)).func = (R.T.st n).func ∧
      (R.T.st (n + 1)).proc = (R.T.st n).proc ∧ (R.T.st (n + 1)).m.mem = (R.T.st n).m.mem ∧
      (R.T.st (n + 1)).m.regs P.arch.heapReg = (R.T.st n).m.regs P.arch.heapReg) ∧
      (FrameUp P.arch P.prog (R.T.st n) →
        (FrameUp P.arch P.prog (R.T.st (n + 1)) ∧
          (R.T.st (n + 1)).m.regs P.arch.spReg = (R.T.st n).m.regs P.arch.spReg ∧
          ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st (n + 1)) r = homeCsr P.arch P.prog (R.T.st n) r) ∨
        ∃ f, P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some (.FrameExit f) ∧ f = P.prog.frameSize (R.T.st n).func ∧
          MachEv.FrameExitPost P.arch (P.prog.saved P.arch (R.T.st n).func) f (R.T.st n).m (R.T.st (n + 1)).m) ∧
      (∀ (ops' : List beamc_core.mach.MachOp), ops' = ops →
        Popped P.arch P.prog (R.T.st n).func ops' (R.T.st n).m.pc →
        Popped P.arch P.prog (R.T.st n).func ops' (R.T.st (n + 1)).m.pc ∧
          ∀ r ∈ P.arch.csrs, (R.T.st (n + 1)).m.regs r = (R.T.st n).m.regs r) := by
    rcases o with oP | ⟨op, hop, hw, _⟩
    · have O := code_keep A hops oP hstep
      refine ⟨⟨O.off, O.frames, O.outcome, O.entered, O.func, O.proc, O.mem, O.heap⟩, fun up => ?_, fun ops' heq pop => ?_⟩
      · rcases O.kind with loc | ex
        · exact .inl ⟨(home_keep ab.rk ab.rs O loc up).1, loc _ ab.rs, (home_keep ab.rk ab.rs O loc up).2⟩
        · exact .inr ex
      · subst heq
        obtain ⟨nx, pop'⟩ := pop.step oP
        refine ⟨pop', fun r hr => ?_⟩
        rcases O.kind with loc | ⟨f, hopf, -, -⟩
        · exact loc r (ab.rk r (.inl hr)).2.2
        · exact absurd (by simpa [MachEv.Prog.opAt, hops] using hopf) (nx f)
    · obtain ⟨_, ops2, pcs, hjl, -, hlen, hops2, hpc, hpcj, -⟩ := hu
      rw [hops] at hops2
      cases hops2
      have hpcj' : ops[pcs[j]'(by omega)]? = some op := by rwa [← hpcj]
      have hfree : ∀ d : Std.U8, ((∃ s0, op = .MovRR d s0) ∨ ∃ b o, op = .Load d b o) →
          d.val ≠ P.arch.heapReg ∧ d.val ≠ P.arch.spReg ∧
          (d.val ∈ P.arch.csrs → d.val ∈ P.prog.saved P.arch (R.T.st n).func) := by
        intro d hd
        have hd' : (∃ s0, ops[pcs[j]'(by omega)]? = some (.MovRR d s0)) ∨
            ∃ b o, ops[pcs[j]'(by omega)]? = some (.Load d b o) := by
          rcases hd with ⟨s0, rfl⟩ | ⟨b, o, rfl⟩
          · exact .inl ⟨s0, hpcj'⟩
          · exact .inr ⟨b, o, hpcj'⟩
        exact ⟨hpc.heap j (by omega) d hd', hpc.free j (by omega) d hd'⟩
      obtain ⟨O, hsp, hcsr⟩ := win_keep A hops hop hw hfree hstep
      refine ⟨O, fun up => .inl ⟨(home_keep_free O.2.2.2.1 O.2.2.2.2.1 O.2.2.2.2.2.2.1 hsp hcsr up).1, hsp,
          (home_keep_free O.2.2.2.1 O.2.2.2.2.1 O.2.2.2.2.2.2.1 hsp hcsr up).2⟩,
        fun ops' heq pop => ?_⟩
      subst heq
      exfalso
      obtain ⟨pcs', m', j', hm', hj', hc', hlt', ⟨f, hf⟩, heq'⟩ := pop
      have hop' : ops'[pcs'[j']'hj']? = some op := by rw [heq']; exact hop
      cases hw with
      | move => exact hc'.not_move (by omega) hop' trivial
      | load => exact hc'.not_move (by omega) hop' trivial
      | check _ =>
        obtain ⟨j0, hj0⟩ : ∃ j0, j' = j0 + 1 := ⟨j' - 1, by omega⟩
        subst hj0
        exact hc'.2.2.2.2.1 j0 hj' _ _ hop'
  obtain ⟨O_off, O_frames, O_outcome, -, O_func, O_proc, O_mem, O_heap⟩ := hkeep.1
  obtain ⟨pre, e, g, ks, eC, rf, tn, ⟨st, ent, pend⟩, fr, hsafe_s⟩ := h
  have st : StackR P mabi R row ks g (R.T.st n) := st
  have ent : EntryCsr P mabi eC ks (R.T.st n) := ent
  have pend : Pend P R ks n := pend
  obtain ⟨⟨run, np⟩, sk, ahead, rc, nh, hd⟩ := st
  have view : MachEv.heapView P.arch P.prog (R.T.st (n + 1)) = MachEv.heapView P.arch P.prog (R.T.st n) :=
    CutUnwind.heapView_congr O_mem O_heap O_proc
  have le : (MachEv.heapView P.arch P.prog (R.T.st n)).Le (MachEv.heapView P.arch P.prog (R.T.st (n + 1))) := by
    rw [view]
    exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _
  have sa : StaysAt P (R.T.st n) (R.T.st (n + 1)) := .inl ⟨O_off, O_frames, O_outcome, le⟩
  have K := AheadStay.kept_step htbl hstep sa ahead np (keep n hin sa)
  refine ⟨pre, e, g, ks, eC, rf, tn, ⟨⟨⟨K.outcome.trans run, K.alive⟩,
    CalleeRun.stackK_keep sk rfl K.frames K.callers.own, K.ahead, ?_, nh, hd.mach K.callers.exc⟩, ?_, ?_⟩, ?_, hsafe_s⟩
  · show RetChain P ks (R.T.st (n + 1)).func
    rw [O_func]
    exact rc
  · exact entryCsr_congr (fun _ _ => rfl) ab.fc le (fun K _ => SameRoots.of_mem O_mem) ent
  · exact pend_hop (k := (n, x)) (k' := (n + 1, x')) ab.nr hRB hop (Nat.le_of_eq (congrArg List.length O_frames).symm)
      pend
  intro K1 hK
  have top := (Callee.stack_step hstep).1
  rcases fr K1 hK with ⟨at_, home⟩ | ⟨⟨ops', hops', pop⟩, regs⟩
  · rcases hkeep.2.1 at_.up with ⟨up', hsp', home'⟩ | ⟨f, hopf, hf, post⟩
    · refine .inl ⟨⟨up', ?_, top.trans at_.top⟩, fun r hr => (home' r hr).trans (home r hr)⟩
      rw [O_func, hsp']
      exact at_.sp
    · refine .inr ⟨⟨ops, by rw [O_func]; exact hops, ?_⟩, fun r hr =>
        (home_exit A ab.rk hf at_.up post r hr).trans (home r hr)⟩
      obtain ⟨_, ops2, pcs, hjl, -, hlen, hops2, hpc, hpcj, -⟩ := hu
      rw [hops] at hops2
      cases hops2
      have h1 : ops[pcs[j]]? = some (.FrameExit f) := by
        rw [← hpcj]
        simpa [MachEv.Prog.opAt, hops] using hopf
      have hj1 : j + 1 < pcs.length := by omega
      have hpcDrop : PropCode P.arch P.prog (R.T.st n).func ops (pcs.drop j) :=
        hpc.prop_after (by omega) fun op ho hw => by rw [h1] at ho; cases ho; exact hw
      have hlenD : 1 < (pcs.drop j).length := by simp [List.length_drop]; omega
      have h0 : ops[(pcs.drop j)[0]'(by omega)]? = some (.FrameExit f) := by
        simpa [List.getElem_drop] using h1
      have h2 := Popped.of_exit hpcDrop hlenD h0
      have h3 : (R.T.st (n + 1)).m.pc = (pcs.drop j)[1]'hlenD := by
        have h4 := hpcDrop.2.1 0 hlenD
        have e0 : (pcs.drop j)[0]'(by omega) = (R.T.st n).m.pc := by simp [List.getElem_drop, hpcj]
        rw [e0] at h4
        rcases o with oP | ⟨op, hop, hw, -⟩
        · exact h4.det oP
        · exfalso; rw [show ops[(R.T.st n).m.pc]? = some (.FrameExit f) by simpa [MachEv.Prog.opAt, hops] using hopf] at hop
          cases hop; cases hw
      rw [O_func, h3]
      exact h2
  · rw [hops] at hops'
    cases hops'
    obtain ⟨pop', hregs⟩ := hkeep.2.2 ops rfl pop
    exact .inr ⟨⟨ops, by rw [O_func]; exact hops, by rw [O_func]; exact pop'⟩, fun r hr => (hregs r hr).trans (regs r hr)⟩

/-- **The code's `Ret` into the next frame.** `run'`: the run goes on; `noH`: the caller being
returned into has no handler (`callHandler = none`). -/
theorem unw_ret {n x x' : Nat} {σs : State World} {ev : List (semM P mabi).Ev}
    (hr : opOf P (R.T.st n) = some .Ret) (hop : R.T.hop R.B R.E (n, x) ev (n + 1, x'))
    (run' : (R.T.st (n + 1)).outcome = .running)
    (h : UnwStacked P mabi R (StackR P mabi R row) σs n)
    (noH : ∀ K ks', (∃ pre e g eC, RaisesFrom P.runtime P.code σs pre e g ∧
      Stacked P mabi R (StackR P mabi R row) eC (K :: ks') g (n, 0)) → K.cont.callHandler = none) :
    UnwStacked P mabi R (StackR P mabi R row) σs (n + 1) := by
  have hin : InLen R.T.len (n + 1) := (WTrace.hop_in hop).2
  have hstep := R.T.step n hin
  have hopR : P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some .Ret := hr
  have he : x = R.E n := by
    rcases id hop with ⟨-, h, -⟩ | ⟨h, -⟩
    · have := congrArg Prod.fst h
      simp at this
    · exact h
  obtain ⟨pre, e, g, ks, eC, rf, tn, ⟨st, ent, pend⟩, fr, hsafe_s⟩ := h
  have st : StackR P mabi R row ks g (R.T.st n) := st
  have ent : EntryCsr P mabi eC ks (R.T.st n) := ent
  have pend : Pend P R ks n := pend
  cases ks with
  | nil =>
    exfalso
    obtain ⟨-, h⟩ := ret_step hstep hr
    rcases h with ⟨fr', rest, _, hfrs, -⟩ | ⟨-, e'⟩
    · rw [RetMach.no_frames st] at hfrs
      cases hfrs
    · rw [e'] at run'
      cases run'
  | cons K ks =>
    have back : ∀ r ∈ P.arch.csrs, (R.T.st n).m.regs r = eC r := by
      intro r hrc
      rcases fr K rfl with ⟨at_, home⟩ | ⟨-, regs⟩
      · rw [← home r hrc]
        exact (regs_ret ab.fc hstep hopR (RetMach.top_frame st) at_ r).symm
      · exact regs r hrc
    obtain ⟨-, m⟩ := RetMach.ret_into ab.row ab.lay ab.fc ab.rk ab.rs ab.rh (s := R.T.st n) (q := (R.T.st n).m.pc) rfl
      hopR hstep st ent.1 back
    obtain ⟨-, -, -, pend'⟩ := pend_ret ab.nr hRB (k := (n, x)) hop he (congrArg List.length m.frames) pend
    obtain ⟨⟨run, np⟩, sk, ahead, rc, nh, hd⟩ := st
    obtain ⟨cts, h0⟩ : ∃ cts, g.stack = K.cont :: cts := by
      have h := sk.1
      unfold StackW at h
      generalize (R.T.st n).frames = fs at h
      generalize g.stack = cs at h ⊢
      cases h with
      | cons _ _ _ e _ _ => exact ⟨_, by rw [e]⟩
    have hmem : K.cont ∈ g.stack := by rw [h0]; exact List.mem_cons_self
    have hsub : ∀ q ∈ cts, q ∈ g.stack := fun q hq => by rw [h0]; exact List.mem_cons_of_mem _ hq
    obtain ⟨tb, -, sk', hent⟩ := CalleeRun.stackK_pop (σs' := ⟨K.cont.frame, cts, g.process⟩) sk h0 m.lims m.exit m.call
    have lims : (R.T.st (n + 1)).stackTop = K.call.stackTop := by
      cases sk.2.1 with
      | cons top _ _ _ => exact m.lims.1.trans top.lims.1
    have hch : K.cont.callHandler = none := noH K ks ⟨pre, e, g, eC, rf, ⟨st, ent, pend⟩⟩
    refine ⟨pre, e, ⟨K.cont.frame, cts, g.process⟩, ks, homeCsr P.arch P.prog (R.T.st (n + 1)),
      rf.pop h0 hch (nh.below _ hmem).1, tn, ⟨⟨⟨run', by rw [m.proc]; exact np⟩, sk', ?_, ?_, ?_, ?_⟩,
      hent ent.2, pend'⟩, fun K2 hK2 => .inl ⟨?_, fun _ _ => rfl⟩, hsafe_s⟩
    · exact ahead.keep rfl rfl rfl (by rw [m.proc]) (by rw [m.proc]) (by rw [m.proc])
        (by rw [m.view]; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
    · show RetChain P ks (R.T.st (n + 1)).func
      rw [tb.1.1]
      exact rc.2
    · exact nh.pop h0
    · exact .of_none (hd.clear _ hmem) fun q hq => hd.clear q (hsub q hq)
    · -- the caller's frame, at the op after its call
      have at2 : AtCall P.arch P.prog K2.call K.call := by
        cases sk.2.1 with
        | cons _ _ at_ _ =>
          refine at_ _ ?_
          cases ks with
          | nil => cases hK2
          | cons K3 ks =>
            cases hK2
            rfl
      refine ⟨?_, ?_, lims.trans at2.top⟩
      · rcases at2.up with h | h
        · exact .inl (tb.2.1.entered h)
        · refine .inr ?_
          rw [tb.2.1.func]
          exact h
      · rw [tb.2.1.sp, tb.2.1.func]
        exact at2.sp

include hP

/-- **`unwStep_of_M`'s `stay`**: the stack relation is kept where the machine is in a propagation code still. -/
theorem unw_stay {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) :
    ∀ L j σs (k k' : Nat × Nat) (ev : List (semM P mabi).Ev), L ∈ P.ulens → j < L →
      P.unw L j σs (R.T.st k.1) → R.UnwPos L j k.1 → R.T.hop R.B R.E k ev k' → k'.1 = k.1 + 1 →
      UnwStacked P mabi R (StackR P mabi R row) σs k.1 → (∃ L' j', P.unw L' j' σs (R.T.st k'.1)) →
      (∀ K ks', (∃ pre e g eC, RaisesFrom P.runtime P.code σs pre e g ∧
        Stacked P mabi R (StackR P mabi R row) eC (K :: ks') g (k.1, 0)) → K.cont.callHandler = none) →
      UnwStacked P mabi R (StackR P mabi R row) σs k'.1 := by
  rintro L j σs ⟨n, x⟩ ⟨n', x'⟩ ev - hj hu - hop hn h ⟨L', j', hu'⟩ noH
  obtain rfl : n' = n + 1 := hn
  rw [hP] at hu hu'
  rcases Nat.lt_or_eq_of_le (show j + 1 ≤ L from hj) with hj1 | hj1
  · exact unw_op A ab hRB htbl keep hj1 hu hop h
  · exact unw_ret A ab hRB (code_last hj1 hu) hop (code_running hu') h noH

end Run

end BeamcProofs.RouteB.Checker.UnwindStack
