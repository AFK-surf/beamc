import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

/-!
# A non-degenerate instance of the callee contract (lead R10 on #1734)

`CalleeObligations` with a caller predicate `Pre` could hold trivially (`Pre := fun _ => False`).
This file instantiates **every premise of `frameInv_of_obligations` together** on one concrete
x86-64 program whose callee grows its stack (`GrowStack`, the `.grow` row, which writes
`ctx.stack_limit`), sets its return value and returns:

* caller `0`: `FrameEnter 0; CallFunc 1; Ret` (the call site at op `1`, its frame entered);
* callee `1`: `GrowStack 16; MovRI rax 95; Ret` (`95` is the small integer `5`);

with the real ABI (`abiReal`), the concrete ABI table (`abiTable`), the summary row of a compiled
callee (`calleeRow`: collecting, every `ctx` word written, no written slots, no live x registers),
and `Pre` the caller's state at its call site. `obligations` proves `CalleeObligations`, hence
`FrameInv` and `CalleeOk` at every call site meeting `Pre`.
-/

namespace BeamcProofs.RouteB.Checker.CalleeWitness

open Aeneas Aeneas.Std
open beamc_core
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {W : Type} {runtime : Runtime W}

/-- The caller: its frame (none: size `0`), a call of function `1`, a return. -/
def callerOps : List mach.MachOp := [.FrameEnter 0#u32, .CallFunc 1#u32 0#u32, .Ret]

/-- The callee: grow the stack by 16 bytes, return the small integer `5` (word `95`). -/
def calleeOps : List mach.MachOp := [.GrowStack 16#u32, .MovRI 0#u8 95#u64, .Ret]

/-- The program: no roots anywhere (`some []`), no saved CSRs, frameless functions. -/
def wprog : Prog where
  funcs := [callerOps, calleeOps]
  consts := fun _ => {}
  savedCsrMask := fun _ => 0
  frameSize := fun _ => 0
  funcAt := fun _ => none
  xret := 0
  retAddr := fun f k => BitVec.ofNat 64 (4096 * (f + 1) + k)
  entryRet := 0
  literals := fun _ => none
  stackRoots := fun _ _ => some []
  modAtom := fun _ => 0
  bifOfKey := fun _ => none
  atomName := fun _ => ""
  nparams := fun _ => 0

/-- The concrete ABI table (no thunks). -/
def wtbl : AbiTable W :=
  abiTable Arch.x86 (fun _ => none) (fun _ => none) (fun _ _ _ => none)

/-- **A compiled callee's summary row**: collecting, every `ctx` word written, no written slots,
no live x registers. -/
def calleeRow : AbiRow where
  regsKept := []
  collects := true
  ctxWrites := fun _ => true
  writtenSlots := fun _ => []
  liveX := fun _ => 0
  mayExit := true
  mayExhaust := true
  resumes := .next
  sem := .unmodeled

/-- **The caller at its call site**: function `0` at op `1` (the call), its frame entered, the
outermost activation, running, the process parts empty, SP at least `8` above zero, and the
machine separated (the `ctx` words apart from the stack). -/
def Pre (s : State W) : Prop :=
  s.func = 0 ∧ s.m.pc = 1 ∧ s.entered = true ∧ s.frames = [] ∧ s.outcome = .running ∧
  s.proc.mailbox = [] ∧ s.proc.dict = [] ∧ s.proc.peers = [] ∧
  s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∧
  (s.m.regs Arch.x86.spReg).toNat ≤ s.stackTop.toNat ∧
  Separated Arch.x86 abiReal s

/-- The callee's frame is never up (frameless). -/
def Up (_ _ : State W) : Bool := false

/-- **The callee's walk**: function `1` in its own activation (SP the call's), at op `0` or `1`, or
at op `2` with the result `95` in RAX. -/
def WalkAt (s t : State W) : Prop :=
  t.func = 1 ∧ t.entered = false ∧ t.outcome = .running ∧
  t.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg - 8 ∧
  t.stackTop = s.stackTop ∧ t.stackLo = s.stackLo ∧ t.proc.ctxAddr = s.proc.ctxAddr ∧
  (t.m.pc = 0 ∨ t.m.pc = 1 ∨ (t.m.pc = 2 ∧ t.m.regs 0 = 95))

theorem pre_entered : ∀ s : State W, Pre s → FrameUp Arch.x86 wprog s := fun _ h => .inl h.2.2.1

/-! ## Ops and edges of the program -/

theorem opAt_callee (pc : Nat) : wprog.opAt 1 pc = calleeOps[pc]? := by
  simp [Prog.opAt, wprog]

theorem opAt_caller (pc : Nat) : wprog.opAt 0 pc = callerOps[pc]? := by
  simp [Prog.opAt, wprog]

/-- No op of the callee is a call site. -/
theorem not_callSite {t : State W} (hf : t.func = 1) : ¬ CallSite wprog wtbl t := by
  rintro (⟨f, sp, hop, -⟩ | ⟨r, sp, hop, -⟩) <;> rw [hf, opAt_callee] at hop <;>
    (rcases h : t.m.pc with _ | _ | _ | n <;> simp [h, calleeOps] at hop)

/-- A word of the stack apart from a `ctx` word or another stack word. -/
theorem read64_write64_sep (m : Memory) (a b w : BitVec 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) :
    (m.write64 b w).read64 a = m.read64 a :=
  BeamcProofs.Sim.F0.read64_write64_apart m a b w (BeamcProofs.Sim.F0.apart_of_sep h ha hb)

/-! ## What the callee keeps, in this program -/

/-- The caller's roots are none: `machRoots` of a `Pre` state is empty. -/
theorem machRoots_pre {s : State W} (pre : Pre s) (k lx : Nat) :
    machRoots Arch.x86 abiReal wprog s k lx (fun _ => true) = [] := by
  obtain ⟨-, -, -, hfr, -⟩ := pre
  simp [machRoots, wprog, hfr]

theorem rowAt_pre {s : State W} (pre : Pre s) (i : Nat) (hi : i ≤ s.frames.length) :
    rowAt wprog s i = [] := by
  obtain ⟨-, -, -, hfr, -⟩ := pre
  rw [hfr] at hi
  obtain rfl : i = 0 := Nat.le_zero.mp hi
  simp [rowAt, wprog]

/-- **What the callee keeps of a `Pre` caller**, flat: `ctx`, the caller's stack words, the CSRs
(in their registers: the callee is frameless), the stack bound; the frame down. -/
def Kept (s u : State W) : Prop :=
  u.m.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg ∧ u.proc.ctxAddr = s.proc.ctxAddr ∧
  (∀ a, InStack Arch.x86 s a → a % 8 = 0 →
    u.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a)) ∧
  (∀ r ∈ Arch.x86.csrs, u.m.regs r = s.m.regs r) ∧ StackLim abiReal s u

theorem homeCsr_down {u : State W} (hu : u.entered = false) (r : Nat) :
    homeCsr Arch.x86 wprog u r = u.m.regs r := by
  simp [homeCsr, frameLoc, youngerFrames, hu, State.read]

theorem soFar_of_kept {s u : State W} (pre : Pre s) (hu : u.entered = false) (k : Kept s u) :
    SoFar Arch.x86 abiReal wprog s u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := k
  have hp := pre
  obtain ⟨-, -, -, -, -, hmb, hd, hpe, -⟩ := hp
  refine ⟨c1, c2, fun a ha h8 => .inl (c3 a ha h8), fun i x v hi hx _ => ?_, ?_, ?_, c5⟩
  · rw [rowAt_pre pre i hi] at hx; simp at hx
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact ⟨by simp [hmb, hd, hpe], fun i w v h _ => by simp [hmb, hd, hpe] at h⟩
  · intro r hr _
    rw [homeCsr_down hu]; exact c4 r hr

theorem kept_of_soFar {s u : State W} (pre : Pre s) (hu : u.entered = false)
    (sf : SoFar Arch.x86 abiReal wprog s u) : Kept s u := by
  refine ⟨sf.ctx, sf.ctxAddr, fun a ha h8 => ?_, fun r hr => ?_, sf.slim⟩
  · rcases sf.stack a ha h8 with h | h
    · exact h
    · rw [machRoots_pre pre] at h; simp at h
  · rw [← homeCsr_down hu]
    exact sf.csr r hr (by rw [machRoots_pre pre]; simp)

theorem kept_trans {s t u : State W} (k : Kept s t)
    (ctx : u.m.regs Arch.x86.ctxReg = t.m.regs Arch.x86.ctxReg) (ca : u.proc.ctxAddr = t.proc.ctxAddr)
    (stk : ∀ a, InStack Arch.x86 s a → a % 8 = 0 →
      u.m.mem.read64 (BitVec.ofNat 64 a) = t.m.mem.read64 (BitVec.ofNat 64 a))
    (csr : ∀ r ∈ Arch.x86.csrs, u.m.regs r = t.m.regs r) (sl : StackLim abiReal t u) :
    Kept s u :=
  ⟨ctx.trans k.1, ca.trans k.2.1, fun a ha h8 => (stk a ha h8).trans (k.2.2.1 a ha h8),
    fun r hr => (csr r hr).trans (k.2.2.2.1 r hr), stackLim_trans k.2.2.2.2 sl⟩

/-- The callee's invariant, flat. -/
theorem calleeInv_iff {s t : State W} (pre : Pre s) (hu : t.entered = false) :
    CalleeInv Arch.x86 abiReal wprog Up WalkAt s t ↔
      t.frames = ⟨s.func, s.m.pc + 1, s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush⟩ ::
        s.frames ∧ Kept s t ∧ WalkAt s t := by
  have hv : frameView (Up s t) t = { t with entered := false } := by simp [frameView, Up]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hv] at h2
    have k := kept_of_soFar pre rfl h2
    exact ⟨h1, k, h3⟩
  · rintro ⟨h1, k, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [hv]
    exact soFar_of_kept pre rfl k

/-! ## The edges of the callee -/

theorem wtbl_row_grow : (wtbl (W := W)).row .grow =
    { regsKept := Arch.x86.growKeeps, collects := false,
      ctxWrites := fun f => decide (f ∈ [.stackLimit, .savedSp]),
      writtenSlots := fun _ => [], liveX := fun _ => 0, mayExit := false, mayExhaust := true,
      resumes := .next, sem := .grow } := rfl

/-- At op `0` (`GrowStack 16`) the only edge is the `.grow` row. -/
theorem step_pc0 {t t' : State W} {tr : Trace} (hf : t.func = 1) (hpc : t.m.pc = 0)
    (e : MachEvStep Arch.x86 abiReal wprog wtbl runtime t tr t') :
    RowSat Arch.x86 abiReal wprog runtime (wtbl (W := W)).signals ((wtbl (W := W)).row .grow) t tr t' := by
  cases e with
  | localOp _ hops ms _ =>
    exfalso
    rw [hf] at hops; simp only [wprog, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hops
    subst hops
    cases ms <;> simp_all [calleeOps]
  | rtCall _ hc _ h =>
    have hg : (wtbl (W := W)).calleeAt wprog t.func t.m.pc = some .grow := by
      simp [AbiTable.calleeAt, hf, hpc, opAt_callee, calleeOps]
    rw [hg] at hc; cases hc; exact h
  | _ => exfalso; simp_all [opAt_callee, calleeOps]

/-- At op `1` (`MovRI rax 95`) the only edge sets RAX and advances. -/
theorem step_pc1 {t t' : State W} {tr : Trace} (hf : t.func = 1) (hpc : t.m.pc = 1)
    (e : MachEvStep Arch.x86 abiReal wprog wtbl runtime t tr t') :
    tr = [] ∧ t' = { t with m := (t.m.set 0 (95#u64).bv).adv } := by
  cases e with
  | localOp _ hops ms _ =>
    rw [hf] at hops; simp only [wprog, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hops
    subst hops
    cases ms with
    | movRI hop _ =>
      rw [hpc] at hop; simp [calleeOps] at hop
      obtain ⟨rfl, rfl⟩ := hop
      exact ⟨rfl, rfl⟩
    | _ => exfalso; simp_all [calleeOps]
  | rtCall _ hc _ _ =>
    exfalso; simp [AbiTable.calleeAt, hf, hpc, opAt_callee, calleeOps] at hc
  | _ => exfalso; simp_all [opAt_callee, calleeOps]

/-- At op `2` (`Ret`) with one frame the only edge returns to it. -/
theorem step_pc2 {t t' : State W} {tr : Trace} {fr : MachFrame} (hf : t.func = 1)
    (hpc : t.m.pc = 2) (hfr : t.frames = [fr])
    (e : MachEvStep Arch.x86 abiReal wprog wtbl runtime t tr t') :
    ∃ m', RetPost Arch.x86 t.m (wprog.consts fr.func) fr.retOp m' ∧
      t' = { t with m := m', func := fr.func, frames := [], entered := true } := by
  cases e with
  | localOp _ hops ms _ =>
    exfalso
    rw [hf] at hops; simp only [wprog, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hops
    subst hops
    cases ms <;> simp_all [calleeOps]
  | rtCall _ hc _ _ =>
    exfalso; simp [AbiTable.calleeAt, hf, hpc, opAt_callee, calleeOps] at hc
  | ret _ _ hfr' _ _ post =>
    rw [hfr] at hfr'; simp only [List.cons.injEq] at hfr'; obtain ⟨rfl, rfl⟩ := hfr'
    exact ⟨_, post, rfl⟩
  | _ => exfalso; simp_all [opAt_callee, calleeOps]

/-! ## The obligations -/

theorem rowAt_nil {s : State W} (hfr : s.frames = []) (i : Nat) : rowAt wprog s i = [] := by
  cases i <;> simp [rowAt, wprog, hfr]

theorem exitGeo {s t : State W} (hfr : s.frames = []) : ExitGeo Arch.x86 wprog s t := by
  refine ⟨fun r h => ?_⟩
  rcases h with h | rfl | rfl | ⟨i, hi⟩
  · simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Arch.x86]
  · simp [Arch.x86]
  · simp [Arch.x86]
  · rw [rowAt_nil hfr] at hi; simp at hi

theorem outcome_95 {t : State W} (h : t.m.regs 0 = 95) : Outcome Arch.x86 wprog abiReal t := by
  refine .inl ⟨by simp [Arch.x86, h, theNonValue], .int 5, ?_⟩
  have e : t.m.regs Arch.x86.retReg = BitVec.ofNat 64 (BeamcProofs.Spec.encodeSmall 5).toNat := by
    rw [show Arch.x86.retReg = 0 from rfl, h]; decide
  rw [e]
  exact fullRepr_small (by simp only [BeamcProofs.Spec.IsFixnum, BeamcProofs.Spec.fixMin,
    BeamcProofs.Spec.fixMax]; omega)

theorem obligations :
    CalleeObligations Arch.x86 abiReal wprog (wtbl (W := W)) runtime calleeRow Pre Up WalkAt where
  entry := by
    intro s s₁ _ pre e
    have pre' := pre
    obtain ⟨hf, hpc, -, hfr, hrun, -, -, -, hlo, htop, sep⟩ := pre'
    cases e with
    | @callFunc f sp m' _ hop _ _ _ post =>
      rw [hf, hpc, opAt_caller] at hop
      simp [callerOps] at hop
      obtain ⟨rfl, rfl⟩ := hop
      obtain ⟨hsp, hmem, hregs, hpc', -⟩ := post
      have hmem' : m'.mem = s.m.mem.write64 (s.m.regs 4 - 8)
          (wprog.retAddr s.func (s.m.pc + 1)) := by simpa [Arch.x86] using hmem
      have hsp' : m'.regs 4 = s.m.regs 4 - 8 := by simpa [Arch.x86] using hsp
      have hsp8 : (s.m.regs 4 - 8).toNat = (s.m.regs 4).toNat - 8 := by
        rw [BitVec.toNat_sub_of_le] <;> simp_all [Arch.x86, BitVec.le_def] <;> omega
      have hkeep : ∀ r, r ≠ 4 → m'.regs r = s.m.regs r := fun r h =>
        hregs r (by simp [Arch.x86]) (by simpa [Arch.x86] using h) (by simp [Arch.x86])
      rw [calleeInv_iff pre rfl]
      refine ⟨by simp [hsp', Arch.x86], ⟨hkeep 15 (by decide), rfl, fun a ha _ => ?_,
        fun r hr => hkeep r (by simp [Arch.x86] at hr; omega), fun h => ?_⟩,
        rfl, rfl, by simpa using hrun, by simpa [Arch.x86] using hsp', rfl, rfl, rfl,
        .inl hpc'⟩
      · obtain ⟨ha1, ha2⟩ := ha
        have ha1' : (s.m.regs 4).toNat ≤ a := ha1
        have hlo4 : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat := hlo
        have hat : a < 2 ^ 64 := by have := s.stackTop.isLt; omega
        show m'.mem.read64 _ = _
        rw [hmem']
        apply read64_write64_sep
        · right; rw [hsp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hat]; omega
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hat]; have := s.stackTop.isLt; omega
        · rw [hsp8]; have := (s.m.regs 4).isLt; omega
      · have hc := (sep.2.2.1 .stackLimit trivial)
        obtain ⟨hnw, -, hst⟩ := hc
        have hl : (s.m.mem.write64 (s.m.regs 4 - 8) (wprog.retAddr s.func (s.m.pc + 1))).read64
            (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .stackLimit)) =
            s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .stackLimit)) := by
          refine read64_write64_sep _ _ _ _ ?_ hnw ?_
          · have hlo4 : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat := hlo
            have htop4 : (s.m.regs 4).toNat ≤ s.stackTop.toNat := htop
            rw [hsp8]
            rcases hst with h1 | h1 <;> omega
          · rw [hsp8]; have := (s.m.regs 4).isLt; omega
        simp only [ctxWord] at h
        refine ⟨rfl, ?_, ?_⟩ <;> simp only [ctxWord, hmem', hl] <;> omega
    | localOp _ hops ms _ =>
      exfalso
      rw [hf] at hops; simp only [wprog, List.getElem?_cons_zero, Option.some.injEq] at hops
      subst hops
      cases ms <;> simp_all [callerOps]
    | rtCall _ hc _ _ =>
      exfalso; simp [AbiTable.calleeAt, hf, hpc, opAt_caller, callerOps, wtbl, abiTable] at hc
    | _ => exfalso; simp_all [opAt_caller, callerOps]
  pre := fun inv _ site => (not_callSite inv.2.2.1 site).elim
  own := by
    intro s t tr t' inv pre _ e hfr'
    have w := inv.2.2
    obtain ⟨hf, hen, hrun, hsp, htop, hlo, hca, hpc⟩ := w
    rw [calleeInv_iff pre hen] at inv
    obtain ⟨hfr, k, -⟩ := inv
    have hsfr : s.frames = [] := pre.2.2.2.1
    rw [calleeInv_iff pre (by
      rcases hpc with h | h | ⟨h, -⟩
      · have r := step_pc0 hf h e; rw [wtbl_row_grow] at r; unfold RowSat at r
        exact r.1.2.2.2.1.trans hen
      · obtain ⟨-, rfl⟩ := step_pc1 hf h e; exact hen
      · exfalso; rw [hsfr] at hfr
        obtain ⟨m', -, rfl⟩ := step_pc2 hf h hfr e
        rw [hfr] at hfr'; simp at hfr')]
    rcases hpc with h0 | h1 | ⟨h2, -⟩
    · have r := step_pc0 hf h0 e
      rw [wtbl_row_grow] at r
      unfold RowSat at r
      simp only [Bool.false_eq_true, ↓reduceIte] at r
      obtain ⟨⟨hpc', hfn, hfrm, hent, hsp'⟩, hrun', htop', hlo', -, -, -, -, hca', hctx', -, -,
        hstack, ⟨hcsr, -⟩, w₁, hsem, -⟩ := r
      simp only [RowSem.holds] at hsem
      obtain ⟨-, -, frame, -, hdown, hguard⟩ := hsem
      refine ⟨hfr'.trans hfr, kept_trans k hctx' hca' (fun a ha h8 => ?_) hcsr
        (fun _ => ⟨hlo', hguard, by omega⟩),
        hfn.trans hf, hent.trans hen, hrun', hsp'.trans hsp, htop'.trans htop, hlo'.trans hlo,
        hca'.trans hca, .inr (.inl (by rw [hpc', h0]))⟩
      have hin : InStack Arch.x86 t a := by
        obtain ⟨ha1, ha2⟩ := ha
        refine ⟨?_, by rw [htop]; exact ha2⟩
        have hs8 := pre.2.2.2.2.2.2.2.2.1
        rw [hsp]
        rw [BitVec.toNat_sub_of_le] <;> simp_all [Arch.x86, BitVec.le_def] <;> omega
      rcases hstack trivial a hin h8 with ⟨base, len, hw, -⟩ | heq | ⟨hc, -⟩
      · simp at hw
      · exact heq
      · simp at hc
    · obtain ⟨-, rfl⟩ := step_pc1 hf h1 e
      refine ⟨hfr, kept_trans k ?_ rfl (fun _ _ _ => rfl) (fun r hr => ?_)
        (fun h => ⟨rfl, h, le_rfl⟩), hf, hen, hrun, hsp, htop, hlo, hca, .inr (.inr ⟨?_, ?_⟩)⟩
      · simp [MState.set, MState.adv, Arch.x86, Function.update_of_ne]
      · simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [MState.set, MState.adv, Function.update_of_ne]
      · simp [MState.set, MState.adv, h1]
      · simp [MState.set, MState.adv]
    · exfalso; rw [hsfr] at hfr
      obtain ⟨m', -, rfl⟩ := step_pc2 hf h2 hfr e
      rw [hfr] at hfr'; simp at hfr'
  call := fun inv _ site => (not_callSite inv.2.2.1 site).elim
  exit := by
    intro s t tr t' inv pre e hf' _
    have hsfr : s.frames = [] := pre.2.2.2.1
    obtain ⟨hfr, -, hf, -, -, -, -, -, -, hpc⟩ := inv
    refine ⟨rfl, exitGeo hsfr, ?_⟩
    rw [hsfr] at hfr
    rcases hpc with h0 | h1 | ⟨h2, hrax⟩
    · exfalso
      have r := step_pc0 hf h0 e
      rw [wtbl_row_grow] at r; unfold RowSat at r
      have := r.1.2.2.1
      rw [hf', hfr, hsfr] at this; simp at this
    · exfalso
      obtain ⟨-, rfl⟩ := step_pc1 hf h1 e
      rw [hfr, hsfr] at hf'; simp at hf'
    · obtain ⟨m', post, rfl⟩ := step_pc2 hf h2 hfr e
      apply outcome_95
      show m'.regs 0 = 95
      rw [post.2.1 0 (by simp [Arch.x86]) (by simp [Arch.x86])]; exact hrax

/-- **Every premise of `frameInv_of_obligations` at once**, hence the callee contract at every
call site whose caller meets `Pre`. -/
theorem calleeOk_pre {s : State W} (site : CallSite wprog wtbl s) (pre : Pre s) :
    CalleeOk Arch.x86 abiReal wprog (wtbl (W := W)) runtime calleeRow s :=
  calleeOk_of_funFrame (funFrame_of_frameInv (frameInv_of_obligations rfl rfl (fun _ => rfl)
    (fun _ => rfl) (by decide) pre_entered obligations)) site pre

/-! ## A concrete run: the call returns, through the `.grow` row

From the caller at its call site (`s0`, meeting `Pre`), the call edge, the callee's `GrowStack`
(lowering `ctx.stack_limit` from 40000 to 39984), its `MovRI` and its `Ret` bring the run back at
the op after the call (`s4`): `CalleeOk` applies to a real return. -/

def SP : BitVec 64 := 0x10000
def TOP : BitVec 64 := 0x20000
def LO : BitVec 64 := 0x1000
def CTX : BitVec 64 := 0x100000
def YOUNG : BitVec 64 := 0x200000
def HLIM : BitVec 64 := 0x300000
def LIM1 : BitVec 64 := 40000
def LIM2 : BitVec 64 := 39984
/-- `ctx.x_extra`: the overflow x registers right below `stackLo`, `8 · 240` bytes (`XExtraSep`). -/
def XE : BitVec 64 := 0x880

def regs0 : Nat → BitVec 64 := fun r =>
  if r = 4 then SP else if r = 15 then CTX else if r = 13 then YOUNG else 0

def mem00 : Memory := fun _ => 0
def mem0 : Memory :=
  ((mem00.write64 (CTX + BitVec.ofNat 64 0xe8) XE).write64 (CTX + 8) HLIM).write64 (CTX + 16) LIM1
def RA : BitVec 64 := wprog.retAddr 0 2
def mem1 : Memory := mem0.write64 (SP - 8) RA
def mem2 : Memory := mem1.write64 (CTX + 16) LIM2

def proc0 (w : W) : Proc W where
  ctxAddr := CTX
  youngLo := YOUNG
  off := fun _ => none
  bins := fun _ => none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := w

def s0 (w : W) : State W where
  m := { pc := 1, regs := regs0, flags := none, mem := mem0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := true
  proc := proc0 w

def m1 : MState := { pc := 0, regs := Function.update regs0 4 (SP - 8), flags := none, mem := mem1 }

def s1 (w : W) : State W where
  m := m1
  func := 1
  frames := [⟨0, 2, m1.regs 4⟩]
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := false
  proc := proc0 w

def m2 : MState := { m1 with pc := 1, mem := mem2 }

def s2 (w : W) : State W where
  m := m2
  func := 1
  frames := [⟨0, 2, m1.regs 4⟩]
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := false
  proc := proc0 w

def m3 : MState := (m2.set 0 (95#u64).bv).adv

def s3 (w : W) : State W where
  m := m3
  func := 1
  frames := [⟨0, 2, m1.regs 4⟩]
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := false
  proc := proc0 w

def m4 : MState where
  pc := 2
  regs := Function.update m3.regs 4 (m3.regs 4 + 8)
  flags := none
  mem := m3.mem
  mulOverflow := none
  xflags := none
  env := {}

def s4 (w : W) : State W where
  m := m4
  func := 0
  frames := []
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := true
  proc := proc0 w

theorem ctx_toNat (n : Nat) (h : n < 2 ^ 20) : (CTX + BitVec.ofNat 64 n).toNat = 0x100000 + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show CTX.toNat = 0x100000 from rfl]; omega

theorem ctxOff_le (f : CtxField) (hf : CtxReal abiReal f) : abiReal.ctxOff f ≤ 0xE8 := by
  cases f <;> simp [abiReal] <;> simp [CtxReal, abiReal] at hf <;> omega

theorem sp8_toNat : (SP - 8).toNat = 0x10000 - 8 := by decide

theorem c8 : (CTX + 8).toNat = 0x100008 := ctx_toNat 8 (by decide)
theorem c16 : (CTX + 16).toNat = 0x100010 := ctx_toNat 16 (by decide)

theorem read_mem0_hlim : mem0.read64 (CTX + 8) = HLIM := by
  unfold mem0
  rw [read64_write64_sep _ _ _ _ (by rw [c8, c16]; omega) (by rw [c8]; omega)
    (by rw [c16]; omega)]
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

theorem read_mem1_ctx (n : Nat) (h : n ≤ 0xE8) :
    mem1.read64 (CTX + BitVec.ofNat 64 n) = mem0.read64 (CTX + BitVec.ofNat 64 n) :=
  read64_write64_sep _ _ _ _ (by rw [ctx_toNat n (by omega), sp8_toNat]; omega)
    (by rw [ctx_toNat n (by omega)]; omega) (by rw [sp8_toNat]; omega)

theorem read_mem1_xe : mem1.read64 (CTX + BitVec.ofNat 64 0xe8) = XE := by
  rw [read_mem1_ctx 0xe8 (by decide)]
  unfold mem0
  rw [read64_write64_sep _ _ _ _ (by rw [ctx_toNat 0xe8 (by decide), c16]; omega)
      (by rw [ctx_toNat 0xe8 (by decide)]; omega) (by rw [c16]; omega),
    read64_write64_sep _ _ _ _ (by rw [ctx_toNat 0xe8 (by decide), c8]; omega)
      (by rw [ctx_toNat 0xe8 (by decide)]; omega) (by rw [c8]; omega)]
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

theorem xe_add (j : Nat) (hj : j < 240) :
    XE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x880 + 8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show XE.toNat = 0x880 from rfl]
  omega

/-- The buffer clauses of `RowSat` are not vacuous here: at the `.grow` call `ctx.x_extra` is
pinned right below `stackLo` (`0x880 + 8 · 240 = 0x1000`), apart from the young generation and
every `ctx` word. -/
theorem placed_s1 (w : W) : XExtraPlaced abiReal (s1 w) := by
  refine ⟨?_, .inl (by show TOP.toNat ≤ YOUNG.toNat; decide), fun f hf => .inr ?_⟩
  · show (mem1.read64 (CTX + BitVec.ofNat 64 (abiReal.ctxOff .xExtra))).toNat + 8 * (256 - 16) =
      LO.toNat
    rw [show abiReal.ctxOff .xExtra = 0xe8 from rfl, read_mem1_xe]
    decide
  · have hb := ctxOff_le f hf
    show LO.toNat ≤ (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat
    rw [ctx_toNat _ (by omega), show LO.toNat = 0x1000 from rfl]
    omega

theorem read_mem1_lim : mem1.read64 (CTX + 16) = LIM1 := by
  rw [show (CTX + 16) = CTX + BitVec.ofNat 64 16 from rfl, read_mem1_ctx 16 (by decide)]
  unfold mem0
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

theorem read_mem2_lim : mem2.read64 (CTX + 16) = LIM2 := by
  unfold mem2; exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

theorem read_mem2_ra : mem2.read64 (SP - 8) = RA := by
  unfold mem2
  rw [read64_write64_sep _ _ _ _ (by rw [sp8_toNat, c16]; omega) (by rw [sp8_toNat]; omega)
    (by rw [c16]; omega)]
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

/-- The `.grow` row writes one `ctx` word: every other one is kept. -/
theorem read_mem2_other (n : Nat) (h : n ≤ 0xE8) (h8 : n + 8 ≤ 16 ∨ 24 ≤ n) :
    mem2.read64 (CTX + BitVec.ofNat 64 n) = mem1.read64 (CTX + BitVec.ofNat 64 n) :=
  read64_write64_sep _ _ _ _ (by rw [ctx_toNat n (by omega), c16]; omega)
    (by rw [ctx_toNat n (by omega)]; omega) (by rw [c16]; omega)

/-- A stack word is apart from the `.grow` row's `ctx` word. -/
theorem read_mem2_stack (a : Nat) (ha : a + 8 ≤ 0x20000) :
    mem2.read64 (BitVec.ofNat 64 a) = mem1.read64 (BitVec.ofNat 64 a) :=
  read64_write64_sep _ _ _ _ (by rw [BitVec.toNat_ofNat, c16]; omega)
    (by rw [BitVec.toNat_ofNat]; omega) (by rw [c16]; omega)

theorem pre_s0 (w : W) : Pre (s0 w) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by show LO.toNat + 8 ≤ (regs0 4).toNat; decide,
    by show (regs0 4).toNat ≤ TOP.toNat; decide, ?_⟩
  have hl : ctxWord abiReal (s0 w) .heapLimit = HLIM := by
    show mem0.read64 (CTX + BitVec.ofNat 64 8) = HLIM
    exact read_mem0_hlim
  refine ⟨?_, .inl (by show TOP.toNat ≤ YOUNG.toNat; decide), fun f hf => ?_,
    by show YOUNG.toNat ≤ (regs0 13).toNat; decide⟩
  · rw [hl]; show (regs0 13).toNat ≤ HLIM.toNat; decide
  · have hb := ctxOff_le f hf
    show (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
      ((CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ YOUNG.toNat ∨ _) ∧
      ((CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ LO.toNat ∨
        TOP.toNat ≤ (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat)
    rw [ctx_toNat _ (by omega)]
    refine ⟨by omega, .inl (by simp [YOUNG]; omega), .inr (by simp [TOP]; omega)⟩

theorem site_s0 (w : W) : CallSite wprog (wtbl (W := W)) (s0 w) :=
  .inl ⟨1#u32, 0#u32, rfl, rfl⟩

theorem step01 (w : W) :
    MachEvStep Arch.x86 abiReal wprog (wtbl (W := W)) runtime (s0 w) [] (s1 w) := by
  refine .callFunc (f := 1#u32) (sp := 0#u32) (m' := m1) rfl rfl rfl (by decide) (by show LO.toNat + 8 ≤ (regs0 4).toNat; decide) ⟨?_, ?_, fun r _ h4 _ => ?_, rfl, rfl, rfl,
    rfl, rfl⟩
  · show Function.update regs0 4 (SP - 8) 4 = regs0 4 - BitVec.ofNat 64 8
    simp [regs0]
  · show mem1 = mem0.write64 (regs0 4 - BitVec.ofNat 64 8) (wprog.retAddr 0 (1 + 1))
    simp [mem1, regs0, RA]
  · show Function.update regs0 4 (SP - 8) r = regs0 r
    exact Function.update_of_ne h4 _ _

theorem m1_sp : m1.regs 4 = SP - 8 := by simp [m1]

theorem heapView_no_young (s t : State W) (hp : s.proc = t.proc)
    (hs : ∀ a, ¬ (s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs Arch.x86.heapReg).toNat))
    (ht : ∀ a, ¬ (t.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (t.m.regs Arch.x86.heapReg).toNat)) :
    heapView Arch.x86 wprog s = heapView Arch.x86 wprog t := by
  unfold heapView
  simp only [hs, ht, if_false]
  rw [hp]

theorem heapView_s2 (w : W) :
    heapView Arch.x86 wprog (s2 w) = heapView Arch.x86 wprog (s1 w) := by
  have n2 : ∀ a, ¬ ((s2 w).proc.youngLo.toNat ≤ a ∧
      a + 8 ≤ ((s2 w).m.regs Arch.x86.heapReg).toNat) := fun a h => by
    have h' : YOUNG.toNat ≤ a ∧ a + 8 ≤ (m1.regs 13).toNat := h
    rw [show m1.regs 13 = YOUNG by simp [m1, regs0]] at h'; omega
  exact heapView_no_young _ _ rfl n2 n2

theorem step12 (w : W) :
    MachEvStep Arch.x86 abiReal wprog (wtbl (W := W)) runtime (s1 w) [] (s2 w) := by
  have hg : (wtbl (W := W)).calleeAt wprog (s1 w).func (s1 w).m.pc = some .grow := by
    simp [AbiTable.calleeAt, s1, m1, opAt_callee, calleeOps]
  refine .rtCall rfl hg ?_ ?_
  · rw [wtbl_row_grow]
    refine ⟨by show LO.toNat + 8 ≤ (m1.regs 4).toNat; rw [m1_sp]; decide,
      by show (m1.regs 4).toNat ≤ TOP.toNat; rw [m1_sp]; decide,
      by show (m1.regs 4).toNat % 8 = 0; rw [m1_sp]; decide,
      by show m1.regs 15 = CTX; simp [m1, regs0], trivial, fun h => by simp at h⟩
  · rw [wtbl_row_grow]
    unfold RowSat
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- The `.grow` row writes neither `ctx.x_extra` nor `ctx.heap_limit`, nor the buffer.
    have hxe : ctxWord abiReal (s2 w) .xExtra = ctxWord abiReal (s1 w) .xExtra :=
      read_mem2_other 0xe8 (by decide) (.inr (by decide))
    have hhl : ctxWord abiReal (s2 w) .heapLimit = ctxWord abiReal (s1 w) .heapLimit :=
      read_mem2_other 8 (by decide) (.inl (by decide))
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun f hf hw => .inl ?_, fun _ a ha _ => .inr (.inl ?_),
      ⟨fun _ _ => rfl, rfl, fun _ => ⟨fun w v h => by rw [heapView_s2]; exact h, fun _ _ h => h⟩, rfl, rfl,
        fun _ => List.take_length,
        fun _ => by rw [heapView_s2]; exact HeapView.Le.refl _⟩, (s1 w).proc.world, ?_, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, ?_, ?_, ?_,
      fun _ j hj _ => .inl ?_, fun h => ?_, fun h => ?_, fun h => h⟩
    · -- the `ctx` words the row does not write
      have hb := ctxOff_le f hf
      show mem2.read64 (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)) =
        mem1.read64 (CTX + BitVec.ofNat 64 (abiReal.ctxOff f))
      apply read_mem2_other _ hb
      cases f <;> simp [abiReal] at hw ⊢ <;> omega
    · show mem2.read64 _ = mem1.read64 _
      apply read_mem2_stack
      have h2 : a + 8 ≤ TOP.toNat := ha.2
      rw [show TOP.toNat = 0x20000 from rfl] at h2; exact h2
    · -- the row's own effect: `stack_limit` lowered by the frame, above the guard
      refine ⟨rfl, rfl, 16#u32, rfl, ?_, ?_⟩
      · show (mem2.read64 (CTX + BitVec.ofNat 64 16)).toNat + _ ≤
          (mem1.read64 (CTX + BitVec.ofNat 64 16)).toNat
        rw [show CTX + BitVec.ofNat 64 16 = CTX + 16 from rfl, read_mem2_lim, read_mem1_lim]
        decide
      · show LO.toNat + abiReal.stackGuard + 16 ≤ (mem2.read64 (CTX + BitVec.ofNat 64 16)).toNat
        rw [show CTX + BitVec.ofNat 64 16 = CTX + 16 from rfl, read_mem2_lim]
        decide
    · try rw [if_pos ⟨trivial, rfl⟩]
      exact ⟨[], none, Spec.Runtime.Fetches.done _, by simp [ArgsRepr, s2, s1, s0, proc0], le_rfl,
        by first | (simp [s2, s1]; done) | (simp; rfl), rfl⟩
    · intro h
      have hl : ctxWord abiReal (s2 w) .heapLimit = ctxWord abiReal (s1 w) .heapLimit :=
        read_mem2_other 8 (by decide) (.inl (by decide))
      unfold Separated at h ⊢
      rw [hl]
      exact h
    · intro _ _
      exact ⟨fun a x h => by simp [s2, s1, s0, proc0, wprog] at h,
        fun a h => by simp [s2, s1, s0, proc0, wprog] at h⟩
    · intro _ _
      exact ⟨fun _ _ h => by simp [s2, s1, s0, proc0] at h,
        fun _ _ h => by simp [s2, s1, s0, proc0] at h⟩
    · -- the overflow buffer `[XE, LO)` is apart from the row's `ctx` word
      have hj' : j < 240 := hj
      show mem2.read64 (mem2.read64 (CTX + BitVec.ofNat 64 (abiReal.ctxOff .xExtra)) +
          BitVec.ofNat 64 (8 * j)) =
        mem1.read64 (mem1.read64 (CTX + BitVec.ofNat 64 (abiReal.ctxOff .xExtra)) +
          BitVec.ofNat 64 (8 * j))
      rw [show abiReal.ctxOff .xExtra = 0xe8 from rfl,
        read_mem2_other 0xe8 (by decide) (.inr (by decide)), read_mem1_xe, xe_add j hj']
      exact read_mem2_stack _ (by omega)
    · obtain ⟨h, -⟩ := h
      unfold XExtraSep at h ⊢
      rw [hxe, hhl]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ hb => by simp [s2, s1, s0, proc0] at hb⟩
    · unfold XExtraPlaced at h ⊢
      rw [hxe, hhl]
      exact h

theorem step23 (w : W) :
    MachEvStep Arch.x86 abiReal wprog (wtbl (W := W)) runtime (s2 w) [] (s3 w) :=
  .localOp rfl rfl (MachStep.movRI (d := 0#u8) (imm := 95#u64) rfl (by show (0#u8).val < 32; decide))
    (HeapLimitKept.of_mem rfl)

theorem m3_sp : m3.regs 4 = SP - 8 := by
  simp [m3, m2, m1, MState.set, MState.adv, Function.update_of_ne]

theorem step34 (w : W) :
    MachEvStep Arch.x86 abiReal wprog (wtbl (W := W)) runtime (s3 w) [] (s4 w) := by
  refine .ret (fr := ⟨0, 2, m1.regs 4⟩) (rest := []) rfl rfl rfl
    (by show m3.regs 4 = m1.regs 4; rw [m3_sp, m1_sp]) ?_ ?_
  · show m3.mem.read64 (m3.regs 4) = wprog.retAddr 0 2
    rw [m3_sp]; exact read_mem2_ra
  · refine ⟨by show m4.regs 4 = m3.regs 4 + BitVec.ofNat 64 8; simp [m4], fun r _ h => ?_, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
    exact Function.update_of_ne (show r ≠ 4 from h) _ _

/-- **The non-degenerate witness** (lead R10): a call site meeting `Pre`, a call edge, a run inside
the callee (through the `.grow` row, which lowered `ctx.stack_limit`) back at the op after the call,
and the callee contract (proved from the obligations) applied to it. -/
theorem nondegenerate (w : W) :
    ∃ s s₁ tr s', CallSite wprog (wtbl (W := W)) s ∧ Pre s ∧
      MachEvStep Arch.x86 abiReal wprog wtbl runtime s [] s₁ ∧
      Within Arch.x86 abiReal wprog wtbl runtime s.frames.length 3 s₁ tr s' ∧ BackAt s s' ∧
      (CallBack Arch.x86 abiReal wprog calleeRow s s' ∧ StackLim abiReal s s' ∧
        Outcome Arch.x86 wprog abiReal s') ∧
      (ctxWord abiReal s' .stackLimit).toNat < (ctxWord abiReal s .stackLimit).toNat := by
  have run : Within Arch.x86 abiReal wprog (wtbl (W := W)) runtime (s0 w).frames.length 3 (s1 w)
      ([] ++ ([] ++ ([] ++ []))) (s4 w) :=
    .step (by simp [s0, s1]) (step12 w) (.step (by simp [s0, s2]) (step23 w)
      (.step (by simp [s0, s3]) (step34 w)
      (.refl _)))
  have back : BackAt (s0 w) (s4 w) := ⟨rfl, rfl, rfl⟩
  obtain ⟨cb, sl, out⟩ := calleeOk_pre (runtime := runtime) (site_s0 w) (pre_s0 w) 3 _ _ _
    (step01 w) run back
  refine ⟨s0 w, s1 w, _, s4 w, site_s0 w, pre_s0 w, step01 w, run, back, ⟨cb, sl, out⟩, ?_⟩
  show (mem2.read64 (CTX + BitVec.ofNat 64 16)).toNat < (mem0.read64 (CTX + BitVec.ofNat 64 16)).toNat
  rw [show CTX + BitVec.ofNat 64 16 = CTX + 16 from rfl, read_mem2_lim]
  unfold mem0
  rw [BeamcProofs.Sim.Memory.read64_write64_same]
  decide

end BeamcProofs.RouteB.Checker.CalleeWitness
