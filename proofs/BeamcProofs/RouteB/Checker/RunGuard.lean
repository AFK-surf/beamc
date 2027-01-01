import BeamcProofs.RouteB.Checker.RunStep
import BeamcProofs.RouteB.Checker.RunInd
import BeamcProofs.RouteB.Checker.ExcField
import BeamcProofs.RouteB.Checker.CutGuardOf
import BeamcProofs.RouteB.Checker.HeapRun
import BeamcProofs.Sim.MachEvXShiftReal

/-!
# `GuardRuns` from the walk's facts at each op (K2, CUT-P-GUARD; x86-64)

The frames (`RunFrames.FrInv`), the stack limit (`RunProbe.ProbeInv`), the flags (`RunFlags.FlagInv`),
the answer inside a resolver's call (`RunInd.IndInv`) and `InMem` hold along every run from boot. With
them the guard's call-site condition (`CallSiteOk`), the collector's walk, the return addresses, the
call pushes, the no-dense-table clause and progress (`CanStep`) follow from static facts of the code
(`CodeStatic`) and of the runtime table (`TblFacts`, `ResolverRows`, `LimFacts`). What is left of each
running state is `WalkFacts`: where a `Store` not through SP goes, and the called row's domain; and the
landing value.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunGuard

open beamc_core BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top (RelSeg)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutGuard
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.FrameRoots
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunFlags
open BeamcProofs.RouteB.Checker.RunStep
open BeamcProofs.RouteB.Checker.RunInd
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.StepClass

variable {World : Type} {prog : Prog} {tbl : AbiTable World} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → mach.Cond → Bool} {rows : Nat → Option (Nat × List FLoc)}
  {runtime : Runtime World}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **What a `Store` to the word at `a` is owed.** -/
structure StoreFacts (prog : Prog) (dep : Nat → Nat → Bool) (s : MachEv.State World)
    (a : BitVec 64) : Prop where
  keeps : WordKeeps abiReal prog s a
  low : ∀ i < 8, (a + BitVec.ofNat 64 i).toNat < entrySlot prog dep s ∨
    s.stackTop.toNat ≤ (a + BitVec.ofNat 64 i).toNat
  limit : ∀ i < 8, ∀ j < 8,
    a + BitVec.ofNat 64 i ≠ s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 j
  /-- No byte of the pending exception's words. -/
  exc : ∀ f, ExcField.IsExc f → ∀ i < 8, ∀ j < 8,
    a + BitVec.ofNat 64 i ≠ s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 j

/-- **What the walk owes of a running state `s`, at its own op** (x86-64). -/
structure WalkFacts (prog : Prog) (tbl : AbiTable World) (dep : Nat → Nat → Bool) (s : MachEv.State World) :
    Prop where
  /-- A `Store` through another register than SP writes only bytes that may be written, none in
  `[entry slot, stackTop)`, none of the stack limit and none of the exception words. -/
  store : OffSeparated abiReal prog s → BinsSeparated abiReal s → ∀ r b off,
    prog.opAt s.func s.m.pc = some (.Store r b off) → b.val ≠ 4 →
    StoreFacts prog dep s (s.m.addr b.val off)
  pre : ∀ c, tbl.calleeAt prog s.func s.m.pc = some c →
    (tbl.row c).sem.pre Arch.x86 abiReal prog s

/-- A non-`.rtBs` row writes no stack slot of its own. -/
theorem rowOf_noSlots {arch : Arch} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (c : Callee) (m : MState)
    (h1 : c ≠ .rt .BsStartMatch) (h2 : c ≠ .rt .BsMatch) :
    (rowOf arch unpack exportOf (entryOf c)).writtenSlots m = [] := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- **The concrete table has `TblFacts`.** -/
theorem tblFacts_abiTable {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    TblFacts (abiTable (W := World) Arch.x86 thunkOf unpack exportOf) where
  noSlots c m h1 h2 := rowOf_noSlots c m h1 h2
  bsWritten c m h := by rcases h with rfl | rfl <;> rfl
  bsSem c h := by rcases h with rfl | rfl; exact .inl rfl; exact .inr rfl
  grow := rfl
  bifCmp := abiTable_bifCmp_noCollect

/-- **Only `CallRt RecvWait` polls** (`resumes = .poll`) in the concrete table. -/
theorem pollOnlyRecvWait_abiTable {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {prog : Prog} (g k : Nat)
    (c : BeamcProofs.Sim.MachEv.Callee)
    (hc : (abiTable (W := World) arch thunkOf unpack exportOf).calleeAt prog g k = some c)
    (hp : ((abiTable (W := World) arch thunkOf unpack exportOf).row c).resumes = .poll) :
    c = .rt .RecvWait ∧ ∃ n, prog.opAt g k = some (.CallRt .RecvWait n) := by
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i sym n hop
    cases hc
    cases sym
    case RecvWait => exact ⟨rfl, n, hop⟩
    all_goals cases hp
  · cases hc; cases hp
  · rename_i f n _
    cases ht : (abiTable (W := World) arch thunkOf unpack exportOf).thunkOf f.val with
    | none => rw [ht] at hc; cases hc
    | some t => rw [ht] at hc; cases hc; cases t <;> cases hp
  · cases hc

/-- **The static facts of a CUT build's program** (x86-64): proved (V1b, `Top/CodeStaticCut.lean`)
from the acceptance of `check_func_struct` for every function;
`StepStatic.xret`, the thunk clause of `StepStatic.tail` and `FlagStatic.env` from the instance. -/
structure CodeStatic (prog : Prog) (tbl : AbiTable World) (dep : Nat → Nat → Bool)
    (fl : Nat → Nat → mach.Cond → Bool) : Prop where
  run : RunStatic prog tbl dep
  step : StepStatic prog tbl
  flags : FlagStatic prog fl
  ind : IndStatic prog tbl
  probe : ProbeStatic prog tbl
  nonempty : ∀ (g : Nat) (ops : List mach.MachOp), prog.funcs[g]? = some ops → 0 < ops.length
  /-- A `Store` through SP writes a slot of the function's frame, with the frame up. -/
  spStore : ∀ g k r b off, prog.opAt g k = some (.Store r b off) → b.val = 4 →
    dep g k = true ∧ 0 ≤ off.val ∧ off.val + 8 ≤ (prog.frameSize g : Int)

theorem CodeStatic.noDiv (cs : CodeStatic prog tbl dep fl) {g k : Nat} (rem : Bool) :
    prog.opAt g k ≠ some (.DivRem rem) :=
  fun h => cs.step.refused _ _ _ h trivial

/-- **What holds of every running state on a run from boot.** -/
structure RunInv (prog : Prog) (tbl : AbiTable World) (dep : Nat → Nat → Bool) (fl : Nat → Nat → mach.Cond → Bool)
    (s : MachEv.State World) : Prop where
  frames : FrInv abiReal prog tbl dep s
  flags : FlagInv prog fl s
  inside : PcIn prog s
  ind : IndInv prog tbl s
  probe : ProbeInv prog tbl dep s
  mem : InMem abiReal prog s

/-- **The concrete table's resolver rows**, when every export's address, and every address the program
names a function at, is a function's x-entry. -/
theorem resolverRows_abiTable {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    (entries : ∀ m f a w, exportOf m f a = some w → XEntry prog w)
    (codes : ∀ w g, prog.funcAt w = some g → XEntry prog w) :
    ResolverRows prog (abiTable (W := World) arch thunkOf unpack exportOf) unpack exportOf :=
  ⟨rfl, rfl, rfl, entries, codes⟩

/-- The boot state has its frames. -/
theorem frInv_init {f : Nat} {s0 : MachEv.State World} (st : RunStatic prog tbl dep)
    (init : MachEv.Init Arch.x86 abiReal prog f s0) : FrInv abiReal prog tbl dep s0 := by
  obtain ⟨-, pc, fr, -, en, ra, -, ctx, -, -, lo, hi, al, -, -, sep, -⟩ := init
  have hd : dep s0.func s0.m.pc = false := by rw [pc]; exact st.depth.entry _
  have ea := entrySlot_down (prog := prog) hd
  have e8 : Arch.x86.raPush = 8 := rfl
  rw [e8] at hi al
  refine ⟨?_, by rw [ea]; exact lo, ?_, by rw [fr]; simp, ctx, (by rw [hd]; intro h; cases h),
    sep.ctxApart⟩
  · rw [ea, fr]
    refine ⟨hi, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ra
  · rw [ea, fr]
    intro b hb
    simp only [slots, List.mem_singleton] at hb
    omega

/-- `SP + off` for a nonnegative offset, with no wrap. -/
theorem addr_nonneg {m : MState} {b : Std.U8} {off : Std.I32} (h0 : 0 ≤ off.val)
    (h1 : ((m.regs b.val).toNat : Int) + off.val < 2 ^ 64) :
    ((m.addr b.val off).toNat : Int) = (m.regs b.val).toNat + off.val := by
  have hv : (off.bv.signExtend 64).toInt = off.val :=
    BitVec.toInt_signExtend_of_le (by decide)
  have hc := BitVec.toInt_eq_toNat_cond (off.bv.signExtend 64)
  have hlt := (off.bv.signExtend 64).isLt
  have hxl := (m.regs b.val).isLt
  unfold MState.addr
  rw [BitVec.toNat_add]
  split at hc <;> omega

/-- The stack pointer is within the activation's frame. -/
theorem sp_window {s : MachEv.State World}
    (window : s.stackLo.toNat + prog.frameSize s.func + 8 ≤ entrySlot prog dep s) :
    s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∧
      (dep s.func s.m.pc = false →
        s.stackLo.toNat + prog.frameSize s.func + 8 ≤ (s.m.regs Arch.x86.spReg).toNat) := by
  unfold entrySlot at window
  constructor
  · split at window <;> omega
  · intro h; rw [h] at window; simpa using window

/-- **Where a `Store` goes**, through SP or, by `w`, not. -/
theorem store_of {s : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (I : FrInv abiReal prog tbl dep s) (P : ProbeInv prog tbl dep s)
    (w : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) → b.val ≠ 4 →
      StoreFacts prog dep s (s.m.addr b.val off)) (os : OffSeparated abiReal prog s)
    (bs : BinsSeparated abiReal s) (r b : Std.U8) (off : Std.I32)
    (hop : prog.opAt s.func s.m.pc = some (.Store r b off)) :
    StoreFacts prog dep s (s.m.addr b.val off) := by
  by_cases hb : b.val = 4
  · obtain ⟨hd, h0, h8⟩ := cs.spStore _ _ _ _ _ hop hb
    have ea : entrySlot prog dep s = (s.m.regs b.val).toNat + prog.frameSize s.func := by
      rw [hb]; exact entrySlot_up hd
    have top := I.chain.top
    have ht := s.stackTop.isLt
    have lo := (sp_window (P.window cs.probe)).1
    have esp : (s.m.regs b.val).toNat = (s.m.regs Arch.x86.spReg).toNat := by rw [hb]; rfl
    have e := addr_nonneg (m := s.m) (b := b) h0 (by omega)
    refine ⟨wordKeeps_stack I.ctxOut os bs (by omega) (by omega),
      below_bytes (by omega) (by omega), fun i hi j hj he => ?_, fun f hf i hi j hj he => ?_⟩
    · have o := (lim_bytes I.ctxOut j hj).2
      rw [← he, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)] at o
      omega
    · have o := (ExcField.exc_bytes I.ctxOut hf j hj).2
      rw [← he, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)] at o
      omega
  · exact w r b off hop hb

/-- **`store_of` from the walk's facts.** -/
theorem store_of_walk {s : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (I : FrInv abiReal prog tbl dep s) (P : ProbeInv prog tbl dep s)
    (w : WalkFacts prog tbl dep s) (os : OffSeparated abiReal prog s)
    (bs : BinsSeparated abiReal s) (r b : Std.U8) (off : Std.I32)
    (hop : prog.opAt s.func s.m.pc = some (.Store r b off)) :
    StoreFacts prog dep s (s.m.addr b.val off) :=
  store_of cs I P (w.store os bs) os bs r b off hop

/-- **What a step writes may be written** (`StepWritesKeep`): of the walk only where a `Store` not through SP goes. -/
theorem stepWritesKeep_of_store {s : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (I : FrInv abiReal prog tbl dep s) (J : IndInv prog tbl s) (P : ProbeInv prog tbl dep s)
    (w : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) → b.val ≠ 4 →
      StoreFacts prog dep s (s.m.addr b.val off)) (os : OffSeparated abiReal prog s)
    (bs : BinsSeparated abiReal s) (xs : XExtraSep abiReal prog s) :
    StepWritesKeep Arch.x86 abiReal prog s := by
  have hs := (s.m.regs Arch.x86.spReg).isLt
  have ap : CtxApart abiReal s := I.ctxOut
  have top := I.chain.top
  have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by unfold entrySlot; omega
  have sub : ∀ n : Nat, n ≤ (s.m.regs Arch.x86.spReg).toNat →
      (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 n).toNat =
        (s.m.regs Arch.x86.spReg).toNat - n := by
    intro n hn
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨⟨fun r b off ho => (store_of cs I P w os bs r b off ho).keeps,
    fun rem ho => absurd ho (cs.noDiv rem)⟩, fun hop _ => ?_, fun frame ho p hp => ?_, fun f xe j hj => ?_⟩
  · have lo := (sp_window (P.window cs.probe)).1
    have e := sub 8 (by omega)
    show WordKeeps abiReal prog s (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8)
    exact wordKeeps_stack ap os bs (by omega) (by omega)
  · have lo := (sp_window (P.window cs.probe)).2 (cs.run.depth.enter _ _ _ ho).1
    have ef := cs.run.frameOp _ _ _ (.inl ho)
    have e := sub frame.val (by omega)
    exact byteKeeps_frame ap os bs (by omega) (by omega) hp
  · -- an indirect call or jump goes to `beamc_xret`, which is no function entry, or to an x-entry, whose stub shifts
    -- arguments into x registers below 256
    have bound : ∀ {w : BitVec 64}, w = prog.xret ∨ XEntry prog w → prog.funcAt w = some f → prog.nparams f ≤ 256 := by
      rintro w (rfl | ⟨g, hg, -, np⟩) hf
      · rw [cs.step.xret] at hf; cases hf
      · rw [hg] at hf; cases hf; exact np
    have np : prog.nparams f ≤ 256 := by
      obtain ⟨-, ⟨r, n, hop, hf⟩ | ⟨r, hop, hf⟩⟩ := xe
      · exact bound (J.target cs.ind (.inl ⟨n, hop⟩)) hf
      · exact bound (J.target cs.ind (.inr hop)) hf
    exact wordKeeps_xAddr ap os bs xs (by omega)

/-- **`stepWritesKeep_of_store` from the walk's facts.** -/
theorem stepWritesKeep_of_walk {s : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (I : FrInv abiReal prog tbl dep s) (J : IndInv prog tbl s) (P : ProbeInv prog tbl dep s)
    (w : WalkFacts prog tbl dep s) (os : OffSeparated abiReal prog s) (bs : BinsSeparated abiReal s)
    (xs : XExtraSep abiReal prog s) : StepWritesKeep Arch.x86 abiReal prog s :=
  stepWritesKeep_of_store cs I J P (w.store os bs) os bs xs

/-- **Every running state a run from boot reaches has its frames and its separations.** -/
theorem runInv {f : Nat} {s0 : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (tf : TblFacts tbl) (lf : LimFacts tbl) (pr : ResolverRows prog tbl unpack exportOf)
    (entry : f < prog.funcs.length) (init : MachEv.Init Arch.x86 abiReal prog f s0)
    (walk : ∀ t, ReachFromM Arch.x86 abiReal prog tbl runtime s0 t → t.outcome = .running →
      WalkFacts prog tbl dep t) {t : MachEv.State World}
    (reach : ReachFromM Arch.x86 abiReal prog tbl runtime s0 t) (run : t.outcome = .running) :
    RunInv prog tbl dep fl t := by
  have go : ∀ {a t : MachEv.State World} {k : Nat} {tr : Trace},
      RelSeg (MachEvStep Arch.x86 abiReal prog tbl runtime) a k tr t →
      ReachFromM Arch.x86 abiReal prog tbl runtime s0 a → a.outcome = .running →
      RunInv prog tbl dep fl a → t.outcome = .running → RunInv prog tbl dep fl t := by
    intro a t k tr seg
    induction seg with
    | nil => exact fun _ _ I _ => I
    | @cons a b c n first rest step path ih =>
      intro reach run J stop
      obtain ⟨I, F, -, J, P, m⟩ := J
      have hb : b.outcome = .running := by
        cases path with
        | nil => exact stop
        | cons step2 _ => exact running_of_step step2
      have w := walk a reach run
      obtain ⟨mo, mb, mx⟩ := m
      have k := stepWritesKeep_of_walk cs I J P w mo.2 mb.2 mx
      have m' : InMem abiReal prog b :=
        ⟨machEvStep_off step k mo mx, machEvStep_bins step k mb mx, machEvStep_xsep step k mb.2 mx⟩
      obtain ⟨k0, tr0, seg0⟩ := reach
      exact ih ⟨k0 + 1, tr0 ++ first,
        seg0.append (by simpa using RelSeg.cons step (RelSeg.nil b))⟩ hb
        ⟨I.step cs.run tf mx (fun r b off ho => (store_of_walk cs I P w mo.2 mb.2 r b off ho).low) cs.noDiv
            step hb, F.step cs.run cs.flags I step hb,
          pcIn_step cs.run cs.step cs.nonempty I step hb,
          J.step cs.run pr I step hb,
          P.step cs.run cs.probe lf I mx
            (fun r b off ho => (store_of_walk cs I P w mo.2 mb.2 r b off ho).limit) cs.noDiv step hb, m'⟩ stop
  obtain ⟨k, tr, seg⟩ := reach
  have m0 : InMem abiReal prog s0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, om, os, bm, bsp, hx⟩ := init
    exact ⟨⟨om, os⟩, ⟨bm, bsp⟩, hx⟩
  have p0 : PcIn prog s0 := by
    have hf := List.getElem?_eq_getElem entry
    have fn : s0.func = f := init.1
    exact pcIn_of_lt (by rw [fn]; exact hf) (by rw [init.2.1]; exact cs.nonempty _ _ hf)
  exact go seg ⟨0, [], .nil s0⟩ init.2.2.2.1 ⟨frInv_init cs.run init, .init cs.flags init, p0,
    .zero init.2.1, .init cs.run init, m0⟩ run

/-- **What a step from a reachable running state writes** (`FollowStub.MemOwe.writes`), from the walk's facts. -/
theorem writes_of_walk {f : Nat} {s0 : MachEv.State World} (cs : CodeStatic prog tbl dep fl)
    (tf : TblFacts tbl) (lf : LimFacts tbl) (pr : ResolverRows prog tbl unpack exportOf) (entry : f < prog.funcs.length)
    (init : MachEv.Init Arch.x86 abiReal prog f s0)
    (walk : ∀ t, ReachFromM Arch.x86 abiReal prog tbl runtime s0 t → t.outcome = .running →
      WalkFacts prog tbl dep t) (u : MachEv.State World) (k : Nat) (tr : Trace)
    (seg : RelSeg (MachEvStep Arch.x86 abiReal prog tbl runtime) s0 k tr u) (run : u.outcome = .running)
    (os : OffSeparated abiReal prog u) (bs : BinsSeparated abiReal u) (xs : XExtraSep abiReal prog u) :
    StepWritesKeep Arch.x86 abiReal prog u := by
  have reach : ReachFromM Arch.x86 abiReal prog tbl runtime s0 u := ⟨k, tr, seg⟩
  have R := runInv cs tf lf pr entry init walk reach run
  exact stepWritesKeep_of_walk cs R.frames R.ind R.probe (walk u reach run) os bs xs

/-- A saved register is a callee-saved one. -/
private theorem mem_csrs_of_saved : ∀ (l : List Nat) (mask r : Nat), r ∈ savedCsrs l mask → r ∈ l
  | [], _, _, h => h
  | a :: l, mask, r, h => by
    rcases List.mem_append.mp (show r ∈ (if mask % 2 = 1 then [a] else []) ++ savedCsrs l (mask / 2) from h) with
      h | h
    · split at h
      · rw [List.mem_singleton.mp h]; exact List.mem_cons_self
      · cases h
    · exact List.mem_cons_of_mem _ (mem_csrs_of_saved l _ _ h)

/-- **Only a local op or a runtime row moves the heap register** (x86-64): a call, a return, a tail jump and the frame
ops keep it. `nd`: a `TailJmpInd` is no dense table's dispatch (`RunFrames.noDense`). -/
theorem heapReg_step {s s' : MachEv.State World} {tr : Trace}
    (nd : ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) → prog.denseAt s.func s.m.pc = none)
    (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') :
    (∃ c, RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) s tr s') ∨
    (∃ ops m', prog.funcs[s.func]? = some ops ∧ MachStep ops s.m m' ∧ s' = { s with m := m' }) ∨
    s'.m.regs Arch.x86.heapReg = s.m.regs Arch.x86.heapReg := by
  have hv : Arch.x86.heapReg ∉ Arch.x86.havoc := by decide
  have sp : Arch.x86.heapReg ≠ Arch.x86.spReg := by decide
  have ra : Arch.x86.raReg ≠ some Arch.x86.heapReg := by decide
  have ret : Arch.x86.heapReg ≠ Arch.x86.retReg := by decide
  have args : Arch.x86.heapReg ∉ Arch.x86.cArgs := by decide
  have s1 : Arch.x86.heapReg ≠ Arch.x86.xScratch := by decide
  have s2 : Arch.x86.heapReg ≠ Arch.x86.xScratch2 := by decide
  have entry : ∀ {ctxA xeA : BitVec 64} {xs : Nat → BitVec 64} {n : Nat} {m m' : MState},
      XEntryPost Arch.x86 abiReal ctxA xeA xs n m m' →
      m'.regs Arch.x86.heapReg = m.regs Arch.x86.heapReg := fun hx =>
    hx.2.2.1 _ (fun hm => args (List.mem_of_mem_take hm)) (fun _ => s1) (fun _ => s2)
  cases h with
  | localOp _ hf hstep => exact .inr (.inl ⟨_, _, hf, hstep, rfl⟩)
  | rtCall _ _ _ hrow => exact .inl ⟨_, hrow⟩
  | callFunc _ _ _ _ _ hpost => exact .inr (.inr (hpost.2.2.1 _ hv sp ra))
  | callInd _ _ _ _ _ hpost hx => exact .inr (.inr ((entry hx).trans (hpost.2.2.1 _ hv sp ra)))
  | ret _ _ _ _ _ hpost => exact .inr (.inr (hpost.2.1 _ hv sp))
  | retTop => exact .inr (.inr rfl)
  | tailFunc _ _ _ _ hpost => exact .inr (.inr (hpost.1 _ hv))
  | tailInd _ _ _ _ hpost hx => exact .inr (.inr ((entry hx).trans (hpost.1 _ hv)))
  | xret _ _ _ _ _ _ hpost =>
    exact .inr (.inr ((hpost.2.1 _ hv sp).trans
      (Function.update_of_ne ret (ctxWord abiReal s (.xReg 0)) s.m.regs)))
  | xretTop => exact .inr (.inr rfl)
  | callXret _ _ _ _ _ hpost hret =>
    exact .inr (.inr (((hret.2.1 _ hv sp).trans
      (Function.update_of_ne ret (ctxWord abiReal s (.xReg 0)) _)).trans
      (hpost.2.2.1 _ hv sp ra)))
  | frameNop => exact .inr (.inr rfl)
  | frameEnter _ _ _ _ hpost => exact .inr (.inr (hpost.2.1 _ sp))
  | frameExit _ _ _ hpost =>
    refine .inr (.inr (hpost.2.2.2.1 _ sp (fun hm => ?_) (fun lr slot e => by simp [Arch.x86] at e)))
    have hc : Arch.x86.heapReg ∈ Arch.x86.csrs := mem_csrs_of_saved _ _ _ hm
    exact absurd hc (by decide)
  | trap => exact .inr (.inr rfl)
  | jumpTable _ hop hd _ _ _ _ _ =>
    rw [nd _ hop] at hd
    cases hd

/-- **The heap register's move at a step that is no runtime row** (`FollowStub.MemOwe.moves`, HEAP-BUMP-8), from its
move at a local op: every other op of a CUT build keeps it. What is left (`loc`) is the walk's
(`HeapWalk.heapMoves_iter`). -/
theorem moves_of_walk {s s' : MachEv.State World} {tr : Trace} (st : RunStatic prog tbl dep)
    (loc : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → s' = { s with m := m' } →
      HeapRun.HeapMoves Arch.x86 abiReal s s')
    (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (nr : ¬ ∃ c, RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) s tr s') :
    HeapRun.HeapMoves Arch.x86 abiReal s s' := by
  rcases heapReg_step (fun r ho => noDense st ho) h with hr | ⟨ops, m', hf, hs, e⟩ | e
  · exact absurd hr nr
  · exact loc ops m' hf hs e
  · exact .inl e

/-- **The call-site condition** (GUARD-SITE). -/
theorem callSiteOk_of {s : MachEv.State World} (st : RunStatic prog tbl dep) (tf : TblFacts tbl)
    (I : FrInv abiReal prog tbl dep s) {c : Callee} (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (room : s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat) :
    CallSiteOk Arch.x86 abiReal prog (tbl.row c) c s := by
  have top := I.chain.top
  have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by unfold entrySlot; omega
  have al := I.align (entrySlot prog dep s) (by cases s.frames <;> simp [slots])
  have hop : ∃ ops op, prog.funcs[s.func]? = some ops ∧ ops[s.m.pc]? = some op := by
    unfold AbiTable.calleeAt at hc
    cases h : prog.opAt s.func s.m.pc with
    | none => rw [h] at hc; cases hc
    | some op =>
      unfold Prog.opAt at h
      cases hf : prog.funcs[s.func]? with
      | none => simp [hf] at h
      | some ops => exact ⟨ops, op, rfl, by simpa [hf] using h⟩
  obtain ⟨ops, op, hf, hop⟩ := hop
  refine ⟨room, by omega, ?_, I.ctx, ?_, fun col => ⟨(st.rowRoots _ _ _ hc (.inl col)).2,
    fun fr hfr => (I.calls fr hfr).2.1⟩⟩
  · refine callAlign_of st.cs hf hop hc al ?_
    by_cases hg : c = .grow
    · cases hd : dep s.func s.m.pc with
      | true => exact .inl (entrySlot_up hd).symm
      | false => exact .inr ⟨hg, (entrySlot_down hd).symm⟩
    · exact .inl (body_of_callee st hc hg).1
  · by_cases hg : c = .grow
    · subst hg; trivial
    · have h : s.entered = true ∨ prog.frameSize s.func = 0 :=
        (body_of_callee st hc hg).2.imp_left I.entered
      cases c <;> first | exact h | exact absurd rfl hg

/-- **`LimitOk` from the stack check's floor** (`ProbeInv.floor`) and the overflow buffer's place. -/
theorem limitOk_of_probe {s : MachEv.State World} (P : ProbeInv prog tbl dep s)
    (xs : XExtraSep abiReal prog s) : LimitOk abiReal s :=
  ⟨P.floor, xs.1⟩

/-- **`GuardRuns` from the walk's facts**: the guard's six K2 facts, with SITE, STEP, FRAMES
and DENSE discharged from static facts. `landing` (LV) is owed of stopped states too. -/
theorem guardRuns_of_walk (ro : RowsOf prog rows) {f : Nat} {s0 : MachEv.State World}
    (cs : CodeStatic prog tbl dep fl) (tf : TblFacts tbl) (lf : LimFacts tbl) (pr : ResolverRows prog tbl unpack exportOf)
    (entry : f < prog.funcs.length)
    (init : MachEv.Init Arch.x86 abiReal prog f s0)
    (walk : ∀ t, ReachFromM Arch.x86 abiReal prog tbl runtime s0 t → t.outcome = .running →
      WalkFacts prog tbl dep t)
    (landing : ∀ t, ReachFromM Arch.x86 abiReal prog tbl runtime s0 t →
      LandingVal Arch.x86 abiReal prog t) :
    GuardRuns Arch.x86 abiReal prog tbl rows runtime s0 := by
  refine guardRuns_of_opFacts cs.run.cs.frames ro init fun t reach => ?_
  by_cases run : t.outcome = .running
  · obtain ⟨I, F, inside, J, P, mo, mb, mx⟩ := runInv cs tf lf pr entry init walk reach run
    have w := walk t reach run
    have k := stepWritesKeep_of_walk cs I J P w mo.2 mb.2 mx
    exact {
      site := fun c hc => callSiteOk_of cs.run tf I hc (sp_window (P.window cs.probe)).1
      step := canStep_of_run cs.run cs.step cs.flags I F inside (fun _ h => J.target cs.ind h)
        (Nat.le_refl _) (fun _ => (sp_window (P.window cs.probe)).1)
        (fun fr ho => by
          have h := (sp_window (P.window cs.probe)).2 (cs.run.depth.enter _ _ _ ho).1
          rw [cs.run.frameOp _ _ _ (.inl ho)]; omega) k.1
      landing := landing t reach
      limit := limitOk_of_probe P mx
      pre := fun _ => w.pre
      writes := fun _ os bs xs => stepWritesKeep_of_walk cs I J P w os bs xs
      tail := fun _ r => cs.run.tail _ _ r
      frames := fun _ => ⟨entrySlot prog dep t, I.chain,
        fun c hc col => ⟨⟨(cs.run.rowRoots _ _ _ hc (.inl col)).1, fun n e => by
          obtain rfl := Option.some.inj (hc.symm.trans (callee_of_callRt e))
          rw [tf.bifCmp] at col; cases col⟩, (body_of_callee cs.run hc (by
          rintro rfl; rw [tf.grow] at col; cases col)).1⟩,
        fun ret => (entrySlot_down (by
          rcases ret with h | ⟨r, h, -⟩
          · exact cs.run.depth.ret _ _ h
          · exact cs.run.depth.tailInd _ _ _ h)).symm⟩ }
  · obtain ⟨k, tr, seg⟩ := id reach
    obtain ⟨u, ru, hu, e⟩ := stopped_pred seg ⟨0, [], .nil s0⟩ init.2.2.2.1 run
    have site : ∀ c, tbl.calleeAt prog u.func u.m.pc = some c →
        CallSiteOk Arch.x86 abiReal prog (tbl.row c) c u := fun c hc =>
      have R := runInv cs tf lf pr entry init walk ru hu
      callSiteOk_of cs.run tf R.frames hc (sp_window (R.probe.window cs.probe)).1
    exact {
      site := by rw [e]; exact site
      step := fun h => absurd h run
      landing := landing t reach
      limit := by
        have R := runInv cs tf lf pr entry init walk ru hu
        have lim : LimitOk abiReal u := limitOk_of_probe R.probe R.mem.2.2
        rw [e]; exact lim
      pre := fun h => absurd h run
      writes := fun h => absurd h run
      tail := fun h => absurd h run
      frames := fun h => absurd h run }

end BeamcProofs.RouteB.Checker.RunGuard
