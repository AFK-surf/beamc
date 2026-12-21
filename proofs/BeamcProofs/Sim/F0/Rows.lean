/-
# F0 templates: what a runtime-call row gives

`RowSat` unpacked for the rows of the concrete table the F0 templates call. `osBody_quiet`: a
non-collecting OSBODY row (`Raise`) resumes at the next op of the same activation, keeps SP,
`ctx`, the CSRs, the stack words, the `ctx` words it does not write, every representation, the
world and the mailbox (the concrete table admits no signal), and the separation.
-/
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv MachRel

variable {W : Type}

/-- The facts of a non-collecting OSBODY row step from `s` to `s'`. -/
structure QuietRow (arch : Arch) (abi : Abi) (prog : Prog) (writes : List CtxField)
    (s s' : MachEv.State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  entered : s'.entered = s.entered
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  running : s'.outcome = .running
  stackTop : s'.stackTop = s.stackTop
  stackLo : s'.stackLo = s.stackLo
  env : s'.m.env = prog.consts s'.func
  ctxAddr : s'.proc.ctxAddr = s.proc.ctxAddr
  ctxReg : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxKept : ∀ f, f ∉ writes → (∀ i, f ≠ .xReg i) → f ≠ .savedPc → f ≠ .savedSp →
    f ≠ .heapTop → f ≠ .heapLimit → f ≠ .redsLeft → ctxWord abi s' f = ctxWord abi s f
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a)
  csrs : ∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r
  repr : ∀ w v, FullRepr (heapView arch prog s) w v → FullRepr (heapView arch prog s') w v
  world : ∃ w₁, s'.proc.world = w₁
  pending : s'.proc.pendingExit = s.proc.pendingExit
  sep : Separated arch abi s → Separated arch abi s'
  off : OffInMem prog s ∧ OffSeparated abi prog s → OffInMem prog s' ∧ OffSeparated abi prog s'
  bins : BinsInMem s ∧ BinsSeparated abi s → BinsInMem s' ∧ BinsSeparated abi s'
  xplace : XExtraPlaced abi s → XExtraPlaced abi s'
  align : HeapAlignKept arch s s'

/-- A non-collecting OSBODY row of the concrete table: the row's semantics with world `w₁`, and
the quiet facts with the world equal to `w₁`. -/
theorem osBody_quiet {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : W → List (Bool × FullVal) → Option FullVal → W → Prop}
    (noSignals : ∀ w msgs exit w', signals w msgs exit w' → msgs = [] ∧ exit = none ∧ w' = w)
    {writes : List CtxField} {liveX : MState → Nat} {sem : RowSem}
    (hsem : sem.ownsMailbox = false)
    {s s' : MachEv.State W} {tr : Trace}
    -- The row roots no overflow-buffer word (`AbiRow.TouchesBuf`): its guarded clauses hold outright.
    (hlive : liveX s.m ≤ abi.xRegs)
    (sat : RowSat arch abi prog runtime signals (osBodyRow false false writes liveX sem) s tr s') :
    QuietRow arch abi prog writes s s' ∧
      ∃ w₁, RowSem.holds arch abi prog runtime sem s tr w₁ s' ∧ s'.proc.world = w₁ ∧
        s'.proc.mailbox = s.proc.mailbox := by
  obtain ⟨⟨pc, func, frames, entered, sp⟩, running, stackTop, stackLo, env, -, -, -, ctxAddr,
    ctxReg, -, ctxFrame, stack, ⟨csrs, -, repr, -, -, take, -⟩, w₁, holds, signal, -, sep, off, bins, -, -, xplace, align⟩ := sat
  have g : (osBodyRow false false writes liveX sem).TouchesBuf abi s.m → XExtraSep abi prog s := fun h => absurd h
    (AbiRow.not_touchesBuf (fun _ => rfl) (by first | exact hlive | exact Nat.zero_le _))
  obtain ⟨msgs, exit, sig, args, len, pend, -⟩ := signal
  obtain ⟨rfl, rfl, hw⟩ := noSignals _ _ _ _ sig
  have mail : s'.proc.mailbox = s.proc.mailbox := by
    have drop : s'.proc.mailbox.drop s.proc.mailbox.length = [] :=
      List.forall₂_nil_right_iff.mp args
    rw [← List.take_append_drop s.proc.mailbox.length s'.proc.mailbox, take hsem, drop,
      List.append_nil]
  refine ⟨⟨pc, func, frames, entered, sp, running, stackTop, stackLo, env, ctxAddr, ctxReg,
    ?_, ?_, csrs, (repr g).1, ⟨_, rfl⟩, ?_, sep, off g, bins g, xplace, align⟩, w₁, holds, hw, mail⟩
  · intro f notW notX h1 h2 h3 h4 h5
    have hw : (osBodyRow false false writes liveX sem).ctxWrites f = false := by
      cases f <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
        exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl (notX _) |
        simpa [osBodyRow, osBodyWrites] using notW
    rcases ctxFrame f (ctxReal_of_notX notX) hw with h | ⟨h, -⟩
    · exact h
    · cases h
  · intro a inStack aligned
    rcases stack rfl a inStack aligned with ⟨base, len, hmem, -⟩ | h | ⟨h, -⟩
    · simp [osBodyRow] at hmem
    · exact h
    · cases h
  · rw [pend]; cases s.proc.pendingExit <;> rfl

/-- The facts of a collecting OSBODY row step from `s` to `s'`. -/
structure CollectRow (arch : Arch) (abi : Abi) (prog : Prog) (writes : List CtxField)
    (liveX : MState → Nat) (s s' : MachEv.State W) (xw : Nat → Bool := fun _ => true) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  entered : s'.entered = s.entered
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  running : s'.outcome = .running
  stackTop : s'.stackTop = s.stackTop
  stackLo : s'.stackLo = s.stackLo
  env : s'.m.env = prog.consts s'.func
  ctxAddr : s'.proc.ctxAddr = s.proc.ctxAddr
  ctxReg : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxKept : ∀ f, f ∉ writes → (∀ i, f ≠ .xReg i) → f ≠ .savedPc → f ≠ .savedSp →
    f ≠ .heapTop → f ≠ .heapLimit → f ≠ .redsLeft → f ≠ .excReason → f ≠ .excTrace →
    ctxWord abi s' f = ctxWord abi s f
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) (liveX s.m)
      (osBodyWrites writes xw)
  relocated : Relocated arch abi prog (s.m.pc + 1) (liveX s.m) s s' (osBodyWrites writes xw)
  csrs : ∀ r ∈ arch.csrs,
    Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) (liveX s.m) (osBodyWrites writes xw) →
    s'.m.regs r = s.m.regs r
  mailDrop : s'.proc.mailbox.drop s.proc.mailbox.length = []
  pending : s'.proc.pendingExit = s.proc.pendingExit
  sep : Separated arch abi s → Separated arch abi s'
  off : OffInMem prog s ∧ OffSeparated abi prog s → OffInMem prog s' ∧ OffSeparated abi prog s'
  bins : BinsInMem s ∧ BinsSeparated abi s → BinsInMem s' ∧ BinsSeparated abi s'
  xplace : XExtraPlaced abi s → XExtraPlaced abi s'
  align : HeapAlignKept arch s s'

/-- A collecting OSBODY row of the concrete table. -/
theorem osBody_collect {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : W → List (Bool × FullVal) → Option FullVal → W → Prop}
    (noSignals : ∀ w msgs exit w', signals w msgs exit w' → msgs = [] ∧ exit = none ∧ w' = w)
    {writes : List CtxField} {liveX : MState → Nat} {sem : RowSem} {xw : Nat → Bool}
    {s s' : MachEv.State W} {tr : Trace}
    -- The row roots no overflow-buffer word (`AbiRow.TouchesBuf`): its guarded clauses hold outright.
    (hlive : liveX s.m ≤ abi.xRegs)
    (sat : RowSat arch abi prog runtime signals (osBodyRow true true writes liveX sem xw) s tr s') :
    CollectRow arch abi prog writes liveX s s' xw ∧
      ∃ w₁, RowSem.holds arch abi prog runtime sem s tr w₁ s' ∧ s'.proc.world = w₁ := by
  obtain ⟨⟨pc, func, frames, entered, sp⟩, running, stackTop, stackLo, env, -, -, -, ctxAddr,
    ctxReg, -, ctxFrame, stack, ⟨relocated, -, csrs⟩, w₁, holds, signal, -, sep, off, bins, -, -, xplace, align⟩ := sat
  have g : (osBodyRow true true writes liveX sem xw).TouchesBuf abi s.m → XExtraSep abi prog s := fun h => absurd h
    (AbiRow.not_touchesBuf (fun _ => rfl) (by first | exact hlive | exact Nat.zero_le _))
  obtain ⟨msgs, exit, sig, args, -, pend, -⟩ := signal
  obtain ⟨rfl, rfl, hw⟩ := noSignals _ _ _ _ sig
  refine ⟨⟨pc, func, frames, entered, sp, running, stackTop, stackLo, env, ctxAddr, ctxReg,
    ?_, ?_, relocated g, csrs, List.forall₂_nil_right_iff.mp args, ?_, sep, off g, bins g, xplace, align⟩, w₁, holds, hw⟩
  · intro f notW notX h1 h2 h3 h4 h5 h6 h7
    have hw : (osBodyRow true true writes liveX sem xw).ctxWrites f = false := by
      cases f <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
        exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl (notX _) |
        simpa [osBodyRow, osBodyWrites] using notW
    rcases ctxFrame f (ctxReal_of_notX notX) hw with h | ⟨-, h⟩
    · exact h
    · rcases h with h | h | ⟨i, h⟩
      · exact absurd h h6
      · exact absurd h h7
      · exact absurd h (notX i)
  · intro a inStack aligned
    rcases stack rfl a inStack aligned with ⟨base, len, hmem, -⟩ | h | ⟨-, h⟩
    · simp [osBodyRow] at hmem
    · exact .inl h
    · exact .inr h
  · rw [pend]; cases s.proc.pendingExit <;> rfl

/-- A collecting OSBODY row that writes the overflow buffer (`bufWrites`, `ApplyFun`): as
`osBody_collect`, its guarded clauses (`AbiRow.TouchesBuf`) taken under `XExtraSep` at the call. -/
theorem osBody_collect_buf {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : W → List (Bool × FullVal) → Option FullVal → W → Prop}
    (noSignals : ∀ w msgs exit w', signals w msgs exit w' → msgs = [] ∧ exit = none ∧ w' = w)
    {writes : List CtxField} {liveX : MState → Nat} {sem : RowSem} {xw : Nat → Bool}
    {s s' : MachEv.State W} {tr : Trace}
    {bw : Nat → Bool}
    -- The buffer's separation at the call (`XExtraSep`, the joint invariant beside THUNK-RETURN).
    (xsep : XExtraSep abi prog s)
    (sat : RowSat arch abi prog runtime signals
      { osBodyRow true true writes liveX sem xw with bufWrites := bw } s tr s') :
    CollectRow arch abi prog writes liveX s s' xw ∧
      ∃ w₁, RowSem.holds arch abi prog runtime sem s tr w₁ s' ∧ s'.proc.world = w₁ := by
  obtain ⟨⟨pc, func, frames, entered, sp⟩, running, stackTop, stackLo, env, -, -, -, ctxAddr,
    ctxReg, -, ctxFrame, stack, ⟨relocated, -, csrs⟩, w₁, holds, signal, -, sep, off, bins, -, -, xplace, align⟩ := sat
  have g : ({ osBodyRow true true writes liveX sem xw with bufWrites := bw } : AbiRow).TouchesBuf
      abi s.m → XExtraSep abi prog s := fun _ => xsep
  obtain ⟨msgs, exit, sig, args, -, pend, -⟩ := signal
  obtain ⟨rfl, rfl, hw⟩ := noSignals _ _ _ _ sig
  refine ⟨⟨pc, func, frames, entered, sp, running, stackTop, stackLo, env, ctxAddr, ctxReg,
    ?_, ?_, relocated g, csrs, List.forall₂_nil_right_iff.mp args, ?_, sep, off g, bins g, xplace, align⟩, w₁, holds, hw⟩
  · intro f notW notX h1 h2 h3 h4 h5 h6 h7
    have hw : ({ osBodyRow true true writes liveX sem xw with bufWrites := bw } : AbiRow).ctxWrites
        f = false := by
      cases f <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
        exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl (notX _) |
        simpa [osBodyRow, osBodyWrites] using notW
    rcases ctxFrame f (ctxReal_of_notX notX) hw with h | ⟨-, h⟩
    · exact h
    · rcases h with h | h | ⟨i, h⟩
      · exact absurd h h6
      · exact absurd h h7
      · exact absurd h (notX i)
  · intro a inStack aligned
    rcases stack rfl a inStack aligned with ⟨base, len, hmem, -⟩ | h | ⟨-, h⟩
    · simp [osBodyRow] at hmem
    · exact .inl h
    · exact .inr h
  · rw [pend]; cases s.proc.pendingExit <;> rfl

/-- The facts of a `GrowStack` row step from `s` to `s'` (R-GROW). -/
structure GrowRow (arch : Arch) (abi : Abi) (prog : Prog) (s s' : MachEv.State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  entered : s'.entered = s.entered
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  running : s'.outcome = .running
  stackTop : s'.stackTop = s.stackTop
  stackLo : s'.stackLo = s.stackLo
  env : s'.m.env = prog.consts s'.func
  ctxAddr : s'.proc.ctxAddr = s.proc.ctxAddr
  ctxReg : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  kept : ∀ r ∈ arch.growKeeps, s'.m.regs r = s.m.regs r
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a)
  repr : ∀ w v, FullRepr (heapView arch prog s) w v → FullRepr (heapView arch prog s') w v
  world : s'.proc.world = s.proc.world
  mailbox : s'.proc.mailbox = s.proc.mailbox
  pending : s'.proc.pendingExit = s.proc.pendingExit
  sep : Separated arch abi s → Separated arch abi s'
  off : OffInMem prog s ∧ OffSeparated abi prog s → OffInMem prog s' ∧ OffSeparated abi prog s'
  bins : BinsInMem s ∧ BinsSeparated abi s → BinsInMem s' ∧ BinsSeparated abi s'
  xplace : XExtraPlaced abi s → XExtraPlaced abi s'
  align : HeapAlignKept arch s s'
  limit : ∃ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) ∧
    (ctxWord abi s' .stackLimit).toNat + (frame.val + 15) / 16 * 16 ≤
      (ctxWord abi s .stackLimit).toNat ∧
    s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat

/-- The `GrowStack` row of the concrete table. -/
theorem grow_row {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {s s' : MachEv.State W} {tr : Trace}
    (sat : RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
      ((abiTable (W := W) arch thunkOf unpack exportOf).row .grow) s tr s') :
    GrowRow arch abi prog s s' ∧ tr = [] := by
  obtain ⟨⟨pc, func, frames, entered, sp⟩, running, stackTop, stackLo, env, -, -, -, ctxAddr,
    ctxReg, kept, -, stack, ⟨-, -, repr, -, -, take, -⟩, w₁, holds, signal, -, sep, off, bins, -, -, xplace, align⟩ := sat
  have g : ((abiTable (W := W) arch thunkOf unpack exportOf).row .grow).TouchesBuf abi s.m → XExtraSep abi prog s := fun h => absurd h
    (AbiRow.not_touchesBuf (fun _ => rfl) (by first | exact hlive | exact Nat.zero_le _))
  obtain ⟨msgs, exit, sig, args, len, pend, -⟩ := signal
  obtain ⟨rfl, rfl, hw⟩ := sig
  obtain ⟨htr, hw₁, limit⟩ := holds
  have mail : s'.proc.mailbox = s.proc.mailbox := by
    have drop : s'.proc.mailbox.drop s.proc.mailbox.length = [] :=
      List.forall₂_nil_right_iff.mp args
    rw [← List.take_append_drop s.proc.mailbox.length s'.proc.mailbox, take rfl, drop,
      List.append_nil]
  refine ⟨⟨pc, func, frames, entered, sp, running, stackTop, stackLo, env, ctxAddr, ctxReg, kept,
    ?_, (repr g).1, by rw [hw, hw₁], mail, ?_, sep, off g, bins g, xplace, align, limit⟩, htr⟩
  · intro a inStack aligned
    rcases stack rfl a inStack aligned with ⟨base, len, hmem, -⟩ | h | ⟨h, -⟩
    · simp [abiTable, rowOf, entryOf] at hmem
    · exact h
    · cases h
  · rw [pend]; cases s.proc.pendingExit <;> rfl

/-- **A row that neither collects nor writes the x registers keeps every x register** (the `ctx`
x registers by the `ctx` frame rule, the overflow buffer by its own clause, given the buffer's
place). -/
theorem rowSat_xWord_keep {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : W → List (Bool × FullVal) → Option FullVal → W → Prop} {row : AbiRow}
    {s s' : MachEv.State W} {tr : Trace}
    (sat : RowSat arch abi prog runtime signals row s tr s') (nc : row.collects = false)
    (nwx : ∀ i, row.ctxWrites (.xReg i) = false) (nbuf : ∀ j, row.bufWrites j = false)
    (xp : XExtraPlaced abi s) : ∀ i, i < abi.xMax → xWord abi s' i = xWord abi s i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ctxFrame, -, -, -, -, -, -, -, -, -, buf, -, -⟩ := sat
  intro i hi
  unfold xWord
  split
  · rename_i hx
    rcases ctxFrame (.xReg i) hx (nwx i) with h | ⟨h, -⟩
    · exact h
    · rw [nc] at h; cases h
  · rename_i hx
    rcases buf xp (i - abi.xRegs) (by simp only [xExtraCap]; omega) (nbuf _) with h | ⟨h, -⟩
    · exact h
    · rw [nc] at h; cases h

end BeamcProofs.Sim.F0
