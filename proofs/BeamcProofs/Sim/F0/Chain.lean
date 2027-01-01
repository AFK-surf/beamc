import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.MachRel
import BeamcProofs.Sim.OffKeep

/-!
# The stack chain on the narrow build's states (`ChainAt`; G4-try, plumbing P1)

The narrow certified build makes no non-tail call, so on its `MachEv` states `frames = []` and
K2's collector walk (`GcChain`) reduces to one fact about one word: the slot `E` above the current
activation holds `entryRet`, and SP is `E` minus the frame size (frame set up) or `E` (at entry,
or after `FrameExit`). `ChainAt` is that fact; at a runtime call other than `grow` the frame is set
up (`SpLink`).

This file has the parts outside the flight:
* `chainAt_init` / `chainAt_rowRestart`: a boot state and a restarted state, `E := SP`;
* `chainAt_rowNext`: a runtime row that resumes at the next op keeps the slot `E` (not written by
  the row, `AbiTable.WellFormed`; not a relocated root, `ChainRootsInFrame`; not a `ctx` word,
  `Separated`), SP, the function and the frames;
* `gcChain_of_chainAt` / `chainHere_of_chainAt`: K2's collector walk (`GcChain`, `ChainHere`) at a
  collecting runtime call, given that the object's rows agree with the program at the walked
  return points (`RowsAgree`, LV's `ProgOfImage`) and the boot landing has no row (`entryNoRow`: the
  stack map's keys lie below the text length, `bootRet ≥ text.length`).
The flight states (local steps, `FrameEnter` / `FrameExit`, tails) are P1's (`Sim/F0/Det.lean`).
-/

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}
variable {runtime : Runtime W}

/-- SP is at the frame link `E`: the frame is set up (`SP + frameSize = E`), or SP is at `E`. At a
runtime call other than `grow`, the frame is set up. -/
def SpLink (arch : Arch) (prog : Prog) (tbl : AbiTable W) (u : MachEv.State W) (E : Nat) : Prop :=
  ((u.m.regs arch.spReg).toNat + prog.frameSize u.func = E ∨ (u.m.regs arch.spReg).toNat = E) ∧
  ∀ ops, prog.funcs[u.func]? = some ops → ∀ c, tbl.calleeAt prog u.func (nextNonLabel ops u.m.pc) = some c →
    c ≠ .grow → (u.m.regs arch.spReg).toNat + prog.frameSize u.func = E

/-- **The stack chain of a narrow state**: no caller frame, the slot `E` holds `entryRet`, SP is
linked to `E`. -/
def ChainAt (arch : Arch) (prog : Prog) (tbl : AbiTable W) (u : MachEv.State W) : Prop :=
  ∃ E, u.frames = [] ∧ u.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet ∧ SpLink arch prog tbl u E

/-- **The object's rows agree with the program at the return points the collector walks** (LV's
`ProgOfImage`: `walked`, `stackRoots`, `frameSize`): the return point of a safepoint call other
than `BifCmp` (whose safepoint is not kept, `op_safepoint_need`) with stack roots has a row at its
return address, whose frame size is the function's and whose roots are those roots (up to order). -/
def RowsAgree (prog : Prog) (tbl : AbiTable W) (rows : Nat → Option (Nat × List FLoc)) : Prop :=
  ∀ g k l', SafepointCallAt prog g k → tbl.calleeAt prog g k ≠ some (.rt .BifCmp) →
    prog.stackRoots g (k + 1) = some l' →
    ∃ l, rows (prog.retAddr g (k + 1)).toNat = some (prog.frameSize g, l) ∧ l'.Perm l

/-- What a collecting runtime call ahead gives (`CallSiteOk` at the call op): its return point has
stack roots, and the op is a safepoint call. -/
def CollectsAt (prog : Prog) (tbl : AbiTable W) (u : MachEv.State W) : Prop :=
  ∀ ops, prog.funcs[u.func]? = some ops → ∀ c,
    tbl.calleeAt prog u.func (nextNonLabel ops u.m.pc) = some c → (tbl.row c).collects = true →
    (prog.stackRoots u.func (nextNonLabel ops u.m.pc + 1)).isSome ∧
      SafepointCallAt prog u.func (nextNonLabel ops u.m.pc)

/-- **K2's collector walk from the frame link** (`GcChain`): no caller frame, the slot `E` holds
`entryRet`, and SP plus the frame is `E`; the call's own row (a kept safepoint) steps over the
frame onto `E`, whose return address `entryRet` has no row (the boot landing lies past the text,
`entryNoRow`). -/
theorem gcChain_of_link {arch : Arch} {prog : Prog} {tbl : AbiTable W}
    {rows : Nat → Option (Nat × List FLoc)}
    {u : MachEv.State W} (agree : RowsAgree prog tbl rows) (entryNoRow : rows prog.entryRet.toNat = none)
    {E : Nat} (frames : u.frames = []) (slot : u.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet)
    (linked : (u.m.regs arch.spReg).toNat + prog.frameSize u.func = E) {pc : Nat} {l' : List FLoc}
    (safe : SafepointCallAt prog u.func pc) (notCmp : tbl.calleeAt prog u.func pc ≠ some (.rt .BifCmp))
    (roots : prog.stackRoots u.func (pc + 1) = some l') :
    GcChain arch prog rows pc u := by
  obtain ⟨l, row, perm⟩ := agree _ _ _ safe notCmp roots
  refine ⟨prog.frameSize u.func, l, row, ⟨l', roots, perm⟩, ?_⟩
  rw [frames, linked]
  show rows (u.m.mem.read64 (BitVec.ofNat 64 E)).toNat = none
  rw [slot]
  exact entryNoRow

/-- A collecting call is neither `grow` nor `BifCmp` (their rows do not collect). -/
theorem collecting_callee {tbl : AbiTable W} {c : Callee} (collects : (tbl.row c).collects = true)
    (growNoCollect : (tbl.row .grow).collects = false)
    (bifCmpNoCollect : (tbl.row (.rt .BifCmp)).collects = false) :
    c ≠ .grow ∧ c ≠ .rt .BifCmp := by
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · rw [growNoCollect] at collects; cases collects
  · rw [bifCmpNoCollect] at collects; cases collects

/-- **K2's `ChainHere`**, from `ChainAt` and what the collecting calls ahead give. -/
theorem chainHere_of_chainAt {arch : Arch} {prog : Prog} {tbl : AbiTable W}
    {rows : Nat → Option (Nat × List FLoc)} {u : MachEv.State W}
    (agree : RowsAgree prog tbl rows) (entryNoRow : rows prog.entryRet.toNat = none)
    (growNoCollect : (tbl.row .grow).collects = false)
    (bifCmpNoCollect : (tbl.row (.rt .BifCmp)).collects = false)
    (collectsAt : CollectsAt prog tbl u)
    (h : ChainAt arch prog tbl u)
    (cur : ∀ ops, prog.funcs[u.func]? = some ops → CurRootsInStack arch prog (nextNonLabel ops u.m.pc) u) :
    ChainHere arch prog tbl rows u := by
  intro _ ops atFunc c call collects
  obtain ⟨notGrow, notCmp⟩ := collecting_callee collects growNoCollect bifCmpNoCollect
  obtain ⟨E, frames, slot, _, linked⟩ := h
  obtain ⟨isSome, safe⟩ := collectsAt ops atFunc c call collects
  obtain ⟨l', roots⟩ := Option.isSome_iff_exists.mp isSome
  exact ⟨gcChain_of_link agree entryNoRow frames slot (linked ops atFunc c call notGrow) safe
    (by rw [call]; exact fun e => notCmp (Option.some.inj e)) roots, .of_nil frames, cur ops atFunc⟩

/-- **K2's `ChainHere` from P1's in-flight `ChainHereF`** (`Sim/F0/Det.lean`, stated inline here):
at a runtime call ahead other than `grow`, the frame link holds, its word `E` in the stack; with
the StackMap slots inside the frame (`inFrame`, from the certificate's `ChainRootsInFrame`) the current
frame's roots lie below `stackTop` (`CurRootsInStack`). -/
theorem chainHere_of_chainHereF {arch : Arch} {prog : Prog} {tbl : AbiTable W}
    {rows : Nat → Option (Nat × List FLoc)} {u : MachEv.State W}
    (agree : RowsAgree prog tbl rows) (entryNoRow : rows prog.entryRet.toNat = none)
    (growNoCollect : (tbl.row .grow).collects = false)
    (bifCmpNoCollect : (tbl.row (.rt .BifCmp)).collects = false)
    (collectsAt : u.outcome = .running → CollectsAt prog tbl u)
    (hereF : ∀ ops, prog.funcs[u.func]? = some ops → ∀ c,
      tbl.calleeAt prog u.func (nextNonLabel ops u.m.pc) = some c → c ≠ .grow →
      ∃ E, u.frames = [] ∧ u.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet ∧
        (u.m.regs arch.spReg).toNat + prog.frameSize u.func = E ∧ E + 8 ≤ u.stackTop.toNat)
    (inFrame : ∀ p rs, prog.stackRoots u.func p = some rs → ∀ off, FLoc.slot off ∈ rs →
      off + 8 ≤ prog.frameSize u.func) :
    ChainHere arch prog tbl rows u := by
  intro running ops atFunc c call collects
  obtain ⟨notGrow, notCmp⟩ := collecting_callee collects growNoCollect bifCmpNoCollect
  obtain ⟨E, frames, slot, linked, top⟩ := hereF ops atFunc c call notGrow
  obtain ⟨isSome, safe⟩ := collectsAt running ops atFunc c call collects
  obtain ⟨l', roots⟩ := Option.isSome_iff_exists.mp isSome
  refine ⟨gcChain_of_link agree entryNoRow frames slot linked safe
    (by rw [call]; exact fun e => notCmp (Option.some.inj e)) roots, .of_nil frames, ?_⟩
  -- the current frame's slots lie in the frame, below the link word `E`, below `stackTop`
  intro off hoff
  rw [roots, Option.getD_some] at hoff
  have := inFrame _ _ roots off hoff
  omega

/-- **The boot state**: `E` is the boot SP, whose slot holds `entryRet` (`Init`). At a runtime
call at op 0 other than `grow` the function has no frame (`CallSiteOk`: not yet entered). -/
theorem chainAt_init {abi : Abi} {prog : Prog} {tbl : AbiTable W} {f : Nat} {s : MachEv.State W}
    (init : Init Arch.x86 abi prog f s)
    (noFrame : ∀ ops, prog.funcs[s.func]? = some ops → ∀ c,
      tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c → c ≠ .grow → prog.frameSize s.func = 0) :
    ChainAt Arch.x86 prog tbl s := by
  obtain ⟨-, -, frames, -, -, ra, _⟩ := init
  refine ⟨(s.m.regs Arch.x86.spReg).toNat, frames, ?_, .inr rfl, fun ops atFunc c call notGrow => ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ra
  · rw [noFrame ops atFunc c call notGrow]
    rfl

/-- **A restarted state** (`RowSat` with `resumes = .restart`): `E` is the fresh SP, whose slot holds
`entryRet`. -/
theorem chainAt_rowRestart {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} {tbl : AbiTable W} {row : AbiRow}
    {s s' : MachEv.State W} {tr : Trace}
    (sat : RowSat Arch.x86 abi prog runtime signals row s tr s') (restart : row.resumes = .restart)
    (noFrame : ∀ ops, prog.funcs[s'.func]? = some ops → ∀ c,
      tbl.calleeAt prog s'.func (nextNonLabel ops s'.m.pc) = some c → c ≠ .grow → prog.frameSize s'.func = 0) :
    ChainAt Arch.x86 prog tbl s' := by
  have resumed := sat.1
  rw [restart] at resumed
  obtain ⟨-, frames, -, -, ra, _⟩ := resumed
  refine ⟨(s'.m.regs Arch.x86.spReg).toNat, frames, ?_, .inr rfl, fun ops atFunc c call notGrow => ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ra
  · rw [noFrame ops atFunc c call notGrow]
    rfl

/-- **Stack roots lie inside their frame**: every slot root of a function's StackMap row is a word
below the frame size (the collector scans `[SP, SP + frameSize)`; the return address slot above is
no root). A fact of the certified program's stack maps: `mach_verify`'s safepoint check keeps every
slot root inside the frame. -/
def ChainRootsInFrame (prog : Prog) : Prop :=
  ∀ f k roots off, prog.stackRoots f k = some roots → FLoc.slot off ∈ roots →
    off + 8 ≤ prog.frameSize f

/-- No slot a well-formed row writes reaches the word at `SP + frameSize` (nor any slot at all when
the frame is empty). -/
theorem not_written {arch : Arch} {prog : Prog} {tbl : AbiTable W} (wf : AbiTable.WellFormed arch prog tbl)
    {f pc : Nat} {c : Callee} (call : tbl.calleeAt prog f pc = some c) {m : MState} (atPc : m.pc = pc)
    {E : Nat} (linked : (m.regs arch.spReg).toNat + prog.frameSize f = E)
    (hpre : c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
      (arch.arg m 1).toNat % 8 = 0 ∧
      (m.regs arch.spReg).toNat ≤ (arch.arg m 1).toNat ∧
      (arch.arg m 1).toNat + 32 + 8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤
        (m.regs arch.spReg).toNat + prog.frameSize f) :
    ¬ Written (tbl.row c) m E := by
  intro written
  have := wf.2 f pc c call m E atPc written hpre
  omega

/-- The slot `E` above a set-up frame (or at SP with an empty frame) is no root of a call returning to
op `k`: the current row's slot roots lie below the frame size, there are no caller frames, and the
`ctx` words lie outside the stack. -/
theorem chain_not_root {abi : Abi} {prog : Prog} (roots : ChainRootsInFrame prog) {s : MachEv.State W}
    (frames : s.frames = []) (sep : Separated Arch.x86 abi s) {E k liveX : Nat}
    (linked : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = E)
    (lo : s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat) (top : E + 8 ≤ s.stackTop.toNat) :
    Loc.slot (BitVec.ofNat 64 E) ∉ machRoots Arch.x86 abi prog s k liveX := by
  have topLt := s.stackTop.isLt
  intro member
  unfold machRoots at member
  rw [frames] at member
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at member
  rcases member with (⟨loc, inRow, at_⟩ | ⟨fld, inFlds, at_⟩) | ⟨i, inRange, at_⟩
  · cases loc with
    | reg r => cases at_
    | slot off =>
      cases hrow : prog.stackRoots s.func k with
      | none => rw [hrow] at inRow; cases inRow
      | some rs =>
        rw [hrow] at inRow
        have below := roots _ _ _ _ hrow inRow
        simp only [FLoc.at, Loc.slot.injEq] at at_
        have e := congrArg BitVec.toNat at_
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
        have spLt := (s.m.regs Arch.x86.spReg).isLt
        rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega : E < 2 ^ 64)] at e
        omega
  · have inFlds' : fld = .excReason ∨ fld = .excTrace := by
      simp [List.mem_filter] at inFlds; tauto
    have real : CtxReal abi fld := by rcases inFlds' with rfl | rfl <;> trivial
    obtain ⟨-, -, outside⟩ := sep.2.2.1 fld real
    simp only [Loc.slot.injEq] at at_
    rw [at_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : E < 2 ^ 64)] at outside
    omega
  · have real : CtxReal abi (.xReg i) := by
      change i < abi.xRegs
      have := List.mem_range.mp (List.mem_filter.mp inRange).1
      omega
    obtain ⟨-, -, outside⟩ := sep.2.2.1 _ real
    simp only [Loc.slot.injEq] at at_
    rw [at_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : E < 2 ^ 64)] at outside
    omega

/-- **A runtime row that resumes at the next op keeps the chain's slot**, SP, the function and the
frames. The slot `E` is in the stack and aligned; the row does not write it, and if it collects,
it is no root. -/
theorem chainAt_rowNext_core {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} {row : AbiRow}
    {s s' : MachEv.State W} {tr : Trace} {E : Nat}
    (sat : RowSat Arch.x86 abi prog runtime signals row s tr s') (next : row.resumes = .next)
    (frames : s.frames = []) (slot : s.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet)
    (inStack : InStack Arch.x86 s E) (aligned : E % 8 = 0)
    (notWritten : ¬ Written row s.m E)
    (notRoot : row.collects = true →
      Loc.slot (BitVec.ofNat 64 E) ∉ machRoots Arch.x86 abi prog s (s.m.pc + 1) (row.liveX s.m)
        row.ctxWrites) :
    s'.frames = [] ∧ s'.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet ∧
      s'.func = s.func ∧ s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by
  have resumed := sat.1
  rw [next] at resumed
  obtain ⟨-, func, framesEq, -, sp⟩ := resumed
  have stack := sat.2.2.2.2.2.2.2.2.2.2.2.2.1 next E inStack aligned
  refine ⟨framesEq.trans frames, ?_, func, sp⟩
  rcases stack with w | kept | ⟨collects, root⟩
  · exact (notWritten w).elim
  · rw [kept]; exact slot
  · exact (notRoot collects root).elim

/-- **`ChainAt` after a runtime row that resumes at the next op**, at a call whose frame is set up
(or empty): the slot `E` is kept and SP is linked as before. The callee clause of `SpLink` at the
next op is the caller's (`nextLink`). -/
theorem chainAt_rowNext {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} {tbl : AbiTable W}
    (wf : AbiTable.WellFormed Arch.x86 prog tbl) (roots : ChainRootsInFrame prog)
    {s s' : MachEv.State W} {tr : Trace} {c : Callee} {E : Nat}
    (call : tbl.calleeAt prog s.func s.m.pc = some c)
    (hpre : c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
      (Arch.x86.arg s.m 1).toNat % 8 = 0 ∧
      (s.m.regs Arch.x86.spReg).toNat ≤ (Arch.x86.arg s.m 1).toNat ∧
      (Arch.x86.arg s.m 1).toNat + 32 +
        8 * ((prog.saved Arch.x86 s.func).length + (if Arch.x86.lr.isSome then 1 else 0)) ≤
        (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func)
    (sat : RowSat Arch.x86 abi prog runtime signals (tbl.row c) s tr s') (next : (tbl.row c).resumes = .next)
    (frames : s.frames = []) (slot : s.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet)
    (linked : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = E)
    (sep : Separated Arch.x86 abi s)
    (lo : s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat) (top : E + 8 ≤ s.stackTop.toNat)
    (aligned : E % 8 = 0)
    (nextLink : ∀ ops, prog.funcs[s'.func]? = some ops → ∀ c',
      tbl.calleeAt prog s'.func (nextNonLabel ops s'.m.pc) = some c' → c' ≠ .grow →
      (s'.m.regs Arch.x86.spReg).toNat + prog.frameSize s'.func = E) :
    ChainAt Arch.x86 prog tbl s' := by
  obtain ⟨framesEq, slotEq, func, sp⟩ :=
    chainAt_rowNext_core sat next frames slot ⟨by omega, top⟩ aligned
      (not_written wf call rfl linked hpre) (fun _ h => chain_not_root roots frames sep linked lo top (machRoots_sub h))
  refine ⟨E, framesEq, slotEq, .inl ?_, nextLink⟩
  rw [sp, func]
  exact linked

/-- **At a boundary of the second hop** (`MachRel`, no caller frame): `E` is the boot SP, whose slot
holds `entryRet` (`ras` at depth 0), and SP is the body SP (entered) or the boot SP (an empty
frame, `MachRel.entered`). -/
theorem chainAt_of_machRel {abi : Abi} {prog : Prog} {cert : MachRel.Cert} {tbl : AbiTable W}
    {bootSp : BitVec 64} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel Arch.x86 abi prog cert runtime bootSp s t) (frames : s.frames = [])
    (fits : prog.frameSize s.func ≤ bootSp.toNat) :
    ChainAt Arch.x86 prog tbl s := by
  have entry : MachRel.entrySpAt s bootSp 0 = bootSp := by simp [MachRel.entrySpAt, frames]
  have ra := rel.ras 0 (Nat.zero_le _)
  simp only [MachRel.raLoc, Arch.x86, entry, State.read, MachRel.retAddrAt, frames] at ra
  have linked : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = bootSp.toNat := by
    have sp := rel.sp
    rw [entry] at sp
    rcases rel.entered with entered | empty
    · rw [entered, if_pos rfl] at sp
      rw [sp, MachRel.bodySp, BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := bootSp.isLt; omega)]
        omega
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := bootSp.isLt; omega)]
        exact fits
    · rw [empty]
      split at sp <;> (rw [sp]; try simp [MachRel.bodySp, empty])
  refine ⟨bootSp.toNat, frames, ?_, .inl linked, fun _ _ _ _ _ => linked⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa using ra

/-! ## The in-flight form (`ChainF`, P1's backward flight construction)

The flight is built backwards from a run's last state, so the in-flight invariant fixes SP's
relation to `E` from the state alone: at entry, after a tail jump, or in a frameless function SP is
`E`; at a `Ret` / tail jump after `FrameExit` SP is `E`; otherwise the frame is set up. The F0
templates (`table.rs`: entry probe / `cold_grow` / `FrameEnter`; `return`, `tail_direct`,
`tail_mfa` with its thunk call before `FrameExit` and `cold_propagate`, `raise`) put no store before
`FrameEnter` and nothing between `FrameExit` and the `Ret` / tail jump. -/

/-- The op ends an activation after its `FrameExit`: `Ret` or a tail jump. -/
def exitedOp : Option mach.MachOp → Bool
  | some .Ret => true
  | some (.TailJmpFunc _) => true
  | some (.TailJmpInd _) => true
  | _ => false

/-- SP's relation to the frame link `E`, fixed by the state. -/
def SpAt (arch : Arch) (prog : Prog) (u : MachEv.State W) (E : Nat) : Prop :=
  if u.entered = false ∨ prog.frameSize u.func = 0 then (u.m.regs arch.spReg).toNat = E
  else if exitedOp (prog.opAt u.func u.m.pc) = true then (u.m.regs arch.spReg).toNat = E
  else (u.m.regs arch.spReg).toNat + prog.frameSize u.func = E

/-- **The in-flight stack chain.** -/
def ChainF (arch : Arch) (prog : Prog) (u : MachEv.State W) : Prop :=
  ∃ E, u.frames = [] ∧ u.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet ∧ SpAt arch prog u E

/-- SP at `E` minus the frame, or at `E`. -/
theorem SpAt.link {arch : Arch} {prog : Prog} {u : MachEv.State W} {E : Nat} (h : SpAt arch prog u E) :
    (u.m.regs arch.spReg).toNat + prog.frameSize u.func = E ∨ (u.m.regs arch.spReg).toNat = E := by
  unfold SpAt at h
  split at h
  · exact .inr h
  · split at h
    · exact .inr h
    · exact .inl h

/-- **`ChainF` gives `ChainAt`** at a state whose runtime call ahead (past `Label`s, no `grow`) is
made with the frame set up: entered or frameless (`CallSiteOk`), and not at a `Ret` / tail jump. -/
theorem chainAt_of_chainF {arch : Arch} {prog : Prog} {tbl : AbiTable W} {u : MachEv.State W}
    (h : ChainF arch prog u)
    (atCall : ∀ ops, prog.funcs[u.func]? = some ops → ∀ c,
      tbl.calleeAt prog u.func (nextNonLabel ops u.m.pc) = some c → c ≠ .grow →
      (u.entered = true ∨ prog.frameSize u.func = 0) ∧ exitedOp (prog.opAt u.func u.m.pc) = false) :
    ChainAt arch prog tbl u := by
  obtain ⟨E, frames, slot, sp⟩ := h
  refine ⟨E, frames, slot, sp.link, fun ops atFunc c call notGrow => ?_⟩
  obtain ⟨set, notExited⟩ := atCall ops atFunc c call notGrow
  unfold SpAt at sp
  split at sp
  · rename_i cond
    rcases set with e | z
    · rcases cond with ne | z'
      · rw [e] at ne; cases ne
      · rw [z', sp]; rfl
    · rw [z, sp]; rfl
  · rw [notExited, if_neg (by decide)] at sp
    exact sp

/-- **(a) A local step that keeps SP, the function, the frames, `entered` and whether the op ends
the activation**, and keeps the slot of `E` in `s`'s SP relation (a store misses it,
`StoreShapeAt`): backwards, `ChainF s'` gives `ChainF s`. -/
theorem chainF_back_local {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (sp : s'.m.regs arch.spReg = s.m.regs arch.spReg) (func : s'.func = s.func)
    (frames : s'.frames = s.frames) (entered : s'.entered = s.entered)
    (exited : exitedOp (prog.opAt s'.func s'.m.pc) = exitedOp (prog.opAt s.func s.m.pc))
    (memKeep : ∀ E, SpAt arch prog s E →
      s'.m.mem.read64 (BitVec.ofNat 64 E) = s.m.mem.read64 (BitVec.ofNat 64 E))
    (h : ChainF arch prog s') : ChainF arch prog s := by
  obtain ⟨E, fr, slot, spAt⟩ := h
  have same : SpAt arch prog s E := by
    unfold SpAt at spAt ⊢
    rw [exited, sp, func, entered] at spAt
    exact spAt
  exact ⟨E, frames ▸ fr, (memKeep E same) ▸ slot, same⟩

/-- **(b) `FrameExit`** (the activation's frame, nonzero): backwards from the `Ret` / tail jump it
leads to, SP plus the frame is `E`. -/
theorem chainF_back_frameExit {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (entered : s.entered = true) (nonzero : prog.frameSize s.func ≠ 0)
    (notExited : exitedOp (prog.opAt s.func s.m.pc) = false)
    (sp : s'.m.regs arch.spReg = s.m.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize s.func))
    (noWrap : (s.m.regs arch.spReg).toNat + prog.frameSize s.func < 2 ^ 64)
    (func : s'.func = s.func) (frames : s'.frames = s.frames) (entered' : s'.entered = s.entered)
    (mem : s'.m.mem = s.m.mem) (exited' : exitedOp (prog.opAt s'.func s'.m.pc) = true)
    (h : ChainF arch prog s') : ChainF arch prog s := by
  obtain ⟨E, fr, slot, spAt⟩ := h
  refine ⟨E, frames ▸ fr, mem ▸ slot, ?_⟩
  unfold SpAt at spAt ⊢
  rw [exited', func, entered', entered] at spAt
  rw [entered, if_neg (by simp [nonzero]), notExited, if_neg (by decide)]
  rw [if_neg (by simp [nonzero]), if_pos rfl, sp, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : prog.frameSize s.func < 2 ^ 64), Nat.mod_eq_of_lt noWrap] at spAt
  exact spAt

/-- **(c) `FrameEnter`** (the activation's frame, nonzero): it writes only `[SP - frame, SP)`, below
`E`; backwards from the set-up frame, SP is `E`. -/
theorem chainF_back_frameEnter {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (entered : s.entered = false) (nonzero : prog.frameSize s.func ≠ 0)
    (sp : s'.m.regs arch.spReg = s.m.regs arch.spReg - BitVec.ofNat 64 (prog.frameSize s.func))
    (below : prog.frameSize s.func ≤ (s.m.regs arch.spReg).toNat)
    (room : (s.m.regs arch.spReg).toNat + 8 ≤ 2 ^ 64)
    (keep : ∀ a, ¬ (a - s'.m.regs arch.spReg).toNat < prog.frameSize s.func → s'.m.mem a = s.m.mem a)
    (func : s'.func = s.func) (frames : s'.frames = s.frames) (entered' : s'.entered = true)
    (notExited' : exitedOp (prog.opAt s'.func s'.m.pc) = false)
    (h : ChainF arch prog s') : ChainF arch prog s := by
  obtain ⟨E, fr, slot, spAt⟩ := h
  unfold SpAt at spAt
  rw [notExited', func, entered', if_neg (by simp [nonzero]), if_neg (by decide)] at spAt
  have spLt := (s.m.regs arch.spReg).isLt
  have fsLt : prog.frameSize s.func < 2 ^ 64 := by omega
  have sub : (s'.m.regs arch.spReg).toNat = (s.m.regs arch.spReg).toNat - prog.frameSize s.func := by
    rw [sp, BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fsLt]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fsLt]
      exact below
  have spE : (s.m.regs arch.spReg).toNat = E := by omega
  refine ⟨E, frames ▸ fr, ?_, ?_⟩
  · rw [← slot]
    symm
    apply MachEv.read64_congr
    intro i hi
    apply keep
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, sub]
    rw [h64] at room spLt fsLt ⊢
    omega
  · unfold SpAt
    rw [entered, if_pos (.inl rfl)]
    exact spE

/-- **(e) A tail jump** (to a compiled function's entry, SP kept): backwards from the callee's entry
state (not entered, SP at `E`), the jump is made at `E`. -/
theorem chainF_back_tail {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (exited : exitedOp (prog.opAt s.func s.m.pc) = true)
    (sp : s'.m.regs arch.spReg = s.m.regs arch.spReg) (frames : s'.frames = s.frames)
    (mem : s'.m.mem = s.m.mem) (entered' : s'.entered = false)
    (h : ChainF arch prog s') : ChainF arch prog s := by
  obtain ⟨E, fr, slot, spAt⟩ := h
  unfold SpAt at spAt
  rw [entered', if_pos (.inl rfl), sp] at spAt
  refine ⟨E, frames ▸ fr, mem ▸ slot, ?_⟩
  unfold SpAt
  by_cases cond : s.entered = false ∨ prog.frameSize s.func = 0
  · rw [if_pos cond]; exact spAt
  · rw [if_neg cond, if_pos exited]; exact spAt

/-- **(f) A step that keeps the machine state, the function, the frames and `entered`** (`retTop` /
`xretTop`: only the outcome changes). -/
theorem chainF_back_same {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (m : s'.m = s.m) (func : s'.func = s.func) (frames : s'.frames = s.frames)
    (entered : s'.entered = s.entered) (h : ChainF arch prog s') : ChainF arch prog s := by
  obtain ⟨E, fr, slot, spAt⟩ := h
  refine ⟨E, frames ▸ fr, m ▸ slot, ?_⟩
  unfold SpAt at spAt ⊢
  rw [m, func, entered] at spAt
  exact spAt

/-- **(d) A runtime row that resumes at the next op** (forward, as `chainAt_rowNext`), at a call made
with the frame set up (or frameless), to an op that does not end the activation. -/
theorem chainF_rowNext {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} {tbl : AbiTable W}
    (wf : AbiTable.WellFormed Arch.x86 prog tbl) (roots : ChainRootsInFrame prog)
    {s s' : MachEv.State W} {tr : Trace} {c : Callee}
    (call : tbl.calleeAt prog s.func s.m.pc = some c)
    (hpre : c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
      (Arch.x86.arg s.m 1).toNat % 8 = 0 ∧
      (s.m.regs Arch.x86.spReg).toNat ≤ (Arch.x86.arg s.m 1).toNat ∧
      (Arch.x86.arg s.m 1).toNat + 32 +
        8 * ((prog.saved Arch.x86 s.func).length + (if Arch.x86.lr.isSome then 1 else 0)) ≤
        (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func)
    (sat : RowSat Arch.x86 abi prog runtime signals (tbl.row c) s tr s') (next : (tbl.row c).resumes = .next)
    (set : s.entered = true ∨ prog.frameSize s.func = 0)
    (notExited : exitedOp (prog.opAt s.func s.m.pc) = false)
    (notExited' : exitedOp (prog.opAt s'.func s'.m.pc) = false)
    (sep : Separated Arch.x86 abi s)
    (lo : s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat)
    (h : ChainF Arch.x86 prog s)
    (top : ∀ E, SpAt Arch.x86 prog s E → E + 8 ≤ s.stackTop.toNat ∧ E % 8 = 0) :
    ChainF Arch.x86 prog s' := by
  obtain ⟨E, frames, slot, spAt⟩ := h
  have linked : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = E := by
    have spAt' := spAt
    unfold SpAt at spAt'
    split at spAt'
    · rename_i cond
      rcases set with e | z
      · rcases cond with ne | z'
        · rw [e] at ne; cases ne
        · rw [z', spAt']; rfl
      · rw [z, spAt']; rfl
    · rw [notExited, if_neg (by decide)] at spAt'
      exact spAt'
  obtain ⟨⟨top8, aligned⟩⟩ := (⟨top E spAt⟩ : Nonempty _)
  obtain ⟨framesEq, slotEq, func, sp⟩ :=
    chainAt_rowNext_core sat next frames slot ⟨by omega, top8⟩ aligned
      (not_written wf call rfl linked hpre) (fun _ h => chain_not_root roots frames sep linked lo top8 (machRoots_sub h))
  have resumed := sat.1
  rw [next] at resumed
  obtain ⟨-, -, -, enteredEq, -⟩ := resumed
  refine ⟨E, framesEq, slotEq, ?_⟩
  unfold SpAt
  rw [notExited', sp, func, enteredEq]
  unfold SpAt at spAt
  by_cases cond : s.entered = false ∨ prog.frameSize s.func = 0
  · rw [if_pos cond]; rw [if_pos cond] at spAt; exact spAt
  · rw [if_neg cond, if_neg (by decide)]
    rw [if_neg cond, notExited, if_neg (by decide)] at spAt
    exact spAt

end BeamcProofs.Sim.F0
