import BeamcProofs.Top.NativeRunPlanX86

/-!
# The running-block dispatch on x86-64 (`nativeMachEv`, milestone 1)

`runningPlan_of` merges labels and asks for a plan at every other running block start (`other`).
`x86Other` gives it by the op's `MachEv` edge: at a state that is not a runtime-call site, the
`MachEv` run goes on (`progress`, from the invariant), and the edge names the op:

* a local op (`localOp`): `localOp_plan`, depth by `FrameDepth.step`;
* `FrameEnter` / `FrameExit` (nonzero): `frameEnterGen_plan` / `frameExitGen_plan`;
* the entry function's `Ret`: `retTop_plan`, the return address from the edge itself;
* `Trap`: `trap_plan`;
* calls, tail jumps and runtime-call sites: `sites` (the call plans, next).

The engine-side facts of each op (`X86OpFacts`) come from ENC-IN (layout, site clause), `LocalPlain`
and the instance's frame fields; their bridge from `stepAddr` to `opAddrOf` is separate.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

theorem _root_.BeamcProofs.Sim.MachStep.op_at {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    ∃ op, ops[m.pc]? = some op := by
  cases h <;> exact ⟨_, by assumption⟩

theorem frameEnterBytes_pos {frame m : Nat} (h : frame ≠ 0) :
    0 < (frameEnterBytes frame m).length := by
  unfold frameEnterBytes; rw [if_neg h]
  rcases hc : x86CsrSaved m with _ | ⟨r, rs⟩
  · have : frameRem frame m = frame := by simp [frameRem, hc]
    rw [this, if_neg h]; unfold rspImmBytes; split <;> simp
  · have : 0 < (pushBytes r).length := by unfold pushBytes; split <;> simp
    simp only [List.length_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    omega

theorem frameExitBytes_pos {frame m : Nat} (h : frame ≠ 0) :
    0 < (frameExitBytes frame m).length := by
  unfold frameExitBytes; rw [if_neg h]
  rcases hc : x86CsrSaved m with _ | ⟨r, rs⟩
  · have : frameRem frame m = frame := by simp [frameRem, hc]
    rw [this, if_neg h]; unfold rspImmBytes; split <;> simp
  · have : 0 < (popBytes r).length := by unfold popBytes; split <;> simp
    simp only [List.length_append, List.flatMap_cons]
    omega

/-- **`FRAME-OK`** (owner V2 with `FRAME-DEPTH`; static, lead ruling 12-12 09:31): the frame op
facts of function `f` (`mask f`: its saved-CSR mask): a nonzero, aligned frame below `2^31`, the
function's frame size, room for the saved CSRs. The stack room below SP is no static fact (a probe
function's frame may exceed the guard); it is `MachEv`'s `frameEnter` premise (`enterRoom`). -/
def FrameOk (prog : Prog) (mask : Nat → Nat) (f : Nat) (fr : Std.U32) : Prop :=
  fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧ 8 * (savedCsrs Arch.x86.csrs (mask f)).length ≤ fr.val ∧
    prog.frameSize f = fr.val ∧ fr.val % 8 = 0

/-- The bytes `bs` at op `k` of `f`, a plain zone, the next op right after them. -/
def X86OpBytes (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (prog : Prog) (f k : Nat) (bs : List Std.U8) : Prop :=
  X86BytesAt code (opAddrOf prog f k) bs ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + bs.length) ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + bs.length

/-- **The engine-side facts of every op** that is neither a call nor a runtime-call site. -/
structure X86OpFacts (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (prog : Prog) (ret : Nat) (mask : Nat → Nat) : Prop where
  /-- ENC-IN's local layout, at the op addresses. -/
  layout : ∀ f ops, prog.funcs[f]? = some ops → X86LocalLayout ops code (opAddrOf prog f) (fun _ => True)
  /-- `LocalPlain`: no site, extern or relocation on a local op's bytes. -/
  plain : ∀ f ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
    (∀ l, ops[m.pc]? ≠ some (.Label l)) →
    X86PlainZone code relocs costs (opAddrOf prog f m.pc) (localEnd (opAddrOf prog f) m.pc)
  /-- Every op but a label moves the address (V1b), no jump targets its own address (V2). -/
  movesEnc : MovesEnc (opAddrOf prog) prog
  movesJump : MovesJump (opAddrOf prog) prog
  saved : ∀ f, prog.saved Arch.x86 f = savedCsrs Arch.x86.csrs (mask f)
  frame : ∀ f k fr, (prog.opAt f k = some (.FrameEnter fr) ∨ prog.opAt f k = some (.FrameExit fr)) →
    FrameOk prog mask f fr
  enter : ∀ f k fr, prog.opAt f k = some (.FrameEnter fr) →
    X86OpBytes code relocs costs prog f k (frameEnterBytes fr.val (mask f))
  exit : ∀ f k fr, prog.opAt f k = some (.FrameExit fr) →
    X86OpBytes code relocs costs prog f k (frameExitBytes fr.val (mask f))
  retAt : ∀ f k, prog.opAt f k = some .Ret →
    X86BytesAt code (opAddrOf prog f k) retBytes ∧ ¬ X86ExternAt code relocs (opAddrOf prog f k) ∧
      X86NoRelocAt code relocs (opAddrOf prog f k) ∧ costs (opAddrOf prog f k) = none
  trapAt : ∀ f k, prog.opAt f k = some .Trap → X86BytesAt code (opAddrOf prog f k) [15#u8, 11#u8]
  trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none
  landing : prog.entryRet.toNat = ret

/-- **The dispatch** (`other` of `runningPlan_of`). -/
theorem x86Other {inv : State W → Prop} {mask : Nat → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog) (allStart : ∀ f k, start f k = true)
    (F : X86OpFacts code relocs costs mabi prog ret mask)
    (progress : ∀ ms : State W, inv ms → ms.outcome = .running →
      tbl.calleeAt prog ms.func ms.m.pc = none →
      ∃ tr ms', MachEvStep Arch.x86 mabi prog tbl runtime ms tr ms')
    (enterHL : ∀ (ms : State W) (x : X86St) fr m', IsaMachEvRelX86 mabi prog ms x →
      TopRet mabi dep prog ms → prog.opAt ms.func ms.m.pc = some (.FrameEnter fr) →
      FrameEnterPost Arch.x86 (prog.saved Arch.x86 ms.func) fr.val ms.m m' →
      m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
        ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)))
    (enterRoom : ∀ (ms : State W) fr, prog.opAt ms.func ms.m.pc = some (.FrameEnter fr) →
      ms.stackLo.toNat + fr.val ≤ (ms.m.regs 4).toNat)
    (sites : ∀ {t : EventState X86St W} {ms : State W}, ms.outcome = .running →
      ms.proc.pendingExit = none → ms.frames = [] → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → inv ms → Guard Arch.x86 mabi prog tbl ms →
      (tbl.calleeAt prog ms.func ms.m.pc ≠ none ∨
        (∃ g n, prog.opAt ms.func ms.m.pc = some (.CallFunc g n)) ∨
        (∃ r n, prog.opAt ms.func ms.m.pc = some (.CallInd r n)) ∨
        (∃ g, prog.opAt ms.func ms.m.pc = some (.TailJmpFunc g)) ∨
        (∃ r, prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (frames : ms.frames = [])
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (hinv : inv ms) (guard : Guard Arch.x86 mabi prog tbl ms)
    (nl : ∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  by_cases hc : tbl.calleeAt prog ms.func ms.m.pc = none
  case neg => exact sites running pending frames rel top facts hinv guard (.inl hc)
  obtain ⟨tr, ms', edge⟩ := progress ms hinv running hc
  have opAt : ∀ {ops : List mach.MachOp} {op}, prog.funcs[ms.func]? = some ops →
      ops[ms.m.pc]? = some op → prog.opAt ms.func ms.m.pc = some op := by
    intro ops op fn h; simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact h
  cases edge with
  | localOp _ fn mstep _ =>
    obtain ⟨op, hop⟩ := mstep.op_at
    have nl' : ∀ l, op ≠ .Label l := fun l h => nl l (opAt fn (h ▸ hop))
    exact localOp_plan quiet pcOf running pending frames rel top facts guard fn
      (F.layout _ _ fn) P allStart hop nl' mstep (D.step fn mstep) (F.plain _ _ _ _ fn mstep (fun l h => nl l (opAt fn h)))
      (moves_of F.movesEnc F.movesJump fn mstep (fun l h => nl l (opAt fn h)))
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ hop =>
    exact sites running pending frames rel top facts hinv guard
      (.inr (.inl ⟨_, _, hop⟩))
  | callInd _ hop =>
    exact sites running pending frames rel top facts hinv guard
      (.inr (.inr (.inl ⟨_, _, hop⟩)))
  | tailFunc _ hop =>
    exact sites running pending frames rel top facts hinv guard
      (.inr (.inr (.inr (.inl ⟨_, hop⟩))))
  | tailInd _ hop =>
    exact sites running pending frames rel top facts hinv guard
      (.inr (.inr (.inr (.inr ⟨_, hop⟩))))
  | xretTop _ hop =>
    exact sites running pending frames rel top facts hinv guard
      (.inr (.inr (.inr (.inr ⟨_, hop⟩))))
  | ret _ _ hfr => rw [frames] at hfr; cases hfr
  | xret _ _ _ hfr => rw [frames] at hfr; cases hfr
  | retTop _ hop _ ra =>
    obtain ⟨hb, notExtern, noReloc, noSite⟩ := F.retAt _ _ hop
    rw [← rel.match_.1] at hb notExtern noReloc noSite
    exact retTop_plan quiet pcOf running pending rel ra hop frames F.landing hb notExtern noReloc
      noSite
  | frameNop _ hop h0 =>
    rcases hop with hop | hop
    · exact absurd h0 (F.frame _ _ _ (.inl hop)).1
    · exact absurd h0 (F.frame _ _ _ (.inr hop)).1
  | frameEnter _ hop hf0 post =>
    obtain ⟨-, hf, hN, hsize, h8⟩ := F.frame _ _ _ (.inl hop)
    obtain ⟨hb, zone, next⟩ := F.enter _ _ _ hop
    have ⟨flat, up⟩ := D.enter _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameEnterGen_plan quiet pcOf running pending frames rel top facts hop hf0 hf
      (F.saved _) hN hsize (enterRoom ms _ hop) flat up (allStart _ _) h8 hb (frameEnterBytes_pos hf0) zone next
      (fun m' p => enterHL ms t.cpu _ m' rel top hop p)
  | frameExit _ hop hf0 post =>
    obtain ⟨-, hf, hN, hsize, h8⟩ := F.frame _ _ _ (.inr hop)
    obtain ⟨hb, zone, next⟩ := F.exit _ _ _ hop
    have ⟨upHere, down⟩ := D.exit _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameExitGen_plan quiet pcOf running pending frames rel top facts hop hf0 hf
      (F.saved _) hN hsize upHere down (allStart _ _) h8 hb (frameExitBytes_pos hf0) zone next
  | trap _ hop =>
    have hb := F.trapAt _ _ hop
    rw [← rel.match_.1] at hb
    exact trap_plan quiet pcOf F.trapNoSite running hop hb

end BeamcProofs.Top
