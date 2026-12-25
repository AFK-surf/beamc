import BeamcProofs.Top.NativeRunPlanX86
import BeamcProofs.Top.NativeEnvX86
import BeamcProofs.Top.ThunkReturn
import BeamcProofs.Top.NativeGrowX86
import BeamcProofs.Sim.MachToIsa.X86GrowMachEv

/-!
# The running-block dispatch on x86-64 (`nativeMachEv`, milestone 1)

`runningPlan_of` merges labels and asks for a plan at every other running block start (`other`).
`x86Other` gives it by the op's `MachEv` edge: at a state that is not a runtime-call site, the
`MachEv` run goes on (`Guard`'s `CanStep`), and the edge names the op:

* a local op (`localOp`): `localOp_plan`, depth by `FrameDepth.step`;
* `FrameEnter` / `FrameExit` (nonzero): `frameEnterGen_plan` / `frameExitGen_plan`;
* the entry function's `Ret`: `retTop_plan`, the return address from the edge itself;
* `Trap`: `trap_plan`;
* calls (`callFuncGen_plan`, `callIndGen_plan`), tail jumps (`tailFuncGen_plan`, `tailIndGen_plan`),
  `beamc_xret` (`xretTop_plan`, `xretNested_plan`; a call to it, `callXretGen_plan`), returns to a caller (`retNested_plan`);
* the runtime-call sites (`calleeAt = some _`): `rtSite_plan` by `THUNK-RETURN`, the lane of a
  direct `call` (`directCall_lane`) or of the grow step (`growLane_x86`, E4's bytes `growAt`).

The engine-side facts of each op (`X86OpFacts`) come from ENC-IN (layout, site clause), `LocalPlain`
and the instance's frame fields; their bridge from `stepAddr` to `opAddrOf` is separate.
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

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
function's frame may exceed the guard); it is `MachEv`'s `frameEnter` premise. -/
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
    (mabi : Abi) (prog : Prog) (ret : Nat) (mask : Nat → Nat) (thunkOf : Nat → Option ThunkKind)
    (sym : Callee → String) (envOk : Nat → MachConsts → Prop) (symName : mach.SymRef → String) (xsym : mach.SymRef → Nat) :
    Prop where
  /-- ENC-IN's local layout, at the op addresses, of the ops but the env ops. -/
  layout : ∀ f ops, prog.funcs[f]? = some ops → X86LocalLayout ops code (opAddrOf prog f) (NotEnvAt ops)
  /-- ENC-IN's env ops (third part), under the function's configuration `envOk f`. -/
  envLayout : ∀ f ops, prog.funcs[f]? = some ops →
    X86EnvLayout ops code relocs (opAddrOf prog f) (envOk f) symName xsym
  /-- The instance's constants are the configuration (`div`, `fneg`, `wit.prims`). -/
  envConsts : ∀ f, envOk f (prog.consts f)
  /-- `LocalPlain`: no site, extern or relocation on a local op's bytes (a `LeaSym` has its data
  relocation). -/
  plain : ∀ f ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
    (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
    costs (opAddrOf prog f m.pc) = none →
    X86PlainBody code relocs costs (opAddrOf prog f m.pc) (localEnd (opAddrOf prog f) m.pc)
  /-- A reduction site (`costs` at an op's address, REDS-SITE `reds_site_cost`) is the check
  `AluRI Sub reds, c; Jcc Le l` (E7, L1 `site_debit`): its two instructions are the native
  reduction check from every state at the address, the branch target is a label off the `jle`'s
  bytes. Only an op with bytes: a zero-byte op (a `Label`) shares the next op's address. -/
  redsAt : ∀ f ops k c, prog.funcs[f]? = some ops → opAddrOf prog f (k + 1) ≠ opAddrOf prog f k →
    costs (opAddrOf prog f k) = some c →
    ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
      (∃ j, LabelAt ops l j) ∧
      (∀ j, LabelAt ops l j → ¬ (opAddrOf prog f (k + 1) ≤ opAddrOf prog f j ∧
        opAddrOf prog f j < opAddrOf prog f (k + 1 + 1))) ∧
      opAddrOf prog f k < code.length ∧
      ∀ x : X86St, x.pc = opAddrOf prog f k → ∃ taken t, X86Reduction code x c taken t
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
  /-- A call to a function: `call rel32` to its op 0 (site clause, `field_func`), then the next op. -/
  callAt : ∀ f k g n, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = none →
    g.val < prog.funcs.length → ∃ d,
    X86BytesAt code (opAddrOf prog f k) (call32Bytes d) ∧
    x86Target (opAddrOf prog f k) 5 d = some (opAddrOf prog g.val 0) ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 1) ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + 5
  /-- A tail jump to a function: `jmp rel32` to its op 0. -/
  tailAt : ∀ f k g, prog.opAt f k = some (.TailJmpFunc g) → thunkOf g.val = none →
    g.val < prog.funcs.length → ∃ d,
    X86BytesAt code (opAddrOf prog f k) (jmp32Bytes d) ∧
    x86Target (opAddrOf prog f k) 5 d = some (opAddrOf prog g.val 0) ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 1)
  /-- A function value's x-entry: the stub's argument loads and `jmp rel32` to its op 0 (`funcAt`,
  the instance's entry table; `encode_xentry`). -/
  funcEntry : ∀ a f, prog.funcAt a = some f → XEntryStub code relocs costs mabi prog a.toNat f
  /-- `CallInd r`: `call r64`, then the next op. -/
  callIndAt : ∀ f k r n, prog.opAt f k = some (.CallInd r n) → r.val < 16 ∧ ∃ bs,
    X86BytesAt code (opAddrOf prog f k) bs ∧
    decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩ ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 1) ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + bs.length
  /-- `CallRt s` (E4 `X86RtCallAt`): `call rel32`, its field relocated to the thunk, plain. -/
  rtCallAt : ∀ f k s n, prog.opAt f k = some (.CallRt s n) →
    X86BytesAt code (opAddrOf prog f k) (call32Bytes 0) ∧
    RelocAtX86 relocs (opAddrOf prog f k + 1) (sym (.rt s)) ∧ costs (opAddrOf prog f k) = none ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + 5
  /-- A `CallFunc` to a native thunk (site clause, `field_func` thunk branch). -/
  thunkCallAt : ∀ f k g n kk, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = some kk → ∃ d,
    X86BytesAt code (opAddrOf prog f k) (call32Bytes d) ∧
    RelocAtX86 relocs (opAddrOf prog f k + 1) (sym (.thunk kk)) ∧ costs (opAddrOf prog f k) = none ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + 5
  /-- `beamc_xret` (`encode_xret`): `mov rax, [r15 + X_REGS]; ret`, plain. -/
  xretStub : X86BytesAt code prog.xret.toNat xretLoadBytes ∧
    X86BytesAt code (prog.xret.toNat + 4) retBytes ∧
    X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5) ∧
    mabi.ctxOff (.xReg 0) = 104
  /-- The `ProcessCtx` layout is the real one (`abiReal`): the x-entry stub's shift addresses
  `ctx.x_regs` at `104 + 8 i` and `ctx.x_extra` at `232` (`x86ShiftCfg`, `xentryOutX86_post`). -/
  real : mabi = Sim.F0.AbiWitness.abiReal
  /-- `GrowStack fr` (E4 `X86GrowCallAt`, `x86_grow_stack`): `mov r10, fr` then `call rel32`
  relocated to the grow thunk, the next op after them. -/
  growAt : ∀ f k fr, prog.opAt f k = some (.GrowStack fr) → ∃ (bs : List Std.U8) (d : BitVec 32)
    (v : Std.U64), X86BytesAt code (opAddrOf prog f k) (bs ++ call32Bytes d) ∧ 0 < bs.length ∧
    BlockInX86 bs (effOp (.MovRI 10#u8 v)) ∧ v.bv = BitVec.ofNat 64 fr.val ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + bs.length) ∧
    RelocAtX86 relocs (opAddrOf prog f k + bs.length + 1) (sym .grow) ∧
    costs (opAddrOf prog f k + bs.length) = none ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + bs.length + 5
  /-- `TailJmpInd r`: `jmp r64`. -/
  tailIndAt : ∀ f k r, prog.opAt f k = some (.TailJmpInd r) → r.val < 16 ∧ ∃ bs,
    X86BytesAt code (opAddrOf prog f k) bs ∧
    decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ ∧
    X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 1)

/-- **`FrameEnter` keeps the `ctx` heap-limit word**: its writes lie in `[sp', sp)`, inside the
stack (the edge's room), and the `ctx` word is apart from the stack (`Separated`). -/
theorem frameEnter_heapLimit {ms : State W} {frame : Nat} {saved : List Nat} {m' : MState}
    (sep : Separated Arch.x86 mabi ms) (room : ms.stackLo.toNat + frame ≤ (ms.m.regs 4).toNat)
    (top : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (post : FrameEnterPost Arch.x86 saved frame ms.m m') :
    m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
  obtain ⟨wrap, -, stk⟩ := sep.2.2.1 .heapLimit trivial
  have out : ∀ a, ¬ (a - (ms.m.regs 4 - BitVec.ofNat 64 frame)).toNat < frame →
      m'.mem a = ms.m.mem a := post.2.2.2.2.1
  have tl := ms.stackTop.isLt
  have hfr : frame < 2 ^ 64 := by omega
  have hv : (BitVec.ofNat 64 frame).toNat = frame := Nat.mod_eq_of_lt hfr
  have hsp : (ms.m.regs 4 - BitVec.ofNat 64 frame).toNat = (ms.m.regs 4).toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; omega), hv]
  apply MachEv.read64_congr
  intro i hi
  apply out
  intro hlt
  rw [BitVec.toNat_sub, hsp, byte_toNat _ i hi wrap] at hlt
  generalize (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)).toNat = A at hlt wrap stk
  generalize (ms.m.regs 4).toNat = S at hlt room top
  generalize ms.stackLo.toNat = L at room stk
  generalize ms.stackTop.toNat = T at top stk tl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at hlt wrap tl hfr
  rcases stk with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega
  · rw [show 18446744073709551616 - (S - frame) + (A + i) = (A + i - (S - frame)) + 18446744073709551616
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hlt
    omega

/-- **`PreHere` at the call op itself**: a runtime call op is no `Label`, so the op ahead is it. -/
theorem preHere_at_call {arch : Arch} {mabi' : Abi} {tbl : AbiTable W} {s : State W} {c : Callee}
    (ph : PreHere arch mabi' prog tbl s) (running : s.outcome = .running)
    (hcc : tbl.calleeAt prog s.func s.m.pc = some c) : (tbl.row c).sem.pre arch mabi' prog s := by
  rcases calleeAt_cases hcc with ⟨_, _, hop, -⟩ | ⟨_, hop, -⟩ | ⟨_, _, _, hop, -, -⟩ <;>
  · obtain ⟨ops, hf, hop', -⟩ := Prog.opAt_lt hop
    have hn := nextNonLabel_of_not_label hop' (fun l h => by cases h)
    exact ph running ops hf c (by rw [hn]; exact hcc)

open BeamcProofs.Sim.MachEv in
/-- **A restart's landing is a block start** (x86-64): the runtime lands at the restarted
function's x-entry (`X86RtRestartAt`); the stub runs within its bytes (`xentry_within`) to op 0
related to `s'` (`s'` is the stub's post-state), with `RowSat`'s restart stack facts (`restart`). -/
theorem restartBlockX86 {mask : Nat → Nat} {thunkOf : Nat → Option ThunkKind} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (F : X86OpFacts code relocs costs mabi prog ret mask thunkOf sym envOk symName xsym)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (entry0 : ∀ f, dep f 0 = false) (allStart : ∀ f k, start f k = true)
    (ms : State W) (c : Callee) :
    ∀ tr s' (v : EventState X86St W),
      RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.x86 mabi s' → X86RtRestartAt mabi prog s' v.cpu →
      X86Block code relocs costs mabi prog ret dep start v s' [] := by
  intro tr s' v rs hR hvw pending' sep ⟨a, m₀, hfa, vpc, regs0, ctx0, hs'⟩
  obtain ⟨top', al'⟩ := restart ms c tr s' rs hR
  obtain ⟨hres, hout, -, -, henv, -⟩ := rs
  rw [hR] at hres
  obtain ⟨hpc0, hframes, hent, -, -⟩ := hres
  obtain ⟨y, hi, ypc, yrel, zone, run⟩ := xentry_within (x₁ := v.cpu)
    (by rw [vpc]; exact F.funcEntry a s'.func hfa) regs0 ctx0
    (xWords := fun i => m₀.mem.read64 (s'.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))))
    (fun i _ => rfl)
  rw [← hs'] at yrel
  have hd0 : dep s'.func s'.m.pc = false := by rw [hpc0]; exact entry0 _
  have top'' := top'
  obtain ⟨b, lo, hi', -, -, hsp0⟩ := top'
  rw [hframes, hd0] at hsp0
  simp only [Bool.false_eq_true, ↓reduceIte, actSp] at hsp0
  have ctx' : s'.m.regs 15 = s'.proc.ctxAddr := by
    rw [hs', xentryOutX86_regs (by simp [Arch.x86]) (by decide) (by decide)]
    exact ctx0
  refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hout, pending', top'',
    ⟨henv, (fun h => by rw [hd0] at h; cases h), al'⟩, allStart _ _, hvw, hi, y, zone, run,
    ⟨⟨by rw [ypc, hpc0], yrel⟩, ctx', ?_, ?_, sep⟩⟩))⟩
  · show s'.stackLo.toNat ≤ (s'.m.regs 4).toNat
    rw [hsp0]; omega
  · show (s'.m.regs 4).toNat ≤ s'.stackTop.toNat
    rw [hsp0]; omega

/-- A local step is not at a frame op. -/
theorem machStep_not_frame {ops : List mach.MachOp} {m m' : MState} (st : MachStep ops m m')
    (fr : Std.U32) : ops[m.pc]? ≠ some (.FrameEnter fr) ∧ ops[m.pc]? ≠ some (.FrameExit fr) := by
  constructor <;> intro h <;> cases st <;> simp_all

/-- A local step is at no indirect call or jump. -/
theorem machStep_not_indirect {ops : List mach.MachOp} {m m' : MState} (st : MachStep ops m m') :
    (∀ r n, ops[m.pc]? ≠ some (.CallInd r n)) ∧ ∀ r, ops[m.pc]? ≠ some (.TailJmpInd r) := by
  constructor
  · intro r n h; cases st <;> simp_all
  · intro r h; cases st <;> simp_all

/-- **The dispatch** (`other` of `runningPlan_of`), under the first hop's own guard (`GuardHop`): every
indirect call has its plan, so only a dense jump-table dispatch is ruled out. The full `Guard` is
rebuilt from the op (`GuardHop.toGuard`) where a plan or `THUNK-RETURN` is stated with it. -/
theorem x86Other {inv : State W → Prop} {mask : Nat → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (hreds : reds = x86RedsBackend code)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86Cut prog) (allStart : ∀ f k, start f k = true)
    {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    {rows : Nat → Option (Nat × List FLoc)}
    (hthunk : ThunkReturnX86 code relocs dataAddr abi runtime reds costs mabi prog tbl sym x86Scratch rows)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      HeapRegOk mabi prog ms → prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (hinv : inv ms) (guard : GuardHop Arch.x86 mabi prog tbl ms)
    (hb : HeapRegOk mabi prog ms)
    (ch : ChainHere Arch.x86 prog tbl rows ms) (ph : PreHere Arch.x86 mabi prog tbl ms)
    (inm : InMem mabi prog ms) (limit : LimitOk mabi ms)
    (nl : ∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  by_cases hc : tbl.calleeAt prog ms.func ms.m.pc = none
  case neg =>
    obtain ⟨c, hcc⟩ := Option.ne_none_iff_exists'.mp hc
    have csok := guard.1 c hcc
    have chainAt : (tbl.row c).collects = true →
        GcChain Arch.x86 prog rows ms.m.pc ms ∧ RootsInStack Arch.x86 prog ms ∧
          CurRootsInStack Arch.x86 prog ms.m.pc ms := by
      intro hcol
      rcases calleeAt_cases hcc with ⟨s, n, hop, -⟩ | ⟨fr, hop, -⟩ | ⟨g, n, k, hop, -, -⟩ <;>
      · obtain ⟨ops, hf, hop', -⟩ := Prog.opAt_lt hop
        have hn := nextNonLabel_of_not_label hop' (fun l h => by cases h)
        have := ch running ops hf c (by rw [hn]; exact hcc) hcol
        rwa [hn] at this
    obtain ⟨x, world⟩ := t
    simp only at hw rel
    subst hw
    rcases calleeAt_cases hcc with ⟨s, n, hop, rfl⟩ | ⟨fr, hop, rfl⟩ | ⟨g, n, k, hop, hk, rfl⟩
    · obtain ⟨hb, hr, noSite, next⟩ := F.rtCallAt _ _ _ _ hop
      rw [← rel.match_.1] at hb hr noSite next
      obtain ⟨u, run, upc, enter⟩ := directCall_lane (dataAddr := dataAddr) quiet pcOf rel hb hr noSite next
        (fun fr h => by rw [hop] at h; cases h)
      exact rtSite_plan hthunk running pending rel top facts allStart hcc csok
        (preHere_at_call ph running hcc) (guard.toGuard hop (by simp) (by simp)) inm limit
        chainAt run hr upc enter
        (D.next _ _ _ hop (by unfold DepthKeeping; simp)) D.entry
        (restartBlockX86 F restart D.entry allStart ms _)
    · obtain ⟨bs, d, v, hb, hne, hmov, hv, zone, hr0, noSite, next⟩ := F.growAt _ _ _ hop
      rw [← rel.match_.1] at hb zone hr0 noSite next
      obtain ⟨n, u, off, run, hr, upc, enter⟩ := growLane_x86 (reds := reds) (abi := abi) quiet pcOf
        hop rel hb hne hmov hv zone hr0 noSite next
      exact rtSite_plan hthunk running pending rel top facts allStart hcc csok
        (preHere_at_call ph running hcc) (guard.toGuard hop (by simp) (by simp)) inm limit
        chainAt run hr upc enter
        (D.next _ _ _ hop (by unfold DepthKeeping; simp)) D.entry
        (restartBlockX86 F restart D.entry allStart ms _)
    · obtain ⟨d, hb, hr, noSite, next⟩ := F.thunkCallAt _ _ _ _ _ hop hk
      rw [← rel.match_.1] at hb hr noSite next
      obtain ⟨u, run, upc, enter⟩ := directCall_lane (dataAddr := dataAddr) quiet pcOf rel hb hr noSite next
        (fun fr h => by rw [hop] at h; cases h)
      exact rtSite_plan hthunk running pending rel top facts allStart hcc csok
        (preHere_at_call ph running hcc) (guard.toGuard hop (by simp) (by simp)) inm limit
        chainAt run hr upc enter
        (D.next _ _ _ hop (by unfold DepthKeeping; simp)) D.entry
        (restartBlockX86 F restart D.entry allStart ms _)
  obtain ⟨tr, ms', edge⟩ := guard.2.2.2.1 running hc runtime
  have opAt : ∀ {ops : List mach.MachOp} {op}, prog.funcs[ms.func]? = some ops →
      ops[ms.m.pc]? = some op → prog.opAt ms.func ms.m.pc = some op := by
    intro ops op fn h; simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact h
  cases edge with
  | localOp _ fn mstep _ =>
    obtain ⟨op, hop⟩ := mstep.op_at
    have nl' : ∀ l, op ≠ .Label l := fun l h => nl l (opAt fn (h ▸ hop))
    by_cases lea : ∃ d sym, op = .LeaSym d sym
    · obtain ⟨d, sym, rfl⟩ := lea
      exact leaSym t ms d sym running pending hw rel top facts
        (guard.toGuard (opAt fn hop) (by simp) (by simp)) hb (opAt fn hop)
    have notLea : ∀ d sym, op ≠ .LeaSym d sym := fun d sym h => lea ⟨d, sym, h⟩
    by_cases site : ∃ c, costs (opAddrOf prog ms.func ms.m.pc) = some c
    · -- a reduction site: the check `sub r14, c; jle` is one group (`reds_plan`)
      obtain ⟨c, hc⟩ := site
      have hnf : ∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0 := by
        rintro fr (rfl | rfl)
        · exact absurd hop (machStep_not_frame mstep fr).1
        · exact absurd hop (machStep_not_frame mstep fr).2
      have bytes := F.movesEnc _ _ _ _ fn hop nl' hnf
      obtain ⟨imm, l, hop₁, hop₂, label, away, inText, check⟩ := F.redsAt _ _ _ _ fn bytes hc
      obtain ⟨x, world⟩ := t
      simp only at hw rel
      obtain ⟨taken, t', hchk⟩ := check x rel.match_.1
      subst hreds
      have hpc := rel.match_.1
      exact reds_plan (start := start) quiet running pending hw rel fn (F.layout _ _ fn)
        (by unfold NotEnvAt; rw [hop₁]; simp [EnvEffectOp])
        (by unfold NotEnvAt; rw [hop₂]; simp [EnvEffectOp])
        hop₁ hop₂ label away (by rw [hpc]; exact inText) (by rw [hpc]; exact hc) hchk top
        (fun p hp => by
          have e₁ := D.next _ _ _ (opAt fn hop₁) (by unfold DepthKeeping; simp)
          rcases hp with rfl | ⟨j, hj, rfl⟩
          · have o₂ : prog.opAt ms.func (ms.m.pc + 1) = some (.Jcc .Le l) := by
              simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact hop₂
            have e₂ := D.next _ _ _ o₂ (by unfold DepthKeeping; simp)
            rw [e₂, e₁]
          · rw [D.jcc _ _ _ _ _ _ fn hop₂ hj, e₁])
        (fun p _ => allStart _ _) facts
    have nosite : costs (opAddrOf prog ms.func ms.m.pc) = none := by
      cases h : costs (opAddrOf prog ms.func ms.m.pc) with
      | none => rfl
      | some c => exact absurd ⟨c, h⟩ site
    have zone := F.plain _ _ _ _ fn mstep (fun l h => nl l (opAt fn h))
      (fun d sym h => notLea d sym (Option.some.inj (hop.symm.trans h))) nosite
    have moves := moves_of F.movesEnc F.movesJump fn mstep (fun l h => nl l (opAt fn h))
    have full : Guard Arch.x86 mabi prog tbl ms := guard.toGuard (opAt fn hop)
      (fun r n h => (machStep_not_indirect mstep).1 r n (by rw [hop, h]))
      (fun r h => (machStep_not_indirect mstep).2 r (by rw [hop, h]))
    by_cases env : EnvEffectOp op
    · exact envOp_plan quiet pcOf running pending hw rel top facts full fn (F.envLayout _ _ fn)
        (F.envConsts _) P hb allStart hop env notLea nl' mstep (D.step fn mstep) zone moves
    · exact localOp_plan quiet pcOf running pending hw rel top facts full fn
        (F.layout _ _ fn) (by unfold NotEnvAt; rw [hop]; exact env) P hb allStart hop nl' mstep
        (D.step fn mstep) zone moves
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ hop hth inb room _ =>
    obtain ⟨d, hb, tgt, zone, next⟩ := F.callAt _ _ _ _ hop hth inb
    rw [← rel.match_.1] at hb tgt zone next
    exact callFuncGen_plan quiet pcOf running pending hw rel top facts allStart hop hth inb
      (by simpa [Arch.x86] using room) (D.callFunc _ _ _ _ hop)
      (by rw [D.next _ _ _ hop (by unfold DepthKeeping; simp)]; exact D.callFunc _ _ _ _ hop)
      (D.entry _) hb tgt zone next
  | callInd _ hop hfun inb room _ hx =>
    obtain ⟨hr16, bs, hb, hd, zone, next⟩ := F.callIndAt _ _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact callIndGen_plan quiet pcOf running pending hw rel top facts allStart hop hr16 hfun inb
      (by simpa [Arch.x86] using room) (D.callInd _ _ _ _ hop)
      (by rw [D.next _ _ _ hop (by unfold DepthKeeping; simp)]; exact D.callInd _ _ _ _ hop)
      (D.entry _) hb hd zone next (F.funcEntry _ _ hfun) F.real inm.2.2 hx.1
  | tailFunc _ hop hth inb _ =>
    obtain ⟨d, hb, tgt, zone⟩ := F.tailAt _ _ _ hop hth inb
    rw [← rel.match_.1] at hb tgt zone
    exact tailFuncGen_plan quiet pcOf running pending hw rel top facts allStart hop hth inb
      (D.tailFunc _ _ _ hop) (D.entry _) hb tgt zone
  | tailInd _ hop hfun inb _ hx =>
    obtain ⟨hr16, bs, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    rw [← rel.match_.1] at hb zone
    exact tailIndGen_plan quiet pcOf running pending hw rel top hop hr16 hfun inb (F.funcEntry _ _ hfun)
      F.real inm.2.2 hx.1 (D.tailInd _ _ _ hop) (D.entry _) (allStart _ _) facts
      hb hd zone
  | xretTop _ hop hx frames ra =>
    obtain ⟨hr16, bs, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    obtain ⟨xload, xret, xzone, xoff⟩ := F.xretStub
    have flat := D.tailInd _ _ _ hop
    rw [← rel.match_.1] at hb zone
    refine xretTop_plan quiet pcOf running pending hw frames rel top (fun b h => ?_) hop hr16 hx flat
      F.landing hb hd zone xload xret xzone xoff
    rw [flat] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← h]
    simpa [raOf, Arch.x86] using ra
  | ret _ hop hfr hsp hra _ =>
    obtain ⟨hb, notExtern, noReloc, noSite⟩ := F.retAt _ _ hop
    rw [← rel.match_.1] at hb notExtern noReloc noSite
    exact retNested_plan quiet pcOf running pending hw rel top facts allStart hop hfr hsp hra hb
      notExtern noReloc noSite
  | xret _ hop hx hfr hsp hra _ =>
    obtain ⟨hr16, bs, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    obtain ⟨xload, xret, xzone, xoff⟩ := F.xretStub
    rw [← rel.match_.1] at hb zone
    exact xretNested_plan quiet pcOf running pending hw rel top facts allStart hop hr16 hx hfr hsp hra
      hb hd zone xload xret xzone xoff
  | callXret _ hop hx hnone room _ _ =>
    obtain ⟨hr16, bs, hb, hd, zone, next⟩ := F.callIndAt _ _ _ _ hop
    obtain ⟨xload, xret, xzone, xoff⟩ := F.xretStub
    rw [← rel.match_.1] at hb zone next
    exact callXretGen_plan quiet pcOf running pending hw rel top facts allStart hop hr16 hx hnone
      (by simpa [Arch.x86] using room) (D.next _ _ _ hop (by unfold DepthKeeping; simp)) hb hd zone
      next xload xret xzone xoff (by rw [F.real]; decide)
  | retTop _ hop frames ra =>
    obtain ⟨hb, notExtern, noReloc, noSite⟩ := F.retAt _ _ hop
    rw [← rel.match_.1] at hb notExtern noReloc noSite
    exact retTop_plan quiet pcOf running pending hw rel ra hop frames F.landing hb notExtern noReloc
      noSite
  | frameNop _ hop h0 =>
    rcases hop with hop | hop
    · exact absurd h0 (F.frame _ _ _ (.inl hop)).1
    · exact absurd h0 (F.frame _ _ _ (.inr hop)).1
  | frameEnter _ hop hf0 room post =>
    obtain ⟨-, hf, hN, hsize, h8⟩ := F.frame _ _ _ (.inl hop)
    obtain ⟨hb, zone, next⟩ := F.enter _ _ _ hop
    have ⟨flat, up⟩ := D.enter _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameEnterGen_plan quiet pcOf running pending hw rel top facts hop hf0 hf
      (F.saved _) hN hsize room flat up (allStart _ _) h8 hb (frameEnterBytes_pos hf0) zone next
      (fun m' p => frameEnter_heapLimit rel.sep room rel.stackTop p)
  | frameExit _ hop hf0 post =>
    obtain ⟨-, hf, hN, hsize, h8⟩ := F.frame _ _ _ (.inr hop)
    obtain ⟨hb, zone, next⟩ := F.exit _ _ _ hop
    have ⟨upHere, down⟩ := D.exit _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameExitGen_plan quiet pcOf running pending hw rel top facts hop hf0 hf
      (F.saved _) hN hsize upHere down (allStart _ _) h8 hb (frameExitBytes_pos hf0) zone next
  | trap _ hop =>
    have hb := F.trapAt _ _ hop
    rw [← rel.match_.1] at hb
    exact trap_plan quiet pcOf F.trapNoSite running hop hb
  | jumpTable running hop hd => rw [guard.2.2.2.2 running _ hop] at hd; cases hd

end BeamcProofs.Top
