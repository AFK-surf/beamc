import BeamcProofs.Sim.MachToIsa.X86FirstHop
import BeamcProofs.Sim.MachToIsa.X86CallEmit
import BeamcProofs.Sim.MachEvXEntry
import BeamcProofs.Sim.MachEvXShift
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.LimitKeep

/-!
# The runtime at a thunk entry (`NativeModel.ThunkReturn`, x86-64)

`MarksRuntime` says where the model marks events (nowhere in the text, the return landing, the
fail-stop scope). What the runtime does once compiled code has called into it is this clause
(lead ruling 12-12 10:34, the generalization of `ThunkReturnX86 yieldClass` to every callee of
`AbiTable.row`): from a native state that entered the thunk of a runtime call op `ms1`,

* **enter** (`X86RtEnter`): `call` pushed the address of the op after the call, SP is 8 below the
  call op's, every register but SP and the call site's setup scratch is the call op's;
* **returns** (`X86RtReturn`): every native edge from the entry is a return to compiled code that
  some `RowSat` successor of `ms1` under the callee's row represents (the events agree up to
  runtime events, the world is the successor's, the pc is its op's address, the registers, flags
  and memory are related);
* **never returns from the instance** at the entry, and **terminates**: an edge leaves, the
  process ends (then `MachEv` ends there with the same final), or the instance fail-stops.

It is a trusted model clause (`META-RT`), next to `BootsAtExports` and `InternedAtomsAgree`.

**At a collecting call, only where the frames are the collector's walk** (`GcChain`, R10):
beamrt's collector does not read `MachEv`'s `frames`; it walks memory (`gc.rs` `next_frame`):
from the return address the call pushed, look the row up (`rows`, the object's stack map), skip its
`frame_size` and the slot, read the next return address, until an address without a row. For a
state whose `frames` are not that walk the clause could not hold (B, 12-13). `GcChain` is that walk
by definition, row by row, each frame's roots the row's: the roots the collector moves are
`machRoots`', so beamrt meets the clause as stated. A call whose row does not collect does not walk
the stack and asks for nothing. That a certified run's collecting calls satisfy `GcChain` is the
second hop's (`ChainHere`, G4-try).
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type}

/-- The native entry of the runtime call at `ms1` (x86-64): the return address (the next op's) at
the new SP, 8 below the call op's, the other registers the call op's but the setup's `scratch`. -/
def X86RtEnter (prog : Prog) (scratch : List Nat) (ms1 : State W) (t : X86St) : Prop :=
  t.r 4 = ms1.m.regs 4 - 8 ∧
    t.mem = ms1.m.mem.write64 (ms1.m.regs 4 - 8) (prog.retAddr ms1.func (ms1.m.pc + 1)) ∧
    (∀ r, r < 16 → r ≠ 4 → r ∉ scratch → t.r r = ms1.m.regs r) ∧
    -- `GrowStack frame`: the step's `mov r10, frame` passes the frame (`X86GrowThunk.lower`).
    ∀ fr, prog.opAt ms1.func ms1.m.pc = some (.GrowStack fr) → t.r 10 = BitVec.ofNat 64 fr.val

/-- A restart's landing (lead ruling 12-12 13:30): the runtime re-enters through `call_xentry`, so
the native state stands at the x-entry `a` of the restarted function, with the arguments in
`ctx.x_regs` (and `ctx.x_extra`) and the other registers arbitrary: related to some `m₀` (`ctx` in
`r15`) whose x-entry post-state is `s'`: the whole stub (`encode_xentry`) run from `m₀`, its loads
reading `m₀`'s `ctx.x_regs` and its shift loop moving parameters `6 ≤ i < nparams` down
(`xentryOutX86`). With at most six parameters the stub writes no memory, and this is the earlier
`xentryState` form over `s'`'s own words (`x86RtRestartAt_iff_le`). The stub's loads, shift and
jump are compiled code, run by the engine. -/
def X86RtRestartAt (mabi : Abi) (prog : Prog) (s' : State W) (x : X86St) : Prop :=
  ∃ a m₀, prog.funcAt a = some s'.func ∧ x.pc = a.toNat ∧ RegsRelX86 m₀ x ∧
    m₀.regs 15 = s'.proc.ctxAddr ∧
    s'.m = xentryOutX86
      (fun i => m₀.mem.read64 (s'.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))))
      (prog.nparams s'.func) m₀

/-- **With at most six parameters the restart landing is the `xentryState` form** over `s'`'s own
`ctx.x_regs` words (the stub then only loads registers). -/
theorem x86RtRestartAt_iff_le {mabi : Abi} {prog : Prog} {s' : State W} {x : X86St}
    (hn : prog.nparams s'.func ≤ 6) :
    X86RtRestartAt mabi prog s' x ↔
      ∃ a m₀, prog.funcAt a = some s'.func ∧ x.pc = a.toNat ∧ RegsRelX86 m₀ x ∧
        m₀.regs 15 = s'.proc.ctxAddr ∧
        s'.m = xentryState Arch.x86 (fun i => ctxWord mabi s' (.xReg i)) (prog.nparams s'.func) m₀ := by
  unfold X86RtRestartAt
  simp only [xentryOutX86_le hn]
  constructor
  · rintro ⟨a, m₀, h1, h2, h3, h4, h5⟩
    refine ⟨a, m₀, h1, h2, h3, h4, ?_⟩
    have hmem : s'.m.mem = m₀.mem := by rw [h5]; rfl
    rw [h5]; congr 1; funext i; simp only [ctxWord]; rw [hmem]
  · rintro ⟨a, m₀, h1, h2, h3, h4, h5⟩
    refine ⟨a, m₀, h1, h2, h3, h4, ?_⟩
    have hmem : s'.m.mem = m₀.mem := by rw [h5]; rfl
    rw [h5]; congr 1; funext i; simp only [ctxWord]; rw [hmem]

/-- A return to compiled code from the thunk of `c` entered at `ms1`: a `RowSat` successor of
`ms1` under `c`'s row represents it, at its op (a row resuming at the next op) or at the restarted
function's x-entry (`X86RtRestartAt`). **The per-row exit clause** (ENV-END v4 P1-2, lifts
`NO-EXIT-SIGNAL` on x86-64; probed by A1, #2056): it returns with no exit pending if none was pending
at the call: an exit fetched during the call ends the process inside it (`RowSat`'s clause, with the
beamrt lines there). Quantified over the relocated callees only, which in a certified image are
`Yield`, `Raise`, `CallBifDirect`, `ApplyMfaPacked` and `GrowStack` (CERT-RT-RELOCS); `RecvPeek`,
whose fast path returns with an exit pending, is not one. -/
def X86RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (out : Trace) (v : EventState X86St W) : Prop :=
  ∃ tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseInternalEvents out = eraseInternalEvents tr ∧ v.world = s'.proc.world ∧
    (ms1.proc.pendingExit = none → s'.proc.pendingExit = none) ∧
    match (tbl.row c).resumes with
    | .next | .poll => v.cpu.pc = opAddrOf prog s'.func s'.m.pc ∧ RegsRelX86 s'.m v.cpu
    | .restart => X86RtRestartAt mabi prog s' v.cpu

/-- The registers a runtime call's step sets before its `call` (plain encoding, E4): `r10` (the
frame) for `GrowStack`, none otherwise. -/
def x86Scratch : Callee → List Nat
  | .grow => [10]
  | _ => []

/-- **`THUNK-RETURN` (x86-64)**: the runtime at the entry of every runtime call's thunk (`sym c`,
the symbol of a relocation to it; `scratch c`, its call sites' setup scratch registers). -/
def ThunkReturnX86 (code : List Std.U8) (relocs : List Reloc) (dataAddr : String → Option (BitVec 64)) (abi : EventABI X86St W)
    (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) (scratch : Callee → List Nat)
    (rows : Nat → Option (Nat × List FLoc)) : Prop :=
  ∀ (c : Callee) off, RelocAtX86 relocs off (sym c) →
    ∀ (t : X86St) (ms1 : State W), t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.x86 mabi prog (tbl.row c) c ms1 →
      -- the called row's domain (`THUNK-RETURN-ROWPRE`): beamrt is trusted only inside it
      (tbl.row c).sem.pre Arch.x86 mabi prog ms1 →
      -- the state invariants every call site holds (`IsaMachEvRelX86`'s `MachEv` part, the guard,
      -- the heap the runtime reads in memory): the runtime is trusted only in such states
      Separated Arch.x86 mabi ms1 → ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr →
      -- the stack limit above the guard (THUNK-RETURN-GROW-GUARD): `grow_stack_impl` gives
      -- `RowSem.grow` only from such a state (`exports.rs:952-962`)
      LimitOk mabi ms1 →
      ms1.stackLo.toNat ≤ (ms1.m.regs Arch.x86.spReg).toNat →
      (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat →
      Guard Arch.x86 mabi prog tbl ms1 → InMem mabi prog ms1 →
      -- the boot facts `Init` takes that every call site keeps (`TopFacts`, the dispatch's
      -- `pending`): no exit pending, the function's constants loaded, SP word aligned
      -- (with `pendingExit = none`, the end clause below says the runtime never ends the process
      -- here: `Ends` at a running state is `exited`, which needs a pending exit; sound while no
      -- signal delivers an exit, THUNK-NO-INCALL-EXIT; an admitted row's body that ends the process,
      -- `GrowStack`'s on stack exhaustion, is marked `envEndAt .stackExhausted`, not `exitAt`)
      ms1.proc.pendingExit = none → ms1.m.env = prog.consts ms1.func →
      (ms1.m.regs Arch.x86.spReg).toNat % 8 = 0 →
      ((tbl.row c).collects = true →
        GcChain Arch.x86 prog rows ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1 ∧
          CurRootsInStack Arch.x86 prog ms1.m.pc ms1) →
      X86RtEnter prog (scratch c) ms1 t →
      (∀ out v, X86Edge code relocs dataAddr abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        X86RtReturn mabi prog runtime tbl c ms1 out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.x86 mabi prog tbl ms1 last final ∧
          eraseInternalEvents last = eraseInternalEvents out) ∧
      ((∃ out v, X86Edge code relocs dataAddr abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t ∨
        -- the per-row exit clause: the runtime may end the process inside the call (an exit
        -- fetched there, `EnvEndScope`'s `killed`): no edge, no end
        ∃ e, abi.envEndAt t ms1.proc.world e) ∧
      -- STACK-EXIT, the anti-vacuity direction: a stack exhaustion is marked only at a grow entry, and
      -- there only where the reservation cannot fit the frame (`grow_stack_impl` → `stack_exhausted`)
      (abi.envEndAt t ms1.proc.world .stackExhausted → c = .grow ∧
        ∃ tr, MachEv.StackExit Arch.x86 mabi prog tbl ms1 tr)

variable {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **A runtime call site's block**, given a lane to the thunk entry (`run`, the step's bytes up to
and including its `call`): the entry is the exit; each native edge there is a return
`THUNK-RETURN` allows, the `rtCall` edge to a `RowSat` successor at its block start; an end there
is `MachEv`'s end at the call op. `restart`: the block start after a row that restarts (the SP the
runtime restarts at, C2 / V2), a named parameter until `RowSat`'s restart branch fixes SP. -/
theorem rtSite_plan {sym : Callee → String} {scratch : Callee → List Nat}
    {rows : Nat → Option (Nat × List FLoc)}
    (hthunk : ThunkReturnX86 code relocs dataAddr abi runtime reds costs mabi prog tbl sym scratch rows)
    {ms : State W} {c : Callee} {n off : Nat} {x u : X86St}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (rel : IsaMachEvRelX86 mabi prog ms x) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hc : tbl.calleeAt prog ms.func ms.m.pc = some c)
    (csok : CallSiteOk Arch.x86 mabi prog (tbl.row c) c ms)
    (pre : (tbl.row c).sem.pre Arch.x86 mabi prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms) (inm : InMem mabi prog ms)
    (limit : LimitOk mabi ms)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog rows ms.m.pc ms ∧ RootsInStack Arch.x86 prog ms ∧
        CurRootsInStack Arch.x86 prog ms.m.pc ms)
    (run : QuietN (x86LTSR code relocs dataAddr) abi reds costs n x u)
    (hrel : RelocAtX86 relocs off (sym c)) (atThunk : u.pc = externPc off)
    (enter : X86RtEnter prog (scratch c) ms u)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc) (entry0 : ∀ f, dep f 0 = false)
    (restartBlock : ∀ tr s' (v : EventState X86St W),
      RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.x86 mabi s' → X86RtRestartAt mabi prog s' v.cpu →
      X86Block code relocs costs mabi prog ret dep start v s' []) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n
        ⟨x, ms.proc.world⟩ u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  refine ⟨n, ⟨u, ms.proc.world⟩, lane_of_quiet (runtime := runtime) run _, ?_⟩
  obtain ⟨returns, noReturn, ends, live, -⟩ := hthunk c off hrel u ms atThunk running hc csok pre rel.sep rel.ctx limit rel.stackLo rel.stackTop guard inm
    pending facts.1 facts.2.2 chain enter
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl live⟩
  · obtain ⟨tr, s', rs, erased, hvw, hexit, hret⟩ := returns out v stepped
    have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms tr s' :=
      MachEvStep.rtCall running hc csok rs
    have rs0 := rs
    obtain ⟨hres, hout, htop, hlo, henv, -, -, -, hctxA, hctxR, -, -, -, -, w₁, -, -, -, hsep⟩ :=
      rs
    have pending' : s'.proc.pendingExit = none := hexit pending
    have ctx' : s'.m.regs 15 = s'.proc.ctxAddr := by
      have := hctxR; simp only [Arch.x86] at this; rw [this, hctxA]; exact rel.ctx
    have block : X86Block code relocs costs mabi prog ret dep start v s' [] := by
      cases hR : (tbl.row c).resumes with
      | next =>
        rw [hR] at hres hret
        obtain ⟨hpc', hfunc, hframes, hent, hsp⟩ := hres
        obtain ⟨hpc, regs'⟩ := hret
        have sp' : s'.m.regs 4 = ms.m.regs 4 := hsp
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨hpc, regs'⟩, ctx', ?_, ?_, hsep.1 rel.sep⟩, ?_, ?_,
          allStart _ _, hvw⟩⟩
        · show s'.stackLo.toNat ≤ (s'.m.regs 4).toNat
          rw [sp', hlo]; exact rel.stackLo
        · show (s'.m.regs 4).toNat ≤ s'.stackTop.toNat
          rw [sp', htop]; exact rel.stackTop
        · obtain ⟨b, lo, hi, ch, room, hsp0⟩ := top
          refine ⟨b, by rw [hlo]; exact lo, by rw [htop]; exact hi, by rw [htop, hframes]; exact ch,
            fun h => ?_, ?_⟩
          · rw [hfunc, hpc', depth] at h
            rw [hlo, hfunc, hframes]; exact room h
          · rw [sp', hfunc, hpc', hframes, depth]; exact hsp0
        · obtain ⟨-, hent0, hal⟩ := facts
          refine ⟨henv, fun h => ?_, by show (s'.m.regs 4).toNat % 8 = 0; rw [sp']; exact hal⟩
          rw [hfunc, hpc', depth] at h
          rw [hent]; exact hent0 h
      | poll =>
        rw [hR] at hres hret
        obtain ⟨hpcOr, hfunc, hframes, hent, hsp, -⟩ := hres
        obtain ⟨hpc, regs'⟩ := hret
        have sp' : s'.m.regs 4 = ms.m.regs 4 := hsp
        have hdep : dep s'.func s'.m.pc = dep ms.func ms.m.pc := by
          rcases hpcOr with e | e
          · rw [hfunc, e, depth]
          · rw [hfunc, e]
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨hpc, regs'⟩, ctx', ?_, ?_, hsep.1 rel.sep⟩, ?_, ?_,
          allStart _ _, hvw⟩⟩
        · show s'.stackLo.toNat ≤ (s'.m.regs 4).toNat
          rw [sp', hlo]; exact rel.stackLo
        · show (s'.m.regs 4).toNat ≤ s'.stackTop.toNat
          rw [sp', htop]; exact rel.stackTop
        · obtain ⟨b, lo, hi, ch, room, hsp0⟩ := top
          refine ⟨b, by rw [hlo]; exact lo, by rw [htop]; exact hi, by rw [htop, hframes]; exact ch,
            fun h => ?_, ?_⟩
          · rw [hdep] at h
            rw [hlo, hfunc, hframes]; exact room h
          · rw [sp', hdep, hfunc, hframes]; exact hsp0
        · obtain ⟨-, hent0, hal⟩ := facts
          refine ⟨henv, fun h => ?_, by show (s'.m.regs 4).toNat % 8 = 0; rw [sp']; exact hal⟩
          rw [hdep] at h
          rw [hent]; exact hent0 h
      | restart =>
        rw [hR] at hret
        exact restartBlock tr s' v rs0 hR hvw pending' (hsep.1 rel.sep) hret
    exact ⟨1, tr ++ [], s', [], by omega, RelSeg.cons edge (.nil _), block, by
      simp only [List.nil_append, List.append_nil]; exact erased⟩
  · obtain ⟨last, hE, same⟩ := ends out final ended
    exact ⟨0, [], ms, last, .nil _, BeamcProofs.Top.EndsUpTo.exact hE, by simpa using same⟩

/-- A `call rel32` whose field carries a relocation to `S` steps to the thunk entry, the return
address pushed. -/
theorem x86R_externCall_step {s : X86St} {d : BitVec 32} {S : String}
    (hb : X86BytesAt code s.pc (call32Bytes d)) (hr : RelocAtX86 relocs (s.pc + 1) S) :
    (x86LTSR code relocs dataAddr).step s none (s.call 5 (externPc (s.pc + 1))) := by
  obtain ⟨pre, post, rfl, hpre⟩ := hb
  have h0 : (pre ++ call32Bytes d ++ post)[s.pc]? = some 232#u8 := by
    rw [← hpre]; simp [call32Bytes]
  have hlen : s.pc + 5 ≤ (pre ++ call32Bytes d ++ post).length := by
    simp [call32Bytes, le32]; omega
  exact ⟨rfl, Or.inl ⟨⟨⟨S, hr⟩, hlen, Or.inl h0⟩, X86ExternStep.call h0⟩⟩

/-- A state in the text at a decoded instruction with no prefix and no site is a quiet point. -/
theorem quietPoint_pfx0 (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {s : X86St} {bs : List Std.U8} {i : Inst} (hin : s.pc < code.length)
    (hc : costs s.pc = none) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some i) (hp : i.pfx = 0) :
    QuietPoint (x86LTSR code relocs dataAddr) abi reds costs s := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s hin
  exact ⟨by rw [pcOf]; exact hc, noBif, noGc, noOther, noExit, noReturn,
    x86LTSR_det_at hb hd (by rintro ⟨d, r, rfl, -⟩; exact absurd hp (by simp))⟩

/-- **The lane of a direct runtime call** (`CallRt`, a thunk `CallFunc`: one `call rel32` with a
relocation to the thunk): one quiet step to the thunk entry, entered as `X86RtEnter` with no
scratch. -/
theorem directCall_lane (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ms : State W} {x : X86St} {d : BitVec 32} {S : String}
    (rel : IsaMachEvRelX86 mabi prog ms x)
    (hb : X86BytesAt code x.pc (call32Bytes d)) (hr : RelocAtX86 relocs (x.pc + 1) S)
    (noSite : costs x.pc = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = x.pc + 5)
    (notGrow : ∀ fr, prog.opAt ms.func ms.m.pc ≠ some (.GrowStack fr)) :
    ∃ u, QuietN (x86LTSR code relocs dataAddr) abi reds costs 1 x u ∧ u.pc = externPc (x.pc + 1) ∧
      X86RtEnter prog [] ms u := by
  have regs := rel.match_.2
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have qp := quietPoint_pfx0 (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf
    (by have := hb.lt_length; simp [call32Bytes] at this ⊢; omega) noSite hb (decode_call32 d) rfl
  refine ⟨_, .succ qp (x86R_externCall_step hb hr) (.zero _), rfl, ?_, ?_, fun r h16 h4 _ => ?_,
    fun fr h => absurd h (notGrow fr)⟩
  · simp [X86St.call, X86St.write, x4]
  · have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + 5) := by
      rw [← next]; simp [opAddrOf]
    simp [X86St.call, X86St.write, x4, ra, regs.mem]
  · simp [X86St.call, X86St.write, Function.update_of_ne h4, regs.regs r h16]

/-- The op at a runtime call site. -/
theorem calleeAt_cases {tbl : AbiTable W} {f pc : Nat} {c : Callee}
    (h : tbl.calleeAt prog f pc = some c) :
    (∃ s n, prog.opAt f pc = some (.CallRt s n) ∧ c = .rt s) ∨
    (∃ fr, prog.opAt f pc = some (.GrowStack fr) ∧ c = .grow) ∨
    (∃ g n k, prog.opAt f pc = some (.CallFunc g n) ∧ tbl.thunkOf g.val = some k ∧ c = .thunk k) := by
  unfold AbiTable.calleeAt at h
  split at h
  · cases h; exact .inl ⟨_, _, by assumption, rfl⟩
  · cases h; exact .inr (.inl ⟨_, by assumption, rfl⟩)
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr (.inr ⟨_, _, k, by assumption, hk, rfl⟩)
  · cases h

end BeamcProofs.Top
