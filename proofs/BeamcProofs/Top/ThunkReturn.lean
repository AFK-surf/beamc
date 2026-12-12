import BeamcProofs.Sim.MachToIsa.X86FirstHop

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
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- The native entry of the runtime call at `ms1` (x86-64): the return address (the next op's) at
the new SP, 8 below the call op's, the other registers the call op's but the setup's `scratch`. -/
def X86RtEnter (prog : Prog) (scratch : List Nat) (ms1 : State W) (t : X86St) : Prop :=
  t.r 4 = ms1.m.regs 4 - 8 ∧
    t.mem = ms1.m.mem.write64 (ms1.m.regs 4 - 8) (prog.retAddr ms1.func (ms1.m.pc + 1)) ∧
    (∀ r, r < 16 → r ≠ 4 → r ∉ scratch → t.r r = ms1.m.regs r) ∧
    -- `GrowStack frame`: the step's `mov r10, frame` passes the frame (`X86GrowThunk.lower`).
    ∀ fr, prog.opAt ms1.func ms1.m.pc = some (.GrowStack fr) → t.r 10 = BitVec.ofNat 64 fr.val

/-- A return to compiled code from the thunk of `c` entered at `ms1`: a `RowSat` successor of
`ms1` under `c`'s row represents it. -/
def X86RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (out : Trace) (v : EventState X86St W) : Prop :=
  ∃ tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseRuntimeEvents out = eraseRuntimeEvents tr ∧ v.world = s'.proc.world ∧
    v.cpu.pc = opAddrOf prog s'.func s'.m.pc ∧ RegsRelX86 s'.m v.cpu

/-- **`THUNK-RETURN` (x86-64)**: the runtime at the entry of every runtime call's thunk (`sym c`,
the symbol of a relocation to it; `scratch c`, its call sites' setup scratch registers). -/
def ThunkReturnX86 (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
    (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) (scratch : Callee → List Nat) :
    Prop :=
  ∀ (c : Callee) off, RelocAtX86 relocs off (sym c) →
    ∀ (t : X86St) (ms1 : State W), t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.x86 mabi prog (tbl.row c) c ms1 → X86RtEnter prog (scratch c) ms1 t →
      (∀ out v, X86Edge code relocs abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        X86RtReturn mabi prog runtime tbl c ms1 out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.x86 mabi prog tbl ms1 last final ∧
          eraseRuntimeEvents last = eraseRuntimeEvents out) ∧
      ((∃ out v, X86Edge code relocs abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t)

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
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym scratch)
    {ms : State W} {c : Callee} {n off : Nat} {x u : X86St}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (rel : IsaMachEvRelX86 mabi prog ms x) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hc : tbl.calleeAt prog ms.func ms.m.pc = some c)
    (csok : CallSiteOk Arch.x86 mabi prog (tbl.row c) c ms)
    (run : QuietN (x86LTSR code relocs) abi reds costs n x u)
    (hrel : RelocAtX86 relocs off (sym c)) (atThunk : u.pc = externPc off)
    (enter : X86RtEnter prog (scratch c) ms u)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc) (entry0 : ∀ f, dep f 0 = false)
    (restart : ∀ tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n
        ⟨x, ms.proc.world⟩ u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  refine ⟨n, ⟨u, ms.proc.world⟩, lane_of_quiet (runtime := runtime) run _, ?_⟩
  obtain ⟨returns, noReturn, ends, live⟩ := hthunk c off hrel u ms atThunk running hc csok enter
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl live⟩
  · obtain ⟨tr, s', rs, erased, hvw, hpc, regs'⟩ := returns out v stepped
    have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms tr s' :=
      MachEvStep.rtCall running hc csok rs
    have rs0 := rs
    obtain ⟨hres, hout, htop, hlo, henv, -, -, -, hctxA, hctxR, -, -, -, -, w₁, -, hsig, -, hsep⟩ :=
      rs
    have pending' : s'.proc.pendingExit = none := by
      split at hsig
      · obtain ⟨msgs, e, hs, -, -, hpe⟩ := hsig
        rw [hpe, pending, noExit _ _ _ _ hs]; rfl
      · rw [hsig.2.2, pending]
    have ctx' : s'.m.regs 15 = s'.proc.ctxAddr := by
      have := hctxR; simp only [Arch.x86] at this; rw [this, hctxA]; exact rel.ctx
    have block : X86Block code mabi prog ret dep start v s' [] := by
      cases hR : (tbl.row c).resumes with
      | next =>
        rw [hR] at hres
        obtain ⟨hpc', hfunc, hframes, hent, hsp⟩ := hres
        have sp' : s'.m.regs 4 = ms.m.regs 4 := hsp
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨hpc, regs'⟩, ctx', ?_, ?_, hsep rel.sep⟩, ?_, ?_,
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
      | restart =>
        obtain ⟨top', al'⟩ := restart tr s' rs0 hR
        rw [hR] at hres
        obtain ⟨hpc0, hframes, hent, -, -⟩ := hres
        have hd0 : dep s'.func s'.m.pc = false := by rw [hpc0]; exact entry0 _
        have top'' := top'
        obtain ⟨b, lo, hi, -, -, hsp0⟩ := top'
        rw [hframes, hd0] at hsp0
        simp only [Bool.false_eq_true, ↓reduceIte, actSp] at hsp0
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨hpc, regs'⟩, ctx', ?_, ?_, hsep rel.sep⟩, top'', ?_,
          allStart _ _, hvw⟩⟩
        · show s'.stackLo.toNat ≤ (s'.m.regs 4).toNat
          rw [hsp0]; omega
        · show (s'.m.regs 4).toNat ≤ s'.stackTop.toNat
          rw [hsp0]; omega
        · refine ⟨henv, fun h => ?_, al'⟩
          rw [hd0] at h; cases h
    exact ⟨1, tr ++ [], s', [], by omega, RelSeg.cons edge (.nil _), block, by
      simp only [List.nil_append, List.append_nil]; exact erased⟩
  · obtain ⟨last, hE, same⟩ := ends out final ended
    exact ⟨0, [], ms, last, .nil _, BeamcProofs.Top.EndsUpTo.exact hE, by simpa using same⟩

end BeamcProofs.Top
