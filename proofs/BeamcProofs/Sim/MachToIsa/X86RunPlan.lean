/-
**The running blocks of the first hop on x86-64 (B4)**: `RunningPlan` from the op at the pc.

* `runningPlan_of`: labels have no bytes, so a running state at a `Label` is merged into the next
  op's block (`plan_prefix`, by recursion on the ops left); every other op supplies its own plan.
* `trap_plan`: `Trap` at a `ud2`: the fault edge into the fault block (no native step).
* `retTop_plan`: `Ret` of the entry activation (`frames = []`, depth flat): `TopRet` puts the boot
  return address at SP, the `retTop` edge, the return landing.
-/
import BeamcProofs.Sim.MachToIsa.X86FirstHop

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- An op of a function lies inside it. -/
theorem Prog.opAt_lt {f pc : Nat} {op : mach.MachOp} (h : prog.opAt f pc = some op) :
    ∃ ops, prog.funcs[f]? = some ops ∧ ops[pc]? = some op ∧ pc < ops.length := by
  unfold Prog.opAt at h
  cases hf : prog.funcs[f]? with
  | none => rw [hf] at h; cases h
  | some ops =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨ops, rfl, h, (List.getElem?_eq_some_iff.mp h).1⟩

/-- **`Trap`**: the fault edge leads to the fault block at the same `ud2`. -/
theorem trap_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap) (ud2 : X86BytesAt code t.cpu.pc [15#u8, 11#u8]) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u :=
  ⟨0, t, .zero t, BlockExit.prefix
    (RelSeg.cons (MachEvStep.trap (arch := Arch.x86) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hop) (.nil _)) rfl
    (fault_exit (ms := { ms with outcome := .fault }) quiet pcOf trapNoSite ud2)⟩

/-- **`Ret` of the entry activation**: where the depth table says the frame is down, SP is the
boot SP, whose word is `entryRet` (`TopRet`). -/
theorem retTop_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet dep prog ms) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (frames : ms.frames = []) (landing : prog.entryRet.toNat = ret)
    (flat : dep ms.func ms.m.pc = false)
    (hb : X86BytesAt code t.cpu.pc retBytes) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
  obtain ⟨b, hb', -, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  exact ⟨0, t, .zero t, retTop_exit quiet pcOf running pending rel hop frames landing
    (by show ms.m.mem.read64 (ms.m.regs 4) = _; rw [hsp]; exact hb') hb notExtern noReloc noSite⟩

/-- **The running blocks from the ops**: labels are merged into the next op's block; every other
op gives its plan (`other`). -/
theorem runningPlan_of
    (labelAddr : ∀ f pc l, prog.opAt f pc = some (.Label l) →
      opAddrOf prog f (pc + 1) = opAddrOf prog f pc)
    (labelDep : ∀ f pc l, prog.opAt f pc = some (.Label l) → dep f (pc + 1) = dep f pc)
    (labelCall : ∀ f pc l, prog.opAt f pc = some (.Label l) → tbl.calleeAt prog f (pc + 1) = none)
    (other : ∀ {t : EventState X86St W} {ms : State W}, ms.outcome = .running →
      ms.proc.pendingExit = none → ms.frames = [] → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      (∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep := by
  intro t ms running pending frames rel top guard
  suffices main : ∀ N (ms : State W), ((prog.funcs[ms.func]?).map List.length).getD 0 ≤ ms.m.pc + N →
      ms.outcome = .running → ms.proc.pendingExit = none → ms.frames = [] →
      IsaMachEvRelX86 mabi prog ms t.cpu → TopRet dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u from
    main _ ms (Nat.le_add_left _ _) running pending frames rel top guard
  intro N
  induction N with
  | zero =>
    intro ms bound running pending frames rel top guard
    refine other running pending frames rel top guard fun l hl => ?_
    obtain ⟨ops, hf, -, lt⟩ := Prog.opAt_lt hl
    rw [hf] at bound
    simp only [Option.map_some, Option.getD_some] at bound
    omega
  | succ N ih =>
    intro ms bound running pending frames rel top guard
    by_cases isLabel : ∃ l, prog.opAt ms.func ms.m.pc = some (.Label l)
    · obtain ⟨l, hl⟩ := isLabel
      obtain ⟨ops, hf, hop, -⟩ := Prog.opAt_lt hl
      have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := ms.m.adv } :=
        MachEvStep.localOp running hf (MachStep.label hop)
      have rel' : IsaMachEvRelX86 mabi prog { ms with m := ms.m.adv } t.cpu :=
        rel.keep frames ⟨by rw [rel.match_.1]; exact (labelAddr _ _ _ hl).symm, rel.match_.2⟩
          (fun _ _ => rfl) rfl
      have top' : TopRet dep prog { ms with m := ms.m.adv } :=
        top.keep rfl rfl (labelDep _ _ _ hl)
      have guard' : Guard Arch.x86 mabi prog tbl { ms with m := ms.m.adv } := by
        intro c hc
        have none := labelCall _ _ _ hl
        simp only [MState.adv] at hc
        rw [none] at hc; cases hc
      exact plan_prefix edge (ih { ms with m := ms.m.adv }
        (by simp only [MState.adv]; omega) running pending frames rel' top' guard')
    · exact other running pending frames rel top guard fun l hl => isLabel ⟨l, hl⟩

end BeamcProofs.Sim
