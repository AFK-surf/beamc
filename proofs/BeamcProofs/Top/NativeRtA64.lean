import BeamcProofs.Top.ThunkReturnA64

/-!
# A runtime call's site on AArch64

`CallRt` (lowered to a `CallFunc` of the thunk's id, `aarch64.rs:1400`) is one `bl` relocated to
the thunk symbol: one quiet external step to the thunk entry in the state `A64RtEnter` describes
(`a64_rtCall_enter`); the returns `THUNK-RETURN-A64` allows are block starts (`rtSite_planA64`): the
next op's, or a restart's x-entry (`restartBlockA64`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {reds : RedsBackend A64St} {costs : Nat → Option Nat}
  {runtime : Runtime W} {mabi : Abi} {prog : Prog} {tbl : AbiTable W} {ret : Nat}
  {dep : Nat → Nat → Bool} {start : Nat → Nat → Bool}

/-- **The `bl` to a thunk** (AArch64): one quiet external step from a state related to the call op
to the thunk entry (`externPc` of the `bl`), in the state `A64RtEnter` describes. -/
theorem a64_rtCall_enter (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ms : State W} {x : A64St} {w : BitVec 32}
    (regs : RegsRel ms.m x) (hc : CodeAt code x.pc [w]) (ext : A64ExternAt code relocs x.pc)
    (bl31 : w.getLsbD 31 = true) (noSite : costs x.pc = none) :
    ∃ u, QuietN (a64LTSR code relocs) abi reds costs 1 x u ∧ u.pc = externPc x.pc ∧
      A64RtEnter ms (x.pc + 4) u := by
  have hf := codeAt_head hc
  let u : A64St := { x with pc := externPc x.pc, x := Function.update x.x 30 (BitVec.ofNat 64 (x.pc + 4)) }
  have step : (a64LTSR code relocs).step x none u := ⟨rfl, Or.inl ⟨ext, A64ExternStep.bl hf bl31⟩⟩
  have here : QuietPoint (a64LTSR code relocs) abi reds costs x := by
    obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x hc.lt_length
    refine ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, ?_⟩
    rintro e₁ e₂ u₁ u₂ ⟨-, ⟨-, h₁⟩ | ⟨ne, -⟩⟩ ⟨-, ⟨-, h₂⟩ | ⟨ne', -⟩⟩
    · cases h₁ with
      | b hf' h => rw [hf] at hf'; cases hf'; rw [bl31] at h; cases h
      | bl =>
        cases h₂ with
        | b hf' h' => rw [hf] at hf'; cases hf'; rw [bl31] at h'; cases h'
        | bl => rfl
    · exact absurd ext ne'
    · exact absurd ext ne
    · exact absurd ext ne
  refine ⟨u, .succ here step (QuietN.zero (I := a64LTSR code relocs) (abi := abi) (reds := reds)
    (costs := costs) u), rfl, by simp [u], regs.sp, regs.mem, fun r hr h30 => ?_⟩
  show Function.update x.x 30 _ r = _
  rw [Function.update_of_ne h30]; exact regs.tracked r hr

open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents) in
/-- **A runtime call site's block** (AArch64, as `rtSite_plan`): the `bl` to the thunk entry is
the lane, the entry the exit; each native edge there is a return `THUNK-RETURN-A64` allows, the
`rtCall` edge to its `RowSat` successor (at the next op, or at a restart's x-entry:
`restartBlock`); an end there is `MachEv`'s end at the call op. -/
theorem rtSite_planA64 {sym : Callee → String}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    {ms : State W} {c : Callee} {x : A64St} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (rel : A64Rel mabi prog ms x) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (hc : tbl.calleeAt prog ms.func ms.m.pc = some c)
    (csok : CallSiteOk Arch.a64 mabi prog (tbl.row c) c ms)
    (hw : CodeAt code x.pc [w]) (ext : A64ExternAt code relocs x.pc) (bl31 : w.getLsbD 31 = true)
    (hrel : RelocAtA64 relocs x.pc (sym c)) (noSite : costs x.pc = none)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc)
    (restartBlock : ∀ tr s' (v : EventState A64St W),
      RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.a64 mabi s' → A64RtRestartAt mabi prog s' v.cpu →
      A64Block code relocs costs mabi prog ret dep start v s' []) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n
        ⟨x, ms.proc.world⟩ u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨u, run, upc, enter⟩ := a64_rtCall_enter (reds := reds) (abi := abi) quiet pcOf
    rel.match_.2 hw ext bl31 noSite
  refine ⟨1, ⟨u, ms.proc.world⟩, lane_of_quiet (runtime := runtime) run _, ?_⟩
  obtain ⟨returns, noReturn, ends, live⟩ := hthunk c x.pc hrel u ms upc running hc csok rel.sep enter
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl live⟩
  · obtain ⟨tr, s', rs, erased, hvw, hret⟩ := returns out v stepped
    have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms tr s' :=
      MachEvStep.rtCall running hc csok rs
    have rs0 := rs
    obtain ⟨hres, hout, htop, hlo, henv, -, -, -, hctxA, hctxR, -, -, -, -, w₁, -, hsig, -, hsep⟩ :=
      rs
    have pending' : s'.proc.pendingExit = none := by
      split at hsig
      · obtain ⟨msgs, e, hs, -, -, hpe⟩ := hsig
        rw [hpe, pending, noExit _ _ _ _ hs]; rfl
      · rw [hsig.2.2, pending]
    have ctx' : s'.m.regs 28 = s'.proc.ctxAddr := by
      have := hctxR; simp only [Arch.a64] at this; rw [this, hctxA]; exact rel.ctx
    have block : A64Block code relocs costs mabi prog ret dep start v s' [] := by
      cases hR : (tbl.row c).resumes with
      | next =>
        rw [hR] at hres hret
        obtain ⟨hpc', hfunc, hframes, hent, hsp⟩ := hres
        obtain ⟨vpc, regs'⟩ := hret
        have sp' : s'.m.regs 31 = ms.m.regs 31 := hsp
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨vpc, regs'⟩, ctx', ?_, ?_, hsep.1 rel.sep⟩, ?_, ?_,
          allStart _ _, hvw⟩⟩
        · show s'.stackLo.toNat ≤ (s'.m.regs 31).toNat
          rw [sp', hlo]; exact rel.stackLo
        · show (s'.m.regs 31).toNat ≤ s'.stackTop.toNat
          rw [sp', htop]; exact rel.stackTop
        · obtain ⟨b, lo, hi, ch, room, hsp0⟩ := top
          refine ⟨b, by rw [hlo]; exact lo, by rw [htop]; exact hi, by rw [htop, hframes]; exact ch,
            fun h => ?_, ?_⟩
          · rw [hfunc, hpc', depth] at h
            rw [hlo, hfunc, hframes]; exact room h
          · rw [sp', hfunc, hpc', hframes, depth]; exact hsp0
        · obtain ⟨-, hent0, hal⟩ := facts
          refine ⟨henv, fun h => ?_, by show (s'.m.regs 31).toNat % 16 = 0; rw [sp']; exact hal⟩
          rw [hfunc, hpc', depth] at h
          rw [hent]; exact hent0 h
      | poll =>
        rw [hR] at hres hret
        obtain ⟨hpcOr, hfunc, hframes, hent, hsp, -⟩ := hres
        obtain ⟨vpc, regs'⟩ := hret
        have sp' : s'.m.regs 31 = ms.m.regs 31 := hsp
        have hdep : dep s'.func s'.m.pc = dep ms.func ms.m.pc := by
          rcases hpcOr with e | e
          · rw [hfunc, e, depth]
          · rw [hfunc, e]
        refine ⟨rfl, Or.inl ⟨hout, pending', ⟨⟨vpc, regs'⟩, ctx', ?_, ?_, hsep.1 rel.sep⟩, ?_, ?_,
          allStart _ _, hvw⟩⟩
        · show s'.stackLo.toNat ≤ (s'.m.regs 31).toNat
          rw [sp', hlo]; exact rel.stackLo
        · show (s'.m.regs 31).toNat ≤ s'.stackTop.toNat
          rw [sp', htop]; exact rel.stackTop
        · obtain ⟨b, lo, hi, ch, room, hsp0⟩ := top
          refine ⟨b, by rw [hlo]; exact lo, by rw [htop]; exact hi, by rw [htop, hframes]; exact ch,
            fun h => ?_, ?_⟩
          · rw [hdep] at h
            rw [hlo, hfunc, hframes]; exact room h
          · rw [sp', hdep, hfunc, hframes]; exact hsp0
        · obtain ⟨-, hent0, hal⟩ := facts
          refine ⟨henv, fun h => ?_, by show (s'.m.regs 31).toNat % 16 = 0; rw [sp']; exact hal⟩
          rw [hdep] at h
          rw [hent]; exact hent0 h
      | restart =>
        rw [hR] at hret
        exact restartBlock tr s' v rs0 hR hvw pending' (hsep.1 rel.sep) hret
    exact ⟨1, tr ++ [], s', [], by omega, RelSeg.cons edge (.nil _), block, by
      simp only [List.nil_append, List.append_nil]; exact erased⟩
  · obtain ⟨last, hE, same⟩ := ends out final ended
    exact ⟨0, [], ms, last, .nil _, BeamcProofs.Top.EndsUpTo.exact hE, by simpa using same⟩

open BeamcProofs.Sim.MachEv in
/-- **A restart's landing is a block start** (AArch64, as `restartBlockX86`). -/
theorem restartBlockA64
    (entryStub : ∀ a f, prog.funcAt a = some f → XEntryStubA64 code relocs costs mabi prog a.toNat f)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRetA64 mabi dep prog s' ∧ (s'.m.regs 31).toNat % 16 = 0)
    (entry0 : ∀ f, dep f 0 = false) (allStart : ∀ f k, start f k = true)
    (ms : State W) (c : Callee) :
    ∀ tr s' (v : EventState A64St W),
      RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.a64 mabi s' → A64RtRestartAt mabi prog s' v.cpu →
      A64Block code relocs costs mabi prog ret dep start v s' [] := by
  intro tr s' v rs hR hvw pending' sep ⟨a, m₀, hfa, vpc, regs0, ctx0, hs'⟩
  obtain ⟨top', al'⟩ := restart ms c tr s' rs hR
  obtain ⟨hres, hout, -, -, henv, -⟩ := rs
  rw [hR] at hres
  obtain ⟨hpc0, hframes, hent, -, -⟩ := hres
  have hmem : s'.m.mem = m₀.mem := by rw [hs']; rfl
  obtain ⟨y, hi, ypc, yrel, zone, run⟩ := xentry_withinA64 (x₁ := v.cpu)
    (by rw [vpc]; exact entryStub a s'.func hfa) regs0 ctx0
    (xWords := fun i => ctxWord mabi s' (.xReg i)) (fun i _ => by simp only [ctxWord]; rw [hmem])
  rw [← hs'] at yrel
  have hd0 : dep s'.func s'.m.pc = false := by rw [hpc0]; exact entry0 _
  have top'' := top'
  obtain ⟨b, lo, hi', -, -, hsp0⟩ := top'
  rw [hframes, hd0] at hsp0
  simp only [Bool.false_eq_true, ↓reduceIte, actSpA64] at hsp0
  have ctx' : s'.m.regs 28 = s'.proc.ctxAddr := by
    rw [hs', xentryState_keep (by simp [Arch.a64])]; exact ctx0
  refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hout, pending', top'',
    ⟨henv, (fun h => by rw [hd0] at h; cases h), al'⟩, allStart _ _, hvw, hi, y, zone, run,
    ⟨⟨by rw [ypc, hpc0], yrel⟩, ctx', ?_, ?_, sep⟩⟩))⟩
  · show s'.stackLo.toNat ≤ (s'.m.regs 31).toNat
    rw [hsp0]; omega
  · show (s'.m.regs 31).toNat ≤ s'.stackTop.toNat
    rw [hsp0]; omega

end BeamcProofs.Top
