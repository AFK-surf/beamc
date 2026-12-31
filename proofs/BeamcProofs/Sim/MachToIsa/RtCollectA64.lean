/-
`RT-COLLECT-CONTRACT` on AArch64 (Front B (b), `META-RT`, trusted): (I) `A64RtThunk`, the ISA half
for a collecting OSBODY thunk reached by `bl` (the return address in `x30`, not on the stack),
with the same `RtWritable` and `rtKept` as x86-64 (`RtCollect.lean`; below SP the suspend path's
switch frame, `beamrt_t2_suspend`'s AArch64 path), and `RowSat` for the row from (I) + (II)
(`a64_collect_rowSat`). (II) `RtCollectSem` is ISA-independent and shared.
-/
import BeamcProofs.Sim.MachToIsa.RtCollect
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- **(I) of `RT-COLLECT-CONTRACT` on AArch64 (trusted, `META-RT`)**: `t` is the thunk entry
(`x30` = the return address the site's `bl` wrote), `t'` the state when it returns to compiled
code: at that return address, SP as at entry, the listed registers kept, memory changed only
where `writable` allows. -/
structure A64RtThunk (kept : List Nat) (writable : BitVec 64 → Prop) (t t' : A64St) : Prop where
  ret : t'.pc = (t.x 30).toNat
  sp : t'.sp = t.sp
  keep : ∀ r ∈ kept, t'.x r = t.x r
  mem : ∀ a, t'.mem a ≠ t.mem a → writable a

/-- **`RowSat` for a collecting OSBODY row** (AArch64): from (I) (as seen from the call op's Mach
state: SP back, `rtKept` kept, writes only `RtWritable`) and (II). Premises from the compiler side:
`hroots` (every root slot is an aligned stack word or a root `ctx` field) and `hdisj` (distinct
real `ctx` fields are distinct words). -/
theorem a64_collect_rowSat {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} (row : AbiRow)
    (hcol : row.collects = true) (hkept : row.regsKept = []) (hres : row.resumes = .next)
    (ms : State W) (t' : A64St) (proc' : Proc W) (tr : Trace)
    (hrun : ms.outcome = .running) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.a64 abi ms)
    (hlo : ms.stackLo.toNat ≤ (ms.m.regs 31).toNat)
    (htop : (ms.m.regs 31).toNat ≤ ms.stackTop.toNat)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.a64 abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal abi g ∧ p = ctxAt abi ms g)
    (hdisj : ∀ f g, CtxReal abi f → CtxReal abi g → f ≠ g →
      (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
        (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (sp : t'.sp = ms.m.regs 31) (keep : ∀ r ∈ rtKept Arch.a64 abi prog row ms, t'.x r = ms.m.regs r)
    (mem : ∀ a, t'.mem a ≠ ms.m.mem a → RtWritable Arch.a64 abi prog row ms a)
    (sem : RtCollectSem Arch.a64 abi prog runtime signals row ms tr
      { ms with m := a64GrowM ms.m t', proc := proc' }) :
    RowSat Arch.a64 abi prog runtime signals row ms tr
      { ms with m := a64GrowM ms.m t', proc := proc' } := by
  obtain ⟨hheap, hyoung, hctxs, hyl⟩ := hsep
  -- A byte of a real `ctx` word the row does not write and that is not a root did not change.
  have ctxKeep : ∀ f, CtxReal abi f → row.ctxWrites f = false → ¬ RootField f →
      ∀ b : BitVec 64, (ctxAt abi ms f).toNat ≤ b.toNat → b.toNat < (ctxAt abi ms f).toNat + 8 →
        t'.mem b = ms.m.mem b := by
    intro f hf hw hnr b h1 h2
    by_contra hne
    obtain ⟨_, _, hst⟩ := hctxs f hf
    rcases mem b hne with hs | ⟨g, hg, hgw, hgin⟩ | ⟨p, hp, hpin⟩ | ⟨-, hnot⟩
    · simp only [Arch.a64, ctxAt] at hs h1 h2 hst; omega
    · have hne' : f ≠ g := by rintro rfl; rw [hw] at hgw; cases hgw
      have := hdisj f g hf hg hne'; simp only [InWord] at hgin; omega
    · rcases hroots p hp with ⟨q1, q2, -⟩ | ⟨g, hgr, hg, rfl⟩
      · simp only [InWord, ctxAt] at hpin h1 h2 hst; omega
      · have hne' : f ≠ g := by rintro rfl; exact hnr hgr
        have := hdisj f g hf hg hne'; simp only [InWord] at hpin; omega
    · exact hnot f hf ⟨h1, h2⟩
  unfold RowSat
  refine ⟨?_, hrun, rfl, rfl, henv, rfl, rfl, rfl, sem.ctxAddr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    show (if (31 : Nat) = 31 then t'.sp else t'.x 31) = _
    rw [if_pos rfl]; exact sp
  · show (if (28 : Nat) = 31 then t'.sp else t'.x 28) = _
    rw [if_neg (by decide)]; exact keep 28 (List.mem_cons_self ..)
  · intro r hr; rw [hkept] at hr; cases hr
  · intro f hf hw
    by_cases hr : RootField f
    · exact .inr ⟨hcol, hr⟩
    · left
      show (t'.mem).read64 (proc'.ctxAddr + _) = _
      have hca : proc'.ctxAddr = ms.proc.ctxAddr := sem.ctxAddr
      rw [hca]
      exact read64_keep (hctxs f hf).1 (ctxKeep f hf hw hr)
  · intro _ a hin ha8
    by_cases hroot : MachEv.Loc.slot (BitVec.ofNat 64 a) ∈
        machRoots Arch.a64 abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites
    · exact .inr (.inr ⟨hcol, hroot⟩)
    · refine .inr (.inl ?_)
      unfold InStack at hin
      simp only [Arch.a64] at hin
      have hlt : a < 2 ^ 64 := by have := ms.stackTop.isLt; omega
      have hto : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
      refine read64_keep (by rw [hto]; omega) (fun b hb1 hb2 => ?_)
      rw [hto] at hb1 hb2
      by_contra hne
      rcases mem b hne with hs | ⟨g, hg, -, hgin⟩ | ⟨p, hp, hpin⟩ | ⟨hout, -⟩
      · simp only [Arch.a64] at hs; omega
      · obtain ⟨_, _, hst⟩ := hctxs g hg
        simp only [InWord, ctxAt] at hgin hst; omega
      · rcases hroots p hp with ⟨q1, q2, q3⟩ | ⟨g, -, hg, rfl⟩
        · apply hroot
          have hpa : p.toNat = a := by simp only [InWord] at hpin; omega
          have : p = BitVec.ofNat 64 a := by
            apply BitVec.eq_of_toNat_eq; rw [hpa, hto]
          rw [← this]; exact hp
        · obtain ⟨_, _, hst⟩ := hctxs g hg
          simp only [InWord, ctxAt] at hpin hst; omega
      · exact hout ⟨by omega, by omega⟩
  · rw [if_pos hcol]
    refine ⟨fun _ => sem.reloc, fun _ => sem.relocFn, fun r hr hn => ?_⟩
    have h31 : r ≠ 31 := by
      have hr' : r ∈ [19, 20, 21, 22, 23, 24, 25] := hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'; omega
    show (if r = 31 then t'.sp else t'.x r) = _
    rw [if_neg h31]
    exact keep r (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, by simpa using hn⟩))
  · obtain ⟨w₁, h1, h2⟩ := sem.sem
    exact ⟨w₁, h1, h2, sem.mboxCtl, fun _ => sem.sep ⟨hheap, hyoung, hctxs, hyl⟩, fun _ => sem.off, fun _ => sem.bins,
      sem.buf, sem.xsep, sem.xplaced, sem.align⟩

end BeamcProofs.Sim
