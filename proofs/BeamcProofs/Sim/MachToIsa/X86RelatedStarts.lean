import BeamcProofs.Sim.MachToIsa.X86FirstHop

/-!
# Where a related native state can be (owner K2; for Front B's pad transfer)

`x86_related_starts`: every native state the first hop relates to a guarded `MachEv` state —
block start or lane state alike — is, by the cover's local progress (`BlockCover.live`), at one of:

* an instruction decoded wholly inside `code` (`X86BytesAt` + `decodeX86`);
* an external `call` / `jmp` inside `code` (`X86ExternAt`);
* a reduction site (`costs pc = some _`);
* a pc at or past `quietLen`, the length `CodeQuietX86` is stated over (runtime events, ends and
  fail-stops happen only there);

unless the middle state silently reaches a `stuck` one (the antecedent of local progress excludes
it, as for `live`). No case split over ops or blocks: the lane's progress is an edge on `code`,
and an edge on `code` reads its bytes there.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (BlockCover RelSeg)

variable {W : Type}

/-- **A native edge on `code` starts inside `code`, at a reduction site, or where the runtime
acts.** -/
theorem x86Edge_from {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
    {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat}
    {quiet : List Std.U8} (pcOf : ∀ s, reds.pc s = s.pc) (hq : CodeQuietX86 quiet abi)
    {t t' : EventState X86St W} {out : Trace}
    (e : X86Edge code relocs abi runtime reds costs t out t') :
    quiet.length ≤ t.cpu.pc ∨
      (∃ bs i, X86BytesAt code t.cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
      X86ExternAt code relocs t.cpu.pc ∨ (∃ c, costs t.cpu.pc = some c) := by
  obtain ⟨cpu, world⟩ := t
  have e : EventEdge (x86LTSR code relocs) abi runtime reds costs ⟨cpu, world⟩ out t' := e
  show quiet.length ≤ cpu.pc ∨ (∃ bs i, X86BytesAt code cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
    X86ExternAt code relocs cpu.pc ∨ (∃ c, costs cpu.pc = some c)
  cases e with
  | instruction _ step =>
    obtain ⟨-, ⟨ext, -⟩ | ⟨-, bs, i, hb, hd, -⟩⟩ := step
    · exact .inr (.inr (.inl ext))
    · exact .inr (.inl ⟨bs, i, hb, hd⟩)
  | reduction hc _ => rw [pcOf] at hc; exact .inr (.inr (.inr ⟨_, hc⟩))
  | «bif» hb _ _ _ =>
    refine .inl (Nat.le_of_not_lt fun lt => ?_)
    rw [(hq cpu lt).1] at hb; cases hb
  | gc hg =>
    exact .inl (Nat.le_of_not_lt fun lt => (hq cpu lt).2.1 _ _ hg)
  | observable _ ho =>
    exact .inl (Nat.le_of_not_lt fun lt => (hq cpu lt).2.2.1 _ _ _ _ ho)

/-- **Every related native state is at an instruction of `code`, an external branch, a reduction
site or where the runtime acts**, unless the middle state silently gets stuck. -/
theorem x86_related_starts {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
    {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat}
    {M : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
    {stuck guard : M → Prop}
    (cover : BlockCover (X86Edge code relocs abi runtime reds costs) (EventFinal abi)
      (fun u => abi.failStopAt u.cpu) midEdge midEnds stuck guard)
    {quiet : List Std.U8} (pcOf : ∀ s, reds.pc s = s.pc) (hq : CodeQuietX86 quiet abi)
    {t : EventState X86St W} {m : M} {owed : Trace}
    (related : cover.sim.related t m owed) (guarded : guard m) :
    (quiet.length ≤ t.cpu.pc ∨
      (∃ bs i, X86BytesAt code t.cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
      X86ExternAt code relocs t.cpu.pc ∨ (∃ c, costs t.cpu.pc = some c)) ∨
      ∃ k pre m', RelSeg midEdge m k pre m' ∧ stuck m' := by
  rcases cover.live related guarded with (⟨out, v, e⟩ | ⟨out, final, ended⟩ | halt) | st
  · exact .inl (x86Edge_from pcOf hq e)
  · refine .inl (.inl (Nat.le_of_not_lt fun lt => ?_))
    cases ended with
    | exited h => exact (hq _ lt).2.2.2.1 _ h
    | returned h => exact (hq _ lt).2.2.2.2.1 _ h
  · exact .inl (.inl (Nat.le_of_not_lt fun lt => (hq _ lt).2.2.2.2.2 halt))
  · exact .inr st

end BeamcProofs.Sim
