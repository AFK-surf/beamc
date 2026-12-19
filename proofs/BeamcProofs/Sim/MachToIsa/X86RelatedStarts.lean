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

and an exit whose middle state silently faults stands at the `ud2` (`X86Stuck`). No case split
over ops or blocks: the lane's progress is an edge on `code`, and an edge on `code` reads its
bytes there.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (BlockCover RelSeg)

variable {W : Type}

/-- **A native edge on `code` starts inside `code`, at a reduction site, or where the runtime
acts.** -/
theorem x86Edge_from {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
    {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat}
    {quiet : List Std.U8} (pcOf : ∀ s, reds.pc s = s.pc) (hq : CodeQuietX86 quiet abi)
    {t t' : EventState X86St W} {out : Trace}
    (e : X86Edge code relocs dataAddr abi runtime reds costs t out t') :
    quiet.length ≤ t.cpu.pc ∨
      (costs t.cpu.pc = none ∧ ∃ bs i, X86BytesAt code t.cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
      (costs t.cpu.pc = none ∧ X86ExternAt code relocs t.cpu.pc) ∨
      (∃ c taken t', costs t.cpu.pc = some c ∧ reds.check t.cpu c taken t') := by
  obtain ⟨cpu, world⟩ := t
  have e : EventEdge (x86LTSR code relocs dataAddr) abi runtime reds costs ⟨cpu, world⟩ out t' := e
  show quiet.length ≤ cpu.pc ∨
    (costs cpu.pc = none ∧ ∃ bs i, X86BytesAt code cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
    (costs cpu.pc = none ∧ X86ExternAt code relocs cpu.pc) ∨ (∃ c taken t', costs cpu.pc = some c ∧ reds.check cpu c taken t')
  cases e with
  | instruction hc step =>
    rw [pcOf] at hc
    obtain ⟨-, ⟨ext, -⟩ | ⟨-, bs, i, hb, hd, -⟩ | ⟨r, a, hl, -⟩⟩ := step
    · exact .inr (.inr (.inl ⟨hc, ext⟩))
    · exact .inr (.inl ⟨hc, bs, i, hb, hd⟩)
    · obtain ⟨bs, i, hb, hd, -⟩ := dataLea_decodes hl
      exact .inr (.inl ⟨hc, bs, i, hb, hd⟩)
  | reduction hc hr => rw [pcOf] at hc; exact .inr (.inr (.inr ⟨_, _, _, hc, hr⟩))
  | «bif» hb _ _ =>
    refine .inl (Nat.le_of_not_lt fun lt => ?_)
    rw [(hq cpu lt).1] at hb; cases hb
  | gc hg =>
    exact .inl (Nat.le_of_not_lt fun lt => (hq cpu lt).2.1 _ _ hg)
  | observable _ ho =>
    exact .inl (Nat.le_of_not_lt fun lt => (hq cpu lt).2.2.1 _ _ _ _ ho)

/-- **Every native state the first hop relates is at an instruction decoded inside `code`, an
external branch, a reduction site (with its check), or where the runtime acts.** The stuck exits
stand at an instruction of `code` (`X86Stuck`, the `ud2` after a `Trap`). -/
theorem x86_related_starts {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
    {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat}
    {midEdge : State W → Trace → State W → Prop} {midEnds : State W → Trace → Final → Prop}
    {guard : State W → Prop}
    (cover : BlockCover (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi)
      (x86Halt abi) midEdge midEnds (X86Stuck code costs) guard)
    {quiet : List Std.U8} (pcOf : ∀ s, reds.pc s = s.pc) (hq : CodeQuietX86 quiet abi)
    {t : EventState X86St W} {m : State W} {owed : Trace}
    (related : cover.sim.related t m owed) (guarded : guard m) :
    quiet.length ≤ t.cpu.pc ∨
      (costs t.cpu.pc = none ∧ ∃ bs i, X86BytesAt code t.cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i) ∨
      (costs t.cpu.pc = none ∧ X86ExternAt code relocs t.cpu.pc) ∨
      (∃ c taken t', costs t.cpu.pc = some c ∧ reds.check t.cpu c taken t') := by
  rcases cover.live related guarded with (⟨out, v, e⟩ | ⟨out, final, ended⟩ | halt) |
    ⟨-, -, -, -, -, nosite, decoded⟩
  · exact x86Edge_from pcOf hq e
  · refine .inl (Nat.le_of_not_lt fun lt => ?_)
    cases ended with
    | exited h => exact (hq _ lt).2.2.2.1 _ h
    | returned h => exact (hq _ lt).2.2.2.2.1 _ h
  · refine .inl (Nat.le_of_not_lt fun lt => ?_)
    rcases halt with h | ⟨e, h⟩
    · exact (hq _ lt).2.2.2.2.2.1 h
    · exact (hq _ lt).2.2.2.2.2.2 _ _ h
  · exact .inr (.inl ⟨nosite, decoded⟩)

end BeamcProofs.Sim
