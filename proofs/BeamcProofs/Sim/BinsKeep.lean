/-
# MACHEV-BINS-IN-MEM: compiled code keeps the off-heap binaries

`BinsInMem` (the `data` word of each `RcBinary` of `proc.bins` is in memory and points to the
ghost payload bytes) and `BinsSeparated` (each header and payload lies apart from the young
generation, the process stack and every `ctx` word, and does not wrap) are taken at boot by
`MachEv.Init` and kept by every runtime row through `RowSat` (README `R-RT-SEPARATED`). This file
proves that **every other `MachEv` edge keeps them** (`machEvStep_bins`), under the same premise
as `OffInMem` (`StepWritesKeep`, whose `ByteKeeps` excludes the binary bytes), and that they hold
along every run from a boot state whose steps write only writable bytes (`reach_bins`).

The local stores of compiled code hit the young generation, the process stack or a `ctx` word
(`OffKeep`'s region lemmas, which take `BinsSeparated`), never a binary.
-/
import BeamcProofs.Sim.OffKeep
import BeamcProofs.Refine.Resumable

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec
open BeamcProofs.Top (RelSeg)

namespace MachEv

variable {W : Type}

private theorem toNat_ofNat_add {a i : Nat} (h : a + i < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt h]

/-- `RangeApart` reads only the ghost state, the stack bounds and the heap-limit word. -/
theorem rangeApart_congr {abi : Abi} {s s' : State W} {a len : Nat}
    (proc : s'.proc = s.proc) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit) (h : RangeApart abi s a len) :
    RangeApart abi s' a len := by
  unfold RangeApart
  rw [hl, proc, lo, top]
  exact h

/-- A byte outside the `ctx.heap_limit` word (which does not wrap) is not one of its bytes. -/
theorem not_limitByte {abi : Abi} {s : State W} {p : BitVec 64}
    (nw : (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)).toNat + 8 ≤ 2 ^ 64)
    (h : ¬ ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)).toNat ≤ p.toNat ∧
      p.toNat < (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)).toNat + 8)) :
    ¬ LimitByte abi s p := by
  rintro ⟨i, hi, rfl⟩
  generalize s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit) = A at nw h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact h ⟨by omega, by omega⟩

/-- **`BinsInMem` and `BinsSeparated` survive a step that keeps the ghost state** (`proc`, the
stack bounds) and changes no binary byte and no byte of the `ctx.heap_limit` word. -/
theorem bins_keep {abi : Abi} {s s' : State W}
    (proc : s'.proc = s.proc) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (keep : ∀ p, s'.m.mem p ≠ s.m.mem p → ¬ LimitByte abi s p ∧ ¬ BinsByte s p)
    (h : BinsInMem s ∧ BinsSeparated abi s) :
    BinsInMem s' ∧ BinsSeparated abi s' := by
  obtain ⟨inMem, sep⟩ := h
  have same : ∀ p, BinsByte s p → s'.m.mem p = s.m.mem p := fun p hp => by
    by_contra hne
    exact (keep p hne).2 hp
  have hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit := by
    unfold ctxWord
    rw [proc]
    refine read64_congr fun i hi => ?_
    by_contra hne
    exact (keep _ hne).1 ⟨i, hi, rfl⟩
  -- The `data` word of each binary is in its header, which no step writes.
  have hw : ∀ rc bs, s.proc.bins rc = some bs →
      Memory.words s'.m.mem (rc + 32) = Memory.words s.m.mem (rc + 32) := by
    intro rc bs hb
    obtain ⟨nw, -⟩ := (sep rc bs hb).1
    unfold Memory.words
    by_cases ha : (rc + 32) % 8 = 0 ∧ rc + 32 < 2 ^ 64
    · rw [if_pos ha, if_pos ha,
        read64_congr fun i hi => same _ ⟨rc, bs, hb, .inl (by
          rw [toNat_ofNat_add (by omega)]; omega)⟩]
    · rw [if_neg ha, if_neg ha]
  refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
  · rw [proc] at hb
    obtain ⟨d, hd, bytes⟩ := inMem rc bs hb
    obtain ⟨nwd, -⟩ := (sep rc bs hb).2 d hd
    refine ⟨d, (hw rc bs hb).trans hd, fun i hi => ?_⟩
    have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [same _ ⟨rc, bs, hb, .inr ⟨d, hd, by rw [e]; omega, by rw [e]; omega⟩⟩]
    exact bytes i hi
  · rw [proc] at hb
    obtain ⟨ra, rd⟩ := sep rc bs hb
    exact ⟨rangeApart_congr proc lo top hl ra,
      fun d hd => rangeApart_congr proc lo top hl (rd d ((hw rc bs hb).symm.trans hd))⟩

/-- **A non-runtime edge keeps `XExtraSep`**: it writes neither the `ctx.x_extra` pointer word nor
`heap_limit` nor a binary header (`ByteKeeps`), and moves neither `proc` nor the stack bounds. -/
theorem xsep_keep {abi : Abi} {prog : Prog} {s s' : State W}
    (proc : s'.proc = s.proc) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (keep : KeepsOff abi prog s s'.m.mem) (bsep : BinsSeparated abi s)
    (h : XExtraSep abi prog s) : XExtraSep abi prog s' := by
  have same : ∀ p, ¬ ByteKeeps abi prog s p → s'.m.mem p = s.m.mem p := fun p hp => by
    by_contra hne
    exact hp (keep p hne)
  have hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit := by
    unfold ctxWord
    rw [proc]
    exact read64_congr fun i hi => same _ fun hk => hk.2.1 ⟨i, hi, rfl⟩
  have hx : ctxWord abi s' .xExtra = ctxWord abi s .xExtra := by
    unfold ctxWord
    rw [proc]
    exact read64_congr fun i hi => same _ fun hk => hk.2.2.2.1 ⟨i, hi, rfl⟩
  have hw : ∀ rc bs, s.proc.bins rc = some bs →
      Memory.words s'.m.mem (rc + 32) = Memory.words s.m.mem (rc + 32) := by
    intro rc bs hb
    obtain ⟨nw, -⟩ := (bsep rc bs hb).1
    unfold Memory.words
    by_cases ha : (rc + 32) % 8 = 0 ∧ rc + 32 < 2 ^ 64
    · rw [if_pos ha, if_pos ha,
        read64_congr fun i hi => same _ fun hk => hk.2.2.1 ⟨rc, bs, hb, .inl (by
          rw [toNat_ofNat_add (by omega)]; omega)⟩]
    · rw [if_neg ha, if_neg ha]
  obtain ⟨pin, young, ctxs, offs, bins⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, lo]; exact pin
  · rw [hx, hl, proc, top]; exact young
  · intro f hf; rw [hx, proc, lo]; exact ctxs f hf
  · intro a x ha; rw [proc] at ha; rw [hx, lo]; exact offs a x ha
  · intro rc bs hb
    rw [proc] at hb
    obtain ⟨r1, r2⟩ := bins rc bs hb
    refine ⟨by rw [hx, lo]; exact r1, fun d hd => ?_⟩
    rw [hx, lo]
    exact r2 d ((hw rc bs hb).symm.trans hd)

/-- **Every `MachEv` edge keeps `XExtraSep`**: the runtime rows by their contract (`RowSat`), every
other edge by `xsep_keep`. -/
theorem machEvStep_xsep {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) (bsep : BinsSeparated abi s)
    (inv : XExtraSep abi prog s) : XExtraSep abi prog s' := by
  rcases machEvStep_frame h w with ⟨_, hrow⟩ | ⟨proc, lo, top, keep⟩
  · unfold RowSat at hrow
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -, -, -, -, -, -, hx, -⟩ := hrow
    exact hx ⟨inv, bsep⟩
  · exact xsep_keep proc lo top keep bsep inv

/-- **Every `MachEv` edge keeps `BinsInMem` and `BinsSeparated`** (MACHEV-BINS-IN-MEM): the
runtime rows by their contract (`RowSat`, R-RT-SEPARATED), every other edge when what it writes
may be written (`StepWritesKeep`). -/
theorem machEvStep_bins {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) (inv : BinsInMem s ∧ BinsSeparated abi s)
    (xs : XExtraSep abi prog s) :
    BinsInMem s' ∧ BinsSeparated abi s' := by
  rcases machEvStep_frame h w with ⟨_, hrow⟩ | ⟨proc, lo, top, keep⟩
  · unfold RowSat at hrow
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -, -, -, -, hbins, -, -, -⟩ := hrow
    exact hbins (fun _ => xs) inv
  · exact bins_keep proc lo top (fun p hp => ⟨(keep p hp).2.1, (keep p hp).2.2.1⟩) inv

/-- **Along a run** whose every state writes only writable bytes (`StepWritesKeep`, the premise
`OffInMem` takes too), `BinsInMem` and `BinsSeparated` hold at its end. -/
theorem relSeg_bins {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {a c : State W} {n : Nat} {tr : Trace}
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) a n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) a k tr' u →
      StepWritesKeep arch abi prog u)
    (inv : BinsInMem a ∧ BinsSeparated abi a) (xs : XExtraSep abi prog a) :
    BinsInMem c ∧ BinsSeparated abi c := by
  induction seg with
  | nil => exact inv
  | cons e rest ih =>
    have k0 := w _ 0 [] (.nil _)
    exact ih (fun u k tr' r => w u (k + 1) _ (.cons e r))
      (machEvStep_bins e k0 inv xs) (machEvStep_xsep e k0 inv.2 xs)

/-- **From boot** (`Init`), every state a run reaches, whose states write only writable bytes,
has its off-heap binaries in memory and separated (MACHEV-BINS-IN-MEM; V3b's landing reads them
through V5's `GhostSub.bins`). -/
theorem reach_bins {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {f : Nat} {s0 c : State W} {n : Nat} {tr : Trace}
    (init : Init arch abi prog f s0)
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) s0 n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) s0 k tr' u →
      StepWritesKeep arch abi prog u) :
    BinsInMem c ∧ BinsSeparated abi c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bm, bsp, xs⟩ := init
  exact relSeg_bins seg w ⟨bm, bsp⟩ xs

/-- **Along a run** whose every state writes only writable bytes given its own separation
(`OffSeparated`, `BinsSeparated`), `OffInMem` / `OffSeparated` / `BinsInMem` / `BinsSeparated`
hold at its end: a joint induction, each step taking the separation of the state it leaves. -/
theorem relSeg_mem {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {a c : State W} {n : Nat} {tr : Trace}
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) a n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) a k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u)
    (ho : OffInMem prog a ∧ OffSeparated abi prog a) (hb : BinsInMem a ∧ BinsSeparated abi a)
    (hx : XExtraSep abi prog a) :
    ((OffInMem prog c ∧ OffSeparated abi prog c) ∧ (BinsInMem c ∧ BinsSeparated abi c)) ∧
      XExtraSep abi prog c := by
  induction seg with
  | nil => exact ⟨⟨ho, hb⟩, hx⟩
  | cons e rest ih =>
    have k0 := w _ 0 [] (.nil _) ho.2 hb.2 hx
    exact ih (fun u k tr' r => w u (k + 1) _ (.cons e r))
      (machEvStep_off e k0 ho hx) (machEvStep_bins e k0 hb hx) (machEvStep_xsep e k0 hb.2 hx)

/-- **From boot, the heap outside the young generation and the off-heap binaries stay in memory
and separated** (`OffInMem`, `OffSeparated`, `BinsInMem`, `BinsSeparated`), for a run whose every
state writes only writable bytes *given that it is separated*. The premise `w` may use the
separation of the state it is about, which the region lemmas `byteKeeps_young` /
`byteKeeps_stack` / `wordKeeps_*` need; a consumer proves `StepWritesKeep` state by state from its
own facts (where each store lands, `CanStep`'s room below SP) and the separations given here. -/
theorem reach_mem {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {f : Nat} {s0 c : State W} {n : Nat} {tr : Trace}
    (init : Init arch abi prog f s0)
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) s0 n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) s0 k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u) :
    (OffInMem prog c ∧ OffSeparated abi prog c) ∧ (BinsInMem c ∧ BinsSeparated abi c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, om, os, bm, bsp, hx⟩ := init
  exact (relSeg_mem seg w ⟨om, os⟩ ⟨bm, bsp⟩ hx).1

end MachEv

end BeamcProofs.Sim
