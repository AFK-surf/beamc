import BeamcProofs.Sim.BinsKeep

/-!
# The stack limit stays above the guard (`LimitOk`, THUNK-RETURN-GROW-GUARD)

`LimitOk`: `stack_limit` lies at least `stackGuard + 16` above the ghost `stackLo`, and the ghost
`stackLo` is the runtime's `stack_lo` plus the overflow buffer (`ctx.x_extra + 8 · xExtraCap =
stackLo`; `Process::new` stores the same `lo` as `x_extra` and as `stack_lo`, `process.rs:938`,
`:945`). With `abiReal.stackGuard + 16 + 8 · xExtraCap = 18544 + 16 + 1920 = 20480`, the runtime's
`STACK_GUARD` (`exports.rs`, the `R-RT-STACK-LIMIT` const assertion), the first conjunct is
`stack_limit ≥ stack_lo + STACK_GUARD`: exactly what `grow_stack_impl` (`exports.rs:952-962`) needs
for `RowSem.grow` (below it, with `frame = 0`, beamrt returns with the limit unchanged, still below
the guard). Neither `2 ^ 31 + 64 ≤ stackLo` nor `stack_limit ≤ SP` is read by `grow_stack_impl` or by
`RowSem.grow` (no saturation once the Nat inequality holds below `2 ^ 64`; SP is not read).

It holds at boot (`Init`) and every `MachEv` edge keeps it:
* a non-runtime edge writes neither the `ctx.stack_limit` word nor the `ctx.x_extra` pointer
  (`StepWritesKeep`, whose `ByteKeeps` excludes both) and moves neither `proc` nor the stack bounds;
* a runtime row keeps both words (its `ctx` frame rule) unless it writes `stack_limit`, which only the
  grow row does (its `holds` puts the new limit above the guard) and a restart may (its resume
  clause puts it above the guard) (`RowKeepsLimit`).
-/

namespace BeamcProofs.Sim

open Aeneas Aeneas.Std
open beamc_core BeamcProofs.Spec
open BeamcProofs.Top (RelSeg)
open MachEv

variable {W : Type}

namespace MachEv

/-- **The stack limit above the guard** (THUNK-RETURN-GROW-GUARD): `stack_limit ≥ stackLo +
stackGuard + 16`, with the ghost `stackLo` the runtime's `stack_lo` plus the overflow buffer. -/
def LimitOk (abi : Abi) (s : State W) : Prop :=
  s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s .stackLimit).toNat ∧
    (ctxWord abi s .xExtra).toNat + 8 * xExtraCap abi = s.stackLo.toNat

/-- A row keeps `LimitOk` by its `ctx` frame rule: it does not write the `ctx.x_extra` pointer, and
it writes `stack_limit` only as the grow row or a restart. -/
def RowKeepsLimit (row : AbiRow) : Prop :=
  row.ctxWrites .xExtra = false ∧
    (row.ctxWrites .stackLimit = false ∨ row.sem = .grow ∨ row.resumes = .restart)

theorem Init.limitOk {arch : Arch} {abi : Abi} {prog : Prog} {f : Nat} {s : State W}
    (h : Init arch abi prog f s) : LimitOk abi s :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1⟩

/-- **A runtime row keeps `LimitOk`**. -/
theorem RowSat.limitOk {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop}
    {row : AbiRow}
    {s s' : State W} {tr : Trace} (keeps : RowKeepsLimit row)
    (h : RowSat arch abi prog runtime signals row s tr s') (hl : LimitOk abi s) :
    LimitOk abi s' := by
  have hres := h.1
  obtain ⟨-, -, hlo, -, -, -, -, -, -, -, hctx, -⟩ := h.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨w₁, hholds, -⟩⟩ := h.2
  have xk : ctxWord abi s' .xExtra = ctxWord abi s .xExtra := by
    rcases hctx .xExtra trivial keeps.1 with e | ⟨-, e | e | ⟨i, e⟩⟩
    · exact e
    all_goals cases e
  refine ⟨?_, by rw [xk, hlo]; exact hl.2⟩
  rcases keeps.2 with ns | hg | hr
  · rcases hctx .stackLimit trivial ns with e | ⟨-, e | e | ⟨i, e⟩⟩
    · rw [e, hlo]; exact hl.1
    all_goals cases e
  · rw [hg] at hholds
    obtain ⟨-, -, frame, -, -, h2⟩ := hholds
    rw [hlo]; exact h2
  · rw [hr] at hres
    exact hres.2.2.2.2.2.2.2.2.1

/-- **A non-runtime edge keeps `LimitOk`**: it writes neither word and moves neither `proc` nor the
stack bounds. -/
theorem limitOk_keep {abi : Abi} {prog : Prog} {s s' : State W}
    (proc : s'.proc = s.proc) (lo : s'.stackLo = s.stackLo)
    (keep : KeepsOff abi prog s s'.m.mem) (hl : LimitOk abi s) : LimitOk abi s' := by
  have same : ∀ p, ¬ ByteKeeps abi prog s p → s'.m.mem p = s.m.mem p := fun p hp => by
    by_contra hne
    exact hp (keep p hne)
  have hs : ctxWord abi s' .stackLimit = ctxWord abi s .stackLimit := by
    unfold ctxWord
    rw [proc]
    exact read64_congr fun i hi => same _ fun hk => hk.2.2.2.2 ⟨i, hi, rfl⟩
  have hx : ctxWord abi s' .xExtra = ctxWord abi s .xExtra := by
    unfold ctxWord
    rw [proc]
    exact read64_congr fun i hi => same _ fun hk => hk.2.2.2.1 ⟨i, hi, rfl⟩
  exact ⟨by rw [hs, lo]; exact hl.1, by rw [hx, lo]; exact hl.2⟩

/-- **Every `MachEv` edge keeps `LimitOk`**, given that every row of the table keeps it and that
the edge writes only writable bytes (`StepWritesKeep`). -/
theorem machEvStep_limitOk {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (rows : ∀ c, RowKeepsLimit (tbl.row c))
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) (hl : LimitOk abi s) : LimitOk abi s' := by
  rcases machEvStep_frame h w with ⟨c, hrow⟩ | ⟨proc, lo, -, keep⟩
  · exact hrow.limitOk (rows c) hl
  · exact limitOk_keep proc lo keep hl

/-- **`LimitOk` along a run** whose every state writes only writable bytes given its separation
(as `relSeg_mem`, whose invariants it carries along). -/
theorem relSeg_limitOk {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {a c : State W} {n : Nat} {tr : Trace}
    (rows : ∀ c, RowKeepsLimit (tbl.row c))
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) a n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) a k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u)
    (ho : OffInMem prog a ∧ OffSeparated abi prog a) (hb : BinsInMem a ∧ BinsSeparated abi a)
    (xs : XExtraSep abi prog a) (hl : LimitOk abi a) : LimitOk abi c := by
  induction seg with
  | nil => exact hl
  | cons e rest ih =>
    have k0 := w _ 0 [] (.nil _) ho.2 hb.2 xs
    exact ih (fun u k tr' r => w u (k + 1) _ (.cons e r))
      (machEvStep_off e k0 ho xs) (machEvStep_bins e k0 hb xs) (machEvStep_xsep e k0 hb.2 xs)
      (machEvStep_limitOk rows e k0 hl)

/-- **From boot, the stack limit stays above the guard** (`LimitOk`), for a run as `reach_mem`'s. -/
theorem reach_limitOk {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {f : Nat} {s0 c : State W} {n : Nat} {tr : Trace}
    (rows : ∀ c, RowKeepsLimit (tbl.row c))
    (init : Init arch abi prog f s0)
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) s0 n tr c)
    (w : ∀ u k tr', RelSeg (MachEvStep arch abi prog tbl runtime) s0 k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u) :
    LimitOk abi c := by
  have hl := init.limitOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, om, os, bm, bsp, xs⟩ := init
  exact relSeg_limitOk rows seg w ⟨om, os⟩ ⟨bm, bsp⟩ xs hl

/-- **Every row of the concrete table keeps `LimitOk`**: no OSBODY row writes `stack_limit` or the
`x_extra` pointer (`osBodyWrites`: the common fields and the row's own list, `[]` or `excFields`),
the grow row writes `stack_limit` as the grow row, and the unmodeled row writes nothing. -/
theorem abiTable_rowKeepsLimit (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) :
    RowKeepsLimit ((abiTable (W := W) arch thunkOf unpack exportOf).row c) := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first
      | exact ⟨rfl, .inl rfl⟩
      | exact ⟨rfl, .inr (.inl rfl)⟩

end MachEv

end BeamcProofs.Sim
