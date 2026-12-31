import BeamcProofs.CertCheck.ZonesOf
import BeamcProofs.Sim.OffKeep

/-!
# The walk's zones are the machine's (`ZonesIn`)

The cut walk's invariant carries its zones `Zn` existentially (`CohAtP P Zn …`), so a region fact
(`RegionFacts`) says a range lies in `Zn` and nothing about the machine's addresses. `ZonesIn abi s
Zn` ties them: the stack and `ctx` zones are the machine's (`stackZ s`, `ctxZ abi s`), and the
allocation zone lies in the young generation from some opening heap top `top` up to
`ctx.heap_limit` (`allocZ abi s top`). It is stated with the zone predicates, not with `zonesOf`,
whose `Separated` / `OffSeparated` arguments would have to be carried along.

Stack and `ctx` are equalities: a collection's `Zn'` has the old stack and `ctx` zones
(`GcSite` / `BarSite`), which an inclusion would not give. The heap zone is not tied (no store goes
there).

* `zonesIn_zonesOf`: the machine's zones satisfy it, at any state (at boot, with the region facts:
  `ZonesInBoot.lean`);
* `machEvStep_zonesIn_of_limit`: every edge at a state on no runtime call keeps it when it keeps the
  `ctx.heap_limit` word; `machEvStep_zonesIn`: so when what the edge writes may be written
  (`StepWritesKeep`). `Separated` alone does not give that word: a call or `FrameEnter` writes
  below SP, whose upper bound `stackTop` it does not state, and an x-entry stub writes `ctx` x
  registers;
* `zonesIn_collect`, `zonesIn_collect_row`: after a collection the new `zonesOf` satisfies it and
  has the old stack and `ctx` zones.

A runtime call that does not collect is not covered here. The walk meets one, `B_BIFCMP` (the call
is stepped in place and the walk goes on). Its row, as every OS-body row, counts
`ctx.heap_limit` as written (`osBodyWrites`), so nothing keeps the allocation zone's upper bound:
the walk drops the allocation zone there instead (the barrier opens an epoch without room), and
`ZonesIn` of the zones without it is `zonesIn_dropAlloc` (K2, CUT-P-GUARD).
-/

namespace BeamcProofs.CertCheck.ZonesIn

open BeamcProofs.CertCheck.Region BeamcProofs.CertCheck.ZonesOf
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)

variable {W : Type}

/-- **The walk's zones are the machine's** at state `s`. -/
structure ZonesIn (abi : Abi) (s : State W) (Zn : Zones) : Prop where
  stack : Zn.stack = stackZ s
  ctx : Zn.ctx = ctxZ abi s
  alloc : ∃ top, s.proc.youngLo.toNat ≤ top ∧ top ≤ (ctxWord abi s .heapLimit).toNat ∧
    ∀ a w, Zn.alloc a w → allocZ abi s top a w
  cursor : ∀ a w, Zn.cursor a w → 0 < w ∧ s.proc.youngLo.toNat ≤ a ∧
    a + w ≤ (ctxWord abi s .heapLimit).toNat ∧
    ∀ x, a ≤ x → x < a + w → s.proc.ctxAddrs x = true

theorem ZonesIn.stack_in {abi : Abi} {s : State W} {Zn : Zones} (h : ZonesIn abi s Zn)
    {a w : Nat} (hz : Zn.stack a w) : stackZ s a w := h.stack ▸ hz

theorem ZonesIn.ctx_in {abi : Abi} {s : State W} {Zn : Zones} (h : ZonesIn abi s Zn)
    {a w : Nat} (hz : Zn.ctx a w) : ctxZ abi s a w := h.ctx ▸ hz

/-- The machine's zones satisfy `ZonesIn`. -/
theorem zonesIn_zonesOf {arch : Arch} {abi : Abi} {prog : Prog} {s : State W}
    {sep : Separated arch abi s} {osep : OffSeparated abi prog s} {top : Nat}
    {htop : s.proc.youngLo.toNat ≤ top} {htop2 : top ≤ (ctxWord abi s .heapLimit).toNat} :
    ZonesIn abi s (zonesOf arch abi prog s sep osep top htop htop2) :=
  ⟨rfl, rfl, ⟨top, htop, htop2, fun _ _ h => h⟩,
    fun _ _ h => ⟨h.1, h.2.1, le_trans h.2.2.1 htop2, h.2.2.2⟩⟩

/-- Every word the machine's heap view reads lies in the heap zone of the machine's zones, when the zone reaches
the heap register: below it in the young generation, or a word of the off-heap / constant area. -/
theorem heapView_heapZ {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {top : Nat}
    (hreg : (s.m.regs arch.heapReg).toNat ≤ top) {a : Nat} {x : UInt64}
    (h : (heapView arch prog s).stable a = some x) : heapZ abi prog s top a 8 := by
  refine ⟨by omega, ?_⟩
  simp only [heapView] at h
  by_cases hc : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = true
  · simp [hc] at h
  · have hf : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = false :=
      Bool.eq_false_iff.mpr hc
    have hnc : ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false := by
      intro y h1 h2
      have := List.any_eq_false.mp hf (y - a) (by rw [List.mem_range]; omega)
      simpa [show a + (y - a) = y by omega] using this
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hy
      exact .inl ⟨hy.1, by omega, hnc⟩
    · exact .inr ⟨a, by rw [h]; rfl, le_refl _, le_refl _⟩

/-- **The zones where an epoch opens**: the machine's (`ZonesIn`), and the heap zone has every word the
machine's heap view reads there. So it covers every object a term of that moment names, which a branch's tag
or size fact later in the epoch speaks of (BRANCH-FACTS); the walk's environment keeps it (`EpochEnv.zone`). -/
structure ZonesAt (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (Zn : Zones) : Prop where
  zin : ZonesIn abi s Zn
  view : ∀ a x, (heapView arch prog s).stable a = some x → Zn.heap a 8

/-- `ZonesIn` reads the stack bounds, `ctxAddr`, `youngLo` and the `ctx.heap_limit` word only. -/
theorem ZonesIn.congr {abi : Abi} {s s' : State W} {Zn : Zones} (h : ZonesIn abi s Zn)
    (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) (yl : s'.proc.youngLo = s.proc.youngLo)
    (hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit)
    (cx : s'.proc.ctxAddrs = s.proc.ctxAddrs) : ZonesIn abi s' Zn := by
  obtain ⟨hs, hc, ⟨t, h1, h2, ha⟩, hcur⟩ := h
  refine ⟨?_, ?_, ⟨t, by rw [yl]; exact h1, by rw [hl]; exact h2, fun a w hz => ?_⟩,
    fun a w hz => by rw [yl, hl, cx]; exact hcur a w hz⟩
  · rw [hs]; funext a w; simp only [stackZ, lo, top]
  · rw [hc]; funext a w; simp only [ctxZ, ctxA, ca]
  · have := ha a w hz
    unfold allocZ at this ⊢
    rw [hl]; exact this

/-- An edge at a state on no runtime call keeps `proc` and the stack bounds, with no premise on what
it writes. -/
theorem machEvStep_ghost {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (off : tbl.calleeAt prog s.func s.m.pc = none) :
    s'.proc = s.proc ∧ s'.stackLo = s.stackLo ∧ s'.stackTop = s.stackTop := by
  cases h with
  | rtCall _ hc => rw [off] at hc; cases hc
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- **An edge at a state on no runtime call keeps `ZonesIn`** when it keeps the `ctx.heap_limit`
word, the only memory `ZonesIn` reads (a local op always does: `HeapLimitKept`). -/
theorem machEvStep_zonesIn_of_limit {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace} {Zn : Zones}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (off : tbl.calleeAt prog s.func s.m.pc = none)
    (hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit) (z : ZonesIn abi s Zn) :
    ZonesIn abi s' Zn := by
  obtain ⟨proc, lo, top⟩ := machEvStep_ghost h off
  exact z.congr lo top (by rw [proc]) (by rw [proc]) hl (by rw [proc])

/-- `machEvStep_zonesIn_of_limit` from `StepWritesKeep` (what the edge writes may be written: in
particular not the `ctx.heap_limit` word). -/
theorem machEvStep_zonesIn {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace} {Zn : Zones}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (off : tbl.calleeAt prog s.func s.m.pc = none)
    (w : StepWritesKeep arch abi prog s) (z : ZonesIn abi s Zn) : ZonesIn abi s' Zn := by
  rcases machEvStep_frame_at h w with ⟨c, hc, -⟩ | ⟨proc, -, -, keep⟩
  · rw [off] at hc; cases hc
  · exact machEvStep_zonesIn_of_limit h off (heapLimit_keep proc keep) z

/-- **After a collection**: the zones of the new state satisfy `ZonesIn` and have the old stack and
`ctx` zones, when the stack bounds and `ctxAddr` are kept. -/
theorem zonesIn_collect {arch : Arch} {abi : Abi} {prog : Prog} {s s' : State W} {Zn : Zones}
    (z : ZonesIn abi s Zn) (sep' : Separated arch abi s') (osep' : OffSeparated abi prog s')
    {top' : Nat} (ht' : s'.proc.youngLo.toNat ≤ top')
    (hu' : top' ≤ (ctxWord abi s' .heapLimit).toNat)
    (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) :
    ZonesIn abi s' (zonesOf arch abi prog s' sep' osep' top' ht' hu') ∧
      (zonesOf arch abi prog s' sep' osep' top' ht' hu').stack = Zn.stack ∧
      (zonesOf arch abi prog s' sep' osep' top' ht' hu').ctx = Zn.ctx := by
  refine ⟨zonesIn_zonesOf, ?_, ?_⟩
  · rw [z.stack, zonesOf_stack]; funext a w; simp only [stackZ, lo, top]
  · rw [z.ctx, zonesOf_ctx]; funext a w; simp only [ctxZ, ctxA, ca]

/-- `zonesIn_collect` across a runtime row: every row keeps the stack bounds and `ctxAddr`
(`RowSat`). -/
theorem zonesIn_collect_row {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals} {row : AbiRow} {s s' : State W} {tr : Trace} {Zn : Zones}
    (hrow : RowSat arch abi prog runtime signals row s tr s')
    (z : ZonesIn abi s Zn) (sep' : Separated arch abi s') (osep' : OffSeparated abi prog s')
    {top' : Nat} (ht' : s'.proc.youngLo.toNat ≤ top')
    (hu' : top' ≤ (ctxWord abi s' .heapLimit).toNat) :
    ZonesIn abi s' (zonesOf arch abi prog s' sep' osep' top' ht' hu') ∧
      (zonesOf arch abi prog s' sep' osep' top' ht' hu').stack = Zn.stack ∧
      (zonesOf arch abi prog s' sep' osep' top' ht' hu').ctx = Zn.ctx := by
  unfold RowSat at hrow
  obtain ⟨-, -, top, lo, -, -, -, -, ca, -⟩ := hrow
  exact zonesIn_collect z sep' osep' ht' hu' lo top ca

end BeamcProofs.CertCheck.ZonesIn
