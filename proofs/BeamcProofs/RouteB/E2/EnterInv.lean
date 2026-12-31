import BeamcProofs.Sim.MachEv

/-!
# `SEGPROD-GROW-UNENTERED` (b): the producer's offset and `MachEv.entered` (V2)

`segprod` keeps the stack offset `d` of the current op (`sp`, an `I64`, read here as its `Int`
value): `0` at the function entry, `-frame_size` after `FrameEnter`. `MachEv` keeps the ghost
`entered` (the current activation has run `FrameEnter`). The checker's CSR home rule (#1754: home
= the save slot ⇔ not `grow` ∧ `r ∈ csr_slots`) and `MachEv.frameLoc` (the current activation's
save slots count only when `entered`) agree when, at every collecting boundary of a function that
saves CSRs, `d ≠ 0` and the activation is entered with its frame up. (a) (V1b, #1754,
`RouteB/E2/Framed.lean`) gives `d ≠ 0` there; this file gives the rest:

**`EnterInv fs s d`: `d = 0 ∨ (d = -fs ∧ s.entered)`**, with `fs` the function's frame size. Only
the `entered` direction is kept (P1 08:58 / 10:00): after `FrameExit` `d = 0` and `entered` stays
true, and `FrameEnter 0` sets `entered` at `d = 0`; neither breaks the invariant.

Each segment start has it (the entry at `d = 0`; a cut label at the previous segment's `Edge`
offset, `push_edge_offset`), and each step keeps it, by the per-step lemmas below; the induction
that chains them along a segment is the caller's (`gc_sound`, with the segment simulation):

| step | producer (V1b's frozen lemma) | `MachEv` (here) |
|---|---|---|
| `FrameEnter` | `one_op_frameEnter_paired`: `d = 0`, `d' = -fs` | `entered_of_frameEnter`: `entered' = true` |
| `FrameExit` | `one_op_frameExit_paired` + `one_op_frameExit_offset`: `d = -fs`, `d' = d + fs = 0` | — |
| any other op of the activation | `d' = d` (the per-op E2 lemmas: the data ops in #1771) | `entered_step`: stays entered, or lands at op 0 (call / tail / restart; a callee's `ret` re-enters, `entered := true`), or stops: the caller chains these |

At a collecting boundary, `boundary_framed` turns `d ≠ 0` into `d = -fs ∧ entered`. The producer
facts enter as hypotheses of these lemmas: the caller (the segment simulation, `gc_sound`)
discharges them with V1b's lemmas, to come with #1754 (names frozen, not yet pushed), so nothing
here depends on #1754's re-extraction.
-/

namespace BeamcProofs.RouteB.E2

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **(b)**: the producer's offset `d` is `0`, or it is `-fs` in an entered activation. -/
def EnterInv (fs : Nat) (s : State W) (d : Int) : Prop :=
  d = 0 ∨ (d = -(fs : Int) ∧ s.entered = true)

/-- The function entry (and any `Edge` into block `0`): offset `0`. -/
theorem enterInv_zero (fs : Nat) (s : State W) : EnterInv fs s 0 := .inl rfl

/-- A step that keeps the offset and does not clear `entered`. -/
theorem EnterInv.keep {fs : Nat} {s s' : State W} {d : Int} (inv : EnterInv fs s d)
    (he : s.entered = true → s'.entered = true) : EnterInv fs s' d := by
  rcases inv with h | ⟨h, e⟩
  · exact .inl h
  · exact .inr ⟨h, he e⟩

/-- `FrameEnter`: the producer moves to `-fs` (`one_op_frameEnter_paired`) and `MachEv` enters. -/
theorem enterInv_frameEnter {fs : Nat} {s' : State W} {d' : Int} (hd : d' = -(fs : Int))
    (he : s'.entered = true) : EnterInv fs s' d' := .inr ⟨hd, he⟩

/-- `FrameExit`: from `-fs` (`one_op_frameExit_paired`) by `+fs` (`one_op_frameExit_offset`)
back to `0`. -/
theorem enterInv_frameExit {fs : Nat} {s' : State W} {d d' : Int} (hd : d = -(fs : Int))
    (hd' : d + fs = d') : EnterInv fs s' d' := .inl (by omega)

/-- A segment that starts at a cut label: the producer starts it at the offset the previous
segment's `Edge` ended at (`push_edge_offset`), in the same machine state. -/
theorem EnterInv.edge {fs : Nat} {s : State W} {d d' : Int} (inv : EnterInv fs s d)
    (hd : d = d') : EnterInv fs s d' := hd ▸ inv

/-- **At a collecting boundary of a function that saves CSRs**: (a) gives `d ≠ 0`, so the
activation is entered and the producer's offset is the frame (SP = `spEntry - fs`, `PinInv`). -/
theorem EnterInv.boundary_framed {fs : Nat} {s : State W} {d : Int} (inv : EnterInv fs s d)
    (hd : d ≠ 0) : d = -(fs : Int) ∧ s.entered = true := by
  rcases inv with h | h
  · exact absurd h hd
  · exact h

/-! ## `MachEv`: who sets and clears `entered` -/

section
variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- No local `MachStep` runs a `FrameEnter` or a `FrameExit` (they are `MachEv` edges only). -/
theorem machStep_not_frame {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m')
    {frame : U32} (hop : ops[m.pc]? = some (.FrameEnter frame) ∨
      ops[m.pc]? = some (.FrameExit frame)) : False := by
  rcases hop with hop | hop <;> cases h <;> simp_all

/-- **A step at a `FrameEnter` enters the activation** (`frameNop` / `frameEnter`). -/
theorem entered_of_frameEnter {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') {frame : U32}
    (hop : prog.opAt s.func s.m.pc = some (.FrameEnter frame)) : s'.entered = true := by
  cases h with
  | localOp _ hops hstep _ =>
    exfalso
    unfold Prog.opAt at hop
    rw [hops] at hop
    exact machStep_not_frame hstep (.inl hop)
  | rtCall _ hc _ _ =>
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    cases hc
  | callFunc _ h1 => rw [hop] at h1 <;> cases h1
  | callInd _ h1 => rw [hop] at h1 <;> cases h1
  | ret _ h1 => rw [hop] at h1 <;> cases h1
  | retTop _ h1 => rw [hop] at h1 <;> cases h1
  | tailFunc _ h1 => rw [hop] at h1 <;> cases h1
  | tailInd _ h1 => rw [hop] at h1 <;> cases h1
  | xret _ h1 => rw [hop] at h1 <;> cases h1
  | xretTop _ h1 => rw [hop] at h1 <;> cases h1
  | callXret _ h1 => rw [hop] at h1 <;> cases h1
  | frameNop => rfl
  | frameEnter => rfl
  | frameExit _ h1 => rw [hop] at h1 <;> cases h1
  | trap _ h1 => rw [hop] at h1 <;> cases h1
  | jumpTable _ h1 => rw [hop] at h1 <;> cases h1

/-- **`entered` is cleared only by leaving the activation**: from an entered state, a step stays
entered, or lands at op 0 (a call or tail jump into a function entry, a restart), or stops (a
return to the boot trampoline, a fault). Returns re-enter the caller (`entered := true`). -/
theorem entered_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (he : s.entered = true) :
    s'.entered = true ∨ s'.m.pc = 0 ∨ s'.outcome ≠ .running := by
  cases h with
  | localOp => exact .inl he
  | rtCall _ _ _ hr =>
    unfold RowSat at hr
    obtain ⟨hres, -⟩ := hr
    revert hres
    cases (tbl.row _).resumes with
    | next => intro hres; exact .inl (hres.2.2.2.1.trans he)
    | poll => intro hres; exact .inl (hres.2.2.2.1.trans he)
    | restart => intro hres; exact .inr (.inl hres.1)
  | callFunc _ _ _ _ _ hp => exact .inr (.inl hp.2.2.2.1)
  | callInd _ _ _ _ _ hp hx => exact .inr (.inl (hx.2.2.2.1.trans hp.2.2.2.1))
  | ret => exact .inl rfl
  | retTop => exact .inr (.inr (by simp))
  | tailFunc _ _ _ _ hp => exact .inr (.inl hp.2.2.1)
  | tailInd _ _ _ _ hp hx => exact .inr (.inl (hx.2.2.2.1.trans hp.2.2.1))
  | xret => exact .inl rfl
  | xretTop => exact .inr (.inr (by simp))
  | callXret => exact .inl he
  | frameNop => exact .inl rfl
  | frameEnter => exact .inl rfl
  | frameExit => exact .inl he
  | trap => exact .inr (.inr (by simp))
  | jumpTable => exact .inl he

/-- **One op of a segment** (P4's `segSound_step`, one `one_op` call `c`: offset `d = c.sp`
before, `d' = c.sp'` after, `s → s'` the op's machine step). Dispatches on the op: a
`FrameEnter` moves the producer to `-fs` and enters (`frE`, `entered_of_frameEnter`); a
`FrameExit` goes from `-fs` by `+fs` (`frX`); any other op keeps the offset (`other`) and keeps
`entered` (`entered_step`), unless it lands at op `0`, where the producer's offset is `0`
(`cont`: the edge-offset check, block `0` at offset `0`), or stops (`cont`: the segment runs on). -/
theorem enterInv_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') {fs : Nat} {d d' : Int}
    (inv : EnterInv fs s d)
    (frE : ∀ f, prog.opAt s.func s.m.pc = some (.FrameEnter f) → d' = -(fs : Int))
    (frX : ∀ f, prog.opAt s.func s.m.pc = some (.FrameExit f) → d = -(fs : Int) ∧ d + fs = d')
    (other : (∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameEnter f)) →
      (∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameExit f)) → d' = d)
    (cont : s'.outcome = .running ∧ (s'.m.pc = 0 → d' = 0)) :
    EnterInv fs s' d' := by
  by_cases hE : ∃ f, prog.opAt s.func s.m.pc = some (.FrameEnter f)
  · obtain ⟨f, hf⟩ := hE
    exact enterInv_frameEnter (frE f hf) (entered_of_frameEnter h hf)
  by_cases hX : ∃ f, prog.opAt s.func s.m.pc = some (.FrameExit f)
  · obtain ⟨f, hf⟩ := hX
    obtain ⟨h1, h2⟩ := frX f hf
    exact enterInv_frameExit h1 h2
  have hd : d' = d := other (fun f hf => hE ⟨f, hf⟩) (fun f hf => hX ⟨f, hf⟩)
  by_cases h0 : d' = 0
  · exact .inl h0
  rcases inv with h1 | ⟨h1, he⟩
  · exact absurd (hd.trans h1) h0
  rcases entered_step h he with e | e | e
  · exact .inr ⟨hd.trans h1, e⟩
  · exact absurd (cont.2 e) h0
  · exact absurd cont.1 e

/-- A step absorbed between two calls (a cut `Label`, a non-splitting `Jmp`: `Follows`) keeps the
offset and the machine state. -/
theorem EnterInv.absorb {fs : Nat} {s : State W} {d d' : Int} (inv : EnterInv fs s d)
    (hd : d' = d) : EnterInv fs s d' := hd ▸ inv

end

end BeamcProofs.RouteB.E2
