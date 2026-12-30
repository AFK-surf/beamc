import BeamcProofs.RouteB.E2.EnterInv

/-!
# `SEGPROD-GROW-UNENTERED` (b), the other direction: at offset 0 the activation is unentered or
saves nothing (#1968's `unentered`)

`EnterInv` keeps only the `entered` direction (`d ≠ 0 → entered`). `GcHome.gc_home_growth` (#1968)
needs the converse at the stack growth, which the producer places at offset `d = 0`: the activation
is not entered, or its function saves no CSR. **`Unent saved s d`: `d = 0 → ¬ s.entered ∨ saved = []`.**

Each step of a segment keeps it (`unent_step`), given the producer's facts for the step's op:
`FrameEnter` leaves a nonzero offset (`one_op_frameEnter_paired`: only the function's own nonzero
frame), every other op but `FrameExit` keeps the offset, and the step is not `FrameExit` or a
return (`FrameExit` is followed only by the path's end, `ends_after_exit`; `Ret` / an `xret` tail
jump end the path). A machine step that sets `entered` from `false` is a `FrameEnter`, a
`FrameExit 0` or a return (`entered_false_step`).
-/

namespace BeamcProofs.RouteB.E2

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **#1968's `unentered` at offset `0`.** -/
def Unent (saved : List Nat) (s : State W) (d : Int) : Prop :=
  d = 0 → s.entered = false ∨ saved = []

section
variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- **`entered` stays `false`** across a step that is not a frame op or a return. -/
theorem entered_false_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (he : s.entered = false)
    (nE : ∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameEnter f))
    (nX : ∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameExit f))
    (nRet : prog.opAt s.func s.m.pc ≠ some .Ret)
    (nT : ∀ r, prog.opAt s.func s.m.pc ≠ some (.TailJmpInd r)) : s'.entered = false := by
  cases h with
  | localOp => exact he
  | rtCall _ _ _ hr =>
    unfold RowSat at hr
    obtain ⟨hres, -⟩ := hr
    revert hres
    cases (tbl.row _).resumes with
    | next => intro hres; exact hres.2.2.2.1.trans he
    | poll => intro hres; exact hres.2.2.2.1.trans he
    | restart => intro hres; exact hres.2.2.1
  | callFunc => rfl
  | callInd => rfl
  | ret _ h1 => exact absurd h1 nRet
  | retTop => exact he
  | tailFunc => rfl
  | tailInd => rfl
  | xret _ h1 => exact absurd h1 (nT _)
  | xretTop => exact he
  | callXret => exact he
  | frameNop _ h1 =>
    rcases h1 with h1 | h1
    · exact absurd h1 (nE _)
    · exact absurd h1 (nX _)
  | frameEnter _ h1 => exact absurd h1 (nE _)
  | frameExit _ h1 => exact absurd h1 (nX _)
  | trap => exact he
  | jumpTable => exact he

/-- **One op of a segment keeps `Unent`** (`d = c.sp`, `d' = c.sp'`): `FrameEnter` leaves a
nonzero offset (`frE`); any other op keeps the offset (`other`); the op is not `FrameExit` and
not a return (`nX` / `nRet` / `nT`: those end the path). -/
theorem unent_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') {saved : List Nat} {d d' : Int}
    (inv : Unent saved s d)
    (frE : ∀ f, prog.opAt s.func s.m.pc = some (.FrameEnter f) → d' ≠ 0)
    (nX : ∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameExit f))
    (nRet : prog.opAt s.func s.m.pc ≠ some .Ret)
    (nT : ∀ r, prog.opAt s.func s.m.pc ≠ some (.TailJmpInd r))
    (other : (∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameEnter f)) → d' = d) :
    Unent saved s' d' := by
  intro hd0
  by_cases hE : ∃ f, prog.opAt s.func s.m.pc = some (.FrameEnter f)
  · obtain ⟨f, hf⟩ := hE
    exact absurd hd0 (frE f hf)
  have nE : ∀ f, prog.opAt s.func s.m.pc ≠ some (.FrameEnter f) := fun f hf => hE ⟨f, hf⟩
  have hd : d = 0 := (other nE).symm.trans hd0
  rcases inv hd with he | hs
  · exact .inl (entered_false_step h he nE nX nRet nT)
  · exact .inr hs

/-- **At the stack growth** (offset `0`): `GcHome.gc_home_growth`'s `unentered`. -/
theorem unentered_of_unent {saved : List Nat} {s : State W} {d : Int} (inv : Unent saved s d)
    (hd : d = 0) : s.entered = false ∨ saved = [] := inv hd

/-- The function entry (`entered = false`). -/
theorem unent_entry {saved : List Nat} {s : State W} (he : s.entered = false) (d : Int) :
    Unent saved s d := fun _ => .inl he

end

end BeamcProofs.RouteB.E2
