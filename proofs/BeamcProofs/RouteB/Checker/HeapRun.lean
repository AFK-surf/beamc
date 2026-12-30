import BeamcProofs.Refine.RunsOfBoundaries
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.OffKeep

/-!
# The heap register along a run (HEAP-RUN; LV)

The arms of `CutWhole.StepW` ask, at the machine state of their position, for `Separated` and for a word-aligned heap
register (`EdgeArm.plain_edge`'s `sep` / `al8`, `CallArm`'s `sep`). Neither is a fact of one position: both hold of
every state a run from the boot reaches.

* `HeapHere`: the two facts; `heapHere_step`: a `MachEv` step keeps them. A runtime row does by its contract (`RowSat`:
  R-RT-SEPARATED, HEAP-ALIGN); every other edge keeps `proc`, the stack bounds and the `ctx.heap_limit` word
  (`StepWritesKeep`), so only a move of the heap register itself is owed (`HeapMoves`): the walk's `heap_bump_ok`.
* `reach_knot`: how a fact that the walk owes of every reachable state is proved, when following a run already needs it.
  `Followed` is stated for every run, a finite one too, and its step obligation reads the states before the last one
  only. So the fact at the end of a path of `n` steps comes from the run that is that path, followed with the fact at
  the states before: induction on `n`. K2's `RunGuard.runInv` (`WalkFacts` of every reachable state) and P1's
  `RunSites` (`FrInv` at a call's state) are read off the same way.
-/

namespace BeamcProofs.RouteB.Checker.HeapRun

open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.Top
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- **The heap register of a state on a run**: between the young generation's start and the heap limit, with the
regions apart (`Separated`), and word-aligned. -/
structure HeapHere (arch : Arch) (abi : Abi) (s : State W) : Prop where
  sep : Separated arch abi s
  al8 : (s.m.regs arch.heapReg).toNat % 8 = 0

/-- **What is owed of a step that is no runtime row**: it keeps the heap register, or advances it monotonically
to an aligned word at or below the heap limit (so unallocated `[heapReg, heapLimit)` stays `ctxAddrs`-clean). -/
def HeapMoves (arch : Arch) (abi : Abi) (s s' : State W) : Prop :=
  s'.m.regs arch.heapReg = s.m.regs arch.heapReg ∨
    ((s.m.regs arch.heapReg).toNat ≤ (s'.m.regs arch.heapReg).toNat ∧
      (s'.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat ∧
      (s'.m.regs arch.heapReg).toNat % 8 = 0)

/-- `HeapHere` reads the stack bounds, `ctxAddr`, `youngLo`, the `ctx.heap_limit` word and the heap register. -/
theorem HeapHere.congr {s s' : State W} (h : HeapHere arch abi s) (proc : s'.proc = s.proc)
    (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit) (mv : HeapMoves arch abi s s') :
    HeapHere arch abi s' := by
  obtain ⟨⟨h1, h2, h3, h4, h6, h7⟩, h5⟩ := h
  have b : (s.m.regs arch.heapReg).toNat ≤ (s'.m.regs arch.heapReg).toNat ∧
      (s'.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat ∧
      (s'.m.regs arch.heapReg).toNat % 8 = 0 := by
    rcases mv with e | h
    · rw [e]; exact ⟨le_rfl, h1, h5⟩
    · exact h
  refine ⟨⟨?_, ?_, ?_, ?_, by rw [hl]; exact h6, fun a ha hlim => ?_⟩, b.2.2⟩
  · rw [hl]; exact b.2.1
  · rw [proc, lo, top, hl]; exact h2
  · rw [proc, lo, top, hl]; exact h3
  · rw [proc]; exact h4.trans b.1
  · rw [proc]; exact h7 a (by rwa [proc] at ha) (by rwa [← hl])

/-- **A step keeps `HeapHere`.** -/
theorem heapHere_step {s s' : State W} {tr : Trace} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s)
    (mv : (¬ ∃ c, RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s') → HeapMoves arch abi s s')
    (H : HeapHere arch abi s) : HeapHere arch abi s' := by
  by_cases row : ∃ c, RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s'
  · obtain ⟨_, hrow⟩ := row
    unfold RowSat at hrow
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -, -, hsep, -, -, -, -, -, hal⟩ := hrow
    exact ⟨hsep H.sep, hal H.al8⟩
  · rcases machEvStep_frame h w with hr | ⟨proc, lo, top, keep⟩
    · exact absurd hr row
    · exact H.congr proc lo top (heapLimit_keep proc keep) (mv row)

/-- At the boot (`al8`: `BootEntered.hpAlign`). -/
theorem heapHere_init {f : Nat} {s0 : State W} (init : Init arch abi prog f s0)
    (al8 : (s0.m.regs arch.heapReg).toNat % 8 = 0) : HeapHere arch abi s0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sep, -⟩ := init
  exact ⟨sep, al8⟩

/-- A state at position `k` of a run is reached by a path of `k` steps. -/
theorem path_traj {T : Type} {edge : T → Trace → T → Prop} {s0 : T} (τ : Traj edge s0) :
    ∀ k, InLen τ.len k → ∃ tr, RelSeg edge s0 k tr (τ.st k)
  | 0, _ => ⟨[], by rw [τ.start]; exact .nil s0⟩
  | k + 1, h => by
    obtain ⟨tr, p⟩ := path_traj τ k (h.le (Nat.le_succ k))
    exact ⟨_, p.append (.cons (τ.step k h) (.nil _))⟩

/-- **The knot of the run facts**: what holds at the last state of every finite run, given that it holds at the states
before it, holds of every reachable state. `h` is where the run is followed (`Followed`). -/
theorem reach_knot {T : Type} {edge : T → Trace → T → Prop} {s0 : T} {Q : T → Prop}
    (h : ∀ (τ : Traj edge s0) n, τ.len = some n → (∀ k, k < n → Q (τ.st k)) → Q (τ.st n)) :
    ∀ n tr t, RelSeg edge s0 n tr t → Q t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro tr t p
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj p
    refine h τ n hl fun k hk => ?_
    obtain ⟨tr', p'⟩ := path_traj τ k (fun m e => by rw [hl] at e; cases e; exact Nat.le_of_lt hk)
    exact ih k hk tr' _ p'

/-- **`HeapHere` of every state a run from `s0` reaches.** `step`: at the last step of a finite run, with `HeapHere` at
every state before it (so the run can be followed there), the step's writes keep the words `OffKeep` names and, unless
a runtime row ran, it moved the heap register as the walk's writes do (`HeapWalk.heapMoves_iter`). -/
theorem heapHere_reach {s0 : State W} (h0 : HeapHere arch abi s0)
    (step : ∀ (τ : Traj (MachEvStep arch abi prog tbl runtime) s0) n, τ.len = some (n + 1) →
      (∀ k, k ≤ n → HeapHere arch abi (τ.st k)) →
      StepWritesKeep arch abi prog (τ.st n) ∧
        ((¬ ∃ c, RowSat arch abi prog runtime tbl.signals (tbl.row c) (τ.st n) (τ.ev n) (τ.st (n + 1))) →
          HeapMoves arch abi (τ.st n) (τ.st (n + 1)))) :
    ∀ n tr t, RelSeg (MachEvStep arch abi prog tbl runtime) s0 n tr t → HeapHere arch abi t := by
  refine reach_knot fun τ n hl before => ?_
  cases n with
  | zero => rw [τ.start]; exact h0
  | succ n =>
    have hin : InLen τ.len (n + 1) := fun m e => by rw [hl] at e; cases e; exact le_rfl
    obtain ⟨w, mv⟩ := step τ n hl fun k hk => before k (Nat.lt_succ_of_le hk)
    exact heapHere_step (τ.step n hin) w mv (before n (Nat.lt_succ_self n))

end BeamcProofs.RouteB.Checker.HeapRun
