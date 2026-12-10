import BeamcProofs.SsaSym.ExecCongrReloc
import BeamcProofs.Opt.FullPassSound.ExtSteps

/-!
# Relocated frames: activations of the functions an edit does not touch (X1)

A function edit (`FunctionEdit`) rewrites one function. On the `programExt` domain every other
function may contain extended rows and install handlers, so its activations cannot carry the
reference history (`ActivationHistory`, built on the old lowering). They need none: their rows in
the target are their source rows relocated by the edit's `PcLayout`, so each step of such an
activation agrees with the corresponding target step by `SsaSym.exec_congr_reloc`, extended rows
and handler landings included.

* `RelocatedOutside layout source target inside`: the interface the relocation lemma of the
  `programExt` replacement (E2) discharges. Outside the points `inside` (the edited function),
  every source row is found relocated at `layout`, the row after it stays adjacent, and the
  layout keeps the direction of every jump from it (from the row after it, for a wait); the
  export and closure tables move with the layout. The conditions are per row, so a layout that
  merges rows of a shrinking edited function satisfies them.
* `RelocatedOutside.step`: an activation on a row outside `inside`, all of whose registers agree
  (the empty mask: an untouched activation drops no register), steps in agreement, with the
  masks moved as `StepAgreementAfter` says.

The step needs no reachability or history: it is a property of one row. The callers below it
keep their own masks (`StateAgreement`), so the reference activations of the edited function
and the relocated activations of the others share one stack invariant.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open BeamcProofs.SsaSym (StepAgreementAfter exec_congr_reloc)

variable {World : Type}

/-- The empty mask: an activation of an untouched function compares every register. -/
def keepAll : Nat → Bool := fun _ => false

/-- What the relocation lemma of the replacement (E2) gives for the rows outside the edited
function: they are the source rows relocated by `layout`, operands unchanged. -/
structure RelocatedOutside (layout : PcLayout) (source target : Program) (inside : Point → Prop) :
    Prop where
  exports : target.exports = layout.exports source.exports
  funs : target.funs = layout.closures source.funs
  rows : ∀ {m pc : Nat} {b : Block}, ¬ inside ⟨m, pc⟩ → (source.blocks m)[pc]? = some b →
    (target.blocks m)[layout m pc]? = some (rewriteBlock (layout m) id b)
  adjacent : ∀ {m pc : Nat} {b : Block}, ¬ inside ⟨m, pc⟩ → (source.blocks m)[pc]? = some b →
    layout m (pc + 1) = layout m pc + 1
  /-- Per row, not for the whole module: the layout of the edited function may merge rows when
  it shrinks, so it is only weakly increasing there. -/
  direction : ∀ {m pc : Nat} {b : Block}, ¬ inside ⟨m, pc⟩ → (source.blocks m)[pc]? = some b →
    ∀ q, layout m q ≤ layout m pc ↔ q ≤ pc
  directionNext : ∀ {m pc : Nat} {e : ExtBlock}, ¬ inside ⟨m, pc⟩ →
    (source.blocks m)[pc]? = some (.ext e) → e.waits →
    ∀ q, layout m q ≤ layout m (pc + 1) ↔ q ≤ pc + 1

/-- Under the empty mask every operand reads the same value in both register files. -/
theorem keepAll_read {source target : RegFile} (same : RegistersAgree keepAll source target)
    (operand : Operand) : operand.read target = operand.read source :=
  (same.read fun _ _ => rfl).symm

/-- **X1, one step.** An activation of an untouched function steps in agreement with its
relocated copy. Covers every row kind (`exec_congr_reloc`): ordinary rows, control rows,
extended rows, handler landings in the same frame and in saved callers. -/
theorem RelocatedOutside.step {layout : PcLayout} {source target : Program} {inside : Point → Prop}
    (relocated : RelocatedOutside layout source target inside) (runtime : Runtime World)
    {masks : List (Nat → Bool)} {s t : State World}
    (same : StateAgreement layout keepAll masks s t) (outside : ¬ inside s.frame.point)
    {b : Block} (read : (source.blocks s.currentModule)[s.frame.point.pc]? = some b) :
    StepAgreementAfter layout keepAll masks
      (FullSsa.step runtime source s) (FullSsa.step runtime target t) := by
  have point := same.point
  have module : t.currentModule = s.currentModule := by
    unfold State.currentModule
    rw [point]
    rfl
  have pc : t.frame.point.pc = layout s.currentModule s.frame.point.pc := by
    rw [point]
    rfl
  have outsideAt : ¬ inside ⟨s.currentModule, s.frame.point.pc⟩ := outside
  have targetRow := relocated.rows outsideAt read
  unfold FullSsa.step
  rw [read, module, pc, targetRow]
  exact exec_congr_reloc runtime source target layout relocated.exports relocated.funs same b id
    (fun o _ => keepAll_read same.frame.registers o)
    (relocated.adjacent outsideAt read)
    (relocated.direction outsideAt read)
    (fun ⟨e, isExt, waits⟩ => relocated.directionNext outsideAt (isExt ▸ read) waits)

/-! ## R10 witness for the layout conditions

A concrete layout of the kind E2 produces: the edited function occupies `[a, a + n)` in module
`m₀` and shrinks by `d < n` rows. Its rows merge onto `[a, a + n - d)` (weakly increasing), every
later row moves left by `d`, every other row stays. The three layout conditions of
`RelocatedOutside` hold at every row outside the function, including the row just before it
and the first row after it. (The `rows`, `exports` and `funs` fields are E2's.) -/

/-- The shrinking layout. -/
def shrinkLayout (m₀ a n d : Nat) : PcLayout := fun m pc =>
  if m = m₀ then
    (if pc < a then pc else if pc < a + n then (if pc < a + n - d then pc else a + n - d - 1)
      else pc - d)
  else pc

/-- The edited function's points. -/
def shrinkInside (m₀ a n : Nat) : Point → Prop := fun p => p.modAtom = m₀ ∧ a ≤ p.pc ∧ p.pc < a + n

private theorem shrink_outside {m₀ a n m pc : Nat} (outside : ¬ shrinkInside m₀ a n ⟨m, pc⟩) :
    m ≠ m₀ ∨ pc < a ∨ a + n ≤ pc := by
  simp only [shrinkInside] at outside
  omega

theorem shrinkLayout_adjacent {m₀ a n d : Nat} (shrinks : d < n) {m pc : Nat}
    (outside : ¬ shrinkInside m₀ a n ⟨m, pc⟩) :
    shrinkLayout m₀ a n d m (pc + 1) = shrinkLayout m₀ a n d m pc + 1 := by
  have := shrink_outside outside
  unfold shrinkLayout
  split_ifs <;> omega

theorem shrinkLayout_direction {m₀ a n d : Nat} (shrinks : d < n) {m pc : Nat}
    (outside : ¬ shrinkInside m₀ a n ⟨m, pc⟩) (q : Nat) :
    shrinkLayout m₀ a n d m q ≤ shrinkLayout m₀ a n d m pc ↔ q ≤ pc := by
  have := shrink_outside outside
  unfold shrinkLayout
  split_ifs <;> omega

/-- For a wait row the direction is taken from the row after it, which resumes the same
function, so it is outside too. -/
theorem shrinkLayout_directionNext {m₀ a n d : Nat} (shrinks : d < n) {m pc : Nat}
    (outsideNext : ¬ shrinkInside m₀ a n ⟨m, pc + 1⟩) (q : Nat) :
    shrinkLayout m₀ a n d m q ≤ shrinkLayout m₀ a n d m (pc + 1) ↔ q ≤ pc + 1 :=
  shrinkLayout_direction shrinks outsideNext q

end BeamcProofs.Opt.FullPassSound.Gvn
