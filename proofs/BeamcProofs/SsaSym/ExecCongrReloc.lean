import BeamcProofs.SsaSym.ExecCongr
import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement

/-!
# Group 4, relocated: `exec_congr_reloc`

Route B (LV) relates a source state to a target state by `Gvn.StateAgreement layout omitted
masks`: program points (and the handlers of every frame and saved caller) moved by `layout`,
the active frame's registers compared outside `omitted`, each saved caller's outside its own
mask. The target row is the source row relocated and with its operands rewritten
(`rewriteBlock (layout m) read`).

The proof has three parts and repeats neither the relocation nor the congruence proof:
1. relocation (`exec_relocate`): from the `PcLayout` lemmas of `Opt/FullPassSound/Layout.lean`,
   the target program runs the relocated row from `layout.state s` to `layout.result` of the
   source step;
2. congruence at the same point (`exec_congr_rw`): `layout.state s` and `t` run the row
   relocated by the same map, operands rewritten by `id` and by `read`;
3. the bridge (`stateAgreement_iff`): `StateAgreement layout ω ms s t` is exactly
   `StateRelS` between `layout.state s` and `t`, with the masks as relations.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (RegistersAgree FrameAgreement ContinuationAgreement
  StackAgreement StateAgreement StepAgreement)

theorem registersAgree_regRel (ω : Nat → Bool) : RegRel (RegistersAgree ω) :=
  ⟨RegistersAgree.refl ω, fun _ _ slot o h k keep => by
    dsimp only
    split
    · rfl
    · exact h k keep⟩

/-! ## The bridge -/

theorem frameAgreement_iff {layout : PcLayout} {ω : Nat → Bool} {a c : Frame} :
    FrameAgreement layout ω a c ↔ FrameRel (RegistersAgree ω) (layout.frame a) c := by
  rcases a with ⟨pa, ra, ha, ca⟩
  rcases c with ⟨pc, rc, hc, cc⟩
  constructor
  · rintro ⟨control, regs⟩
    simp only [PcLayout.frame, Frame.mk.injEq] at control
    obtain ⟨hp, -, hh, hcc⟩ := control
    exact frameRel_iff.mpr ⟨regs, hp.symm, hh.symm, hcc.symm⟩
  · intro h
    obtain ⟨regs, hp, hh, hcc⟩ := frameRel_iff.mp h
    refine ⟨?_, regs⟩
    simp only [PcLayout.frame, Frame.mk.injEq] at hp hh hcc ⊢
    exact ⟨hp.symm, trivial, hh.symm, hcc.symm⟩

theorem continuationAgreement_iff {layout : PcLayout} {ω : Nat → Bool} {a c : Continuation} :
    ContinuationAgreement layout ω a c ↔
      ContRel (RegistersAgree ω) (layout.continuation a) c := by
  rw [contRel_iff]
  constructor
  · rintro ⟨frame, hd, hw, hh⟩
    exact ⟨frameAgreement_iff.mp frame, hd.symm, hw.symm, hh.symm⟩
  · rintro ⟨frame, hd, hw, hh⟩
    exact ⟨frameAgreement_iff.mpr frame, hd.symm, hw.symm, hh.symm⟩

theorem stackAgreement_iff {layout : PcLayout} :
    ∀ {masks : List (Nat → Bool)} {xs cs : List Continuation},
      StackAgreement layout masks xs cs ↔
        StackRel (masks.map RegistersAgree) (xs.map layout.continuation) cs
  | [], [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], [], _ :: _ => by constructor <;> intro h <;> cases h
  | [], _ :: _, _ => by constructor <;> intro h <;> cases h
  | _ :: _, [], _ => by constructor <;> intro h <;> cases h
  | _ :: _, _ :: _, [] => by constructor <;> intro h <;> cases h
  | ω :: masks, a :: xs, c :: cs => by
    constructor
    · intro h
      cases h with
      | cons head rest =>
        exact .cons (registersAgree_regRel ω) (continuationAgreement_iff.mp head)
          (stackAgreement_iff.mp rest)
    · intro h
      cases h with
      | cons _ head rest =>
        exact .cons (continuationAgreement_iff.mpr head) (stackAgreement_iff.mpr rest)

theorem stateAgreement_iff {layout : PcLayout} {ω : Nat → Bool} {masks : List (Nat → Bool)}
    {s t : State World} :
    StateAgreement layout ω masks s t ↔
      StateRelS (RegistersAgree ω) (masks.map RegistersAgree) (layout.state s) t := by
  constructor
  · rintro ⟨frame, callers, process⟩
    exact ⟨process.symm, frameAgreement_iff.mp frame, stackAgreement_iff.mp callers⟩
  · rintro ⟨process, frame, callers⟩
    exact ⟨frameAgreement_iff.mpr frame, stackAgreement_iff.mpr callers, process.symm⟩

theorem stepAgreement_of_stepRel {layout : PcLayout} {ω : Nat → Bool}
    {masks : List (Nat → Bool)} {x y : TracedStep (State World)}
    (h : StepRel (StateRelS (RegistersAgree ω) (masks.map RegistersAgree)) (layout.result x) y) :
    StepAgreement layout ω masks x y := by
  cases x <;> cases y <;> simp only [PcLayout.result, StepRel] at h
  case next.next =>
    obtain ⟨rfl, h⟩ := h
    exact .next (stateAgreement_iff.mpr h)
  case done.done =>
    obtain ⟨rfl, rfl⟩ := h
    exact .done _ _
  case blocked.blocked =>
    obtain ⟨rfl, h⟩ := h
    exact .blocked (stateAgreement_iff.mpr h)
  case stuck.stuck => exact .stuck

/-! ## The conclusion -/

/-- How the masks move with one row (LV's four conventions). The stack is unchanged: the same
masks (`same`, also for `done` and `stuck`, whose results are equal). A kept call: the caller
is saved with its mask and the callee may take any (`call`, `StateAgreement.enterCall`). A
tail call: the callee may take any mask (`tail`). A return, or an exception unwinding to a
saved caller: the run continues in the `k`-th saved caller with its mask and the callers after
it (`pop`; `k = 0` is `StateAgreement.returnValues`). -/
inductive StepAgreementAfter (layout : PcLayout) (omitted : Nat → Bool)
    (masks : List (Nat → Bool)) (x y : TracedStep (State World)) : Prop
  | same : StepAgreement layout omitted masks x y → StepAgreementAfter layout omitted masks x y
  | call : (∀ callee, StepAgreement layout callee (omitted :: masks) x y) →
      StepAgreementAfter layout omitted masks x y
  | tail : (∀ callee, StepAgreement layout callee masks x y) →
      StepAgreementAfter layout omitted masks x y
  | pop (k : Nat) {mask : Nat → Bool} {rest : List (Nat → Bool)} :
      masks.drop k = mask :: rest → StepAgreement layout mask rest x y →
      StepAgreementAfter layout omitted masks x y

theorem stepAgreementAfter_of_after {layout : PcLayout} {ω : Nat → Bool}
    {masks : List (Nat → Bool)} {x y : TracedStep (State World)}
    (h : After (RegistersAgree ω) (masks.map RegistersAgree) (layout.result x) y) :
    StepAgreementAfter layout ω masks x y := by
  cases h with
  | same h => exact .same (stepAgreement_of_stepRel h)
  | call h =>
    exact .call fun callee => stepAgreement_of_stepRel (masks := ω :: masks)
      (h _ (registersAgree_regRel callee))
  | tail h => exact .tail fun callee => stepAgreement_of_stepRel (h _ (registersAgree_regRel callee))
  | pop k drop h =>
    rw [← List.map_drop] at drop
    cases hd : masks.drop k with
    | nil => rw [hd] at drop; cases drop
    | cons mask rest =>
      rw [hd, List.map_cons, List.cons.injEq] at drop
      obtain ⟨rfl, rfl⟩ := drop
      exact .pop k hd (stepAgreement_of_stepRel h)

/-! ## Relocation -/

/-- The relocated row (operands not rewritten) runs from the relocated state to the relocated
result: the `PcLayout` lemmas of `Opt/FullPassSound/Layout.lean`, one per row kind. -/
theorem exec_relocate (runtime : Runtime World) (source target : Program) (layout : PcLayout)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs) (s : State World) (b : Block)
    (adjacent : layout s.currentModule (s.frame.point.pc + 1) =
      layout s.currentModule s.frame.point.pc + 1)
    (direction : ∀ pc, layout s.currentModule pc ≤ layout s.currentModule s.frame.point.pc ↔
      pc ≤ s.frame.point.pc)
    (directionNext : (∃ e, b = .ext e ∧ e.waits) → ∀ pc,
      layout s.currentModule pc ≤ layout s.currentModule (s.frame.point.pc + 1) ↔
        pc ≤ s.frame.point.pc + 1) :
    exec runtime target (layout.state s) (rewriteBlock (layout s.currentModule) id b) =
      layout.result (exec runtime source s b) := by
  cases b with
  | prim body =>
    exact layout.execPrim runtime s body id (by simp only [List.map_id]; rfl) adjacent
      fun target _ => direction target
  | control term =>
    exact layout.execControl runtime source target s term id exports funs (fun _ _ => rfl)
      adjacent direction
  | ext body =>
    exact layout.execExt runtime source target s body id exports funs (fun _ _ => rfl)
      adjacent direction fun waits => directionNext ⟨body, rfl, waits⟩

/-! ## The theorem -/

/-- **Relocated congruence (Route B).** A source state and a target state in
`Gvn.StateAgreement layout omitted masks` run a source row and its relocated, rewritten copy
(`rewriteBlock (layout m) read`). If every rewritten operand reads in the target the value the
original reads in the source, and the layout keeps the row's successor adjacent and the
direction of every jump from it (from the row after it for a wait), the results agree with
the masks moved as `StepAgreementAfter` says. Covers ordinary rows, every control row and every
`ext` row; handler landings in the same frame and in saved callers included. -/
theorem exec_congr_reloc (runtime : Runtime World) (source target : Program) (layout : PcLayout)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    {omitted : Nat → Bool} {masks : List (Nat → Bool)} {s t : State World}
    (same : StateAgreement layout omitted masks s t)
    (b : Block) (read : Operand → Operand)
    (reads : ∀ o ∈ blockReads b, (read o).read t.frame.regs = o.read s.frame.regs)
    (adjacent : layout s.currentModule (s.frame.point.pc + 1) =
      layout s.currentModule s.frame.point.pc + 1)
    (direction : ∀ pc, layout s.currentModule pc ≤ layout s.currentModule s.frame.point.pc ↔
      pc ≤ s.frame.point.pc)
    (directionNext : (∃ e, b = .ext e ∧ e.waits) → ∀ pc,
      layout s.currentModule pc ≤ layout s.currentModule (s.frame.point.pc + 1) ↔
        pc ≤ s.frame.point.pc + 1) :
    StepAgreementAfter layout omitted masks
      (exec runtime source s b) (exec runtime target t (rewriteBlock (layout s.currentModule) read b)) := by
  have congr := exec_congr_rw (registersAgree_regRel omitted) runtime target
    (layout s.currentModule) id read b (stateAgreement_iff.mp same)
    fun o m => (reads o m).symm
  rw [exec_relocate runtime source target layout exports funs s b adjacent direction
    directionNext] at congr
  exact stepAgreementAfter_of_after congr

/-! ## One machine step -/

/-- The target state of `StateAgreement` sits at the relocated point of the source state. -/
theorem stateAgreement_point {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {s t : State World}
    (same : StateAgreement layout omitted masks s t) :
    t.frame.point = layout.point s.frame.point := by
  obtain ⟨_, frame, _⟩ := stateAgreement_iff.mp same
  exact ((frameRel_iff.mp frame).2.1).symm

/-- **Relocated congruence of a machine step.** If the target program holds, at the relocated
point, the source row relocated and rewritten, then one `FullSsa.step` of each side agrees as in
`exec_congr_reloc`. The programs are arbitrary: in particular `CoreToFullSsa.programExt`
outputs, extended rows included. -/
theorem step_congr_reloc (runtime : Runtime World) (source target : Program) (layout : PcLayout)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    {omitted : Nat → Bool} {masks : List (Nat → Bool)} {s t : State World}
    (same : StateAgreement layout omitted masks s t)
    (b : Block) (fetched : (source.blocks s.currentModule)[s.frame.point.pc]? = some b)
    (read : Operand → Operand)
    (placed : (target.blocks s.currentModule)[layout s.currentModule s.frame.point.pc]? =
      some (rewriteBlock (layout s.currentModule) read b))
    (reads : ∀ o ∈ blockReads b, (read o).read t.frame.regs = o.read s.frame.regs)
    (adjacent : layout s.currentModule (s.frame.point.pc + 1) =
      layout s.currentModule s.frame.point.pc + 1)
    (direction : ∀ pc, layout s.currentModule pc ≤ layout s.currentModule s.frame.point.pc ↔
      pc ≤ s.frame.point.pc)
    (directionNext : (∃ e, b = .ext e ∧ e.waits) → ∀ pc,
      layout s.currentModule pc ≤ layout s.currentModule (s.frame.point.pc + 1) ↔
        pc ≤ s.frame.point.pc + 1) :
    StepAgreementAfter layout omitted masks (step runtime source s) (step runtime target t) := by
  have point := stateAgreement_point same
  have module : t.currentModule = s.currentModule := by
    simp only [State.currentModule, point, PcLayout.point]
  have pc : t.frame.point.pc = layout s.currentModule s.frame.point.pc := by
    simp only [State.currentModule, point, PcLayout.point]
  unfold step
  rw [fetched, module, pc, placed]
  exact exec_congr_reloc runtime source target layout exports funs same b read reads adjacent
    direction directionNext

/-! ## The layout premises are satisfiable (R10)

The premises on `layout` (`adjacent`, `direction`, `directionNext`) hold for the identity layout
at every state and row, so `exec_congr_reloc` / `step_congr_reloc` are not vacuous. -/

theorem identity_layout_premises (m pc : Nat) :
    (fun (_ : Nat) (p : Nat) => p) m (pc + 1) = (fun (_ : Nat) (p : Nat) => p) m pc + 1 ∧
      (∀ q, (fun (_ : Nat) (p : Nat) => p) m q ≤ (fun (_ : Nat) (p : Nat) => p) m pc ↔ q ≤ pc) ∧
      (∀ q, (fun (_ : Nat) (p : Nat) => p) m q ≤ (fun (_ : Nat) (p : Nat) => p) m (pc + 1) ↔
        q ≤ pc + 1) :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end BeamcProofs.SsaSym
