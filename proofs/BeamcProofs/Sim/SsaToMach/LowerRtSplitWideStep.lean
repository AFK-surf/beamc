/-
L1 part 2: the chained program `T` refines the padded program `U` (`split_wide_ops`).

`T` and `U` have the same layout. Outside the chains their rows are the same and the two runs
are related by `LiveStep.StateRel` over `U`'s liveness (`live_step`). Inside a chain the relation
is anchored at the chain's first row: the anchor states are related by `StateRel`, `T` has run
the first `i` chain rows successfully and `U` the same number of padding rows (and the wide row
once `i > w`). A failure at chain row `i ≤ w` is matched by `U` running its padding up to the wide
row, which fails the same way (`Chain.Contract.before`); past `w` no row fails and the chain ends
with the wide row's results (`Chain.Contract.after`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChain

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Step

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append ProgramReachable
  Segment StutteringSimulation)
open BeamcProofs.Opt.FullPassSound.Gvn (NoReferenceHandlers)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics (ProgLive)
open BeamcProofs.Top (SafeFrom resumeStep)
open Chain

variable {World : Type}

/-- A chain of `T` at rows `a, …, a + n - 1` of module `m`, against `U`'s wide row at `a + w`. -/
structure ChainSite where
  m : Nat
  a : Nat
  rows : List PrimBlock
  w : Nat
  wide : PrimBlock
  fresh : Nat → Prop

def ChainSite.InRange (c : ChainSite) (pt : FullMachine.Point) : Prop :=
  pt.modAtom = c.m ∧ c.a ≤ pt.pc ∧ pt.pc < c.a + c.rows.length

def ChainSite.Interior (c : ChainSite) (pt : FullMachine.Point) : Prop :=
  pt.modAtom = c.m ∧ c.a < pt.pc ∧ pt.pc < c.a + c.rows.length

/-- `U`'s row `i` of the chain. -/
def ChainSite.uRow (c : ChainSite) (i : Nat) : PrimBlock := if i = c.w then c.wide else hc0

/-- What the simulation needs of the two programs. -/
structure SplitCode (runtime : Runtime World) (core : ssa.SsaProgram) (T U : FullSsa.Program)
    (chains : ChainSite → Prop) : Prop where
  exports : T.exports = U.exports
  funs : T.funs = U.funs
  shared : ∀ m pc, (∀ c, chains c → ¬ c.InRange ⟨m, pc⟩) → (T.blocks m)[pc]? = (U.blocks m)[pc]?
  tRow : ∀ c, chains c → ∀ i (h : i < c.rows.length), (T.blocks c.m)[c.a + i]? = some (.prim c.rows[i])
  uRowAt : ∀ c, chains c → ∀ i < c.rows.length, (U.blocks c.m)[c.a + i]? = some (.prim (c.uRow i))
  disjoint : ∀ c c', chains c → chains c' → ∀ pt, c.InRange pt → c'.InRange pt → c = c'
  contract : ∀ c, chains c → Contract runtime c.m c.rows c.w c.wide c.fresh
  rowsFail : ∀ c, chains c → ∀ i (h : i < c.rows.length), c.rows[i].failBlock = c.wide.failBlock
  failOk : ∀ c tg, chains c → c.wide.failBlock = some tg → ∀ c', chains c' → ¬ c'.Interior ⟨c.m, tg⟩
  liveReads : ∀ c, chains c → ∀ o ∈ c.wide.args, ∀ k, o = .param (k + 1) →
    ProgLive core ⟨c.m, c.a⟩ k
  liveExit : ∀ c, chains c → ∀ r, ProgLive core ⟨c.m, c.a + c.rows.length⟩ r →
    ¬ c.fresh r ∧ (r ∈ c.wide.replacements ∨ ProgLive core ⟨c.m, c.a⟩ r)
  liveFail : ∀ c tg, chains c → c.wide.failBlock = some tg → ∀ r, ProgLive core ⟨c.m, tg⟩ r →
    ¬ c.fresh r ∧ ProgLive core ⟨c.m, c.a⟩ r
  /-- `U` enters the interior of a chain only from inside that chain. -/
  entry : ∀ u u' tr, ProgramReachable runtime U u →
    (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
    ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point

/-- `s` moved to `pc` of its module with registers `regs` and process `p`. -/
def place (s : State World) (pc : Nat) (regs : RegFile) (p : Process World) : State World :=
  { s with frame := { s.frame with point := { s.frame.point with pc }, regs }, process := p }

theorem place_point (s : State World) (pc : Nat) (regs : RegFile) (p : Process World) :
    (place s pc regs p).frame.point = { s.frame.point with pc } := rfl

theorem place_advance (s : State World) (pc : Nat) (regs regs' : RegFile) (p p' : Process World) :
    ({ place s pc regs p with process := p' }.advance.withRegs regs') = place s (pc + 1) regs' p' := rfl

theorem place_self (s : State World) : place s s.frame.point.pc s.frame.regs s.process = s := rfl

theorem place_place (s : State World) (pc pc' : Nat) (regs regs' : RegFile) (p p' : Process World) :
    place (place s pc regs p) pc' regs' p' = place s pc' regs' p' := rfl

theorem erase_gc : eraseInternalEvents [Event.evGcSafepoint 0] = [] := rfl

/-- A primitive row at a placed state. -/
theorem step_place (runtime : Runtime World) {P : FullSsa.Program} (s : State World) (pc : Nat)
    (regs : RegFile) (p : Process World) {b : PrimBlock}
    (hb : (P.blocks s.frame.point.modAtom)[pc]? = some (.prim b)) :
    FullSsa.step runtime P (place s pc regs p) =
      match primStep runtime s.frame.point.modAtom b regs p with
      | .ok regs' p' tr => .next tr (place s (pc + 1) regs' p')
      | .fail e p' tr => (failTransition runtime (place s pc regs p') b e).prepend tr
      | .stuck => .stuck := by
  unfold FullSsa.step
  simp only [State.currentModule, place_point]
  rw [hb]
  simp only [exec]
  rw [execPrim_eq]
  rfl

theorem quiet_place {s : State World} (q : NoReferenceHandlers s) (pc : Nat) (regs : RegFile)
    (p : Process World) : NoReferenceHandlers (place s pc regs p) := q

/-- The point after a jump. -/
theorem jump_point {runtime : Runtime World} {s s' : State World} {target : Nat} {tr : Trace}
    (h : jump runtime s target = .next tr s') : s'.frame.point = { s.frame.point with pc := target } := by
  unfold jump at h
  split at h
  · cases h; rfl
  · cases h; rfl

theorem jump_next (runtime : Runtime World) (s : State World) (target : Nat) :
    ∃ tr s', jump runtime s target = .next tr s' := by
  unfold jump
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

section
variable {runtime : Runtime World} {core : ssa.SsaProgram} {T U : FullSsa.Program}
  {chains : ChainSite → Prop}

/-- `U` runs its padding rows from chain row `i` up to the wide row `w`. -/
theorem padding_segment (code : SplitCode runtime core T U chains) {c : ChainSite} (hc : chains c)
    (s : State World) (hs : s.frame.point.modAtom = c.m) (regs : RegFile) (p : Process World) :
    ∀ d i, i + d = c.w → ∃ tr, eraseInternalEvents tr = [] ∧
      Segment (FullSsa.step runtime U) (place s (c.a + i) regs p) d tr (place s (c.a + c.w) regs p)
  | 0, i, h => ⟨[], rfl, by rw [← h, Nat.add_zero]; exact .nil _⟩
  | d + 1, i, h => by
    have wLt := (code.contract c hc).w_lt
    have row := code.uRowAt c hc i (by omega)
    have notWide : c.uRow i = hc0 := by simp [ChainSite.uRow]; omega
    rw [← hs, notWide] at row
    have step : FullSsa.step runtime U (place s (c.a + i) regs p) =
        .next [.evGcSafepoint 0] (place s (c.a + (i + 1)) regs p) := by
      rw [step_place runtime s _ regs p row, hc0_step]
      rfl
    obtain ⟨tr, erased, seg⟩ := padding_segment code hc s hs regs p d (i + 1) (by omega)
    exact ⟨[.evGcSafepoint 0] ++ tr, by rw [eraseInternalEvents_append, erased]; rfl, .cons step seg⟩

/-- Inside chain `c` at row `i`, anchored at `t0` / `u0` on the chain's first row. -/
structure Inside (runtime : Runtime World) (c : ChainSite) (i : Nat) (t0 u0 t u : State World) :
    Prop where
  t0At : t0.frame.point = ⟨c.m, c.a⟩
  u0At : u0.frame.point = ⟨c.m, c.a⟩
  lt : i < c.rows.length
  tState : ∃ regs p, Prefix runtime c.m c.rows i t0.frame.regs t0.process regs p ∧
    t = place t0 (c.a + i) regs p
  uBefore : i ≤ c.w → u = place u0 (c.a + i) u0.frame.regs u0.process
  uAfter : c.w < i → ∃ regs p tr, primStep runtime c.m c.wide u0.frame.regs u0.process = .ok regs p tr ∧
    u = place u0 (c.a + i) regs p

/-- The simulation relation (target `t` of `T`, source `u` of `U`). -/
def Related (runtime : Runtime World) (core : ssa.SsaProgram) (U : FullSsa.Program)
    (chains : ChainSite → Prop) (t u : State World) : Prop :=
  ProgramReachable runtime U u ∧ SafeFrom (FullSsa.step runtime U) u ∧
    ((StateRel core u t ∧ ∀ c, chains c → ¬ c.Interior t.frame.point) ∨
      ∃ c i t0 u0, chains c ∧ StateRel core u0 t0 ∧ ProgramReachable runtime U u0 ∧
        Inside runtime c i t0 u0 t u)

/-- How `U` matches one step of `T` from related states. -/
def Match (runtime : Runtime World) (core : ssa.SsaProgram) (U : FullSsa.Program)
    (chains : ChainSite → Prop) (u : State World) : TracedStep (State World) → Prop
  | .next tr t' => ∃ k trU u', 0 < k ∧ Segment (FullSsa.step runtime U) u k trU u' ∧
      Related runtime core U chains t' u' ∧ eraseInternalEvents trU = eraseInternalEvents tr
  | .done tr final => ∃ k before last u', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .done last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .blocked tr t' => ∃ k before last u' u'', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .blocked last u'' ∧ Related runtime core U chains t' u'' ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .stuck => ∃ k tr u', Segment (FullSsa.step runtime U) u k tr u' ∧ FullSsa.step runtime U u' = .stuck

/-- A jump depends on the code point only through the backward test. -/
theorem jump_atPc (runtime : Runtime World) (s : State World) (x y target : Nat)
    (same : target ≤ x ↔ target ≤ y) :
    jump runtime (s.atPc x) target = jump runtime (s.atPc y) target := by
  unfold jump
  by_cases h : target ≤ x
  · have h' := same.mp h
    simp [State.atPc, h, h', charge_eq]
  · have h' : ¬ target ≤ y := fun h' => h (same.mpr h')
    simp [State.atPc, h, h']

/-- A point just past a chain is not inside another chain. -/
theorem exit_not_interior {chains : ChainSite → Prop}
    (disjoint : ∀ c c', chains c → chains c' → ∀ pt, c.InRange pt → c'.InRange pt → c = c')
    {c : ChainSite} (hc : chains c) (pos : 0 < c.rows.length) :
    ∀ c', chains c' → ¬ c'.Interior ⟨c.m, c.a + c.rows.length⟩ := by
  intro c' hc' ⟨hm, lo, hi⟩
  simp only at hm lo hi
  have same := disjoint c c' hc hc' ⟨c.m, c.a + c.rows.length - 1⟩
    ⟨rfl, by simp only; omega, by simp only; omega⟩ ⟨hm, by simp only; omega, by simp only; omega⟩
  subst same
  omega

/-- Safety is kept along a run of the source. -/
theorem SafeFrom.after {U : FullSsa.Program} {runtime : Runtime World} {a b : State World} {k : Nat}
    {tr : Trace} (safe : SafeFrom (FullSsa.step runtime U) a)
    (seg : Segment (resumeStep (FullSsa.step runtime U)) a k tr b) :
    SafeFrom (FullSsa.step runtime U) b :=
  fun _ _ _ rest => safe _ _ _ (seg.append rest)

/-- **One step of `T` inside a chain**, matched by `U`. -/
theorem chain_match (code : SplitCode runtime core T U chains) {external : Exports}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some U)
    {c : ChainSite} (hc : chains c) {i : Nat} {t0 u0 t u : State World}
    (rel0 : StateRel core u0 t0) (r0 : ProgramReachable runtime U u0) (r : ProgramReachable runtime U u)
    (safe : SafeFrom (FullSsa.step runtime U) u) (ins : Inside runtime c i t0 u0 t u) :
    Match runtime core U chains u (FullSsa.step runtime T t) := by
  obtain ⟨t0At, u0At, lt, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
  have con := code.contract c hc
  have wLt := con.w_lt
  have q0 : NoReferenceHandlers u0 := reachable_quiet run r0
  have sim0 := rel0.sim
  have qt0 : NoReferenceHandlers t0 := sim0.quiet q0
  have hm : t0.frame.point.modAtom = c.m := by rw [t0At]
  have hmu : u0.frame.point.modAtom = c.m := by rw [u0At]
  have reads : ∀ o ∈ c.wide.args, o.read t0.frame.regs = o.read u0.frame.regs := by
    intro o ho
    cases o with
    | param k =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Operand.read]
        exact (sim0.regs k (by rw [u0At]; exact code.liveReads c hc _ ho k rfl)).symm
    | constant => rfl
  have tRow := code.tRow c hc i lt
  rw [← hm] at tRow
  rw [step_place runtime t0 _ Ri Pi tRow, hm]
  -- `U`'s rows of this chain at a placed state.
  have uStep : ∀ j (hj : j < c.rows.length) (s : State World), s.frame.point.modAtom = c.m →
      ∀ regs p, FullSsa.step runtime U (place s (c.a + j) regs p) =
        match primStep runtime c.m (c.uRow j) regs p with
        | .ok regs' p' tr => .next tr (place s (c.a + j + 1) regs' p')
        | .fail e p' tr => (failTransition runtime (place s (c.a + j) regs p') (c.uRow j) e).prepend tr
        | .stuck => .stuck := by
    intro j hj s hs regs p
    have row := code.uRowAt c hc j hj
    rw [← hs] at row
    rw [step_place runtime s _ regs p row, hs]
  -- Past `w` no row fails.
  have laterOk : c.w < i → ∃ regs' p' tr, primStep runtime c.m c.rows[i] Ri Pi = .ok regs' p' tr := by
    intro after
    obtain ⟨rW, pW, preW⟩ := pre.le (j := c.w + 1) (by omega)
    obtain ⟨_, _, _, _, later, _⟩ := con.after _ _ _ reads _ _ preW
    exact later i lt after Ri Pi pre
  cases hstep : primStep runtime c.m c.rows[i] Ri Pi with
  | ok R' P' tr =>
    have hproc : u0.process = t0.process := sim0.process
    have trT : eraseInternalEvents tr = [] := con.rowTrace i lt Ri Pi R' P' tr hstep
    have pre' := pre.succ lt hstep
    have wideRow : c.uRow c.w = c.wide := by simp [ChainSite.uRow]
    obtain ⟨trU, RU, PU, hu, eraseU, shapeB, shapeA⟩ : ∃ trU RU PU,
        FullSsa.step runtime U u = .next trU (place u0 (c.a + i + 1) RU PU) ∧
        eraseInternalEvents trU = [] ∧ (i + 1 ≤ c.w → RU = u0.frame.regs ∧ PU = u0.process) ∧
        (c.w < i + 1 → ∃ tr', primStep runtime c.m c.wide u0.frame.regs u0.process = .ok RU PU tr') := by
      rcases Nat.lt_trichotomy i c.w with before | same | after
      · have pad : c.uRow i = hc0 := by simp [ChainSite.uRow]; omega
        refine ⟨_, _, _, ?_, erase_gc, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega)⟩
        rw [uB (by omega), uStep i lt u0 hmu, pad, hc0_step]
      · subst same
        obtain ⟨RW, PW, trW, wideOk, _, _⟩ := con.after _ _ _ reads _ _ pre'
        rw [← hproc] at wideOk
        refine ⟨_, _, _, ?_, con.wideTrace _ _ _ _ _ wideOk, fun h => absurd h (by omega),
          fun _ => ⟨trW, wideOk⟩⟩
        rw [uB (le_refl _), uStep c.w lt u0 hmu, wideRow, wideOk]
      · obtain ⟨RA, PA, trA, wideOk, rfl⟩ := uA after
        have pad : c.uRow i = hc0 := by simp [ChainSite.uRow]; omega
        refine ⟨_, _, _, ?_, erase_gc, fun h => absurd h (by omega), fun _ => ⟨trA, wideOk⟩⟩
        rw [uStep i lt u0 hmu, pad, hc0_step]
    have reached : ProgramReachable runtime U (place u0 (c.a + i + 1) RU PU) := .next r hu
    have safe' := SafeFrom.after safe (Segment.resume (.cons hu (.nil _)))
    refine ⟨1, trU ++ [], _, by omega, .cons hu (.nil _), ⟨reached, safe', ?_⟩,
      by rw [List.append_nil, eraseU, trT]⟩
    by_cases more : i + 1 < c.rows.length
    · refine Or.inr ⟨c, i + 1, t0, u0, hc, rel0, r0, t0At, u0At, more, ⟨R', P', pre', rfl⟩, ?_, ?_⟩
      · intro h
        obtain ⟨h1, h2⟩ := shapeB h
        rw [h1, h2]
        rfl
      · intro h
        obtain ⟨tr', ok⟩ := shapeA h
        exact ⟨RU, PU, tr', ok, rfl⟩
    · have last : i + 1 = c.rows.length := by omega
      obtain ⟨tr', wideOk⟩ := shapeA (by omega)
      obtain ⟨RU2, PU2, trU2, wideOk2, _, final⟩ :=
        con.after _ _ _ reads _ _ (pre'.le (j := c.w + 1) (by omega)).choose_spec.choose_spec
      rw [← hproc, wideOk] at wideOk2
      cases wideOk2
      obtain ⟨procEq, regsEq⟩ := final R' P' (last ▸ pre')
      refine Or.inl ⟨Similar.rel (A := ProgLive core (place u0 (c.a + i + 1) RU PU).frame.point)
        ⟨by simp only [place_point, t0At, u0At], sim0.handlers, sim0.caught, procEq.symm, sim0.stack,
          ?_⟩ q0.1 (fun _ h => h), ?_⟩
      · intro x hx
        rw [place_point, u0At] at hx
        simp only at hx
        rw [Nat.add_assoc, last] at hx
        obtain ⟨nf, hx'⟩ := code.liveExit c hc x hx
        by_cases inReps : x ∈ c.wide.replacements
        · exact ((regsEq x nf).1 inReps).symm
        · obtain ⟨h1, h2⟩ := (regsEq x nf).2 inReps
          show RU x = R' x
          rw [h1, h2]
          exact sim0.regs x (by rw [u0At]; exact hx'.resolve_left inReps)
      · intro c' hc' hint
        rw [place_point, t0At] at hint
        simp only at hint
        rw [Nat.add_assoc, last] at hint
        exact exit_not_interior code.disjoint hc (by omega) c' hc' hint
  | fail e P' tr =>
    dsimp only
    have hproc : u0.process = t0.process := sim0.process
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, agreeF, failC, _⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := failC lt e P' tr hstep
    rw [← hproc] at wide
    obtain ⟨trPad, erasedPad, pad⟩ :=
      padding_segment code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    rw [← uB le] at pad
    have uW : FullSsa.step runtime U (place u0 (c.a + c.w) u0.frame.regs u0.process) =
        (failTransition runtime (place u0 (c.a + c.w) u0.frame.regs P') c.wide e).prepend tr := by
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]
    have sameFail := code.rowsFail c hc i lt
    unfold failTransition at uW ⊢
    rw [sameFail]
    cases hfb : c.wide.failBlock with
    | none =>
      rw [hfb] at uW
      dsimp only at uW ⊢
      rw [raise_done (quiet_place q0 _ _ _)] at uW
      rw [raise_done (quiet_place qt0 _ _ _)]
      simp only [TracedStep.prepend] at uW ⊢
      exact ⟨c.w - i, trPad, _, _, pad, uW, by
        rw [eraseInternalEvents_append, erasedPad, List.nil_append]⟩
    | some tg =>
      rw [hfb] at uW
      dsimp only at uW ⊢
      have notInt := code.failOk c tg hc hfb c hc
      have iff : tg ≤ c.a + c.w ↔ tg ≤ c.a + i := by
        constructor <;> intro h <;> by_contra h' <;>
          exact notInt ⟨rfl, by simp only; omega, by simp only; omega⟩
      have jEq : jump runtime (place u0 (c.a + c.w) u0.frame.regs P') tg =
          jump runtime (place u0 (c.a + i) u0.frame.regs P') tg :=
        jump_atPc runtime (place u0 0 u0.frame.regs P') _ _ tg iff
      rw [jEq] at uW
      have simV : Similar core (fun x => ProgLive core ⟨c.m, c.a⟩ x ∧ ¬ c.fresh x)
          (place u0 (c.a + i) u0.frame.regs P') (place t0 (c.a + i) Ri P') :=
        ⟨by simp only [place_point, t0At, u0At], sim0.handlers, sim0.caught, rfl, sim0.stack,
          fun x ⟨hl, hf⟩ => (sim0.regs x (by rw [u0At]; exact hl)).trans (agreeF x hf).symm⟩
      have L := simV.jumpRel (quiet_place q0 _ _ _) runtime tg (fun x hx => by
        rw [place_point, u0At] at hx
        obtain ⟨nf, live⟩ := code.liveFail c tg hc hfb x hx
        exact ⟨live, nf⟩)
      obtain ⟨trJ, uJ, hjU⟩ := jump_next runtime (place u0 (c.a + i) u0.frame.regs P') tg
      obtain ⟨trJ', tJ, hjT⟩ := jump_next runtime (place t0 (c.a + i) Ri P') tg
      rw [hjU, hjT] at L
      rw [hjU] at uW
      rw [hjT]
      simp only [TracedStep.prepend] at uW ⊢
      cases L with
      | next hrel =>
        have seg := pad.append (.cons uW (.nil _))
        refine ⟨c.w - i + (0 + 1), _, uJ, by omega, seg,
          ⟨r.segment seg, SafeFrom.after safe seg.resume, Or.inl ⟨hrel, ?_⟩⟩, ?_⟩
        · intro c' hc' hint
          rw [← hrel.sim.point, jump_point hjU, place_point, u0At] at hint
          exact code.failOk c tg hc hfb c' hc' hint
        · rw [List.append_nil, eraseInternalEvents_append, erasedPad, List.nil_append]
  | stuck =>
    dsimp only
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have hproc : u0.process = t0.process := sim0.process
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, _, _, stuckC⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := stuckC lt hstep
    rw [← hproc] at wide
    obtain ⟨trPad, _, pad⟩ := padding_segment code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    refine ⟨c.w - i, trPad, _, by rw [uB le]; exact pad, ?_⟩
    rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]

/-- **One step of `T` outside every chain interior**, matched by `U`. -/
theorem outside_match (code : SplitCode runtime core T U chains) {external : Exports}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some U)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) {t u : State World}
    (rel : StateRel core u t) (r : ProgramReachable runtime U u)
    (safe : SafeFrom (FullSsa.step runtime U) u)
    (notInt : ∀ c, chains c → ¬ c.Interior t.frame.point) :
    Match runtime core U chains u (FullSsa.step runtime T t) := by
  have samePoint : u.frame.point = t.frame.point := rel.sim.point
  by_cases start : ∃ c, chains c ∧ c.InRange t.frame.point
  · obtain ⟨c, hc, hm, lo, hi⟩ := start
    have pcEq : t.frame.point.pc = c.a := by
      by_contra h
      exact notInt c hc ⟨hm, by omega, hi⟩
    have tAt : t.frame.point = ⟨c.m, c.a⟩ := point_eq hm pcEq
    have tSelf : place t (c.a + 0) t.frame.regs t.process = t := by
      rw [Nat.add_zero, ← pcEq]; exact place_self t
    have uSelf : place u (c.a + 0) u.frame.regs u.process = u := by
      rw [Nat.add_zero, ← pcEq, ← samePoint]; exact place_self u
    exact chain_match code run hc rel r r safe
      ⟨tAt, samePoint.trans tAt, by omega, ⟨_, _, Prefix.zero runtime c.m c.rows _ _, tSelf.symm⟩,
        fun _ => uSelf.symm, fun h => absurd h (by omega)⟩
  · have shared := code.shared t.frame.point.modAtom t.frame.point.pc
      (fun c hc inside => start ⟨c, hc, inside⟩)
    have stepEq : FullSsa.step runtime T t = FullSsa.step runtime U t := by
      cases h : (U.blocks t.frame.point.modAtom)[t.frame.point.pc]? with
      | none =>
        unfold FullSsa.step
        simp only [State.currentModule]
        rw [shared, h]
      | some blk => exact exec_same runtime t code.exports code.funs blk (shared.trans h) h
    have live := live_step run total runtime rel r
    rw [stepEq]
    generalize hU : FullSsa.step runtime U u = ru at live
    generalize FullSsa.step runtime U t = rt at live ⊢
    cases live with
    | stuck => exact ⟨0, [], u, .nil _, hU⟩
    | done tr final => exact ⟨0, [], tr, u, .nil _, hU, by simp⟩
    | @next tr u' t' hrel =>
      refine ⟨1, tr ++ [], u', by omega, .cons hU (.nil _),
        ⟨.next r hU, SafeFrom.after safe (Segment.resume (.cons hU (.nil _))), Or.inl ⟨hrel, ?_⟩⟩, by simp⟩
      intro c hc hint
      rw [← hrel.sim.point] at hint
      exact start ⟨c, hc, samePoint ▸ code.entry u u' tr r (Or.inl hU) c hc hint⟩
    | @blocked tr u' t' hrel =>
      have resumed : resumeStep (FullSsa.step runtime U) u = .next tr u' := by
        simp [resumeStep, hU]
      refine ⟨0, [], tr, u, u', .nil _, hU,
        ⟨.blocked r hU, SafeFrom.after safe (.cons resumed (.nil _)), Or.inl ⟨hrel, ?_⟩⟩, by simp⟩
      intro c hc hint
      rw [← hrel.sim.point] at hint
      exact start ⟨c, hc, samePoint ▸ code.entry u u' tr r (Or.inr hU) c hc hint⟩

theorem related_match (code : SplitCode runtime core T U chains) {external : Exports}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some U)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) {t u : State World}
    (rel : Related runtime core U chains t u) :
    Match runtime core U chains u (FullSsa.step runtime T t) := by
  obtain ⟨r, safe, ⟨outside, notInt⟩ | ⟨c, i, t0, u0, hc, rel0, r0, ins⟩⟩ := rel
  · exact outside_match code run total outside r safe notInt
  · exact chain_match code run hc rel0 r0 r safe ins

/-- **`T` refines `U`** as a stuttering simulation of the raw semantics. -/
def splitSimulation (code : SplitCode runtime core T U chains) {external : Exports}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some U)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) :
    StutteringSimulation (FullSsa.step runtime T) (FullSsa.step runtime U) where
  related := Related runtime core U chains
  rank _ _ := 0
  continuing := by
    intro t u rel output t' executed
    have m := related_match code run total rel
    rw [executed] at m
    obtain ⟨k, trU, u', pos, seg, rel', erased⟩ := m
    exact ⟨k, trU, u', seg, rel', erased, fun h => absurd h (by omega)⟩
  finished := by
    intro t u rel output final executed
    have m := related_match code run total rel
    rw [executed] at m
    exact m
  suspended := by
    intro t u rel output t' executed
    have m := related_match code run total rel
    rw [executed] at m
    exact m

/-- The hop from an exported entry of `U` (the same entry of `T`). -/
def splitHop (code : SplitCode runtime core T U chains) {external : Exports}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some U)
    (total : ∀ f ∈ core.functions.val, TransferTotal f)
    (entryOk : ∀ c, chains c → ∀ (call : BeamcProofs.Opt.FullPassSound.ExportedCall) pt,
      call.entry U = some pt → ¬ c.Interior pt)
    (call : BeamcProofs.Opt.FullPassSound.ExportedCall) (process : Process World)
    (point : FullMachine.Point) (valid : call.ValidFor U) (entry : call.entry U = some point)
    (safe : SafeFrom (FullSsa.step runtime U) (State.initial point process call.args)) :
    BeamcProofs.Top.ResumableHop (FullSsa.step runtime T) (FullSsa.step runtime U)
      (State.initial point process call.args) (State.initial point process call.args) :=
  .ofStuttering (splitSimulation code run total)
    ⟨.entry call process point valid entry, safe,
      Or.inl ⟨StateRel.refl core _, fun c hc => entryOk c hc call point entry⟩⟩
    (fun rel stuck => by
      have m := related_match code run total rel
      rw [stuck] at m
      obtain ⟨k, tr, u', seg, hu⟩ := m
      exact ⟨k, tr, u', seg.resume, hu⟩)

end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Step
