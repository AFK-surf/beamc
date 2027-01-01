/-
L1 Ext port: `T` refines `U` on any program (`programExt`), with the state relation "equal once the
fresh registers are scrubbed" (`Scrub`) in place of liveness (`LiveStep.StateRel`).

Outside the chains `T` and `U` run the same row, and scrubbing commutes with a step of a row that
reads and writes no fresh slot (`Scrub.step_state`), so scrub-equal states step to scrub-equal
states. Inside a chain the relation is anchored at the chain's first row as in `Step`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStep
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideScrub
import BeamcProofs.Refine.SyncCommutes

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StepExt

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append Segment
  StutteringSimulation)
open BeamcProofs.Top (SafeFrom resumeStep)
open Chain Step Scrub

variable {World : Type}

/-- The states a process reaches from a start at any point: an exported call or a local fun. The split's invariants
hold from every initial state, whose frame has no handler and whose stack is empty. -/
inductive StartReachable (runtime : Runtime World) (program : FullSsa.Program) : State World → Prop
  | start (point : FullMachine.Point) (process : Process World) (args : List FullVal) :
      StartReachable runtime program (State.initial point process args)
  | next {before after : State World} {trace : Trace} : StartReachable runtime program before →
      FullSsa.step runtime program before = .next trace after → StartReachable runtime program after
  | blocked {before after : State World} {trace : Trace} : StartReachable runtime program before →
      FullSsa.step runtime program before = .blocked trace after → StartReachable runtime program after

theorem StartReachable.segment {runtime : Runtime World} {program : FullSsa.Program} {before after : State World}
    {n : Nat} {trace : Trace} (reachable : StartReachable runtime program before)
    (runs : Segment (FullSsa.step runtime program) before n trace after) : StartReachable runtime program after := by
  induction runs with
  | nil => exact reachable
  | cons first _ ih => exact ih (.next reachable first)

/-- What the simulation needs of the two programs, with the fresh slots `F` of the frames at the
points `In`. -/
structure SplitCodeExt (runtime : Runtime World) (T U : FullSsa.Program) (chains : ChainSite → Prop)
    (In : FullMachine.Point → Prop) (F : Nat → Prop) : Prop where
  exports : T.exports = U.exports
  funs : T.funs = U.funs
  shared : ∀ m pc, (∀ c, chains c → ¬ c.InRange ⟨m, pc⟩) → (T.blocks m)[pc]? = (U.blocks m)[pc]?
  tRow : ∀ c, chains c → ∀ i (h : i < c.rows.length), (T.blocks c.m)[c.a + i]? = some (.prim c.rows[i])
  uRowAt : ∀ c, chains c → ∀ i < c.rows.length, (U.blocks c.m)[c.a + i]? = some (.prim (c.uRow i))
  disjoint : ∀ c c', chains c → chains c' → ∀ pt, c.InRange pt → c'.InRange pt → c = c'
  contract : ∀ c, chains c → Contract runtime c.m c.rows c.w c.wide c.fresh
  rowsFail : ∀ c, chains c → ∀ i (h : i < c.rows.length), c.rows[i].failBlock = c.wide.failBlock
  failOk : ∀ c tg, chains c → c.wide.failBlock = some tg → ∀ c', chains c' → ¬ c'.Interior ⟨c.m, tg⟩
  /-- A chain's temporaries are fresh slots, at points of the placement. -/
  freshF : ∀ c, chains c → ∀ r, c.fresh r → F r
  chainIn : ∀ c, chains c → ∀ pc, c.a ≤ pc → pc ≤ c.a + c.rows.length → In ⟨c.m, pc⟩
  failIn : ∀ c tg, chains c → c.wide.failBlock = some tg → In ⟨c.m, tg⟩
  /-- An exception raised in a reachable frame of `U` lands outside every chain interior. -/
  landOk : ∀ u, StartReachable runtime U u → ∀ (p : Process World) e tr u',
    ({ u with process := p } : State World).raise e = .next tr u' → ∀ c, chains c → ¬ c.Interior u'.frame.point
  /-- The wide row reads no fresh slot. -/
  wideClean : ∀ c, chains c → ∀ o ∈ c.wide.args, CleanOp (In := In) (F := F) ⟨c.m, c.a⟩ o
  /-- `U` enters the interior of a chain only from inside that chain. -/
  entry : ∀ u u' tr, StartReachable runtime U u →
    (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
    ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point
  /-- Reachable states of `U` keep handlers and saved callers on their side, return slots clean. -/
  inv : ∀ u, StartReachable runtime U u → Inv (In := In) (F := F) u
  /-- Every row of `U` outside the chains reads and writes no fresh slot. -/
  rowOk : ∀ (s : State World) b, (∀ c, chains c → ¬ c.InRange s.frame.point) →
    (U.blocks s.currentModule)[s.frame.point.pc]? = some b → BlockOk (In := In) (F := F) s b
  ef : ExportsFit (In := In) (F := F) U.exports
  ff : FunsFit (In := In) (F := F) U.funs

/-- Scrubbing keeps everything but the registers. -/
theorem state_point {In : FullMachine.Point → Prop} {F : Nat → Prop} (s : State World) :
    (state In F s).frame.point = s.frame.point := rfl

theorem point_of_scrub {In : FullMachine.Point → Prop} {F : Nat → Prop} {t u : State World}
    (h : state In F t = state In F u) : t.frame.point = u.frame.point := by
  have := congrArg (fun s : State World => s.frame.point) h
  exact this

/-- The invariant reads no register, so scrub-equal states share it. -/
theorem inv_of_scrub {In : FullMachine.Point → Prop} {F : Nat → Prop} {t u : State World}
    (h : state In F t = state In F u) (iu : Inv (In := In) (F := F) u) : Inv (In := In) (F := F) t := by
  have hf : (frame In F t.frame).handlers = (frame In F u.frame).handlers := by
    have := congrArg (fun s : State World => s.frame.handlers) h; exact this
  have hp : t.frame.point = u.frame.point := point_of_scrub h
  have hs : t.stack.map (cont In F) = u.stack.map (cont In F) := by
    have := congrArg (fun s : State World => s.stack) h; exact this
  refine ⟨fun hd m => ?_, fun c m => ?_⟩
  · have m' : hd ∈ u.frame.handlers := by
      have : hd ∈ (frame In F t.frame).handlers := m
      rw [hf] at this; exact this
    have := iu.frame hd m'
    rw [hp]; exact this
  · have m' : cont In F c ∈ u.stack.map (cont In F) := by rw [← hs]; exact List.mem_map_of_mem m
    obtain ⟨c', mc', e⟩ := List.mem_map.mp m'
    have hc' := iu.stack c' mc'
    have ep : c'.frame.point = c.frame.point := by
      have := congrArg (fun c : Continuation => c.frame.point) e; exact this
    have eh : c'.frame.handlers = c.frame.handlers := by
      have := congrArg (fun c : Continuation => c.frame.handlers) e; exact this
    have ec : c'.callHandler = c.callHandler := by
      have := congrArg (fun c : Continuation => c.callHandler) e; exact this
    have ew : c'.workerDsts = c.workerDsts := by
      have := congrArg (fun c : Continuation => c.workerDsts) e; exact this
    have ed : c'.dst = c.dst := by
      have := congrArg (fun c : Continuation => c.dst) e; exact this
    refine ⟨fun hd mh => ?_, fun hd e2 => ?_, fun d md => ?_⟩
    · rw [← eh] at mh; rw [← ep]; exact hc'.1 hd mh
    · rw [← ec] at e2; rw [← ep]; exact hc'.2.1 hd e2
    · rw [← ew, ← ed] at md; rw [← ep]; exact hc'.2.2 d md

/-- The scrub of a step result. -/
theorem step_scrub_cases {In : FullMachine.Point → Prop} {F : Nat → Prop}
    {x y : TracedStep (State World)} (h : Scrub.step In F x = Scrub.step In F y) :
    (∀ tr u', y = .next tr u' → ∃ t', x = .next tr t' ∧ state In F t' = state In F u') ∧
    (∀ tr u', y = .blocked tr u' → ∃ t', x = .blocked tr t' ∧ state In F t' = state In F u') ∧
    (∀ tr f, y = .done tr f → x = .done tr f) ∧ (y = .stuck → x = .stuck) := by
  refine ⟨fun tr u' hy => ?_, fun tr u' hy => ?_, fun tr f hy => ?_, fun hy => ?_⟩ <;> subst hy <;>
    cases x <;> simp_all [Scrub.step]

section
variable {runtime : Runtime World} {T U : FullSsa.Program} {chains : ChainSite → Prop}
  {In : FullMachine.Point → Prop} {F : Nat → Prop}

/-- The simulation relation (target `t` of `T`, source `u` of `U`). -/
def Related (runtime : Runtime World) (U : FullSsa.Program) (chains : ChainSite → Prop)
    (In : FullMachine.Point → Prop) (F : Nat → Prop) (t u : State World) : Prop :=
  StartReachable runtime U u ∧ SafeFrom (FullSsa.step runtime U) u ∧
    ((state In F t = state In F u ∧ ∀ c, chains c → ¬ c.Interior t.frame.point) ∨
      ∃ c i t0 u0, chains c ∧ state In F t0 = state In F u0 ∧ StartReachable runtime U u0 ∧
        Inside runtime c i t0 u0 t u)

/-- How `U` matches one step of `T` from related states. -/
def Match (runtime : Runtime World) (U : FullSsa.Program) (chains : ChainSite → Prop)
    (In : FullMachine.Point → Prop) (F : Nat → Prop) (u : State World) :
    TracedStep (State World) → Prop
  | .next tr t' => ∃ k trU u', 0 < k ∧ Segment (FullSsa.step runtime U) u k trU u' ∧
      Related runtime U chains In F t' u' ∧ eraseInternalEvents trU = eraseInternalEvents tr
  | .done tr final => ∃ k before last u', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .done last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .blocked tr t' => ∃ k before last u' u'', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .blocked last u'' ∧ Related runtime U chains In F t' u'' ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .stuck => ∃ k tr u', Segment (FullSsa.step runtime U) u k tr u' ∧ FullSsa.step runtime U u' = .stuck

/-- **One step of `T` off every chain**, matched by one step of `U`. -/
theorem shared_match (code : SplitCodeExt runtime T U chains In F) {t u : State World}
    (heq : state In F t = state In F u) (r : StartReachable runtime U u)
    (safe : SafeFrom (FullSsa.step runtime U) u)
    (off : ∀ c, chains c → ¬ c.InRange t.frame.point) :
    Match runtime U chains In F u (FullSsa.step runtime T t) := by
  have samePoint : t.frame.point = u.frame.point := point_of_scrub heq
  have shared := code.shared t.frame.point.modAtom t.frame.point.pc off
  have stepEq : FullSsa.step runtime T t = FullSsa.step runtime U t := by
    cases h : (U.blocks t.frame.point.modAtom)[t.frame.point.pc]? with
    | none =>
      unfold FullSsa.step
      simp only [State.currentModule]
      rw [shared, h]
    | some blk => exact exec_same runtime t code.exports code.funs blk (shared.trans h) h
  have iu := code.inv u r
  have it := inv_of_scrub heq iu
  have offU : ∀ c, chains c → ¬ c.InRange u.frame.point := by rw [← samePoint]; exact off
  have e1 := step_state runtime code.ef code.ff it (fun b hb => code.rowOk t b off hb)
  have e2 := step_state runtime code.ef code.ff iu (fun b hb => code.rowOk u b offU hb)
  rw [heq, e2] at e1
  obtain ⟨cn, cb, cd, cs⟩ := step_scrub_cases e1.symm
  rw [stepEq]
  cases hU : FullSsa.step runtime U u with
  | stuck => rw [cs hU]; exact ⟨0, [], u, .nil _, hU⟩
  | done tr final => rw [cd tr final hU]; exact ⟨0, [], tr, u, .nil _, hU, by simp⟩
  | next tr u' =>
    obtain ⟨t', ht, h'⟩ := cn tr u' hU
    rw [ht]
    refine ⟨1, tr ++ [], u', by omega, .cons hU (.nil _),
      ⟨.next r hU, SafeFrom.after safe (Segment.resume (.cons hU (.nil _))), Or.inl ⟨h', ?_⟩⟩, by simp⟩
    intro c hc hint
    rw [point_of_scrub h'] at hint
    exact offU c hc (code.entry u u' tr r (Or.inl hU) c hc hint)
  | blocked tr u' =>
    obtain ⟨t', ht, h'⟩ := cb tr u' hU
    rw [ht]
    have resumed : resumeStep (FullSsa.step runtime U) u = .next tr u' := by
      simp [resumeStep, hU]
    refine ⟨0, [], tr, u, u', .nil _, hU,
      ⟨.blocked r hU, SafeFrom.after safe (.cons resumed (.nil _)), Or.inl ⟨h', ?_⟩⟩, by simp⟩
    intro c hc hint
    rw [point_of_scrub h'] at hint
    exact offU c hc (code.entry u u' tr r (Or.inr hU) c hc hint)

end

/-- Placing scrub-equal states at the same row with registers that agree off the fresh slots
keeps them scrub-equal. -/
theorem place_scrub {In : FullMachine.Point → Prop} {F : Nat → Prop} {t0 u0 : State World}
    (h : state In F t0 = state In F u0) {pc : Nat} {R R' : RegFile} (p : Process World)
    (agree : ∀ r, ¬ (In { t0.frame.point with pc } ∧ F r) → R r = R' r) :
    state In F (place t0 pc R p) = state In F (place u0 pc R' p) := by
  have hp : t0.frame.point = u0.frame.point := point_of_scrub h
  have hh : t0.frame.handlers = u0.frame.handlers := by
    have := congrArg (fun s : State World => s.frame.handlers) h; exact this
  have hc : t0.frame.caught = u0.frame.caught := by
    have := congrArg (fun s : State World => s.frame.caught) h; exact this
  have hs : t0.stack.map (cont In F) = u0.stack.map (cont In F) := by
    have := congrArg (fun s : State World => s.stack) h; exact this
  have hr : regs In F { t0.frame.point with pc } R = regs In F { u0.frame.point with pc } R' := by
    rw [← hp]
    funext r
    simp only [regs]
    split
    · rfl
    · rename_i n; exact agree r n
  simp only [state, frame, place]
  rw [hr, hh, hc, hs, hp]

/-- A raise does not read the row it is raised at. -/
theorem raise_place_pc (s : State World) (x y : Nat) (R : RegFile) (p : Process World) (e : Exception) :
    (place s x R p).raise e = (place s y R p).raise e := by
  simp only [State.raise, place]
  rw [unwind.eq_def, unwind.eq_def]

theorem unwind_ne_blocked (p : Process World) (e : Exception) :
    ∀ (stack : List Continuation) (fr : Frame) tr (s : State World), unwind p e fr stack ≠ .blocked tr s
  | stack, fr, tr, s => by
    rw [unwind.eq_def]
    dsimp only
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · exact unwind_ne_blocked p e _ _ tr s
termination_by stack => stack.length
decreasing_by all_goals simp_all

/-- Moving a state inside the placement keeps the invariant. -/
theorem inv_place {In : FullMachine.Point → Prop} {F : Nat → Prop} {s : State World}
    (iv : Inv (In := In) (F := F) s) {pc : Nat} (same : In s.frame.point ↔ In { s.frame.point with pc })
    (R : RegFile) (p : Process World) : Inv (In := In) (F := F) (place s pc R p) := by
  refine ⟨fun hd m => ?_, iv.stack⟩
  have := iv.frame hd m
  show In { s.frame.point with pc } ↔ In { { s.frame.point with pc } with pc := hd.target }
  exact same.symm.trans this

section
variable {runtime : Runtime World} {T U : FullSsa.Program} {chains : ChainSite → Prop}
  {In : FullMachine.Point → Prop} {F : Nat → Prop}

theorem padding_segment' (code : SplitCodeExt runtime T U chains In F) {c : ChainSite} (hc : chains c)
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
    obtain ⟨tr, erased, seg⟩ := padding_segment' code hc s hs regs p d (i + 1) (by omega)
    exact ⟨[.evGcSafepoint 0] ++ tr, by rw [eraseInternalEvents_append, erased]; rfl, .cons step seg⟩

end

section
variable {runtime : Runtime World} {T U : FullSsa.Program} {chains : ChainSite → Prop}
  {In : FullMachine.Point → Prop} {F : Nat → Prop}

/-- **One step of `T` inside a chain**, matched by `U`. -/
theorem chain_match (code : SplitCodeExt runtime T U chains In F)
    {c : ChainSite} (hc : chains c) {i : Nat} {t0 u0 t u : State World}
    (rel0 : state In F t0 = state In F u0) (r0 : StartReachable runtime U u0)
    (r : StartReachable runtime U u)
    (safe : SafeFrom (FullSsa.step runtime U) u) (ins : Inside runtime c i t0 u0 t u) :
    Match runtime U chains In F u (FullSsa.step runtime T t) := by
  obtain ⟨t0At, u0At, lt, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
  have con := code.contract c hc
  have wLt := con.w_lt
  have hm : t0.frame.point.modAtom = c.m := by rw [t0At]
  have hmu : u0.frame.point.modAtom = c.m := by rw [u0At]
  have hproc : u0.process = t0.process := by
    have := congrArg (fun s : State World => s.process) rel0; exact this.symm
  have regs0 : ∀ r, ¬ F r → t0.frame.regs r = u0.frame.regs r := by
    intro r nf
    have := congrFun (congrArg (fun s : State World => s.frame.regs) rel0) r
    simp only [state, frame, regs] at this
    rw [t0At, u0At] at this
    simpa [nf] using this
  have inAt : ∀ pc, c.a ≤ pc → pc ≤ c.a + c.rows.length → In { t0.frame.point with pc } := by
    intro pc lo hi
    rw [t0At]; exact code.chainIn c hc pc lo hi
  have reads : ∀ o ∈ c.wide.args, o.read t0.frame.regs = o.read u0.frame.regs := by
    intro o ho
    have cl := code.wideClean c hc o ho
    have e : o.read (state In F t0).frame.regs = o.read (state In F u0).frame.regs := by rw [rel0]
    rw [show (state In F t0).frame.regs = regs In F t0.frame.point t0.frame.regs from rfl,
      show (state In F u0).frame.regs = regs In F u0.frame.point u0.frame.regs from rfl,
      t0At, u0At, read_regs cl, read_regs cl] at e
    exact e
  have tRow := code.tRow c hc i lt
  rw [← hm] at tRow
  rw [step_place runtime t0 _ Ri Pi tRow, hm]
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
    cases primStep runtime c.m (c.uRow j) regs p <;> rfl
  have laterOk : c.w < i → ∃ regs' p' tr, primStep runtime c.m c.rows[i] Ri Pi = .ok regs' p' tr := by
    intro after
    obtain ⟨rW, pW, preW⟩ := pre.le (j := c.w + 1) (by omega)
    obtain ⟨_, _, _, _, later, _⟩ := con.after _ _ _ reads _ _ preW
    exact later i lt after Ri Pi pre
  cases hstep : primStep runtime c.m c.rows[i] Ri Pi with
  | ok R' P' tr =>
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
    have reached : StartReachable runtime U (place u0 (c.a + i + 1) RU PU) := .next r hu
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
      refine Or.inl ⟨?_, ?_⟩
      · rw [procEq]
        refine place_scrub rel0 PU fun x nx => ?_
        have nf : ¬ F x := fun f => nx ⟨inAt _ (by omega) (by omega), f⟩
        have nfr : ¬ c.fresh x := fun f => nf (code.freshF c hc x f)
        by_cases inReps : x ∈ c.wide.replacements
        · exact (regsEq x nfr).1 inReps
        · obtain ⟨h1, h2⟩ := (regsEq x nfr).2 inReps
          rw [h1, h2]
          exact regs0 x nf
      · intro c' hc' hint
        rw [place_point, t0At] at hint
        simp only at hint
        rw [Nat.add_assoc, last] at hint
        exact exit_not_interior code.disjoint hc (by omega) c' hc' hint
  | fail e P' tr =>
    dsimp only
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, agreeF, failC, _⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := failC lt e P' tr hstep
    rw [← hproc] at wide
    obtain ⟨trPad, erasedPad, pad⟩ :=
      padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    rw [← uB le] at pad
    have uW : FullSsa.step runtime U (place u0 (c.a + c.w) u0.frame.regs u0.process) =
        (failTransition runtime (place u0 (c.a + c.w) u0.frame.regs P') c.wide e).prepend tr := by
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]
    have sameFail := code.rowsFail c hc i lt
    -- the two failing states agree off the fresh slots
    have agreeI : ∀ x, ¬ (In { t0.frame.point with pc := c.a + i } ∧ F x) → Ri x = u0.frame.regs x := by
      intro x nx
      have nf : ¬ F x := fun f => nx ⟨inAt _ (by omega) (by omega), f⟩
      rw [agreeF x (fun f => nf (code.freshF c hc x f))]
      exact regs0 x nf
    have scr : state In F (place t0 (c.a + i) Ri P') = state In F (place u0 (c.a + i) u0.frame.regs P') :=
      place_scrub rel0 P' agreeI
    have iu0 := code.inv u0 r0
    have it0 := inv_of_scrub rel0 iu0
    unfold failTransition at uW ⊢
    rw [sameFail]
    cases hfb : c.wide.failBlock with
    | none =>
      rw [hfb] at uW
      dsimp only at uW ⊢
      rw [raise_place_pc u0 (c.a + c.w) (c.a + i)] at uW
      have invT := inv_place it0 (pc := c.a + i) (by rw [t0At]; exact ⟨fun _ => code.chainIn c hc _ (by omega) (by omega), fun _ => code.chainIn c hc _ (le_refl _) (by omega)⟩) Ri P'
      have invU := inv_place iu0 (pc := c.a + i) (by rw [u0At]; exact ⟨fun _ => code.chainIn c hc _ (by omega) (by omega), fun _ => code.chainIn c hc _ (le_refl _) (by omega)⟩) u0.frame.regs P'
      have eT := raise_state (In := In) (F := F) invT.frame invT.stack e
      have eU := raise_state (In := In) (F := F) invU.frame invU.stack e
      rw [scr, eU] at eT
      obtain ⟨cn, cb, cd, cs⟩ := step_scrub_cases eT.symm
      cases hR : (place u0 (c.a + i) u0.frame.regs P').raise e with
      | next trR uR =>
        obtain ⟨tR, htR, hsc⟩ := cn trR uR hR
        rw [htR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        have seg := pad.append (.cons uW (.nil _))
        refine ⟨c.w - i + (0 + 1), _, uR, by omega, seg,
          ⟨r.segment seg, SafeFrom.after safe seg.resume, Or.inl ⟨hsc, ?_⟩⟩, ?_⟩
        · intro c' hc' hint
          rw [point_of_scrub hsc] at hint
          have hR' := hR
          rw [raise_place_pc u0 (c.a + i) (c.a + c.w)] at hR'
          exact code.landOk _ (r.segment pad) P' e trR uR hR' c' hc' hint
        · rw [List.append_nil, eraseInternalEvents_append, erasedPad, List.nil_append]
      | done trR f =>
        rw [cd trR f hR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        exact ⟨c.w - i, trPad, _, _, pad, uW, by
          rw [eraseInternalEvents_append, erasedPad, List.nil_append]⟩
      | blocked trR uR =>
        obtain ⟨tR, htR, hsc⟩ := cb trR uR hR
        rw [htR]
        rw [hR] at uW
        exact absurd hR (unwind_ne_blocked _ _ _ _ _ _)
      | stuck =>
        rw [cs hR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        exact ⟨c.w - i + 0, trPad, _, pad, uW⟩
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
      have sameT : Same (In := In) { t0.frame.point with pc := c.a + i }
          { { t0.frame.point with pc := c.a + i } with pc := tg } := by
        show In _ ↔ In _
        rw [t0At]
        exact ⟨fun _ => code.failIn c tg hc hfb, fun _ => code.chainIn c hc _ (by omega) (by omega)⟩
      have sameU : Same (In := In) { u0.frame.point with pc := c.a + i }
          { { u0.frame.point with pc := c.a + i } with pc := tg } := by
        show In _ ↔ In _
        rw [u0At]
        exact ⟨fun _ => code.failIn c tg hc hfb, fun _ => code.chainIn c hc _ (by omega) (by omega)⟩
      have eT := jump_state (In := In) (F := F) (s := place t0 (c.a + i) Ri P') runtime sameT
      have eU := jump_state (In := In) (F := F) (s := place u0 (c.a + i) u0.frame.regs P') runtime sameU
      rw [scr, eU] at eT
      obtain ⟨trJ, uJ, hjU⟩ := jump_next runtime (place u0 (c.a + i) u0.frame.regs P') tg
      obtain ⟨cn, -, -, -⟩ := step_scrub_cases eT.symm
      obtain ⟨tJ, hjT, hsc⟩ := cn trJ uJ hjU
      rw [hjU] at uW
      rw [hjT]
      simp only [TracedStep.prepend] at uW ⊢
      have seg := pad.append (.cons uW (.nil _))
      refine ⟨c.w - i + (0 + 1), _, uJ, by omega, seg,
        ⟨r.segment seg, SafeFrom.after safe seg.resume, Or.inl ⟨hsc, ?_⟩⟩, ?_⟩
      · intro c' hc' hint
        rw [point_of_scrub hsc, jump_point hjU, place_point, u0At] at hint
        exact code.failOk c tg hc hfb c' hc' hint
      · rw [List.append_nil, eraseInternalEvents_append, erasedPad, List.nil_append]
  | stuck =>
    dsimp only
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, _, _, stuckC⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := stuckC lt hstep
    rw [← hproc] at wide
    obtain ⟨trPad, _, pad⟩ := padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    refine ⟨c.w - i, trPad, _, by rw [uB le]; exact pad, ?_⟩
    rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]

end

section
variable {runtime : Runtime World} {T U : FullSsa.Program} {chains : ChainSite → Prop}
  {In : FullMachine.Point → Prop} {F : Nat → Prop}

theorem outside_match (code : SplitCodeExt runtime T U chains In F) {t u : State World}
    (heq : state In F t = state In F u) (r : StartReachable runtime U u)
    (safe : SafeFrom (FullSsa.step runtime U) u)
    (notInt : ∀ c, chains c → ¬ c.Interior t.frame.point) :
    Match runtime U chains In F u (FullSsa.step runtime T t) := by
  have samePoint : u.frame.point = t.frame.point := (point_of_scrub heq).symm
  by_cases start : ∃ c, chains c ∧ c.InRange t.frame.point
  · obtain ⟨c, hc, hm, lo, hi⟩ := start
    have pcEq : t.frame.point.pc = c.a := by
      by_contra h
      exact notInt c hc ⟨hm, by omega, hi⟩
    have tAt : t.frame.point = ⟨c.m, c.a⟩ := StackMapCheck.LiveStep.point_eq hm pcEq
    have tSelf : place t (c.a + 0) t.frame.regs t.process = t := by
      rw [Nat.add_zero, ← pcEq]; exact place_self t
    have uSelf : place u (c.a + 0) u.frame.regs u.process = u := by
      rw [Nat.add_zero, ← pcEq, ← samePoint]; exact place_self u
    exact chain_match code hc heq r r safe
      ⟨tAt, samePoint.trans tAt, by omega, ⟨_, _, Prefix.zero runtime c.m c.rows _ _, tSelf.symm⟩,
        fun _ => uSelf.symm, fun h => absurd h (by omega)⟩
  · exact shared_match code heq r safe (fun c hc inside => start ⟨c, hc, inside⟩)

theorem related_match (code : SplitCodeExt runtime T U chains In F) {t u : State World}
    (rel : Related runtime U chains In F t u) :
    Match runtime U chains In F u (FullSsa.step runtime T t) := by
  obtain ⟨r, safe, ⟨outside, notInt⟩ | ⟨c, i, t0, u0, hc, rel0, r0, ins⟩⟩ := rel
  · exact outside_match code outside r safe notInt
  · exact chain_match code hc rel0 r0 r safe ins

/-- **`T` refines `U`** as a stuttering simulation of the raw semantics. -/
def splitSimulation (code : SplitCodeExt runtime T U chains In F) :
    StutteringSimulation (FullSsa.step runtime T) (FullSsa.step runtime U) where
  related := Related runtime U chains In F
  rank _ _ := 0
  continuing := by
    intro t u rel output t' executed
    have m := related_match code rel
    rw [executed] at m
    obtain ⟨k, trU, u', pos, seg, rel', erased⟩ := m
    exact ⟨k, trU, u', seg, rel', erased, fun h => absurd h (by omega)⟩
  finished := by
    intro t u rel output final executed
    have m := related_match code rel
    rw [executed] at m
    exact m
  suspended := by
    intro t u rel output t' executed
    have m := related_match code rel
    rw [executed] at m
    exact m

/-- The hop from a start outside every chain interior (the same start of `T`). -/
def splitHop (code : SplitCodeExt runtime T U chains In F) (point : FullMachine.Point) (process : Process World)
    (args : List FullVal) (outside : ∀ c, chains c → ¬ c.Interior point)
    (safe : SafeFrom (FullSsa.step runtime U) (State.initial point process args)) :
    BeamcProofs.Top.ResumableHop (FullSsa.step runtime T) (FullSsa.step runtime U)
      (State.initial point process args) (State.initial point process args) :=
  .ofStuttering (splitSimulation code)
    ⟨.start point process args, safe, Or.inl ⟨rfl, outside⟩⟩
    (fun rel stuck => by
      have m := related_match code rel
      rw [stuck] at m
      obtain ⟨k, tr, u', seg, hu⟩ := m
      exact ⟨k, tr, u', seg.resume, hu⟩)

end

/-! ## Explicit `SyncStep` commutation (`Wall 1 A2`, Lead Option 1) -/

open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- Pure chain operations (`mapPut`, `mapGet`, `updateRecord`) neither read nor modify
`process.world` or `process.mailbox`. -/
def PureChainOp : Prim → Prop
  | .putMapAssoc | .putMapExact | .getMapElements | .updateRecord .. => True
  | _ => False

private def withProc (process : Process World) : PrimOutcome World → PrimOutcome World
  | .values vals _ trace => .values vals process trace
  | .failed exception _ trace => .failed exception process trace
  | .malformed => .malformed

private theorem pureChainOp_withProc (runtime : Runtime World) (m : Nat) (op : Prim)
    (hp : PureChainOp op) (before after : Process World) (args : List FullVal) :
    withProc after (op.eval runtime m before args) = op.eval runtime m after args := by
  have hmap : ∀ (op' : Prim),
      (op' = .getMapElements ∨ op' = .putMapAssoc ∨ op' = .putMapExact) →
      withProc after (op'.eval runtime m before args) = op'.eval runtime m after args := by
    intro op' hop
    have h := Prim.eval_map_withProcess op' (.inr hop) runtime m m before after args
    cases he : op'.eval runtime m before args <;> rw [he] at h <;> exact h
  cases op <;> simp only [PureChainOp] at hp
  case putMapAssoc => exact hmap .putMapAssoc (.inr (.inl rfl))
  case putMapExact => exact hmap .putMapExact (.inr (.inr rfl))
  case getMapElements => exact hmap .getMapElements (.inl rfl)
  case updateRecord size idxs =>
    rcases args with _ | ⟨hd, tl⟩
    · rfl
    · cases hd <;> simp only [Prim.eval, evalIndependent, withProc]
      case tuple elems =>
        by_cases hlen : elems.length = size
        · simp only [hlen, ↓reduceIte]
          cases BeamcProofs.Spec.updateTuple elems idxs tl <;> rfl
        · simp only [hlen, ↓reduceIte]
      all_goals rfl

private theorem pureChainOp_eval_ok_process (runtime : Runtime World) (m : Nat) (op : Prim)
    (hp : PureChainOp op) (p q : Process World) (args defs : List FullVal) (tr : Trace)
    (he : op.eval runtime m p args = .values defs q tr) : q = p := by
  have h := pureChainOp_withProc runtime m op hp p p args
  rw [he] at h
  simp only [withProc, PrimOutcome.values.injEq] at h
  exact h.2.1.symm

private theorem pureChainOp_eval_failed_process (runtime : Runtime World) (m : Nat) (op : Prim)
    (hp : PureChainOp op) (p q : Process World) (args : List FullVal) (e : Exception) (tr : Trace)
    (he : op.eval runtime m p args = .failed e q tr) : q = p := by
  have h := pureChainOp_withProc runtime m op hp p p args
  rw [he] at h
  simp only [withProc, PrimOutcome.failed.injEq] at h
  exact h.2.1.symm

/-- A primitive block whose `primStep` commutes with `BeamcProofs.Top.drainProc`. -/
def DrainSafePrim (runtime : Runtime World) (m : Nat) (b : PrimBlock) : Prop :=
  ∀ regs (p : Process World) pending w',
    primStep runtime m b regs (BeamcProofs.Top.drainProc p pending w') =
      match primStep runtime m b regs p with
      | .ok regs' p' tr => .ok regs' (BeamcProofs.Top.drainProc p' pending w') tr
      | .fail e p' tr => .fail e (BeamcProofs.Top.drainProc p' pending w') tr
      | .stuck => .stuck

theorem drainSafePrim_of_pure (runtime : Runtime World) (m : Nat) (b : PrimBlock)
    (hp : PureChainOp b.op) : DrainSafePrim runtime m b := by
  intro regs p pending w'
  unfold primStep
  cases hargs : b.args.mapM (Operand.read regs) with
  | none => rfl
  | some args =>
    have hwp := pureChainOp_withProc runtime m b.op hp p (BeamcProofs.Top.drainProc p pending w') args
    simp only [hargs]
    cases he : b.op.eval runtime m p args with
    | malformed =>
      rw [he] at hwp; simp only [withProc] at hwp; rw [← hwp]
    | values defs p' tr =>
      have hp' := pureChainOp_eval_ok_process runtime m b.op hp p p' args defs tr he
      subst hp'
      rw [he] at hwp; simp only [withProc] at hwp; rw [← hwp]
      dsimp only
      cases bindResults regs b.replacements defs <;> rfl
    | failed e p' tr =>
      have hp' := pureChainOp_eval_failed_process runtime m b.op hp p p' args e tr he
      subst hp'
      rw [he] at hwp; simp only [withProc] at hwp; rw [← hwp]

private theorem runRows_drain {runtime : Runtime World} {m : Nat} :
    ∀ {bs : List PrimBlock}, (∀ b ∈ bs, DrainSafePrim runtime m b) →
      ∀ {r0 r1 : RegFile} {p0 p1 : Process World} {tr : Trace},
      runRows runtime m bs r0 p0 = .ok r1 p1 tr →
      ∀ pending w',
      runRows runtime m bs r0 (BeamcProofs.Top.drainProc p0 pending w') =
        .ok r1 (BeamcProofs.Top.drainProc p1 pending w') tr
  | [], _, r0, r1, p0, p1, tr, h, pending, w' => by
    simp only [runRows, RowResult.ok.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | b :: bs, hp, r0, r1, p0, p1, tr, h, pending, w' => by
    simp only [runRows] at h ⊢
    have hb := hp b List.mem_cons_self r0 p0 pending w'
    cases hstep : primStep runtime m b r0 p0 with
    | stuck => rw [hstep] at h; cases h
    | fail _ _ _ => rw [hstep] at h; cases h
    | ok rm pm trm =>
      rw [hstep] at h hb
      simp only at h hb
      rw [hb]
      simp only
      cases hrest : runRows runtime m bs rm pm with
      | stuck => rw [hrest] at h; cases h
      | fail _ _ _ => rw [hrest] at h; cases h
      | ok r' p' tr' =>
        rw [hrest] at h
        cases h
        rw [runRows_drain (fun b' m' => hp b' (List.mem_cons_of_mem _ m')) hrest pending w']
        rfl

theorem prefix_drain {runtime : Runtime World} {m : Nat} {rows : List PrimBlock}
    (hp : ∀ i (h : i < rows.length), DrainSafePrim runtime m rows[i])
    {i : Nat} {r0 : RegFile} {p0 : Process World} {ri : RegFile} {pi : Process World}
    (pre : Prefix runtime m rows i r0 p0 ri pi) (pending : List (Bool × FullVal)) (w' : World) :
    Prefix runtime m rows i r0 (BeamcProofs.Top.drainProc p0 pending w') ri
      (BeamcProofs.Top.drainProc pi pending w') := by
  obtain ⟨tr, hrun⟩ := pre
  have hmem : ∀ b ∈ rows.take i, DrainSafePrim runtime m b := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hb)
    exact hp j hj
  exact ⟨tr, runRows_drain hmem hrun pending w'⟩

theorem drainState_place (s : State World) (pc : Nat) (regs : RegFile) (p : Process World)
    (pending : List (Bool × FullVal)) (w' : World) :
    BeamcProofs.Top.drainState (place s pc regs p) pending w' =
      place (BeamcProofs.Top.drainState s pending w') pc regs (BeamcProofs.Top.drainProc p pending w') := rfl

theorem state_drainState {In : FullMachine.Point → Prop} {F : Nat → Prop}
    {t u : State World} (h : state In F t = state In F u)
    (pending : List (Bool × FullVal)) (w' : World) :
    state In F (BeamcProofs.Top.drainState t pending w') =
      state In F (BeamcProofs.Top.drainState u pending w') := by
  have hfr : frame In F t.frame = frame In F u.frame := by
    have := congrArg (fun s : State World => s.frame) h; exact this
  have hst : t.stack.map (cont In F) = u.stack.map (cont In F) := by
    have := congrArg (fun s : State World => s.stack) h; exact this
  have hpr : t.process = u.process := by
    have := congrArg (fun s : State World => s.process) h; exact this
  simp only [state, BeamcProofs.Top.drainState]
  rw [hfr, hst, hpr]

/-- `StartReachable` extended with explicit silent `SyncStep` drains. -/
inductive StartReachableCut (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (program : FullSsa.Program) : State World → Prop
  | start (point : FullMachine.Point) (process : Process World) (args : List FullVal) :
      StartReachableCut runtime commutes drainPrefix program (State.initial point process args)
  | next {before after : State World} {trace : Trace} :
      StartReachableCut runtime commutes drainPrefix program before →
      FullSsa.step runtime program before = .next trace after →
      StartReachableCut runtime commutes drainPrefix program after
  | blocked {before after : State World} {trace : Trace} :
      StartReachableCut runtime commutes drainPrefix program before →
      FullSsa.step runtime program before = .blocked trace after →
      StartReachableCut runtime commutes drainPrefix program after
  | drain {before : State World} {pending : List (Bool × FullVal)} {w' : World} :
      StartReachableCut runtime commutes drainPrefix program before →
      SyncStep runtime before.process.pid commutes drainPrefix before.process.world pending w' →
      StartReachableCut runtime commutes drainPrefix program
        (BeamcProofs.Top.drainState before pending w')

theorem StartReachableCut.segment {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {program : FullSsa.Program} {before after : State World} {n : Nat} {trace : Trace}
    (reachable : StartReachableCut runtime commutes drainPrefix program before)
    (runs : Segment (FullSsa.step runtime program) before n trace after) :
    StartReachableCut runtime commutes drainPrefix program after := by
  induction runs with
  | nil => exact reachable
  | cons first _ ih => exact ih (.next reachable first)

section SyncHop
variable {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {T U : FullSsa.Program} {chains : ChainSite → Prop}
  {In : FullMachine.Point → Prop} {F : Nat → Prop}

/-- Safety along `addSyncEdge` over `resumeStep`. -/
def SafeCutU (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (U : FullSsa.Program) (u : State World) : Prop :=
  ∀ n tr s,
    BeamcProofs.Top.RelSeg
      (BeamcProofs.Top.addSyncEdge runtime commutes drainPrefix (resumeStep (FullSsa.step runtime U)))
      u n tr s →
    FullSsa.step runtime U s ≠ .stuck

theorem SafeCutU.after_seg {u v : State World} {n : Nat} {tr : Trace}
    (safe : SafeCutU runtime commutes drainPrefix U u)
    (seg : Segment (resumeStep (FullSsa.step runtime U)) u n tr v) :
    SafeCutU runtime commutes drainPrefix U v :=
  fun _ _ _ rest => safe _ _ _ (seg.toAddSyncEdge.append rest)

theorem SafeCutU.after_drain {u : State World} {pending : List (Bool × FullVal)} {w' : World}
    (safe : SafeCutU runtime commutes drainPrefix U u)
    (hsync : SyncStep runtime u.process.pid commutes drainPrefix u.process.world pending w') :
    SafeCutU runtime commutes drainPrefix U (BeamcProofs.Top.drainState u pending w') :=
  fun _ _ _ rest => safe _ _ _ (.cons (.inr ⟨rfl, pending, w', hsync, rfl⟩) rest)

theorem SafeCutU.to_safeFrom {u : State World}
    (safe : SafeCutU runtime commutes drainPrefix U u) :
    SafeFrom (FullSsa.step runtime U) u :=
  fun _ _ _ rest => safe _ _ _ rest.toAddSyncEdge

/-- The sync-preserving simulation relation. -/
def RelatedSync (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (U : FullSsa.Program) (chains : ChainSite → Prop)
    (In : FullMachine.Point → Prop) (F : Nat → Prop) (t u : State World) : Prop :=
  StartReachableCut runtime commutes drainPrefix U u ∧
    SafeCutU runtime commutes drainPrefix U u ∧
    ((state In F t = state In F u ∧ ∀ c, chains c → ¬ c.Interior t.frame.point) ∨
      ∃ c i t0 u0, chains c ∧ state In F t0 = state In F u0 ∧
        StartReachableCut runtime commutes drainPrefix U u0 ∧
        Inside runtime c i t0 u0 t u)

/-- How `U` matches one step of `T` from `RelatedSync` states. -/
def MatchSync (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (U : FullSsa.Program) (chains : ChainSite → Prop)
    (In : FullMachine.Point → Prop) (F : Nat → Prop) (u : State World) :
    TracedStep (State World) → Prop
  | .next tr t' => ∃ k trU u', 0 < k ∧ Segment (FullSsa.step runtime U) u k trU u' ∧
      RelatedSync runtime commutes drainPrefix U chains In F t' u' ∧
      eraseInternalEvents trU = eraseInternalEvents tr
  | .done tr final => ∃ k before last u', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .done last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .blocked tr t' => ∃ k before last u' u'', Segment (FullSsa.step runtime U) u k before u' ∧
      FullSsa.step runtime U u' = .blocked last u'' ∧
      RelatedSync runtime commutes drainPrefix U chains In F t' u'' ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents tr
  | .stuck => ∃ k tr u', Segment (FullSsa.step runtime U) u k tr u' ∧
      FullSsa.step runtime U u' = .stuck

theorem pureChainOp_ok_process {runtime : Runtime World} {m : Nat} {b : PrimBlock}
    (hp : PureChainOp b.op) {regs regs' : RegFile} {p p' : Process World} {tr : Trace}
    (hok : primStep runtime m b regs p = .ok regs' p' tr) : p' = p := by
  unfold primStep at hok
  cases hargs : b.args.mapM (Operand.read regs) with
  | none => rw [hargs] at hok; cases hok
  | some args =>
    simp only [hargs] at hok
    cases he : b.op.eval runtime m p args with
    | malformed => simp only [he] at hok; cases hok
    | failed _ _ _ => simp only [he] at hok; cases hok
    | values defs q tr' =>
      simp only [he] at hok
      cases hb : bindResults regs b.replacements defs with
      | none => simp only [hb] at hok; cases hok
      | some rs =>
        simp only [hb] at hok; cases hok
        exact pureChainOp_eval_ok_process runtime m b.op hp p _ args _ _ he

private theorem runRows_ok_process {runtime : Runtime World} {m : Nat} :
    ∀ {bs : List PrimBlock}, (∀ b ∈ bs, PureChainOp b.op) →
      ∀ {r0 r1 : RegFile} {p0 p1 : Process World} {tr : Trace},
      runRows runtime m bs r0 p0 = .ok r1 p1 tr → p1 = p0
  | [], _, _, _, _, _, _, h => by
    simp only [runRows, RowResult.ok.injEq] at h; exact h.2.1.symm
  | b :: bs, hp, r0, r1, p0, p1, tr, h => by
    simp only [runRows] at h
    cases hstep : primStep runtime m b r0 p0 with
    | stuck => rw [hstep] at h; cases h
    | fail _ _ _ => rw [hstep] at h; cases h
    | ok rm pm trm =>
      rw [hstep] at h; simp only at h
      have hpm := pureChainOp_ok_process (hp b List.mem_cons_self) hstep
      cases hrest : runRows runtime m bs rm pm with
      | stuck => rw [hrest] at h; cases h
      | fail _ _ _ => rw [hrest] at h; cases h
      | ok r' p' tr' =>
        rw [hrest] at h; cases h
        exact (runRows_ok_process (fun b' m' => hp b' (List.mem_cons_of_mem _ m')) hrest).trans hpm

theorem prefix_process_eq {runtime : Runtime World} {m : Nat} {rows : List PrimBlock}
    (hp : ∀ i (h : i < rows.length), PureChainOp rows[i].op)
    {i : Nat} {r0 : RegFile} {p0 : Process World} {ri : RegFile} {pi : Process World}
    (pre : Prefix runtime m rows i r0 p0 ri pi) : pi = p0 := by
  obtain ⟨tr, hrun⟩ := pre
  have hmem : ∀ b ∈ rows.take i, PureChainOp b.op := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hb)
    exact hp j hj
  exact runRows_ok_process hmem hrun

theorem relatedSync_preserves
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length), PureChainOp c.rows[i].op) ∧ PureChainOp c.wide.op) :
    BeamcProofs.Top.SyncStepPreserves runtime commutes drainPrefix
      (RelatedSync runtime commutes drainPrefix U chains In F) where
  pid_eq := by
    rintro t u ⟨-, -, ⟨heq, -⟩ | ⟨c, i, t0, u0, hc, rel0, -, ins⟩⟩
    · have hp : t.process = u.process := by
        have := congrArg (fun s : State World => s.process) heq; exact this
      exact congrArg Process.pid hp
    · obtain ⟨hpRows, hpWide⟩ := pureRows c hc
      obtain ⟨-, -, -, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
      have hPi : Pi = t0.process := prefix_process_eq hpRows pre
      have hp0 : t0.process = u0.process := by
        have := congrArg (fun s : State World => s.process) rel0; exact this
      by_cases hle : i ≤ c.w
      · rw [uB hle]; simp only [place, hPi, hp0]
      · obtain ⟨RU, PU, trU, hok, rfl⟩ := uA (by omega)
        have hPU : PU = u0.process := pureChainOp_ok_process hpWide hok
        simp only [place, hPi, hp0, hPU]
  world_eq := by
    rintro t u ⟨-, -, ⟨heq, -⟩ | ⟨c, i, t0, u0, hc, rel0, -, ins⟩⟩
    · have hp : t.process = u.process := by
        have := congrArg (fun s : State World => s.process) heq; exact this
      exact congrArg Process.world hp
    · obtain ⟨hpRows, hpWide⟩ := pureRows c hc
      obtain ⟨-, -, -, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
      have hPi : Pi = t0.process := prefix_process_eq hpRows pre
      have hp0 : t0.process = u0.process := by
        have := congrArg (fun s : State World => s.process) rel0; exact this
      by_cases hle : i ≤ c.w
      · rw [uB hle]; simp only [place, hPi, hp0]
      · obtain ⟨RU, PU, trU, hok, rfl⟩ := uA (by omega)
        have hPU : PU = u0.process := pureChainOp_ok_process hpWide hok
        simp only [place, hPi, hp0, hPU]
  drain := by
    rintro t u pending w' ⟨r, safe, ⟨heq, notInt⟩ | ⟨c, i, t0, u0, hc, rel0, r0, ins⟩⟩ hsync
    · refine ⟨.drain r hsync, safe.after_drain hsync, Or.inl ⟨state_drainState heq pending w', ?_⟩⟩
      exact notInt
    · obtain ⟨hpRows, hpWide⟩ := pureRows c hc
      have hdsRows : ∀ j (hj : j < c.rows.length), DrainSafePrim runtime c.m c.rows[j] :=
        fun j hj => drainSafePrim_of_pure runtime c.m c.rows[j] (hpRows j hj)
      have hdsWide : DrainSafePrim runtime c.m c.wide :=
        drainSafePrim_of_pure runtime c.m c.wide hpWide
      obtain ⟨t0At, u0At, lt, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
      have huProc : u.process = u0.process := by
        by_cases hle : i ≤ c.w
        · rw [uB hle]; rfl
        · obtain ⟨RU, PU, trU, hok, rfl⟩ := uA (by omega)
          exact pureChainOp_ok_process hpWide hok
      have hsync0 : SyncStep runtime u0.process.pid commutes drainPrefix u0.process.world pending w' := by
        rw [← huProc]
        exact hsync
      refine ⟨.drain r hsync, safe.after_drain hsync,
        Or.inr ⟨c, i, BeamcProofs.Top.drainState t0 pending w',
          BeamcProofs.Top.drainState u0 pending w', hc, state_drainState rel0 pending w',
          .drain r0 hsync0, t0At, u0At, lt,
          ⟨Ri, BeamcProofs.Top.drainProc Pi pending w',
            prefix_drain hdsRows pre pending w', drainState_place _ _ _ _ _ _⟩,
          fun hle => by rw [uB hle]; exact drainState_place _ _ _ _ _ _,
          fun hgt => by
            obtain ⟨RU, PU, trU, hok, rfl⟩ := uA hgt
            have hd := hdsWide u0.frame.regs u0.process pending w'
            rw [hok] at hd
            exact ⟨RU, BeamcProofs.Top.drainProc PU pending w', trU, hd,
              drainState_place _ _ _ _ _ _⟩⟩⟩

/-- **One step of `T` off every chain** (sync version). -/
theorem shared_match_sync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (entryCut : ∀ u u' tr, StartReachableCut runtime commutes drainPrefix U u →
      (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
      ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point)
    {t u : State World}
    (heq : state In F t = state In F u) (r : StartReachableCut runtime commutes drainPrefix U u)
    (safe : SafeCutU runtime commutes drainPrefix U u)
    (off : ∀ c, chains c → ¬ c.InRange t.frame.point) :
    MatchSync runtime commutes drainPrefix U chains In F u (FullSsa.step runtime T t) := by
  have samePoint : t.frame.point = u.frame.point := point_of_scrub heq
  have shared := code.shared t.frame.point.modAtom t.frame.point.pc off
  have stepEq : FullSsa.step runtime T t = FullSsa.step runtime U t := by
    cases h : (U.blocks t.frame.point.modAtom)[t.frame.point.pc]? with
    | none =>
      unfold FullSsa.step
      simp only [State.currentModule]
      rw [shared, h]
    | some blk => exact exec_same runtime t code.exports code.funs blk (shared.trans h) h
  have iu := invCut u r
  have it := inv_of_scrub heq iu
  have offU : ∀ c, chains c → ¬ c.InRange u.frame.point := by rw [← samePoint]; exact off
  have e1 := step_state runtime code.ef code.ff it (fun b hb => code.rowOk t b off hb)
  have e2 := step_state runtime code.ef code.ff iu (fun b hb => code.rowOk u b offU hb)
  rw [heq, e2] at e1
  obtain ⟨cn, cb, cd, cs⟩ := step_scrub_cases e1.symm
  rw [stepEq]
  cases hU : FullSsa.step runtime U u with
  | stuck => rw [cs hU]; exact ⟨0, [], u, .nil _, hU⟩
  | done tr final => rw [cd tr final hU]; exact ⟨0, [], tr, u, .nil _, hU, by simp⟩
  | next tr u' =>
    obtain ⟨t', ht, h'⟩ := cn tr u' hU
    rw [ht]
    refine ⟨1, tr ++ [], u', by omega, .cons hU (.nil _),
      ⟨.next r hU, safe.after_seg (Segment.resume (.cons hU (.nil _))), Or.inl ⟨h', ?_⟩⟩, by simp⟩
    intro c hc hint
    rw [point_of_scrub h'] at hint
    exact offU c hc (entryCut u u' tr r (Or.inl hU) c hc hint)
  | blocked tr u' =>
    obtain ⟨t', ht, h'⟩ := cb tr u' hU
    rw [ht]
    have resumed : resumeStep (FullSsa.step runtime U) u = .next tr u' := by
      simp [resumeStep, hU]
    refine ⟨0, [], tr, u, u', .nil _, hU,
      ⟨.blocked r hU, safe.after_seg (.cons resumed (.nil _)), Or.inl ⟨h', ?_⟩⟩, by simp⟩
    intro c hc hint
    rw [point_of_scrub h'] at hint
    exact offU c hc (entryCut u u' tr r (Or.inr hU) c hc hint)

/-- **One step of `T` inside a chain** (sync version). -/
theorem chain_match_sync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (landOkCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → ∀ (p : Process World) e tr u',
      ({ u with process := p } : State World).raise e = .next tr u' →
      ∀ c, chains c → ¬ c.Interior u'.frame.point)
    {c : ChainSite} (hc : chains c) {i : Nat} {t0 u0 t u : State World}
    (rel0 : state In F t0 = state In F u0)
    (r0 : StartReachableCut runtime commutes drainPrefix U u0)
    (r : StartReachableCut runtime commutes drainPrefix U u)
    (safe : SafeCutU runtime commutes drainPrefix U u) (ins : Inside runtime c i t0 u0 t u) :
    MatchSync runtime commutes drainPrefix U chains In F u (FullSsa.step runtime T t) := by
  obtain ⟨t0At, u0At, lt, ⟨Ri, Pi, pre, rfl⟩, uB, uA⟩ := ins
  have con := code.contract c hc
  have wLt := con.w_lt
  have hm : t0.frame.point.modAtom = c.m := by rw [t0At]
  have hmu : u0.frame.point.modAtom = c.m := by rw [u0At]
  have hproc : u0.process = t0.process := (congrArg (fun s : State World => s.process) rel0).symm
  have regs0 : ∀ r, ¬ F r → t0.frame.regs r = u0.frame.regs r := by
    intro r nf
    have := congrFun (congrArg (fun s : State World => s.frame.regs) rel0) r
    simp only [state, frame, regs] at this
    rw [t0At, u0At] at this
    simpa [nf] using this
  have inAt : ∀ pc, c.a ≤ pc → pc ≤ c.a + c.rows.length → In { t0.frame.point with pc } := by
    intro pc lo hi
    rw [t0At]; exact code.chainIn c hc pc lo hi
  have reads : ∀ o ∈ c.wide.args, o.read t0.frame.regs = o.read u0.frame.regs := by
    intro o ho
    have cl := code.wideClean c hc o ho
    have e : o.read (state In F t0).frame.regs = o.read (state In F u0).frame.regs := by rw [rel0]
    rw [show (state In F t0).frame.regs = regs In F t0.frame.point t0.frame.regs from rfl,
      show (state In F u0).frame.regs = regs In F u0.frame.point u0.frame.regs from rfl,
      t0At, u0At, read_regs cl, read_regs cl] at e
    exact e
  have tRow := code.tRow c hc i lt
  rw [← hm] at tRow
  rw [step_place runtime t0 _ Ri Pi tRow, hm]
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
    cases primStep runtime c.m (c.uRow j) regs p <;> rfl
  have laterOk : c.w < i → ∃ regs' p' tr, primStep runtime c.m c.rows[i] Ri Pi = .ok regs' p' tr := by
    intro after
    obtain ⟨rW, pW, preW⟩ := pre.le (j := c.w + 1) (by omega)
    obtain ⟨_, _, _, _, later, _⟩ := con.after _ _ _ reads _ _ preW
    exact later i lt after Ri Pi pre
  cases hstep : primStep runtime c.m c.rows[i] Ri Pi with
  | ok R' P' tr =>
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
    have reached : StartReachableCut runtime commutes drainPrefix U (place u0 (c.a + i + 1) RU PU) := .next r hu
    have safe' := safe.after_seg (Segment.resume (.cons hu (.nil _)))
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
      refine Or.inl ⟨?_, ?_⟩
      · rw [procEq]
        refine place_scrub rel0 PU fun x nx => ?_
        have nf : ¬ F x := fun f => nx ⟨inAt _ (by omega) (by omega), f⟩
        have nfr : ¬ c.fresh x := fun f => nf (code.freshF c hc x f)
        by_cases inReps : x ∈ c.wide.replacements
        · exact (regsEq x nfr).1 inReps
        · obtain ⟨h1, h2⟩ := (regsEq x nfr).2 inReps
          rw [h1, h2]
          exact regs0 x nf
      · intro c' hc' hint
        rw [place_point, t0At] at hint
        simp only at hint
        rw [Nat.add_assoc, last] at hint
        exact exit_not_interior code.disjoint hc (by omega) c' hc' hint
  | fail e P' tr =>
    dsimp only
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe.to_safeFrom _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, agreeF, failC, _⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := failC lt e P' tr hstep
    rw [← hproc] at wide
    obtain ⟨trPad, erasedPad, pad⟩ :=
      padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    rw [← uB le] at pad
    have uW : FullSsa.step runtime U (place u0 (c.a + c.w) u0.frame.regs u0.process) =
        (failTransition runtime (place u0 (c.a + c.w) u0.frame.regs P') c.wide e).prepend tr := by
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]
    have sameFail := code.rowsFail c hc i lt
    have agreeI : ∀ x, ¬ (In { t0.frame.point with pc := c.a + i } ∧ F x) → Ri x = u0.frame.regs x := by
      intro x nx
      have nf : ¬ F x := fun f => nx ⟨inAt _ (by omega) (by omega), f⟩
      rw [agreeF x (fun f => nf (code.freshF c hc x f))]
      exact regs0 x nf
    have scr : state In F (place t0 (c.a + i) Ri P') = state In F (place u0 (c.a + i) u0.frame.regs P') :=
      place_scrub rel0 P' agreeI
    have iu0 := invCut u0 r0
    have it0 := inv_of_scrub rel0 iu0
    unfold failTransition at uW ⊢
    rw [sameFail]
    cases hfb : c.wide.failBlock with
    | none =>
      rw [hfb] at uW
      dsimp only at uW ⊢
      rw [raise_place_pc u0 (c.a + c.w) (c.a + i)] at uW
      have invT := inv_place it0 (pc := c.a + i) (by rw [t0At]; exact ⟨fun _ => code.chainIn c hc _ (by omega) (by omega), fun _ => code.chainIn c hc _ (le_refl _) (by omega)⟩) Ri P'
      have invU := inv_place iu0 (pc := c.a + i) (by rw [u0At]; exact ⟨fun _ => code.chainIn c hc _ (by omega) (by omega), fun _ => code.chainIn c hc _ (le_refl _) (by omega)⟩) u0.frame.regs P'
      have eT := raise_state (In := In) (F := F) invT.frame invT.stack e
      have eU := raise_state (In := In) (F := F) invU.frame invU.stack e
      rw [scr, eU] at eT
      obtain ⟨cn, cb, cd, cs⟩ := step_scrub_cases eT.symm
      cases hR : (place u0 (c.a + i) u0.frame.regs P').raise e with
      | next trR uR =>
        obtain ⟨tR, htR, hsc⟩ := cn trR uR hR
        rw [htR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        have seg := pad.append (.cons uW (.nil _))
        refine ⟨c.w - i + (0 + 1), _, uR, by omega, seg,
          ⟨r.segment seg, safe.after_seg seg.resume, Or.inl ⟨hsc, ?_⟩⟩, ?_⟩
        · intro c' hc' hint
          rw [point_of_scrub hsc] at hint
          have hR' := hR
          rw [raise_place_pc u0 (c.a + i) (c.a + c.w)] at hR'
          exact landOkCut _ (r.segment pad) P' e trR uR hR' c' hc' hint
        · rw [List.append_nil, eraseInternalEvents_append, erasedPad, List.nil_append]
      | done trR f =>
        rw [cd trR f hR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        exact ⟨c.w - i, trPad, _, _, pad, uW, by
          rw [eraseInternalEvents_append, erasedPad, List.nil_append]⟩
      | blocked trR uR =>
        obtain ⟨tR, htR, hsc⟩ := cb trR uR hR
        rw [htR]
        rw [hR] at uW
        exact absurd hR (unwind_ne_blocked _ _ _ _ _ _)
      | stuck =>
        rw [cs hR]
        rw [hR] at uW
        simp only [TracedStep.prepend] at uW ⊢
        exact ⟨c.w - i + 0, trPad, _, pad, uW⟩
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
      have sameT : Same (In := In) { t0.frame.point with pc := c.a + i }
          { { t0.frame.point with pc := c.a + i } with pc := tg } := by
        show In _ ↔ In _
        rw [t0At]
        exact ⟨fun _ => code.failIn c tg hc hfb, fun _ => code.chainIn c hc _ (by omega) (by omega)⟩
      have sameU : Same (In := In) { u0.frame.point with pc := c.a + i }
          { { u0.frame.point with pc := c.a + i } with pc := tg } := by
        show In _ ↔ In _
        rw [u0At]
        exact ⟨fun _ => code.failIn c tg hc hfb, fun _ => code.chainIn c hc _ (by omega) (by omega)⟩
      have eT := jump_state (In := In) (F := F) (s := place t0 (c.a + i) Ri P') runtime sameT
      have eU := jump_state (In := In) (F := F) (s := place u0 (c.a + i) u0.frame.regs P') runtime sameU
      rw [scr, eU] at eT
      obtain ⟨trJ, uJ, hjU⟩ := jump_next runtime (place u0 (c.a + i) u0.frame.regs P') tg
      obtain ⟨cn, -, -, -⟩ := step_scrub_cases eT.symm
      obtain ⟨tJ, hjT, hsc⟩ := cn trJ uJ hjU
      rw [hjU] at uW
      rw [hjT]
      simp only [TracedStep.prepend] at uW ⊢
      have seg := pad.append (.cons uW (.nil _))
      refine ⟨c.w - i + (0 + 1), _, uJ, by omega, seg,
        ⟨r.segment seg, safe.after_seg seg.resume, Or.inl ⟨hsc, ?_⟩⟩, ?_⟩
      · intro c' hc' hint
        rw [point_of_scrub hsc, jump_point hjU, place_point, u0At] at hint
        exact code.failOk c tg hc hfb c' hc' hint
      · rw [List.append_nil, eraseInternalEvents_append, erasedPad, List.nil_append]
  | stuck =>
    dsimp only
    have le : i ≤ c.w := by
      by_contra h
      obtain ⟨_, _, _, ok⟩ := laterOk (by omega)
      rw [hstep] at ok
      cases ok
    have wideSafe : primStep runtime c.m c.wide u0.frame.regs t0.process ≠ .stuck := by
      intro h
      obtain ⟨_, _, pad⟩ :=
        padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
      rw [← uB le] at pad
      apply safe.to_safeFrom _ _ _ pad.resume
      rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], hproc, h]
    obtain ⟨_, _, _, stuckC⟩ := con.before _ _ _ reads wideSafe i le Ri Pi pre
    have wide := stuckC lt hstep
    rw [← hproc] at wide
    obtain ⟨trPad, _, pad⟩ := padding_segment' code hc u0 hmu u0.frame.regs u0.process (c.w - i) i (by omega)
    refine ⟨c.w - i, trPad, _, by rw [uB le]; exact pad, ?_⟩
    rw [uStep c.w wLt u0 hmu, show c.uRow c.w = c.wide by simp [ChainSite.uRow], wide]

theorem outside_match_sync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (landOkCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → ∀ (p : Process World) e tr u',
      ({ u with process := p } : State World).raise e = .next tr u' →
      ∀ c, chains c → ¬ c.Interior u'.frame.point)
    (entryCut : ∀ u u' tr, StartReachableCut runtime commutes drainPrefix U u →
      (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
      ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point)
    {t u : State World}
    (heq : state In F t = state In F u) (r : StartReachableCut runtime commutes drainPrefix U u)
    (safe : SafeCutU runtime commutes drainPrefix U u)
    (notInt : ∀ c, chains c → ¬ c.Interior t.frame.point) :
    MatchSync runtime commutes drainPrefix U chains In F u (FullSsa.step runtime T t) := by
  have samePoint : u.frame.point = t.frame.point := (point_of_scrub heq).symm
  by_cases start : ∃ c, chains c ∧ c.InRange t.frame.point
  · obtain ⟨c, hc, hm, lo, hi⟩ := start
    have pcEq : t.frame.point.pc = c.a := by
      by_contra h
      exact notInt c hc ⟨hm, by omega, hi⟩
    have tAt : t.frame.point = ⟨c.m, c.a⟩ := StackMapCheck.LiveStep.point_eq hm pcEq
    have tSelf : place t (c.a + 0) t.frame.regs t.process = t := by
      rw [Nat.add_zero, ← pcEq]; exact place_self t
    have uSelf : place u (c.a + 0) u.frame.regs u.process = u := by
      rw [Nat.add_zero, ← pcEq, ← samePoint]; exact place_self u
    exact chain_match_sync code invCut landOkCut hc heq r r safe
      ⟨tAt, samePoint.trans tAt, by omega, ⟨_, _, Prefix.zero runtime c.m c.rows _ _, tSelf.symm⟩,
        fun _ => uSelf.symm, fun h => absurd h (by omega)⟩
  · exact shared_match_sync code invCut entryCut heq r safe (fun c hc inside => start ⟨c, hc, inside⟩)

theorem related_match_sync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (landOkCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → ∀ (p : Process World) e tr u',
      ({ u with process := p } : State World).raise e = .next tr u' →
      ∀ c, chains c → ¬ c.Interior u'.frame.point)
    (entryCut : ∀ u u' tr, StartReachableCut runtime commutes drainPrefix U u →
      (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
      ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point)
    {t u : State World}
    (rel : RelatedSync runtime commutes drainPrefix U chains In F t u) :
    MatchSync runtime commutes drainPrefix U chains In F u (FullSsa.step runtime T t) := by
  obtain ⟨r, safe, ⟨outside, notInt⟩ | ⟨c, i, t0, u0, hc, rel0, r0, ins⟩⟩ := rel
  · exact outside_match_sync code invCut landOkCut entryCut outside r safe notInt
  · exact chain_match_sync code invCut landOkCut hc rel0 r0 r safe ins

/-- **`T` refines `U`** as a stuttering simulation preserving explicit `SyncStep`. -/
def splitSimulationSync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (landOkCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → ∀ (p : Process World) e tr u',
      ({ u with process := p } : State World).raise e = .next tr u' →
      ∀ c, chains c → ¬ c.Interior u'.frame.point)
    (entryCut : ∀ u u' tr, StartReachableCut runtime commutes drainPrefix U u →
      (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
      ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point) :
    StutteringSimulation (FullSsa.step runtime T) (FullSsa.step runtime U) where
  related := RelatedSync runtime commutes drainPrefix U chains In F
  rank _ _ := 0
  continuing := by
    intro t u rel output t' executed
    have m := related_match_sync code invCut landOkCut entryCut rel
    rw [executed] at m
    obtain ⟨k, trU, u', pos, seg, rel', erased⟩ := m
    exact ⟨k, trU, u', seg, rel', erased, fun h => absurd h (by omega)⟩
  finished := by
    intro t u rel output final executed
    have m := related_match_sync code invCut landOkCut entryCut rel
    rw [executed] at m
    exact m
  suspended := by
    intro t u rel output t' executed
    have m := related_match_sync code invCut landOkCut entryCut rel
    rw [executed] at m
    exact m

/-- The sync-preserving hop from a start outside every chain interior. -/
def splitHopSync (code : SplitCodeExt runtime T U chains In F)
    (invCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → Inv (In := In) (F := F) u)
    (landOkCut : ∀ u, StartReachableCut runtime commutes drainPrefix U u → ∀ (p : Process World) e tr u',
      ({ u with process := p } : State World).raise e = .next tr u' →
      ∀ c, chains c → ¬ c.Interior u'.frame.point)
    (entryCut : ∀ u u' tr, StartReachableCut runtime commutes drainPrefix U u →
      (FullSsa.step runtime U u = .next tr u' ∨ FullSsa.step runtime U u = .blocked tr u') →
      ∀ c, chains c → c.Interior u'.frame.point → c.InRange u.frame.point)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length), PureChainOp c.rows[i].op) ∧ PureChainOp c.wide.op)
    (point : FullMachine.Point) (process : Process World) (args : List FullVal)
    (outside : ∀ c, chains c → ¬ c.Interior point)
    (safe : SafeCutU runtime commutes drainPrefix U (State.initial point process args)) :
    BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime T) (FullSsa.step runtime U)
      (State.initial point process args) (State.initial point process args) where
  hop := .ofStuttering (splitSimulationSync code invCut landOkCut entryCut)
    ⟨.start point process args, safe, Or.inl ⟨rfl, outside⟩⟩
    (fun rel stuck => by
      have m := related_match_sync code invCut landOkCut entryCut rel
      rw [stuck] at m
      obtain ⟨k, tr, u', seg, hu⟩ := m
      exact ⟨k, tr, u', seg.resume, hu⟩)
  sync := relatedSync_preserves pureRows

end SyncHop

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StepExt
