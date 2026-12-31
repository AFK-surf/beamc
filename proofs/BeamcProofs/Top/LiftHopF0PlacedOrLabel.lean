import BeamcProofs.Top.LiftHopF0Layout

/-! **`F0-PLACED-OR-LABEL` (Front C).** From a handler-free F0 entry with nothing caught, every
reachable agreeing pair is a frame placement or a pending block label: `StatesAgree.active` has
two more branches, a pending landing (which needs a caught exception, and an F0 source never
catches: it installs no handler) and pending pieces (`loop_rec_end` 24 or `bs_match` 182 at a
placement, neither of which is F0). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- Nothing caught in the frame or in a saved caller. -/
structure Uncaught {World : Type} (s : State World) : Prop where
  caught : s.frame.caught = none
  stack : ∀ c ∈ s.stack, c.frame.caught = none

theorem Uncaught.of_same {World : Type} {s t : State World} (clear : Uncaught s)
    (caught : t.frame.caught = s.frame.caught) (stack : t.stack = s.stack) : Uncaught t :=
  ⟨caught.trans clear.caught, stack ▸ clear.stack⟩

theorem jump_uncaught {World : Type} {runtime : Runtime World} {s t : State World} {target : Nat}
    {tr : Trace} (clear : Uncaught s) (h : FullMachine.jump runtime s target = .next tr t) : Uncaught t := by
  unfold FullMachine.jump at h
  split at h
  · cases h
    exact clear.of_same (by simp [State.charge, State.atPc]) (by simp [State.charge, State.atPc])
  · cases h
    exact clear.of_same (by simp [State.atPc]) (by simp [State.atPc])

theorem returnValues_uncaught {World : Type} {s t : State World} {values : List FullVal} {tr : Trace}
    (clear : Uncaught s) (h : FullMachine.returnValues s values = .next tr t) : Uncaught t := by
  unfold FullMachine.returnValues at h
  cases hs : s.stack with
  | nil =>
    rw [hs] at h
    simp only at h
    split at h <;> cases h
  | cons caller rest =>
    rw [hs] at h
    simp only at h
    split at h
    · cases h
      have member : caller ∈ s.stack := by rw [hs]; exact List.mem_cons_self
      exact ⟨clear.stack caller member, fun c m => clear.stack c (by rw [hs]; exact List.mem_cons_of_mem _ m)⟩
    · cases h

theorem invokeResolved_uncaught {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {next t : State World} {m f : Nat} {values : List FullVal} {tr : Trace}
    (nextClear : Uncaught next) (nextUnhandled : Unhandled next)
    (h : FullMachine.invokeResolved runtime exports next m f values .tail = .next tr t) : Uncaught t := by
  unfold FullMachine.invokeResolved at h
  split at h
  · simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, nextClear.stack⟩
  · generalize hb : runtime.callBif next.process next.currentModule m f values = called at h
    obtain ⟨outcome, process, ev⟩ := called
    simp only at h
    obtain ⟨tr2, h⟩ := prepend_next h
    have after : Uncaught ({ next with process } : State World) := nextClear.of_same rfl rfl
    have afterUnhandled : Unhandled ({ next with process } : State World) := nextUnhandled.of_same rfl rfl
    split at h
    · simp only [FullMachine.returnCall, FullMachine.returnValue] at h
      exact returnValues_uncaught after h
    · exact (raise_unhandled afterUnhandled _ h).elim
  · exact (raise_unhandled nextUnhandled _ h).elim

theorem enterLocalFun_uncaught {World : Type} {runtime : Runtime World} {funs : FullMachine.FunEntries} {next t : State World}
    {funVal : FullVal} {m index arity : Nat} {captures values : List FullVal} {tr : Trace}
    (nextClear : Uncaught next) (nextUnhandled : Unhandled next)
    (h : FullMachine.enterLocalFun runtime funs next funVal m index arity captures values .tail = .next tr t) :
    Uncaught t := by
  unfold FullMachine.enterLocalFun at h
  split at h
  · exact (raise_unhandled nextUnhandled _ h).elim
  · split at h
    · split at h
      · simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, nextClear.stack⟩
      · exact (raise_unhandled nextUnhandled _ h).elim
    · exact (raise_unhandled nextUnhandled _ h).elim

theorem callExt_uncaught {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries}
    {s t : State World} {m f : Nat} {values : List FullVal} {tr : Trace} (unhandled : Unhandled s)
    (clear : Uncaught s)
    (h : FullMachine.callExt runtime exports funs s m f values .tail = .next tr t) : Uncaught t := by
  unfold FullMachine.callExt at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have sameNext : next.frame = s.frame ∧ next.stack = s.stack := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨rfl, rfl⟩
  have nextClear : Uncaught next := clear.of_same (by rw [sameNext.1]) sameNext.2
  have nextUnhandled : Unhandled next := unhandled.of_same (by rw [sameNext.1]) sameNext.2
  obtain ⟨tr1, h⟩ := prepend_next h
  unfold FullMachine.invokeExport at h
  split at h
  · revert h
    cases FullMachine.unwrapApply runtime m f values with
    | call m' f' xs evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact invokeResolved_uncaught (next := (next.charge runtime cost).2) (nextClear.of_same rfl rfl)
        (nextUnhandled.of_same rfl rfl) h
    | localFun funVal m' index arity captures xs evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact enterLocalFun_uncaught (next := (next.charge runtime cost).2) (nextClear.of_same rfl rfl)
        (nextUnhandled.of_same rfl rfl) h
    | raise exc evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact (raise_unhandled (s := (next.charge runtime cost).2) (nextUnhandled.of_same rfl rfl) _ h).elim
  · exact invokeResolved_uncaught nextClear nextUnhandled h

theorem enterCall_uncaught {World : Type} {s t : State World} {point : Point} {values : List FullVal}
    {mode : FullMachine.CallMode} {tr : Trace} (clear : Uncaught s)
    (h : FullMachine.enterCall s point values mode = .next tr t) : Uncaught t := by
  simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases mode with
  | tail => exact clear.stack
  | keep dst =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact clear.caught
    · exact clear.stack c rest
  | keepMany dsts =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact clear.caught
    · exact clear.stack c rest

theorem invokeResolved_uncaught_any {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {s t : State World} {m f : Nat} {values : List FullVal} {mode : FullMachine.CallMode} {tr : Trace}
    (unhandled : Unhandled s) (clear : Uncaught s)
    (h : FullMachine.invokeResolved runtime exports s m f values mode = .next tr t) : Uncaught t := by
  unfold FullMachine.invokeResolved at h
  split at h
  · exact enterCall_uncaught clear h
  · generalize hb : runtime.callBif s.process s.currentModule m f values = called at h
    obtain ⟨outcome, process, ev⟩ := called
    simp only at h
    obtain ⟨tr2, h⟩ := prepend_next h
    have after : Uncaught ({ s with process } : State World) := clear.of_same rfl rfl
    have afterUnhandled : Unhandled ({ s with process } : State World) := unhandled.of_same rfl rfl
    split at h
    · unfold FullMachine.returnCall at h
      split at h
      · exact returnValues_uncaught after (by simpa [FullMachine.returnValue] using h)
      · simp only [TracedStep.next.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact after.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · simp only [TracedStep.next.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact after.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · cases h
    · exact (raise_unhandled afterUnhandled _ h).elim
  · exact (raise_unhandled unhandled _ h).elim

theorem enterLocalFun_uncaught_any {World : Type} {runtime : Runtime World} {funs : FullMachine.FunEntries} {next t : State World}
    {funVal : FullVal} {m index arity : Nat} {captures values : List FullVal} {mode : FullMachine.CallMode}
    {tr : Trace} (nextClear : Uncaught next) (nextUnhandled : Unhandled next)
    (h : FullMachine.enterLocalFun runtime funs next funVal m index arity captures values mode = .next tr t) :
    Uncaught t := by
  unfold FullMachine.enterLocalFun at h
  split at h
  · exact (raise_unhandled nextUnhandled _ h).elim
  · split at h
    · split at h
      · exact enterCall_uncaught nextClear h
      · exact (raise_unhandled nextUnhandled _ h).elim
    · exact (raise_unhandled nextUnhandled _ h).elim

/-- `invokeExport` (`erlang:apply/2,3` unwrapped first) keeps an uncaught state uncaught, in any mode. -/
theorem invokeExport_uncaught {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries}
    {s t : State World} {m f : Nat} {values : List FullVal} {mode : FullMachine.CallMode} {tr : Trace}
    (unhandled : Unhandled s) (clear : Uncaught s)
    (h : FullMachine.invokeExport runtime exports funs s m f values mode = .next tr t) : Uncaught t := by
  unfold FullMachine.invokeExport at h
  split at h
  · revert h
    cases FullMachine.unwrapApply runtime m f values with
    | call m' f' xs evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact invokeResolved_uncaught_any (s := (s.charge runtime cost).2) (unhandled.of_same rfl rfl)
        (clear.of_same rfl rfl) h
    | localFun funVal m' index arity captures xs evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact enterLocalFun_uncaught_any (next := (s.charge runtime cost).2) (clear.of_same rfl rfl)
        (unhandled.of_same rfl rfl) h
    | raise exc evs cost =>
      intro h
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact (raise_unhandled (s := (s.charge runtime cost).2) (unhandled.of_same rfl rfl) _ h).elim
  · exact invokeResolved_uncaught_any unhandled clear h

/-- A `-nifs` stub's call of its loaded NIF keeps the state uncaught. -/
theorem nifCall_uncaught {World : Type} {runtime : Runtime World}
    {s t : State World} {m f : Nat} {values : List FullVal} {tr : Trace} (unhandled : Unhandled s)
    (clear : Uncaught s) (h : FullMachine.nifCall runtime s m f values = .next tr t) : Uncaught t := by
  unfold FullMachine.nifCall FullMachine.apply at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  dsimp only at h
  have sameNext : next.frame = s.frame ∧ next.stack = s.stack := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨rfl, rfl⟩
  have nextClear : Uncaught next := clear.of_same (by rw [sameNext.1]) sameNext.2
  have nextUnhandled : Unhandled next := unhandled.of_same (by rw [sameNext.1]) sameNext.2
  obtain ⟨_, h⟩ := prepend_next h
  obtain ⟨_, h⟩ := prepend_next h
  exact invokeExport_uncaught nextUnhandled nextClear h

theorem callFun_uncaught {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries} {s t : State World} {fv : FullVal} {values : List FullVal}
    {mode : FullMachine.CallMode} {tr : Trace} (unhandled : Unhandled s) (clear : Uncaught s)
    (h : FullMachine.callFun runtime exports funs s fv values mode = .next tr t) : Uncaught t := by
  unfold FullMachine.callFun at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have sameNext : next.frame = s.frame ∧ next.stack = s.stack := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨rfl, rfl⟩
  have nextClear : Uncaught next := clear.of_same (by rw [sameNext.1]) sameNext.2
  have nextUnhandled : Unhandled next := unhandled.of_same (by rw [sameNext.1]) sameNext.2
  obtain ⟨tr1, h⟩ := prepend_next h
  split at h
  · obtain ⟨tr2, h⟩ := prepend_next h
    split at h
    · split at h
      · exact (raise_unhandled nextUnhandled _ h).elim
      · split at h
        · split at h
          · exact enterCall_uncaught nextClear h
          · exact (raise_unhandled nextUnhandled _ h).elim
        · exact (raise_unhandled nextUnhandled _ h).elim
    · split at h
      · exact invokeExport_uncaught nextUnhandled nextClear h
      · exact (raise_unhandled nextUnhandled _ h).elim
    · exact (raise_unhandled nextUnhandled _ h).elim
  · exact (raise_unhandled nextUnhandled _ h).elim

/-- A local call keeps the state uncaught: the callee frame catches nothing, and a kept caller is
saved with its uncaught frame. -/
theorem callLocal_uncaught {World : Type} {runtime : Runtime World}
    {s t : State World} {pc : Nat} {values : List FullVal} {mode : FullMachine.CallMode} {tr : Trace}
    (clear : Uncaught s) (h : FullMachine.callLocal runtime s pc values mode = .next tr t) : Uncaught t := by
  unfold FullMachine.callLocal at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have nextClear : Uncaught next := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact clear.of_same rfl rfl
  obtain ⟨tr1, h⟩ := prepend_next h
  simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases mode with
  | tail => exact nextClear.stack
  | keep dst =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact nextClear.caught
    · exact nextClear.stack c rest
  | keepMany dsts =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact nextClear.caught
    · exact nextClear.stack c rest

/-- One F0 source step from an unhandled, uncaught state keeps it uncaught. -/
theorem step_uncaught {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) {s t : State World}
    {tr : Trace} (unhandled : Unhandled s) (clear : Uncaught s)
    (stepped : LiftGuard.sourceStep runtime folded s = .next tr t) : Uncaught t := by
  cases fetched : folded.fetch s.frame.point with
  | none =>
    rw [sourceStep_of_none fetched] at stepped
    cases stepped
  | some instruction =>
    rcases f0_fetch setting allowed fetched with ⟨pc, rfl⟩ | ⟨cls, reason, trace, rfl⟩ | ⟨arg, rfl⟩ |
        ⟨op, args, dsts, fail, rfl⟩ | ⟨m, f, args, rfl⟩ | ⟨target, args, mode, rfl⟩ |
        ⟨fn, args, rfl⟩ | ⟨m, f, args, rfl⟩ | ⟨d, rfl, -⟩ | ⟨sel, rfl⟩ | ⟨fn, args, rfl⟩ | rfl
    rotate_left 8
    · rw [LiftGuard.source_fetch_data runtime folded s fetched] at stepped
      simp only [LiftGuard.SourceData.step] at stepped
      split at stepped
      · cases stepped
        exact clear.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · cases stepped
    · rw [LiftGuard.source_fetch_select runtime folded s fetched] at stepped
      simp only [LiftGuard.SourceSelect.step] at stepped
      split at stepped
      · exact jump_uncaught clear stepped
      · cases stepped
    · rw [LiftGuard.source_fetch_tailClosure runtime folded s fetched] at stepped
      simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callFun_uncaught unhandled clear stepped
      · cases stepped
    · rw [LiftGuard.source_fetch_missingClosure runtime folded s fetched] at stepped
      cases stepped
    all_goals rw [LiftGuard.source_fetch_reference runtime folded s fetched] at stepped
    · exact jump_uncaught clear stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact (raise_unhandled unhandled _ stepped).elim
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact returnValues_uncaught clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · cases stepped
      · split at stepped
        · cases stepped
        · split at stepped
          · cases stepped
          · cases stepped
            exact clear.of_same (by simp [State.advance, State.atPc, State.withRegs])
              (by simp [State.advance, State.atPc, State.withRegs])
        · obtain ⟨_, stepped⟩ := prepend_next stepped
          split at stepped
          · refine jump_uncaught ?_ stepped
            exact clear.of_same rfl rfl
          · refine (raise_unhandled ?_ _ stepped).elim
            exact unhandled.of_same rfl rfl
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callExt_uncaught unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callLocal_uncaught clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callFun_uncaught unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · split at stepped
        · split at stepped
          · exact nifCall_uncaught unhandled clear stepped
          · cases stepped
        · cases stepped
      · cases stepped
        exact clear.of_same (by simp [State.advance, State.atPc]) (by simp [State.advance, State.atPc])

/-- Every state an F0 source reaches from a handler-free, uncaught entry with an empty stack has
nothing caught. -/
theorem f0_uncaught {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) {entry s : State World}
    (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none) (empty : entry.stack = [])
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s) : s.frame.caught = none := by
  obtain ⟨trace, steps⟩ := reached
  have start : Unhandled entry ∧ Uncaught entry := ⟨⟨noHandlers, by simp [empty]⟩, ⟨uncaught, by simp [empty]⟩⟩
  suffices ∀ {a b : State World} {tr : Trace},
      Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
      Unhandled a ∧ Uncaught a → Unhandled b ∧ Uncaught b by
    exact (this steps start).2.caught
  intro a b tr run
  induction run with
  | refl => exact id
  | next stepped _ ih =>
    exact fun ⟨unhandled, clear⟩ =>
      ih ⟨step_unhandled setting allowed unhandled stepped, step_uncaught setting allowed unhandled clear stepped⟩

/-- **`F0-PLACED-OR-LABEL`.** -/
theorem f0PlacedOrLabel : F0PlacedOrLabel := by
  intro World runtime core _ real lifted folded entry linkedEntry setting allowed noHandlers uncaught empty
    _ s t reached agree
  rcases agree.active with placed | landing | label | pieces
  · exact .inl placed
  · obtain ⟨_, _, _, caught, -⟩ := landing.1
    rw [f0_uncaught setting allowed noHandlers uncaught empty reached] at caught
    cases caught
  · exact .inr label
  · exfalso
    cases pieces with
    | recvEnd site fetched opcode _ _ _ _ =>
      have f0 := f0Placed runtime core real lifted folded _ _ _ setting allowed site fetched
      have member := f0.opcode_mem
      rw [opcode] at member
      simp [LiftAdmit.opcodes_eq] at member
    | matchPiece piece =>
      have f0 := f0Placed runtime core real lifted folded _ _ _ setting allowed piece.site piece.fetched
      have member := f0.opcode_mem
      rw [piece.opcode] at member
      simp [LiftAdmit.opcodes_eq] at member

end BeamcProofs.Top.LiftHopGeneric
