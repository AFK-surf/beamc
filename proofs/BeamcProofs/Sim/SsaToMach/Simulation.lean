/- One allocated machine instruction group simulates each CoreSSA step. -/
import BeamcProofs.Sim.SsaToMach.Calls
import BeamcProofs.Sim.SsaToMach.SourceTerms

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star SimSsaToMach)

theorem execute_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hr : Rel p a s m) (e : Except Nat (Action Nat)) (hs : EffectOK p a (SsaPoint s) e) :
    Matches p a (sourceExecute p s e)
      (execute (lower p a.place) m (e.map (Action.map (a.place s.func)))) := by
  cases e with
  | error cost => exact local_charge_correct hr cost hs
  | ok act =>
    cases act with
    | write ds vs => exact local_write_correct hr ds vs hs
    | jump b vs =>
      have hf : m.point.func = s.func := congrArg Point.func hr.point
      exact jump_correct hf hr.reds hr.stack b vs true
        (fun blk hb x hx hn => hr.live x ((hs blk hb).1 x hx hn))
        (fun blk hb => (hs blk hb).2)
    | call f vs r => exact enter_correct hr f vs r hs
    | ret vs => exact leave_correct hr vs
    | raise cls v => exact unwind_correct hr cls v
    | stuck => exact .stuck _

theorem step_matches {p : Ssa.Program} {a : Layout} (ha : Checked p a) {s : Ssa.State} {m : State}
    (hr : Rel p a s m) : Matches p a (Ssa.stepSsa p s) (stepMach (lower p a.place) m) := by
  rw [sourceStep_eq]
  simp only [stepMach, lower, hr.point]
  cases hc : codeAt p (SsaPoint s) with
  | none => exact .stuck _
  | some c =>
    simp only [Option.elim_some, Option.map_some]
    have hread : ∀ x ∈ operands c, m.bank (a.place s.func x) = s.env x :=
      fun x hx => hr.live x (ha.operandsLive _ c hc x hx)
    change Matches p a (sourceExecute p s (eval s.env c))
      (execute (lower p a.place) m (eval m.bank (c.map (a.place s.func))))
    rw [eval_map _ c hread]
    exact execute_correct hr _ (ha.effects _ c hc s.env)

theorem ssaToMach_sim {p : Ssa.Program} {a : Layout} (ha : Checked p a) :
    SimSsaToMach p (machLTS (lower p a.place)) (Rel p a) := by
  constructor
  · rintro s m hr e s' ⟨ev, hstep, rfl⟩
    have hm := step_matches ha hr
    rw [hstep] at hm
    generalize hrun : stepMach (lower p a.place) m = res at hm
    cases hm with
    | next hrel => exact ⟨_, Star.single ⟨_, ev, hrun, rfl⟩, hrel⟩
  · intro s m o hr hd
    have hm := step_matches ha hr
    rw [show Ssa.stepSsa p s = .done o from hd] at hm
    generalize hrun : stepMach (lower p a.place) m = res at hm
    cases hm with
    | done => exact ⟨m, Star.refl _, hrun⟩

end BeamcProofs.Sim.SsaToMach
