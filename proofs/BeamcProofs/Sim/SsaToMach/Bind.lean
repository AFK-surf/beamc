/- Simulation of local writes and block-parameter binding. -/
import BeamcProofs.Sim.SsaToMach.Layout
import BeamcProofs.Sim.SsaToMach.Source

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

inductive Matches (p : Ssa.Program) (a : Layout) : Ssa.StepRes → Result → Prop where
  | next {localStep ev s m} : Rel p a s m →
      Matches p a (.next ev s) (.next localStep ev m)
  | done (o : Outcome) : Matches p a (.done o) (.done o)
  | stuck (r : Result) : Matches p a .stuck r

theorem jump_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hf : m.point.func = s.func) (hr : m.redsLeft = s.reds)
    (hs : StackRel p a s.stack m.stack)
    (b : Ssa.BlockId) (vs : List Val) (localStep : Bool)
    (keep : ∀ blk, Ssa.blockOf p s.func b = some blk →
      ∀ x, a.live ⟨s.func, b, 0⟩ x → x ∉ blk.params → m.bank (a.place s.func x) = s.env x)
    (safe : ∀ blk, Ssa.blockOf p s.func b = some blk → a.Protects ⟨s.func, b, 0⟩ blk.params) :
    Matches p a (Ssa.enterBlock p s b vs) (jump (lower p a.place) m b vs localStep) := by
  cases hb : Ssa.blockOf p s.func b with
  | none => simpa [Ssa.enterBlock, hb] using (Matches.stuck (p := p) (a := a) _)
  | some blk =>
    cases he : Ssa.setVs s.env blk.params vs with
    | none => simpa [Ssa.enterBlock, hb, he] using (Matches.stuck (p := p) (a := a) _)
    | some env =>
      obtain ⟨bank, hw, hagree⟩ :=
        write_agrees (pt := ⟨s.func, b, 0⟩) he (keep blk hb) (safe blk hb)
      simp only [Ssa.enterBlock, hb, he, jump, lower, hf, Option.map_some, Option.bind_some, hw]
      exact .next ⟨by simp [SsaPoint], hagree, hs, hr⟩

theorem local_write_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (ds : List Nat) (vs : List Val)
    (h : a.BindSafe (SsaPoint s) (SsaPoint s).next ds) :
    Matches p a (sourceExecute p s (.ok (.write ds vs)))
      (execute (lower p a.place) m (.ok (.write (ds.map (a.place s.func)) vs))) := by
  simp only [sourceExecute, execute]
  cases hw : Ssa.setVs s.env ds vs with
  | none => exact .stuck _
  | some env =>
    obtain ⟨bank, hb, he⟩ := write_agrees (pt := (SsaPoint s).next) hw
      (fun x hx hnot => hR.live x (h.1 x hx hnot)) h.2
    change writeMany m.bank (ds.map (a.place s.func)) vs = some bank at hb
    rw [hb]
    exact .next ⟨by simp [hR.point, SsaPoint, Point.next], he, hR.stack, hR.reds⟩

theorem local_charge_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (cost : Nat) (h : a.BindSafe (SsaPoint s) (SsaPoint s).next []) :
    Matches p a (sourceExecute p s (.error cost)) (execute (lower p a.place) m (.error cost)) := by
  have hh : Agrees (a.place s.func) (a.live (SsaPoint s).next) s.env m.bank :=
    fun x hx => hR.live x (h.1 x hx (by simp))
  have hp : m.point.next = (SsaPoint s).next := congrArg Point.next hR.point
  unfold sourceExecute
  simp only [Ssa.stepInstr, execute, hR.reds]
  split
  · exact .next ⟨hp, hh, hR.stack, rfl⟩
  · exact .next ⟨hp, hh, hR.stack, rfl⟩

end BeamcProofs.Sim.SsaToMach
