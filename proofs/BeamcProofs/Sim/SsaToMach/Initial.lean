/- Initial bank realization, and a concrete allocation assigning distinct stack slots. -/
import BeamcProofs.Sim.SsaToMach.Layout

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc)

noncomputable section
open Classical

def realize (loc : Nat → Loc) (need : Nat → Prop) (env : Ssa.Env) : Bank Loc :=
  fun l => if h : ∃ x, need x ∧ loc x = l then env h.choose else none

theorem realize_agrees (loc : Nat → Loc) (need : Nat → Prop) (env : Ssa.Env)
    (hinj : ∀ x y, need x → need y → loc x = loc y → x = y) :
    Agrees loc need env (realize loc need env) := by
  intro x hx
  have h : ∃ y, need y ∧ loc y = loc x := ⟨x, hx, rfl⟩
  unfold realize
  split
  · rename_i h'
    rw [hinj h'.choose x h'.choose_spec.1 hx h'.choose_spec.2]
  · rename_i h'
    exact (h' h).elim

def FrameReady (p : Ssa.Program) (a : Layout) (f : Ssa.Frame) : Prop :=
  ResumeOK p a (FramePoint f) f.dsts f.exc ∧
    ∀ x y, Saved p a (FramePoint f) f.dsts f.exc x → Saved p a (FramePoint f) f.dsts f.exc y →
      a.place f.func x = a.place f.func y → x = y

theorem init_stack (p : Ssa.Program) (a : Layout) (fs : List Ssa.Frame)
    (hf : ∀ f ∈ fs, FrameReady p a f) : ∃ ms, StackRel p a fs ms := by
  induction fs with
  | nil => exact ⟨[], .nil⟩
  | cons f fs ih =>
    obtain ⟨h1, h2⟩ := hf f (by simp)
    obtain ⟨ms, hms⟩ := ih (fun fr hfr => hf fr (List.mem_cons_of_mem _ hfr))
    let loc := a.place f.func
    let hold := Saved p a (FramePoint f) f.dsts f.exc
    let m : Frame := ⟨FramePoint f, realize loc hold f.env, f.dsts.map loc, f.exc⟩
    exact ⟨m :: ms, .cons ⟨rfl, rfl, rfl, h1, realize_agrees loc hold f.env h2⟩ hms⟩

/-- Construct a related machine state, including saved caller banks when supplied. -/
theorem init_rel {p : Ssa.Program} {a : Layout} (hc : Checked p a) (s : Ssa.State)
    (hf : ∀ f ∈ s.stack, FrameReady p a f) : ∃ m, Rel p a s m := by
  obtain ⟨ms, hms⟩ := init_stack p a s.stack hf
  let loc := a.place s.func
  let need := a.live (SsaPoint s)
  exact ⟨⟨SsaPoint s, realize loc need s.env, ms, s.reds⟩,
            ⟨rfl, realize_agrees loc need s.env (hc.liveDistinct (SsaPoint s)), hms, rfl⟩⟩

theorem init_rel_empty {p : Ssa.Program} {a : Layout} (hc : Checked p a) (s : Ssa.State)
    (hs : s.stack = []) : ∃ m, Rel p a s m :=
  init_rel hc s (by simp [hs])

end

/-- A reference all-spill layout, with a separate eight-byte slot for each value id.
Reusable locations are permitted by `Checked` when the corresponding values do not interfere. -/
def allSpill : Layout := ⟨fun _ x => .slot (8 * x), fun _ _ => True⟩

private theorem slot_inj (f x y : Nat) (h : allSpill.place f x = allSpill.place f y) : x = y := by
  simp only [allSpill, Loc.slot.injEq] at h
  omega

private theorem allSpill_protects (pt : Point) (ds : List Nat) : allSpill.Protects pt ds :=
  fun x _ d _ => slot_inj pt.func x d

private theorem allSpill_resume (p : Ssa.Program) (pt : Point) (ds : List Nat) (exc : Option Ssa.BlockId) :
    ResumeOK p allSpill pt ds exc :=
  ⟨allSpill_protects _ _, fun _ _ _ _ => allSpill_protects _ _⟩

theorem allSpill_checked (p : Ssa.Program) : Checked p allSpill := by
  refine ⟨fun pt x y _ _ => slot_inj pt.func x y, fun _ _ _ _ _ => trivial, ?_⟩
  intro pt c _ env
  cases eval env c with
  | error k => exact ⟨fun _ _ _ => trivial, allSpill_protects _ _⟩
  | ok act =>
    cases act with
    | write ds vs => exact ⟨fun _ _ _ => trivial, allSpill_protects _ _⟩
    | jump b vs => exact fun _ _ => ⟨fun _ _ _ => trivial, allSpill_protects _ _⟩
    | call f vs r =>
      exact ⟨fun _ _ => allSpill_protects _ _, fun ds exc _ =>
        ⟨allSpill_resume p pt.next ds exc, fun _ _ => trivial⟩⟩
    | ret | raise | stuck => exact trivial

theorem allSpill_init (p : Ssa.Program) (s : Ssa.State) : ∃ m, Rel p allSpill s m :=
  init_rel (allSpill_checked p) s (fun f _ =>
    ⟨allSpill_resume p (FramePoint f) f.dsts f.exc, fun x y _ _ => slot_inj f.func x y⟩)

end BeamcProofs.Sim.SsaToMach
