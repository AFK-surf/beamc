import BeamcProofs.Refine.FrameLift
import BeamcProofs.Refine.Stage

/-!
# Function-wise simulations

A stage that rewrites functions one by one is simulated function by function: `FunSim … i`
relates the frames of function `i` (`owner` of their point) and says how one target frame step of
it is matched, exactly as a `FrameSim` does, except that a call may enter any function: its new
frames are related by `Entry`, the relation of callee entries the whole program shares.
`FrameSim.ofFunctions` is the union, a frame simulation of the programs, once every function's
simulation relates its own entries (`entryIn`). `StageResumable.ofFrameSim` turns a frame simulation
of the lowered programs into the stage obligation.
-/

namespace BeamcProofs.Refine.FrameLift

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents ExportedCall)

variable {World : Type}

theorem forall₂_imp {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → List.Forall₂ s l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons head rest => .cons (h _ _ head) (forall₂_imp h rest)

theorem optionRel_imp {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    ∀ {x : Option α} {y : Option β}, Option.Rel r x y → Option.Rel s x y
  | _, _, .none => .none
  | _, _, .some related => .some (h _ _ related)

theorem outRel_imp {rel rel' : Frame → Process World → Frame → Process World → Prop}
    {proc : Process World → Process World → Prop}
    {cont cont' : Continuation → Continuation → Prop}
    (hrel : ∀ a πa b πb, rel a πa b πb → rel' a πa b πb)
    (hcont : ∀ a b, cont a b → cont' a b) {og of : FrameOut World}
    (outs : OutRel rel proc cont og of) : OutRel rel' proc cont' og of := by
  cases og <;> cases of <;> simp only [OutRel] at outs ⊢
  all_goals first
    | exact outs
    | (obtain ⟨frames, pushed⟩ := outs
       exact ⟨hrel _ _ _ _ frames, forall₂_imp hcont pushed⟩)

/-- **The simulation of one function's frames** (those whose point `owner` maps to `i`). -/
structure FunSim (runtime : Runtime World) (target source : FullSsa.Program) (owner : Point → Nat)
    (proc : Process World → Process World → Prop) (Entry : Frame → Frame → Prop) (i : Nat) where
  rel : Frame → Process World → Frame → Process World → Prop
  cont : Continuation → Continuation → Prop
  rank : Frame → Process World → Frame → Process World → Nat
  owned : ∀ {fg ff : Frame} {πg πf : Process World}, rel fg πg ff πf → owner fg.point = i
  contOwned : ∀ {cg cf : Continuation}, cont cg cf → owner cg.frame.point = i
  /-- As `FrameSim.step`; a call's new frames are callee entries (`Entry`). -/
  step : ∀ {fg ff : Frame} {πg πf : Process World}, rel fg πg ff πf →
    ∃ n trF ff' πf', FSeg runtime source ff πf n trF ff' πf' ∧
      ((∃ tr fg' πg', frameStep runtime target fg πg = .next tr fg' [] πg' ∧
          rel fg' πg' ff' πf' ∧ eraseInternalEvents trF = eraseInternalEvents tr ∧
          (n = 0 → rank fg' πg' ff' πf' < rank fg πg ff πf)) ∨
        (OutRel (fun a πa b πb => rel a πa b πb ∨ (Entry a b ∧ proc πa πb)) proc cont (frameStep runtime target fg πg)
            (frameStep runtime source ff' πf') ∧
          eraseInternalEvents (outTrace (frameStep runtime target fg πg)) =
            eraseInternalEvents (trF ++ outTrace (frameStep runtime source ff' πf'))))
  returns : ∀ {cg cf : Continuation} {πg πf : Process World} (values : List FullVal),
    cont cg cf → proc πg πf →
    Option.Rel (fun rg rf => rel { cg.frame with regs := rg } πg { cf.frame with regs := rf } πf)
      (cg.frame.regs.writeMany (cg.workerDsts.getD [cg.dst]) values)
      (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
  unwinds : ∀ {cg cf : Continuation} {πg πf : Process World} (exc : Exception), cont cg cf →
    proc πg πf → Option.Rel (fun a b => rel a πg b πf) (catchIn exc cg) (catchIn exc cf)

namespace FrameSim

variable {runtime : Runtime World} {target source : FullSsa.Program} {owner : Point → Nat}
  {proc : Process World → Process World → Prop} {Entry : Frame → Frame → Prop}

/-- **The union of function simulations** is a frame simulation of the programs. -/
def ofFunctions (sims : ∀ i, FunSim runtime target source owner proc Entry i)
    (entryIn : ∀ {fg ff : Frame} {πg πf : Process World}, Entry fg ff → proc πg πf →
      (sims (owner fg.point)).rel fg πg ff πf) :
    FrameSim runtime target source where
  rel fg πg ff πf := (sims (owner fg.point)).rel fg πg ff πf
  proc := proc
  cont cg cf := (sims (owner cg.frame.point)).cont cg cf
  rank fg πg ff πf := (sims (owner fg.point)).rank fg πg ff πf
  step := by
    intro fg ff πg πf frames
    have lift : ∀ {i : Nat} {a b : Frame} {πa πb : Process World}, (sims i).rel a πa b πb →
        (sims (owner a.point)).rel a πa b πb := by
      intro i a b πa πb h
      rw [(sims i).owned h]
      exact h
    have liftCont : ∀ {i : Nat} {a b : Continuation}, (sims i).cont a b →
        (sims (owner a.frame.point)).cont a b := by
      intro i a b h
      rw [(sims i).contOwned h]
      exact h
    generalize hi : owner fg.point = i at frames
    obtain ⟨n, trF, ff', πf', seg, stays | ⟨outs, traces⟩⟩ := (sims i).step frames
    · obtain ⟨tr, fg', πg', stepped, frames', erased, ranked⟩ := stays
      refine ⟨n, trF, ff', πf', seg, .inl ⟨tr, fg', πg', stepped, lift frames', erased, ?_⟩⟩
      intro zero
      have own' := (sims i).owned frames'
      rw [own']
      exact ranked zero
    · refine ⟨n, trF, ff', πf', seg, .inr ⟨?_, traces⟩⟩
      refine outRel_imp ?_ (fun a b h => liftCont h) outs
      intro a πa b πb h
      rcases h with h | ⟨h, p⟩
      · exact lift h
      · exact entryIn h p
  returns := by
    intro cg cf πg πf values conts procs
    exact (sims _).returns values conts procs
  unwinds := by
    intro cg cf πg πf exc conts procs
    refine optionRel_imp ?_ ((sims _).unwinds exc conts procs)
    intro a b h
    rw [(sims _).owned h]
    exact h

end FrameSim

end BeamcProofs.Refine.FrameLift

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Refine.FrameLift

variable {World : Type}

/-- **A stage from a frame simulation** of its lowered programs, related at every valid exported
entry. -/
theorem StageResumable.ofFrameSim {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {a b : BeamcCore.Opt.ssa.SsaProgram} {A B : FullSsa.Program}
    (ha : CoreToFullSsa.programExt a external funIndex = some A)
    (hb : CoreToFullSsa.programExt b external funIndex = some B)
    (atoms : B.atomTable = A.atomTable) (sigs : funSignatures B.funs = funSignatures A.funs)
    (entries : ∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome)
    (sim : A.RuntimeLinked runtime → FrameSim runtime B A)
    (initial : ∀ (linked : A.RuntimeLinked runtime) (call : ExportedCall) (process : Process World)
      (s t : Point), call.ValidFor A → call.entry A = some s → call.entry B = some t →
      (sim linked).related (State.initial t process call.args) (State.initial s process call.args)) :
    StageResumable runtime external funIndex a b := by
  refine ⟨A, B, ha, hb, atoms, sigs, entries, ?_⟩
  intro call process s t linked valid hs ht _
  exact ⟨(sim linked).hop (initial linked call process s t valid hs ht)⟩


/-- **A stage from function simulations** (`StageResumable.of_funwise`): every function of the
lowered programs is simulated (`sims`, which may rely on the runtime's linking), every
simulation relates its own entries, and every valid exported call enters related entries with the
same process. -/
theorem StageResumable.of_funwise {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {a b : BeamcCore.Opt.ssa.SsaProgram} {A B : FullSsa.Program}
    {owner : Point → Nat} {proc : Process World → Process World → Prop}
    {Entry : Frame → Frame → Prop}
    (ha : CoreToFullSsa.programExt a external funIndex = some A)
    (hb : CoreToFullSsa.programExt b external funIndex = some B)
    (atoms : B.atomTable = A.atomTable) (sigs : funSignatures B.funs = funSignatures A.funs)
    (entries : ∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome)
    (sims : A.RuntimeLinked runtime → ∀ i, FunSim runtime B A owner proc Entry i)
    (entryIn : ∀ (linked : A.RuntimeLinked runtime) {fg ff : Frame} {πg πf : Process World},
      Entry fg ff → proc πg πf → (sims linked (owner fg.point)).rel fg πg ff πf)
    (procRefl : ∀ process : Process World, proc process process)
    (enters : ∀ (call : ExportedCall) (process : Process World) (s t : Point), call.ValidFor A →
      call.entry A = some s → call.entry B = some t →
      Entry (State.initial t process call.args).frame (State.initial s process call.args).frame) :
    StageResumable runtime external funIndex a b := by
  refine StageResumable.ofFrameSim ha hb atoms sigs entries
    (fun linked => FrameSim.ofFunctions (sims linked) (entryIn linked)) ?_
  intro linked call process s t valid hs ht
  exact ⟨entryIn linked (enters call process s t valid hs ht) (procRefl process), .nil⟩

/-- **A `SyncStep`-commuting stage from a frame simulation** (`FrameSim.hopSync`). -/
theorem StageResumableSync.ofFrameSim {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {external : Exports} {funIndex : Option CoreToFullSsa.FunIndexTable}
    {a b : BeamcCore.Opt.ssa.SsaProgram} {A B : FullSsa.Program}
    (ha : CoreToFullSsa.programExt a external funIndex = some A)
    (hb : CoreToFullSsa.programExt b external funIndex = some B)
    (atoms : B.atomTable = A.atomTable) (sigs : funSignatures B.funs = funSignatures A.funs)
    (entries : ∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome)
    (sim : A.RuntimeLinked runtime → FrameSim runtime B A)
    (syncOk : ∀ linked : A.RuntimeLinked runtime,
      SyncStepPreserves runtime commutes drainPrefix (sim linked).related)
    (initial : ∀ (linked : A.RuntimeLinked runtime) (call : ExportedCall) (process : Process World)
      (s t : Point), call.ValidFor A → call.entry A = some s → call.entry B = some t →
      (sim linked).related (State.initial t process call.args) (State.initial s process call.args)) :
    StageResumableSync runtime commutes drainPrefix external funIndex a b := by
  refine ⟨A, B, ha, hb, atoms, sigs, entries, ?_⟩
  intro call process s t linked valid hs ht _
  exact ⟨(sim linked).hopSync (syncOk linked) (initial linked call process s t valid hs ht)⟩

end BeamcProofs.Top
