import BeamcProofs.Refine.FrameRelocate
import BeamcProofs.Refine.FunWise
import BeamcProofs.Refine.FrameBudget

/-!
# The simulation of a function that only moved

A stage keeps a function's rows when it does not change it, or when its change is rejected and
it falls back to its input. The function may still move: the module layout places functions one
after another, so when another function grows, every later program point shifts. `FunSim.refl`
is the simulation of such a function: the target frame is the source frame relocated by `layout`
(`PcLayout.frame`), with the same process. Each target step is the relocated source step
(`frameStep_relocated`), so the source takes exactly one step for each target step.

What it needs of the function's source rows, at every point it owns (`Owned`):
* the target holds the row moved by `layout` (`rows`), and moving it is checked (`checked`);
* control stays in the function except for calls (`closed`): a frame step without a call lands in
  the function, a call enters a callee entry (`Entry`), and the callers it saves are the
  function's own, as are the frames their handlers land in.

Processes are related up to the reduction budget (`procIff`: `proc` is equality once `reds` is
forgotten). A frame step does not read the budget (`FrameBudget.frameStep_same`), so the
function sits next to certified ones, whose two sides run different numbers of `RedsCheck`.
-/

namespace BeamcProofs.Refine.FrameLift

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (PcLayout rewriteBlock eraseRuntimeEvents)
open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout)

variable {World : Type}

/-- A source frame that function `i` owns once relocated: its point, and the landing of every
handler it holds (installed or caught), so that a raise or rethrow stays in the function. -/
def Owned (layout : PcLayout) (owner : Point → Nat) (i : Nat) (frame : Frame) : Prop :=
  owner (layout.point frame.point) = i ∧
    (∀ h ∈ frame.handlers, owner (layout.point { frame.point with pc := h.target }) = i) ∧
    ∀ h exc, frame.caught = some (h, exc) →
      owner (layout.point { frame.point with pc := h.target }) = i

/-- A saved caller of function `i`: its frame and every frame its handlers land in. -/
def ContOwned (layout : PcLayout) (owner : Point → Nat) (i : Nat) (saved : Continuation) : Prop :=
  Owned layout owner i saved.frame ∧
    ∀ exc frame, catchIn exc saved = some frame → Owned layout owner i frame

theorem catchIn_relocated (layout : PcLayout) (exc : Exception) (saved : Continuation) :
    catchIn exc (layout.continuation saved) = (catchIn exc saved).map layout.frame := by
  rcases saved with ⟨⟨⟨modAtom, pc⟩, regs, handlers, caught⟩, dst, workerDsts, callHandler⟩
  cases callHandler with
  | some handler =>
    simp [catchIn, PcLayout.continuation, PcLayout.frame, PcLayout.point, PcLayout.handler]
  | none =>
    cases handlers with
    | nil => simp [catchIn, PcLayout.continuation, PcLayout.frame]
    | cons handler handlers =>
      simp [catchIn, PcLayout.continuation, PcLayout.frame, PcLayout.point, PcLayout.handler]

theorem outTrace_relocOut (layout : PcLayout) (out : FrameOut World) :
    outTrace (relocOut layout out) = outTrace out := by
  cases out <;> rfl

theorem forall₂_relocated (layout : PcLayout) {P : Continuation → Prop} :
    ∀ {pushed : List Continuation}, (∀ c ∈ pushed, P c) →
      List.Forall₂ (fun cg cf => cg = layout.continuation cf ∧ P cf)
        (pushed.map layout.continuation) pushed
  | [], _ => .nil
  | c :: cs, all =>
    .cons ⟨rfl, all c (by simp)⟩ (forall₂_relocated layout (fun c' h => all c' (by simp [h])))

namespace FunSim

variable {runtime : Runtime World} {source target : FullSsa.Program} {owner : Point → Nat}
  {proc : Process World → Process World → Prop} {Entry : Frame → Frame → Prop}

/-- **The simulation of function `i` when the target only relocates it.** -/
def refl (layout : PcLayout) (i : Nat)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (rows : ∀ frame : Frame, Owned layout owner i frame →
      (target.blocks frame.point.modAtom)[layout frame.point.modAtom frame.point.pc]? =
        ((source.blocks frame.point.modAtom)[frame.point.pc]?).map
          (rewriteBlock (layout frame.point.modAtom) id))
    (checked : ∀ (frame : Frame) row, Owned layout owner i frame →
      (source.blocks frame.point.modAtom)[frame.point.pc]? = some row →
      RowLayout layout frame.point row)
    (closed : ∀ {frame : Frame} {process : Process World} {tr : Trace} {frame' : Frame}
        {pushed : List Continuation} {process' : Process World}, Owned layout owner i frame →
      (frameStep runtime source frame process = .next tr frame' pushed process' ∨
        frameStep runtime source frame process = .blocked tr frame' pushed process') →
      (pushed = [] → Owned layout owner i frame') ∧
        (pushed ≠ [] → Entry (layout.frame frame') frame') ∧
        ∀ c ∈ pushed, ContOwned layout owner i c)
    (procIff : ∀ a b : Process World, proc a b ↔ { a with reds := 0 } = { b with reds := 0 }) :
    FunSim runtime target source owner proc Entry i where
  rel fg πg ff πf := fg = layout.frame ff ∧ { πg with reds := 0 } = { πf with reds := 0 } ∧
    Owned layout owner i ff
  cont cg cf := cg = layout.continuation cf ∧ ContOwned layout owner i cf
  rank _ _ _ _ := 0
  owned := by
    rintro fg ff πg πf ⟨rfl, -, own⟩
    exact own.1
  contOwned := by
    rintro cg cf ⟨rfl, own, -⟩
    exact own.1
  step := by
    rintro fg ff πg πf ⟨rfl, hp, own⟩
    have moved := frameStep_relocated layout runtime source target ff πg exports funs
      (rows ff own) (checked ff · own)
    have hobs := FrameBudget.frameStep_same runtime source ff hp
    rw [moved]
    cases hog : frameStep runtime source ff πg <;> cases hof : frameStep runtime source ff πf <;>
      rw [hog, hof] at hobs <;>
      simp only [FrameBudget.observed, reduceCtorEq, FrameOut.next.injEq, FrameOut.blocked.injEq,
        FrameOut.ret.injEq, FrameOut.raise.injEq, FrameOut.final.injEq] at hobs
    case next.next tr₁ fr₁ pu₁ p₁ tr₂ fr₂ pu₂ p₂ =>
      obtain ⟨ht, rfl, rfl, hp'⟩ := hobs
      obtain ⟨inFun, entered, conts⟩ := closed own (.inl hog)
      cases pu₁ with
      | nil =>
        exact ⟨1, tr₂ ++ [], fr₁, p₂, .cons hof (.nil _ _),
          .inl ⟨tr₁, layout.frame fr₁, p₁, rfl, ⟨rfl, hp', inFun rfl⟩, by simp [ht],
            fun h => absurd h (by omega)⟩⟩
      | cons c cs =>
        refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
        · exact ⟨.inr ⟨entered (by simp), (procIff _ _).2 hp'⟩, forall₂_relocated layout conts⟩
        · simp [outTrace, relocOut, ht]
    case blocked.blocked tr₁ fr₁ pu₁ p₁ tr₂ fr₂ pu₂ p₂ =>
      obtain ⟨ht, rfl, rfl, hp'⟩ := hobs
      obtain ⟨inFun, entered, conts⟩ := closed own (.inr hog)
      refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
      · refine ⟨?_, forall₂_relocated layout conts⟩
        cases pu₁ with
        | nil => exact .inl ⟨rfl, hp', inFun rfl⟩
        | cons c cs => exact .inr ⟨entered (by simp), (procIff _ _).2 hp'⟩
      · simp [outTrace, relocOut, ht]
    case ret.ret =>
      obtain ⟨ht, rfl, hp'⟩ := hobs
      refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
      · exact ⟨rfl, (procIff _ _).2 hp'⟩
      · simp [outTrace, relocOut, ht]
    case raise.raise =>
      obtain ⟨ht, rfl, hp'⟩ := hobs
      refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
      · exact ⟨rfl, (procIff _ _).2 hp'⟩
      · simp [outTrace, relocOut, ht]
    case final.final =>
      obtain ⟨ht, rfl⟩ := hobs
      refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
      · rfl
      · simp [outTrace, relocOut, ht]
    case stuck.stuck =>
      refine ⟨0, [], ff, πf, .nil _ _, .inr ⟨?_, ?_⟩⟩ <;> rw [hof]
      · trivial
      · rfl
  returns := by
    rintro cg cf πg πf values ⟨rfl, own, -⟩ procs
    have hp := (procIff _ _).1 procs
    show Option.Rel _ (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
      (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
    cases cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values with
    | none => exact .none
    | some regs => exact .some ⟨rfl, hp, own⟩
  unwinds := by
    rintro cg cf πg πf exc ⟨rfl, -, lands⟩ procs
    have hp := (procIff _ _).1 procs
    rw [catchIn_relocated]
    cases landed : catchIn exc cf with
    | none => exact .none
    | some frame => exact .some ⟨rfl, hp, lands exc frame landed⟩

end FunSim

end BeamcProofs.Refine.FrameLift
