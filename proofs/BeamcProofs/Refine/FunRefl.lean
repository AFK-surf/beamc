import BeamcProofs.Refine.FrameRelocate
import BeamcProofs.Refine.FunWise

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

Processes cross into and out of the function only related by `proc`, which must be equality
(`procEq`, `procRefl`).
-/

namespace BeamcProofs.Refine.FrameLift

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (PcLayout rewriteBlock eraseRuntimeEvents)
open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout)

variable {World : Type}

/-- A source frame that function `i` owns once relocated. -/
def Owned (layout : PcLayout) (owner : Point → Nat) (i : Nat) (frame : Frame) : Prop :=
  owner (layout.point frame.point) = i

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
    (procEq : ∀ {a b : Process World}, proc a b → a = b)
    (procRefl : ∀ a : Process World, proc a a) :
    FunSim runtime target source owner proc Entry i where
  rel fg πg ff πf := fg = layout.frame ff ∧ πg = πf ∧ Owned layout owner i ff
  cont cg cf := cg = layout.continuation cf ∧ ContOwned layout owner i cf
  rank _ _ _ _ := 0
  owned := by
    rintro fg ff πg πf ⟨rfl, -, own⟩
    exact own
  contOwned := by
    rintro cg cf ⟨rfl, own, -⟩
    exact own
  step := by
    rintro fg ff πg πf ⟨rfl, rfl, own⟩
    have moved := frameStep_relocated layout runtime source target ff πg exports funs
      (rows ff own) (checked ff · own)
    -- a call or an outcome leaving the frame: the source matches it in one frame step
    have leave : ∀ out : FrameOut World, frameStep runtime source ff πg = out →
        (∀ tr frame' pushed process', out = .next tr frame' pushed process' ∨
          out = .blocked tr frame' pushed process' →
          ((pushed = [] → Owned layout owner i frame') ∧
            (pushed ≠ [] → Entry (layout.frame frame') frame') ∧
            ∀ c ∈ pushed, ContOwned layout owner i c)) →
        (∀ tr frame' process', out ≠ .next tr frame' [] process') →
        OutRel (fun a πa b πb => (a = layout.frame b ∧ πa = πb ∧ Owned layout owner i b) ∨
            (Entry a b ∧ proc πa πb))
          proc (fun cg cf => cg = layout.continuation cf ∧ ContOwned layout owner i cf)
          (frameStep runtime target (layout.frame ff) πg) (frameStep runtime source ff πg) := by
      intro out hout facts notStay
      rw [moved, hout]
      cases out with
      | next tr frame' pushed process' =>
        obtain ⟨inFun, entered, conts⟩ := facts tr frame' pushed process' (.inl rfl)
        cases pushed with
        | nil => exact absurd rfl (notStay tr frame' process')
        | cons c cs =>
          dsimp only [relocOut, OutRel]
          exact ⟨.inr ⟨entered (by simp), procRefl _⟩, forall₂_relocated layout conts⟩
      | blocked tr frame' pushed process' =>
        obtain ⟨inFun, entered, conts⟩ := facts tr frame' pushed process' (.inr rfl)
        dsimp only [relocOut, OutRel]
        refine ⟨?_, forall₂_relocated layout conts⟩
        cases pushed with
        | nil => exact .inl ⟨rfl, rfl, inFun rfl⟩
        | cons c cs => exact .inr ⟨entered (by simp), procRefl _⟩
      | ret tr values process' =>
        dsimp only [relocOut, OutRel]
        exact ⟨rfl, procRefl _⟩
      | raise tr exc process' =>
        dsimp only [relocOut, OutRel]
        exact ⟨rfl, procRefl _⟩
      | final tr fin => exact rfl
      | stuck => exact trivial
    have facts : ∀ tr frame' pushed process',
        frameStep runtime source ff πg = .next tr frame' pushed process' ∨
          frameStep runtime source ff πg = .blocked tr frame' pushed process' →
        ((pushed = [] → Owned layout owner i frame') ∧
          (pushed ≠ [] → Entry (layout.frame frame') frame') ∧
          ∀ c ∈ pushed, ContOwned layout owner i c) :=
      fun _ _ _ _ h => closed own h
    -- the source's one frame step leaves the frame: no source steps before it
    have leaves : (∀ tr frame' process', frameStep runtime source ff πg ≠
        .next tr frame' [] process') →
        ∃ n trF ff' πf', FSeg runtime source ff πg n trF ff' πf' ∧
          OutRel (fun a πa b πb => (a = layout.frame b ∧ πa = πb ∧ Owned layout owner i b) ∨
              (Entry a b ∧ proc πa πb))
            proc (fun cg cf => cg = layout.continuation cf ∧ ContOwned layout owner i cf)
            (frameStep runtime target (layout.frame ff) πg) (frameStep runtime source ff' πf') ∧
          eraseRuntimeEvents (outTrace (frameStep runtime target (layout.frame ff) πg)) =
            eraseRuntimeEvents (trF ++ outTrace (frameStep runtime source ff' πf')) := by
      intro notStay
      refine ⟨0, [], ff, πg, .nil _ _, leave _ rfl (fun a b c d h => facts a b c d h) notStay, ?_⟩
      rw [moved, outTrace_relocOut]
      simp
    by_cases stays : ∃ tr frame' process', frameStep runtime source ff πg =
        .next tr frame' [] process'
    · obtain ⟨tr, frame', process', hsrc⟩ := stays
      obtain ⟨inFun, -, -⟩ := facts tr frame' [] process' (.inl hsrc)
      refine ⟨1, tr ++ [], frame', process', .cons hsrc (.nil _ _), .inl
        ⟨tr, layout.frame frame', process', ?_, ⟨rfl, rfl, inFun rfl⟩, by simp,
          fun h => absurd h (by omega)⟩⟩
      rw [moved, hsrc]
      rfl
    · obtain ⟨n, trF, ff', πf', seg, outs, traces⟩ :=
        leaves (fun tr frame' process' h => stays ⟨tr, frame', process', h⟩)
      exact ⟨n, trF, ff', πf', seg, .inr ⟨outs, traces⟩⟩
  returns := by
    rintro cg cf πg πf values ⟨rfl, own, -⟩ procs
    obtain rfl := procEq procs
    show Option.Rel _ (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
      (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
    cases cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values with
    | none => exact .none
    | some regs => exact .some ⟨rfl, rfl, own⟩
  unwinds := by
    rintro cg cf πg πf exc ⟨rfl, -, lands⟩ procs
    obtain rfl := procEq procs
    rw [catchIn_relocated]
    cases landed : catchIn exc cf with
    | none => exact .none
    | some frame => exact .some ⟨rfl, rfl, lands exc frame landed⟩

end FunSim

end BeamcProofs.Refine.FrameLift
