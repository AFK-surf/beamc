import BeamcProofs.CertCheck.SrcBif
import BeamcProofs.CertCheck.WorldAheadRow
import BeamcProofs.CertCheck.CutContract
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.Sim.FullReprFacts

/-!
# Both sides made the same request (CUT-WORLD-AHEAD; LV)

The premise `own` of Front C's `Ahead.row`, `EffectAhead`, from the two sides' own facts:

* `effect_of_quiet`: the row did not touch the world and the source ran silently (P2's `ProcKeep`);
* `effect_of_send`: the row made one send and the source's step is the same one, each side's process sending from
  its own world;
* `effect_of_call`: the row made one builtin call (`BifCalled`) and the source's step is one (`Called`). It is the
  same request: the caller's module is the function's (`LinkOk.modm`), and the machine's argument words represent
  the source's arguments (rule 6, `Rule6Args.pair_barrier_args`), so the arguments are equal, a word representing
  one value (`FullRepr.functional`).

Named premise: `same`, the two sides call the same `M:F/A` with the source's arguments in the row's argument words;
it is what the paired barrier's key and `bar_args_ok` say.
-/

namespace BeamcProofs.CertCheck.WorldAhead

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Prog heapView ArgsRepr)
open BeamcProofs.CertCheck.SrcBif (Called)
open BeamcProofs.SsaSym.Ext (ProcKeep)

variable {World : Type}

/-- Words represent one list of values. -/
theorem argsRepr_functional {h : HeapView} : ∀ {ws : List (BitVec 64)} {vs vs' : List FullVal},
    ArgsRepr h ws vs → ArgsRepr h ws vs' → vs = vs'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons r rs, .cons r' rs' => by rw [FullRepr.functional r r', argsRepr_functional rs rs']

/-- **A row that leaves the world, over a silent source run.** -/
theorem effect_of_quiet {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop} {pid : EntityId}
    {σs σs' : State World} {w w₁ : World} (keep : ProcKeep σs σs') (hw : w₁ = w) :
    EffectAhead runtime commutes pid σs σs' w w₁ :=
  ⟨keep.pid, keep.mailbox, .inl ⟨hw, keep.world⟩⟩

/-- **One send on each side is one request**: the source runs silently from `σs` to `σ1` and sends there. -/
theorem effect_of_send {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop} {pid : EntityId}
    {σs σ1 σs' : State World} {w w₁ : World} {destination message : FullVal} (keep : ProcKeep σs σ1)
    (samePid : σ1.process.pid = pid)
    (src : σs'.process = { σ1.process with
      world := (runtime.send σ1.process.world σ1.process.pid destination message).2 })
    (tgt : w₁ = (runtime.send w pid destination message).2) : EffectAhead runtime commutes pid σs σs' w w₁ :=
  ⟨by rw [src]; exact keep.pid, by rw [src]; exact keep.mailbox,
    .inr (.inr ⟨destination, message, by rw [src, samePid, keep.world], tgt⟩)⟩

/-- **One builtin call on each side is one request.** The source runs silently from `σs` to `σ1` and calls there;
the row called from `σt`. `adm`: the site's builtin is admitted by name (its checker's fact; the
row alone also runs an argument row's call, `F0BifCall`, for which `fetch_commutes` may fail). -/
theorem effect_of_call {runtime : Runtime World} {arch : Arch} {prog : Prog}
    {σs σ1 σs' : State World} {σt : MachEv.State World} {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64}
    {modAtom funAtom arity : Nat} {args : List FullVal} (keep : ProcKeep σs σ1)
    (src : Called runtime σ1 σs' modAtom funAtom args)
    (tgt : BifCalled arch prog runtime σt tr w₁ argWord modAtom funAtom arity)
    (adm : F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity)
    (hmod : prog.modAtom σt.func = σ1.currentModule)
    (same : ArgsRepr (heapView arch prog σt) ((List.range arity).map argWord) args) :
    EffectAhead runtime prog.f0Adm σt.proc.pid σs σs' σt.proc.world w₁ := by
  obtain ⟨args', outcome, len, -, repr, step⟩ := tgt
  obtain rfl := argsRepr_functional repr same
  refine ⟨src.pid.trans keep.pid, src.mailbox.trans keep.mailbox,
    .inr (.inl ⟨σ1.currentModule, modAtom, funAtom, args', ?_, ?_, ?_⟩)⟩
  · rw [len]; exact adm
  · rw [src.world, keep.world]
  · rw [← hmod, step]

/-- The caller's module, at a row of `X`'s function and a source state in it. -/
theorem callerMod_eq {X : BeamcProofs.CertCheck.CutWalk.CutCtx World} (lk : X.LinkOk) {σs : State World}
    {σt : MachEv.State World} (hf : σt.func = X.func) (hm : σs.currentModule = X.m) :
    X.prog.modAtom σt.func = σs.currentModule := by
  rw [hf, lk.modm, hm]

end BeamcProofs.CertCheck.WorldAhead
