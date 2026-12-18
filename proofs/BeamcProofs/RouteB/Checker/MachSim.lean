import BeamcProofs.RouteB.Checker.FunSim
import BeamcProofs.Sim.MachEv
import BeamcProofs.Refine.Compose
import BeamcProofs.Sim.F0.TailDirect

/-!
# The cut checker's soundness, SSA → Mach (cut gate (b), LV 12-13)

The word-level certificate checker `certcheck_mach::check_mach` (Route B, the cut) accepts a
selected function together with a certificate of cut paths. This file states what an acceptance
gives the second backend hop: **a ranked simulation of `MachEv` into the resumed lowered `FullSsa`
program, related at the boot state** — the shape of V2 / P1's `machSim_narrow_lc`, whose related
states carry the first hop's guard.

**The side (`machSem`).** L3 (`certSimM_of_obligations`, `RouteB/Checker/Sim.lean`) is generic
over a `Sem`. The Mach side instantiates it with the lowered program's resumed step (`src`) and
`MachEvStep` (`tgt`), traces compared up to `eraseInternalEvents`. In the narrow build there are no
non-tail calls (`frames = []` throughout, P1 `narrow_chainHere`): `Ret` / `TailJmp` / `Raise` end a
segment, and a runtime call (BIF, yield, GC) is a `Barrier` / `Gc` step inside one, so one `Sem`
over whole states covers the program, every function's paths in one `Checked`.

**The bridge (`machSim_of_certSim`, proved).** `CertSimM` (L3) gives every `MachEv` step from
related states a matching run of lowered steps (or a stutter lowering the measure `μ`); the bridge
packages it as a `RankedSimulationRel` with nothing owed, the rank the least `μ` over the indices
relating the pair (as `FunCert.toFunSim`), restricted to the `MachEv` states reachable from the boot
state (the guard's `InMem` is a fact of the run, P1), with the related states' guard and the
`MachEv` ends as named inputs.

**Named premises (not proved here).**
* `CheckMachSound` (P1, the checker's rules): what an acceptance gives, for the whole program, as one
  `Checked machSem` with its `Obligations`, the exits (`Return`, `TailCall`, `Unreachable`, `Raise`)
  matching the lowered program's ends, and every boot state (`Init`, `BootOk`, the same boot facts
  as `machSim_narrow*`) entering a cut contract with the lowered initial state. Its rules, one
  obligation each, are listed on the structure.
* `accepted`: `certcheck_mach::check_mach … = VALID` for every selected function. `check_mach` is
  not extracted (P1 12-13: `Arena` hash-consing and versioned memory; off the closure path) and the
  production orchestration does not call it yet: calling it in the certified build is the cut
  switch itself. Binding (owner P1 with the switch): the switch PR adds a `CompileSpec
  certifiedMode` field recording the call and its acceptance (an `ASSUMED-DRIVER` row until
  `check_mach` is extracted), and the top assembly instantiates `accepted` with it. Until then
  `accepted` is a parameter: `machSim_of_checkMach` is the statement the switch will discharge,
  not yet a fact of the run.
* `guarded`, the first hop's guard on the related reachable states (K2's `GuardLC`). The cut checker
  gives none of it; in the narrow build it comes from the F0 flight shapes (P1 #1426 / #1429). For
  a cut-checked general program each part needs its own source (owner P1 / G4-try, with the
  switch): `LandingVal` from `ends` (a returned state has an `Ends`, whose result the lowered
  program returns), `InMem` from `MachEv.reach_mem` with a general `w` (every store's address
  legal, a checker rule on stores), `ChainHere` trivially while `frames = []` (narrow: no non-tail
  calls) and re-proved once `SegEnd::Call` exists.
-/

namespace BeamcProofs.RouteB.Checker

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents eraseInternalEvents_append)

variable {World : Type}

/-- **The Mach side as a `Sem`**: the lowered program's resumed steps (`src`), `MachEvStep`
(`tgt`). -/
def machSem (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program) : Sem where
  Src := State World
  Tgt := MachEv.State World
  Ev := Event
  srcStep s e s' := resumeStep (FullSsa.step runtime code) s = .next e s'
  tgtStep t e t' := MachEvStep arch abi prog tbl runtime t e t'
  erase := eraseInternalEvents
  erase_nil := by simp [eraseInternalEvents]
  erase_append := eraseInternalEvents_append

variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {tbl : MachEv.AbiTable World}
  {runtime : Runtime World} {code : FullSsa.Program}

/-- **What an accepted certificate gives** (`check_mach … = VALID` for every selected function,
the opaque `accepted`), one obligation per checker rule:

* the walk (`next_event`) with `subst` / `mem_read` (the latest write; disjointness proved or the
  path rejected), barrier pairing and `Gc` (only value-level nodes survive): `ob.step`;
* cut ranks and path lengths (`cut_rank`, `len < M`): `ob.rank`; paths end at the first cut the
  target reaches (`CC_END`): `ob.determined`;
* target coverage (`tgt_cover`, `CC_COVER`, gate (a)): the path existence in `ob.step` / `ob.start`;
* the exits `Return` / `TailCall` / `Unreachable` / `Raise` (`SegEnd::Raise`: the runtime raise row
  on `(ctx, class, reason)` throws `(class, reason)`, traces erased per SCOPE-STACKTRACE, as
  `FullSsa`'s `Raise`): `ends`;
* the boot: the entry state is at the entry cut's contract with the lowered initial state:
  `start`, from a lowered initial state that is safe (`SafeFrom`). Rules that hold only because
  the source does not go wrong (a fused test such as `TestArity` / `IsTaggedTuple` on a boxed
  non-tuple, `.malformed` in `FullSsa`, which the Rust checker does not tag-check) read it off the
  index: the instantiation of `Inv` carries `SafeFrom σs`, kept along source steps. At the top it
  is the source safety the hop chain already has (`SafeHop`, `hop_noBadAhead`). -/
structure CheckMachSound (accepted : Prop) (arch : MachEv.Arch) (abi : MachEv.Abi)
    (prog : MachEv.Prog) (tbl : MachEv.AbiTable World) (runtime : Runtime World)
    (code : FullSsa.Program) (cert : MachRel.Cert) : Prop where
  sound : accepted → ∃ C : Checked (machSem arch abi prog tbl runtime code),
    Obligations C ∧
    (∀ x σs σt output final, RelI C x σs σt → MachEv.Ends arch abi prog tbl σt output final →
      ∃ k before σs' last, RelSeg (stepEdge (resumeStep (FullSsa.step runtime code))) σs k before σs' ∧
        resumeStep (FullSsa.step runtime code) σs' = .done last final ∧
        eraseInternalEvents (before ++ last) = eraseInternalEvents output) ∧
    ∀ (s0 : MachEv.State World) (f : Nat) (fc : MachRel.FuncCert) (process : Process World)
      (args : List FullVal), MachEv.Init arch abi prog f s0 → cert.funcs s0.func = some fc →
      Sim.F0.BootOk arch abi prog s0 fc process args →
      SafeFrom (resumeStep (FullSsa.step runtime code)) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
      ∃ x, RelI C x (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0

theorem srcSteps_relSeg {σs σs' : State World} {evs : Trace}
    (h : (machSem arch abi prog tbl runtime code).SrcSteps σs evs σs') :
    ∃ k, RelSeg (stepEdge (resumeStep (FullSsa.step runtime code))) σs k evs σs' := by
  exact srcSteps_rec
    (P := fun a evs b => ∃ k, RelSeg (stepEdge (resumeStep (FullSsa.step runtime code))) a k evs b)
    (fun s => ⟨0, .nil s⟩) (fun step ⟨k, path⟩ => ⟨k + 1, .cons step path⟩) h

/-- `MachEv` states reachable from `s0`. -/
def ReachFromM (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (s0 t : MachEv.State World) : Prop :=
  ∃ k tr, RelSeg (MachEvStep arch abi prog tbl runtime) s0 k tr t

/-- **The bridge (proved)**: an accepted certificate's `Checked` with its obligations is a ranked
simulation of `MachEv` into the resumed lowered program, on the states reachable from `s0`,
related at `s0` with nothing owed, whose related states satisfy `guard`. -/
theorem machSim_of_certSim (C : Checked (machSem arch abi prog tbl runtime code))
    (ob : Obligations C) {s0 : MachEv.State World} {start0 : State World}
    (start : ∃ x, RelI C x start0 s0)
    (ends : ∀ x σs σt output final, RelI C x σs σt → MachEv.Ends arch abi prog tbl σt output final →
      ∃ k before σs' last, RelSeg (stepEdge (resumeStep (FullSsa.step runtime code))) σs k before σs' ∧
        resumeStep (FullSsa.step runtime code) σs' = .done last final ∧
        eraseInternalEvents (before ++ last) = eraseInternalEvents output)
    {guard : MachEv.State World → Prop}
    (guarded : ∀ t σs x, ReachFromM arch abi prog tbl runtime s0 t → RelI C x σs t → guard t) :
    ∃ hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 start0 [] ∧ ∀ {m s owed}, hop.related m s owed → guard m := by
  have sim := certSimM_of_obligations C ob
  refine ⟨{ related := fun t σs owed => owed = [] ∧ ReachFromM arch abi prog tbl runtime s0 t ∧
              ∃ x, RelI C x σs t
            Rank := Nat
            lt := (· < ·)
            wf := Nat.lt_wfRel.wf
            trans := Nat.lt_trans
            total := fun a b => Nat.lt_trichotomy a b
            rank := fun t σs _ => rankOf C σs t
            continuing := ?_
            finished := ?_
            realize := ?_ }, ⟨rfl, ⟨0, [], .nil s0⟩, start⟩, ?_⟩
  · rintro t σs owed ⟨rfl, ⟨k0, tr0, reach⟩, x, hx⟩ - output t' step
    obtain ⟨⟨x0, hx0, hμ0⟩, -⟩ := rankOf_spec hx
    obtain ⟨x', σs', evs, herase, hrel', hmv⟩ := sim x0 σs t output t' hx0 step
    have reach' : ReachFromM arch abi prog tbl runtime s0 t' :=
      ⟨k0 + 1, tr0 ++ output, by simpa using reach.append (.cons step (.nil t'))⟩
    rcases hmv with hplus | ⟨rfl, rfl, hlt⟩
    · obtain ⟨s1, e, es, h1, h2, rfl⟩ := hplus
      obtain ⟨k, path⟩ := srcSteps_relSeg h2
      refine ⟨k + 1, e ++ es, σs', [], .cons h1 path, ⟨rfl, reach', x', hrel'⟩, ?_,
        fun hk => absurd hk (Nat.succ_ne_zero k)⟩
      simpa [machSem] using herase.symm
    · refine ⟨0, [], _, [], .nil _, ⟨rfl, reach', x', hrel'⟩, by simpa [machSem] using herase.symm, ?_⟩
      intro _
      show rankOf C _ t' < rankOf C _ t
      have hle := (rankOf_spec hrel').2 x' hrel'
      omega
  · rintro t σs owed ⟨rfl, -, x, hx⟩ - output final ended
    obtain ⟨k, before, σs', last, path, done, events⟩ := ends x σs t output final hx ended
    exact ⟨k, before, σs', last, path, done, by simpa using events⟩
  · rintro t σs owed ⟨rfl, -, -⟩ - nonempty
    exact absurd rfl nonempty
  · rintro m s owed ⟨-, reach, x, hx⟩
    exact guarded m s x reach hx

/-- **Cut gate (b): an accepted certificate gives the second hop** — `CheckMachSound` and the
guard on the related reachable states give `machSim_narrow_lc`'s shape from the same boot facts:
a ranked simulation of `MachEv` into the resumed lowered program, related at the boot state and the
lowered initial state with nothing owed, every related state satisfying `guard` (at the call site,
K2's `GuardLC`). -/
theorem machSim_of_checkMach {accepted : Prop} {cert : MachRel.Cert}
    (snd : CheckMachSound accepted arch abi prog tbl runtime code cert) (acc : accepted)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init arch abi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (boot : Sim.F0.BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (resumeStep (FullSsa.step runtime code)) (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    {guard : MachEv.State World → Prop}
    (guarded : ∀ (C : Checked (machSem arch abi prog tbl runtime code)), Obligations C →
      ∀ t σs x, ReachFromM arch abi prog tbl runtime s0 t → RelI C x σs t → guard t) :
    ∃ hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed → guard m := by
  obtain ⟨C, ob, ends, start⟩ := snd.sound acc
  exact machSim_of_certSim C ob (start s0 f fc process args init hfc boot safe) ends (guarded C ob)

end BeamcProofs.RouteB.Checker
