import BeamcProofs.RouteB.Checker.MachSim
import BeamcProofs.Refine.EndsUpTo
import BeamcProofs.Sim.F0.Hop

/-!
# CUT-SWITCH composition skeleton (LV, lead 12-15 00:14)

The hop the cut switch puts in place of `Top/MachSimNarrow.machSim_run`: **from an accepted
`check_mach` certificate, a ranked simulation of `MachEv` into the resumed lowered program, in
`machSim_run`'s exact shape** (ends up to exit stack traces, `EndsUpTo`; the related states'
`MachEv.Guard`; liveness: a related dead end is a stuck lowered run).

Two layers.

1. **`machSim_cut_run` (proved).** From `CutSound`: `CheckMachSound` with the ends up to stack
   traces and the liveness field `dead` (P1 12-14 16:40: the shape of `machSim_run`'s third
   conjunct), and the guard on related reachable states (GuardLC). The proof is
   `machSim_of_certSim`'s with the two additions carried through.
2. **`CutPremises` (the named premises).** What is not proved yet, one field per block, each
   docstring tagged `[open owner]` or `[proved Lemma]` (`scripts/cut-premises.sh` lists and counts
   them). `cutSound_of` (proved) assembles `CutSound` from them, so the list is the whole gap: the
   instance `C` (the walk interface's `Checked`, LV `CutWalk`), the obligations on it, the exits,
   the boot, liveness and the guard. The step obligation is split into its sources (V2 `walk_coh`,
   rule 6 barriers, rule 8 src walk, rule 9 decisions, E2 `segprod_sound`) and its glue.

Not in the closure: nothing in `Top` imports this file; the switch PR replaces `machSim_run`'s call.
-/

namespace BeamcProofs.RouteB.Checker.CutCompose

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents)

variable {World : Type}

/-! ## Layer 1: the hop from `CutSound` -/

/-- The lowered resumed step. -/
abbrev low (runtime : Runtime World) (code : FullSsa.Program) := resumeStep (FullSsa.step runtime code)

/-- **The exits** (rule 10): a related `MachEv` end is matched by lowered steps to a lowered end,
up to exit stack traces (`EndsUpTo`, SCOPE-STACKTRACE / ERASED-STRIP). -/
def EndsOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) : Prop :=
  ∀ x σs σt output final, RelI C x σs σt → MachEv.Ends arch abi prog tbl σt output final →
    ∃ k before σs' last, RelSeg (stepEdge (low runtime code)) σs k before σs' ∧
      EndsUpTo (stepEnds (low runtime code)) σs' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents output

/-- **The boot** (rule 12): every boot state of a safe source run enters a cut contract with the
lowered initial state (the source's safety, `SafeFrom`, is carried by the path invariant: the src
walk's rows step only from a state that does not get stuck, P2 rule 8). -/
def BootOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program) (cert : MachRel.Cert)
    (C : Checked (machSem arch abi prog tbl runtime code)) : Prop :=
  ∀ (s0 : MachEv.State World) (f : Nat) (fc : MachRel.FuncCert) (process : Process World)
    (args : List FullVal), MachEv.Init arch abi prog f s0 → cert.funcs s0.func = some fc →
    Sim.F0.BootOk arch abi prog s0 fc process args →
    SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
    ∃ x, RelI C x (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0

/-- **Liveness** (`dead`, P1 12-14 16:40; `machSim_run`'s third conjunct): a related `MachEv` state
that cannot step, has no end and is no permitted middle stop is matched by a stuck lowered run. -/
def DeadOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) : Prop :=
  ∀ x σs σt, RelI C x σs σt →
    (¬ ∃ trace m', MachEvStep arch abi prog tbl runtime σt trace m') →
    (¬ ∃ last final, MachEv.Ends arch abi prog tbl σt last final) →
    ¬ Sim.F0.MidStop arch abi prog tbl σt →
    ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (low runtime code) σs n trace s' ∧
      FullSsa.step runtime code s' = .stuck

/-- **The guard** on the related states reachable from `s0` (K2's `GuardLC`: `LandingVal` / `InMem` /
`ChainHere`). -/
def GuardOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) : Prop :=
  ∀ s0 t σs x, ReachFromM arch abi prog tbl runtime s0 t → RelI C x σs t →
    MachEv.Guard arch abi prog tbl t

/-- **What an accepted certificate gives** for the cut hop: `CheckMachSound` with the exits up to
stack traces and the liveness and guard fields. -/
structure CutSound (accepted : Prop) (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable World) (runtime : Runtime World) (code : FullSsa.Program)
    (cert : MachRel.Cert) : Prop where
  sound : accepted → ∃ C : Checked (machSem arch abi prog tbl runtime code),
    Obligations C ∧ EndsOb arch abi prog tbl runtime code C ∧
    BootOb arch abi prog tbl runtime code cert C ∧ DeadOb arch abi prog tbl runtime code C ∧
    GuardOb arch abi prog tbl runtime code C

variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {tbl : MachEv.AbiTable World}
  {runtime : Runtime World} {code : FullSsa.Program}

/-- **The cut hop, in `machSim_run`'s shape**: an accepted certificate (through `CutSound`) gives,
from every boot state of a certified function, a ranked simulation of `MachEv` into the resumed
lowered program, ends up to exit stack traces, related at the boot state with the lowered initial
state, every related state guarded, and a related dead end matched by a stuck lowered run. -/
theorem machSim_cut_run {accepted : Prop} {cert : MachRel.Cert}
    (snd : CutSound accepted arch abi prog tbl runtime code cert) (acc : accepted)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init arch abi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (boot : Sim.F0.BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
        (stepEdge (low runtime code)) (EndsUpTo (stepEnds (low runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed → MachEv.Guard arch abi prog tbl m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog tbl runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog tbl m last final) →
        ¬ Sim.F0.MidStop arch abi prog tbl m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (low runtime code) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck := by
  obtain ⟨C, ob, ends, start, dead, guarded⟩ := snd.sound acc
  have sim := certSimM_of_obligations C ob
  obtain ⟨x0, hx0⟩ := start s0 f fc process args init hfc boot safe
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
            realize := ?_ }, ⟨rfl, ⟨0, [], .nil s0⟩, x0, hx0⟩, ?_, ?_⟩
  · rintro t σs owed ⟨rfl, ⟨k0, tr0, reach⟩, x, hx⟩ - output t' step
    obtain ⟨⟨x1, hx1, hμ1⟩, -⟩ := rankOf_spec hx
    obtain ⟨x', σs', evs, herase, hrel', hmv⟩ := sim x1 σs t output t' hx1 step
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
    exact guarded s0 m s x reach hx
  · rintro m s owed ⟨-, -, x, hx⟩ noStep noEnd noStop
    exact dead x s m hx noStep noEnd noStop

/-! ## Layer 2: the named premises -/

/-- The obligations on `C`, one per field of `Obligations`. -/
def RankOb {S : Sem} (C : Checked S) : Prop := ∀ p ∈ C.paths, RankOk C.M C.cutRank p.shape

def StartOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c σs σt, C.Contract c σs σt →
    (∀ π, C.Inv c π 0 σs σt) ∧ ∃ p ∈ C.paths, Extends p c (fun _ => 0) 0

def DeterminedOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c π i b p q, p ∈ C.paths → q ∈ C.paths →
    Extends p c π i → Extends q c π i → p.choice i = b → q.choice i = b →
    p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
    (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut)

def StepOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs, S.erase evs = S.erase ev ∧
        (if p.shape.src i then S.SrcPlus σs evs σs' else σs' = σs ∧ evs = []) ∧
        (if i + 1 < p.shape.len then C.Inv c (push π i (p.choice i)) (i + 1) σs' σt'
         else C.Contract p.shape.endCut σs' σt' ∨ C.Exit σs' σt')

def ExitFinalOb {S : Sem} (C : Checked S) : Prop :=
  ∀ σs σt ev σt', C.Exit σs σt → ¬ S.tgtStep σt ev σt'

theorem obligations_of {S : Sem} {C : Checked S} (rank : RankOb C) (start : StartOb C)
    (determined : DeterminedOb C) (step : StepOb C) (exitFinal : ExitFinalOb C) : Obligations C :=
  ⟨rank, start, determined, step, exitFinal⟩

/-- **The named premises of the cut hop.** `C` is the walk interface's `Checked` instance and the
five step sources are the statements their owners deliver; each field is one block, tagged with
its status and owner. `scripts/cut-premises.sh` lists them. -/
structure CutPremises (accepted : Prop) (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable World) (runtime : Runtime World) (code : FullSsa.Program)
    (cert : MachRel.Cert) (C : Checked (machSem arch abi prog tbl runtime code))
    (WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop) : Prop where
  /-- [open LV] rule 2: `RankOk` for every path. Comparison proved (`CertCheck/PathRank.path_valid`,
  main); shape lemmas `CutShape.moves_false_of_src` / `no_barrier_of_src`; assembly in `CutWalk`. -/
  rank : accepted → RankOb C
  /-- [open LV] rule 3: prefix-determined. Proved: `ArmsReach.ArmRun.det` (main),
  `TgtCover` path uniqueness (#1637); `CutShape.shape_determined`; wiring in `CutWalk`. -/
  determined : accepted → DeterminedOb C
  /-- [open LV] rule 4 + rule 11 + walk start: a contract starts every index and some path leaves
  the cut. Coverage proved (`TgtCover.tgt_cover_sound`, #1637); contract (rule 11) open. -/
  start : accepted → StartOb C
  /-- [open V2] rule 5: `walk_coh` / `cohAt_iter` (`RouteB/Checker/Walk.lean`). Proved, no sorry,
  on `feat/v2-cc-samples` `65befb48` (lands with #1561); open here until it is on main. Its step
  premises (`StepPrem`: `eff` from E2, `bar` from rule 6, `fa` / `sia` / `faMid` V2's own) are
  consumed by `step_glue`. -/
  walk_coh : accepted → WalkCoh
  /-- [open P1] rule 6: barrier pairing (`pair_barrier`), the src barrier step. -/
  barrier : accepted → Barrier
  /-- [open P2] rule 8: `SsaSym/SrcWalk.lean` `src_rows_sound` / `src_edge_sound` /
  `src_taken_sound` / `src_exit_rows` (`feat/p2-rule8-src-walk`). -/
  src_walk : accepted → SrcWalk
  /-- [open B3] rule 9: decisions (#1646 `RouteB/Checker/WordRule.lean` `RuleSound` / `word_rule_sound_of`). -/
  decide : accepted → Decide
  /-- [open V2] E2 `segprod_sound` (data class, P1 12-15 04:57; control class L1): the producer's segments are what the machine does. -/
  segprod : accepted → Segprod
  /-- [open P1] the callee contract `CalleeOk f` (P1 12-15 03:20): a run of a directly called
  compiled function from its entry back to the return address keeps L1's `CallBack` machine clauses
  (frame, SP / ctx / CSRs, the caller frame's non-root slots, ctx's frame rule); L1
  `callFunc_back`'s premise. Function-level induction (call depth / fuel) at the composition. -/
  callee : accepted → Callee
  /-- [open LV] the step obligation from its sources (`CutWalk`). -/
  step_glue : WalkCoh → Barrier → SrcWalk → Decide → Segprod → Callee → StepOb C
  /-- [open LV] rule 10: an exit is final on the tgt side. -/
  exit_final : accepted → ExitFinalOb C
  /-- [open LV] rule 10: exits matched up to stack traces (L1 `E2/Glue` `ret_word` /
  `tailJmpFunc_words`; P2 `src_exit_rows`). -/
  ends : accepted → EndsOb arch abi prog tbl runtime code C
  /-- [open G7] rule 12: boot. `machBoot_wiring` is on main (`Top/MachSimBoot.lean`); `start_sound`
  (G7 since 12-16, was B3) remains. Close 12-20 12:00 UTC. -/
  boot : accepted → BootOb arch abi prog tbl runtime code cert C
  /-- [open LV] liveness `dead`: rule 4 coverage + `MachEv` per-step totality on checked
  instructions; a guard failure paired with the src failing at the same point. -/
  dead : accepted → DeadOb arch abi prog tbl runtime code C
  /-- [open K2] the guard on related reachable states (GuardLC, as `machSim_run`). -/
  guard : accepted → GuardOb arch abi prog tbl runtime code C

/-- **The named premises give `CutSound`** (proved): nothing else is assumed. -/
theorem cutSound_of {accepted : Prop} {cert : MachRel.Cert}
    {C : Checked (machSem arch abi prog tbl runtime code)} {WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop}
    (P : CutPremises accepted arch abi prog tbl runtime code cert C WalkCoh Barrier SrcWalk Decide
      Segprod Callee) :
    CutSound accepted arch abi prog tbl runtime code cert :=
  ⟨fun acc => ⟨C, obligations_of (P.rank acc) (P.start acc) (P.determined acc)
      (P.step_glue (P.walk_coh acc) (P.barrier acc) (P.src_walk acc) (P.decide acc) (P.segprod acc)
        (P.callee acc))
      (P.exit_final acc), P.ends acc, P.boot acc, P.dead acc, P.guard acc⟩⟩

/-- **The cut hop from the named premises**, in `machSim_run`'s shape. -/
theorem machSim_cut_run_of {accepted : Prop} {cert : MachRel.Cert}
    {C : Checked (machSem arch abi prog tbl runtime code)} {WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop}
    (P : CutPremises accepted arch abi prog tbl runtime code cert C WalkCoh Barrier SrcWalk Decide
      Segprod Callee) (acc : accepted)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init arch abi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (boot : Sim.F0.BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
        (stepEdge (low runtime code)) (EndsUpTo (stepEnds (low runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed → MachEv.Guard arch abi prog tbl m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog tbl runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog tbl m last final) →
        ¬ Sim.F0.MidStop arch abi prog tbl m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (low runtime code) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck :=
  machSim_cut_run (cutSound_of P) acc init hfc boot safe

end BeamcProofs.RouteB.Checker.CutCompose
