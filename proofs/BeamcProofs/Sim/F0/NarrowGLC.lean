import BeamcProofs.Sim.F0.NarrowLCL
import BeamcProofs.Sim.F0.Chain

/-!
# The second hop gives the first hop's guard `GuardLC` (G4-try)

`machSim_narrow_live_glc`: the narrow live hop (`machSim_narrow_live_lcl`, on the states reachable
from boot) whose related states satisfy K2's `GuardLC` over the object's stack-map rows `rows`:

* `GuardL`: the call-site guard and `LandingVal` (`flight_landing`);
* `InMem`: `OffInMem ∧ OffSeparated ∧ BinsInMem ∧ BinsSeparated ∧ XExtraSep` (`reach_inMem`);
* `ChainHere` (`chainHere_of_chainHereF`): the collector's walk at a collecting runtime call ahead,
  from the in-flight `ChainHereF` (the frame link word `E`, in the stack), the object's rows agreeing
  with the program (`RowsAgree`), the boot landing having no row (`entryNoRow`), and
  * `CollectsAt`: the `Label`s up to the call are `MachEv` steps (`labels_path`); the state at the
    call is related too (`RankedSimulationRel.replay`), so its call-site guard gives the call's
    stack roots (`CallSiteOk`); a call with stack roots has a safepoint (`safepointOf`);
  * `CurRootsInStack`: the StackMap slots lie in the frame (`RootsInFrame`), below `E`.

Program facts, named premises until their rules land: `noCmp` (no call site's callee is
`CallRt BifCmp`: E1's certified relocations, CERT-RT-RELOCS), `inFrame` (V2's function-level
`roots_in_frame`), `safepointOf` (a call with stack roots has a safepoint: the instance's
`machStackRoots`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-- **The `Label`s ahead are steps**: from a running state, a path of `Label` steps to the state at
the first op that is not a `Label` (`nextNonLabel`), same function, still running. -/
theorem labels_path {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ops : List mach.MachOp} :
    ∀ (n : Nat) (s : MachEv.State W), ops.length - s.m.pc = n → s.outcome = .running →
      prog.funcs[s.func]? = some ops →
      ∃ k s', RelSeg (MachEvStep arch abi prog tbl runtime) s k [] s' ∧ s'.func = s.func ∧
        s'.m.pc = nextNonLabel ops s.m.pc ∧ s'.outcome = .running := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn running hops
    by_cases lbl : ∃ l, ops[s.m.pc]? = some (.Label l)
    · obtain ⟨l, hl⟩ := lbl
      have lt : s.m.pc < ops.length := (List.getElem?_eq_some_iff.mp hl).1
      let s1 : MachEv.State W := { s with m := s.m.adv }
      have step : MachEvStep arch abi prog tbl runtime s [] s1 :=
        .localOp running hops (.label hl) (HeapLimitKept.of_mem rfl)
      obtain ⟨k, s', path, hf, hpc, hr⟩ :=
        ih (ops.length - s1.m.pc) (by simp only [s1, MState.adv]; omega) s1 rfl running hops
      refine ⟨k + 1, s', by simpa using RelSeg.cons step path, hf, ?_, hr⟩
      rw [hpc]
      exact nextNonLabel_label hl
    · refine ⟨0, s, .nil s, rfl, ?_, running⟩
      unfold nextNonLabel
      split
      · rename_i lt
        split
        · rename_i l hl
          exact absurd ⟨l, by rw [List.getElem?_eq_getElem lt, hl]⟩ lbl
        · rfl
      · rfl

/-- **`CollectsAt` on the related states**: at a collecting runtime call ahead, its stack roots
(the related state at the call: `CallSiteOk`) and its safepoint (`safepointOf`). -/
theorem collectsAt_of_related {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {S : Type} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop}
    (hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
      srcEdge srcEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → MachEv.Guard arch abi prog tbl m)
    (safepointOf : ∀ g k, (prog.stackRoots g (k + 1)).isSome → (∃ c, tbl.calleeAt prog g k = some c) →
      SafepointCallAt prog g k)
    {m : MachEv.State W} {s : S} {owed : Trace} (related : hop.related m s owed)
    (running : m.outcome = .running) : CollectsAt prog tbl m := by
  intro ops hops c call collects
  obtain ⟨k, m', path, hf, hpc, _⟩ :=
    labels_path (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) _ m rfl running hops
  obtain ⟨_, _, _, _, _, related', _⟩ := hop.replay path related
  have call' : tbl.calleeAt prog m'.func m'.m.pc = some c := by rw [hf, hpc]; exact call
  have site := (hopGuard related').1 c call'
  have roots : (prog.stackRoots m.func (nextNonLabel ops m.m.pc + 1)).isSome := by
    have := (site.2.2.2.2.2 collects).1
    rw [hf, hpc] at this
    exact this
  exact ⟨roots, safepointOf _ _ roots ⟨c, call⟩⟩

/-- **`PreHere` on the related states** (`THUNK-RETURN-ROWPRE`, K2): at a runtime call ahead past
`Label`s, the state is in the called row's domain. The `Label`s up to the call are steps whose
states are related too (`RankedSimulationRel.replay`), and the related state at the call meets the
row's `pre` (`PreAt`, the hop's in-flight invariant); `RowSem.pre` reads no pc (`RowSem.pre_adv`),
so it holds before the `Label`s. -/
theorem preHere_of_related {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {S : Type} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop}
    (hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
      srcEdge srcEnds)
    (hopPre : ∀ {m s owed}, hop.related m s owed → PreAt arch abi prog tbl m) :
    ∀ (n : Nat) {m : MachEv.State W} {s : S} {owed : Trace}, hop.related m s owed →
      ∀ ops, prog.funcs[m.func]? = some ops → ops.length - m.m.pc = n →
      m.outcome = .running → ∀ c, tbl.calleeAt prog m.func (nextNonLabel ops m.m.pc) = some c →
        (tbl.row c).sem.pre arch abi prog m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m s owed related ops hops hn running c hc
    by_cases lbl : ∃ l, ops[m.m.pc]? = some (.Label l)
    · obtain ⟨l, hl⟩ := lbl
      have lt : m.m.pc < ops.length := (List.getElem?_eq_some_iff.mp hl).1
      let m1 : MachEv.State W := { m with m := m.m.adv }
      have step : MachEvStep arch abi prog tbl runtime m [] m1 :=
        .localOp running hops (.label hl) (HeapLimitKept.of_mem rfl)
      have path : RelSeg (MachEvStep arch abi prog tbl runtime) m 1 [] m1 := by
        simpa using RelSeg.cons step (RelSeg.nil m1)
      obtain ⟨_, _, _, _, _, related1, _⟩ := hop.replay path related
      have hc1 : tbl.calleeAt prog m1.func (nextNonLabel ops m1.m.pc) = some c := by
        show tbl.calleeAt prog m.func (nextNonLabel ops m.m.adv.pc) = some c
        simp only [MState.adv]
        rw [nextNonLabel_label hl]
        exact hc
      have pre1 := ih (ops.length - m1.m.pc) (by simp only [m1, MState.adv]; omega) related1 ops
        hops rfl running c hc1
      exact (RowSem.pre_adv _ m).mp pre1
    · have e : nextNonLabel ops m.m.pc = m.m.pc := by
        unfold nextNonLabel
        split
        · rename_i lt
          split
          · rename_i l hl
            exact absurd ⟨l, by rw [List.getElem?_eq_getElem lt, hl]⟩ lbl
          · rfl
        · rfl
      rw [e] at hc
      exact hopPre related running c hc

/-- **The second hop gives `GuardLC`** (x86-64): the narrow live hop on the states reachable from
boot, whose related states satisfy K2's first-hop guard over the object's rows `rows`. -/
theorem machSim_narrow_live_glc {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    {rows : Nat → Option (Nat × List FLoc)}
    (archOk : ArchOk Arch.x86) (abiOk : AbiOk abi)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W Arch.x86 abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    (agree : RowsAgree prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) rows)
    (entryNoRow : rows prog.entryRet.toNat = none)
    (noCmp : ∀ g k, (abiTable (W := W) Arch.x86 thunkOf unpack exportOf).calleeAt prog g k ≠
      some (.rt .BifCmp))
    (inFrame : ∀ g, RootsInFrame Arch.x86 prog g)
    (safepointOf : ∀ g k, (prog.stackRoots g (k + 1)).isSome →
      (∃ c, (abiTable (W := W) Arch.x86 thunkOf unpack exportOf).calleeAt prog g k = some c) →
      SafepointCallAt prog g k)
    {s0 : MachEv.State W} {f : Nat} (init : Init Arch.x86 abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk Arch.x86 abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) runtime)
        (MachEv.Ends Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        GuardLC Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) rows m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends Arch.x86 abi prog
          (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) m last final) →
        ¬ MidStop Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime code))
          s n trace s' ∧ FullSsa.step runtime code s' = .stuck := by
  obtain ⟨hop, start, rel, dead⟩ := machSim_narrow_live_lcl (runtime := runtime) archOk abiOk
    (.inl rfl) xretNotEntry chk xretNe linked applyFree exportsFree traces init hfc boot one safe
  refine ⟨hop, start, fun {m s owed} related => ?_, dead⟩
  obtain ⟨g, -, hereF, -, om, bm, xs, lim, lv⟩ := rel related
  refine ⟨⟨g, lv⟩, ?_, fun running ops hops c hc =>
    preHere_of_related hop (fun r => (rel r).2.2.2.1) _ related ops hops rfl running c hc, ⟨om, bm, xs⟩, lim⟩
  refine chainHere_of_chainHereF agree entryNoRow rfl noCmp
    (collectsAt_of_related hop (fun r => (rel r).1) safepointOf related)
    (hereF rfl) (fun q rs hq off hoff => ?_)
  have := inFrame m.func q rs hq _ hoff off rfl
  omega

end BeamcProofs.Sim.F0.Narrow
