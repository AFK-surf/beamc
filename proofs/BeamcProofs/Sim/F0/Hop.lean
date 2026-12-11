/-
# F0: the MachEv → lowered FullSsa hop (F0 ledger rows 21 and 22)

* `boundary_flight`: from every boundary (`HopR`) the current row's instance finishes
  (`Sim/F0/HopRows.lean`, by induction on the rank of empty instances);
* `init_flight`: from the boot state (`MachEv.Init`) the entry template (`entry_probe` /
  `preFrame_leaf`, `cold_grow` for every grow post-state, `FrameEnter` for every post-state,
  `entry_body`) runs to the first row's boundary, related to the initial source state;
* `f0_hop` (**row 21**, the second hop of `BackendSim.simulates`): a `RankedSimulationRel` of
  `MachEv` into the resumed lowered program, related at the boot state and the initial source
  state with nothing owed, every related state satisfying the call-site guard `MachEv.Guard`
  (`compose`'s `hopGuard`); `f0_simulates` composes it with any first hop whose guard is
  `MachEv.Guard`, giving `BackendSim.simulates`' shape;
* `f0_hop_live` (**row 22**): the same hop, whose related states each step, end, or are at a
  permitted middle terminal (`MachEv.Halts`, `MachEv.StackExit`): the `deadEnd` premise of
  `progress_of_hops_avoid`; `f0_progress` gives native progress from the first hop's local progress
  and the source's safety.

Premises: `HopOk` (`Sim/F0/HopRows.lean`), the boot facts of `entry_body` (the arguments in the
argument registers, an empty mailbox, equal worlds: the top theorem's premises, `MachRel`'s
header), the source's safety from its entry (`SafeFrom`, a premise of `BackendSim.simulates`),
and, temporarily, `ExitStacktraceErased`. Row 22 also needs a trace for `raise`
(`TraceReprTotal`, `R-RT-Raise`) and `FrameEnter` post-states to exist (`FrameEnterTotal`, proved
for both targets: `frameEnterTotal_x86`, `frameEnterTotal_a64`).
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.FrameEnter

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents eraseRuntimeEvents_append)
open BeamcProofs.Sim (EventPath)
open MachEv MachRel

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {p : ssa.SsaProgram} {code : FullSsa.Program} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stop : MachEv.State W → Prop}

/-- **Every boundary finishes.** -/
theorem boundary_flight (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    {s : MachEv.State W} {t : FullMachine.State W}
    (hr : HopR arch abi prog cert bootSp runtime code s t) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (1, b) s t
      [] := by
  obtain ⟨fc, hfc, -⟩ := hr.1.here
  obtain ⟨rank, rows⟩ := ok.rows s.func fc hfc
  suffices key : ∀ n (t : FullMachine.State W), rank t.frame.point.pc = n →
      HopR arch abi prog cert bootSp runtime code s t →
      ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (1, b) s t
        [] from key _ t rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro t hn hr
    obtain ⟨rel, stk, safe⟩ := hr
    have at_ : At arch abi prog cert bootSp runtime code s t fc := ⟨rel, stk, safe, hfc⟩
    have ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank :=
      fun t' hr' lt => ihn _ (by omega) t' rfl hr'
    have wf := (ok.certWf s.func fc hfc).2
    rcases rows _ _ at_.op with
      ⟨n', iat, sok, rk⟩ |
      ⟨d, ins, sigs, kind, typed, iat, sok, rk⟩ |
      ⟨cost, ops, moves, k, iat, rok, coldOk, rk⟩ |
      ⟨target, args, b, empty, tat, hb, jok, nodup, typedEdge, rk⟩ |
      ⟨vs, v, tat, hv, rok⟩ |
      ⟨tag, reason, tat, rok⟩ |
      ⟨m, f, args, tat, rok, f0, builtin⟩
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      exact flight_line at_ ih row lowered sok rk
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      exact flight_const at_ ih kind typed row lowered sok rk
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      rw [lowered_reds lowered] at row
      exact flight_reds ok hHalt at_ ih row rok coldOk rk
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      obtain ⟨len, rfl⟩ := lowered_jump hb lowered
      exact flight_jump ok at_ ih row jok nodup len typedEdge rk
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      rw [lowered_return lowered, hv] at row
      exact flight_return ok at_ row rok
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      obtain ⟨cls, hc, rfl⟩ := lowered_raise lowered
      exact flight_raise ok erased hHalt hTrace at_ row (rok cls hc)
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      rw [lowered_tail lowered] at row
      exact flight_tail ok erased hHalt at_ row rok f0 builtin

/-- The boot facts of the entry template (`entry_body`'s premises on the arguments, the
mailbox and the world; `MachRel`'s header, "Left to the top theorem's premises"). -/
structure BootOk (arch : Arch) (abi : Abi) (prog : Prog) (s0 : MachEv.State W) (fc : FuncCert)
    (process : Process W) (args : List FullVal) : Prop where
  count : args.length = fc.entry.length
  argsRepr : ∀ (j : Nat) id r v, fc.entry[j]? = some id → arch.cArgs[j]? = some r →
    args[j]? = some v →
    ∃ ty, SsaSym.TyIs fc.fn id ty ∧ LaneRepr (heapView arch prog s0) ty (s0.m.regs r) v
  typed : SsaSym.RegsTyped fc.fn fc.entry (fun n => args[n]?)
  world : s0.proc.world = process.world
  mailbox : ArgsRepr (heapView arch prog s0) s0.proc.mailbox
    (process.mailbox.messages.map (·.value))

/-- **The entry template finishes**, from the boot state to the first row's boundary. -/
theorem init_flight (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      stop u ∨ ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ r, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime code
      stop r s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] := by
  let tbl := abiTable (W := W) arch thunkOf unpack exportOf
  let t0 : FullMachine.State W := State.initial ⟨fc.modAtom, fc.base⟩ process args
  obtain ⟨ops, moves, hops, entry⟩ := ok.entries s0.func fc hfc
  -- From `PreFrame`: the frame step and the body to the first boundary.
  have body : ∀ u : MachEv.State W, PreFrame arch abi prog s0 u →
      EntryBodyOk arch abi prog s0.func fc ops moves u.m.pc →
      ∃ b, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime
        code stop (2, b) u t0 [] := by
    intro u pre bok
    have hfu : u.func = s0.func := pre.func
    have hfcU : cert.funcs u.func = some fc := by rw [hfu]; exact hfc
    have hopsU : prog.funcs[u.func]? = some ops := by rw [hfu]; exact hops
    have bokU : EntryBodyOk arch abi prog u.func fc ops moves u.m.pc := by rw [hfu]; exact bok
    have fromBoundary : ∀ {m' : MState} {ent : Bool}, EnterStep arch prog ops u m' ent →
        ∃ b, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime
          code stop (1, b) { u with m := m', entered := ent } t0 [] := by
      intro m' ent enter
      obtain ⟨sb, run, rel⟩ := entry_body (tbl := tbl) (runtime := runtime) ok.archOk ok.abiOk ok.hv
        ok.pok ok.fits pre hfcU bokU process args boot.count boot.argsRepr boot.typed boot.world
        boot.mailbox enter
      obtain ⟨b, h⟩ := boundary_flight ok erased hHalt hTrace (s := sb) (t := t0)
        (bootSp := s0.m.regs arch.spReg) ⟨rel, rfl, safe⟩
      exact MFlight.ofRun (fun h => (h rfl).elim) run rfl h
    rcases bokU.frame with ⟨h0, -, -⟩ | ⟨hf, ⟨fr, hfr, hfe⟩, -, -⟩
    · obtain ⟨b, h⟩ := fromBoundary (m' := u.m) (ent := u.entered) (.inl ⟨h0, rfl, rfl⟩)
      exact ⟨0, Flight.mono h (rlt_left (by decide))⟩
    · have nz : fr.val ≠ 0 := by rw [hfr]; exact hf
      have hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr) := opAt_of hopsU hfe
      have noExit : u.proc.pendingExit = none := pre.pending
      exact ⟨0, MFlight.atEnter (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert (s0.m.regs arch.spReg) runtime code) (stop := stop)
        (s := t0) (owed := []) pre.running hop nz noExit (fun h => (h rfl).elim)
        ((hEnter u fr hf hfr).symm) (a := 1) (fun m' post =>
          fromBoundary (.inr ⟨hf, rfl, fr, hfr, hfe, post⟩))⟩
  rcases entry with ⟨leaf, bok⟩ | ⟨probe, bok⟩
  · -- The stack check elided.
    have pc0 : s0.m.pc = 0 := init.2.1
    obtain ⟨b, h⟩ := body s0 (preFrame_leaf init leaf) (by rw [pc0]; exact bok)
    exact ⟨_, h⟩
  · -- The probe, and `cold_grow` for every grow post-state.
    rcases entry_probe runtime ok.archOk ok.pok init hops probe with
      ⟨m5, run, pc5, pre⟩ | ⟨mg, run, callee, site, post⟩
    · obtain ⟨b, h⟩ := body _ pre (by show EntryBodyOk _ _ _ _ _ _ _ m5.pc; rw [pc5]; exact bok)
      obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl h
      exact ⟨_, h'⟩
    · have running : ({ s0 with m := mg } : MachEv.State W).outcome = .running := init.2.2.2.1
      have noExit : ({ s0 with m := mg } : MachEv.State W).proc.pendingExit = none :=
        init.2.2.2.2.2.2.2.2.1
      have callAt := MFlight.atCall (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert (s0.m.regs arch.spReg) runtime code) (stop := stop)
        (s := t0) (owed := []) running callee site noExit (fun h => (h rfl).elim)
        (.inr (hHalt _ ⟨running, _, callee, site, rfl⟩)) (a := 2) (fun tr sr sat => by
          obtain ⟨rfl, u, run2, pcU, pre⟩ := post tr sr sat
          obtain ⟨b, h⟩ := body u pre (by rw [pcU]; exact bok)
          exact .inr (MFlight.ofRun (fun h => (h rfl).elim) run2 rfl h))
      obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl callAt
      exact ⟨_, h'⟩

/-! ## Row 21: the hop -/

/-- **The hop's template simulation**, for any choice of permitted stops. -/
theorem f0Template (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi) (bootSp : BitVec 64) (runtime : Runtime W)
    (stop : MachEv.State W → Prop)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st) :
    TemplateSim
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      (fun m s owed => ∃ r, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime
        code stop r m s owed) RLt
      (finRank (midEdge := MachEvStep arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (midEnds := MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (low := FullSsa.step runtime code) (R := HopR arch abi prog cert bootSp runtime code)
        (stop := stop) (inv := MachEv.Guard arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf))) :=
  templateSim_of_flight (fun hr => let ⟨b, h⟩ := boundary_flight ok erased hHalt hTrace hr;
    ⟨(1, b), h⟩)

/-- The hop, for any choice of permitted stops. -/
noncomputable def f0Sim (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi) (bootSp : BitVec 64) (runtime : Runtime W)
    (stop : MachEv.State W → Prop)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st) :
    RankedSimulationRel
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (stepEdge (resumeStep (FullSsa.step runtime code)))
      (stepEnds (resumeStep (FullSsa.step runtime code))) :=
  (f0Template ok erased bootSp runtime stop hHalt hTrace).sim

/-- **F0 row 21, the second backend hop.** For every boot state of a certified program, a ranked
simulation of `MachEv` into the resumed lowered program, related at the boot state and the
initial source state with nothing owed, whose related states satisfy the call-site guard. -/
theorem f0_hop (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m := by
  refine ⟨f0Sim ok erased (s0.m.regs arch.spReg) runtime (fun _ => True) (fun _ _ => trivial)
    (fun _ => .inl trivial), ?_, fun related => flight_inv related⟩
  exact init_flight ok erased (fun _ _ => trivial) (fun _ => .inl trivial)
    (fun _ _ _ _ => .inl trivial) init hfc boot safe

/-- **`MACHEV-NONVALUE-NORMAL`, the F0 instance**: on F0, a `MachEv` state the second hop relates
that ends by `Ends.nonValueNormal` (a returned `THE_NON_VALUE` with class word `0`: `exit(normal)`,
the runtime's fallback, which FullSsa has no end for) is matched by the lowered program ending with
the same final, after a source segment with the same erased output. So on F0 this end is
never one without a source counterpart. It is `f0_hop`'s `finished` at the `nonValueNormal`
constructor: the hop's ends are all of `MachEv.Ends`, and its rows reach `nonValueNormal` only
where the source ends so (`Raise.lean` `ends_nonValueNormal_unique`, `HopRows.lean`
`tail_raised_ends`, `TailMfa.lean` `classNe` from `AbiOk.noClassZero`). The whole-program
invariant is `MACHEV-NONVALUE-NORMAL-GENERAL`. -/
theorem f0_nonValueNormal_sourced (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        m.outcome = .returned MachEv.theNonValue → m.proc.pendingExit = none →
        MachEv.ctxWord abi m .excClass = 0 →
        ∃ k before s' last, RelSeg (stepEdge (resumeStep (FullSsa.step runtime code))) s k before s' ∧
          stepEnds (resumeStep (FullSsa.step runtime code)) s' last
            (Final.exited (MachEv.exitOf MachEv.normalReason)) ∧
          eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents
            (owed ++ [Event.evExit (MachEv.exitOf MachEv.normalReason)]) := by
  obtain ⟨hop, start, -⟩ := f0_hop (runtime := runtime) ok erased init hfc boot safe
  exact ⟨hop, start, fun related out noExit h0 =>
    hop.finished related trivial (MachEv.Ends.nonValueNormal out noExit h0)⟩

/-- **F0 row 21, composed** (`BackendSim.simulates`' shape): with any first hop into `MachEv`
whose guard is the call-site guard, related at the native boot state and `s0`, a ranked
simulation of the native edges into the resumed lowered program related at the entries. -/
theorem f0_simulates {T : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi)
    (outer : RankedSimulationRel edge ends
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)))
    {t₀ : T} {s0 : MachEv.State W} (startOuter : outer.related t₀ s0 [])
    {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ sim : RankedSimulationRel edge ends (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      sim.related t₀ (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] := by
  obtain ⟨hop, start, guard⟩ := f0_hop ok erased init hfc boot safe
  exact composeAt outer hop guard startOuter start

/-! ## Row 22: progress -/

/-- The permitted middle terminals: an instance-level fail-stop at a runtime call, or the
stack-reservation exit. -/
def MidStop (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : MachEv.State W) :
    Prop :=
  Halts arch abi prog tbl s ∨ ∃ trace, StackExit arch abi prog tbl s trace

/-- The ABI decodes some stack trace from every recorded trace word (`R-RT-Raise`: `raise`
records `exc_trace = NIL` and a fresh raw trace, which decode). -/
def TraceReprTotal (abi : Abi) : Prop :=
  ∀ h w ws, ∃ st, abi.traceRepr h w ws st

/-- A nonzero `FrameEnter` of a function's own frame has a post-state (the save slots are
distinct words of the frame). Proved for `Arch.x86` and `Arch.a64` under `Prog.FrameFits`
(`frameEnterTotal_x86`, `frameEnterTotal_a64`, writing the saved registers into their slots). -/
def FrameEnterTotal (arch : Arch) (prog : Prog) : Prop :=
  ∀ (g : Nat) (m : MState), prog.frameSize g ≠ 0 →
    ∃ m', FrameEnterPost arch (prog.saved arch g) (prog.frameSize g) m m'

theorem frameEnterTotal_x86 {prog : Prog} (fits : prog.FrameFits Arch.x86) :
    FrameEnterTotal Arch.x86 prog := by
  intro g m hne
  obtain ⟨h1, h2⟩ := (fits g).resolve_left hne
  exact frameEnter_x86 m (by simpa [Arch.x86] using h1) h2

theorem frameEnterTotal_a64 {prog : Prog} (fits : prog.FrameFits Arch.a64) :
    FrameEnterTotal Arch.a64 prog := by
  intro g m hne
  obtain ⟨h1, h2⟩ := (fits g).resolve_left hne
  exact frameEnter_a64 m (by simpa [Arch.a64] using h1) h2

/-- **F0 row 22, the second hop's part.** The hop of `f0_hop`, whose related states each take a
step, end, or are at a permitted middle terminal: a dead end (`progress_of_hops`' `deadEnd`)
does not occur. -/
theorem f0_hop_live (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi) (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', Segment (resumeStep (FullSsa.step runtime code)) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck := by
  let stop := MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
  have hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
      stop m := fun _ h => .inl h
  have hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st := fun _ => .inr (traces _ _ _)
  refine ⟨f0Sim ok erased (s0.m.regs arch.spReg) runtime stop hHalt hTrace, ?_,
    fun related => flight_inv related, fun related noStep noEnd noStop =>
      TemplateSim.deadEnd (f0Template ok erased (s0.m.regs arch.spReg) runtime stop hHalt hTrace)
        stop (fun r nS nE nP => flight_stuckLocal r nS nE nP) related noStep noEnd noStop⟩
  exact init_flight ok erased hHalt hTrace
    (fun u fr hf hfr => .inr (by rw [hfr]; exact enters _ _ hf)) init hfc boot safe

/-- A `fault` state (after a `Trap`: `ud2` / `brk #0`) is dead: every `MachEvStep` and every
`Ends` constructor needs `outcome = .running` or `.returned`, and so do `Halts` and `StackExit`
(`progress_of_hops_avoid`'s `badDead`). -/
theorem fault_dead {tbl : AbiTable W} {s : MachEv.State W} (h : s.outcome = .fault) :
    (¬ ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s') ∧
      (¬ ∃ last final, MachEv.Ends arch abi prog tbl s last final) ∧
      ¬ MidStop arch abi prog tbl s := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, step⟩
    cases step <;> simp_all
  · rintro ⟨_, _, ends⟩
    cases ends <;> simp_all
  · rintro (⟨running, _⟩ | ⟨_, running, _⟩) <;> simp_all

/-- **A returned `THE_NON_VALUE` with a class word that is no class** (`MACHEV-EXCCLASS-INVALID`):
no pending exit, the class word non-zero and not one `excClassOf` decodes. The runtime ends such a
state uncaught (`scheduler.rs` `exit_reason_at_exit`, `exports.rs` `uncaught_exit_reason`, the
error-shaped arm); `MachEv` has no end for it (`Ends.uncaught` needs `ExcOf`). -/
def BadExcClass (abi : Abi) (s : MachEv.State W) : Prop :=
  s.outcome = .returned theNonValue ∧ s.proc.pendingExit = none ∧
    ctxWord abi s .excClass ≠ 0 ∧ abi.excClassOf (ctxWord abi s .excClass) = none

/-- A `BadExcClass` state is dead: it does not run, every `Ends` constructor fails on it (a
`returned` end needs a value, which `THE_NON_VALUE` represents none of; `uncaught` needs the class
decoded; `nonValueNormal` needs class `0`; the exits need a pending exit or a running state), and
`Halts` / `StackExit` need a running state. -/
theorem badExcClass_dead (notNonValue : FullReprNotNonValue) {tbl : AbiTable W}
    {s : MachEv.State W} (h : BadExcClass abi s) :
    (¬ ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s') ∧
      (¬ ∃ last final, MachEv.Ends arch abi prog tbl s last final) ∧
      ¬ MidStop arch abi prog tbl s := by
  obtain ⟨out, noExit, nonZero, noCls⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, step⟩
    cases step <;> simp_all
  · rintro ⟨_, _, ends⟩
    cases ends with
    | pendingAtReturn _ hp => rw [noExit] at hp; cases hp
    | returned hw _ hr =>
      rw [out] at hw
      cases hw
      exact notNonValue _ _ hr
    | uncaught _ _ _ hexc =>
      unfold MachEv.ExcOf at hexc
      have hc := hexc.1
      rw [noCls] at hc
      cases hc
    | nonValueNormal _ _ h0 => exact nonZero h0
    | exited running => rw [out] at running; cases running
  · rintro (⟨running, _⟩ | ⟨_, running, _⟩) <;> simp_all

/-- The dead states the second hop rules out ahead of every state it relates: `fault` (after a
`Trap`, `fault_dead`) and `BadExcClass` (`badExcClass_dead`). -/
def MachDead (abi : Abi) (s : MachEv.State W) : Prop :=
  s.outcome = .fault ∨ BadExcClass abi s

/-- No `MachEv` path from `m` reaches a dead state (`MachDead`: lead ruling 12-11 08:56, `ud2`
(ii), and `MACHEV-EXCCLASS-INVALID`): the second hop supplies it for every state it relates
(`hop_noBadAhead` with `fault_dead` / `badExcClass_dead`), so the first hop's local progress may
assume it. -/
abbrev NoDeadAhead (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (m : MachEv.State W) : Prop :=
  ∀ k tr m', RelSeg (MachEvStep arch abi prog tbl runtime) m k tr m' → ¬ MachDead abi m'

/-- **F0 row 22, composed** (`BackendSim.progress`' shape, through `progress_of_hops_avoid`): with
any first hop into `MachEv` whose guard is the call-site guard and whose local progress maps the
middle terminals to permitted target terminals, every state the target reaches from the boot
state steps, ends, or is at a permitted terminal, given that the source is safe from its entry.
The first hop's local progress is asked only of middle states with no dead state ahead
(`NoDeadAhead`: no `fault`, no `BadExcClass`): the second hop replays a path to a dead state into a
stuck source run (`fault_dead`, `badExcClass_dead`), which `safe` excludes. -/
theorem f0_progress {T : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    (failStop : T → Prop)
    (ok : HopOk W arch abi prog cert p code thunkOf unpack exportOf)
    (erased : ExitStacktraceErased abi) (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    (outer : RankedSimulationRel edge ends
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)))
    (local_ : ∀ {t m owed}, outer.related t m owed →
      MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
      NoDeadAhead arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime m →
      ((∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') ∨
        (∃ last final, MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          m last final) ∨
        MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t)
    {t₀ : T} {s0 : MachEv.State W} (startOuter : outer.related t₀ s0 [])
    {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∀ trace t, EventPath edge t₀ trace t →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t := by
  obtain ⟨hop, start, guard, deadEnd⟩ := f0_hop_live ok erased traces enters init hfc boot safe
  exact progress_of_hops_avoid failStop
    (MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
    (MachDead abi)
    (fun {m} dead => by
      rcases dead with isFault | bad
      · exact fault_dead (runtime := runtime) isFault
      · exact badExcClass_dead (runtime := runtime) ok.notNonValue bad)
    outer hop guard local_ deadEnd startOuter start safe

end BeamcProofs.Sim.F0
