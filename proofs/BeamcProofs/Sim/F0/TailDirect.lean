/-
# F0 templates: the local tail call `tail_direct` (table entry `Form::TailDirect`)

Table entry `tail_direct: Moves; FrameExit FRAME (iff FRAME != 0); TailJmpFunc callee; Trap* | at
jump: func = callee, A(i) ~ arg i (n <= #A), CTX pinned, frame left, unsaved CSRs intact`
(`table.rs`).

The lowered row of `TailCallDirect callee args` (a boxed function of the same module) is
`callDirect pc args .tail`, `pc` the callee's entry (`CoreToFullSsa.term`). At the top level the
source charges one reduction and replaces its frame by the callee's entry frame: the initial state
of the callee with the arguments (`State.initial`).

The Mach side runs the moves and the frame exit, then `TailJmpFunc callee` (`MachEvStep.tailFunc`:
any post-state `TailPost` allows, so not determined). After it the state is the callee's boot
state (`MachEv.EntryInit`): op 0, no frame, SP and the return address of the caller's entry. From there
the callee's entry template runs to its first row's boundary, where `MachRel` relates it to the
source's new state: the instance completes there (`entry_done`), with the one source step. No rank
across functions is needed.

This file: the step facts (`step_tailFunc`, `MFlight.atTail`, `MFlight.atEnter'`), the boot facts
of an entry (`BootOk`, moved from `Hop.lean`), and the entry template ending in `Completes`
(`entry_done`, the counterpart of `init_flight` for an entry reached by a source step).
-/
import BeamcProofs.Sim.F0.TailDirectRow

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-! ## Steps -/

section Steps

variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {S : Type} {low : StepFn S} {R : MachEv.State W → S → Prop}
  {stop : MachEv.State W → Prop} {s : S} {owed : Trace}

/-- **At `TailJmpFunc` every step is the tail jump** (`MachEvStep.tailFunc`). -/
theorem step_tailFunc {u : MachEv.State W} {f : Std.U32}
    (hop : prog.opAt u.func u.m.pc = some (.TailJmpFunc f)) {tr : Trace}
    {u' : MachEv.State W} (e : MachEvStep arch abi prog tbl runtime u tr u') :
    tr = [] ∧ ∃ m', TailPost arch u.m (prog.consts f.val) m' ∧
      u' = { u with m := m', func := f.val, entered := false } := by
  have none : tbl.calleeAt prog u.func u.m.pc = none :=
    calleeAt_of_op hop (by simp) (by simp) (by simp)
  cases e with
  | localOp _ hops' h' => exact (opAt_nonLocal hops' h' hop trivial).elim
  | rtCall _ hc => rw [none] at hc; cases hc
  | tailFunc _ hop' _ _ post =>
    rw [hop] at hop'; cases hop'
    exact ⟨rfl, _, post, rfl⟩
  | _ => simp_all

/-- **`TailJmpFunc`**: every post-state completes the instance or is in flight with first rank
component `a`. -/
theorem MFlight.atTail {u : MachEv.State W} (running : u.outcome = .running) {f : Std.U32}
    (hop : prog.opAt u.func u.m.pc = some (.TailJmpFunc f)) (thunk : tbl.thunkOf f.val = none)
    (inb : f.val < prog.funcs.length) (noExit : u.proc.pendingExit = none)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (live : (∃ m', TailPost arch u.m (prog.consts f.val) m') ∨ stop u) {a : Nat}
    (post : ∀ m', TailPost arch u.m (prog.consts f.val) m' →
      Completes low R s owed { u with m := m', func := f.val, entered := false } ∨
        ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b)
          { u with m := m', func := f.val, entered := false } s owed) :
    MFlight arch abi prog tbl runtime low R stop (a + 1, 0) u s owed := by
  refine Flight.mk' (fun tr u' e => ?_) (fun out fin e => (noEnd_running running noExit e).elim)
    re ?_ ⟨⟨fun c hc => (by
      rw [calleeAt_of_op hop (by simp) (by simp) (by simp)] at hc; cases hc),
      storeKept_of_op hop (by simp) (by simp) (by simp), retKept_of_op hop (by simp) (by simp) (by simp),
      fun _ _ rt => let ⟨_, tp⟩ := tailPost_exists arch u.m (prog.consts f.val)
        ⟨[], _, MachEvStep.tailFunc (runtime := rt) running hop thunk inb tp⟩,
      MachEv.noIndirect_of_op hop (by simp) (by simp)⟩, wkAt_of_op hop (by simp [Quiet]),
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp)),
      preAt_of_none (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩
  · obtain ⟨rfl, m', hpost, rfl⟩ := step_tailFunc hop e
    rcases post m' hpost with done | ⟨b, h⟩
    · exact .inl (by rw [List.append_nil]; exact done)
    · exact .inr ⟨(a, b), rlt_left (Nat.lt_succ_self a), by rw [List.append_nil]; exact h⟩
  · rcases live with ⟨m', hpost⟩ | sp
    · exact .inl ⟨[], _, .tailFunc running hop thunk inb hpost⟩
    · exact .inr (.inr sp)

/-- **A nonzero `FrameEnter`** whose post-states may also complete the instance. -/
theorem MFlight.atEnter' {u : MachEv.State W} (running : u.outcome = .running) {fr : Std.U32}
    (hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr)) (nz : fr.val ≠ 0)
    (noExit : u.proc.pendingExit = none)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (live : ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    (room : u.stackLo.toNat + fr.val ≤ (u.m.regs arch.spReg).toNat)
    (top : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat) {a : Nat}
    (post : ∀ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m' →
      Completes low R s owed { u with m := m', entered := true } ∨
        ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) { u with m := m', entered := true }
          s owed) :
    MFlight arch abi prog tbl runtime low R stop (a + 1, 0) u s owed := by
  refine Flight.mk' (fun tr u' e => ?_) (fun out fin e => (noEnd_running running noExit e).elim)
    re ?_ ⟨⟨fun c hc => (by
      rw [calleeAt_of_op hop (by simp) (by simp) (by simp)] at hc; cases hc),
      storeKept_of_op hop (by simp) (by simp) (by simp), retKept_of_op hop (by simp) (by simp) (by simp),
      fun _ _ rt => let ⟨m', hpost⟩ := live; ⟨[], _, .frameEnter (runtime := rt) running hop nz room hpost⟩,
      MachEv.noIndirect_of_op hop (by simp) (by simp)⟩, wkAt_enter hop room top,
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp)),
      preAt_of_none (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩
  · obtain ⟨rfl, m', hpost, rfl⟩ := step_enter hop nz e
    rcases post m' hpost with done | ⟨b, h⟩
    · exact .inl (by rw [List.append_nil]; exact done)
    · exact .inr ⟨(a, b), rlt_left (Nat.lt_succ_self a), by rw [List.append_nil]; exact h⟩
  · obtain ⟨m', hpost⟩ := live
    exact .inl ⟨[], _, .frameEnter running hop nz room hpost⟩

end Steps

/-! ## Entries -/

/-- The boot facts of the entry template (`entry_body`'s premises on the arguments, the
mailbox and the world; `MachRel`'s header, "Left to the top theorem's premises"). -/
structure BootOk (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W) (s0 : MachEv.State W)
    (fc : FuncCert) (process : Process W) (args : List FullVal) : Prop where
  count : args.length = fc.entry.length
  argsRepr : ∀ (j : Nat) id v, fc.entry[j]? = some id → args[j]? = some v →
    ∃ ty, SsaSym.TyIs fc.fn id ty ∧ LaneRepr (heapView arch prog s0) ty (argWord arch abi s0 j) v
  typed : SsaSym.RegsTyped fc.fn fc.entry (fun n => args[n]?)
  /-- The machine may be fetches ahead of the source (`MachRel.ahead`; at boot `pending = []`). -/
  ahead : ∃ pending, runtime.Fetches s0.proc.pid process.world pending none s0.proc.world ∧
    ArgsRepr (heapView arch prog s0) s0.proc.mailbox
      (process.mailbox.messages.map (·.value) ++ pending.map (·.2))

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {p : ssa.SsaProgram} {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {code : FullSsa.Program} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stop : MachEv.State W → Prop}

/-- **An entry reached by a source step completes at its first boundary.** From a boot state
`u0` of a certified function (`EntryInit`, with SP the hop's boot SP), the entry template (`entry_probe`
/ `preFrame_leaf`, `cold_grow` for every grow post-state, `FrameEnter` for every post-state,
`entry_body`) runs to the first row's boundary, where `MachRel` relates it to the source's state
after `step`: the instance that the source step `t → t0` began completes there. When the template
is empty, `u0` itself is that boundary. -/
theorem entry_done (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (rKept : ∀ {m : MachEv.State W} {t' : FullMachine.State W},
      HopR arch abi prog cert bootSp runtime code m t' →
        MachEv.StoreKept abi prog m ∧ MachEv.RetKept arch prog m ∧
          ∀ tbl' : AbiTable W, ChainHereF arch prog tbl' m)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    {u0 : MachEv.State W} {g : Nat} (init : EntryInit arch abi prog g u0)
    (xp : XExtraPlaced abi u0) {fc : FuncCert}
    (hfc : cert.funcs u0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime u0 fc process args) (hsp : u0.m.regs arch.spReg = bootSp)
    {t : FullMachine.State W} {trc : Trace}
    (step : FullSsa.step runtime code t =
      .next trc (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (htr : eraseInternalEvents trc = [])
    (safe0 : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) t [] u0 ∨
      ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (3, b)
        u0 t [] := by
  let tbl := abiTable (W := W) arch thunkOf unpack exportOf
  let t0 : FullMachine.State W := State.initial ⟨fc.modAtom, fc.base⟩ process args
  have done : ∀ sb, MachRel arch abi prog cert runtime bootSp sb t0 →
      Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) t [] sb :=
    fun sb rel => ⟨1, trc ++ [], t0, Nat.one_pos, .cons (resumeStep_next step) (.nil t0),
      by rw [List.append_nil, htr]; rfl, rel, rfl, safe0⟩
  obtain ⟨ops, moves, hops, entry⟩ := ok.entries u0.func fc hfc
  -- From `PreFrame`: the frame step and the body to the first boundary.
  have body : ∀ u : MachEv.State W, PreFrame arch abi prog runtime u0 u →
      EntryBodyOk arch abi prog u0.func fc ops moves u.m.pc →
      Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) t [] u ∨
        ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (2, b)
          u t [] := by
    intro u pre bok
    have hfu : u.func = u0.func := pre.func
    have hfcU : cert.funcs u.func = some fc := by rw [hfu]; exact hfc
    have hopsU : prog.funcs[u.func]? = some ops := by rw [hfu]; exact hops
    have bokU : EntryBodyOk arch abi prog u.func fc ops moves u.m.pc := by rw [hfu]; exact bok
    have fromBoundary : ∀ {m' : MState} {ent : Bool}, EnterStep arch prog ops u m' ent →
        Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) t []
            { u with m := m', entered := ent } ∨
          ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (1, b)
            { u with m := m', entered := ent } t [] := by
      intro m' ent enter
      obtain ⟨sb, run, rel⟩ := entry_body (tbl := tbl) (runtime := runtime) ok.archOk ok.abiOk ok.hv
        ok.pok ok.fits pre hfcU bokU process args boot.count boot.argsRepr boot.typed boot.ahead
        enter
      rw [hsp] at rel
      exact MFlight.postRun (fun h => (h rfl).elim) rKept 1 run rfl (done sb rel)
    rcases bokU.frame with ⟨h0, -, -⟩ | ⟨hf, ⟨fr, hfr, hfe⟩, -, -⟩
    · rcases fromBoundary (m' := u.m) (ent := u.entered) (.inl ⟨h0, rfl, rfl⟩) with c | ⟨b, h⟩
      · exact .inl c
      · exact .inr ⟨0, Flight.mono h (rlt_left (by decide))⟩
    · have nz : fr.val ≠ 0 := by rw [hfr]; exact hf
      have hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr) := opAt_of hopsU hfe
      have noExit : u.proc.pendingExit = none := pre.pending
      exact .inr ⟨0, MFlight.atEnter' (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert bootSp runtime code) (stop := stop)
        (s := t) (owed := []) pre.running hop nz noExit (fun h => (h rfl).elim)
        (hEnter u fr hf hfr) (by rw [hfr]; have := pre.fits; omega) (by have := pre.hi; omega)
        (a := 1) (fun m' post =>
          fromBoundary (.inr ⟨hf, rfl, fr, hfr, hfe, post⟩))⟩
  rcases entry with ⟨leaf, bok⟩ | ⟨probe, bok⟩
  · -- The stack check elided.
    have pc0 : u0.m.pc = 0 := init.2.1
    rcases body u0 (preFrame_leaf init xp leaf (by have := ok.archOk.raPush_le; omega)) (by rw [pc0]; exact bok) with c | ⟨b, h⟩
    · exact .inl c
    · exact .inr ⟨0, Flight.mono h (rlt_left (by decide))⟩
  · -- The probe, and `cold_grow` for every grow post-state.
    rcases entry_probe runtime one ok.archOk ok.pok init xp hops probe with
      ⟨m5, run, pc5, pre⟩ | ⟨mg, run, callee, site, post⟩
    · rcases body _ pre (by show EntryBodyOk _ _ _ _ _ _ _ m5.pc; rw [pc5]; exact bok) with
        c | ⟨b, h⟩
      · rcases MFlight.postRun (stop := stop) (fun h => (h rfl).elim) rKept 3 run rfl c with c' | fl
        · exact .inl c'
        · exact .inr fl
      · obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl
          (Flight.mono (r' := (3, 0)) h (rlt_left (by decide)))
        exact .inr ⟨b', h'⟩
    · have running : ({ u0 with m := mg } : MachEv.State W).outcome = .running := init.2.2.2.1
      have noExit : ({ u0 with m := mg } : MachEv.State W).proc.pendingExit = none :=
        init.2.2.2.2.2.2.2.2.1
      have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert bootSp runtime code) (stop := stop)
        (s := t) (owed := []) running callee site (chainHereF_grow callee) trivial noExit
        (fun h => (h rfl).elim)
        (.inr (hHalt _ ⟨running, _, callee, site, rfl⟩)) (a := 2) (fun tr sr sat => by
          obtain ⟨rfl, u, run2, pcU, pre⟩ := post tr sr sat
          rcases body u pre (by rw [pcU]; exact bok) with c | ⟨b, h⟩
          · exact MFlight.postRun (fun h => (h rfl).elim) rKept 2 run2 rfl c
          · exact .inr (MFlight.ofRun (fun h => (h rfl).elim) run2 rfl h))
      obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl callAt
      exact .inr ⟨b', h'⟩

/-! ## The row -/

theorem mapM_some_get {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {vs : List β}, l.mapM f = some vs →
      ∀ {j : Nat} {x : α} {y : β}, l[j]? = some x → vs[j]? = some y → f x = some y
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | a :: rest, vs, h, j, x, y, hx, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, ha, bs, has, rfl⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx; subst hy; exact ha
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx hy
      exact mapM_some_get f rest has hx hy

/-- The callee's entry frame is typed: its registers are the arguments, each read from a typed
value of the caller of the parameter's type. -/
theorem regsTyped_args {fc fc' : FuncCert} {regs : RegFile} {args : List ssa.ValId}
    {vals : List FullVal}
    (typed : SsaSym.RegsTyped fc.fn fc.entry regs)
    (reads : (args.map (operand fc.entry)).mapM (Operand.read regs) = some vals)
    (types : ∀ (i : Nat) a id, args[i]? = some a → fc'.entry[i]? = some id →
      ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc'.fn id ty)
    (count : args.length = fc'.entry.length) :
    SsaSym.RegsTyped fc'.fn fc'.entry (fun n => vals[n]?) := by
  have hlen : vals.length = args.length := by
    rw [mapM_some_length _ _ reads, List.length_map]
  intro id x hx
  simp only [operand, Operand.read, slot] at hx
  cases hidx : fc'.entry.idxOf? id with
  | none =>
    simp only [hidx] at hx
    have : vals.length ≤ fc'.entry.length + id.val := by omega
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  | some i =>
    simp only [hidx] at hx
    obtain ⟨inside, atI, -⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hid : fc'.entry[i]? = some id := List.getElem?_eq_some_iff.mpr ⟨inside, atI⟩
    have hi : i < args.length := by
      have := (List.getElem?_eq_some_iff.1 hid).1; omega
    obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨args[i], List.getElem?_eq_getElem hi⟩
    have read := mapM_some_get _ _ reads (by rw [List.getElem?_map, ha]; rfl) hx
    obtain ⟨t, hta, hrep⟩ := typed a x read
    obtain ⟨ty, hty, hty'⟩ := types i a id ha hid
    obtain rfl : t = ty := Option.some.inj ((show _ = _ from hta).symm.trans (show _ = _ from hty))
    exact ⟨t, hty', hrep⟩

variable {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`tail_direct`, top level.** The moves, the frame exit and `TailJmpFunc callee`; every
post-state of the tail jump is the callee's boot state, from which its entry template completes
the instance at its first boundary, the source having stepped into the callee's entry frame. -/
theorem flight_tailDirect (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (exportsFree : ExportsApplyFree runtime code)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    {callee : Nat} {args : List ssa.ValId} {fc' : FuncCert}
    (hfc' : cert.funcs callee = some fc') (src : TailSrc code fc fc' args t.frame.point.pc)
    (rok : TailDirectRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func
      fc t.frame.point.pc callee fc' args) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  let tbl := abiTable (W := W) arch thunkOf unpack exportOf
  have rel := at_.rel
  have top := at_.top
  have archOk := ok.archOk
  -- The source step: one reduction, then the callee's entry frame.
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  let process' : Process W := { t.process with reds }
  obtain ⟨vals, reads, step⟩ : ∃ vals,
      (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals ∧
      FullSsa.step runtime code t =
        .next tr (State.initial ⟨fc'.modAtom, fc'.base⟩ process' vals) := by
    rcases src with ⟨mod', row⟩ | ⟨m, n, row, hexp, hm⟩
    · have row' := row
      rw [← at_.mod] at row'
      cases h : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) with
      | none =>
        exact (safe_now at_.safe (by
          simp only [FullSsa.step, State.currentModule, row', FullSsa.exec, FullSsa.execTerm,
            h])).elim
      | some vals =>
        refine ⟨vals, rfl, ?_⟩
        have hmod : t.frame.point.modAtom = fc'.modAtom := by rw [at_.mod, mod']
        simp only [FullSsa.step, State.currentModule, row', FullSsa.exec, FullSsa.execTerm, h,
          callLocal, State.charge, hc, enterCall, TracedStep.prepend, List.append_nil, at_.stk]
        rw [hmod]
        rfl
    · have row' := row
      rw [← at_.mod] at row'
      cases h : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) with
      | none =>
        exact (safe_now at_.safe (by
          simp only [FullSsa.step, State.currentModule, row', FullSsa.exec, FullSsa.execTerm,
            h])).elim
      | some vals =>
        refine ⟨vals, rfl, ?_⟩
        have hl : vals.length = args.length := by
          rw [mapM_some_length _ _ h, List.length_map]
        have hexp' : code.exports m n vals.length = .function fc'.base := by rw [hl]; exact hexp
        subst hm
        simp only [FullSsa.step, State.currentModule, row', FullSsa.exec, FullSsa.execTerm, h,
          callExt, State.charge, hc, invokeExport_of_not_apply _ _ _ _ _ (exportsFree _ _ _ _ hexp'),
          invokeResolved, hexp', enterCall, TracedStep.prepend,
          List.append_nil, at_.stk]
        rfl
  have hlen : vals.length = args.length := by
    rw [mapM_some_length _ _ reads, List.length_map]
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr ++ [])
      (State.initial ⟨fc'.modAtom, fc'.base⟩ process' vals) :=
    .cons (resumeStep_next step) (.nil _)
  have safe0 := safe_after at_.safe seg
  -- The Mach side: the moves and the frame exit.
  obtain ⟨⟨ops, k, moves, kTail, f, hops, hk, laid, movesOk, exitOps, htail, hf, hthunk, argLocs⟩,
    count, types⟩ := rok
  obtain ⟨fc0, hfc0, -, hop, -, valsRel, typedRegs⟩ := rel.here
  obtain rfl : fc = fc0 := Option.some.inj (at_.hfc.symm.trans hfc0)
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have env := machRel_moveEnv rel
  obtain ⟨m1, run1, pc1, -, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk ok.abiOk ok.hv ok.pok moves s rel.running hops
      laid movesOk env
  have parity := (ok.certWf s.func fc at_.hfc).2.parity
  rw [← pc1] at exitOps
  obtain ⟨m2, run2, pc2, ra2, mem2, -, sp2, regs2⟩ :=
    exit_frame (tbl := tbl) (runtime := runtime) archOk ok.fits rel top s.proc
      (keep1 _ (by simp [pinned])) (fun r hr _ => keep1 r (by simp [pinned, hr])) parity
      (fun a ha _ _ _ => untouched1 a ha) hops exitOps
  let sx : MachEv.State W := { s with m := m2 }
  have runX : Run arch abi prog tbl runtime s [] sx := by
    simpa only [List.nil_append] using run1.trans run2
  have hopX : prog.opAt sx.func sx.m.pc = some (.TailJmpFunc f) :=
    opAt_of hops (by show ops[m2.pc]? = _; rw [pc2]; exact htail)
  have inb : f.val < prog.funcs.length := by rw [hf]; exact (ok.certWf callee fc' hfc').1
  have thunk : tbl.thunkOf f.val = none := by rw [hf]; exact hthunk
  have runningX : sx.outcome = .running := rel.running
  have noExitX : sx.proc.pendingExit = none := rel.noExit
  -- Registers kept by the frame exit: neither SP, a CSR nor the return-address register.
  have notLr : ∀ r, r ≠ arch.spReg → r ∉ arch.csrs → (∀ x, arch.raReg = some x → r ≠ x) →
      m2.regs r = m1.regs r := fun r h1 h2 h3 => regs2 r h1 h2 (notLr_of archOk h3)
  have ctxNotRa : ∀ x, arch.raReg = some x → arch.ctxReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have heapNotRa : ∀ x, arch.raReg = some x → arch.heapReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have ctx2 : m2.regs arch.ctxReg = s.m.regs arch.ctxReg :=
    (notLr _ (Ne.symm archOk.sp_ctx) archOk.ctx_csr ctxNotRa).trans (keep1 _ (by simp [pinned]))
  have heap2 : m2.regs arch.heapReg = s.m.regs arch.heapReg :=
    (notLr _ archOk.heap_sp archOk.heap_csr heapNotRa).trans (keep1 _ (by simp [pinned]))
  -- `ctx` words other than the x registers are unchanged.
  have ctxW : ∀ f', (∀ i, f' ≠ .xReg i) → m2.mem.read64 (ctxA abi s f') = s.m.mem.read64 (ctxA abi s f') :=
    fun f' notX => by rw [mem2]; exact untouched1 _ (untouched_ctx ok.abiOk env notX)
  have bootSpEq : m2.regs arch.spReg = bootSp := by
    rw [sp2]; simp [entrySpAt, top]
  -- Every post-state of the tail jump.
  have post : ∀ m', TailPost arch m2 (prog.consts f.val) m' →
      Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) t []
          { sx with m := m', func := f.val, entered := false } ∨
        ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (3, b)
          { sx with m := m', func := f.val, entered := false } t [] := by
    intro m' tp
    obtain ⟨keepT, memT, pcT, envT, -, -, -⟩ := tp
    let u : MachEv.State W := { sx with m := m', func := f.val, entered := false }
    have hfcU : cert.funcs u.func = some fc' := by show cert.funcs f.val = _; rw [hf]; exact hfc'
    have spU : m'.regs arch.spReg = bootSp := (keepT _ archOk.havoc_keep.1).trans bootSpEq
    have ctxU : m'.regs arch.ctxReg = s.m.regs arch.ctxReg :=
      (keepT _ archOk.havoc_keep.2.1).trans ctx2
    have heapU : m'.regs arch.heapReg = s.m.regs arch.heapReg :=
      (keepT _ archOk.havoc_keep.2.2).trans heap2
    have ctxWU : ∀ f', (∀ i, f' ≠ .xReg i) → ctxWord abi u f' = ctxWord abi s f' := by
      intro f' notX
      show m'.mem.read64 (s.proc.ctxAddr + _) = s.m.mem.read64 (s.proc.ctxAddr + _)
      rw [memT]; exact ctxW f' notX
    have raU : raOf arch m' = prog.entryRet := by
      rw [← ra2]
      unfold raOf
      cases hra : arch.raReg with
      | none => simp only [memT, keepT _ archOk.havoc_keep.1]
      | some r => exact keepT r (archOk.ra_havoc r hra)
    obtain ⟨aligned, lo, hi, limHi, -⟩ := rel.entry
    have eSp : entrySpAt s bootSp 0 = bootSp := by simp [entrySpAt, top]
    rw [eSp] at aligned lo hi limHi
    have init : EntryInit arch abi prog f.val u := by
      refine ⟨rfl, pcT, top, rel.running, rfl, raU, envT, ?_, rel.noExit, rel.ctx.2.2, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · show m'.regs arch.ctxReg = s.proc.ctxAddr
        rw [ctxU]; exact rel.ctx.1
      · show s.stackLo.toNat ≤ (m'.regs arch.spReg).toNat
        rw [spU]; exact lo
      · show (m'.regs arch.spReg).toNat + arch.raPush ≤ s.stackTop.toNat
        rw [spU]; exact hi
      · show ((m'.regs arch.spReg).toNat + arch.raPush) % 16 = 0
        rw [spU]; exact aligned
      · rw [ctxWU .stackLimit (by intro i h; cases h)]; exact rel.ctx.2.1
      · rw [ctxWU .stackLimit (by intro i h; cases h)]
        show _ ≤ (m'.regs arch.spReg).toNat
        rw [spU]; exact limHi
      · have sep := rel.sep
        unfold Separated at sep ⊢
        rw [ctxWU .heapLimit (by intro i h; cases h)]
        show (m'.regs arch.heapReg).toNat ≤ _ ∧ _ ∧ _ ∧ _ ≤ (m'.regs arch.heapReg).toNat ∧ _
        rw [heapU]; exact sep
    have heapU1 : m'.regs arch.heapReg = m1.regs arch.heapReg :=
      (keepT _ archOk.havoc_keep.2.2).trans (notLr _ archOk.heap_sp archOk.heap_csr heapNotRa)
    have viewU : heapView arch prog u = heapView arch prog s :=
      (heapView_eq (s := ({ s with m := m1 } : MachEv.State W)) (s' := u) rfl heapU1
        (memT.trans mem2)).trans view1
    have boot : BootOk arch abi prog runtime u fc' process' vals := by
      refine ⟨hlen.trans count, ?_, regsTyped_args typedRegs reads types count, ?_⟩
      · intro j id v hid hv
        have hj : j < args.length := by
          have := (List.getElem?_eq_some_iff.1 hv).1; omega
        obtain ⟨a, ha⟩ : ∃ a, args[j]? = some a := ⟨_, List.getElem?_eq_getElem hj⟩
        obtain ⟨l, hjb, hl, hsrc⟩ := argLocs j a ha
        have defined := mapM_some_get _ _ reads (by rw [List.getElem?_map, ha]; rfl) hv
        obtain ⟨ty, hty, lane⟩ := valsRel a v l defined hl
        obtain ⟨ty', hty1, hty2⟩ := types j a id ha hid
        obtain rfl : ty = ty' :=
          Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hty1))
        refine ⟨ty, hty2, ?_⟩
        have w1 : srcWord arch m1 (argSrc arch abi j) = vlocWord arch s l := by
          rw [words1 _ (argSrc_ok ok.abiOk hjb) (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc,
            srcWord_ofVLoc]
        have srcU : srcWord arch m' (argSrc arch abi j) = srcWord arch m1 (argSrc arch abi j) := by
          unfold argSrc
          cases hr : arch.cArgs[j]? with
          | some r =>
            have rIn : r ∈ arch.cArgs := List.mem_of_getElem? hr
            exact (keepT r (archOk.args_havoc r rIn)).trans
              (notLr r (fun h => archOk.args_sp (h ▸ rIn)) (archOk.args_csr r rIn)
                (archOk.args_ra r rIn))
          | none =>
            have cm : m'.regs arch.ctxReg = m1.regs arch.ctxReg :=
              (keepT _ archOk.havoc_keep.2.1).trans
                (notLr _ (Ne.symm archOk.sp_ctx) archOk.ctx_csr ctxNotRa)
            simp only
            split <;> simp only [srcWord, cm, memT, mem2]
        have ctxUs : u.m.regs arch.ctxReg = u.proc.ctxAddr := by
          show m'.regs arch.ctxReg = s.proc.ctxAddr
          rw [ctxU]; exact rel.ctx.1
        show LaneRepr (heapView arch prog u) ty (argWord arch abi u j) v
        rw [← srcWord_argSrc ok.abiOk ctxUs j, show u.m = m' from rfl, srcU, w1, viewU]
        exact lane
      · obtain ⟨pending, hf, hm⟩ := rel.ahead
        exact ⟨pending, hf, by rw [viewU]; exact hm⟩
    have xp : XExtraPlaced abi u := by
      have h := rel.xplace
      simp only [XExtraPlaced, ctxWU .xExtra (by intro i h; cases h),
        ctxWU .heapLimit (by intro i h; cases h)] at h ⊢
      exact h
    exact entry_done ok at_.one at_.kept hHalt hEnter init xp hfcU boot spU step htr safe0
  have live : (∃ m', TailPost arch m2 (prog.consts f.val) m') ∨ stop sx :=
    .inl ⟨{ m2 with
        pc := 0, env := prog.consts f.val, flags := none, mulOverflow := none, xflags := none },
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have atT := MFlight.atTail (low := FullSsa.step runtime code)
    (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
    runningX hopX thunk inb noExitX (fun h => (h rfl).elim) live (a := 3) post
  obtain ⟨b, h⟩ := MFlight.ofRun (fun h => (h rfl).elim) runX rfl atT
  exact ⟨b, h⟩

end BeamcProofs.Sim.F0
