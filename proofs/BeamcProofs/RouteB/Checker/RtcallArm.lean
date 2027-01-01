import BeamcProofs.RouteB.Checker.LeftArm

/-!
# `StepW`'s runtime-call clause where the call returned (SRC-MOVE; LV)

`rtcall_arm`: at a paired runtime call before a listed path's end the source runs silently to the call's row
(`CallAt.inv_call`) and either makes its step, both sides then at the caller's `resume` point (`StepArm.resume_arm`),
or, at a `TailCallBif`, waits there (`LeftArm.left_arm`, TAIL-BIF-LAST). Which of the two is the row's own; every
accepted path agrees with it (`left_call`).

Named premises: `runs` (`CallRuns`, per accepted run: BAR-TGT and the call's row, `BifReturn.callBif_both` /
`tailBif_both`; its `Q` is `Answered`), `nx` (the next position, `EmptyWire.plain_next`) and `S` (`CallStat`, the static
facts of the walk) and `opens` (the prophecy `cm`, `RunProph.slotOpens_run`). The call that raised is `UnwindArm.bif_arm` / `resolver_arm`.
-/

namespace BeamcProofs.RouteB.Checker.RtcallArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallMove (CallRuns CallStat CallTgt NoArithAt inv_call restart)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.Walk (Iter)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.LeftArm
open BeamcProofs.RouteB.Checker.LeftEnd (kind_at)
open BeamcProofs.RouteB.Checker.RetArm (low_next srcSteps_of)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- **A runtime call's step is a paired barrier.** -/
theorem barrierAt_rtcall {s : opt_verify.seg.Segment} {n : Nat} (h : kindOfStep s n = .rtcall) :
    BeamcProofs.CertCheck.CutShape.barrierAt s n = true := by
  unfold kindOfStep at h
  unfold BeamcProofs.CertCheck.CutShape.barrierAt
  cases hs : s.steps.val[n]? with
  | none => rw [hs] at h; cases h
  | some stp =>
    rw [hs] at h
    simp only at h ⊢
    cases hk : stp.kind with
    | Barrier b r1 r2 v =>
      simp only [hk] at h ⊢
      split at h
      · cases h
      · split at h
        · cases h
        · next h2 => simpa using h2
    | End =>
      simp only [hk] at h
      split at h <;> cases h
    | _ => simp only [hk] at h; cases h

/-- **At a listed path's step of a kind that is a barrier the source moves.** -/
theorem src_of_kind {g : Nat} (F : FnFacts P g) (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g)
    {i : Nat} (hl : i < p.shape.len) {kd : StepKind} (hk : P.kind g p i = kd)
    (bar : ∀ {s : opt_verify.seg.Segment} {n : Nat}, kindOfStep s n = kd →
      BeamcProofs.CertCheck.CutShape.barrierAt s n = true) : p.shape.src i = true := by
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have hit : i < t.length := by omega
  have k := kind_at tr segs hp hsg (by rw [hpe]; rfl) harm (fun j => by rw [hpe]; rfl) hl hit
  have e : p.shape.src i = BeamcProofs.CertCheck.CutShape.srcAt (P.X g).segs.val[c'] t
      (CutPathsOf.movesOf (P.X g).f (P.X g).segs.val[c'] t (P.X g).cert.cut.paths.val[xp]) i := by rw [hpe]; rfl
  rw [e]
  unfold BeamcProofs.CertCheck.CutShape.srcAt
  rw [List.getElem?_eq_getElem hit]
  simp only [Option.map_some, Option.getD_some, bar (k.symm.trans hk), Bool.true_or]

/-- **At a runtime call of a listed path the source moves.** -/
theorem src_rtcall {g : Nat} (F : FnFacts P g) (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g)
    {i : Nat} (hl : i < p.shape.len) (hk : P.kind g p i = .rtcall) : p.shape.src i = true :=
  src_of_kind F tr segs hp hl hk barrierAt_rtcall

/-- **Where the source is when a runtime call has returned** with the events `ev`, the machine at `σt'`: past the
call's row, or still at it, a tail call's, its step owed. -/
def Answered (P : WProg World) (mabi : MachEv.Abi) (X : CutCtx World)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (ks : List (Kont World)) (σt' : MachEv.State World) (ev : Trace) (σ1 σ' : State World) : Prop :=
  (¬ AtTail X σ1 ∧ (∃ e, FullSsa.step X.runtime X.code σ1 = .next e σ' ∧
      eraseInternalEvents e = eraseInternalEvents ev) ∧ Stack ks σ' σt') ∨
    (AtTail X σ1 ∧ σ' = σ1 ∧ ∃ pr trc, TailStep X σ1 pr trc ∧ eraseInternalEvents ev = eraseInternalEvents trc ∧
      Stack ks { σ1 with process := pr } σt' ∧ TailW P mabi σ1 σt')

/-- **`Answered` with an explicit silent `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): `σ1` first
takes `SyncStep` (`Trace = []`) to `σsync` (preserving `pid`, `heap`, `reds`, `stack`, `frame`,
`pc`), then steps identically via `Answered` from `σsync`. `drainPrefix` is an explicit parameter. -/
def AnsweredSync (P : WProg World) (mabi : MachEv.Abi) (X : CutCtx World)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (ks : List (Kont World)) (σt' : MachEv.State World) (ev : Trace) (σ1 σ' : State World) : Prop :=
  isSyncCallSite X.code σ1 ∧
  ∃ pending w',
    SyncStep X.runtime σ1.process.pid X.prog.f0Adm drainPrefix σ1.process.world pending w' ∧
    Answered P mabi X Stack ks σt' ev
      { σ1 with process := { σ1.process with
          world := w'
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      σ'

/-- **`CallRuns` with an explicit silent `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): `σ1` first
takes `SyncStep` (`Trace = []`) to `σsync` (preserving `pid`, `heap`, `reds`, `stack`, `frame`,
`pc`), then `CallEnd` runs from `σsync` to `σ'`. `drainPrefix` is an explicit parameter. -/
structure CallRunsSync (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (Q : State World → State World → Prop) : Prop where
  na : NoArithAt X c π' i
  tgt : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
      step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
    InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
    CallTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2 ∧
    ∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt' ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m
  ret : ∀ (σ1 : State World) (tr1 : Trace),
    ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → AtBarrier X.f X.base σ1 → ProcKeep σs σ1 →
    ∃ pending w' σ',
      SyncStep X.runtime σ1.process.pid X.prog.f0Adm drainPrefix σ1.process.world pending w' ∧
      Q σ1 σ' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
          step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Barrier step op imm args, false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
            (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ'

/-- Forget the `SyncStep` witness to feed `CallRunsSync` into `inv_call` (`CallEnd` is already at `σ1`,
while `Q := AnsweredSync` retains the explicit `SyncStep` witness). -/
def CallRunsSync.toCallRuns {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {π' : Nat → Nat} {i : Nat}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {Q : State World → State World → Prop}
    (r : CallRunsSync X entryCsr entryCsr' pin c drainPrefix cm ma pw W π' i σs σt σt' Q) :
    CallRuns X entryCsr entryCsr' pin c cm ma pw W π' i σs σt σt' Q where
  na := r.na
  tgt := r.tgt
  ret σ1 tr1 h1 h2 h3 := by
    obtain ⟨_, _, σ', -, hQ, back⟩ := r.ret σ1 tr1 h1 h2 h3
    exact ⟨σ', hQ, back⟩

/-- A run and one step more. -/
theorem srcPlus_snoc {S : Sem} {s s1 s2 : S.Src} {tr e : List S.Ev} (h : S.SrcSteps s tr s1) (h1 : S.srcStep s1 e s2) :
    S.SrcPlus s (tr ++ e) s2 := by
  induction h with
  | refl s => exact ⟨s2, e, [], h1, .refl _, by rw [List.nil_append, List.append_nil]⟩
  | step h0 _ ih =>
    obtain ⟨s', a, b, ha, hb, eq⟩ := ih h1
    exact ⟨_, _, _, h0, .step ha hb, by rw [List.append_assoc, eq]⟩

/-- **`StepW`'s `.rtcall` clause at a call that returned.** -/
theorem rtcall_arm (R0 : Reads) (gcG : GcGrows) (Sh : P.Shared) {g c k0 i : Nat} (hg : g < P.nfun) (F : FnFacts P g)
    (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g) (S : CallStat (P.X g)) (lk : (P.X g).LinkOk)
    (lf : (P.X g).LitFacts) {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k')
    (running : (R.T.st k.1).outcome = .running) {eC eC' : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)}
    {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (runs : CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
      (R.T.st k.1) (R.T.st k'.1) (Answered P mabi (P.X g) Stack ks (R.T.st k'.1) ev))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (ent : EntryCsr P mabi eC' ks (R.T.st k'.1)) (pend : Pend P R ks k'.1)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) :
    (∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
    ∃ b σs' evs, ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k' := by
  obtain ⟨σ1, tr1, σ', run, er, -, hQ, la, ln, hI'⟩ := inv_call R0 gcG gcG.2 S lk lf F.paths F.acc hp hx hl
    (src_rtcall F tr segs hp (by omega) hk) hI runs (opens k' (.hop trav.1 hop nx.1.1 nx.1.2.1))
  obtain ⟨-, -, -, e1, e2, -⟩ := id (Sh g hg)
  have run' := run
  rw [e1, e2] at run'
  rcases hQ with ⟨nt, ⟨e, hs, he⟩, st⟩ | ⟨at_, rfl, pr, trc, step, he, st, tw⟩
  · refine .inl ⟨σ', tr1 ++ e, ?_, srcPlus_snoc (srcSteps_of run') (low_next Sh hg hs),
      StepArm.resume_arm hg hp hx hk trav hop nx hI' ⟨st, ent, pend⟩ (ln nt)
        (StackRun.safeFrom_of_step (StackRun.safeFrom_of_resVia safe run')
          (BeamcProofs.Top.resumeStep_next (by rw [← e1, ← e2]; exact hs)))⟩
    exact (eraseInternalEvents_append tr1 e).trans (by rw [er, List.nil_append]; exact he)
  · exact .inr (left_arm R0 gcG Sh hg F T tr segs hp hx hl hk trav hop nx running run' er hI' (la at_) step he st tw
      ent pend)

end BeamcProofs.RouteB.Checker.RtcallArm
