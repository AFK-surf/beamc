import BeamcProofs.RouteB.Checker.GcRun
import BeamcProofs.RouteB.Checker.RunRoom
import BeamcProofs.RouteB.Checker.StubRun
import BeamcProofs.RouteB.Checker.StubStill

/-!
# GC-TGT on the run: a branch to a cold stub (LV; x86-64)

At a `Gc` step of an accepted path whose call is a `Jcc` to a cold stub the macro step ends at the stub's `back`
(`branch_at`), and one of two things happened (`branch_cases`): only the pc moved, or the stub ran once (`taken_run`:
`GcStubSite.Taken`). So `GcStubSite`'s sites are the run's:

* `gcTgt_stub`: `StayTgt.gc`, the entry words after the step those at the callee-saved registers' homes;
* `pc_stub`: `StayTgt.pc` and the frames;
* `entry_stub`: the pending callers' half of the entry words (`EntryCsr`) goes with them.

The room a `GcAlloc` stub promises (`HeapPrem`, E2-ROOM) is there on both ways (`room_stub`): not taken, the inline heap
check has compared it (`RunRoom.room_below`; `chk_of`: along the run); taken, the runtime made it
(`StubStill.alloc_room`). The check's `Lea` does not wrap: the heap limit is `2 ^ 31` below the top of the address
space (`Separated.limitRoom`).

`StubStat`: what these ask of a function beyond `FnStat` and `MoveStat`.
-/

namespace BeamcProofs.RouteB.Checker.GcStubRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt RegHome)
open BeamcProofs.CertCheck.CutChecked (RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt (BackAtPc)
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt heap_room_spec)
open BeamcProofs.CertCheck.SegprodGcStubMach (FrameIs)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (SiteOk)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.GcRun
open BeamcProofs.RouteB.Checker.GcStubSite
open BeamcProofs.RouteB.Checker.GcTgtRun
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.RouteB.Checker.StubLoop (InRest JmpBound nextF_of_check_segment scan_not_back rest_cut)
open BeamcProofs.RouteB.Checker.StubStill
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- **What the cold stubs of a function ask of it**, checked per function. -/
structure StubStat (P : WProg World) (g : Nat) : Prop where
  /-- The certificate's function is the program's. -/
  mf : BeamcProofs.Sim.F0.CertBridge.MfIn P.arch.csrs P.prog g (P.W g).mf
  fits : mach_verify.segprod.frame_fits (P.W g).mf = ok true
  frame : ∀ f, (P.W g).p0.frame = some f → f.val ≤ (P.W g).mf.frame_size.val
  regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok (P.W g).p0.ri
  /-- A growth in a cold stub comes after nothing but labels. -/
  still : Still (P.W g).mf
  /-- The words a stub asks for are its last write to the second argument register. -/
  words : WordsKept (P.W g).mf
  /-- A stub does not jump back to its own label. -/
  noLoop : ∀ p l sb, mach_verify.segprod.stub_at p (P.W g).mf l = ok (some sb) → l ≠ sb.back
  /-- A heap check that gives a room compares two registers that are neither each other nor the heap register. -/
  roomRegs : ∀ p pos sb rm t l off lim, mach_verify.segprod.heap_room p (P.W g).mf pos sb = ok rm → rm ≠ 0#u32 →
    (P.W g).mf.ops.val[pos.val - 3]? = some (.Lea t p.ri.heap off) →
    (P.W g).mf.ops.val[pos.val - 2]? = some (.Load l p.ri.ctx lim) → t ≠ l ∧ t ≠ p.ri.heap ∧ l ≠ p.ri.heap

/-! ## The walk does not reach `back` inside the stub's scan -/

/-- **Every jump's label is bound** (JMP-BOUND): `check_func_struct` asks it of every `Jmp` and `Jcc` (reason 106,
`jumps_bound`), in a CUT build too, and `CodeStatic` has it (`StepStatic.label`). -/
theorem jmpBound_of_codeStatic {prog : MachEv.Prog} {tbl : MachEv.AbiTable World} {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic prog tbl dep fl) {g : Nat}
    {ops : List beamc_core.mach.MachOp} (code : prog.funcs[g]? = some ops) : JmpBound ops :=
  fun k l h => cs.step.label g ops k l code (.inl h)

/-- **The scan of a cold stub the walk's step is at passes no `Label back`** (`Taken.notBack`). -/
theorem notBack_walk {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci)) (sf : SegFwd s)
    (chk : opt_verify.seg.check_segment W.arF s = ok true) (bound : JmpBound W.mf.ops.val) (below : LabelsBelow W.mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique W.mf.ops.val) {cond : beamc_core.mach.Cond} {l sp rm : U32}
    (ho : c.op = .Jcc cond l) {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {sb : mach_verify.segprod.Stub}
    (B : StubStep W ci y y' c l sp rm ro ke sb) (frame : I64) (scE : mach_verify.segprod.StubScan)
    (hE : W.mf.ops.val[scE.i.val]? = some (.Jmp sb.back)) (hbE : scE.back = opt_verify.seg.NONE) (pc : Nat)
    (h : InRest c.pB W.mf frame scE pc) : W.mf.ops.val[pc]? ≠ some (.Label sb.back) := by
  intro hB
  obtain ⟨lp, rp⟩ := (I.ok _ _ S.call).pb
  rcases B.next with ⟨⟨q, hr⟩, last⟩ | ⟨-, -, e, he, hne⟩
  · obtain ⟨hq, hnp⟩ := call_stub_back c ho B.stub hr
    have hpc : pc = q.val := by
      have hl := labelPosOK_of_lp lp below sb.back (fun e => hnp (UScalar.eq_of_val_eq (hq.trans e))) ⟨pc, hB⟩
      rw [← hq] at hl
      exact uniq _ _ _ hB hl
    obtain ⟨c', hc', ncc, fo, -⟩ := S.follows sf I last
    rcases fo with e | ⟨ex, he, ab, -⟩
    · exact ncc e.symm
    · unfold Call.exit at he
      rw [hr] at he
      cases Option.some.inj he
      rw [hpc] at h hB
      exact scan_not_back I ne (nextF_of_check_segment chk) rp
        (BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of lp below uniq)
        (BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of below) bound h hB hE hbE hc' ab
  · have h0 := rest_cut h hB hE
    rw [he] at h0
    exact hne (Result.ok_injective h0)

/-! ## The macro step at the branch -/

/-- **The macro step at a branch to the cold stub `sb`**: the `Jcc` runs at `i`, and the run is at the stub's `back` for
the first time after it at `k'`. -/
structure AtBranch (P : WProg World) (st : Nat → MachEv.State World) (g k i k' pos : Nat) (cond : beamc_core.mach.Cond)
    (l : U32) (sb : mach_verify.segprod.Stub) : Prop where
  ge : k ≤ i
  lt : i < k'
  moved : st i = movePc (st k) pos
  func : (st k).func = g
  op : (P.W g).mf.ops.val[pos]? = some (.Jcc cond l)
  stub : AtStub P (st i) sb
  back : AtBack P (st k') sb
  first : ∀ m, i < m → m < k' → ¬ AtBack P (st m) sb

/-- The event's step is at the producer's position: the ops from the boundary to its call are absorbed. -/
theorem absorb_event {W : SegCalls} {X : CutCtx World} {pin : EntryPin} {ci : Usize} {s : opt_verify.seg.Segment}
    {σt : MachEv.State World} {y y' : WState} {a : SymStep} {c : Call W.mf W.sigs W.atoms}
    (ht : TgtPc X W pin ci σt y) (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) {cond : beamc_core.mach.Cond} {l : U32}
    (hj : c.op = .Jcc cond l) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Gc sp ro ke rm) : ∃ d, Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry := by
  obtain ⟨-, _, c0, d, -, -, hc0, hpos, -⟩ := id ht
  rw [S.call] at hc0
  cases hc0
  rcases hpos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨⟨hr, -, b1, hb1, hk1⟩ | ⟨hr, -, -, b1, -, hb1, hk1, -⟩, -⟩
  · exact ⟨d, h⟩
  · exact (h.ne_jcc _ _ hj).elim
  · exfalso
    rcases AheadStay.kind_cases S I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
    · cases hr.symm.trans h1
    · rw [hb1] at hb
      cases hb
      rw [hk1, hk] at h2
      cases h2
  · exfalso
    rcases AheadStay.kind_cases S I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
    · cases hr.symm.trans h1
    · rw [hb1] at hb
      cases hb
      rw [hk1, hk] at h2
      cases h2

section Run
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}

theorem branch_at (S : ProgStat P mabi row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) (out : ¬ InStub P R.T.st k'.1) {pin : EntryPin} {ci : Usize} {y y' : WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    {cond : beamc_core.mach.Cond} {l : U32} (hj : c.op = .Jcc cond l) {sp rm : U32}
    {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Gc sp ro ke rm) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at c.pB (P.W g).mf l = ok (some sb)) :
    ∃ i, AtBranch P R.T.st g k.1 i k'.1 c.pos.val cond l sb ∧ InLen R.T.len k'.1 := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have hf : (R.T.st k.1).func = g := ht.1.trans (S.shared g hg).2.2.2.2.2
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) :=
    (stub_at_congr (I.ok _ _ sT.call).pb.2 l).symm.trans hst
  obtain ⟨d, ha⟩ := absorb_event ht sT I hj hk
  have hin : InLen R.T.len k'.1 := (WTrace.hop_in hop).2
  obtain ⟨hlt, hB, nB⟩ : k.1 < k'.1 ∧ MacroBounds.B P R.T.st k'.1 ∧
      ∀ j, k.1 < j → j < k'.1 → ¬ MacroBounds.B P R.T.st j := by
    rcases id hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [r.B] at hB nB
      exact ⟨hlt, hB, nB⟩
  obtain ⟨i, hki, hik, hsi, -, -⟩ := to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin hB run hf ha (fun l' h => by rw [hj] at h; cases h)
    (fun f h => by rw [hj] at h; cases h)
  have hsi : R.T.st i = movePc (R.T.st k.1) c.pos.val := hsi
  have hik : i < k'.1 := hik
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have opc : (P.W g).mf.ops.val[c.pos.val]? = some (.Jcc cond l) := by
    rw [← hj]
    exact c.atOp
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by
    rw [hfi, hsi]
    show P.prog.opAt g c.pos.val = _
    simp [MachEv.Prog.opAt, F.table.code, opc]
  have hat : AtStub P (R.T.st i) sb := ⟨cond, l, hopi, by rw [hfi]; exact hst0⟩
  have first : ∀ m, i < m → m < k'.1 → ¬ AtBack P (R.T.st m) sb := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro h1 h2 hb
      exact nB m (by have : k.1 ≤ i := hki; omega) h2
        (.inr (.inl ⟨i, sb, h1, hat, hb, fun m' a b => ih m' b a (by omega)⟩))
  refine ⟨i, ⟨hki, hik, hsi, hf, opc, hat, ?_, first⟩, hin⟩
  by_contra nb
  refine out ⟨i, sb, hik, hat, fun m h1 h2 => ?_⟩
  rcases Nat.lt_or_eq_of_le h2 with h | rfl
  · exact first m h1 h
  · exact nb

theorem condition_movePc {σ : MachEv.State World} {q : Nat} (c : beamc_core.mach.Cond) :
    (movePc σ q).m.condition c = σ.m.condition c := by
  cases c <;> rfl

/-- What an `AtBack` at `g` is in the function's ops. -/
theorem atBack_label (T : TableOf P g) {s : MachEv.State World} (hf : s.func = g) {sb : mach_verify.segprod.Stub} :
    AtBack P s sb ↔ (P.W g).mf.ops.val[s.m.pc]? = some (.Label sb.back) := by
  unfold AtBack opOf
  rw [hf]
  simp [MachEv.Prog.opAt, T.code]

/-- **The branch not taken only moves the pc** to the stub's `back` (`goes`: `Label back` or `Jmp back` follows it), and
so does the branch taken where the stub's label is its `back`; otherwise the run is at the stub's label at `i + 1`,
before `k'`. -/
theorem branch_cases (T : TableOf P g) {k i k' pos : Nat} {cond : beamc_core.mach.Cond} {l : U32}
    {sb : mach_verify.segprod.Stub} (A : AtBranch P R.T.st g k i k' pos cond l sb) (hin : InLen R.T.len k')
    (goes : GoesOnAt (P.W g).mf.ops.val pos sb.back) :
    ((∃ q, R.T.st k' = movePc (R.T.st k) q) ∧ ((R.T.st k).m.condition cond = some false ∨ l = sb.back)) ∨
      ((R.T.st k).m.condition cond = some true ∧ l ≠ sb.back ∧ i + 1 < k' ∧
        ∃ pl, (P.W g).mf.ops.val[pl]? = some (.Label l) ∧ R.T.st (i + 1) = movePc (R.T.st k) pl) := by
  have hfi : (R.T.st i).func = g := by rw [A.moved]; exact A.func
  have hfn : P.prog.funcs[(R.T.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by
    rw [hfi, A.moved]
    show P.prog.opAt g pos = _
    simp [MachEv.Prog.opAt, T.code, A.op]
  have h1 := A.lt
  have step : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) :=
    R.T.step i (hin.le (by omega))
  obtain ⟨b, hcd⟩ := step_jccDefined hfn hopi step
  have hcd0 : (R.T.st k).m.condition cond = some b := by
    rw [A.moved, condition_movePc] at hcd
    exact hcd
  cases b with
  | false =>
    refine .inl ⟨?_, .inl hcd0⟩
    obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hopi hcd step
    have e1 : R.T.st (i + 1) = movePc (R.T.st k) (pos + 1) := by rw [e, A.moved]; rfl
    have f1 : (R.T.st (i + 1)).func = g := by rw [e1]; exact A.func
    rcases goes with hl | hj
    · -- the next op is the label
      have hb : AtBack P (R.T.st (i + 1)) sb := (atBack_label T f1).mpr (by rw [e1]; exact hl)
      have : k' = i + 1 := by
        by_contra hne
        exact A.first (i + 1) (by omega) (by omega) hb
      exact ⟨_, by rw [this]; exact e1⟩
    · -- the next op jumps to it
      have ne : k' ≠ i + 1 := by
        intro h
        have hb := (atBack_label T (h ▸ f1)).mp A.back
        rw [h, e1] at hb
        cases (show (P.W g).mf.ops.val[pos + 1]? = _ from hb).symm.trans hj
      have step2 : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st (i + 1)) (R.T.ev (i + 1))
          (R.T.st (i + 1 + 1)) := R.T.step (i + 1) (hin.le (by omega))
      have hop2 : P.prog.opAt (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc = some (.Jmp sb.back) := by
        rw [f1, e1]
        show P.prog.opAt g (pos + 1) = _
        simp [MachEv.Prog.opAt, T.code, hj]
      obtain ⟨-, q, hq, e2⟩ := BeamcProofs.CertCheck.SegprodTrace.step_jmp (by rw [f1]; exact T.code) step2 hop2
      have e3 : R.T.st (i + 1 + 1) = movePc (R.T.st k) q := by rw [e2, e1]; rfl
      have hb : AtBack P (R.T.st (i + 1 + 1)) sb :=
        (atBack_label T (by rw [e3]; exact A.func)).mpr (by rw [e3]; exact hq)
      have : k' = i + 1 + 1 := by
        by_contra hne
        exact A.first (i + 1 + 1) (by omega) (by omega) hb
      exact ⟨q, by rw [this]; exact e3⟩
  | true =>
    obtain ⟨pl, hpl, e⟩ := step_jccTaken hfn hopi hcd step
    have e1 : R.T.st (i + 1) = movePc (R.T.st k) pl := by rw [e, A.moved]; rfl
    have f1 : (R.T.st (i + 1)).func = g := by rw [e1]; exact A.func
    by_cases hlb : l = sb.back
    · have hb : AtBack P (R.T.st (i + 1)) sb := (atBack_label T f1).mpr (by rw [e1, ← hlb]; exact hpl)
      have : k' = i + 1 := by
        by_contra hne
        exact A.first (i + 1) (by omega) (by omega) hb
      exact .inl ⟨⟨pl, by rw [this]; exact e1⟩, .inr hlb⟩
    · refine .inr ⟨hcd0, hlb, ?_, pl, hpl, e1⟩
      by_contra hge
      have h : k' = i + 1 := by omega
      have hb := (atBack_label T (h ▸ f1)).mp A.back
      rw [h, e1] at hb
      have hb' : (P.W g).mf.ops.val[pl]? = some (.Label sb.back) := hb
      rw [show (P.W g).mf.ops.val[pl]? = some (.Label l) from hpl] at hb'
      cases Option.some.inj hb'
      exact hlb rfl

/-- **The run stays in the branch's function inside the stub.** -/
theorem inside_func (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {k i k' pos : Nat}
    {cond : beamc_core.mach.Cond} {l : U32} {sb : mach_verify.segprod.Stub}
    (A : AtBranch P R.T.st g k i k' pos cond l sb) (hin : InLen R.T.len k')
    (goes : GoesOnAt (P.W g).mf.ops.val pos sb.back) {m : Nat} (h1 : i < m) (h2 : m < k') :
    (R.T.st m).func = g := by
  have T := (S.fn g hg).table
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  have hfi : (R.T.st i).func = g := by rw [A.moved]; exact A.func
  have pci : (R.T.st i).m.pc = pos := by rw [A.moved]; rfl
  have hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) := by
    obtain ⟨c', l', ho, h⟩ := A.stub
    rw [hfi] at h
    have e : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by
      rw [hfi, pci]
      simp [MachEv.Prog.opAt, T.code, A.op]
    cases (show P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = _ from ho).symm.trans e
    exact h
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (S.lp g hg) T.below T.uniq
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of T.below
  have hs : BeamcProofs.CertCheck.SegprodGcStubRun.Steps P.arch mabi P.prog
      (MachEv.abiTable P.arch thunkOf unpack exportOf) P.runtime (fun j => R.T.st (i + j)) (m - i) := by
    intro j hj
    have h : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st (i + j)) (R.T.ev (i + j)) (R.T.st (i + j + 1)) :=
      R.T.step (i + j) (hin.le (by omega))
    rw [htbl] at h
    exact ⟨_, h⟩
  have key := (BeamcProofs.CertCheck.SegprodGcStubRun.stub_inside hla hno hst T.code (st := fun j => R.T.st (i + j))
    (J := m - i) (c := cond) hfi (by show (P.W g).mf.ops.val[(R.T.st i).m.pc]? = _; rw [pci]; exact A.op)
    (by show GoesOnAt _ (R.T.st i).m.pc _; rw [pci]; exact goes) hs (by omega)
    (fun j a b => A.first (i + j) (by omega) (by omega))).1
  have e1 : i + (m - i) = m := by omega
  simpa only [e1] using key

/-! ## The stub taken -/

/-- **A save through SP has the frame up, inside the process stack**, apart from the young generation. -/
theorem room_of {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) (H : StubStat P g)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {p : mach_verify.segprod.Prod}
    (rp : Rest (P.W g).p0 p) (T : TableOf P g) {s : MachEv.State World} (hf : s.func = g) (here : RunHere P dep s)
    {fr : I64} (hfr : FrameIs p fr) {src : U8} {off : I32}
    (ho : (P.W g).mf.ops.val[s.m.pc]? = some (.Store src p.ri.sp off)) :
    (s.m.regs p.ri.sp.val).toNat + fr.val ≤ 2 ^ 64 ∧
      ((s.m.regs p.ri.sp.val).toNat + fr.val ≤ s.proc.youngLo.toNat ∨
        (s.m.regs Arch.x86.heapReg).toNat ≤ (s.m.regs p.ri.sp.val).toNat) := by
  have hsp : p.ri.sp.val = 4 := by
    rw [rp.ri]
    exact (BeamcProofs.CertCheck.SegprodGcSite.ri_x86 H.regs).2.1
  have hop : P.prog.opAt s.func s.m.pc = some (.Store src p.ri.sp off) := by
    rw [hf]
    simp [MachEv.Prog.opAt, T.code, ho]
  have up := (cs.spStore _ _ _ _ _ hop hsp).1
  have slot := entrySlot_up (prog := P.prog) up
  have top := here.frames.chain.top
  have win := here.probe.window cs.probe
  have hle : fr.val ≤ (P.prog.frameSize s.func : Int) := by
    rw [StubStays.frameIs_val hfr, hf, frame]
    unfold StubStays.frameOf
    rw [rp.frame]
    split
    · exact Int.natCast_nonneg _
    · rename_i f h
      exact_mod_cast H.frame f h
  obtain ⟨s1, s2, -⟩ := here.heap.sep
  have ht := s.stackTop.isLt
  have e4 : s.m.regs Arch.x86.spReg = s.m.regs 4 := rfl
  rw [hsp]
  rw [slot, e4] at top win
  refine ⟨by omega, ?_⟩
  rcases s2 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

variable (S : ProgStat P mabi row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  (G : MoveStat P g) (H : StubStat P g) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)

include S r x86 hg G H frame in
/-- **The run through a taken cold stub** (`GcStubSite.Taken`). `here`: the run's frames at each position of the macro
step. -/
theorem taken_run (real : mabi = abiReal) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {y y' : WState}
    {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) {cond : beamc_core.mach.Cond} {l sp rm : U32}
    (ho : c.op = .Jcc cond l) {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {sb : mach_verify.segprod.Stub}
    (B : StubStep (P.W g) ci y y' c l sp rm ro ke sb) {k i k' : Nat}
    (A : AtBranch P R.T.st g k i k' c.pos.val cond l sb) (hin : InLen R.T.len k') (fk' : (R.T.st k').func = g)
    (here : ∀ m, k ≤ m → m ≤ k' → RunHere P dep (R.T.st m)) (nl : l ≠ sb.back) (lt : i + 1 < k') {pl : Nat}
    (hpl : (P.W g).mf.ops.val[pl]? = some (.Label l)) (at' : R.T.st (i + 1) = movePc (R.T.st k) pl)
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable Arch.x86 thunkOf unpack exportOf) :
    Taken (P.X g) (P.W g) (R.T.st k) (R.T.st k') c.pB l sb thunkOf unpack exportOf P.runtime
      (fun j => R.T.st (i + 1 + j)) (k' - (i + 1)) pl := by
  have F := S.fn g hg
  have T := F.table
  have I := T.inv ci hs
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨lp, rp⟩ := (I.ok _ _ sT.call).pb
  have ek : i + 1 + (k' - (i + 1)) = k' := by omega
  have ki := A.ge
  have fn : ∀ j, j < k' - (i + 1) → (R.T.st (i + 1 + j)).func = g := fun j hj =>
    inside_func S hg A hin B.goes (by omega) (by omega)
  exact
    { ops := by rw [eP, eF]; exact T.code
      start := at'
      label := hpl
      steps := by
        intro j hj
        have h : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st (i + 1 + j)) (R.T.ev (i + 1 + j))
            (R.T.st (i + 1 + j + 1)) := R.T.step (i + 1 + j) (hin.le (by omega))
        rw [htbl, x86] at h
        rw [F.mabi, eP]
        exact ⟨_, h⟩
      last := by show R.T.st (i + 1 + (k' - (i + 1))) = _; rw [ek]
      back := by
        show (P.W g).mf.ops.val[(R.T.st (i + 1 + (k' - (i + 1)))).m.pc]? = _
        rw [ek]
        exact (atBack_label T fk').mp A.back
      first := fun j h0 hj h => A.first (i + 1 + j) (by omega) (by omega) ((atBack_label T (fn j hj)).mpr h)
      ne := nl
      notBack := notBack_walk sT I (T.noErr ci hs) (F.fwd ci hs) (G.chk ci hs)
        (jmpBound_of_codeStatic cs T.code) T.below T.uniq ho B
      regs := by rw [rp.ri]; exact H.regs
      lp := lp
      below := T.below
      uniq := T.uniq
      room := by
        rintro fr hfr j hj ⟨src, off, h⟩
        exact room_of cs H frame rp T (fn j hj) (here _ (by omega) (by omega)) hfr h
      sepAt := by
        intro j hj
        have h := (here (i + 1 + j) (by omega) (by omega)).heap.sep
        have key : ∀ a, a = abiReal → ∀ s : MachEv.State World, MachEv.Separated Arch.x86 abiReal s →
            MachEv.Separated Arch.x86 a s := by
          rintro _ rfl s hs
          exact hs
        rw [F.mabi]
        exact key _ real _ h }

/-! ## The room -/

theorem hcast_off {off : I32} (h0 : 0 < off.val) : ((IScalar.hcast .U64 off : U64).val : Int) = off.val := by
  have hv : (off.bv.signExtend 64).toInt = off.val := BitVec.toInt_signExtend_of_le (by decide)
  have hc := BitVec.toInt_eq_toNat_cond (off.bv.signExtend 64)
  have hl := (off.bv.signExtend 64).isLt
  show ((off.bv.signExtend 64).toNat : Int) = off.val
  rw [hv] at hc
  split at hc <;> omega

/-- `heap_room`'s arithmetic: the check's offset is the words asked for, and the room is at most that. -/
theorem room_words {w n : U64} {off : I32} {rm : U32} (pos : 0 < off.val)
    (sat : core.num.U64.saturating_mul w 8#u64 = ok (IScalar.hcast .U64 off)) (hn : w * 8#u64 = ok n)
    (e : rm = UScalar.cast .U32 n) : ((8 * w.val : Nat) : Int) = off.val ∧ rm.val ≤ 8 * w.val := by
  have h8 : (8#u64 : U64).val = 8 := rfl
  have hv := BeamcProofs.RouteB.Checker.AllocAt.mul_val64 hn
  have hb : n.val < 2 ^ 64 := n.bv.isLt
  rw [h8] at hv
  have hs : (BitVec.ofNat 64 (min (w.val * (8#u64 : U64).val) (2 ^ 64 - 1))).toNat =
      (IScalar.hcast .U64 off : U64).val := congrArg UScalar.val (Result.ok_injective sat)
  rw [h8, BitVec.toNat_ofNat, Nat.min_eq_left (by omega), Nat.mod_eq_of_lt (by omega)] at hs
  have ho := hcast_off pos
  refine ⟨by omega, ?_⟩
  have hm : rm.val = n.val % 2 ^ 32 := by
    rw [e]
    exact UScalar.cast_val_eq .U32 n
  have := Nat.mod_le n.val (2 ^ 32)
  omega

/-- **`Prem` from the room at the state after**: the opening's heap register read is the machine's heap register. -/
theorem prem_of {X : CutCtx World} {σt' : MachEv.State World} {rm : U32} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {ps' : certcheck_mach.path_check.P}
    {y : WState} {R : Reads} {en : Bool} (hname : y.2.1.heap_reg.val = Arch.x86.heapReg)
    (room : 0 < rm.val → (σt'.m.regs Arch.x86.heapReg).toNat + rm.val ≤
      (MachEv.ctxWord X.mabi σt' .heapLimit).toNat)
    (sep : MachEv.Separated Arch.x86 X.mabi σt') (osep : MachEv.OffSeparated X.mabi X.prog σt') :
    Prem X σt' rm ar st ro ke ps' y R en (zonesAfter X σt' sep osep) := by
  intro saved ar1 st1 ar3 st3 out _ hrm i6 st4 hg
  obtain ⟨_, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, -, -, ch, -, -, -, -, -, -, -, -, -, -, -, -, fin⟩ := out
  have hrg : st1.heap_reg = y.2.1.heap_reg := BeamcProofs.CertCheck.ApplyGcMem.Step.heapReg ch.1
  rcases fin with ⟨ea, es⟩ | ⟨-, -, i6', st4', hg', hold, e⟩
  · subst ea es
    intro E ρ φ hc
    exact BeamcProofs.CertCheck.Region.RegionFacts.mono hc.region rfl rfl (fun _ _ => rfl)
      (BeamcProofs.CertCheck.Region.RegionSame.symm (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.2.2.2.2.2)
  · have h := Result.ok_injective (hg'.symm.trans hg)
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    rw [e]
    have hr : (Reads.ofState σt'.m).reg st1.heap_reg.val = σt'.m.regs Arch.x86.heapReg := by
      rw [hrg, hname]
      rfl
    exact BeamcProofs.CertCheck.GcOpening.heapPrem_zonesOf hold _ hr (Nat.le_refl _) (room hrm)

include S r x86 hg G H frame in
/-- **The room of a cold stub's step is there after it** (E2-ROOM), whether the branch is taken or not. -/
theorem room_stub (real : mabi = abiReal) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {y y' : WState}
    {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) {cond : beamc_core.mach.Cond} {l sp rm : U32}
    (ho : c.op = .Jcc cond l) {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {sb : mach_verify.segprod.Stub}
    (B : StubStep (P.W g) ci y y' c l sp rm ro ke sb) {k i k' : Nat}
    (A : AtBranch P R.T.st g k i k' c.pos.val cond l sb) (hin : InLen R.T.len k') (fk' : (R.T.st k').func = g)
    (here : ∀ m, k ≤ m → m ≤ k' → RunHere P dep (R.T.st m))
    (chk : ∀ m, k ≤ m → m < k' → RunRoom.CheckInv P.prog (R.T.st m)) (hrm : 0 < rm.val) :
    ((R.T.st k').m.regs Arch.x86.heapReg).toNat + rm.val ≤
      (MachEv.ctxWord (P.X g).mabi (R.T.st k') .heapLimit).toNat := by
  have F := S.fn g hg
  have T := F.table
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have hne : rm ≠ 0#u32 := by
    rintro rfl
    exact absurd hrm (by decide)
  obtain ⟨w, hw, h3, t, lr, off, lim, lab, o1, o2, o3, o4, hl8, hoff, hsat, n, hn, erm⟩ :=
    heap_room_spec B.room hne
  obtain ⟨hwo, hle⟩ := room_words hoff hsat hn erm
  rcases branch_cases T A hin B.goes with ⟨⟨q, moved⟩, nt⟩ | ⟨-, nl, lt, pl, hpl, at'⟩
  · -- not taken: the check compared it
    have nt : (R.T.st k).m.condition cond = some false := nt.resolve_right (H.noLoop _ _ _ B.stub)
    obtain ⟨ntl, nth, nlh⟩ := H.roomRegs _ _ _ _ _ _ _ _ B.room hne o1 o2
    have rp := ((T.inv ci hs).ok _ _ sT.call).pb.2
    have regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok c.pB.ri := by rw [rp.ri]; exact H.regs
    have h13 : c.pB.ri.heap = 13#u8 := UScalar.eq_of_val_eq (StubStays.regsAre_x86 regs).heap
    have h15 : c.pB.ri.ctx = 15#u8 := UScalar.eq_of_val_eq (BeamcProofs.CertCheck.SegprodGcSite.ri_x86 regs).2.2
    rw [h13] at o1 nth nlh
    rw [h15] at o2
    have ec : beamc_core.mach.MachOp.Jcc cond l = .Jcc .Ugt lab := Option.some.inj (A.op.symm.trans o4)
    obtain ⟨rfl, -⟩ := beamc_core.mach.MachOp.Jcc.inj ec
    have code : ∀ {j op}, (P.W g).mf.ops.val[j]? = some op → P.prog.opAt g j = some op := by
      intro j op h
      simp [MachEv.Prog.opAt, T.code, h]
    have fi : (R.T.st i).func = g := by rw [A.moved]; exact A.func
    have C : RunRoom.Check P.prog (R.T.st i).func (c.pos.val - 3) t lr off lim lab := by
      rw [fi]
      exact
        { lea := code o1
          load := by rw [show c.pos.val - 3 + 1 = c.pos.val - 2 by omega]; exact code o2
          cmp := by rw [show c.pos.val - 3 + 2 = c.pos.val - 1 by omega]; exact code o3
          jcc := by rw [show c.pos.val - 3 + 3 = c.pos.val by omega]; exact code o4
          limit := by rw [hl8]; unfold abi.CTX_OFF_HEAP_LIMIT; rfl
          regs := ⟨fun e => ntl (UScalar.eq_of_val_eq e), fun e => nth (UScalar.eq_of_val_eq e),
            fun e => nlh (UScalar.eq_of_val_eq e)⟩ }
    have e1 : (R.T.st i).m.regs = (R.T.st k).m.regs := by rw [A.moved]; rfl
    have e2 : RunRoom.hlim (R.T.st i) = RunRoom.hlim (R.T.st k) := by rw [A.moved]; rfl
    have h := RunRoom.room_below (chk i A.ge A.lt) C (by rw [A.moved]; show c.pos.val = _; omega)
      (here i A.ge (Nat.le_of_lt A.lt)).heap.sep.1 (here i A.ge (Nat.le_of_lt A.lt)).heap.sep.limitRoom hoff
      (by rw [A.moved, condition_movePc]; exact nt)
    rw [e1, e2] at h
    have em : ∀ s : MachEv.State World, MachEv.ctxWord mabi s .heapLimit = MachEv.ctxWord abiReal s .heapLimit :=
      fun s => by rw [real]
    rw [F.mabi, em, moved]
    show ((R.T.st k).m.regs 13).toNat + rm.val ≤ (RunRoom.hlim (R.T.st k)).toNat
    omega
  · -- taken: the runtime made it
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [x86] at htbl
    have h := alloc_room (taken_run S r x86 hg G H frame real cs hs sT ho B A hin fk' here nl lt hpl at' htbl)
      (A.func.trans eF.symm) B.stub H.words ((F.args ci _ c sT.call).trans (by rw [x86])) hw
    omega

/-! ## The activation chain at the branch -/

/-- **The callers' activations at a branch to a cold stub that calls a row**: a runtime call of a framed function runs
with the frame up (`RunStatic.callRt`), and the stub moved neither SP nor the frames before its call. -/
theorem chain_stub (S : ProgStat P mabi row sigs) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {g : Nat} (hg : g < P.nfun)
    {p : mach_verify.segprod.Prod} {l : U32} {sb : mach_verify.segprod.Stub} {σt σt' : MachEv.State World}
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stt : Nat → MachEv.State World} {J pl : Nat}
    (T : Taken (P.X g) (P.W g) σt σt' p l sb thunkOf unpack exportOf P.runtime stt J pl)
    (hf : σt.func = (P.X g).func) (hst : mach_verify.segprod.stub_at p (P.W g).mf l = ok (some sb))
    (sp : sb.sp ≠ opt_verify.seg.NONE) (here : ∀ j, j < J → RunHere P dep (stt j)) :
    Callee.ChainUp Arch.x86 P.prog σt := by
  obtain ⟨-, eP, -⟩ := S.shared g hg
  obtain ⟨_, _, scE, K, a, b, cop, mF, Sc, Ps⟩ := passed T hf hst
  obtain ⟨eK, fK⟩ := at_call T hf Ps
  have hK := Ps.lt
  have R := StubStays.regsAre_x86 T.regs
  have spK : (stt K).m.regs Arch.x86.spReg = σt.m.regs Arch.x86.spReg := by
    rw [Ps.regs Arch.x86.spReg fun d hd e => (R.args d hd).1 (e.trans R.sp.symm), T.start]
    rfl
  have hop : P.prog.opAt (stt K).func (stt K).m.pc = some cop := by
    have h := Ps.split.op
    rw [← Ps.atCall] at h
    rw [fK, ← eP]
    simp [MachEv.Prog.opAt, T.ops, h]
  have hK' := here K (by omega)
  have up : dep (stt K).func (stt K).m.pc = true ∨ P.prog.frameSize (stt K).func = 0 := by
    rcases Ps.split.callAt with ⟨sym, e, -, -⟩ | ⟨-, e⟩
    · rw [e] at hop
      by_cases h0 : P.prog.frameSize (stt K).func = 0
      · exact .inr h0
      · exact .inl (cs.run.callRt _ _ _ _ hop h0)
    · exact absurd (Sc.sp.symm.trans e) sp
  have h := RunSites.chainUp_flat cs.run hK'.frames up
  have e1 : (stt K).func = σt.func := (congrArg MachEv.State.func eK).trans rfl
  have e2 : (stt K).frames = σt.frames := (congrArg MachEv.State.frames eK).trans rfl
  have e3 : (stt K).stackTop = σt.stackTop := (congrArg MachEv.State.stackTop eK).trans rfl
  unfold Callee.ChainUp at h ⊢
  rw [spK, e1, e2, e3] at h
  exact h

/-! ## `GcTgt` -/

variable {k0 i c : Nat} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
  {eC : Nat → BitVec 64} {pin : EntryPin}
  {π' : Nat → Nat} {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
  (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
  (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) pi ci ar0 w0 y psT)
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {j : U32} (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, cur, .Gc j, false))
  (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Gc j) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
  {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y (restart ar2 st2 cur2) a cl) {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Gc sp ro ke rm)
  {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
  (B : StubStep (P.W g) ci y (restart ar2 st2 cur2) cl l sp rm ro ke sb)

include S r x86 hg G H frame hop hr hpc hs hT hb hi hte fa2 sT hk ho B in
/-- **`StayTgt.gc` and `.mv` at a branch to a cold stub**, taken or not. `out`, `fk'`: where the macro step ends
(`ExitFacts.next`). `chk`: `chk_of`. -/
theorem gcTgt_stub (R0 : Reads) (real : mabi = abiReal) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (ha : R.ATrav k0 (i + 1) k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    (out : ¬ InStub P R.T.st k'.1) (fk' : (R.T.st k'.1).func = g)
    (here : ∀ m, k.1 ≤ m → m ≤ k'.1 → RunHere P dep (R.T.st m))
    (chk : ∀ m, k.1 ≤ m → m < k'.1 → RunRoom.CheckInv P.prog (R.T.st m)) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0)
      (R.T.st k.1) (R.T.st k'.1) y (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps' := by
  have Q := gcAt_run S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk R0 epo ha
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨_, _, _, -, -, ⟨hctxAddr, -⟩, -, -, -, tpc⟩ := id hb
  have hfk : (R.T.st k.1).func = (P.X g).func := tpc.1
  obtain ⟨m, A, hin⟩ := branch_at S r hg hop he run out hs tpc sT ho hk B.stub
  obtain ⟨_, _, _, Sc⟩ := scanned_of B.stub
  have framed := B.framed Q.noNone Sc.small
  have nf : ∀ vn npin, ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
      (P.pw g k0 pi ar0 w0) y psT vn npin → BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn :=
    fun _ _ vo => vo.2.2.2.2
  have tl_of : ∀ vn npin, ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
      (P.pw g k0 pi ar0 w0) y psT vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      (P.X g).f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term :=
    fun _ _ vo _ _ hu hty _ _ hvn =>
      BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R0 CutStepGlue.gcGrows hr.2.1 hT
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi) vo.1 vo.2.2.2.1 hu hty hvn
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hname : y.2.1.heap_reg.val = Arch.x86.heapReg := by
    rw [(BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy)
      (EmptyWire.facts_at hr.2.1 hr.2.2.1 (Nat.lt_of_succ_lt hr.2.2.2.1) hT hy).1).2.2, G.hreg, x86]
  have prem : ∀ sep osep, Prem (P.X g) (R.T.st k'.1) rm ar st ro ke ps' y (Reads.ofState (R.T.st k.1).m)
      (sp != ssa_sym.sym.NONE) (zonesAfter (P.X g) (R.T.st k'.1) sep osep) :=
    prem_of hname (room_stub S r x86 hg G H frame real cs hs sT ho B A hin fk' here chk)
  have h0 := here k.1 (Nat.le_refl _) (Nat.le_of_lt (Nat.lt_of_le_of_lt A.ge A.lt))
  have low : (R.T.st k.1).stackLo.toNat ≤ ((R.T.st k.1).m.regs Arch.x86.spReg).toNat := by
    have hfl := h0.probe.floor
    have hen0 := h0.probe.entry
    unfold entrySlot at hen0
    rw [hfk, eF] at hen0
    have hfit0 := cs.probe.fits g
    split at hen0 <;> omega
  have stub_callRt : sb.sp ≠ opt_verify.seg.NONE →
      sb.collects = true ∧ ∃ (pos : Nat), ∃ sym, (P.W g).mf.ops.val[pos]? = some (beamc_core.mach.MachOp.CallRt sym sb.sp) := by
    intro hspn
    obtain ⟨⟨_, _, _, fr, -, -, i0, sc, -, hrun, -, -, -, hsp, hcol, -⟩, -⟩ :=
      BeamcProofs.CertCheck.SegprodGcStub.stub_at_full B.stub
    have hinv : ∀ s, Relation.ReflTransGen (BeamcProofs.CertCheck.SegprodGcStub.ScanStep cl.pB (P.W g).mf fr)
        (BeamcProofs.CertCheck.SegprodGcStub.scan0 i0) s →
        (s.called = false → s.sp = opt_verify.seg.NONE ∧ s.collects = false) ∧
        (s.sp = opt_verify.seg.NONE ∨ (s.collects = true ∧ ∃ (pos : Nat), ∃ sym, (P.W g).mf.ops.val[pos]? = some (beamc_core.mach.MachOp.CallRt sym s.sp))) := by
      intro s hs
      induction hs with
      | refl => exact ⟨fun _ => ⟨rfl, rfl⟩, .inl rfl⟩
      | tail _ hstep ih =>
        obtain ⟨_, op, hop, sop⟩ := hstep
        cases op with
        | Label _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨-, sk, -, -⟩ := sop
          refine ⟨fun hc => by rw [sk.called] at hc; exact (ih.1 hc).elim fun h1 h2 => ⟨sk.sp.trans h1, sk.collects.trans h2⟩, ?_⟩
          rcases ih.2 with h1 | ⟨h1, h2⟩
          · exact .inl (sk.sp.trans h1)
          · exact .inr ⟨sk.collects.trans h1, by rwa [sk.sp]⟩
        | MovRR _ _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨hnc, -, sk, -, -⟩ := sop
          exact ⟨fun _ => ⟨sk.sp.trans (ih.1 hnc).1, sk.collects.trans (ih.1 hnc).2⟩, .inl (sk.sp.trans (ih.1 hnc).1)⟩
        | MovRI _ _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨hnc, -, -, -, hca, -, hco, hsp', -⟩ := sop
          exact ⟨fun _ => ⟨hsp'.trans (ih.1 hnc).1, hco.trans (ih.1 hnc).2⟩, .inl (hsp'.trans (ih.1 hnc).1)⟩
        | Store _ _ _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨hnc, -, -, -, -, -, hca, -, hco, -, -, hsp', -⟩ := sop
          exact ⟨fun _ => ⟨hsp'.trans (ih.1 hnc).1, hco.trans (ih.1 hnc).2⟩, .inl (hsp'.trans (ih.1 hnc).1)⟩
        | Load _ _ _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨hct, -, -, -, hca, -, hco, -, -, hsp', -⟩ := sop
          refine ⟨fun hc => absurd hc (by rw [hca, hct]; simp), ?_⟩
          rcases ih.2 with h1 | ⟨h1, h2⟩
          · exact .inl (hsp'.trans h1)
          · exact .inr ⟨hco.trans h1, by rwa [hsp']⟩
        | CallRt sym sp =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨-, -, hca, -, hco, hsp', -⟩ := sop
          exact ⟨fun hc => absurd hc (by rw [hca]; simp), .inr ⟨hco, _, sym, by rwa [hsp']⟩⟩
        | GrowStack _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨-, hca, hsp', -⟩ := sop
          exact ⟨fun hc => absurd hc (by rw [hca]; simp), .inl hsp'⟩
        | Jmp _ =>
          simp only [BeamcProofs.CertCheck.SegprodGcStub.ScanOp] at sop
          obtain ⟨hct, -, hca, -, hco, -, -, hsp', -⟩ := sop
          refine ⟨fun hc => absurd hc (by rw [hca, hct]; simp), ?_⟩
          rcases ih.2 with h1 | ⟨h1, h2⟩
          · exact .inl (hsp'.trans h1)
          · exact .inr ⟨hco.trans h1, by rwa [hsp']⟩
        | _ => exact absurd sop id
    rcases (hinv sc hrun).2 with h1 | ⟨h1, h2⟩
    · exact absurd (hsp.symm.trans h1) hspn
    · exact ⟨hcol.symm.trans h1, by obtain ⟨pos, sym, hop'⟩ := h2; exact ⟨pos, sym, by rwa [hsp] at hop'⟩⟩
  have hrow : sb.sp ≠ opt_verify.seg.NONE → sb.sp.val < (P.W g).mf.safepoints.val.length :=
    fun hspn => (B.row (stub_callRt hspn).1).2
  have slotOk : ∀ (x0 : beamc_core.abi.StackMapRoot) (hspn : sb.sp ≠ opt_verify.seg.NONE),
      x0 ∈ ((P.W g).mf.safepoints.val[sb.sp.val]'(hrow hspn)).roots.val → x0.loc_kind = .StackSlot → 0 ≤ x0.reg_or_slot.val →
        ((R.T.st k.1).m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤ (R.T.st k.1).stackTop.toNat := by
    intro x0 hspn hx0 hk0 h0x
    obtain ⟨hc', pos, sym, hop'⟩ := stub_callRt hspn
    have mfK : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs P.prog g (P.W g).mf := by
      rw [← x86]; exact H.mf
    have hrow_eq := BeamcProofs.CertCheck.SegprodGcInline.stackRoots_callRt mfK hop' hspn (B.row hc').2
    have hmem_sr : MachEv.FLoc.slot x0.reg_or_slot.val.toNat ∈
        ((P.W g).mf.safepoints.val[sb.sp.val]'(B.row hc').2).roots.val.filterMap
          (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
      rw [List.mem_filterMap]
      exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩
    have hle := S.call.fc.slots g (pos + 1) _ hrow_eq _ hmem_sr _ rfl
    have hm := here m A.ge (Nat.le_of_lt A.lt)
    have hfm : (R.T.st m).func = g := by rw [A.moved]; exact A.func
    have ht := hm.frames.chain.top
    unfold entrySlot at ht
    rw [hfm, frame] at ht
    rw [frame] at hle
    by_cases hdep : dep g (R.T.st m).m.pc = true
    · rw [if_pos hdep] at ht; rw [A.moved] at ht
      change ((R.T.st k.1).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val + 8 ≤ (R.T.st k.1).stackTop.toNat at ht
      omega
    · by_cases hfz : (P.W g).mf.frame_size = 0#u32
      · rw [hfz] at hle; change _ ≤ 0 at hle; omega
      · exfalso
        have hsp_ne : cl.sp ≠ 0#i64 := by
          unfold BeamcProofs.CertCheck.SegprodGcInline.Framed at framed
          rw [ite_eq_right (by rw [B.sp_eq]; exact hspn)] at framed
          exact framed.resolve_right hfz
        have hent : (R.T.st m).entered = true := by
          have ei := (sp_jcc Q ho).2.2.1
          unfold BeamcProofs.RouteB.E2.EnterInv at ei
          rcases ei with h0 | ⟨_, he⟩
          · exact absurd (IScalar.eq_of_val_eq (by simpa using h0)) hsp_ne
          · rw [A.moved]; exact he
        rcases hm.up hent with hd | hae
        · rw [hfm] at hd; exact hdep hd
        · obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
          obtain ⟨_, _, hopM, _⟩ := A.stub
          dsimp [opOf] at hopM
          rw [hopM] at hop'; cases hop'
          rcases hkind with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;> cases h1
  refine gcTgt_of S r x86 hg G hop hr hpc hs hT hb hi hte fa2 sT hk R0 Q.memOpen B.slots8 ?_
  rcases branch_cases F.table A hin B.goes with ⟨⟨q, moved⟩, -⟩ | ⟨-, nl, lt, pl, hpl, at'⟩
  · exact site_id Q ho B framed moved eC nf tl_of low hrow slotOk prem
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  rw [x86] at htbl
  have T := taken_run S r x86 hg G H frame real cs hs sT ho B A hin fk' here nl lt hpl at' htbl
  cases hc : sb.collects
  · obtain ⟨hn, K, q, q', tr', -, -, -, sat, moved⟩ := grown T hfk B.stub H.still hc
    rw [← Q.x86] at sat
    exact site_grow Q ho B framed hn ((F.args ci _ cl sT.call).trans (by rw [x86])) (by rw [Q.x86]; rfl) sat moved rfl
      rfl rfl (by
        have h := fun j => MachEv.abiTable_noBuffer_except (W := World) (P.X g).arch thunkOf unpack exportOf .grow
          (movePc (R.T.st k.1) q).m j nofun nofun nofun
        exact MachEv.AbiRow.not_touchesBuf (fun j => (h j).1) (by rw [(h 0).2]; exact Nat.zero_le _)) eC
      (fun _ _ => rfl) (fun _ hi => by rw [F.mabi, real]; exact ⟨hi, rfl⟩) hctxAddr nf tl_of prem
  · have fc := S.call.fc
    rw [x86] at fc
    have h0 := here k.1 (Nat.le_refl _) (Nat.le_of_lt (Nat.lt_of_le_of_lt A.ge A.lt))
    refine site_collect Q ho B framed hc T (by rw [eP, eF, ← x86]; exact H.mf) H.fits (fun fr hfr => ?_)
      (by rw [eP]; exact fc) (by rw [eP]; exact chain_stub S cs hg T hfk B.stub (B.row hc).1 (fun j hj =>
        here (m + 1 + j) (by have := A.ge; omega) (by omega))) ?_ eC nf tl_of prem
    · rw [StubStays.frameIs_val hfr]
      unfold StubStays.frameOf
      rw [((F.table.inv ci hs).ok _ _ sT.call).pb.2.frame]
      split
      · exact Int.natCast_nonneg _
      · rename_i f h
        exact_mod_cast H.frame f h
    · have win := h0.probe.window cs.probe
      unfold entrySlot at win
      split at win <;> omega

/-! ## Where the walk goes on -/

include S r hg G H frame hop hs hb sT x86 hk ho B in
/-- **`StayTgt.pc` at a branch to a cold stub**, taken or not. -/
theorem pc_stub (real : mabi = abiReal) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) (out : ¬ InStub P R.T.st k'.1) (fk' : (R.T.st k'.1).func = g)
    (here : ∀ m, k.1 ≤ m → m ≤ k'.1 → RunHere P dep (R.T.st m)) :
    TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) := by
  have F := S.fn g hg
  have T := F.table
  have I := T.inv ci hs
  obtain ⟨eA, -, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨m, A, hin⟩ := branch_at S r hg hop he run out hs tpc sT ho hk B.stub
  have back : ∃ p, BackAtPc (P.X g) (R.T.st k.1) (R.T.st k'.1) cl.sp p := by
    rcases branch_cases T A hin B.goes with ⟨⟨q, moved⟩, -⟩ | ⟨-, nl, lt, pl, hpl, at'⟩
    · rw [moved]
      exact ⟨q, rfl, rfl, rfl, rfl, id, fun _ e => .inl e⟩
    · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
      rw [x86] at htbl
      exact ⟨_, taken_back (taken_run S r x86 hg G H frame real cs hs sT ho B A hin fk' here nl lt hpl at' htbl) tpc.1
        (eA.trans x86) B.stub cl.sp⟩
  obtain ⟨p, back⟩ := back
  have rp := (I.ok _ _ sT.call).pb.2
  have spR : cl.pB.ri.sp.val = (P.X g).arch.spReg := by rw [rp.ri, eA]; exact F.ri.1
  have ctxR : cl.pB.ri.ctx.val = (P.X g).arch.ctxReg := by rw [rp.ri, eA]; exact F.ri.2
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) :=
    (stub_at_congr rp l).symm.trans B.stub
  obtain ⟨sb', hst', h⟩ := EventTgt.jcc_event sT I (F.fwd ci hs) ho
  rcases h with ⟨q, hr'⟩ | ⟨hc', a', ha', hk'⟩
  · exact tgtPc_stubGoto T eF tpc hs sT (F.fwd ci hs) spR ctxR ho hst0 hr' back A.back
  · exact StubEdge.tgtPc_stubEdge (S.facts g hg) tpc sT.call spR ctxR ho hst0 hs sT.at_ (by rw [hk]; nofun) hc' ha'
      hk' back A.back

end Run

/-! ## The pending callers' half of the entry words -/

section Entry
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **Along the run every inline heap check has compared what it says** (`gcTgt_stub`'s `chk`). -/
theorem chk_of (r : RunStat R) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {n : Nat}
    (hin : InLen R.T.len n) (fr : ∀ m, m < n → FrInv abiReal P.prog P.tbl dep (R.T.st m)) :
    ∀ m, m < n → RunRoom.CheckInv P.prog (R.T.st m) := by
  intro m hm
  have step : ∀ j, j < n → ∃ tr, MachEvStep Arch.x86 abiReal P.prog P.tbl P.runtime (R.T.st j) tr (R.T.st (j + 1)) :=
    fun j hj => by
      have h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st j) (R.T.ev j) (R.T.st (j + 1)) :=
        R.T.step j (hin.le (by omega))
      rw [x86] at h
      exact ⟨_, h⟩
  refine RunRoom.checkInv_run cs.run r.pc m (fun j hj => step j (by omega)) (fun j hj => fr j (by omega)) ?_
  obtain ⟨tr, h⟩ := step m hm
  generalize R.T.st (m + 1) = s' at h
  cases h <;> assumption

/-- **Up to a position inside a taken stub the pending callers are kept**: each step stays (`StubStays`). -/
theorem callers_inside (r : RunStat R) {g k i k' pos pl : Nat} {cond : beamc_core.mach.Cond} {l : U32}
    {sb : mach_verify.segprod.Stub} (A : AtBranch P R.T.st g k i k' pos cond l sb) (hin : InLen R.T.len k')
    (stays : AheadStay.StubStays R k) (at' : R.T.st (i + 1) = movePc (R.T.st k) pl) :
    ∀ n, i + 1 + n ≤ k' → AheadStay.KeepsCallers P abiReal (R.T.st k) (R.T.st (i + 1 + n))
  | 0, _ => by
    show AheadStay.KeepsCallers P abiReal (R.T.st k) (R.T.st (i + 1))
    rw [at']
    exact ⟨fun _ _ h => AheadStay.kept_move h, fun _ h => h⟩
  | n + 1, h =>
    (callers_inside r A hin stays at' n (by omega)).trans
      (r.keep (i + 1 + n) (hin.le (by omega))
        (stays i sb A.ge ⟨_, A.moved⟩ (i + 1 + n) ⟨by omega, A.stub, fun m a b => A.first m a (by omega)⟩
          (hin.le (by omega))))

variable (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  (G : MoveStat P g) (H : StubStat P g) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)

include S r x86 hg G H frame in
/-- **`EntryCsr` across a branch to a cold stub** (`ExitFacts.runs`): the entry words are those at the homes, before the
step the walk's (`homes`) and after it the run's own. `reg`: before the frame is entered, where a stub grows the stack,
every home is the register. -/
theorem entry_stub {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {y y' : WState}
    {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a cl) {cond : beamc_core.mach.Cond} {l sp rm : U32}
    (ho : cl.op = .Jcc cond l) {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {sb : mach_verify.segprod.Stub}
    (B : StubStep (P.W g) ci y y' cl l sp rm ro ke sb) {k i k' : Nat}
    (A : AtBranch P R.T.st g k i k' cl.pos.val cond l sb) (hin : InLen R.T.len k') (fk' : (R.T.st k').func = g)
    (here : ∀ m, k ≤ m → m ≤ k' → RunHere P dep (R.T.st m)) (stays : AheadStay.StubStays R k) {eC : Nat → BitVec 64}
    (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k) r = eC r)
    (reg : sb.sp = opt_verify.seg.NONE → ∀ r ∈ Arch.x86.csrs, RegHome Arch.x86 P.prog (R.T.st k) r)
    {ks : List (Kont World)} {σs : State World} (stack : CalleeRun.StackK P abiReal R row
      (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σs (R.T.st k))
    (ent : EntryCsr P abiReal eC ks (R.T.st k)) :
    EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k')) ks (R.T.st k') := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have hfk : (R.T.st k).func = (P.X g).func := A.func.trans eF.symm
  rcases branch_cases F.table A hin B.goes with ⟨⟨q, moved⟩, -⟩ | ⟨-, nl, lt, pl, hpl, at'⟩
  · rw [moved]
    refine entryCsr_congr (t := R.T.st k) (fun r hr => homes r hr) S.ret.fc ?_ (fun _ _ => .of_mem rfl) ent
    exact viewLe_refl _
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  rw [x86] at htbl
  have T := taken_run S r x86 hg G H frame rfl cs hs sT ho B A hin fk' here nl lt hpl at' htbl
  have ki := A.ge
  cases hc : sb.collects
  · obtain ⟨hn, K, q, q', tr', hK, eK, hcal, sat, moved⟩ := grown T hfk B.stub H.still hc
    rw [← htbl, eP] at hcal
    rw [← htbl, eP, F.mabi, ← x86] at sat
    rw [eF] at hcal
    have h1 : RunHere P dep (movePc (R.T.st k) q) := by
      rw [← eK]
      exact here _ (by omega) (by omega)
    have e := entry_inline S x86 cs rfl h1 (by
      show P.tbl.calleeAt P.prog (R.T.st k).func q = _
      rw [A.func]
      exact hcal) (by rw [htbl]; rfl) sat homes
      (fun h r hr => homeCsr_nc (by rw [← x86]; exact sat) h (by rw [htbl]; rfl) hr (reg hn r hr)) stack ent
    rw [moved]
    refine entryCsr_congr (t := R.T.st (i + 1 + (K + 1))) (fun _ _ => rfl) S.ret.fc ?_ (fun _ _ => .of_mem rfl) e
    exact viewLe_refl _
  · obtain ⟨frame0, i0, scE, K, sa, b, cop, mF, Sc, Ps⟩ := passed T hfk B.stub
    obtain ⟨rr, split, -⟩ := B.roots
    have hom := pass_homes T hfk Sc Ps B.stub split B.slotsOk H.fits (by rw [eP, eF, ← x86]; exact H.mf)
    obtain ⟨cal, tr', hcal, hq, -, sat⟩ := call_row T hfk Ps
    have hK := Ps.lt
    rw [← htbl, eP] at hcal
    rw [← htbl, eP, F.mabi, ← x86] at sat
    have v0 := Ps.viewPre
    have v1 := Ps.viewPost
    rw [T.start, eP, ← x86] at v0
    rw [T.last, eP, ← x86] at v1
    rw [eP, ← x86] at hom
    have next : (P.tbl.row cal).resumes = .next := by rw [htbl]; rcases hq with rfl | rfl | rfl <;> rfl
    have col : (P.tbl.row cal).collects = true := by
      rcases Ps.split.callAt with ⟨sym, e, hs', -⟩ | ⟨-, e⟩
      · have ec : cal = .rt sym := by
          have h := Ps.split.op
          rw [← Ps.atCall, e] at h
          have fK := (at_call T hfk Ps).2
          rw [fK, eF] at hcal
          have h' : P.prog.opAt g (R.T.st (i + 1 + K)).m.pc = some (.CallRt sym scE.sp) := by
            simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
            exact h
          simp only [MachEv.AbiTable.calleeAt, h', Option.some.injEq] at hcal
          exact hcal.symm
        rw [ec, htbl]
        rcases hs' with rfl | rfl <;> rfl
      · -- a collecting stub has a row
        exact absurd (Sc.sp.symm.trans e) (B.row hc).1
    -- no op before the call writes a slot root of the pending caller
    have inner : ∀ j, j ≤ K → ∀ kt ∈ ks.head?,
        Callee.SameRoots P.arch P.prog kt.call (R.T.st k) (R.T.st (i + 1 + j)) := by
      intro j
      induction j with
      | zero =>
        intro _ kt _
        show Callee.SameRoots P.arch P.prog kt.call (R.T.st k) (R.T.st (i + 1))
        rw [at']
        exact .of_mem rfl
      | succ j ih =>
        intro hj kt hkt
        refine (ih (by omega) kt hkt).trans ?_
        obtain ⟨site, top⟩ := top_of_stack stack kt hkt
        refine r.slots (i + 1 + j) (hin.le (by omega))
          (stays i sb A.ge ⟨_, A.moved⟩ (i + 1 + j) ⟨by omega, A.stub, fun m a b => A.first m a (by omega)⟩
            (hin.le (by omega))) (fun cal hcal => ?_) kt.call site
          ((callers_inside r A hin stays at' j (by omega)).own _ site top)
        exfalso
        obtain ⟨fj, fr, op, hop, hpo⟩ := Ps.quiet j (by omega)
        have fj : (R.T.st (i + 1 + j)).func = g :=
          (fj.trans (congrArg MachEv.State.func T.start)).trans A.func
        have hop' : P.prog.opAt g (R.T.st (i + 1 + j)).m.pc = some op := by
          simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
          exact hop
        rw [fj] at hcal
        simp only [MachEv.AbiTable.calleeAt, hop'] at hcal
        rcases hpo with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp at hcal
    have e0 : EntryCsr P abiReal eC ks (R.T.st (i + 1 + K)) := by
      refine entryCsr_congr (fun _ _ => rfl) S.ret.fc ?_ (inner K (Nat.le_refl K)) ent
      have v0' : MachEv.heapView P.arch P.prog (R.T.st (i + 1 + K)) = MachEv.heapView P.arch P.prog (R.T.st k) := v0
      rw [v0']
      exact viewLe_refl _
    have e1 := entry_row_at S x86 cs (here (i + 1 + K) (by omega) (by omega)) hcal next sat
      (fun r hr => ((hom r hr).1.trans (homes r hr))) (fun h => by rw [col] at h; cases h)
      (fun kt hkt => ⟨(top_of_stack stack kt hkt).1, (callers_inside r A hin stays at' K (by omega)).own _
        (top_of_stack stack kt hkt).1 (top_of_stack stack kt hkt).2⟩) e0
    refine entryCsr_congr (fun r hr => (hom r hr).2) S.ret.fc ?_
      (fun _ _ => .of_mem ((congrArg (fun s => s.m.mem) T.last).symm.trans Ps.postMem)) e1
    rw [v1]
    exact viewLe_refl _

end Entry

end BeamcProofs.RouteB.Checker.GcStubRun
