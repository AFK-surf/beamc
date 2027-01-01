import BeamcProofs.RouteB.Checker.BranchPremOf
import BeamcProofs.RouteB.Checker.EmptyArrive

/-!
# The empty steps, as `StepHop` and `StepW` ask of them (EMPTY-STEPS; LV)

At a step of a path that goes on, `StepHop` and `StepW` ask that the path is on the machine's arm (`OnArm`), that the
position after it is no cut point, and `EmptyPos` there. `step_empty` gives the three at a step the machine does not
make, `step_macro` the last two at a macro step on the machine's arm, `plain_next` both as one step of the run; where
a callee returned they are `EmptyArrive.notCut_ret` and `emptyPos_barrier`.

Named premises of `step_macro`: `nst` (T6: the boundary after it is inside no cold stub), `fn'` and `fr` (the step stays
in the function's frame: no `call` step), `np` (UNW-BOUNDARY), `win` (MACRO-FACTS) and `tail` (`TailCut.tail_notCut`,
over `AbsorbedOf.tail_of`).
`pre`, of both: the walk's arena extends the producer's (ON-ARM).
-/

namespace BeamcProofs.RouteB.Checker.EmptyWire

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.EmptyArrive
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

theorem push_same {π : Nat → Nat} {i b : Nat} : ∀ j < i, push π i b j = π j := fun j hj => by
  unfold push
  rw [if_neg (by omega)]

section Walk
variable {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {tr : List (Nat × Nat)} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}

/-- The checker's arena facts at every running state of an accepted path. -/
theorem facts_at (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) (hi : i < tr.length)
    (hT : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) : Facts y.1 ∧ ValUniq y.1 := by
  obtain ⟨y1, q1, l1, t1, r1, fa, vu⟩ := tgtAt_facts hA ht i hi
  obtain ⟨hpc, hs, -⟩ := id ht
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hs hT t1
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w w' hr r1
  exact ⟨fa, vu⟩

/-- The register read leaves of the arena at every running state of an accepted path are role registers. -/
theorem leaves_at (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) (hi : i < tr.length)
    (hT : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) : BeamcProofs.CertCheck.RegsIn.LeavesIn
      (fun r => ∃ q ∈ (alloc.vec.Vec.deref X.abi.reg_roles).val, q.val = r) y.1 := by
  obtain ⟨y1, q1, l1, t1, r1, -, -, l, -⟩ := tgtAt_factsL hA ht i hi
  obtain ⟨hpc, hs, -⟩ := id ht
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hs hT t1
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w w' hr r1
  exact l

/-- **At a `Branch` the walk reads the path's choice** of its trace. -/
theorem branch_choice (ht : PathTrace X pi ci tr) (hT : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (hn : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val) {n ch : Nat} (hi : tr[i]? = some (n, ch)) :
    n = y.2.2.1.step.val ∧ ∀ a cd t e, X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a →
      a.kind = .Branch cd t e → ∃ v : U32,
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms).val[y.2.2.1.choice.val]? = some v ∧ v.val = ch := by
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, trm, al, -, -, -, -, -, -, w⟩ := hT
  obtain ⟨_, _, r⟩ := ht
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  rcases (BeamcProofs.CertCheck.CutEndLabel.runInv_walk w rfl c0).1 hr with h | h
  swap
  · exact absurd (by rw [h]; simp only [ssa_sym.sym.NONE, opt_verify.seg.NONE]) hn
  unfold CurRun at h
  have hd : (tr.drop i)[0]? = some (n, ch) := by rw [List.getElem?_drop, Nat.add_zero]; exact hi
  obtain ⟨ch1, h1⟩ := EmptyMoved.armRun_head h
  rw [hd] at h1
  have hn1 : n = y.2.2.1.step.val := congrArg Prod.fst (Option.some.inj h1)
  refine ⟨hn1, fun a cd t e ha hk => ?_⟩
  generalize ht' : tr.drop i = tr' at h hd
  generalize hc' : (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms).val.drop y.2.2.1.choice.val = arms at h
  cases h with
  | stop hs' hk' | fail hs' hk' _ | pass hs' hk' _ _ | float hs' hk' _ _ =>
    rw [ha] at hs'
    cases hs'
    rw [hk] at hk'
    cases hk'
  | plain hs' hk' _ =>
    rw [ha] at hs'
    cases hs'
    rw [hk] at hk'
    exact hk'.elim
  | @branch _ _ _ _ _ v rest _ hs' hk' _ _ =>
    have h2 := congrArg (·[0]?) hc'
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h2
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hd
    exact ⟨v, h2, hd.2⟩

end Walk

variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {π : Nat → Nat} {i : Nat} {p : CPath}
  {σs : FullMachine.State World} {g : Nat}

/-- **`OnArm` read at the machine's flags**: at a `Branch` the path's choice is the `Jcc`'s condition. -/
theorem arm_of_onArm {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σt : MachEv.State World}
    (T : TableOf P g) (no : (P.W g).arF.overflow = false)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (oa : OnArm (P.X g) eC pin c π i p σt)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val) :
    ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hs : ci.val < (P.X g).segs.val.length) n ch a (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) cd t e cond l b,
        tr[i]? = some (n, ch) → (P.X g).segs.val[ci.val].steps.val[n]? = some a → (P.W g).C ci n = some cl →
          a.kind = .Branch cd t e → cl.op = .Jcc cond l → σt.m.condition cond = some b → b = decide (ch = 0) := by
  intro pi ci ar0 w0 tr hr hs n ch a cl cd t e cond l b hi ha hc hk hop hcd
  have hr' := hr
  obtain ⟨hcc, hA, ht, hl, hch⟩ := hr'
  obtain ⟨y, psT, lits, hT, hy, fa, vu⟩ := tgtAt_facts hA ht i (by omega)
  have hb := hI pi ci ar0 w0 tr hcc hA ht (by omega)
    (fun j hj => (hch j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy
  have hpc : pi.val < (P.X g).cert.cut.paths.val.length := ht.1
  have hn : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val := by
    have hpcT : TgtPc (P.X g) (P.W g) pin ci σt y := by
      obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
      exact h
    obtain ⟨-, _, c1, _, -, I, hc1, -⟩ := hpcT
    have := I.lt hc1
    have := I.cap
    omega
  obtain ⟨rfl, hv⟩ := branch_choice ht hT hy hpc hs hn hi
  obtain ⟨v, hv', rfl⟩ := hv a cd t e ha hk
  exact choice_of_armTaken T no hs (pre pi ci ar0 w0 y psT lits hA hT) hb
    (oa pi ci ar0 w0 tr hr hpc hs y psT lits hT hy) ha hk hc hop hv' hcd

/-- **At an empty step**: every path is on the machine's arm, and one that goes on is at no cut point, where `EmptyPos`
holds. -/
theorem step_empty (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 2) → HandlerJump P (R.T.st (i + 2))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 2 → ¬ LeadOp P (R.T.st m))
    {k e k0 : Nat} (hg : g < P.nfun) (CL : CutLabels P g) (no : (P.W g).arF.overflow = false)
    (stubB : AtCut P (R.T.st k) → ¬ InStub P R.T.st k)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (trav : R.Trav g c k0 i (k, e)) (he : e < R.E k)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k)) (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i (k, e))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val) :
    OnArm (P.X g) eC pin c π i p (R.T.st k) ∧
      ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ¬ R.Cut (k, e + 1) ∧ EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) (k, e + 1) := by
  refine ⟨?_, fun pi ci ar0 w0 tr hr => ?_⟩
  · intro pi ci ar0 w0 tr hr hpc hs y psT lits hT hy
    obtain ⟨hcc, hA, ht, hl, hch⟩ := hr
    obtain ⟨fa, vu⟩ := facts_at hA ht (by omega) hT hy
    have hb := hI pi ci ar0 w0 tr hcc hA ht (by omega)
      (fun j hj => (hch j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy
    subst hcc
    exact EmptyArm.armTaken_empty fn hB hC hE abs hnd he CL no (fun h => sf ci h)
      ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, trav, hA, ht, by omega, hT, hy, fa, hb⟩ hs
      (pre pi ci ar0 w0 y psT lits hA hT) eC _
  · by_cases hcl : ∃ n ch cl, tr[i]? = some (n, ch) ∧ (P.W g).C ci n = some cl ∧ HandlerClobStep (P.W g) cl n
    · obtain ⟨n, ch, cl, hstep, hc, hCl⟩ := hcl
      obtain ⟨hcc, hA, ht, hlt, hch⟩ := hr
      have hp : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
        ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (push_same j hj)⟩
      have he0 : e = 0 := by
        by_contra h
        exact (ep pi ci ar0 w0 tr hp n ch cl hstep hc).2 h (trav.2.1 e (Nat.le_refl e)) |>.2.2 hCl
      have hcut2 : R.Cut (k, e + 2) := by
        rcases (ep pi ci ar0 w0 tr hp n ch cl hstep hc).1 (.inl he0) with h | h | ⟨hE, -⟩ | ⟨-, h2⟩ | h
        · have h0 := h
          subst h0
          obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head ht.2.2
          have hstep0 := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
          obtain ⟨-, -, hj, -⟩ := hCl; omega
        · obtain ⟨-, -, hj, -⟩ := hCl; omega
        · obtain ⟨-, -, b, hb, hkb⟩ := hE
          obtain ⟨-, -, -, b', _, hb', hkb', -⟩ := hCl
          rw [hb] at hb'; cases hb'; rw [hkb] at hkb'; cases hkb'
        · exact h2
        · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hCl
          exact (h.2.1.ne_jcc cond l hop).elim
      have hnc1 : ¬ R.Cut (k, e + 1) := fun h1 => by
        rw [hC] at h1 hcut2
        have := h1.2.symm.trans hcut2.2
        omega
      refine ⟨hnc1, ?_⟩
      intro pi' ci' ar0' w0' tr' hr' n' ch' cl' h' hc'
      exact ⟨fun h => by rcases h with h | h; exact absurd h (Nat.succ_ne_zero e); exact absurd h hnc1,
        fun _ _ => ⟨fun h => by omega, fun _ => hcut2, fun _ => by omega⟩⟩
    · have hnha : ¬ HandlerClobArr P R.T.st k := by
        intro hh; exact False.elim (by exact ‹_›)
      have hncl : ∀ n ch cl, tr[i]? = some (n, ch) → (P.W g).C ci n = some cl → ¬ HandlerClobStep (P.W g) cl n :=
        fun n ch cl h1 h2 h3 => hcl ⟨n, ch, cl, h1, h2, h3⟩
      exact ⟨(EmptySel.empty_next fn hB hC hE abs hnd hg CL stubB sf trav he hI ep push_same hr hnha hncl).1,
        EmptySel.emptyPos_empty fn hB hC hE abs hnd hg CL stubB sf trav he hI ep push_same hnha (fun _ _ _ _ _ _ n ch cl h1 h2 h3 => hcl ⟨n, ch, cl, h1, h2, h3⟩)⟩

/-- **Back from a cold stub**: at a `Jcc` whose label is a cold stub's the macro step goes on to the label the stub jumps
back to, when its end is inside no cold stub (`nst`, T6). Also the `AtBack` half of `EventTgt.tgtPc_event`'s `stub`. -/
theorem atBack_of {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (F : FnFacts P g) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k) (nst : ¬ InStub P τ.st k')
    {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {cond : beamc_core.mach.Cond} {l : U32} {sb : mach_verify.segprod.Stub}
    (hpc : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    (nE : ∀ d, ¬ EdgeAt (P.W g) cl (τ.st k) d y) (hop : cl.op = .Jcc cond l)
    (hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb)) :
    AtBack P (τ.st k') sb ∧ StubBack P τ.st k' ∧ ¬ HandlerClobArr P τ.st k' := by
  obtain ⟨hf, hs, c1, d, -, I, hc1, pos, -⟩ := hpc
  rw [hc] at hc1
  cases hc1
  have hf0 := hf.trans F.func
  have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) cl.entry := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact h
    · obtain ⟨⟨-, h, -⟩, -⟩ := h
      exact (h.ne_jcc _ _ hop).elim
    · exact (nE d h).elim
  obtain ⟨j, hkj, hjk, hsj⟩ := reach_op h0 hz thunk T CL hlt hin R (fun h => notB_of_passed R hlt h hB) hf0
    (fun l h => by rw [hop] at h; cases h) ha0
  have hfj : (τ.st j).func = g := by rw [hsj]; exact hf0
  have hopj : opOf P (τ.st j) = some cl.op :=
    call_opAt cl (by rw [hfj]; exact T.code) (by rw [hsj]; rfl)
  have hat : AtStub P (τ.st j) sb := ⟨cond, l, by rw [hopj, hop], by rw [hfj]; exact hst⟩
  classical
  have hno : ∀ m, j < m → m < k' → ¬ AtBack P (τ.st m) sb := fun m h1 h2 hm => by
    have ex : ∃ m, j < m ∧ AtBack P (τ.st m) sb := ⟨m, h1, hm⟩
    have hsp := Nat.find_spec ex
    have hle : Nat.find ex ≤ m := Nat.find_min' ex ⟨h1, hm⟩
    exact nB _ (by omega) (by omega) (.inr (.inl ⟨j, sb, hsp.1, hat, hsp.2, fun m' a b h' => Nat.find_min ex b ⟨a, h'⟩⟩))
  have hback : AtBack P (τ.st k') sb := by
    by_contra hb
    exact nst ⟨j, sb, hjk, hat, hno⟩
  have hnh : ¬ HandlerClobArr P τ.st k' := by
    rintro ⟨i', h', ⟨⟨cond', l', hop'⟩, h5, q, hq, hres⟩, hpr', -⟩
    obtain rfl : i' = k' - 1 := by omega
    -- At k' - 1, either k' - 1 = j (a stub Jcc, never a handler_jcc) or inside the stub
    by_cases hj : k' - 1 = j
    · subst hj
      rw [hopj, hop] at hop'; cases hop'
      obtain ⟨_, -, -⟩ := hat
      have hst' := (BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (I.ok _ _ hc).pb.2 l).symm.trans hst
      -- A handler_jcc has stub_at = ok none
      obtain ⟨o1, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec (by rw [← hfj]; exact hres)
      exact absurd hst' (by rw [hst']; simp)
    · have hstIn : InStub P τ.st (k' - 1) := ⟨j, sb, by omega, hat, fun m h1 h2 => hno m h1 (by omega)⟩
      exact absurd hpr' (fun hpr'' => by
        obtain ⟨_, ci', hs', _, c', _, hc', hpc', -⟩ := hpr''
        have hno' := hno (k' - 1) (by omega) (by omega)
        exact absurd (by rw [← hno']; exact rfl) (by simp))
  exact ⟨hback, ⟨j, sb, hjk, hat, hback, hno⟩, hnh⟩

/-- **At a macro step** on the machine's arm that stays in the function's frame, a path that goes on is at no cut
point, and `EmptyPos` holds there. -/
theorem step_macro {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (hP : BeamcProofs.RouteB.Checker.MacroWindow.ProducerOf P)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) (CL : CutLabels P g)
    (no : (P.W g).arF.overflow = false) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k')
    (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (τ.st k))
    (ep : EmptyPos (P.X g) (P.W g) (CutAt P τ.st) c π i (k, E P τ.st τ.len k))
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (oa : OnArm (P.X g) eC pin c π i p (τ.st k))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (nst : ¬ InStub P τ.st k') (fn' : (τ.st k').func = g) (fr : (τ.st k').frames.length ≤ (τ.st k).frames.length)
    (np : ¬ InProp P τ.st k') (win : ¬ InWindow P τ.st k')
    (tail : ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) d y, TailAt (P.W g) cl (τ.st k) d y →
      CallOk (P.W g).p0 cl → (P.W g).C ci y.2.2.1.step.val = some cl →
        y.2.2.1.step.val = cl.pB.steps.val.length + 1 → ¬ AtCut P (τ.st k'))
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr) :
    ¬ CutAt P τ.st (k', 0) ∧
      EmptyPos (P.X g) (P.W g) (CutAt P τ.st) c (push π i (p.choice i)) (i + 1) (k', 0) := by
  refine ⟨notCut_macro h0 hz thunk hg F T CL hlt hin hB nB R hP hI ep push_same hr fr np win tail,
    emptyPos_macro h0 hz thunk hg F T CL hlt hin hB nB R hI ep push_same sf np (fun _ => nst)
      (arm_of_onArm T no hI oa pre) ?_⟩
  -- the run is back from the cold stub at the next boundary
  intro ci n cl cond l sb y hpc hn hc hne nE hop hst
  subst hn
  obtain ⟨h1, h2, h3⟩ := atBack_of h0 hz thunk F T CL hlt hin hB nB R nst hpc hc nE hop hst
  exact ⟨h1, h2, h3, fn'⟩

/-! ## One step of the run -/

/-- The run of `R` as a trajectory from its first state. -/
def trajOf (R : WRun P mabi) : Traj (edgeW P mabi) (R.T.st 0) where
  st := R.T.st
  ev := R.T.ev
  len := R.T.len
  start := rfl
  step := fun k h => R.T.step k h

/-- A macro step's first op is within the run. -/
theorem hop_succ {R : WRun P mabi} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (he : k.2 = R.E k.1) : InLen R.T.len (k.1 + 1) := by
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, -, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  · exact fun n hn => hlen k.1 hlt n hn

/-- **A listed path that goes on past step `i`** is an accepted run with its choices. -/
theorem runAt_of (F : FnFacts P g) (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) :
    ∃ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr := by
  obtain ⟨xp, c', hxp, hsg, tr, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = tr.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt tr j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  obtain ⟨hc, -, hch⟩ := hx
  refine ⟨pi, ci, ar0, w0, tr, cst.symm.trans hc, hA, ⟨hxp, hsg, harm⟩, by omega, fun j hj => ?_⟩
  rw [← chp]
  unfold push
  split
  · next h => rw [h]
  · exact hch j (by omega)

/-- **The next position of a step that stays in the frame**, empty or macro: what `StepW` (at a `plain` step) and
`StepHop` ask of a path `p` on the machine's arm that goes on. `mac`: the premises of `step_macro`, at a macro step
only; `arm`: `OnArm` there (at an empty step it holds of every path, `step_empty`). -/
theorem plain_next (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi} (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (hP : BeamcProofs.RouteB.Checker.MacroWindow.ProducerOf P)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 2) → HandlerJump P (R.T.st (i + 2))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 2 → ¬ LeadOp P (R.T.st m))
    (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) (no : (P.W g).arF.overflow = false)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} {k0 : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1)
    (trav : R.Trav g c k0 i k) (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (hop : R.T.hop R.B R.E k ev k') (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (arm : k.2 = R.E k.1 → OnArm (P.X g) eC pin c π i p (R.T.st k.1))
    (mac : k.2 = R.E k.1 → BranchRun P R.T.st k.1 ∧ ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧
      (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ Raising P R.T.st k'.1 ∧
      ¬ InWindow P R.T.st k'.1 ∧
      ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) d y, TailAt (P.W g) cl (R.T.st k.1) d y →
        CallOk (P.W g).p0 cl → (P.W g).C ci y.2.2.1.step.val = some cl →
          y.2.2.1.step.val = cl.pB.steps.val.length + 1 → ¬ AtCut P (R.T.st k'.1)) :
    OnArm (P.X g) eC pin c π i p (R.T.st k.1) ∧
      (i + 1 < p.shape.len →
        (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
          EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k') := by
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨he, hk, -, -⟩ | ⟨he, h2, hlt, hB, nB, hlen, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    obtain ⟨oa, nx⟩ := step_empty (p := p) fn hRB hC hE abs hnd hg CL no stubB sf trav he hI ep pre
    refine ⟨oa, fun hl => ?_⟩
    obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := runAt_of (fn g hg) hp hx hl
    obtain ⟨a, b⟩ := nx pi ci ar0 w0 tr hr
    exact ⟨⟨a, rfl, trav.2.2⟩, b⟩
  · obtain rfl : e' = 0 := h2
    refine ⟨arm he, fun hl => ?_⟩
    obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := runAt_of (fn g hg) hp hx hl
    obtain ⟨run, nst, fn', fr, np, win, tail⟩ := mac he
    have hin : InLen R.T.len k' := fun n h => by
      have h1 : k < k' := hlt
      have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
      omega
    have ep' : EmptyPos (P.X g) (P.W g) (CutAt P R.T.st) c π i (k, E P R.T.st R.T.len k) := by
      have h1 : e = E P R.T.st R.T.len k := by rw [← hE]; exact he
      rw [← hC, ← h1]
      exact ep
    rw [hRB] at hB nB
    obtain ⟨a, b⟩ := step_macro (τ := trajOf R) h0 hz hP thunk hg (fn g hg) T CL no hlt hin hB nB run hI ep' sf
      (arm he) pre nst fn' (Nat.le_of_eq fr) (not_inProp_of np) win ncl tail hr
    rw [hC]
    exact ⟨⟨a, fr, by rw [hU]; exact np⟩, b⟩

end BeamcProofs.RouteB.Checker.EmptyWire
