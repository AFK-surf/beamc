import BeamcProofs.CertCheck.ArmTakenOf
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.RouteB.Checker.BranchHopOf
import BeamcProofs.RouteB.Checker.EmptyMoved

/-!
# At an empty step the walk is at no `Branch` (ON-ARM at an empty step; LV)

`StepHop` asks at every walk step that the path is on the machine's arm (`OnArm`). A step the machine does not make
(`e < EmptySteps.E k`) has no arm to take: the walk's step there is no `Branch` (`noBranch_empty`), so `ArmTaken` asks
nothing of the flags (`armTaken_empty`). A `Branch` is the first step its `Jcc` call pushes (`branch_first`), and

* before the first step of a path from `k` itself, the call has an empty step first (`lead_first`), so it pushes none;
* at a cut point a path arrives at, the walk is in the cut `Label`'s call (`TgtPc`'s `Stop`), at a `Jcc`'s `End Edge`,
  or in its own first call past the first step, where no `Branch` is;
* off the cut points only the next call's empty first step is left (`lead_call`).
-/

namespace BeamcProofs.RouteB.Checker.EmptyArm

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd armRun_tail_gt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked (ArmTaken)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.BranchHopOf (CutLabels jcc_stub)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.NoTrapRun
open BeamcProofs.RouteB.Checker.RunPos (reach_upto)
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

section Producer
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
variable {p0 : mach_verify.segprod.Prod}

/-- **A `Branch` step is one its call pushed itself.** -/
theorem branch_inCall {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a) {cd t e : U32}
    (hk : a.kind = .Branch cd t e) {c : Call mf sigs atoms} (hc : C j = some c) :
    c.pB.steps.val.length ≤ j ∧ ∃ b t' e', c.pA.steps.val[j]? = some b ∧ b.kind = .Branch cd t' e' := by
  obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | @stepped kind ws hr hj same pre =>
    obtain ⟨t', e', hk'⟩ := skel_branch (k := kind) (by
      have := same.1
      rw [hk] at this
      exact this)
    subst hk'
    exact ((one_op_new c.eq).2 _ ws hr).elim
  | @inCall lo b hb same pre =>
    obtain ⟨t', e', hk'⟩ := skel_branch (k := b.kind) (by
      have := same.1
      rw [hk] at this
      exact this)
    exact ⟨lo, b, t', e', hb, hk'⟩

/-- **A `Branch` is the first step its `Jcc` call pushes.** -/
theorem branch_first {c : Call mf sigs atoms} {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l)
    {j : Nat} (lo : c.pB.steps.val.length ≤ j) {b : SymStep} (hb : c.pA.steps.val[j]? = some b) {cd t e : U32}
    (hk : b.kind = .Branch cd t e) : j = c.pB.steps.val.length := by
  have nl : ¬ LeadCall c := fun h => h.no_branch hop lo hb _ _ _ hk
  have hkj : (BeamcProofs.CertCheck.JccSteps.kinds c.pA)[j]? = some (.Branch cd t e) := by
    unfold BeamcProofs.CertCheck.JccSteps.kinds
    rw [List.getElem?_map, hb, Option.map_some, hk]
  have lo' : (BeamcProofs.CertCheck.JccSteps.kinds c.pB).length ≤ j := by
    rw [BeamcProofs.CertCheck.JccSteps.kinds_length]; exact lo
  obtain ⟨o, ho⟩ := jcc_stub c hop (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  cases o with
  | some sb => exact absurd (.inr (.inr (.inr ⟨cond, l, sb, hop, ho⟩))) nl
  | none =>
    rcases BeamcProofs.CertCheck.JccSteps.call_shape c hop with
      ⟨-, -, -, hx⟩ | ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, _, _, _, rfl | rfl⟩ | ⟨_, h2, -⟩⟩
    · obtain ⟨ks, k1, rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩⟩ := hx ho
      · rw [k1, List.getElem?_append_right lo', BeamcProofs.CertCheck.JccSteps.kinds_length] at hkj
        have := (List.getElem?_eq_some_iff.mp hkj).1; simp at this
      · rw [k1, List.getElem?_append_right lo', BeamcProofs.CertCheck.JccSteps.kinds_length] at hkj
        generalize hn : j - c.pB.steps.val.length = n at hkj
        match n with
        | 0 => omega
        | 1 => simp at hkj
        | n + 2 => simp at hkj
      · rw [k1, List.getElem?_append_right lo', BeamcProofs.CertCheck.JccSteps.kinds_length] at hkj
        generalize hn : j - c.pB.steps.val.length = n at hkj
        match n with
        | 0 => omega
        | 1 => simp at hkj
        | n + 2 => simp at hkj
    · rw [k1, List.getElem?_append_right lo', BeamcProofs.CertCheck.JccSteps.kinds_length] at hkj
      generalize hn : j - c.pB.steps.val.length = n at hkj
      match n with
      | 0 => omega
      | 1 => simp at hkj
      | n + 2 => simp at hkj
    · rw [k1, List.getElem?_append_right lo', BeamcProofs.CertCheck.JccSteps.kinds_length] at hkj
      generalize hn : j - c.pB.steps.val.length = n at hkj
      match n with
      | 0 => omega
      | 1 => simp at hkj
      | 2 => simp at hkj
      | n + 3 => simp at hkj
    · rw [ho] at h2
      cases Result.ok_injective h2

end Producer

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- **Only a path's first step is at its start.** -/
theorem trav_zero {R : WRun P mabi} {k0 i : Nat} {x : Nat × Nat} (h : R.ATrav k0 i x) (h0 : i = 0) : x.1 = k0 := by
  cases h with
  | start h1 _ _ => exact h1
  | hop _ _ _ _ => omega
  | call _ _ _ => omega

/-- **The steps after a path's first are not step 0.** -/
theorem trace_pos {X : CutCtx World} {pi ci : Usize} {tr : List (Nat × Nat)} (ht : PathTrace X pi ci tr)
    (sf : ∀ hs : ci.val < X.segs.val.length, SegFwd X.segs.val[ci.val]) {i n ch : Nat} (hi : 0 < i)
    (h : tr[i]? = some (n, ch)) : 0 < n := by
  obtain ⟨_, hs, r⟩ := ht
  cases tr with
  | nil => simp at h
  | cons q t =>
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [List.getElem?_cons_succ] at h
    exact armRun_tail_gt (sf hs) r _ (List.mem_of_getElem? h)

/-- **The next call has an empty step first where the run comes to one** (`Leads`): the walk's current call, reached
over absorbed ops, is that call; it is no `Label`, or `k` is no cut point. -/
theorem lead_call (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {st : Nat → MachEv.State World} {len : Option Nat}
    (abs : ∀ g, g < P.nfun → ∀ i, InLen len (i + 1) → ¬ B P st (i + 1) → AbsorbedAt P st g i)
    (hnd : ∀ i, InLen len (i + 1) → AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen len (i + 8) → HandlerJump P (st (i + 8))) ∧
      ∀ m, InLen len m → i < m → m ≤ i + 8 → ¬ LeadOp P (st m))
    (htr : ∀ i, InLen len (i + 1) → WalkReach.TrampolineJump P (st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (st i0) ∧ (st (i0 + 1)).m.regs P.arch.retReg = 0)
    {g k : Nat} (hg : g < P.nfun) (hf : (st k).func = g) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    (I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci)) {j0 : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j0 = some c)
    (nl : (∀ l, c.op ≠ .Label l) ∨ ¬ Cut P st k) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((st k).m.pc, d) c.entry)
    (hl : Leads P st len k) : LeadCall c := by
  have F := fn g hg
  obtain ⟨-, j, hkj, hin, no, hst, hw, hop⟩ := hl
  rcases RunPos.reach_upto (k0 := k) F.code (fun i h1 h2 => abs g hg i (hin.le h2) (no (i + 1) (by omega) h2)) ha k
    (Nat.le_refl k) hkj hf rfl with
    ⟨hfn, ca, q, hpc, hr, np, ok'⟩ | ⟨i, hki, hij, ⟨hfi, hpi⟩ | ⟨hlt, hu⟩⟩
  · exact ((leadCall_of hfn hop rfl hpc ok').not_goto hr np).elim
  · rcases Nat.lt_or_ge i j with hlt | hge
    · exfalso
      have nl' : ∀ l, c.op ≠ .Label l := by
        rcases nl with nl | ncut
        · exact nl
        intro l hl
        by_cases hin' : InStub P st i
        · exact hst (stub_stays hin' hki hij no)
        have hci : Cut P st i := by
          obtain ⟨e, he, hpe⟩ := F.cutLabel ci hs _ c l hc hl
          refine ⟨?_, hin'⟩
          unfold AtCut
          rw [hfi]
          exact ⟨hg, e, he, hpi.trans hpe⟩
        rcases Nat.eq_or_lt_of_le hki with rfl | h
        · exact ncut hci
        · exact no i h hij (.inl hci)
      have hprod : Produced P (st i) := by
        unfold Produced
        rw [hfi]
        exact ⟨hg, ci, hs, _, c, I.lt hc, hc, hpi.symm, nl'⟩
      by_cases h1 : InStub P st (i + 1)
      · exact hst (stub_stays h1 (by omega) hlt no)
      · by_cases h2 : InWindow P st (i + 1)
        · exact hw (window_stays h2 (by omega) hlt no)
        · by_cases h3 : AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0
          · exfalso
            obtain ⟨hj8, hnl⟩ := hnd i (hin.le (by omega)) h3.1 h3.2
            rcases Nat.lt_or_ge (i + 8) j with hgt | hle
            · exact no (i + 9) (by omega) (by omega) (b_of_handler (hj8 (hin.le (by omega))))
            · exact hnl j hin (by omega) hle hop
          · by_cases h4 : HandlerJump P (st (i + 1))
            · exfalso
              rcases Nat.lt_or_ge (i + 1) j with hlt1 | hge1
              · exact no (i + 2) (by omega) (by omega) (b_of_handler h4)
              · obtain rfl : j = i + 1 := by omega
                obtain ⟨q, -, l'', hpq, -, -, hsh, hop', -⟩ := h4
                rcases hop with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨sb, cd, l', h, hst'⟩
                · rw [hop'] at h; cases h
                · rw [hop'] at h; cases h
                · rw [hop'] at h; cases h
                · obtain ⟨-, -, -, h1l, -, -, -, -, -, -, -, hj2', -, hnoStub⟩ :=
                    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hsh
                  have heq : cd = .Eq ∧ l' = h1l := by
                    have := Option.some.inj (h.symm.trans (by
                      have hcode : P.prog.opAt (st (i + 1)).func (q.val + 6) = some (.Jcc .Eq h1l) := by
                        have : P.prog.funcs[(st (i + 1)).func]? = some (P.W (st (i + 1)).func).mf.ops.val := by
                          cases hf' : P.prog.funcs[(st (i + 1)).func]? with
                          | some ops =>
                            exact congrArg some (hops _ _ hf')
                          | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop'
                        simp [MachEv.Prog.opAt, this, hj2']
                      change P.prog.opAt (st (i + 1)).func (st (i + 1)).m.pc = _
                      rw [hpq]; exact hcode))
                    cases this; exact ⟨rfl, rfl⟩
                  rw [heq.2, hnoStub] at hst'
                  cases Result.ok_injective hst'
            · by_cases h4 : InHandler P st (i + 1)
              · obtain ⟨i0, h1', h2', hr, hz⟩ := h4
                obtain ⟨hj8, hnl⟩ := hnd i0 (hin.le (by omega)) hr hz
                rcases Nat.lt_or_ge (i0 + 8) j with hgt | hle
                · exact no (i0 + 9) (by omega) (by omega) (b_of_handler (hj8 (hin.le (by omega))))
                · exact hnl j hin (by omega) hle hop
              · exact no (i + 1) (by omega) hlt (b_of_produced hprod h1 h2 h3 h4)
    · obtain rfl : i = j := by omega
      exact leadCall_of F.code hop hfi hpi (I.ok _ _ hc)
  · rcases hu with hu | hh | ht
    · exact (no (i + 1) (by omega) hlt (b_of_unwind hu)).elim
    · exact (no (i + 1) (by omega) hlt (b_of_handler hh)).elim
    · obtain ⟨i0, rfl, hres, z⟩ := htr i (hin.le (by omega)) ht
      obtain ⟨hj8, hnl⟩ := hnd i0 (hin.le (by omega)) hres z
      rcases Nat.lt_or_ge (i0 + 8) j with hgt | hle
      · exact (no (i0 + 9) (by omega) (by omega) (b_of_handler (hj8 (hin.le (by omega))))).elim
      · exact (hnl j hin (by omega) hle hop).elim

/-- **At an empty step the walk is at no `Branch`.** -/
theorem noBranch_empty (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) →
      ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {k e g : Nat} (he : e < R.E k) (CL : CutLabels P g) (no : (P.W g).arF.overflow = false) {pin : EntryPin}
    {ci : Usize} (sf : ∀ hs : ci.val < (P.X g).segs.val.length, SegFwd (P.X g).segs.val[ci.val])
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : OnWalk R g pin ci y (k, e))
    (hs : ci.val < (P.X g).segs.val.length) {a : SymStep}
    (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) :
    ∀ cd t el, a.kind ≠ .Branch cd t el := by
  intro cd t el hk
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, ⟨trav, hp, -⟩, -, ht, -, hT, hr, -, hb⟩ := h
  have F := fn g hg
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨hf, _, c, d, -, I, hc, arm, -⟩ := hpcT
  have hfg := hf.trans F.func
  have small := I.cap
  have hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1 := by
    intro x hx
    rw [hC] at hx
    rw [hB, hE]
    exact cutB x hx
  have hC' : ∀ x, R.Cut x → x.2 = arr P R.T.st x.1 := fun x hx => by rw [hC] at hx; exact hx.2
  -- the step is the first its `Jcc` call pushed
  obtain ⟨c1, cond, l, _, _, hc1, hop, -⟩ := step_branch I no ha hk
  rw [hc] at hc1
  cases hc1
  obtain ⟨lo, b, t', e', hb', hkb⟩ := branch_inCall I ha hk hc
  have hj := branch_first hop lo hb' hkb
  have nl : ∀ l, c.op ≠ .Label l := fun l' h' => by rw [hop] at h'; cases h'
  have nlead : ¬ LeadCall c := fun h => h.no_branch hop lo hb' _ _ _ hkb
  have hstep : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
    rcases step_of_trace hT ht hr with h | h
    · exact h
    · have := I.lt hc
      omega
  obtain ⟨ch, hstep⟩ := hstep
  have leads : ∀ {n}, n < lead P R.T.st R.T.len k → Leads P R.T.st R.T.len k ∧ n = 0 := by
    intro n hn
    unfold lead at hn
    split at hn
    · exact ⟨by assumption, by omega⟩
    · omega
  have he' : e < arr P R.T.st k + lead P R.T.st R.T.len k := by
    rw [hE] at he
    exact he
  obtain ⟨-, _, -, ⟨h1, -⟩ | ⟨hlt, -, hno⟩⟩ := trav.shape hCB
  · -- the path starts here: its first call has an empty step first
    obtain rfl : k = k0 := h1
    have hi : arr P R.T.st k + i = e := trav_start hCB hC' trav rfl
    obtain ⟨hl, rfl⟩ := leads (n := i) (by omega)
    obtain ⟨c0, h0, lc⟩ := lead_first fn hops abs hnd htr hg hfg hs I hp hl
    obtain ⟨_, h2⟩ := trace_zero ht
    rw [hstep] at h2
    have hz : y.2.2.1.step.val = 0 := congrArg Prod.fst (Option.some.inj h2)
    rw [hz, h0] at hc
    cases hc
    exact nlead lc
  · have hi : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · have : k = k0 := trav_zero trav h
        have hlt' : k0 < k := hlt
        omega
      · exact h
    have hpos := trace_pos ht sf hi hstep
    rcases arm with ⟨hab, -, hst⟩ | tl | ed
    · by_cases hcut : Cut P R.T.st k
      · -- a path that arrives at a cut `Label` is in its call
        have hat := hcut.1
        unfold AtCut at hat
        rw [hfg] at hat
        obtain ⟨-, x, hx, hpx⟩ := hat
        obtain ⟨g1, g2⟩ := CL x hx
        rw [← hpx] at g1 g2
        rcases hst with ⟨land, stop⟩ | ⟨h0, -⟩
        · obtain ⟨l', hl'⟩ : ∃ l', (P.W g).mf.ops.val[(R.T.st k).m.pc]? = some (.Label l') := by
            by_cases hz : (R.T.st k).m.pc = 0
            · exact land hz
            · exact g1 hz
          have hpc : c.pos.val = (R.T.st k).m.pc := congrArg Prod.fst (stop l' hl' (g2 l' hl'))
          have hat := c.atOp
          rw [hpc, hl'] at hat
          exact nl l' (Option.some.inj hat).symm
        · -- in its own first call it is past the first step
          obtain ⟨c2, h2, o, -⟩ := I.get 0 _ (List.getElem?_eq_getElem (I.lt h0))
          rw [h0] at h2
          cases h2
          have hlen := (List.getElem?_eq_some_iff.mp hb').1
          cases o with
          | stepped _ hj' _ _ => omega
          | inCall lo' _ _ _ => omega
      · rw [arr_off hcut, Nat.zero_add] at he'
        exact nlead (lead_call fn hops abs hnd htr hg hfg hs I hc (.inl nl) hab (leads he').1)
    · obtain ⟨⟨-, h2, -⟩, -⟩ := tl
      rw [hop] at h2
      rcases h2 with ⟨_, _, -, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases ed.1 with ⟨-, -, b2, h2, hk2⟩ | ⟨-, -, -, b2, -, h2, hk2, -⟩ <;>
        (rw [hb'] at h2; cases h2; rw [hkb] at hk2; cases hk2)

/-- **`ArmTaken` at an empty step** (`StepHop`'s `OnArm` there). `pre`: the walk's arena extends the producer's. -/
theorem armTaken_empty (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) →
      ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {k e g : Nat} (he : e < R.E k) (CL : CutLabels P g) (no : (P.W g).arF.overflow = false) {pin : EntryPin}
    {ci : Usize} (sf : ∀ hs : ci.val < (P.X g).segs.val.length, SegFwd (P.X g).segs.val[ci.val])
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : OnWalk R g pin ci y (k, e))
    (hs : ci.val < (P.X g).segs.val.length) (pre : (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (entryCsr : Nat → BitVec 64) (choices : Slice U32) :
    ArmTaken (P.X g) entryCsr pin (R.T.st k) (P.X g).segs.val[ci.val] choices y := by
  have I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci) := by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hb⟩ := h
    have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
      obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
      exact h
    obtain ⟨-, _, _, _, -, I, -⟩ := hpcT
    exact I
  exact BeamcProofs.CertCheck.CutChecked.armTaken_of I no pre fun stp cd th el _ _ _ _ hstp hk _ _ _ =>
    absurd hk (noBranch_empty fn hops hB hC hE abs hnd htr he CL no sf h hs hstp cd th el)

end BeamcProofs.RouteB.Checker.EmptyArm
