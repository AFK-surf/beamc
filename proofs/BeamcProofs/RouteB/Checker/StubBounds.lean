import BeamcProofs.RouteB.Checker.ResolverTgt
import BeamcProofs.RouteB.Checker.WalkPos

/-!
# Cold stubs and the walk boundaries (T6; LV)

* `falls_of_pos`: at a `Jcc` to a cold stub that the run comes to outside the cold stubs, the branch not taken goes on
  at the label the stub jumps back to (`SegprodGcStub.GoesOnAt`): G7's `MacroStub.FallsAt`, from the position of the run
  (`RunPos.Pos`). The producer called `jcc` at the op, on the walk or among the ops it absorbs, and did not refuse it
  (`falls_to`). The `Jcc Eq` of a resolver's call and of a propagation code go to a propagation block, which is no stub
  (`SegprodTrace.noStub_of_prop`, `noStub_of_code`).
* `noStub_boundary`: no walk boundary outside propagation code is inside a cold stub (`EmptyWire.step_macro`'s `nst`,
  `BranchRun.stub`, `stubB` of EMPTY-STEPS), from the ops of the stubs (`ops`: G7's `MacroStub.inside_op` and
  `branch_outside`, T6b).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.StubBounds

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt falls_to_true stub_at_spec ScanStep)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutUnwind (RunCode IsWin)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.ResolverTgt (resolver_prop tail_prop)
open BeamcProofs.RouteB.Checker.RunPos
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The producer -/

/-- **A branch to a cold stub the producer does not refuse** goes on, not taken, where the stub jumps back to. -/
theorem jcc_falls {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {on_path : alloc.vec.Vec U32} {first prev : U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {stub : mach_verify.segprod.Stub} {r p' ar' first' prev' sub'}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label on_path first prev sub =
      ok (r, p', ar', first', prev', sub')) (ne : ∀ e, r = .Err e → e = 0#u16) :
    GoesOnAt mf.ops.val pos.val stub.back := by
  have n1 : ∀ {x : Result _}, x = ok (core.result.Result.Err mach_verify.segprod.ERR_GC_ROOTS, p, ar, first, prev, sub) →
      x = ok (r, p', ar', first', prev', sub') → False := by
    intro x h1 h2
    have e := congrArg Prod.fst (Result.ok_injective (h1.symm.trans h2))
    have e1 := congrArg UScalar.val (ne _ e.symm)
    simp [mach_verify.segprod.ERR_GC_ROOTS] at e1
  have n2 : ∀ {x : Result _},
      x = ok (core.result.Result.Err mach_verify.segprod.ERR_MISSING_LABEL, p, ar, first, prev, sub) →
      x = ok (r, p', ar', first', prev', sub') → False := by
    intro x h1 h2
    have e := congrArg Prod.fst (Result.ok_injective (h1.symm.trans h2))
    have e1 := congrArg UScalar.val (ne _ e.symm)
    simp [mach_verify.segprod.ERR_MISSING_LABEL] at e1
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  by_cases hc : stub.collects = true
  · rw [if_pos hc] at h
    by_cases hn : stub.sp = opt_verify.seg.NONE
    · rw [if_pos hn] at h
      exact (n1 rfl h).elim
    · rw [if_neg hn] at h
      obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      split at h
      · exact (n1 rfl h).elim
      · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b with
        | false => exact (n1 rfl h).elim
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b1 with
          | false =>
            exact (n2 rfl h).elim
          | true => exact falls_to_true hb1
  · rw [if_neg hc] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => exact (n1 rfl h).elim
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1 with
      | false =>
        exact (n2 rfl h).elim
      | true => exact falls_to_true hb1

/-- `jcc_falls` of a producer's call. -/
theorem call_falls {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : Call mf sigs atoms) {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
    {sb : mach_verify.segprod.Stub} (hst : mach_verify.segprod.stub_at c.pB mf l = ok (some sb))
    (ne : ∀ e, c.r = .Err e → e = 0#u16) : GoesOnAt mf.ops.val c.pos.val sb.back := by
  have e := c.eq
  rw [ho] at e
  exact jcc_falls hst (one_op_jcc_stub hst (by rw [c.atOp, ho]) (fun h => by
    have h1 := congrArg UScalar.val (ne _ h)
    simp [mach_verify.segprod.ERR_ARITH_CHECK] at h1) e).1 ne

/-- **A propagation code goes to no cold stub**: the stub scan comes to its `Ret` before any runtime call. -/
theorem noStub_of_code {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {pcs : List Nat} (hc : RunCode arch prog g mf.ops.val pcs)
    (lp : LP mf p.label_pos) (below : LabelsBelow mf) {j : Nat} (hj : j < pcs.length) {cond : beamc_core.mach.Cond}
    {l : U32} (hop : mf.ops.val[pcs[j]]? = some (.Jcc cond l)) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some sb)) : False := by
  obtain ⟨-, steps, ⟨last, hl, hret⟩, -⟩ := id hc
  -- the last op is the `Ret`
  have lt : ∀ k (hk : k < pcs.length), mf.ops.val[pcs[k]]? ≠ some .Ret → k + 1 < pcs.length := by
    intro k hk h
    by_contra hge
    refine h ?_
    have e : pcs[k] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = k by omega, List.getElem?_eq_getElem hk] at hl
      exact Option.some.inj hl
    rw [e]
    exact hret
  have hj1 := lt j hj (by rw [hop]; simp)
  -- the `Jcc`'s target
  obtain ⟨hla, huq⟩ : LabelAt mf.ops.val l pcs[j + 1] ∧ ∀ k', LabelAt mf.ops.val l k' → k' = pcs[j + 1] := by
    have h := (steps j hj1).std fun op e hw => (by rw [hop] at e; cases e; exact hw)
    generalize pcs[j + 1] = q at h
    cases h with
    | jcc h1 h2 h3 =>
      rw [hop] at h1
      cases h1
      exact ⟨h2, h3⟩
    | cmp h1 _ _ | label h1 | jmp h1 _ _ | movNV h1 _ _ | frameExit h1 _ _ => rw [hop] at h1; cases h1
  obtain ⟨pos0, h0, hne0, frame, -, -, i0, sc, hi0, run, -, hb, hne, -⟩ := stub_at_spec hst
  have hpos : pos0.val = pcs[j + 1] := by
    obtain ⟨l', hl', hv⟩ := lp.2 l.val pos0 h0 hne0
    refine huq _ ?_
    have h1 := below _ _ hla
    have h2 := lp.1
    have h3 : l'.val = l.val := hv.resolve_right (by omega)
    rw [LabelAt, hl', UScalar.eq_of_val_eq h3]
  have hla' : mf.ops.val[pcs[j + 1]]? = some (.Label l) := hla
  have hj2 := lt (j + 1) hj1 (by rw [hla']; simp)
  -- past the `Jcc` there is no op of a window
  have nw : ∀ m (hm : m < pcs.length), j + 1 ≤ m → ∀ op, mf.ops.val[pcs[m]]? = some op → ¬ IsWin op := by
    intro m
    induction m with
    | zero => exact fun _ h => absurd h (by omega)
    | succ m ih =>
      intro hm hle
      rcases Nat.lt_or_ge j m with h | h
      · exact hc.next_std hm (ih (by omega) h)
      · obtain rfl : m = j := by omega
        exact fun op e hw => by rw [hla'] at e; cases e; exact hw
  -- the scan stays on the code, before its call
  have inv : sc.back = opt_verify.seg.NONE ∧ sc.called = false ∧ ∃ m, ∃ hm : m < pcs.length, j + 1 ≤ m ∧ sc.i.val = pcs[m] := by
    clear hb
    induction run with
    | refl =>
      refine ⟨rfl, rfl, j + 2, hj2, by omega, ?_⟩
      have h1 := BeamcProofs.Ssa.add1_ok _ _ hi0
      have h := (steps (j + 1) hj2).std (nw (j + 1) hj1 (Nat.le_refl _))
      show i0.val = _
      generalize pcs[j + 1 + 1] = q at h
      cases h with
      | label _ => omega
      | cmp h1 _ _ | jcc h1 _ _ | jmp h1 _ _ | movNV h1 _ _ | frameExit h1 _ _ => rw [hla'] at h1; cases h1
    | @tail s1 s2 _ st ih =>
      obtain ⟨hb1, hc1, m, hm, hjm, him⟩ := ih
      obtain ⟨-, op, hop1, hs⟩ := st
      rw [him] at hop1
      have hnr : mf.ops.val[pcs[m]]? ≠ some .Ret := by
        rw [hop1]
        intro e
        cases e
        exact hs
      have hm1 := lt m hm hnr
      have h := (steps m hm1).std (nw m hm hjm)
      refine (show _ ∧ _ ∧ s2.i.val = pcs[m + 1] from ?_).imp_right fun h => ⟨h.1, m + 1, hm1, by omega, h.2⟩
      generalize pcs[m + 1] = q at h
      cases h with
      | label h1 =>
        rw [hop1] at h1
        cases h1
        obtain ⟨-, kp, hi', -⟩ := hs
        exact ⟨kp.back.trans hb1, kp.called.trans hc1, by omega⟩
      | movNV h1 _ _ =>
        rw [hop1] at h1
        cases h1
        obtain ⟨-, -, -, -, hcl, -, -, -, hb2, -, -, hi', -⟩ := hs
        exact ⟨hb2.trans hb1, hcl.trans hc1, by omega⟩
      | jmp h1 _ _ =>
        rw [hop1] at h1
        cases h1
        have h2 := hs.1
        rw [hc1] at h2
        cases h2
      | cmp h1 _ _ | jcc h1 _ _ | frameExit h1 _ _ =>
        rw [hop1] at h1
        cases h1
        exact hs.elim
  exact hne (hb.symm.trans inv.1)

/-! ## The run -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **At a branch to a cold stub outside the cold stubs** the branch not taken goes on at the label the stub jumps back
to (`MacroStub.FallsAt`), from where the run is. -/
theorem falls_of_pos (hP : ProducerOf P) (tbl : ∀ g, g < P.nfun → TableOf P g)
    (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
    {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len i) (h : Pos P τ.st i) (out : ¬ InStub P τ.st i)
    {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back := by
  obtain ⟨cc, l, hop, hst⟩ := hat
  rcases h with ⟨hfn, ca, q, hp, hr, -, ok'⟩ | ⟨hlt, hfn, ci, hs, j, ca, hj, hC, hp⟩ | h | h | h | h | h | h
  · have ho : ca.op = .Jcc cc l := Option.some.inj ((call_opAt ca hfn hp).symm.trans hop)
    rw [hp]
    exact call_falls ca ho ((stub_at_congr ok'.pb.2 l).trans hst) fun e he => by rw [hr] at he; cases he
  · have T := tbl _ hlt
    have ho : ca.op = .Jcc cc l := Option.some.inj ((call_opAt ca hfn hp.symm).symm.trans hop)
    rw [← hp]
    exact call_falls ca ho ((stub_at_congr ((T.inv ci hs).ok _ _ hC).pb.2 l).trans hst) fun e =>
      T.noErr ci hs _ _ e hC
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hop; cases hop)
  · obtain ⟨ops, pcs, j, hj, hf, hc, hp⟩ := h
    have hmf := hP.ops _ _ hf
    subst hmf
    have ho : (P.W (τ.st i).func).mf.ops.val[pcs[j]]? = some (.Jcc cc l) := by
      rw [← hp]
      simpa [opOf, MachEv.Prog.opAt, hf] using hop
    exact (noStub_of_code hc (lp _ _ hf) (below _ _ hf) hj ho hst).elim
  · exact absurd h out
  · -- the check after a resolver
    exfalso
    obtain ⟨i0, h1, h2, hr, -⟩ := h
    obtain ⟨-, hf, hpc, op, ho, h⟩ := resolver_at hP hin hr h1 h2
    cases Option.some.inj (ho.symm.trans hop)
    obtain ⟨rfl, l', h⟩ : i = i0 + 2 ∧ ∃ l', beamc_core.mach.MachOp.Jcc cc l = .Jcc .Eq l' := by
      rcases h with ⟨-, _, _, h⟩ | h | ⟨-, ⟨_, _, h⟩ | ⟨_, h⟩⟩
      · cases h
      · exact h
      · cases h
      · cases h
    cases h
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st i0).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => rw [hf] at ho; simp [MachEv.Prog.opAt, hf'] at ho
    have hmf := hP.ops _ _ hops
    subst hmf
    obtain ⟨⟨-, q, hq, hsh⟩, -⟩ := hr
    have hj : (P.W (τ.st i0).func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) := by
      rw [hf, hpc, hq] at ho
      simpa [MachEv.Prog.opAt, hops] using ho
    rw [hf] at hst
    rcases hsh with (h | h) | h
    · cases noStub_of_prop (resolver_prop h hj) hst
    · obtain ⟨_, l', -, -, -, o2', -, -, -⟩ := resolver_handler_call_spec h
      rw [hj] at o2'
      cases o2'
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      let p' := { (P.W (τ.st i0).func).p0 with resolver_pos := q }
      have hres' : mach_verify.segprod.resolver_handler_call_at p' (P.W (τ.st i0).func).mf p'.resolver_pos = ok true :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr (p := p') (p' := (P.W (τ.st i0).func).p0) ⟨rfl, rfl, rfl, rfl⟩ h
      have hst' : mach_verify.segprod.stub_at p' (P.W (τ.st i0).func).mf l = ok (some sb) := by
        rw [BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (p := (P.W (τ.st i0).func).p0) (p' := p') ⟨rfl, rfl, rfl, rfl⟩]
        exact hst
      exact False.elim (noStub_of_resolver_handler_call hres'
        (pos := UScalar.ofNatCore (q.val + 2) (by have := (P.W (τ.st i0).func).mf.ops.property; scalar_tac)) (by simp) (by simp [p']) hj hst')
    · cases noStub_of_prop (tail_prop h hj) hst
  · -- a `try/catch` `ApplyMfa` handler check + cold trampoline window: no op enters a GC stub
    exfalso
    obtain ⟨i0, hi0, hi9, hres, hz⟩ := h
    obtain ⟨⟨c', hcal, hcr⟩, q, hq, hsh⟩ := hres
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i0 (hin.le (by omega)))
    obtain ⟨hres', -, -⟩ := hrow
    rw [hP.next c' hcr] at hres'
    obtain ⟨hpc1, hfn1, -⟩ := hres'
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st i0).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    have hmf := hP.ops _ _ hops
    obtain ⟨hlp, hbelow, huniq, _⟩ := hP.tramp _ _ hops
    subst hmf
    obtain ⟨hcmp0, l_rerr, l_chk, h1l, lp_rerr, d_nv, imm_nv, imm_chk,
      hj1, hlp_rerr, hlbl_rerr, _, hmov, _, hjmp, hlbl_chk, hcmp1, _, hj2⟩ :=
      MacroWindow.resolver_tramp_spec hsh hlp hbelow
    have at_ : ∀ r, P.prog.opAt (τ.st i0).func r = (P.W (τ.st i0).func).mf.ops.val[r]? := by
      intro r; simp [MachEv.Prog.opAt, hops]
    have ho1 : P.prog.opAt (τ.st (i0 + 1)).func (τ.st (i0 + 1)).m.pc =
        some (.CmpRI (P.W (τ.st i0).func).p0.ri.cret 0#i32) := by
      rw [hfn1, hpc1, at_, hq]; exact hcmp0
    rcases Nat.lt_or_ge i (i0 + 2) with hlt | hge
    · obtain rfl : i = i0 + 1 := by omega
      unfold opOf at hop; rw [ho1] at hop; cases hop
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i0 + 1) (hin.le (by omega)))
    have f2 : (τ.st (i0 + 2)).func = (τ.st i0).func := by rw [e2]; exact hfn1
    have p2 : (τ.st (i0 + 2)).m.pc = (τ.st i0).m.pc + 2 := by
      rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
    have ho2 : P.prog.opAt (τ.st (i0 + 2)).func (τ.st (i0 + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
      rw [f2, p2, at_, hq]; exact hj1
    rcases Nat.lt_or_ge i (i0 + 3) with hlt | hge
    · obtain rfl : i = i0 + 2 := by omega
      cases Option.some.inj (hop.symm.trans ho2)
      have hlt2 := (List.getElem?_eq_some_iff.mp hj1).1
      let p' := { (P.W (τ.st i0).func).p0 with resolver_pos := q }
      have hres' : mach_verify.segprod.resolver_handler_call_at p' (P.W (τ.st i0).func).mf p'.resolver_pos = ok true :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr (p := p') (p' := (P.W (τ.st i0).func).p0)
          ⟨rfl, rfl, rfl, rfl⟩ hsh
      have hst' := hst
      rw [f2, ← BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (p := (P.W (τ.st i0).func).p0) (p' := p')
        ⟨rfl, rfl, rfl, rfl⟩] at hst'
      exact noStub_of_resolver_handler_call hres'
        (pos := UScalar.ofNatCore (q.val + 2) (by have := (P.W (τ.st i0).func).mf.ops.property; scalar_tac))
        (by simp) (by simp [p']) hj1 hst'
    have hcond2 : (τ.st (i0 + 2)).m.condition .Eq = some true := by
      rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
      rw [hP.cret, hz]; simp
    obtain ⟨q3, hq3_lbl, e3⟩ := MacroWindow.local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2
      (τ.step (i0 + 2) (hin.le (by omega)))
    have hq3_eq : q3 = lp_rerr.val := by
      obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
      rcases heq with heq | _
      · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
      · have := hbelow q3 l_rerr hq3_lbl
        have := hlp.1
        omega
    have f3 : (τ.st (i0 + 3)).func = (τ.st i0).func := by rw [e3]; exact f2
    have p3 : (τ.st (i0 + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
    have ho3 : P.prog.opAt (τ.st (i0 + 3)).func (τ.st (i0 + 3)).m.pc = some (.Label l_rerr) := by
      rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
    rcases Nat.lt_or_ge i (i0 + 4) with hlt | hge
    · obtain rfl : i = i0 + 3 := by omega
      unfold opOf at hop; rw [ho3] at hop; cases hop
    have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i0 + 3) (hin.le (by omega)))
    have f4 : (τ.st (i0 + 4)).func = (τ.st i0).func := by rw [e4]; exact f3
    have p4 : (τ.st (i0 + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
    have ho4 : P.prog.opAt (τ.st (i0 + 4)).func (τ.st (i0 + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
      rw [f4, p4, at_]; exact hmov
    rcases Nat.lt_or_ge i (i0 + 5) with hlt | hge
    · obtain rfl : i = i0 + 4 := by omega
      unfold opOf at hop; rw [ho4] at hop; cases hop
    have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i0 + 4) (hin.le (by omega)))
    have f5 : (τ.st (i0 + 5)).func = (τ.st i0).func := by rw [e5]; exact f4
    have p5 : (τ.st (i0 + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
    have ho5 : P.prog.opAt (τ.st (i0 + 5)).func (τ.st (i0 + 5)).m.pc = some (.Jmp l_chk) := by
      rw [f5, p5, at_]; exact hjmp
    rcases Nat.lt_or_ge i (i0 + 6) with hlt | hge
    · obtain rfl : i = i0 + 5 := by omega
      unfold opOf at hop; rw [ho5] at hop; cases hop
    obtain ⟨q6, hq6_lbl, e6⟩ := MacroWindow.local_step_jmp (by rw [f5]; exact hops) ho5
      (τ.step (i0 + 5) (hin.le (by omega)))
    have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
    have f6 : (τ.st (i0 + 6)).func = (τ.st i0).func := by rw [e6]; exact f5
    have p6 : (τ.st (i0 + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
    have ho6 : P.prog.opAt (τ.st (i0 + 6)).func (τ.st (i0 + 6)).m.pc = some (.Label l_chk) := by
      rw [f6, p6, at_]; exact hlbl_chk
    rcases Nat.lt_or_ge i (i0 + 7) with hlt | hge
    · obtain rfl : i = i0 + 6 := by omega
      unfold opOf at hop; rw [ho6] at hop; cases hop
    have e7 := MacroWindow.local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i0 + 6) (hin.le (by omega)))
    have f7 : (τ.st (i0 + 7)).func = (τ.st i0).func := by rw [e7]; exact f6
    have p7 : (τ.st (i0 + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
    have ho7 : P.prog.opAt (τ.st (i0 + 7)).func (τ.st (i0 + 7)).m.pc =
        some (.CmpRI (P.W (τ.st i0).func).p0.ri.cret imm_chk) := by
      rw [f7, p7, at_]; exact hcmp1
    rcases Nat.lt_or_ge i (i0 + 8) with hlt | hge
    · obtain rfl : i = i0 + 7 := by omega
      unfold opOf at hop; rw [ho7] at hop; cases hop
    obtain rfl : i = i0 + 8 := by omega
    obtain ⟨_, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i0 + 7) (hin.le (by omega)))
    have f8 : (τ.st (i0 + 8)).func = (τ.st i0).func := by rw [e8]; exact f7
    have p8 : (τ.st (i0 + 8)).m.pc = q.val + 6 := by rw [e8]; simp [MState.adv, MState.setFlags, p7]
    have ho8 : P.prog.opAt (τ.st (i0 + 8)).func (τ.st (i0 + 8)).m.pc = some (.Jcc .Eq h1l) := by
      rw [f8, p8, at_]; exact hj2
    cases Option.some.inj (hop.symm.trans ho8)
    obtain ⟨-, -, _, _, _, _, -, -, -, -, -, hj2', -, hnoStub⟩ :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hsh
    cases Option.some.inj (hj2.symm.trans hj2')
    rw [f8] at hst
    rw [hnoStub] at hst
    cases Result.ok_injective hst
  · -- a taken `try/catch` `ApplyMfa` handler jump: `stub_at h1 = ok none`
    exfalso
    obtain ⟨q, -, l', hpq, -, -, hsh, hop', -⟩ := h
    obtain ⟨-, -, -, h1l, -, -, -, -, -, -, -, hj2', -, hnoStub⟩ :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hsh
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st i).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop'
    have hmf := hP.ops _ _ hops
    subst hmf
    have hj_op : (P.W (τ.st i).func).mf.ops.val[q.val + 6]? = some (.Jcc cc l) := by
      rw [← hpq]; simpa [opOf, MachEv.Prog.opAt, hops] using hop
    cases Option.some.inj (hj_op.symm.trans hj2')
    rw [hnoStub] at hst
    cases Result.ok_injective hst

/-- **Inside a cold stub the run is at no branch, no call of a function, no frame exit and no end**, and its runtime call
is a yield, an allocation or a stack growth. -/
def StubLike (op : beamc_core.mach.MachOp) : Prop :=
  (∀ c l, op ≠ .Jcc c l) ∧ (∀ f n, op ≠ .CallFunc f n) ∧ (∀ r n, op ≠ .CallInd r n) ∧ (∀ n, op ≠ .FrameExit n) ∧
    ¬ EndOp op ∧ ∀ s n, op = .CallRt s n → s = .Yield ∨ s = .GcAlloc

/-- A position after a stub's `Jcc` and before a position inside the stub is inside it. -/
theorem inStub_sub {st : Nat → MachEv.State World} {i j m : Nat} {sb : mach_verify.segprod.Stub}
    (h : InStubAt P st i j sb) (h1 : i < m) (h2 : m ≤ j) : InStub P st m :=
  ⟨i, sb, h1, h.2.1, fun k a b => h.2.2 k a (by omega)⟩

/-- **A walk boundary outside propagation code is inside no cold stub** (T6). `ops`: at a position inside a stub the run
is at one of the stub's ops. -/
theorem noStub_boundary (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} (hin : InLen τ.len j)
    (ops : ∀ m, m ≤ j → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op) (hB : B P τ.st j)
    (np : ¬ InProp P τ.st j) : ¬ InStub P τ.st j := by
  rintro ⟨i0, sb, h⟩
  have h' := h
  obtain ⟨hlt, ⟨cc, l, hop, hst⟩, no⟩ := h'
  rcases hB with hB | ⟨i, sb', hi, hat, hbk, first⟩ | ⟨i, hr, hj⟩ | hB |
    ⟨i, rfl, ⟨-, hB, -⟩ | ⟨op, ho, he⟩ | ⟨q, c', l', hpq, hcal', hcr', hres, hop', -⟩ | ⟨i1, heq, hr1, hz1⟩⟩
  · exact hB.2 ⟨i0, sb, h⟩
  · have hat' := hat
    obtain ⟨cc', l', hop', hst'⟩ := hat'
    rcases Nat.lt_trichotomy i0 i with h1 | rfl | h1
    · obtain ⟨op, ho, hs⟩ := ops i (by omega) (inStub_sub h h1 (by omega))
      exact hs.1 cc' l' (Option.some.inj (ho.symm.trans hop'))
    · cases Option.some.inj (hop.symm.trans hop')
      cases Result.ok_injective (hst.symm.trans hst')
      exact no j hi (Nat.le_refl j) hbk
    · obtain ⟨op, ho, hs⟩ := ops i0 (by omega) ⟨i, sb', h1, hat, fun m a b => first m a (by omega)⟩
      exact hs.1 cc l (Option.some.inj (ho.symm.trans hop))
  · -- past a resolver's call: its third op is in no stub, and is no branch to one
    have h3 : i + 3 ≤ j := by omega
    obtain ⟨-, -, -, op, ho, h4⟩ := resolver_at hP (hin.le h3) hr (by omega) (by omega)
    have h5 : (∃ r n, op = .CallInd r n) ∨ ∃ n, op = .FrameExit n := by
      rcases h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · omega
      · exact h
    rcases Nat.lt_trichotomy i0 (i + 3) with h1 | rfl | h1
    · obtain ⟨op', ho', hs⟩ := ops (i + 3) h3 (inStub_sub h h1 h3)
      cases Option.some.inj (ho.symm.trans ho')
      rcases h5 with ⟨r, n, h⟩ | ⟨n, h⟩
      · exact hs.2.2.1 r n h
      · exact hs.2.2.2.1 n h
    · cases Option.some.inj (ho.symm.trans hop)
      rcases h5 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
    · omega
  · exact np hB
  · exact hB ⟨i0, sb, h⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | rfl
    · obtain ⟨op', ho', hs⟩ := ops i (by omega) (inStub_sub h h1 (by omega))
      cases Option.some.inj (ho.symm.trans ho')
      exact hs.2.2.2.2.1 he
    · cases Option.some.inj (ho.symm.trans hop)
      exact he
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | rfl
    · obtain ⟨op', ho', hs⟩ := ops i (by omega) (inStub_sub h h1 (by omega))
      exact hs.1 .Eq l' (Option.some.inj (ho'.symm.trans hop'))
    · cases Option.some.inj (hop.symm.trans hop')
      obtain ⟨-, _, _, h1, -, -, -, -, -, -, -, hj2, -, hnoStub⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hres
      obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st i0).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop
      have hmf := hP.ops _ _ hops
      subst hmf
      have h2' : P.prog.opAt (τ.st i0).func (τ.st i0).m.pc = some (.Jcc .Eq h1) := by
        simp only [MachEv.Prog.opAt, hops, hpq, Option.bind_eq_bind, Option.bind_some]
        exact hj2
      cases Option.some.inj (hop.symm.trans h2')
      rw [hnoStub] at hst
      cases Result.ok_injective hst
  · rcases Nat.lt_trichotomy i0 i1 with h1 | rfl | h1
    · obtain ⟨op', ho', hs⟩ := ops i1 (by omega) (inStub_sub h h1 (by omega))
      obtain ⟨⟨c1, hcal1, hcr1⟩, -⟩ := hr1
      simp only [MachEv.AbiTable.calleeAt, opOf] at hcal1 ho'
      rw [ho'] at hcal1
      cases op' with
      | CallFunc f n => exact hs.2.1 f n rfl
      | CallInd r n => exact hs.2.2.1 r n rfl
      | FrameExit n => exact hs.2.2.2.1 n rfl
      | CallRt s n =>
        rcases hs.2.2.2.2.2 s n rfl with rfl | rfl <;>
          (simp only [MachEv.Prog.opAt] at hcal1; cases Option.some.inj hcal1; simp [ResolverCallee] at hcr1)
      | GrowStack _ =>
        simp only [MachEv.Prog.opAt] at hcal1; cases Option.some.inj hcal1; simp [ResolverCallee] at hcr1
      | _ => simp_all [MachEv.Prog.opAt]
    · obtain ⟨⟨c1, hcal1, _⟩, -⟩ := hr1
      simp only [MachEv.AbiTable.calleeAt, opOf] at hcal1 hop
      rw [hop] at hcal1; simp at hcal1
    · obtain ⟨⟨c1, hcal1, hcr1⟩, q1, hq1, hsh1⟩ := hr1
      obtain ⟨-, hrow1⟩ := BeamcProofs.Sim.F0.step_call' hcal1 (τ.step i1 (hin.le (by omega)))
      obtain ⟨hres1, -, -⟩ := hrow1
      rw [hP.next c1 hcr1] at hres1
      obtain ⟨hpc1, hfn1, -⟩ := hres1
      obtain ⟨ops1, hops1⟩ : ∃ ops1, P.prog.funcs[(τ.st i1).func]? = some ops1 := by
        cases hf' : P.prog.funcs[(τ.st i1).func]? with
        | some ops1 => exact ⟨ops1, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal1
      have hmf1 := hP.ops _ _ hops1
      obtain ⟨hlp1, hbelow1, huniq1, hrets1⟩ := hP.tramp _ _ hops1
      subst hmf1
      obtain ⟨hcmp0, l_rerr, l_chk, h1l, lp_rerr, d_nv, imm_nv, _,
        hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, _, hjmp, _, -, -, -⟩ :=
        MacroWindow.resolver_tramp_spec hsh1 hlp1 hbelow1
      obtain ⟨l_rerr', -, hj1', -, hnoStub_rerr, -, -⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_not_cut_stub hsh1
      have hlr_eq : l_rerr = l_rerr' := by
        have := Option.some.inj (hj1.symm.trans hj1')
        injection this
      have at_ : ∀ m, P.prog.opAt (τ.st i1).func m = (P.W (τ.st i1).func).mf.ops.val[m]? := by
        intro m; simp [MachEv.Prog.opAt, hops1]
      have ho1 : P.prog.opAt (τ.st (i1 + 1)).func (τ.st (i1 + 1)).m.pc =
          some (.CmpRI (P.W (τ.st i1).func).p0.ri.cret 0#i32) := by
        rw [hfn1, hpc1, at_, hq1]; exact hcmp0
      rcases Nat.lt_or_ge i0 (i1 + 2) with h2 | h2
      · obtain rfl : i0 = i1 + 1 := by omega
        change P.prog.opAt _ _ = _ at hop; rw [ho1] at hop; cases hop
      obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i1 + 1) (hin.le (by omega)))
      have f2 : (τ.st (i1 + 2)).func = (τ.st i1).func := by rw [e2]; exact hfn1
      have p2 : (τ.st (i1 + 2)).m.pc = (τ.st i1).m.pc + 2 := by
        rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
      have ho2 : P.prog.opAt (τ.st (i1 + 2)).func (τ.st (i1 + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
        rw [f2, p2, at_, hq1]; exact hj1
      rcases Nat.lt_or_ge i0 (i1 + 3) with h3 | h3
      · obtain rfl : i0 = i1 + 2 := by omega
        change P.prog.opAt _ _ = _ at hop; rw [ho2] at hop; cases hop
        rw [f2, hlr_eq, hnoStub_rerr] at hst; cases Result.ok_injective hst
      have hcond2 : (τ.st (i1 + 2)).m.condition .Eq = some true := by
        rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
        rw [hP.cret, hz1]; simp
      obtain ⟨q3, hq3_lbl, e3⟩ := MacroWindow.local_step_jccTaken (by rw [f2]; exact hops1) ho2 hcond2
        (τ.step (i1 + 2) (hin.le (by omega)))
      have hq3_eq : q3 = lp_rerr.val := by
        obtain ⟨l', hl', heq'⟩ := hlp1.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
        rcases heq' with heq' | hlast
        · exact huniq1 l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq'] at hl')
        · have := hbelow1 q3 l_rerr hq3_lbl
          have := hlp1.1
          omega
      have f3 : (τ.st (i1 + 3)).func = (τ.st i1).func := by rw [e3]; exact f2
      have p3 : (τ.st (i1 + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
      have ho3 : P.prog.opAt (τ.st (i1 + 3)).func (τ.st (i1 + 3)).m.pc = some (.Label l_rerr) := by
        rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
      rcases Nat.lt_or_ge i0 (i1 + 4) with h4 | h4
      · obtain rfl : i0 = i1 + 3 := by omega
        change P.prog.opAt _ _ = _ at hop; rw [ho3] at hop; cases hop
      have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops1) ho3 (τ.step (i1 + 3) (hin.le (by omega)))
      have f4 : (τ.st (i1 + 4)).func = (τ.st i1).func := by rw [e4]; exact f3
      have p4 : (τ.st (i1 + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
      have ho4 : P.prog.opAt (τ.st (i1 + 4)).func (τ.st (i1 + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
        rw [f4, p4, at_]; exact hmov
      rcases Nat.lt_or_ge i0 (i1 + 5) with h5 | h5
      · obtain rfl : i0 = i1 + 4 := by omega
        change P.prog.opAt _ _ = _ at hop; rw [ho4] at hop; cases hop
      have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops1) ho4 (τ.step (i1 + 4) (hin.le (by omega)))
      have f5 : (τ.st (i1 + 5)).func = (τ.st i1).func := by rw [e5]; exact f4
      have p5 : (τ.st (i1 + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set, p4]
      have ho5 : P.prog.opAt (τ.st (i1 + 5)).func (τ.st (i1 + 5)).m.pc = some (.Jmp l_chk) := by
        rw [f5, p5, at_]; exact hjmp
      obtain rfl : i0 = i1 + 5 := by omega
      change P.prog.opAt _ _ = _ at hop; rw [ho5] at hop; cases hop

end BeamcProofs.RouteB.Checker.StubBounds
