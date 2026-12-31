import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.RouteB.Checker.ResolverOp
import BeamcProofs.CertCheck.SegprodFold

/-!
# The absorbed ops of a followed run, and the boundary after a tail resolver (MACRO-FACTS; P2)

`WalkPos.BoundaryOwes`' `absorbed` and `tail`, from the producer's call table:

* a folded check has no step in any segment (`not_produced_of_fold`: every call at its position folds it,
  `Call.fold_congr`), so when it is taken it is an unwinding jump;
* an absorbed `CallInd` ends a resolver's call (`call_ind_resolver`): the run was at that resolver three
  steps before (`MacroPred.resolver_back`), so its step ends at a boundary (`absorbed_inside`), and where the
  resolver returned `beamc_xret`, still in the return register, it comes back at the next op (`indirect_of`);
* a tail resolver's `FrameExit` and `TailJmpInd` each end at a boundary (`tail_owed`, `MacroPred.after_tail`).

Named premise (`ResolverOk.xret`; LV's `event`, `applyMfa_builtin_ret` with the producer's `f0_builtin`
check): a resolver that returned gave back `beamc_xret`.
-/

namespace BeamcProofs.RouteB.Checker.AbsorbedOf

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.WalkReach
open BeamcProofs.RouteB.Checker.WalkPos (OnWalk)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The producer's side -/

set_option maxHeartbeats 2000000 in
/-- `resolver_call_at` reads the register roles and the producer's tables, which no call changes. -/
theorem resolver_call_at_congr {p p' : mach_verify.segprod.Prod} (r : Rest p p')
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    (h : mach_verify.segprod.resolver_call_at p' mf pos = ok true) :
    mach_verify.segprod.resolver_call_at p mf pos = ok true := by
  unfold mach_verify.segprod.resolver_call_at at h ⊢
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (bind_eq_ok _ _ _).mpr ⟨i, hi, ?_⟩
  dsimp only at h ⊢
  by_cases hlt : i ≥ alloc.vec.Vec.len mf.ops
  · rw [if_pos hlt] at h
    have e := Result.ok_injective h
    simp at e
  rw [if_neg hlt] at h ⊢
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (bind_eq_ok _ _ _).mpr ⟨i2, hi2, ?_⟩
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (bind_eq_ok _ _ _).mpr ⟨mo, hmo, ?_⟩
  obtain ⟨⟨p1, b⟩, hc, hrest⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  have hc' : p1 = p' := by
    cases mo with
    | CmpRI a imm =>
      dsimp only at hc
      obtain ⟨b1, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
      exact (congrArg Prod.fst (Result.ok_injective hc)).symm
    | _ =>
      dsimp only at hc
      exact (congrArg Prod.fst (Result.ok_injective hc)).symm
  subst hc'
  refine (bind_eq_ok _ _ _).mpr ⟨(p, b), ?_, ?_⟩
  · cases mo with
    | CmpRI a imm =>
      dsimp only at hc ⊢
      obtain ⟨b1, hb1, hc⟩ := (bind_eq_ok _ _ _).mp hc
      have e2 : b1 = b := congrArg Prod.snd (Result.ok_injective hc)
      subst e2
      rw [r.ri] at hb1
      exact (bind_eq_ok _ _ _).mpr ⟨b1, hb1, rfl⟩
    | _ =>
      dsimp only at hc ⊢
      have e2 : false = b := congrArg Prod.snd (Result.ok_injective hc)
      rw [← e2]
  · simp only [uncurry_eq] at hrest ⊢
    simp only [prop_block_congr r, r.ri] at hrest
    exact hrest

set_option maxHeartbeats 2000000 in
/-- `resolver_handler_call_at` reads the register roles and the producer's tables, which no call changes. -/
theorem resolver_handler_call_at_congr {p p' : mach_verify.segprod.Prod} (r : Rest p p')
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    (h : mach_verify.segprod.resolver_handler_call_at p' mf pos = ok true) :
    mach_verify.segprod.resolver_handler_call_at p mf pos = ok true := by
  unfold mach_verify.segprod.resolver_handler_call_at at h ⊢
  dsimp only at h ⊢
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi]; dsimp only at h ⊢
  by_cases hlt : i ≥ alloc.vec.Vec.len mf.ops
  · rw [if_pos hlt] at h; cases Result.ok_injective h
  rw [if_neg hlt] at h ⊢
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi2]; dsimp only at h ⊢
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hmo]; dsimp only at h ⊢
  obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcmp0' : p1 = p' ∧ (match mo with
      | .CmpRI a imm => do let b ← if a = p.ri.cret then ok (imm = 0#i32) else ok false; ok (p, b)
      | _ => ok (p, false)) = ok (p, cmp0_ok) := by
    cases mo with
    | CmpRI a imm =>
      dsimp only at hcmp0 ⊢
      obtain ⟨b1, hb1, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
      have e1 := congrArg Prod.fst (Result.ok_injective hcmp0)
      have e2 := congrArg Prod.snd (Result.ok_injective hcmp0)
      subst e2
      rw [r.ri] at hb1
      exact ⟨e1.symm, (bind_eq_ok _ _ _).mpr ⟨b1, hb1, rfl⟩⟩
    | _ =>
      dsimp only at hcmp0 ⊢
      exact ⟨(congrArg Prod.fst (Result.ok_injective hcmp0)).symm,
        congrArg (fun b => ok (p, b)) (congrArg Prod.snd (Result.ok_injective hcmp0))⟩
  obtain ⟨rfl, hcmp0_eq⟩ := hcmp0'
  rw [hcmp0_eq]; dsimp only at h ⊢
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi3]; dsimp only at h ⊢
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hmo1]; dsimp only at h ⊢
  obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hh1]; dsimp only at h ⊢
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi4]; dsimp only at h ⊢
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hmo2]; dsimp only at h ⊢
  obtain ⟨⟨p2, call_ok⟩, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcall' : p2 = p' ∧ (match mo2 with
      | .CallInd reg _ => ok (p, decide (reg = p.ri.cret))
      | _ => ok (p, false)) = ok (p, call_ok) := by
    cases mo2 with
    | CallInd reg k =>
      dsimp only at hcall ⊢
      exact ⟨(congrArg Prod.fst (Result.ok_injective hcall)).symm,
        congrArg (fun b => ok (p, b)) (by rw [r.ri]; exact congrArg Prod.snd (Result.ok_injective hcall))⟩
    | _ =>
      dsimp only at hcall ⊢
      exact ⟨(congrArg Prod.fst (Result.ok_injective hcall)).symm,
        congrArg (fun b => ok (p, b)) (congrArg Prod.snd (Result.ok_injective hcall))⟩
  obtain ⟨rfl, hcall_eq⟩ := hcall'
  rw [hcall_eq]; dsimp only at h ⊢
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi5]; dsimp only at h ⊢
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hmo3]; dsimp only at h ⊢
  obtain ⟨⟨p3, cmp1_ok⟩, hcmp1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcmp1' : p3 = p' ∧ (match mo3 with
      | .CmpRI a imm => do
          let b ← if a = p.ri.cret then do
              let i6 ← lift (IScalar.cast .I64 imm)
              let i7 ← lift (IScalar.hcast .U64 i6)
              ok (decide (i7 = abi.TERM_THE_NON_VALUE))
            else ok false
          ok (p, b)
      | _ => ok (p, false)) = ok (p, cmp1_ok) := by
    cases mo3 with
    | CmpRI a imm =>
      dsimp only at hcmp1 ⊢
      obtain ⟨b1, hb1, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
      have e1 := congrArg Prod.fst (Result.ok_injective hcmp1)
      have e2 := congrArg Prod.snd (Result.ok_injective hcmp1)
      subst e2
      rw [r.ri] at hb1
      exact ⟨e1.symm, (bind_eq_ok _ _ _).mpr ⟨b1, hb1, rfl⟩⟩
    | _ =>
      dsimp only at hcmp1 ⊢
      exact ⟨(congrArg Prod.fst (Result.ok_injective hcmp1)).symm,
        congrArg (fun b => ok (p, b)) (congrArg Prod.snd (Result.ok_injective hcmp1))⟩
  obtain ⟨rfl, hcmp1_eq⟩ := hcmp1'
  rw [hcmp1_eq]; dsimp only at h ⊢
  obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hmo4]; dsimp only at h ⊢
  obtain ⟨h2, hh2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hh2]; dsimp only at h ⊢
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [show mach_verify.segprod.stub_at p mf h1 = ok o by rw [stub_at_congr r]; exact ho]
  dsimp only at h ⊢
  simp only [prop_block_congr r, r.ri] at h ⊢
  exact h

set_option maxHeartbeats 1000000 in
/-- **A resolver's call that hands a barrier back**, no tail call: the four ops have the resolver's shape, and the call
pushed nothing and left the offset. -/
theorem barrier_of_resOp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {pos start : Usize}
    {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32} {first first' prev prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : beamc_core.mach.MachOp}
    (ho : BeamcProofs.RouteB.E2.ResOp o) {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar o pos sp start onPath first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', onPath', first', prev', sub')) :
    p'.steps = p.steps ∧ sp' = sp ∧
      (mach_verify.segprod.resolver_call_at p' mf pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at p' mf pos = ok true) := by
  rcases ho with ⟨f, k0, hf, rfl⟩ | ⟨k0, rfl⟩ | ⟨k0, rfl⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, hpA, hsp, -, hrA, -⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf h
    exact ⟨by rw [hpA], hsp, .inl hrA⟩
  · obtain ⟨hr, hpA, hsp, -⟩ := one_op_applyMfa_step h
    subst hpA
    rcases hr with hr | hr
    · exact ⟨rfl, hsp, .inl (resolver_call_at_congr (p := { p with resolved := none, resolver_pos := pos })
        (p' := p) ⟨rfl, rfl, rfl, rfl⟩ hr)⟩
    · exact ⟨rfl, hsp, .inr (resolver_handler_call_at_congr (p := { p with resolved := none, resolver_pos := pos })
        (p' := p) ⟨rfl, rfl, rfl, rfl⟩ hr)⟩
  · obtain ⟨hr, -, hpA, hsp, -⟩ := one_op_applyFun_step h
    subst hpA
    exact ⟨rfl, hsp, .inl (resolver_call_at_congr (p := { p with resolved := none, resolver_pos := pos })
      (p' := p) ⟨rfl, rfl, rfl, rfl⟩ hr)⟩

/-- **A `CallInd` the producer goes over ends the resolver's call three ops before it.** -/
theorem call_ind_resolver {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos i : Usize} {reg : U8}
    (h : mach_verify.segprod.call_ind p mf pos reg = ok (.Ok (.Goto i), p')) :
    reg = p.ri.cret ∧ p.resolver_pos ≠ mach_verify.segprod.NOPOS ∧ pos.val = p.resolver_pos.val + 3 ∧
      (mach_verify.segprod.resolver_call_at p mf p.resolver_pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true) := by
  unfold mach_verify.segprod.call_ind at h
  by_cases h1 : (reg != p.ri.cret) = true
  · rw [if_pos h1] at h
    have e := Result.ok_injective h
    simp at e
  rw [if_neg h1] at h
  by_cases h2 : p.resolver_pos = mach_verify.segprod.NOPOS
  · rw [if_pos h2] at h
    have e := Result.ok_injective h
    simp at e
  rw [if_neg h2] at h
  by_cases h3 : pos < 3#usize
  · rw [if_pos h3] at h
    have e := Result.ok_injective h
    simp at e
  rw [if_neg h3] at h
  have h3' : 3 ≤ pos.val := by scalar_tac
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i1.val = pos.val - 3 := by
    have := UScalar.sub_equiv pos 3#usize
    rw [hi1] at this
    simp at this
    omega
  by_cases h4 : (p.resolver_pos != i1) = true
  · rw [if_pos h4] at h
    have e := Result.ok_injective h
    simp at e
  rw [if_neg h4] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have h1' : reg = p.ri.cret := UScalar.eq_of_val_eq (by simpa using h1)
  have h4' : p.resolver_pos = i1 := UScalar.eq_of_val_eq (by simpa using h4)
  refine ⟨h1', h2, by rw [h4']; omega, ?_⟩
  cases b with
  | true => exact .inl hb
  | false =>
    rw [if_neg (by simp)] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1 with
    | true => exact .inr hb1
    | false =>
      rw [if_neg (by simp)] at h
      have e := Result.ok_injective h
      simp at e

/-- `call_ind_resolver` of an absorbed call. -/
theorem Call_callInd_resolver {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q)) {reg : U8}
    {n : U32} (hop : c.op = .CallInd reg n) :
    reg = c.pB.ri.cret ∧ c.pB.resolver_pos ≠ mach_verify.segprod.NOPOS ∧
      c.pos.val = c.pB.resolver_pos.val + 3 ∧
      (mach_verify.segprod.resolver_call_at c.pB mf c.pB.resolver_pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at c.pB mf c.pB.resolver_pos = ok true) := by
  have h := c.eq
  rw [hr, hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact call_ind_resolver h1

/-! ## The run's side -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **What the absorbed ops are read with in function `g`**: its code, and the producer's call table of
its segments (`CutCalls.CallsOf`), none refused, with its labels below its label count and bound once. -/
structure TableOf (P : WProg World) (g : Nat) : Prop where
  code : P.prog.funcs[g]? = some (P.W g).mf.ops.val
  inv : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length),
    Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci)
  below : LabelsBelow (P.W g).mf
  uniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val
  noErr : ∀ (ci : Usize), ci.val < (P.X g).segs.val.length → NoErr ((P.W g).C ci)

/-- **What a run's resolvers do**: the packed thunk is the resolver's, `beamc_xret` is no function entry,
and a packed resolver that returned gave it back (`xret`, a named premise: LV's `event`). -/
structure ResolverOk (P : WProg World) (st : Nat → MachEv.State World) (n : Nat) : Prop where
  thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
    P.tbl.thunkOf f.val = some .applyMfaPacked
  noEntry : P.prog.funcAt P.prog.xret = none
  xret : ∀ i, i < n → Resolved P st i → AtPacked P (st i) → (st (i + 1)).m.regs P.arch.retReg = P.prog.xret

/-- **No segment has a step at a folded check** (`folded` of `absorbedAt_of`). -/
theorem not_produced_of_fold {g : Nat} (T : TableOf P g) {s : MachEv.State World}
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize} {cond : beamc_core.mach.Cond} {l : U32}
    (hf : s.func = g) (hp : s.m.pc = ca.pos.val) (hr : ca.r = .Ok (.Goto q))
    (np : ca.pA.steps.val.length = ca.pB.steps.val.length) (ok' : CallOk (P.W g).p0 ca)
    (hop : ca.op = .Jcc cond l) : ¬ Produced P s := by
  subst hf
  rintro ⟨-, ci, hs, j, c, hj, hC, hpos, -⟩
  have I := T.inv ci hs
  obtain ⟨c', hc', o, -⟩ := I.get j _ (List.getElem?_eq_getElem hj)
  rw [hC] at hc'
  cases hc'
  have hfold : (∃ q', c.r = .Ok (.Goto q')) ∧ c.pA.steps.val.length = c.pB.steps.val.length := by
    by_cases hnh : ¬(2 ≤ ca.pos.val ∧ ca.pB.resolver_pos.val = ca.pos.val - 2 ∧
        mach_verify.segprod.resolver_handler_call_at ca.pB (P.W s.func).mf ca.pB.resolver_pos = ok true)
    · exact Call.fold_congr ok' (I.ok _ _ hC)
        (UScalar.eq_of_val_eq (hpos.trans hp)) hop hr np hnh
    · push_neg at hnh
      obtain ⟨h2, hrp, hres⟩ := hnh
      obtain ⟨-, h1, -, ho2, hprop, hstub⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
      have hpos' : c.pos = ca.pos := UScalar.eq_of_val_eq (hpos.trans hp)
      have hat : (P.W s.func).mf.ops.val[ca.pos.val]? = some (.Jcc .Eq h1) := by
        rw [show ca.pos.val = ca.pB.resolver_pos.val + 2 by omega]; exact ho2
      have heqJ := Option.some.inj ((ca.atOp.symm.trans hat).symm.trans (by rw [hop]))
      cases heqJ
      have hop' : c.op = .Jcc .Eq l := Option.some.inj (c.atOp.symm.trans (by rw [hpos']; exact hat))
      have rr : Rest ca.pB c.pB :=
        ⟨(I.ok _ _ hC).pb.2.ri.trans ok'.pb.2.ri.symm,
         (I.ok _ _ hC).pb.2.labelPos.trans ok'.pb.2.labelPos.symm,
         (I.ok _ _ hC).pb.2.isCut.trans ok'.pb.2.isCut.symm,
         (I.ok _ _ hC).pb.2.frame.trans ok'.pb.2.frame.symm⟩
      have e := ca.eq
      rw [hr, hop] at e
      have e' := c.eq
      rw [hop', hpos'] at e'
      rcases one_op_jcc_split e' with ⟨-, -, -, -, -, -, -, hc', -⟩ |
          ⟨hpA', -, -, -, -, -, -, -, -, -, i1, -, hr'⟩ | ⟨hj', -, -⟩
      · have hca : mach_verify.segprod.arith_check (alloc.vec.Vec.deref (P.W s.func).mf.ops)
            ca.pB.ri.cret ca.pos = ok true := by rwa [rr.ri] at hc'
        obtain ⟨-, -, hp1⟩ := one_op_jcc_arith e hca
        rcases past_check_cases hp1 with ⟨hb, -⟩ | ⟨-, hfalse⟩
        · rw [hprop] at hb; cases Result.ok_injective hb
        · cases hfalse
      · exact ⟨⟨i1, hr'⟩, by rw [hpA']⟩
      · have hst' : mach_verify.segprod.stub_at c.pB (P.W s.func).mf l = ok none := by
          rw [stub_at_congr rr]; exact hstub
        have hlen : c.pA.steps.val.length = c.pB.steps.val.length := by
          unfold mach_verify.segprod.jcc at hj'
          rw [hst'] at hj'; dsimp only at hj'
          obtain ⟨tp, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
          split at hj'
          · exact congrArg (fun x => x.steps.val.length) (congrArg (fun t => t.2.1) (Result.ok_injective hj')).symm
          · obtain ⟨⟨⟨p1, mf1⟩, fold⟩, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
            split at hj'
            · obtain ⟨⟨r1, p2⟩, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
              exact congrArg (fun x => x.steps.val.length) (congrArg (fun t => t.2.1) (Result.ok_injective hj')).symm
            · exact congrArg (fun x => x.steps.val.length) (congrArg (fun t => t.2.1) (Result.ok_injective hj')).symm
        exfalso
        cases o with
        | stepped hr' _ _ _ =>
          rw [hr'] at hj'
          unfold mach_verify.segprod.jcc at hj'
          rw [hst'] at hj'; dsimp only at hj'
          obtain ⟨tp, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
          split at hj'
          · cases congrArg Prod.fst (Result.ok_injective hj')
          · obtain ⟨⟨⟨p1, mf1⟩, fold⟩, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
            split at hj'
            · obtain ⟨⟨r1, p2⟩, -, hj'⟩ := (bind_eq_ok _ _ _).mp hj'
              cases congrArg Prod.fst (Result.ok_injective hj')
            · cases congrArg Prod.fst (Result.ok_injective hj')
        | inCall lo hb _ _ =>
          have := (List.getElem?_eq_some_iff.mp hb).1
          omega
  obtain ⟨⟨q', hg⟩, hlen⟩ := hfold
  cases o with
  | stepped hr' _ _ _ =>
    rw [hg] at hr'
    cases hr'
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

/-- **An absorbed `CallInd` comes back at the next op** (`indirect` of `absorbedAt_of`), where the resolver three
steps before it gave `xret` (`xr`; one that gave a function's entry goes there). -/
theorem indirect_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {i : Nat} (hin : InLen τ.len (i + 1))
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    (noEntry : P.prog.funcAt P.prog.xret = none)
    (xr : ∀ j, i = j + 3 → Resolved P τ.st j → (τ.st (j + 1)).m.regs P.arch.retReg = P.prog.xret)
    {g : Nat} (T : TableOf P g) {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {q : Usize} {reg : U8}
    {k : U32} (hf : (τ.st i).func = g) (hp : (τ.st i).m.pc = ca.pos.val) (hr : ca.r = .Ok (.Goto q))
    (ok' : CallOk (P.W g).p0 ca) (hop : ca.op = .CallInd reg k) :
    (τ.st (i + 1)).func = g ∧ (τ.st (i + 1)).m.pc = (τ.st i).m.pc + 1 := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨hreg, hne, hpos, hres⟩ := Call_callInd_resolver ca hr hop
  have hri : ca.pB.ri = (P.W g).p0.ri := ok'.pb.2.ri
  obtain ⟨op0, ho, hcall⟩ := ok'.res hne
  have o12 : ∃ l, (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 1]? = some (.CmpRI ca.pB.ri.cret 0#i32) ∧
      (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 2]? = some (.Jcc .Eq l) := by
    rcases hres with hres | hres
    · obtain ⟨l, -, o1, o2, -⟩ := resolver_ops hres; exact ⟨l, o1, o2⟩
    · obtain ⟨o1, l, -, o2, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
      exact ⟨l, o1, o2⟩
  obtain ⟨l, o1, o2⟩ := o12
  have o3 : (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 3]? = some (.CallInd ca.pB.ri.cret k) := by
    rw [← hpos, ca.atOp, hop, hreg]
  have hres0 : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf ca.pB.resolver_pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf ca.pB.resolver_pos = ok true := by
    rcases hres with hres | hres
    · exact .inl (resolver_call_at_congr ok'.pb.2 hres)
    · exact .inr (resolver_handler_call_at_congr ok'.pb.2 hres)
  rw [← at_] at hcall o1 o2 o3
  obtain ⟨cal, hcal, hcrs⟩ := ResolverOp.callee_of_resOp thunk ho hcall
  -- the run was at the resolver
  obtain ⟨j, rfl, f0, p0, ne⟩ := resolver_back h0 hz (hin.le (Nat.le_succ i))
    (edge_running (τ.step i hin)) hf (hp.trans hpos) (by simp [MachEv.AbiTable.calleeAt, o3])
    (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
  have hcr : ca.pB.ri.cret.val = P.arch.retReg := by rw [hri]; exact hP.cret g
  have ne' : (τ.st (j + 1)).m.regs P.arch.retReg ≠ 0 := by
    rw [hcr] at ne
    simpa using ne
  have rs : Resolved P τ.st j :=
    ⟨⟨⟨_, by rw [f0, p0]; exact hcal, hcrs⟩, ca.pB.resolver_pos, p0, .inl (by rw [f0]; exact hres0)⟩, ne'⟩
  have hx := xr j rfl rs
  -- the resolver returns to the compare
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' (by rw [f0, p0]; exact hcal)
    (τ.step j (hin.le (by omega)))
  unfold MachEv.RowSat at hrow
  obtain ⟨hresu, -⟩ := hrow
  rw [hP.next _ hcrs] at hresu
  obtain ⟨p1, f1, -⟩ := hresu
  rw [p0] at p1
  rw [f0] at f1
  -- the compare and the `Jcc` keep the registers
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [f1, p1]; exact o1)
    (τ.step (j + 1) (hin.le (by omega)))
  have f2 : (τ.st (j + 2)).func = g := by rw [e2]; exact f1
  have p2 : (τ.st (j + 2)).m.pc = ca.pB.resolver_pos.val + 2 := by
    rw [e2]
    simp [MState.adv, MState.setFlags, p1]
  have hcond : (τ.st (j + 2)).m.condition .Eq = some false := by
    rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hcr]
    simpa using ne'
  obtain ⟨-, e3⟩ := BeamcProofs.RouteB.E2.step_jccNot (by rw [f2, p2]; exact o2) hcond
    (τ.step (j + 2) (hin.le (by omega)))
  have hx3 : (τ.st (j + 3)).m.regs reg.val = P.prog.xret := by
    rw [hreg, hcr, e3]
    simp only [MState.adv]
    rw [e2]
    simp only [MState.adv, MState.setFlags]
    exact hx
  have hop3 : opOf P (τ.st (j + 3)) = some (.CallInd reg k) := by
    simp only [opOf]
    rw [hf, hp, at_, ca.atOp, hop]
  obtain ⟨a, b⟩ := indirect_of_xret (τ.step (j + 3) hin) hop3 hx3 noEntry
  exact ⟨a.trans hf, b⟩

/-- **`BoundaryOwes.absorbed`: an absorbed op whose step ends at no boundary** goes where the producer goes on, or is
an unwinding jump. It is no resolver's `CallInd`: the position past one is `AfterWindow`. -/
theorem absorbed_inside (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {n : Nat} (R : ResolverOk P τ.st n) {g : Nat} (T : TableOf P g) {i : Nat}
    (hin : InLen τ.len (i + 1)) (nb : ¬ B P τ.st (i + 1)) : AbsorbedAt P τ.st g i :=
  absorbedAt_of hin T.code T.below T.uniq
    (fun _ _ _ _ hf hp hr ok' hop => indirect_of hP h0 hz hin R.thunk R.noEntry
      (fun j e rs => (nb (.inr (.inr (.inl ⟨j, rs, .inl (by omega)⟩)))).elim) T hf hp hr ok' hop)
    (fun _ _ _ _ hf hp hr np ok' hop => not_produced_of_fold T hf hp hr np ok' hop)

/-- **After a tail resolver's `FrameExit` / `TailJmpInd`** the run is at a boundary. -/
theorem tail_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {k : Nat} (hin : InLen τ.len (k + 1)) {g : Nat}
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (hf : (τ.st k).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (ok' : CallOk (P.W g).p0 c) {d : I64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (tl : TailAt (P.W g) c (τ.st k) d y) :
    B P τ.st (k + 1) := by
  obtain ⟨tr, hpos⟩ := tl
  have ht1 := tailRes_mfa tr
  have ht0 : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf c.pos = ok true :=
    (tail_mfa_at_congr ok'.pb.2 _ _).symm.trans ht1
  obtain ⟨cal, hcal, hcr⟩ := ResolverOp.callee_of_resOp thunk tr.2.1
    (show P.prog.opAt g c.pos.val = some c.op by simp [MachEv.Prog.opAt, code, c.atOp])
  exact after_tail hP h0 hz hin code hf hcal hcr ht0
    (hpos.imp (fun h => h.2.1) fun h => h.2.1)

variable {σ0 : State World}

/-- **`BoundaryOwes.tail`** of a followed run. -/
theorem tail_owed (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ)
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {n : Nat} (hin : InLen τ.len n)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    (func : ∀ g, g < P.nfun → (P.X g).func = g)
    (code : ∀ g, g < P.nfun → P.prog.funcs[g]? = some (P.W g).mf.ops.val) :
    ∀ k, k < n → B P τ.st k → ∀ g pin ci y,
      OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (τ.st k) d y →
        B P τ.st (k + 1) := by
  intro k hk _ g pin ci y h c d hc tl
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, -, -, -, -, -, -, -, hb⟩ := h
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨hf, hs, _, _, -, I, -⟩ := hpcT
  exact tail_of hP h0 hz (hin.le hk) thunk (code g hg) (hf.trans (func g hg)) (I.ok _ _ hc) tl

/-- **`BoundaryOwes` without MACRO-FACTS' two**: left are EMPTY-STEPS' `moved` and `notEdge`. -/
theorem boundaryOwes_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ)
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {n : Nat} (hin : InLen τ.len n) (R : ResolverOk P τ.st n)
    (func : ∀ g, g < P.nfun → (P.X g).func = g) (T : ∀ g, g < P.nfun → TableOf P g)
    (moved : ∀ k, k ≤ n → B P τ.st k → ∀ g pin ci y,
      OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
      ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l)
    (notEdge : ∀ k, k ≤ n → B P τ.st k → ∀ g pin ci y,
      OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st k) d y) :
    BeamcProofs.RouteB.Checker.WalkPos.BoundaryOwes F n where
  absorbed g hg _ hi nb := absorbed_inside hP h0 hz R (T g hg) (hin.le hi) nb
  moved := moved
  notEdge := notEdge
  tail := tail_owed hP F h0 hz hin R.thunk func fun g hg => (T g hg).code

end BeamcProofs.RouteB.Checker.AbsorbedOf
