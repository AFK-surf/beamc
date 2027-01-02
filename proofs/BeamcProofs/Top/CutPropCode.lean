import BeamcProofs.RouteB.Checker.OwnCheck
import BeamcProofs.RouteB.Checker.PropCodeOf
import BeamcProofs.Top.CutCallNt

/-!
# The code after every raise and call of an accepted program (RAISE-PROP-CODE, CALL-PROP-CHECK, P4)

`PropCodeOf` for `CutProg.wprog` of an accepted `check_program_cut`, with no premise but `exists_data`'s:

* `raise_code`: after a `CallRt Raise` the producer has a call at (`RaiseClause.RaiseSite.prop`);
* `call_code`: after a call of a compiled function, a `PropSite`, or the callee raises nothing (`callers`);
  `ind_code`: after a `CallInd`, a `PropSite`;
* `bif_code`: after a direct builtin call whose exception the code does not check itself (`LocalCheck`)
  (`RtcallClause.BifSite.prop`);
* `resolver_code`: after a packed resolver's call (`RtcallClause.ResolverSite.prop`);
* `send_code`: after a `CallRt Send` (`RtOutSend.SendCode`).

Where a check follows, the `CheckAt` it is comes with it, for `RetSiteOf.retSite_of` and `not_stepAt_check`. Each code
is at most three ops longer than its function's.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutPropCode

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode PropSite Loads)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CheckFollows (eqTarget_inv excValue_call isCmp_inv)
open BeamcProofs.RouteB.Checker.EventAt (packed_val)
open BeamcProofs.RouteB.Checker.MacroBounds (LocalCheck)
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.NtOfCallProp (NtIn)
open BeamcProofs.RouteB.Checker.PropCodeOf
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt exc_nonValue packed_ok)
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Top.CutCallNt
open BeamcProofs.Top.CutCallProp
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData} {nt : Slice Bool} {cret : U8}

theorem reserved_bif : reservedThunk (2 ^ 32 - 5) = some .bifDirect := rfl

theorem reserved_packed : reservedThunk (2 ^ 32 - 4) = some .applyMfaPacked := rfl

/-- `CodeFacts` of every function. -/
theorem codeFacts_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) :
    E.prog.funcs[g]? = some (W g).mf.ops.val ∧ CodeFacts E.arch E.prog g (W g).p0 (W g).mf := by
  have hmf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have code := ops_of L hmf
  obtain ⟨below, uniq⟩ := labels_of st hmf
  obtain ⟨x, a⟩ := st.acc_some hmf
  refine ⟨code, lp_of (A.acc g hg) (A.calls g hg), below, uniq, by rw [L.arch]; exact A.cret g, fun j f hf => ?_,
    fun j l h => st.jumpLabel (progIn_of L) g _ j l code h⟩
  obtain ⟨h0, -, -, h1, -⟩ := a.frameOp (.inr hf)
  refine ⟨?_, h0⟩
  rw [L.frame g, hmf]
  exact h1

/-- **After a `CallRt Raise`** the producer has a call at. -/
theorem raise_code (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .Raise n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ ops[c.pos.val + 1]? = some (.Jmp l) := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨l, h1, h2⟩ := raise_jmp c hop fun e he => X.noErr ci hci j c e hC he
  rw [prop_block_congr ((X.inv ci hci).lp j c hC).2] at h2
  obtain ⟨pcs, h3, h4, h5⟩ := jmp_code F h1 h2
  exact ⟨_, pcs, l, h3, code, h4, h5, h1⟩

/-- The producer's return register is the selected program's. -/
theorem cret_of (A : ProgData low mach' certs sigs E p t D W) (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat}
    (hg : g < mach'.functions.val.length) : (W g).p0.ri.cret = cret := by
  obtain ⟨ri, h1, h2⟩ := (A.calls g hg).ri
  obtain ⟨ri', h1', h3⟩ := C.reg
  have e : ri = ri' := Result.ok_injective (h1.symm.trans h1')
  rw [regsOf_cret h2, e, h3]

/-- The error trampoline of `tramp_shape_at`: `l_rerr` holds `MovRI r0, TNV; Jmp l_chk`. -/
private theorem trampShapeAt_rerr {ops : Slice beamc_core.mach.MachOp} {labels : Slice Usize}
    {r0 cret : U8} {pos : Usize}
    (h : mach_verify.segprod.tramp_shape_at ops labels r0 cret pos = ok true) :
    ∃ (l_rerr l_chk : U32) (at_ : Usize),
      l_chk ≠ opt_verify.seg.NONE ∧
      ops.val[pos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
      ops.val[pos.val + 4]? = some (.Label l_chk) ∧
      (∃ op5, ops.val[pos.val + 5]? = some op5 ∧
        mach_verify.segprod.is_cmp_value op5 r0 abi.TERM_THE_NON_VALUE = ok true) ∧
      labels.val[l_rerr.val]? = some at_ ∧
      at_.val + 2 < ops.val.length ∧
      (∃ op7, ops.val[at_.val + 1]? = some op7 ∧
        mach_verify.segprod.is_mov_value op7 r0 abi.TERM_THE_NON_VALUE = ok true) ∧
      (∃ op8, ops.val[at_.val + 2]? = some op8 ∧
        mach_verify.segprod.jmp_target op8 = ok l_chk) := by
  unfold mach_verify.segprod.tramp_shape_at at h
  obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge : i6 ≥ Slice.len ops
  · rw [if_pos hge] at h; cases Result.ok_injective h
  rw [if_neg hge] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b0, hb0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b0 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨l_rerr, hl_rerr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hnr : l_rerr = opt_verify.seg.NONE
  · rw [if_pos hnr] at h; cases Result.ok_injective h
  rw [if_neg hnr] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b2 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i4, hi4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, hmo4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨l_chk, hl_chk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hnc : l_chk = opt_verify.seg.NONE
  · rw [if_pos hnc] at h; cases Result.ok_injective h
  rw [if_neg hnc] at h
  obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, hmo5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b3 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨target, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hnt : target = opt_verify.seg.NONE
  · rw [if_pos hnt] at h; cases Result.ok_injective h
  rw [if_neg hnt] at h
  obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b4 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i7, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi7_eq : i7 = UScalar.cast .Usize l_rerr := by simpa using (Result.ok_injective hi7).symm
  subst hi7_eq
  by_cases hge_l : UScalar.cast .Usize l_rerr ≥ Slice.len labels
  · rw [if_pos hge_l] at h; cases Result.ok_injective h
  rw [if_neg hge_l] at h
  obtain ⟨i9, hi9, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi9_eq : i9 = UScalar.cast .Usize l_rerr := by simpa using (Result.ok_injective hi9).symm
  subst hi9_eq
  obtain ⟨at_, hat, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hge_a : at_ ≥ Slice.len ops
  · rw [if_pos hge_a] at h; cases Result.ok_injective h
  rw [if_neg hge_a] at h
  obtain ⟨i11, hi11, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hge11 : i11 ≥ Slice.len ops
  · rw [if_pos hge11] at h; cases Result.ok_injective h
  rw [if_neg hge11] at h
  obtain ⟨i13, hi13, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨mo7, hmo7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b5, hb5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b5 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨mo8, hmo8, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨j14, hj14, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have ej : j14 = l_chk := by
    have := Result.ok_injective h; simpa using this
  have add_v : ∀ {a b c : Usize}, a + b = ok c → c.val = a.val + b.val := fun {a b c} hab => by
    have e := UScalar.add_equiv a b; rw [hab] at e; exact e.2.1
  have sget : ∀ {α : Type} {s : Slice α} {i : Usize} {x : α},
      Slice.index_usize s i = ok x → s.val[i.val]? = some x := fun h => by
    obtain ⟨lt, eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
    rw [List.getElem?_eq_getElem lt, eq]
  have e2 := eqTarget_inv hl_rerr (by intro e; exact hnr (by simpa [opt_verify.seg.NONE, ssa_sym.sym.NONE] using e))
  have e4 : mo4 = .Label l_chk := by
    cases mo4 <;> unfold mach_verify.segprod.bound_label at hl_chk <;> simp at hl_chk
    · exact congrArg beamc_core.mach.MachOp.Label hl_chk
    all_goals exact absurd hl_chk.symm hnc
  have hu32 : (UScalar.cast .Usize l_rerr).val = l_rerr.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  refine ⟨l_rerr, l_chk, at_, hnc,
    by rw [show pos.val + 2 = i2.val from (add_v hi2).symm, sget hmo2, e2],
    by rw [show pos.val + 4 = i4.val from (add_v hi4).symm, sget hmo4, e4],
    ⟨mo5, by rw [show pos.val + 5 = i5.val from (add_v hi5).symm, sget hmo5], hb3⟩,
    by rw [← hu32]; exact sget hat,
    by have hv11 := add_v hi11; scalar_tac,
    ⟨mo7, by rw [show at_.val + 1 = i13.val from (add_v hi13).symm, sget hmo7], hb5⟩,
    ⟨mo8, by rw [show at_.val + 2 = i11.val from (add_v hi11).symm, sget hmo8], ej ▸ hj14⟩⟩

/-- **A `tramp_shape_at` error label is not a `prop_block`**: `MovRI r0, TNV; Jmp l_chk` leads to `CmpRI r0, TNV`, not `Ret`. -/
private theorem not_propBlock_of_trampShapeAt {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {r0 : U8} {pos : Usize}
    {l_rerr l_chk : U32} {at_ : Usize}
    (hl_chk_ne : l_chk ≠ opt_verify.seg.NONE)
    (h4 : mf.ops.val[pos.val + 4]? = some (.Label l_chk))
    (h5 : ∃ op5, mf.ops.val[pos.val + 5]? = some op5 ∧
      mach_verify.segprod.is_cmp_value op5 r0 abi.TERM_THE_NON_VALUE = ok true)
    (hpos_rerr : p.label_pos.val[l_rerr.val]? = some at_)
    (hpos_chk : ∀ (t : Usize), p.label_pos.val[l_chk.val]? = some t → t.val = pos.val + 4)
    (hat : at_.val + 2 < mf.ops.val.length)
    (h7 : ∃ op7, mf.ops.val[at_.val + 1]? = some op7 ∧
      mach_verify.segprod.is_mov_value op7 r0 abi.TERM_THE_NON_VALUE = ok true)
    (h8 : ∃ op8, mf.ops.val[at_.val + 2]? = some op8 ∧
      mach_verify.segprod.jmp_target op8 = ok l_chk) :
    mach_verify.segprod.prop_block p mf l_rerr ≠ ok true := by
  intro hp
  have hcast : ∀ (u : U32), (UScalar.cast .Usize u).val = u.val := fun u =>
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlen_r : l_rerr.val < p.label_pos.val.length := (List.getElem?_eq_some_iff.mp hpos_rerr).1
  unfold mach_verify.segprod.prop_block at hp
  obtain ⟨i0, hi0, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  have hi0_eq : i0 = UScalar.cast .Usize l_rerr := by simpa using (Result.ok_injective hi0).symm
  subst hi0_eq
  dsimp only at hp
  have hlt_r : UScalar.cast .Usize l_rerr < alloc.vec.Vec.len p.label_pos := by
    change (UScalar.cast .Usize l_rerr).val < p.label_pos.val.length; rw [hcast]; exact hlen_r
  rw [if_pos hlt_r] at hp
  obtain ⟨at', hat', hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  obtain ⟨i0', hi0', hat'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hat'
  have hi0'_eq : i0' = UScalar.cast .Usize l_rerr := by simpa using (Result.ok_injective hi0').symm
  subst hi0'_eq
  obtain ⟨_, eq_at'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hat'
  have hat_eq : at' = at_ := by
    have hget : p.label_pos.val[l_rerr.val]? = some at' := by
      have hl' : (UScalar.cast .Usize l_rerr).val < p.label_pos.val.length := by rw [hcast]; exact hlen_r
      rw [← hcast l_rerr, List.getElem?_eq_getElem hl', eq_at']
    exact Option.some.inj (hget.symm.trans hpos_rerr)
  rw [hat_eq] at hp
  have hne_no : at_ ≠ mach_verify.segprod.NOPOS := by
    intro e; rw [e] at hat
    have : mach_verify.segprod.NOPOS.val = Usize.max := by
      unfold mach_verify.segprod.NOPOS; simp [Usize.max]
    scalar_tac
  rw [if_neg (by simpa [bne] using hne_no)] at hp
  obtain ⟨i1, hi1, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  have hi1v : i1.val = at_.val + 1 := by
    have e := UScalar.add_equiv at_ 1#usize; rw [hi1] at e; exact e.2.1
  unfold mach_verify.segprod.prop_from at hp
  obtain ⟨st, hst, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  have hst3 : st = 3#u8 := by simpa using Result.ok_injective hp
  subst hst3
  -- step 1: `at_ + 1` is `MovRI r0, TNV`
  obtain ⟨op7, hop7, hmov⟩ := h7
  have hmo7 : op7 = .MovRI r0 abi.TERM_THE_NON_VALUE := by
    cases op7 <;> unfold mach_verify.segprod.is_mov_value at hmov <;> simp at hmov
    rw [hmov.1, hmov.2]
  subst hmo7
  -- step 2: `at_ + 2` is `Jmp l_chk`
  obtain ⟨op8, hop8, hjmp⟩ := h8
  have hmo8 : op8 = .Jmp l_chk := by
    cases op8 <;> unfold mach_verify.segprod.jmp_target at hjmp
    · exact absurd (Result.ok_injective hjmp).symm hl_chk_ne
    all_goals first | exact congrArg beamc_core.mach.MachOp.Jmp (Result.ok_injective hjmp) | exact absurd (Result.ok_injective hjmp).symm hl_chk_ne
  subst hmo8
  -- step 3: `pos + 5` is `CmpRI r0, TNV`
  obtain ⟨op5, hop5, hcmp⟩ := h5
  have hmo5 : ∃ imm, op5 = .CmpRI r0 imm := by
    cases op5 <;> unfold mach_verify.segprod.is_cmp_value at hcmp <;> simp at hcmp
    rename_i a imm
    by_cases ha : a = r0
    · exact ⟨imm, by rw [ha]⟩
    · rw [if_neg ha] at hcmp; cases Result.ok_injective hcmp
  obtain ⟨imm5, rfl⟩ := hmo5
  -- helper: `state = 4#u8` exits `prop_from_loop` with `4#u8`
  have loop_four : ∀ (ix : Usize) (hp' : Bool),
      mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1 p.ri.sp
        p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps
        p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret 4#u8 ix hp' = ok 4#u8 := by
    intro ix hp'
    unfold mach_verify.segprod.prop_from_loop
    rw [loop.eq_1]
    unfold mach_verify.segprod.prop_from_loop.body
    simp
  have idx_eq : ∀ {j : Usize} {op : beamc_core.mach.MachOp}, mf.ops.val[j.val]? = some op →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops j = ok op := by
    intro j op hj
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hj]
  -- unfold step 1 (`at_ + 1`)
  unfold mach_verify.segprod.prop_from_loop at hst
  rw [loop.eq_1] at hst
  unfold mach_verify.segprod.prop_from_loop.body at hst
  dsimp only at hst
  have hlt1 : i1 < alloc.vec.Vec.len mf.ops := by change i1.val < mf.ops.val.length; omega
  rw [if_pos (by decide : (0#u8 : U8) < 3#u8), if_pos hlt1,
    idx_eq (by rw [hi1v]; exact hop7)] at hst
  simp only [Std.bind_ok, ite_true] at hst
  by_cases hrc : r0 = p.ri.cret
  swap
  · rw [if_neg hrc] at hst
    simp only [Std.bind_ok] at hst
    obtain ⟨i2, -, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
    dsimp only at hst
    rw [show loop (fun (state1, i11, hopped1) => mach_verify.segprod.prop_from_loop.body
        p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1 p.ri.sp p.ri.ctx p.ri.reds
        p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps p.ends
        p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret state1 i11 hopped1)
      (4#u8, i2, false) = ok 4#u8 from loop_four i2 false] at hst
    cases Result.ok_injective hst
  rw [if_pos hrc] at hst
  have hst1 : ∃ s1 : U8, (s1 = 1#u8 ∨ s1 = 2#u8) ∧
      ∃ i2 : Usize, i2.val = at_.val + 2 ∧
        mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1 p.ri.sp
          p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps
          p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret s1 i2 false = ok 3#u8 := by
    cases hso : core.option.Option.is_some p.frame with
    | true =>
      rw [hso, if_pos rfl] at hst
      simp only [Std.bind_ok] at hst
      obtain ⟨r1, hr1, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
      obtain ⟨i2, hi2, hr1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr1
      have := Result.ok_injective hr1; subst this
      have hv2 : i2.val = at_.val + 2 := by
        have e := UScalar.add_equiv i1 1#usize; rw [hi2] at e; dsimp only at e; omega
      exact ⟨1#u8, .inl rfl, i2, hv2, by unfold mach_verify.segprod.prop_from_loop; exact hst⟩
    | false =>
      rw [hso, if_neg (by decide)] at hst
      simp only [Std.bind_ok] at hst
      obtain ⟨r1, hr1, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
      obtain ⟨i2, hi2, hr1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr1
      have := Result.ok_injective hr1; subst this
      have hv2 : i2.val = at_.val + 2 := by
        have e := UScalar.add_equiv i1 1#usize; rw [hi2] at e; dsimp only at e; omega
      exact ⟨2#u8, .inr rfl, i2, hv2, by unfold mach_verify.segprod.prop_from_loop; exact hst⟩
  obtain ⟨s1, hs1, i2, hi2v, hst⟩ := hst1
  have hs1_lt : s1 < 3#u8 := by rcases hs1 with rfl | rfl <;> decide
  have hs1_gt : s1 > 0#u8 := by rcases hs1 with rfl | rfl <;> decide
  -- unfold step 2 (`at_ + 2`: `Jmp l_chk`)
  unfold mach_verify.segprod.prop_from_loop at hst
  rw [loop.eq_1] at hst
  unfold mach_verify.segprod.prop_from_loop.body at hst
  dsimp only at hst
  have hlt2 : i2 < alloc.vec.Vec.len mf.ops := by change i2.val < mf.ops.val.length; omega
  rw [if_pos hs1_lt, if_pos hlt2, idx_eq (by rw [hi2v]; exact hop8)] at hst
  simp only [Std.bind_ok, Bool.false_eq_true, ite_false, if_pos hs1_gt] at hst
  obtain ⟨r2, hr2, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
  obtain ⟨i13, hi13, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
  have hi13_eq : i13 = UScalar.cast .Usize l_chk := by simpa using (Result.ok_injective hi13).symm
  subst hi13_eq
  split at hr2
  · obtain ⟨i15, hi15, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
    have hi15_eq : i15 = UScalar.cast .Usize l_chk := by simpa using (Result.ok_injective hi15).symm
    subst hi15_eq
    obtain ⟨t, ht, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
    obtain ⟨lt_t, eq_t⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
    have hpt : p.label_pos.val[l_chk.val]? = some t := by
      rw [← hcast l_chk, List.getElem?_eq_getElem lt_t, eq_t]
    have htv : t.val = pos.val + 4 := hpos_chk t hpt
    split at hr2
    · split at hr2
      · split at hr2
        · simp only [Std.bind_ok] at hr2
          have := Result.ok_injective hr2; subst this
          -- unfold step 3 (`t = pos + 4`: `Label l_chk`)
          rw [loop.eq_1] at hst
          unfold mach_verify.segprod.prop_from_loop.body at hst
          dsimp only at hst
          have hlt4 : t < alloc.vec.Vec.len mf.ops := by
            change t.val < mf.ops.val.length; rw [htv]; exact (List.getElem?_eq_some_iff.mp h4).1
          rw [if_pos hs1_lt, if_pos hlt4, idx_eq (by rw [htv]; exact h4)] at hst
          simp only [Std.bind_ok] at hst
          obtain ⟨r3, hr3, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
          obtain ⟨co, -, hr3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr3
          split at hr3
          · simp only [Std.bind_ok] at hr3
            obtain ⟨i4, -, hr3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr3
            have := Result.ok_injective hr3; subst this
            rw [show loop _ (4#u8, i4, true) = ok 4#u8 from loop_four i4 true] at hst
            cases Result.ok_injective hst
          · simp only [Std.bind_ok] at hr3
            obtain ⟨i4, hi4, hr3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr3
            have hi4v : i4.val = pos.val + 5 := by
              have e := UScalar.add_equiv t 1#usize; rw [hi4] at e; dsimp only at e; omega
            have := Result.ok_injective hr3; subst this
            -- unfold step 4 (`pos + 5`: `CmpRI r0 imm5`)
            rw [loop.eq_1] at hst
            unfold mach_verify.segprod.prop_from_loop.body at hst
            dsimp only at hst
            have hlt5 : i4 < alloc.vec.Vec.len mf.ops := by
              change i4.val < mf.ops.val.length; rw [hi4v]; exact (List.getElem?_eq_some_iff.mp hop5).1
            rw [if_pos hs1_lt, if_pos hlt5, idx_eq (by rw [hi4v]; exact hop5)] at hst
            simp only [Std.bind_ok] at hst
            obtain ⟨r4, hr4, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
            obtain ⟨i5, -, hr4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr4
            have := Result.ok_injective hr4; subst this
            rw [show loop _ (4#u8, i5, true) = ok 4#u8 from loop_four i5 true] at hst
            cases Result.ok_injective hst
        · obtain ⟨i3, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
          have := Result.ok_injective hr2; subst this
          rw [show loop _ (4#u8, i3, false) = ok 4#u8 from loop_four i3 false] at hst
          cases Result.ok_injective hst
      · obtain ⟨i3, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
        have := Result.ok_injective hr2; subst this
        rw [show loop _ (4#u8, i3, false) = ok 4#u8 from loop_four i3 false] at hst
        cases Result.ok_injective hst
    · obtain ⟨i3, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
      have := Result.ok_injective hr2; subst this
      rw [show loop _ (4#u8, i3, false) = ok 4#u8 from loop_four i3 false] at hst
      cases Result.ok_injective hst
  · obtain ⟨i3, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
    have := Result.ok_injective hr2; subst this
    rw [show loop _ (4#u8, i3, false) = ok 4#u8 from loop_four i3 false] at hst
    cases Result.ok_injective hst

/-- **After a direct call** of an accepted program: the callee raises nothing (it is in `nt`); or it is
`call_bif_direct` and the answer is returned as it is; or its check follows. `own`: the function does not check the
call's exception itself (`own_checked`, U1). -/
theorem direct_code (rd : RunData) (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {f n : U32}
    (hop : E.prog.opAt g pc = some (.CallFunc f n))
    (own : f.val ≠ 2 ^ 32 - 4 → ¬ LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc)
    (hnotr : f.val = 2 ^ 32 - 4 →
      (∀ (r : U8) (ni l_chk : U32),
        E.prog.opAt g (pc + 3) = some (.CallInd r ni) → E.prog.opAt g (pc + 4) ≠ some (.Label l_chk)) ∨
      ∃ l, (W g).mf.ops.val[pc + 2]? = some (.Jcc .Eq l) ∧
        mach_verify.segprod.prop_block (W g).p0 (W g).mf l = ok true) :
    NtIn nt f.val ∨ ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), E.prog.funcs[g]? = some ops ∧
      pcs.length ≤ 3 * ops.length + 3 ∧ PropCode E.arch E.prog g ops pcs ∧ pcs[0]? = some (pc + 1) ∧
      ((f.val = 2 ^ 32 - 5 ∧ (∀ c l, ops[pc + 1]? ≠ some (.Jcc c l)) ∧
          ∀ r imm, ops[pc + 1]? ≠ some (.CmpRI r imm)) ∨
        ((∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧ Loads ops pcs 0 ∧
          ∃ (r : U8) (imm : I32), ops[pc + 1]? = some (.CmpRI r imm) ∧
            ((f.val = 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = 0) ∨
              (f.val ≠ 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = MachEv.theNonValue)))) := by
  have st := progStruct_of_cut h
  obtain ⟨mf, hmf, ho⟩ := codeOf (p := p) (t := t) (D := D) (W := W) (rd := rd) L g pc _ hop
  have hg := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have em : (W g).mf = mf := (A.mf g hg).trans (Option.some.inj ((A.acc g hg).mf.symm.trans hmf))
  obtain ⟨lf, mf', labels, arg1, arg2, r0, _, hlf, hmf', hlab, hall⟩ := C.checked g hg
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall pc (List.getElem?_eq_some_iff.mp ho).1
  -- the producer's check
  have checked : (∃ l, CheckAt (W g).p0 (W g).mf q l) →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), E.prog.funcs[g]? = some ops ∧
      pcs.length ≤ 3 * ops.length + 3 ∧ PropCode E.arch E.prog g ops pcs ∧ pcs[0]? = some (q.val + 1) ∧
      ((f.val = 2 ^ 32 - 5 ∧ (∀ c l, ops[q.val + 1]? ≠ some (.Jcc c l)) ∧
          ∀ r imm, ops[q.val + 1]? ≠ some (.CmpRI r imm)) ∨
        ((∃ (q' : Usize) (l : U32), q'.val = q.val ∧ CheckAt (W g).p0 (W g).mf q' l) ∧ Loads ops pcs 0 ∧
          ∃ (r : U8) (imm : I32), ops[q.val + 1]? = some (.CmpRI r imm) ∧
            ((f.val = 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = 0) ∨
              (f.val ≠ 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = MachEv.theNonValue)))) := by
    rintro ⟨l, K⟩
    rw [← em] at ho
    obtain ⟨pcs, imm, h2, h3, h4, h5, h6, h7⟩ := check_code F K ho
    refine ⟨_, pcs, code, h2, h3, h4, .inr ⟨⟨q, l, rfl, K⟩, h5, _, imm, h6, ?_⟩⟩
    rcases h7 with ⟨e, h7⟩ | ⟨e, h7⟩
    · exact .inl ⟨by have := packed_val e; omega, h7⟩
    · refine .inr ⟨fun e' => e ?_, h7⟩
      obtain ⟨f0, hf0⟩ := packed_ok
      rw [hf0]
      exact congrArg ok (UScalar.eq_of_val_eq (by have := packed_val hf0; omega))
  rcases callFunc_inv hq ho with h1 | h1 | ⟨v, hv, h1⟩ | h1 | h1
  · exact .inl h1
  · obtain ⟨⟨f', n', ho', hb⟩, hl⟩ := returnedAsIs_inv h1
    rw [deref_val] at ho' hl
    rw [ho] at ho'
    cases ho'
    rw [← em] at hl
    obtain ⟨pcs, h2, h3, h4, h5, h6⟩ := tail_code F hl
    exact .inr ⟨_, pcs, code, h2, h3, h4, .inl ⟨(thunk_bifDirect hb).1, h5, h6⟩⟩
  · exact .inr (checked (checkAt_of st A C hlf hmf hlab (fun _ _ => excValue_call ho hv) h1).2)
  · -- the function checks the call itself: not so, or its check leads to a propagation block
    obtain ⟨⟨f', n', ho', hfk⟩, op1, op2, l, o1, o2, hc, hl, ne, -⟩ := ownChecked_inv h1
    rw [deref_val] at ho' o1 o2
    rw [ho] at ho'
    cases ho'
    have hne4 : f.val ≠ 2 ^ 32 - 4 := by
      rcases hfk with hb | hlt
      · have := (thunk_bifDirect hb).1; omega
      · omega
    have hN : ssa_sym.sym.NONE = opt_verify.seg.NONE := by
      unfold opt_verify.seg.NONE ssa_sym.sym.NONE
      rfl
    obtain rfl := eqTarget_inv hl (hN ▸ ne)
    have cr := cret_of A C hg
    have at_ : mach_verify.segprod.own_check_at (alloc.vec.Vec.deref mf.ops) cret q = ok true := by
      have h := h1
      unfold mach_verify.segprod.own_checked at h
      obtain ⟨mo, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b with
      | false =>
        rw [if_neg (by decide)] at h
        obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1 with
        | false => simp at h
        | true =>
          rw [if_pos rfl] at h
          obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases b2 with
          | false => simp at h
          | true => exact hb2
      | true =>
        rw [if_pos rfl] at h
        obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1 with
        | false => simp at h
        | true => exact hb1
    have hp : mach_verify.segprod.prop_block (W g).p0 (W g).mf l = ok true := by
      by_contra hn
      refine own hne4 (.inl ⟨q, l, rfl, ?_, ?_, hn⟩)
      · change mach_verify.segprod.own_check_at (alloc.vec.Vec.deref (W g).mf.ops) (W g).p0.ri.cret q = ok true
        rw [em, cr]
        exact at_
      · change (W g).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l)
        rw [em]
        exact o2
    obtain ⟨imm, rfl, hi⟩ := isCmp_inv hc
    have hv : mach_verify.segprod.exc_value (.CallFunc f n) = ok (some abi.TERM_THE_NON_VALUE) := by
      obtain ⟨t0, ht0⟩ := packed_ok
      have hne : f ≠ t0 := by
        rintro rfl
        have h2 := packed_val ht0
        omega
      unfold mach_verify.segprod.exc_value
      simp [ht0, hne]
    refine .inr (checked ⟨l, hp, by rw [em]; exact o2, imm, _, by rw [em, cr]; exact o1, hi, fun _ _ _ => ?_⟩)
    rw [em]
    exact excValue_call ho hv
  · exfalso
    unfold mach_verify.segprod.tramp_checked at h1
    obtain ⟨b, hb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    cases b with
    | true =>
      obtain ⟨f', _, ni, _, l_chk, _, hf', h0, -, -, h3, h4, -⟩ := trampShapeAt_inv hb
      rw [deref_val, ho] at h0
      cases h0
      have hfp : f.val = 2 ^ 32 - 4 := by
        have := BeamcProofs.RouteB.Checker.EventAt.packed_val hf'; omega
      rw [deref_val] at h3 h4
      have ho3 : E.prog.opAt g (q.val + 3) = some (.CallInd cret ni) := by
        simp [MachEv.Prog.opAt, ops_of L hmf, h3]
      have ho4 : E.prog.opAt g (q.val + 4) = some (.Label l_chk) := by
        simp [MachEv.Prog.opAt, ops_of L hmf, h4]
      rcases hnotr hfp with hno | ⟨lp, hlp, hpb⟩
      · exact hno cret ni l_chk ho3 ho4
      · obtain ⟨l_rerr, l_chk', at_, hl_chk_ne, h2', h4', h5', hat', hatlt, h7', h8'⟩ := trampShapeAt_rerr hb
        rw [deref_val] at h2' h4' h5' hat' hatlt h7' h8'
        have el : lp = l_rerr := by
          rw [em] at hlp; cases hlp.symm.trans h2'; rfl
        subst el
        have heq_lab := BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan (em.symm ▸ hlab) (A.calls g hg).scan
        have hpos_rerr : (W g).p0.label_pos.val[lp.val]? = some at_ := heq_lab lp at_ hat'
        have hpos_chk : ∀ (t : Usize), (W g).p0.label_pos.val[l_chk'.val]? = some t → t.val = q.val + 4 := by
          intro t ht
          obtain ⟨nl, n1, t0, y, hnl, hn1, hres, hloop, hy2, hlp⟩ := (A.calls g hg).scan
          have htbl := BeamcProofs.RouteB.Checker.LabelTables.scan_table hres hloop hy2
          have hlt_c : l_chk'.val < nl.val := by
            have hb_chk := F.below (q.val + 4) l_chk' (by rw [em]; exact h4')
            exact Nat.lt_of_lt_of_le hb_chk hnl
          have hty : y.1.val[l_chk'.val]? = some t := by rw [← hlp l_chk'.val hlt_c]; exact ht
          have hlast := htbl.2 l_chk'.val t hty
          rcases hlast with ⟨_, ⟨l', hl', heq'⟩, _⟩ | ⟨_, hno⟩
          · have heql : l' = l_chk' := UScalar.eq_of_val_eq heq'
            subst l'
            exact F.uniq l_chk' t.val (q.val + 4) hl' (by rw [em]; exact h4')
          · exact absurd rfl (hno (q.val + 4) l_chk' (Nat.zero_le _) (by rw [em]; exact (List.getElem?_eq_some_iff.mp h4').1) (by rw [em]; exact h4'))
        exact not_propBlock_of_trampShapeAt hl_chk_ne (by rw [em]; exact h4')
          (by rw [em]; exact h5') hpos_rerr hpos_chk (by rw [em]; exact hatlt)
          (by rw [em]; exact h7') (by rw [em]; exact h8') hpb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      split at h1
      · obtain ⟨i, hi, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv h1
        have hi3 : i.val + 3 = q.val := by
          have e := UScalar.sub_equiv q 3#usize; rw [hi] at e; exact e.2.1.symm
        rw [hi3, deref_val, ho] at h3
        cases h3
      · simp at h1

section
variable (rd)

/-- The program's thunks are the reserved ids. -/
theorem thunkOf_eq (L : LinkedX86 E mach') (f : Nat) :
    (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f = reservedThunk f := by
  obtain ⟨unpack, exportOf, htbl⟩ := L.tbl
  show E.tbl.thunkOf f = _
  rw [htbl]
  rfl

/-- **After a call of a compiled function** its check follows, a `PropSite` of the frame the call pushes, or the callee
raises nothing. -/
theorem call_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {f n : U32}
    (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = none) :
    NtIn nt f.val ∨
      LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc ∨
      (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ ops, (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L', L' ≤ 3 * ops.length + 3 ∧
          PropSite (wprog E p t mach'.functions.val.length D W rd).arch
            (wprog E p t mach'.functions.val.length D W rd).prog L' fr := by
  rw [thunkOf_eq rd L] at hf
  by_cases hlc : LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc
  · exact .inr (.inl hlc)
  rcases direct_code rd h L A C hop (fun _ => hlc) (fun e => .inl (fun _ _ _ => by rw [e, reserved_packed] at hf; cases hf)) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, -, r, imm, h5, ⟨e, -⟩ | ⟨-, h6⟩⟩⟩
  · exact .inl h1
  · rw [e, reserved_bif] at hf
    cases hf
  · rw [e, reserved_packed] at hf
    cases hf
  · refine .inr (.inr ⟨K, ops, h1, ?_⟩)
    rintro fr rfl hr
    exact ⟨_, h2, ops, pcs, h1, h3, rfl, by rw [hr]; exact h4, r, imm, by rw [hr]; exact h5, h6⟩

/-- **After a `CallInd`** its check follows, a `PropSite` of the frame the call pushes, or a local handler check
(`LocalCheck`, arm 2: cold trampoline). -/
theorem ind_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {r : U8} {n : U32}
    (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallInd r n)) :
    (LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc ∧
        ∃ f' n', (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc - 3) = some (.CallFunc f' n') ∧
          (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f'.val = some .applyMfaPacked) ∨
      (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
        ∃ ops, (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
          ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L', L' ≤ 3 * ops.length + 3 ∧
            PropSite (wprog E p t mach'.functions.val.length D W rd).arch
              (wprog E p t mach'.functions.val.length D W rd).prog L' fr := by
  obtain ⟨mf, hmf, ho⟩ := codeOf L g pc _ hop
  obtain ⟨code, F⟩ := codeFacts_of (progStruct_of_cut h) L A (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨em, hck⟩ := ind_checked (rd := rd) h A C hmf ho
  rcases hck with ⟨hlc, f', n', h0, hf'⟩ | ⟨q, l, rfl, K⟩
  · refine .inl ⟨hlc, f', n', ?_, ?_⟩
    · show E.prog.opAt g (pc - 3) = some (.CallFunc f' n')
      simp only [MachEv.Prog.opAt, ops_of L hmf, Option.bind_eq_bind, Option.bind_some]
      exact h0
    · rw [thunkOf_eq rd L]
      have hfp := BeamcProofs.RouteB.Checker.EventAt.packed_val hf'
      unfold reservedThunk
      have : f'.val = 2 ^ 32 - 4 := by omega
      simp [this]
  · rw [← em] at ho
    obtain ⟨imm, o1, hv⟩ := check_val_ind K ho
    obtain ⟨pcs, h1, h2, h3, -⟩ := fold_code F K o1 (.inl hv)
    refine .inr ⟨⟨q, l, rfl, K⟩, _, code, ?_⟩
    rintro fr rfl hr
    exact ⟨_, h1, _, pcs, code, h2, rfl, by rw [hr]; exact h3, _, imm, by rw [hr]; exact o1, hv⟩

/-- A function of `nt` is no thunk. -/
theorem nt_no_thunk (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (C : CallProp low .LinuxX86_64 mach' nt cret) {f : Nat} (hf : NtIn nt f) :
    reservedThunk f = none := by
  obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
  have h1 := (List.getElem?_eq_some_iff.mp hf).1
  rw [C.ntLen] at h1
  exact reserved_none (by omega)

/-- **After a direct builtin call** whose exception the code does not check itself: it starts with the check against the
non-value, or with no check. -/
theorem bif_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {f n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .bifDirect)
    (own : ¬ LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (pc + 1) ∧ (∀ l, ops[pc + 1]? ≠ some (.Jcc .Eq l)) ∧
      ∀ a imm, ops[pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  rw [thunkOf_eq rd L] at hf
  rcases direct_code rd h L A C hop (fun _ => own) (fun e => .inl (fun _ _ _ => by rw [e, reserved_packed] at hf; cases hf)) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨-, h5, h6⟩ | ⟨-, -, r, imm, h5, ⟨e, -⟩ | ⟨-, h6⟩⟩⟩
  · rw [nt_no_thunk h C h1] at hf
    cases hf
  · exact ⟨ops, pcs, h2, h1, h3, h4, fun l => h5 _ l, fun a imm e => absurd e (h6 a imm)⟩
  · rw [e, reserved_packed] at hf
    cases hf
  · refine ⟨ops, pcs, h2, h1, h3, h4, fun l e => ?_, fun a i e => ?_⟩
    · rw [h5] at e
      cases e
    · rw [h5] at e
      cases e
      exact h6

/-- **After a packed resolver's call**: the check against `0`, then the block that loads the non-value. -/
theorem resolver_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {f n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .applyMfaPacked)
    (noTramp : ∀ (r : U8) (ni l_chk : U32),
      (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc + 3) = some (.CallInd r ni) →
      (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc + 4) ≠ some (.Label l_chk)) :
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
        (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        PropCode (wprog E p t mach'.functions.val.length D W rd).arch
          (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
        pcs[0]? = some (pc + 1) ∧ Loads ops pcs 0 ∧
        ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  rw [thunkOf_eq rd L] at hf
  rcases direct_code rd h L A C hop (fun e => by
      exfalso
      unfold reservedThunk at hf
      repeat' split at hf
      all_goals first | (exact e (by assumption)) | cases hf)
      (fun _ => .inl noTramp) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, h5, r, imm, h6, ⟨-, h7⟩ | ⟨e, -⟩⟩⟩
  · rw [nt_no_thunk h C h1] at hf
    cases hf
  · rw [e, reserved_bif] at hf
    cases hf
  · exact ⟨K, ops, pcs, h2, h1, h3, h4, h5, r, imm, h6, h7⟩
  · refine absurd ?_ e
    unfold reservedThunk at hf
    repeat' split at hf
    all_goals first | assumption | cases hf

/-- **After a packed resolver's call whose `Jcc Eq` goes to a `prop_block`**: same conclusion as `resolver_code`. -/
theorem resolver_code_of_prop (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {f n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .applyMfaPacked)
    (hprop : ∃ l, (W g).mf.ops.val[pc + 2]? = some (.Jcc .Eq l) ∧
      mach_verify.segprod.prop_block (W g).p0 (W g).mf l = ok true) :
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
        (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        PropCode (wprog E p t mach'.functions.val.length D W rd).arch
          (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
        pcs[0]? = some (pc + 1) ∧ Loads ops pcs 0 ∧
        ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  rw [thunkOf_eq rd L] at hf
  rcases direct_code rd h L A C hop (fun e => by
      exfalso
      unfold reservedThunk at hf
      repeat' split at hf
      all_goals first | (exact e (by assumption)) | cases hf)
      (fun _ => .inr hprop) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, h5, r, imm, h6, ⟨-, h7⟩ | ⟨e, -⟩⟩⟩
  · rw [nt_no_thunk h C h1] at hf
    cases hf
  · rw [e, reserved_bif] at hf
    cases hf
  · exact ⟨K, ops, pcs, h2, h1, h3, h4, h5, r, imm, h6, h7⟩
  · refine absurd ?_ e
    unfold reservedThunk at hf
    repeat' split at hf
    all_goals first | assumption | cases hf

/-- **After a `send`**: the check against the non-value, which the producer folds, then the block. -/
theorem send_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallRt .Send n)) :
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
        (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        PropCode (wprog E p t mach'.functions.val.length D W rd).arch
          (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
        pcs[0]? = some (pc + 1) ∧
        ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = MachEv.theNonValue := by
  have st := progStruct_of_cut h
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  obtain ⟨mf, hmf, ho⟩ := codeOf (p := p) (t := t) (D := D) (W := W) (rd := rd) L g pc _ hop
  have hg := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  obtain ⟨lf, mf', labels, _, _, _, _, hlf, hmf', hlab, hall⟩ := C.checked g hg
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall pc (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨em, l, K⟩ := checkAt_of st A C hlf hmf hlab (fun _ _ => exc_nonValue ho (.inr ⟨n, rfl⟩))
    (send_inv hq ho)
  rw [← em] at ho
  obtain ⟨imm, o1, hv⟩ := check_val_send K ho
  obtain ⟨pcs, h1, h2, h3, -⟩ := code_of_check F K o1 (.inl hv)
  exact ⟨⟨q, l, rfl, K⟩, _, pcs, h1, code, h2, h3, _, imm, o1, hv⟩

end

end BeamcProofs.Top.CutPropCode
