import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.CallVals
import BeamcProofs.CertCheck.RaisedEntry
import BeamcProofs.CertCheck.SrcTail
import BeamcProofs.RouteB.E2.Barrier

/-!
# The arguments at a builtin call are values (GUARD-PRE; LV)

Where the target walk stops at a builtin call's barrier with the source in the function, the source runs silently to
its `CallBif` row, or to its `TailCallBif`, that the walk paired with it, and does not get stuck there. So it reads the
call's operands, and rule 6's words, the machine's argument words, represent them (`bif_vals`). `bif_pair` keeps the
whole pair: the source at its row (`BifRow`), the builtin's key, which is the barrier's immediate, and the type of the
barrier's paired results. The immediate has a third word, `1`, exactly where the row has an exception edge (U1): the
function takes the exception itself (`own`). There the record names the call's results (`ResNamed`), whatever the path
says the call did.

`CallVals.call_vals` is the same at a call of a compiled function. Here nothing is asked of how the producer made the
step: `argWord` and `words` say which machine words the barrier's argument nodes hold (`SameArgs.bifDirect_words` at
`CallBifDirect`, `SameArgs.resolver_words` at the packed resolver).

The consumer is `GuardRun.GuardPre`: the called row's domain, before the call's step is known to exist.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BifVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallVals (pair_barrier_op words_of_runs)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.TailVals
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState)
open BeamcProofs.RouteB.Checker.Rule6Args (ArgRun fr_down)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (LaneRepr FullRepr)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView)
open BeamcProofs.SsaSym (AllTy Env EnvTyped TyIs WfTyped Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates RowsAt callBif_edge_row envDenote_prefix ext_prefix iteB_f
  iteB_t iteP_f iteP_t safeFrom_now)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Spec FullMachine FullSsa

/-! ## The pair -/

/-- Only an arithmetic barrier has an argument after its operands. -/
theorem spArgs_zero {op : Std.U32} (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op) :
    certcheck_mach.sp_args op = ok 0#usize := by
  unfold certcheck_mach.sp_args
  rw [if_neg fun h => na (.inl h), if_neg fun h => na (.inr h)]

/-- **An accepted pair compares every argument of the barrier but the `sp_args` after its operands.** -/
theorem pair_barrier_len {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar n, ps.bars.val[ps.next_bar.val]? = some bar ∧ certcheck_mach.sp_args key.1 = ok n ∧
      bar.args.val.length = key.2.2.val.length + n.val := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨bimm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨sa, hsa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨al, hal, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i lenNe
  refine ⟨_, sa, List.getElem?_eq_getElem blt, hsa, ?_⟩
  have e : ¬ ((alloc.vec.Vec.len (ps.bars.val[ps.next_bar.val]).args != al) = true) := lenNe
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at e
  have e := congrArg (·.val) e
  have s := UScalar.add_equiv (alloc.vec.Vec.len kvs) sa
  rw [hal] at s
  simp [alloc.vec.Vec.len] at e s
  show _ = kvs.val.length + sa.val
  omega

/-- The other barriers' codes are not a builtin call's. -/
theorem key_ne : certcheck_mach.path_check.B_CALL_DIRECT ≠ 2#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 2#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 2#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 2#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 2#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 2#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 2#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 2#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_APPLY
    certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_CALL_BIF` is a `CallBif`** on the key's operands; the immediate says whether it has an
exception edge. `ne`: no block's id is `NONE`. -/
theorem key_callBif {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = mach_verify.segprod.B_CALL_BIF)
    (ne : ∀ d m f us (t : BeamcCore.Opt.ssa.BlockId), ins = .CallBif d m f us (some t) →
      (t : U32) ≠ ssa_sym.sym.NONE) :
    ∃ dst m f us fail, ins = .CallBif dst m f us fail ∧
      key.2.1.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ (if fail.isSome then [1#u64] else []) ∧
      key.2.2 = us := by
  unfold certcheck_mach.path_check.barrier_key at h
  unfold mach_verify.segprod.B_CALL_BIF at hop
  cases ins
  case CallBif dst m f us fail =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
    obtain rfl := Result.ok_injective hv
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    have flag : (i != ssa_sym.sym.NONE) = fail.isSome := by
      cases fail with
      | none =>
        obtain rfl : ssa_sym.sym.NONE = i := Result.ok_injective hi
        simp
      | some t =>
        obtain rfl : t = i := Result.ok_injective hi
        simpa using ne dst m f us t rfl
    rw [flag] at himm
    exact ⟨dst, m, f, us, fail, rfl, BeamcProofs.RouteB.E2.bif_imm_val himm, rfl⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
    cases o with
    | some _ =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some imm =>
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Option.some.inj (Result.ok_injective h)
        subst e
        simp [certcheck_mach.path_check.B_PRIM] at *
    | none =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some imm =>
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Option.some.inj (Result.ok_injective h)
        subst e
        exact absurd hop key_ne.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne.1
      | exact absurd hop key_ne.2.1
      | exact absurd hop key_ne.2.2.1
      | exact absurd hop key_ne.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.2.2.2

/-- The other barriers' codes are not `MakeFun`'s. -/
theorem key_ne_makeFun : certcheck_mach.path_check.B_CALL_DIRECT ≠ 6#u32 ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ 6#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 6#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 6#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 6#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 6#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 6#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 6#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `BAR_MAKE_FUN` is a `MakeFun`** of the key's function on the key's operands. -/
theorem key_makeFun {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = mach_verify.linear.table.BAR_MAKE_FUN) :
    ∃ dst id free, ins = .MakeFun dst id free ∧ key.2.1.val = [UScalar.cast .U64 id] ∧ key.2.2 = free := by
  unfold certcheck_mach.path_check.barrier_key at h
  unfold mach_verify.linear.table.BAR_MAKE_FUN at hop
  cases ins
  case MakeFun dst id free =>
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective hi1
    obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
    obtain rfl := Result.ok_injective hv
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨dst, id, free, rfl, by simpa using BeamcProofs.CertCheck.SubstMemo.vec_push_ok himm, rfl⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
    cases o with
    | some _ =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some imm =>
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Option.some.inj (Result.ok_injective h)
        subst e
        simp [certcheck_mach.path_check.B_PRIM] at *
    | none =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some imm =>
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Option.some.inj (Result.ok_injective h)
        subst e
        exact absurd hop key_ne_makeFun.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne_makeFun.1
      | exact absurd hop key_ne_makeFun.2.1
      | exact absurd hop key_ne_makeFun.2.2.1
      | exact absurd hop key_ne_makeFun.2.2.2.1
      | exact absurd hop key_ne_makeFun.2.2.2.2.1
      | exact absurd hop key_ne_makeFun.2.2.2.2.2.2.1
      | exact absurd hop key_ne_makeFun.2.2.2.2.2.2.2

/-- **A `TailCallBif`'s pair is of its operands**, in an arena its operands' symbols grew (`src_term_bif`, which does
not say where that arena comes from). -/
theorem term_bif_syms {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : ssa_sym.ssa.TermSym} {blk : BeamcCore.Opt.ssa.SsaBlock} {ma fa : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args) :
    ∃ (uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ops : alloc.vec.Vec U32)
      (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (imm : alloc.vec.Vec U64) (res : alloc.vec.Vec U32),
      certcheck_mach.path_check.syms ar f ps (alloc.vec.Vec.deref uses) = ok (ops, ar1) ∧
      certcheck_mach.path_check.pair_barrier ar1 f px ps (certcheck_mach.path_check.B_CALL_BIF, imm, args) w =
        ok (some res, ar', ps', w') ∧ imm.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] := by
  have bad : ∀ {c : U8} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {d : U64},
      ok (certcheck_mach.path_check.SrcOut.Bad c, a, q, d) ≠
        ok (certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e
    simp at e'
  unfold certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) bad
  have h4 := iteB_f hov h3
  obtain ⟨b1, -, h5⟩ := (bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) bad
  have h6 := iteB_f hb1f h5
  rw [eb, hbif] at h6
  cases c1 : (arm != 0#u32)
  case true => exact absurd (iteB_t c1 h6) bad
  replace h6 := iteB_f c1 h6
  obtain ⟨b2, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
  cases c2 : b2
  case false => exact absurd (iteB_f c2 h6) bad
  replace h6 := iteB_t c2 h6
  obtain ⟨imm1, himm, h6⟩ := (bind_eq_ok _ _ _).mp h6
  obtain ⟨v, hv, h6⟩ := (bind_eq_ok _ _ _).mp h6
  rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
  cases Result.ok_injective hv
  obtain ⟨⟨paired, ar2, ps1, w1⟩, hpb, h6⟩ := (bind_eq_ok _ _ _).mp h6
  cases c3 : ar2.overflow
  case true => exact absurd (iteB_t c3 h6) bad
  replace h6 := iteB_f c3 h6
  cases paired with
  | none => exact absurd h6 bad
  | some res =>
    by_cases c4 : alloc.vec.Vec.len res = 1#usize
    · replace h6 := iteP_t c4 h6
      obtain ⟨_, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
      obtain ⟨_, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
      have e := Result.ok_injective h6
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, rfl⟩ := e
      exact ⟨uses, ops, ar1, imm1, res, hs, hpb, by simpa using BeamcProofs.RouteB.E2.bif_imm_val himm⟩
    · exact absurd (iteP_f c4 h6) bad

/-- **A `TailCallBif`'s operands are defined** where it is reached. -/
theorem term_scoped_bif {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock} {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk) (hbif : blk.term = .TailCallBif m fn args) :
    ∀ u ∈ args.val, DefDominates f u (b, blk.instrs.val.length) := by
  obtain ⟨us, er, hr⟩ := BeamcProofs.SsaSym.Ext.push_all_ex (alloc.vec.Vec.deref args)
    (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val])
  intro u hu
  exact pterm b blk hb reach us (by rw [hbif]; unfold BeamcCore.Opt.opt.ir.term_uses; exact er) u
    (by rw [hr, BeamcProofs.Ssa.deref_val]; exact List.mem_append_right _ hu)

/-- **A dynamic apply's paired operands**: the module, the function, the arguments. -/
theorem apply_operands_val {m fn : BeamcCore.Opt.ssa.ValId} {args : Slice BeamcCore.Opt.ssa.ValId}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.apply_operands m fn args = ok us) : us.val = m :: fn :: args.val := by
  unfold certcheck_mach.path_check.apply_operands at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the two crates' slices have the same loop
  have h' : BeamcCore.Opt.opt.ir.push_all args a1 = ok us := h
  rw [BeamcProofs.Opt.Extracted.FactOperands.append_uses h', BeamcProofs.Ssa.push_ok _ _ _ ha1,
    BeamcProofs.Ssa.push_ok _ _ _ ha]
  simp [alloc.vec.Vec.new]

/-- **A `TailCallApply`'s operands are defined** where it is reached. `us`: they fit a vector, as the pair has them. -/
theorem term_scoped_apply {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {m fn : BeamcCore.Opt.ssa.ValId} {args us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk) (happ : blk.term = .TailCallApply m fn args)
    (hus : us.val = m :: fn :: args.val) : ∀ u ∈ us.val, DefDominates f u (b, blk.instrs.val.length) := by
  have max := us.property
  rw [hus] at max
  simp only [List.length_cons] at max
  obtain ⟨o1, e1, v1⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) m (by simp [alloc.vec.Vec.new]; omega))
  obtain ⟨o2, e2, v2⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec o1 fn (by rw [v1]; simp [alloc.vec.Vec.new]; omega))
  have v : o2.val = [m, fn] := by rw [v2, v1]; simp [alloc.vec.Vec.new]
  obtain ⟨r, er, hr⟩ := BeamcProofs.SsaSym.Ext.push_all_ex (alloc.vec.Vec.deref args) o2
    (by rw [v, BeamcProofs.Ssa.deref_val]; simp only [List.length_cons, List.length_nil]; omega)
  intro u hu
  refine pterm b blk hb reach r ?_ u ?_
  · rw [happ]
    unfold BeamcCore.Opt.opt.ir.term_uses
    exact (bind_eq_ok _ _ _).2 ⟨o1, e1, (bind_eq_ok _ _ _).2 ⟨o2, e2, er⟩⟩
  · rw [hr, v, BeamcProofs.Ssa.deref_val]
    simpa [hus] using hu

/-! ## The source reads its operands -/

section Source
variable {World : Type} {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- **A `CallBif` row that is not stuck reads its operands**, with an exception edge or without. `edge`: the edge's
block takes no parameter. -/
theorem callBif_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args fail))
    (edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
      ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [])
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vs, (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
  | some vs => exact ⟨vs, rfl⟩
  | none =>
    exfalso
    cases fail with
    | none =>
      apply ns
      rw [BeamcProofs.CertCheck.BifReturn.step_callBif rows hb md pc hk]
      simp only [execTerm, hr]
    | some t =>
      obtain ⟨tb, htb, nop⟩ := edge t rfl
      apply ns
      rcases callBif_edge_row X.runtime rows hb hk htb nop ⟨md, pc⟩ with e | ⟨eg, -, e⟩
      · rw [e]
        simp only [exec, execPrim, hr]
      · rw [e]
        have stuck : ∀ (c : Prop) [Decidable c] {r : TracedStep (State World)}, r = .stuck →
            (if c then .stuck else r) = .stuck := fun c _ r h => by rw [h]; split <;> rfl
        refine stuck _ ?_
        simp only [execTerm, hr, finishCaughtCall]

/-- **A `TailCallBif` that is not stuck reads its operands.** -/
theorem tailBif_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args)
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vs, (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
  | some vs => exact ⟨vs, rfl⟩
  | none =>
    exfalso
    apply ns
    rw [BeamcProofs.CertCheck.BifReturn.step_tailBif rows hb md pc hbif]
    simp only [execTerm, hr]

/-- **A `TailCallApply` that is not stuck reads its module, its function and its arguments.** -/
theorem tailApply_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {m fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (happ : sb.term = .TailCallApply m fn args)
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vm vf vs, (operand X.entry m).read σ.frame.regs = some vm ∧ (operand X.entry fn).read σ.frame.regs = some vf ∧
      (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  rw [BeamcProofs.CertCheck.BifReturn.step_tailApply rows hb md pc happ] at ns
  simp only [execTerm] at ns
  cases hm : (operand X.entry m).read σ.frame.regs with
  | none => simp only [hm] at ns; exact absurd rfl ns
  | some vm =>
    cases hf : (operand X.entry fn).read σ.frame.regs with
    | none => simp only [hm, hf] at ns; exact absurd rfl ns
    | some vf =>
      cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
      | none => simp only [hm, hf, hr] at ns; exact absurd rfl ns
      | some vs => exact ⟨vm, vf, vs, rfl, rfl, rfl⟩

end Source

/-! ## At the call -/

/-- **The source at a `TailCallApply`**: its registers hold the module `vm`, the function `vf` and the arguments
`vs`. -/
structure ApplyRow {World : Type} (X : CutCtx World) (σ : State World) (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (m fn : BeamcCore.Opt.ssa.ValId) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vm vf : FullVal)
    (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  term : sb.term = .TailCallApply m fn us
  pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length
  mod : (operand X.entry m).read σ.frame.regs = some vm
  func : (operand X.entry fn).read σ.frame.regs = some vf
  args : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs

/-- **The source at its row of the call** of the builtin `(m, fn)`, whose arguments `vs` its registers hold: a
`CallBif`, its destination a term, or a `TailCallBif`. `own`: the row has an exception edge, whose block takes no
parameter. -/
inductive BifRow {World : Type} (X : CutCtx World) (σ : State World) (m fn : U32) (vs : List FullVal) (own : Bool) :
    Prop
  | row {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {dst : BeamcCore.Opt.ssa.ValId}
      {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
      (flag : own = fail.isSome)
      (edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
        ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [])
      (code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
      (hk : sb.instrs.val[k]? = some (.CallBif dst m fn us fail))
      (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
      (reads : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
      (ty : X.f.val_types.val[dst.val]? = some .Term)
  | tail {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      (flag : own = false)
      (code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
      (hbif : sb.term = .TailCallBif m fn us)
      (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
      (reads : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}

/-- **Map-primitive operand typing and arity** from `path_check.instr_sym` returning `.Effect`. -/
private theorem mapOk_of_instr_sym {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {args : Slice U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {pop : BeamcCore.Opt.ssa.PrimOp}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fl : Option BeamcCore.Opt.ssa.BlockId}
    (hsym : certcheck_mach.path_check.instr_sym ar f (.Prim ds pop us fl) args = ok (s3, ar'))
    (hkind : s3.kind ≠ .Unsupported)
    (hmap : pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact) :
    BeamcProofs.SsaSym.AllTy f us.val .Term ∧
    ((pop = .MapPutAssoc ∨ pop = .MapPutExact) → us.val.length % 2 = 1) ∧
    (pop = .HasMapFields → ∀ d ∈ ds.val, f.val_types.val[d.val]? = some .Bool) := by
  have notExt : ssa_sym.ssa.instr_sym_ext ar f (.Prim ds pop us fl) args ≠ ok (s3, ar') := by
    have hother : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena},
        (do let r ← ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported; ok (r, a)) ≠ ok (s3, ar') := by
      intro a ho
      simp only [ssa_sym.ssa.other, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, _⟩ := ho
      exact hkind rfl
    have hbase : ssa_sym.ssa.instr_sym ar f (.Prim ds pop us fl) args ≠ ok (s3, ar') := by
      intro h
      unfold ssa_sym.ssa.instr_sym at h
      dsimp only at h
      split at h
      · exact hother h
      · split at h
        · exact hother h
        · obtain ⟨vi, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨dt, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · exact hother h
            · obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
              split at h
              · rcases hmap with rfl | rfl | rfl | rfl <;> exact hother h
              · exact hother h
          · obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · rcases hmap with rfl | rfl | rfl | rfl <;> exact hother h
            · exact hother h
    intro hext
    unfold ssa_sym.ssa.instr_sym_ext at hext
    dsimp only at hext
    split at hext
    · split at hext
      · rcases hmap with rfl | rfl | rfl | rfl <;> exact hbase hext
      · exact hbase hext
    · exact hbase hext
  cases fl with
  | none =>
    rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim hsym with ⟨hd, ha, -, -, -, -⟩ | hext
    · obtain ⟨hty, hbool⟩ := BeamcProofs.SsaSym.Ext.map_prim_args_ok_sound ha hmap
      have hodd := (BeamcProofs.SsaSym.Ext.prim_defs_ok_map_arity hd).2
      simp only [BeamcProofs.Ssa.deref_val] at hty hbool hodd
      refine ⟨fun u hu => ?_, hodd, hbool⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      exact hty j hj
    · exact absurd hext notExt
  | some e =>
    by_cases hmge : pop = .MapGetElements
    · subst hmge
      rcases BeamcProofs.SsaSym.Ext.wrap_ext_map_get_some hsym with ⟨hd, ha, -, -, -, -⟩ | hext
      · have hty := (BeamcProofs.SsaSym.Ext.map_prim_args_ok_sound ha (.inr (.inl rfl))).1
        simp only [BeamcProofs.Ssa.deref_val] at hty
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          exact hty j hj
        · rintro (h | h) <;> cases h
        · intro h; cases h
      · exact absurd hext notExt
    · exfalso
      apply notExt
      unfold certcheck_mach.path_check.instr_sym at hsym
      rcases hmap with rfl | rfl | rfl | rfl
      · simpa [hmge, Std.bind_ok] using hsym
      · exact absurd rfl hmge
      · simpa [hmge, Std.bind_ok] using hsym
      · simpa [hmge, Std.bind_ok] using hsym

/-- **The source at a row paired with a barrier** (key `key`). `edge`: the block of a `CallBif`'s exception edge has an
id and takes no parameter. -/
structure PairRow {World : Type} (X : CutCtx World) (σ : State World) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (ins : BeamcCore.Opt.ssa.SsaInstr)
    (key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some ins
  pc : σ.frame.point.pc = blockPc X.f X.base b + k
  hkey : certcheck_mach.path_check.barrier_key ins = ok (some key)
  edge : ∀ d m fn us (t : BeamcCore.Opt.ssa.BlockId), ins = .CallBif d m fn us (some t) →
    (t : U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = []
  /-- EXC-RAW, of the function. -/
  raw : BeamcProofs.SsaSym.Ext.RawFlow X.f
  /-- Each value of the function is defined once. -/
  uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs X.f
  /-- Map-primitive operand typing, arity, and `HasMapFields` `.Bool` destination type, proved from `path_check.instr_sym`. -/
  mapOk : ∀ ds pop us fl, ins = .Prim ds pop us fl →
    (pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact) →
    BeamcProofs.SsaSym.AllTy X.f us.val .Term ∧
    ((pop = .MapPutAssoc ∨ pop = .MapPutExact) → us.val.length % 2 = 1) ∧
    (pop = .HasMapFields → ∀ d ∈ ds.val, X.f.val_types.val[d.val]? = some .Bool)
  /-- A primitive row's failure edge does not enter a handler landing (`handler_edge_unrelated`). -/
  mapNc : ∀ ds pop us fl, ins = .Prim ds pop us fl →
    BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base ins

/-- **The word `w` is operand `u`'s value `v`**: it represents `v`, or for a raw stack trace the tuple that `v` is in
memory (EXC-RAW). -/
def WordIs {World : Type} (X : CutCtx World) (u : BeamcCore.Opt.ssa.ValId) (h : BeamcProofs.Sim.HeapView) (w : BitVec 64)
    (v : FullVal) : Prop :=
  ∃ y, (¬ BeamcProofs.SsaSym.Ext.RawId X.f u → y = v) ∧
    (BeamcProofs.SsaSym.Ext.RawId X.f u → BeamcProofs.SsaSym.Ext.RawView X.rawMark (some y) (some v)) ∧ FullRepr h w y

set_option maxHeartbeats 1000000 in
/-- **The pair at a call's barrier**: the source runs silently to the row paired with the barrier; the argument words
represent the values it reads there. The row is an SSA row the walk goes past, or a builtin's: a `TailCallBif`, or a
`CallBif` that the path says raised; or it is a dynamic tail apply's, whose operands are its module, its function and
its arguments.
`hi`, `hte`: the target walk stops at the call's barrier and takes it (`CallMove.barrier_of_src`); `hseen`: the machine
is read as it is (not yet past a tail call's arguments); `hres`, `nn`: the barrier's arguments are the step's nodes
`xs`, resolved; `words`: what they hold. A `Send`'s row binds its message, no result. -/
private theorem src_row_mapGet_some_len_bv {ar ar' ara arb : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' ps1 : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' w1 : Std.U64}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {pa0 : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {args2 : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {key} {r : alloc.vec.Vec Std.U32} {ar3}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa0 (some t)))
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses (.Prim ds .MapGetElements pa0 (some t))
      (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses)
    (hsy : certcheck_mach.path_check.syms ar f ps uses.deref = ok (args2, ara))
    (hsym : certcheck_mach.path_check.instr_sym ara f (.Prim ds .MapGetElements pa0 (some t)) args2.deref = ok (s3, arb))
    (hk1b : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa0 (some t)) = ok (some key))
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1)) :
    r.val.length = s3.defs.val.length + 1 := by
  unfold certcheck_mach.path_check.src_row at h
  obtain ⟨blk0, hb_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_b, hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb_ok
  have hsb' : blk0 = sb := by
    rw [List.getElem?_eq_getElem hlt_b] at hsb; exact hb_eq.trans (Option.some.inj hsb)
  subst hsb'
  obtain ⟨ins0, hi_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_i, hi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi_ok
  have hins' : ins0 = .Prim ds .MapGetElements pa0 (some t) := by
    rw [List.getElem?_eq_getElem hlt_i] at hins; exact hi_eq.trans (Option.some.inj hins)
  subst hins'
  rw [hu, Std.bind_ok] at h
  dsimp only at h
  obtain ⟨⟨args1, ar1⟩, hsy1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsy.symm.trans hsy1))
  cases hov1 : ara.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
  obtain ⟨b1, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb1t : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1t h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb2t : b2
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb2t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb2t h
  obtain ⟨⟨s3', arb'⟩, hsym1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsym.symm.trans hsym1))
  cases hov2 : arb.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hk1_eq : k1 = s3.kind := by
    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩
    · exact h'
    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
  rw [hk1_eq] at h
  rcases hk1b with hk1e | hk1e <;> (rw [hk1e] at h; dsimp only at h)
  · obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega
  · obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega

private theorem src_row_mapGet_taken_len_bv {ar ar' ara arb : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' ps1 : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' w1 : Std.U64}
    {t' : Std.U32} {a' : alloc.vec.Vec Std.U32}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {pa0 : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {args2 : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {key} {r : alloc.vec.Vec Std.U32} {ar3}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t' a', ar', ps', w'))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa0 (some t)))
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses (.Prim ds .MapGetElements pa0 (some t))
      (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses)
    (hsy : certcheck_mach.path_check.syms ar f ps uses.deref = ok (args2, ara))
    (hsym : certcheck_mach.path_check.instr_sym ara f (.Prim ds .MapGetElements pa0 (some t)) args2.deref = ok (s3, arb))
    (hk1b : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa0 (some t)) = ok (some key))
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1)) :
    r.val.length = s3.defs.val.length + 1 := by
  unfold certcheck_mach.path_check.src_row at h
  obtain ⟨blk0, hb_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_b, hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb_ok
  have hsb' : blk0 = sb := by
    rw [List.getElem?_eq_getElem hlt_b] at hsb; exact hb_eq.trans (Option.some.inj hsb)
  subst hsb'
  obtain ⟨ins0, hi_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_i, hi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi_ok
  have hins' : ins0 = .Prim ds .MapGetElements pa0 (some t) := by
    rw [List.getElem?_eq_getElem hlt_i] at hins; exact hi_eq.trans (Option.some.inj hins)
  subst hins'
  rw [hu, Std.bind_ok] at h
  dsimp only at h
  obtain ⟨⟨args1, ar1⟩, hsy1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsy.symm.trans hsy1))
  cases hov1 : ara.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
  obtain ⟨b1, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb1t : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1t h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb2t : b2
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb2t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb2t h
  obtain ⟨⟨s3', arb'⟩, hsym1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsym.symm.trans hsym1))
  cases hov2 : arb.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hk1_eq : k1 = s3.kind := by
    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩
    · exact h'
    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
  rw [hk1_eq] at h
  rcases hk1b with hk1e | hk1e <;> (rw [hk1e] at h; dsimp only at h)
  · obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega
  · obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega

private theorem lastAt_mem {step : Std.U32} {l : List (Std.U32 × alloc.vec.Vec Std.U32)}
    {v : alloc.vec.Vec Std.U32} (h : lastAt step l = some v) :
    ∃ e ∈ l, e.1 = step ∧ e.2 = v := by
  induction l using List.reverseRecOn with
  | nil => simp [lastAt] at h
  | append_singleton l x ih =>
    rw [lastAt_snoc] at h
    by_cases hx : x.1 = step
    · rw [if_pos hx] at h
      exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hx, Option.some.inj h⟩
    · rw [if_neg hx] at h
      obtain ⟨e, he, hs, hv⟩ := ih h
      exact ⟨e, List.mem_append_left _ he, hs, hv⟩

private theorem loop1_eq_of_len {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Std.Usize}
    {vals res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar', res)) :
    vals.val.length = nres.val → res.val = vals.val := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => y.2.2.val ≤ nres.val ∧ (vals.val.length = nres.val → y.2.1.val = vals.val.take y.2.2.val))
    (fun y => vals.val.length = nres.val → y.2.val = vals.val)
    ?_ ?_ _ _ ⟨by simp, fun _ => by simp⟩ h
  · rintro ⟨ar1, res1, r1⟩ y ⟨hle, hv⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step hle hv
    split at step
    · rename_i hlt
      have hlt' : r1.val < nres.val := by simpa using hlt
      obtain ⟨⟨ar2, res2⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, hr2, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have er := BeamcProofs.Ssa.add1_ok _ _ hr2
      refine ⟨by rw [er]; omega, fun heq' => ?_⟩
      split at h2
      · obtain ⟨x, hx, h2⟩ := (bind_eq_ok _ _ _).mp h2
        obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
        have e2 := Result.ok_injective h2
        simp only [Prod.mk.injEq] at e2
        obtain ⟨_, rfl⟩ := e2
        obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, hv heq', er, List.take_succ,
          List.getElem?_eq_getElem hl]
        rfl
      · rename_i hne
        exfalso; apply hne
        exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using heq')
    · cases Result.ok_injective step
  · rintro ⟨ar1, res1, r1⟩ y ⟨hle, hv⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    try dsimp only at step hle hv
    split at step
    · obtain ⟨⟨ar2, res2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      have hr : r1.val = nres.val := by
        have : ¬ r1.val < nres.val := by simpa using hge
        omega
      intro heq'
      rw [hv heq', hr, ← heq', List.take_length]

private theorem tgt_event_bar_vals {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec Std.U32) (nres : Std.Usize) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (res : alloc.vec.Vec Std.U32),
      (∀ v, lastAt step ps.bar_res.val = some v → vals = v) ∧
      (vals.val.length = nres.val → res.val = vals.val) ∧
      res.val.length = nres.val ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  have loop1_len : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {nr : Std.Usize} {vs rs : alloc.vec.Vec Std.U32},
      certcheck_mach.path_check.tgt_event_loop1 a nr (alloc.vec.Vec.new Std.U32) vs 0#usize = ok (a', rs) →
      rs.val.length = nr.val := by
    intro a a' nr vs rs hl
    unfold certcheck_mach.path_check.tgt_event_loop1 at hl
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
        certcheck_mach.path_check.tgt_event_loop1.body nr vs y.1 y.2.1 y.2.2)
      (fun y => y.2.2.val ≤ nr.val ∧ y.2.1.val.length = y.2.2.val)
      (fun y => y.2.val.length = nr.val)
      ?_ ?_ _ _ ⟨by simp, by simp [alloc.vec.Vec.new]⟩ hl
    · rintro ⟨ar1, res1, r1⟩ y ⟨hle, hln⟩ step0
      unfold certcheck_mach.path_check.tgt_event_loop1.body at step0
      try dsimp only at step0 hle hln
      split at step0
      · rename_i hlt
        have hlt' : r1.val < nr.val := by simpa using hlt
        obtain ⟨⟨ar2, res2⟩, h2, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨r2, hr2, step0⟩ := (bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
        have er := BeamcProofs.Ssa.add1_ok _ _ hr2
        refine ⟨by rw [er]; omega, ?_⟩
        split at h2
        · obtain ⟨x, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
          have e2 := Result.ok_injective h2
          simp only [Prod.mk.injEq] at e2
          obtain ⟨_, rfl⟩ := e2
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, List.length_append, List.length_singleton, hln, er]
        · obtain ⟨⟨id, ar3⟩, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨v2, hv2, h2⟩ := (bind_eq_ok _ _ _).mp h2
          have e2 := Result.ok_injective h2
          simp only [Prod.mk.injEq] at e2
          obtain ⟨_, rfl⟩ := e2
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, List.length_append, List.length_singleton, hln, er]
      · cases Result.ok_injective step0
    · rintro ⟨ar1, res1, r1⟩ y ⟨hle, hln⟩ step0
      unfold certcheck_mach.path_check.tgt_event_loop1.body at step0
      try dsimp only at step0 hle hln
      split at step0
      · obtain ⟨⟨ar2, res2⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨r2, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
      · rename_i hge
        have e := ControlFlow.done.inj (Result.ok_injective step0)
        subst e
        have hr : r1.val = nr.val := by
          have : ¬ r1.val < nr.val := by simpa using hge
          omega
        dsimp only
        rw [hln, hr]
  unfold certcheck_mach.path_check.tgt_event at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ss, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nres, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨out0, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  have k := BeamcProofs.CertCheck.WalkRecord.loop0_log h0
  have hl0 := loop0_last h0
  obtain ⟨⟨ar1, res⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨prev, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨terms, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar3, st1, cur1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    obtain ⟨L, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v13, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨l1', -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v11, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v12, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v16, hv16, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨_, nres, ar1, res, hl0.2, loop1_eq_of_len h1, loop1_len h1, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv16]
      simp only [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
    · obtain ⟨l1', -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v11, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v16, hv16, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨_, nres, ar1, res, hl0.2, loop1_eq_of_len h1, loop1_len h1, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv16]
      simp only [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

private theorem pair_results_loop_len {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {seen seen' vs vs' : alloc.vec.Vec Std.U32}
    {dup dup' : Bool} {d : Std.Usize}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok (ar', seen', vs', dup'))
    (hd : dup = false) (hd_le : d.val ≤ defs.val.length) :
    dup' = false → vs'.val.length = vs.val.length + (defs.val.length - d.val) := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      y.2.2.2.1 = false → d.val ≤ y.2.2.2.2.val ∧ y.2.2.2.2.val ≤ defs.val.length ∧
        y.2.2.1.val.length = vs.val.length + (y.2.2.2.2.val - d.val))
    (fun y => y.2.2.2 = false → y.2.2.1.val.length = vs.val.length + (defs.val.length - d.val))
    ?_ ?_ _ _ (fun _ => ⟨Nat.le_refl _, hd_le, by dsimp only; omega⟩) h
  · rintro ⟨a, sn, v, dp, j⟩ y inv step0
    unfold certcheck_mach.path_check.pair_results_loop.body at step0
    try dsimp only at step0 inv
    split at step0
    · rename_i hlt
      split at step0
      · cases Result.ok_injective step0
      · rename_i hnd
        have hdp : dp = false := by cases dp <;> simp at hnd ⊢
        obtain ⟨hdj, hle, hln⟩ := inv hdp
        obtain ⟨vi, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨b, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨⟨a1, sn1, v1, dp1⟩, hb, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨j1, hj1, step0⟩ := (bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj1
        intro hdp1
        split at hb
        · have eb := Result.ok_injective hb
          simp only [Prod.mk.injEq] at eb
          obtain ⟨_, _, _, rfl⟩ := eb; cases hdp1
        · obtain ⟨sn2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨i1, a2⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨v2, hv2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have eb := Result.ok_injective hb
          simp only [Prod.mk.injEq] at eb
          obtain ⟨_, _, rfl, _⟩ := eb
          have hlt' : j.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hlt
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, List.length_append, List.length_singleton, hln, ej]
          exact ⟨by omega, by omega, by omega⟩
    · cases Result.ok_injective step0
  · rintro ⟨a, sn, v, dp, j⟩ y inv step0
    unfold certcheck_mach.path_check.pair_results_loop.body at step0
    try dsimp only at step0 inv
    split at step0
    · rename_i hlt
      split at step0
      · have e := ControlFlow.done.inj (Result.ok_injective step0)
        subst e
        rename_i hdp; intro hf; simp [hdp] at hf
      · obtain ⟨vi, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨b, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨⟨a1, sn1, v1, dp1⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        obtain ⟨j1, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
    · rename_i hge
      have e := ControlFlow.done.inj (Result.ok_injective step0)
      subst e
      intro hdp
      obtain ⟨_, hle, hln⟩ := inv hdp
      have hge' : ¬ j.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hge
      have : j.val = defs.val.length := by omega
      rw [hln, this]

private theorem pair_results_mapGet_len {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    {b k : Std.Usize} {l : Bool} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, l)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    vs.val.length = (if l then 0 else ds.val.length + 1) := by
  unfold certcheck_mach.path_check.pair_results at h
  obtain ⟨o, ho', h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 := Result.ok_injective (ho.symm.trans ho')
  subst e0
  obtain ⟨sb', hsb', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨blt, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
  have esb : sb' = sb := by
    rw [List.getElem?_eq_getElem blt] at hsb; exact hsb_eq.trans (Option.some.inj hsb)
  subst esb
  obtain ⟨row, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨klt, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
  have erow : row = .Prim ds .MapGetElements pa (some t) := by
    rw [List.getElem?_eq_getElem klt] at hins; exact hrow_eq.trans (Option.some.inj hins)
  subst erow
  obtain ⟨send, hsend, h⟩ := (bind_eq_ok _ _ _).mp h
  have hsendF : send = false := (Result.ok_injective hsend).symm
  subst hsendF
  rw [if_neg (by decide : ¬ (false = true))] at h
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have e := Result.ok_injective h; subst e; simp at hv
  · cases l with
    | true =>
      have e := Result.ok_injective h; subst e
      have hvs_eq : alloc.vec.Vec.new Std.U32 = vs := by simpa using hv
      subst hvs_eq; rfl
    | false =>
      rw [if_neg (by decide : ¬ (false = true))] at h
      obtain ⟨defs, hdefs, h⟩ := (bind_eq_ok _ _ _).mp h
      have hdefs_eq : defs.val = ds.val := by
        have := (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations_eq hdefs).symm
        simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb2T : b2 = true := by simpa using (Result.ok_injective hb2).symm
      subst hb2T
      obtain ⟨⟨ar0, vs0⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [↓reduceIte] at hf
      obtain ⟨⟨flag, ar2⟩, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
      obtain ⟨vs1, hpush1, hf⟩ := (bind_eq_ok _ _ _).mp hf
      have ef := Result.ok_injective hf
      simp only [Prod.mk.injEq] at ef
      obtain ⟨rfl, rfl⟩ := ef
      obtain ⟨⟨ar1, seen1, vs2, dup⟩, hlp, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if dup = true then _ else _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hndup, h⟩
      · have e := Result.ok_injective h; subst e; simp at hv
      · have e := Result.ok_injective h; subst e
        have hdupF : dup = false := by cases dup <;> simp at hndup ⊢
        have hvs_eq : vs2 = vs := by simpa using hv
        subst hvs_eq
        have hlen := pair_results_loop_len hlp rfl (by simp) hdupF
        rw [BeamcProofs.Ssa.push_ok _ _ _ hpush1] at hlen
        simp only [List.length_append, List.length_singleton, alloc.vec.Vec.new, hdefs_eq] at hlen
        have h0 : (0#usize).val = 0 := rfl
        have hl0 : (alloc.vec.Vec.from ([] : List Std.U32) (by decide)).val.length = 0 := rfl
        rw [h0, hl0] at hlen; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem paired_results_mapGet_entry {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    {step ss : Std.U32} (hpair : (step, ss) ∈ px.pairs.val)
    (huniq : ∀ (i j : Nat) (x y : Std.U32),
      px.pairs.val[i]? = some (step, x) → px.pairs.val[j]? = some (step, y) → x = y)
    {b k : Std.Usize} {l : Bool} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, l)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
    (hkey_ex : ∃ key, certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some t)) = ok (some key)) :
    (∃ e ∈ out.val, e.1 = step) ∧
      ∀ e ∈ out.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1) := by
  obtain ⟨np, hnp, hp_get⟩ := List.getElem_of_mem hpair
  have hp_q : px.pairs.val[np]? = some (step, ss) := by
    rw [List.getElem?_eq_getElem hnp, hp_get]
  have hent : ∃ e ∈ out.val, e.1 = step :=
    paired_results_entry h hp_q fun a sn r hpr => by
      intro hok
      unfold certcheck_mach.path_check.pair_results at hpr
      obtain ⟨o, ho', hpr⟩ := (bind_eq_ok _ _ _).mp hpr
      rw [ho] at ho'; obtain rfl := Result.ok_injective ho'
      obtain ⟨sb', hsb', hpr⟩ := (bind_eq_ok _ _ _).mp hpr
      obtain ⟨blt, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      have esb : sb' = sb := by rw [List.getElem?_eq_getElem blt] at hsb; exact hsb_eq.trans (Option.some.inj hsb)
      subst esb
      obtain ⟨row, hrow, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
      obtain ⟨klt, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
      have erow : row = .Prim ds .MapGetElements pa (some t) := by
        rw [List.getElem?_eq_getElem klt] at hins; exact hrow_eq.trans (Option.some.inj hins)
      subst erow
      obtain ⟨send, hsend, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
      have hsendF : send = false := (Result.ok_injective hsend).symm
      subst hsendF
      rw [ite_eq_right (by decide : ¬ (false = true))] at hpr
      obtain ⟨o1, ho1, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
      obtain ⟨key0, hk0⟩ := hkey_ex
      rw [hk0] at ho1
      obtain rfl := Result.ok_injective ho1
      change (if core.option.Option.is_none (some key0) = true then _ else _) = _ at hpr
      rw [if_neg (by simp [core.option.Option.is_none])] at hpr
      cases l with
      | true =>
        have e := Result.ok_injective hpr; subst e; simp at hok
      | false =>
        obtain ⟨defs, -, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
        obtain ⟨b2, hb2, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
        have hb2T : b2 = true := by simpa using (Result.ok_injective hb2).symm
        subst hb2T
        obtain ⟨⟨ar0, vs0⟩, -, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
        obtain ⟨⟨ar1, sn1, vs2, dup⟩, -, hpr⟩ := (bind_eq_ok _ _ _).mp hpr
        change (if dup = true then _ else _) = _ at hpr
        rw [ite_eq_iff] at hpr
        rcases hpr with ⟨-, hpr⟩ | ⟨-, hpr⟩
        · have e := Result.ok_injective hpr; subst e; simp at hok
        · have e := Result.ok_injective hpr; subst e; simp at hok
  refine ⟨hent, ?_⟩
  unfold certcheck_mach.path_check.paired_results at h
  obtain ⟨seen0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, out1, ok1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok : ok1 = true ∧ out1 = out := by
    change (if ok1 = true then _ else _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨ho1, h⟩ | ⟨_, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      exact ⟨ho1, e.1⟩
    · cases Result.ok_injective h
  have inv : ∀ e ∈ out1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1))
      (fun s => ∀ e ∈ s.2.1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1))
      ?_ ?_ _ _ (fun _ he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, j⟩ x' inv0 step0
      unfold certcheck_mach.path_check.paired_results_loop.body at step0
      try dsimp only at step0 inv0
      rw [ite_eq_iff] at step0
      rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
      · rw [ite_eq_iff] at step0
        rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
        · obtain ⟨⟨ts, ss'⟩, hq, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          obtain ⟨⟨r, a1, sn1⟩, hpr, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨a2, ou1, ok2, sn2⟩, hm, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨j2, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
          cases Result.ok_injective step0
          dsimp only
          intro e he hes
          cases r with
          | Ok ov =>
            cases ov with
            | none =>
              have eou : ou1 = ou := by
                obtain ⟨v, hv, hm⟩ := (bind_eq_ok _ _ _).mp hm
                obtain rfl := Result.ok_injective hv
                have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
              rw [eou] at he; exact inv0 e he hes
            | some vs =>
              have eou : ou1.val = ou.val ++ [(ts, vs)] := by
                dsimp only at hm
                obtain ⟨o2, ho2, hm⟩ := (bind_eq_ok _ _ _).mp hm
                have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this
                rw [← this.2.1, BeamcProofs.Ssa.push_ok _ _ _ ho2]
              rw [eou] at he
              rcases List.mem_append.mp he with he | he
              · exact inv0 e he hes
              · simp only [List.mem_singleton] at he; subst he
                dsimp only at hes; subst hes
                have ess : ss' = ss := huniq j.val np ss' ss
                  (by rw [List.getElem?_eq_getElem hlt, eq]) hp_q
                subst ess
                exact pair_results_mapGet_len hpr ho hsb hins rfl
          | Err _ =>
            have eou : ou1 = ou := by
              have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
            rw [eou] at he; exact inv0 e he hes
        · cases Result.ok_injective step0
      · cases Result.ok_injective step0
    · rintro ⟨a, ou, sn, k1, j⟩ x' inv0 step0
      unfold certcheck_mach.path_check.paired_results_loop.body at step0
      try dsimp only at step0 inv0
      rw [ite_eq_iff] at step0
      rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
      · rw [ite_eq_iff] at step0
        rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
        · obtain ⟨⟨ts, ss'⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨r, a1, sn1⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨a2, ou1, ok2, sn2⟩, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
          obtain ⟨j2, -, step0⟩ := (bind_eq_ok _ _ _).mp step0
          cases Result.ok_injective step0
        · have e := ControlFlow.done.inj (Result.ok_injective step0); subst e; exact inv0
      · have e := ControlFlow.done.inj (Result.ok_injective step0); subst e; exact inv0
  rw [← hok.2]; exact inv

private theorem bars_pairwise_lt_bv {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr)
    (hb0 : ps0.bars.val = []) :
    ps.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
  induction w with
  | refl => rw [hb0]; exact .nil
  | iter _ _ ih => exact ih
  | @event n' ar st cur ev ps' ar2 st2 ps1 cur2 w' hte ih =>
    have B := BeamcProofs.CertCheck.BarStepOnce.barsBelow_walk sf w' h0 c0 hb0
    cases ev with
    | Barrier step op imm args =>
      obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
      have heq_step : cur.step = step := by
        have I := BeamcProofs.CertCheck.CutEndLabel.runInv_walk w' h0 c0
        rcases I.2 rfl with ⟨_, h, -⟩ | ⟨hm, -⟩ | ⟨_, _, _, _, h, _, -⟩ | ⟨_, h, -⟩
        · cases h
        · rcases hm with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
        · simp only [certcheck_mach.Ev.Barrier.injEq] at h; exact h.1.symm
        · cases h
      rw [hbars]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have hlt := B.1 (fun _ _ he => by cases he) a ha
      simpa [heq_step] using hlt
    | Branch _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
      obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
      have e := Result.ok_injective hte; simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e; exact ih
    | Fails _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
      obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
      rw [ite_eq_iff] at hte
      rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
      · have e := Result.ok_injective hte; simp only [Prod.mk.injEq] at e
        exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
      · have e := Result.ok_injective hte; simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e; exact ih
    | Gc _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      iterate 9 obtain ⟨_, -, hte⟩ := (bind_eq_ok _ _ _).mp hte
      have e := Result.ok_injective hte; simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e; exact ih
    | End _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp at hte
    | Bad _ =>
      simp only [certcheck_mach.path_check.tgt_event] at hte
      have e := Result.ok_injective hte; simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e; exact ih

private theorem paired_results_src_row_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    {step ss : Std.U32} (hpair : (step, ss) ∈ px.pairs.val) :
    ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o := by
  obtain ⟨n, hn, hp_get⟩ := List.getElem_of_mem hpair
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have hok1 : ok1 = true := by
    by_cases hk : ok1 = true
    · exact hk
    · simp [hk] at h
  have inv : ok1 = true → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => s.2.2.2.1 = true → n < s.2.2.2.2.val → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o)
      (fun s => s.2.2 = true → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o)
      ?_ ?_ _ _ (fun _ hlt => by simp at hlt) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou hstep
      unfold certcheck_mach.path_check.paired_results_loop.body at hstep
      dsimp only at hstep hou
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨-, hstep⟩ | ⟨-, hstep⟩
      swap
      · simp at hstep
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨hk1, hstep⟩ | ⟨-, hstep⟩
      swap
      · simp at hstep
      peel_bind hstep as ⟨ts, ss'⟩ with hq
      obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
      peel_bind hstep as ⟨r, a1, sn1⟩ with hpr
      change (Std.bind _ _) = _ at hstep
      peel_bind hstep as ⟨a2, ou1, ok2, sn2⟩ with hm
      peel_bind hstep as i2 with hi2
      have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
      have hstep_eq := ControlFlow.cont.inj (Result.ok_injective hstep)
      subst hstep_eq
      dsimp only
      intro hk2 hlt'
      by_cases hin : n = i.val
      · have ess : ss' = ss := by
          have hp_i : px.pairs.val[i.val]? = some (step, ss) := by
            rw [← hin, List.getElem?_eq_getElem hn, hp_get]
          have hp_eq : px.pairs.val[i.val]? = some (ts, ss') := by
            rw [List.getElem?_eq_getElem hlt, eq]
          exact congrArg Prod.snd (Option.some.inj (hp_eq.symm.trans hp_i))
        subst ess
        unfold certcheck_mach.path_check.pair_results at hpr
        obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp hpr
        exact ⟨o, ho⟩
      · exact hou hk1 (by omega)
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou hstep
      unfold certcheck_mach.path_check.paired_results_loop.body at hstep
      dsimp only at hstep hou
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨hlt, hstep⟩ | ⟨hge, hstep⟩
      · rw [ite_eq_iff] at hstep
        rcases hstep with ⟨-, hstep⟩ | ⟨hnk, hstep⟩
        · obtain ⟨_, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
        · have e := ControlFlow.done.inj (Result.ok_injective hstep)
          subst e; exact fun hf => absurd hf hnk
      · have e := ControlFlow.done.inj (Result.ok_injective hstep)
        subst e
        have hlen : px.pairs.val.length ≤ i.val := by
          have : ¬ i.val < px.pairs.val.length := by simpa [alloc.vec.Vec.len] using hge
          omega
        intro hdone
        exact hou hdone (by omega)
  exact inv hok1

private theorem mapGet_bar_res_of_pair (R : Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fl : Std.U32}
    (hins : sb.instrs.val[z.2.2.2.1.val]? = some (.Prim ds .MapGetElements pa (some fl)))
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some fl)) = ok (some key))
    {arP arQ : BeamcCore.Opt.ssa_sym.sym.Arena} {psP : certcheck_mach.path_check.P} {wP wQ : Std.U64}
    {rr : alloc.vec.Vec Std.U32} {key}
    (hpb : certcheck_mach.path_check.pair_barrier arP X.f X.cert.paths.val[pi.val] z.2.1 key wP =
      ok (some rr, arQ, psP, wQ))
    (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (hnb0 : psS0.next_bar.val = psS0.next_pair.val)
    (logZ : BeamcProofs.SsaSym.Ext.Log z.2.1 = BeamcProofs.SsaSym.Ext.Log psS0)
    (curZ : z.2.1.next_bar.val = z.2.1.next_pair.val)
    {bar} (hbT : ps'.bars.val[psT.bars.val.length]? = some bar)
    (hlen_bar : bar.results.val.length = ds.val.length + 1) :
    ((∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = bar.results.val) ∧
      ∃ (ss : Std.U32) (b0 k0 : Std.Usize),
        (∀ px, X.cert.paths.val[pi.val]? = some px →
          px.pairs.val[psT.bars.val.length]? = some (step, ss)) ∧
        certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
          ok (some (b0, k0, false))) ∨
      (∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = []) := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he; have := h2.blk; rw [he] at this; simp at this
  have syZ : SrcSync X pi 0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  obtain ⟨-, -, -, curZ', -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  obtain ⟨barz, hbz, hpz, -⟩ := pair_barrier_pairs hpb
  obtain ⟨-, -, -, bar0, hbS, hbT0, -⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  obtain ⟨vals0, nres0, ar10, res0, hlast0, heq_len0, hres0_len, hb10⟩ := tgt_event_bar_vals hte
  have hb20 : ps'.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res0, epoch := st.epoch } := by rw [hb10]; simp
  have ebar0 := Option.some.inj (hbT.symm.trans hb20)
  have hres_eq : bar.results = res0 := by rw [ebar0]
  have est : barz.step = step := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at hbz
    rw [← Option.some.inj hbz]
    rw [hb10, List.getElem?_append_right (Nat.le_refl _)] at hbT0
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT0
    rw [← hbT0]
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
  have rest := rtg_to_last h1 chE last
  obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
  have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
    rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
  obtain ⟨c, paired⟩ := walk_count h1 nb c0
    ⟨by dsimp only; omega, fun j hj => by dsimp only at hj; omega⟩ rest h2.going
  obtain ⟨arm, harm, hfr⟩ := h2.harm
  obtain ⟨r1, r2, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
  have hnp_eq : z.2.1.next_pair.val = psT.bars.val.length := (r4 paired).1.symm.trans (curZ'.trans hn)
  have hpz_mem : (step, z.2.1.step) ∈ X.cert.paths.val[pi.val].pairs.val := by
    rw [← est]; exact List.mem_of_getElem? hpz
  have runs : fr ≠ ssa_sym.sym.NONE → z.2.2.2.1.val ≤ fr.val := fun hne =>
    Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hne, rfl⟩
  obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
  have hsr_ex : ∃ o, certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] z.2.1.step = ok o := by
    have ht0 := ht
    unfold TgtAt at ht0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hpr0, -, -, _⟩ := ht0
    exact paired_results_src_row_ok hpr0 hpz_mem
  obtain ⟨o_sr, ho_sr⟩ := hsr_ex
  obtain ⟨b'', k'', l'', e_sr, eb, ek⟩ := src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr
    (by simpa using r1) (List.getElem?_eq_some_iff.mp hins).1 runs ho_sr
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
      tgt_rest R ht hy hs
    unfold TgtAt at ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hwS⟩ := ht
    obtain ⟨nET, wET⟩ := walkRun_append_mstep runT hwS
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
    have hpwET := bars_pairwise_lt_bv sf wET rfl cr0 rfl
    rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]; exact hpwET
  have huniq : ∀ (j1 j2 : Nat) (x1 x2 : Std.U32),
      X.cert.paths.val[pi.val].pairs.val[j1]? = some (step, x1) →
      X.cert.paths.val[pi.val].pairs.val[j2]? = some (step, x2) → x1 = x2 := by
    intro j1 j2 x1 x2 h1' h2'
    obtain ⟨_, _, _, _, _, fo, arE, psE, wE, hs', hwalk', hbad', hall'⟩ := src_walk_of_accepted hA
    obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
    have nbE : ∀ e', fo ≠ .Bad e' := by
      intro e' he'; have := hbad' e' he'; subst this; exact src_walk_nv hwalk' he'
    obtain ⟨-, hpairE⟩ := hall' nbE
    have hj1 : j1 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp h1').1
    have hj2 : j2 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp h2').1
    have hpairE_inv : ∀ idx < psE.next_pair.val, ∃ q b,
        (X.cert.paths.val[pi.val]).pairs.val[idx]? = some q ∧ psE.bars.val[idx]? = some b ∧ q.1 = b.step := by
      obtain ⟨biE, gE, chE', lastE'⟩ := src_walk_trace hwalk' nbE hne
      have paired0 : Paired X.cert.paths.val[pi.val] psS0 := ⟨by omega, fun idx hidx => by omega⟩
      cases hg : gE with
      | true =>
        intro idx hidx
        obtain ⟨q, b, hq, hb, hqb, -⟩ := (walk_count chE' nbE c0 paired0 .refl hg).2.2 idx hidx
        exact ⟨q, b, hq, hb, hqb⟩
      | false =>
        subst hg
        have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
            (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
        rcases Relation.ReflTransGen.cases_tail chE' with hrefl | ⟨xPrev, chPrev, stepLast⟩
        · exact absurd hrefl.symm hne_end
        · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
          have hpPrev := (walk_count chPrev nbE c0 paired0 (.single stepLast) gu).2
          cases fo with
          | Edge tE aE =>
            intro idx hidx
            obtain ⟨q, b, hq, hb, hqb, -⟩ := (edge_paired stepLast nbE rfl hpPrev).2 idx hidx
            exact ⟨q, b, hq, hb, hqb⟩
          | Exit tsE =>
            obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
            obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
            simp only [Prod.mk.injEq] at heq'
            obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
            subst heqE; subst heqO
            obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
              src_block_spec hblk' nbE
            have nbR' : ∀ e', left' ≠ some (.Bad e') := by
              intro e' he'
              rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
              · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
              · rw [he'] at hl'; cases hl'
            obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
            have hpR' := r4' hpPrev
            rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
            · cases h'
            · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
              · intro idx hidx
                obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨c1', -, -, -, hbif'⟩
                · intro idx hidx
                  have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                    hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                  obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                  exact ⟨q, b, hq, hb, hqb⟩
                · obtain ⟨_, _, _, _, _, _, hpb', -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht' hsb' hbif'
                  obtain ⟨bar', hb', hq', _⟩ := pair_barrier_pairs hpb'
                  obtain ⟨-, hh'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb'
                  have eb' : ps3'.bars = psR'.bars := congrArg (·.1.1.1) hh'
                  have e0' := hpR'.1
                  intro idx hidx
                  by_cases hlast : idx = psR'.next_pair.val
                  · subst hlast
                    exact ⟨_, bar', hq', by rw [eb', ← e0']; exact hb', rfl⟩
                  · have hltR : idx < psR'.next_pair.val := by
                      have hlt1 : idx < ps3'.next_pair.val := hidx
                      have hc1 : ps3'.next_pair.val = psR'.next_pair.val + 1 := c1'
                      omega
                    obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hltR
                    exact ⟨q, b, hq, by rw [eb']; exact hb, hqb⟩
          | Raise cR rR =>
            obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
            obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
            simp only [Prod.mk.injEq] at heq'
            obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
            subst heqE; subst heqO
            obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
              src_block_spec hblk' nbE
            have nbR' : ∀ e', left' ≠ some (.Bad e') := by
              intro e' he'
              rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
              · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
              · rw [he'] at hl'; cases hl'
            obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
            have hpR' := r4' hpPrev
            rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
            · cases h'
            · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
              · intro idx hidx
                obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
                · intro idx hidx
                  have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                    hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                  obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                  exact ⟨q, b, hq, hb, hqb⟩
                · cases h'
          | Bad eE => exact absurd rfl (nbE eE)
    have hbarE_eq : psE.bars = psS0.bars := by
      obtain ⟨biE, gE, chE', _⟩ := src_walk_trace hwalk' nbE hne
      exact congrArg (·.1) (walk_cursors chE' nbE).log
    obtain ⟨q1, b1, hq1, hb1, hqb1⟩ := hpairE_inv j1 hj1
    obtain ⟨q2, b2, hq2, hb2, hqb2⟩ := hpairE_inv j2 hj2
    have eq1 : q1 = (step, x1) := Option.some.inj (hq1.symm.trans h1')
    have eq2 : q2 = (step, x2) := Option.some.inj (hq2.symm.trans h2')
    rw [eq1] at hqb1; rw [eq2] at hqb2
    rw [hbarE_eq] at hb1 hb2
    have hl1 := (List.getElem?_eq_some_iff.mp hb1).1
    have hl2 := (List.getElem?_eq_some_iff.mp hb2).1
    have hpw := List.pairwise_iff_getElem.mp hpwS
    have e_eq : j1 = j2 := by
      by_contra hne_j
      rcases Nat.lt_or_gt_of_ne hne_j with lt | gt
      · have := hpw j1 j2 hl1 hl2 lt
        have hb1' : psS0.bars.val[j1]'hl1 = b1 := Option.some.inj ((List.getElem?_eq_getElem hl1).symm.trans hb1)
        have hb2' : psS0.bars.val[j2]'hl2 = b2 := Option.some.inj ((List.getElem?_eq_getElem hl2).symm.trans hb2)
        rw [hb1', hb2'] at this; rw [← hqb1, ← hqb2] at this; exact Nat.lt_irrefl _ this
      · have := hpw j2 j1 hl2 hl1 gt
        have hb1' : psS0.bars.val[j1]'hl1 = b1 := Option.some.inj ((List.getElem?_eq_getElem hl1).symm.trans hb1)
        have hb2' : psS0.bars.val[j2]'hl2 = b2 := Option.some.inj ((List.getElem?_eq_getElem hl2).symm.trans hb2)
        rw [hb1', hb2'] at this; rw [← hqb1, ← hqb2] at this; exact Nat.lt_irrefl _ this
    subst e_eq
    exact congrArg Prod.snd (Option.some.inj (h1'.symm.trans h2'))
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0', env, rd, ar4, br, bf, trs, al, -, -, hpr, -, -, hw⟩ := ht
  have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  obtain ⟨⟨e0, he0, hst0⟩, he_len⟩ := paired_results_mapGet_entry hpr hpz_mem huniq
    (b := b'') (k := k'') (l := l'')
    (by rw [ho_sr, e_sr])
    (by rw [eb, hbw]; exact h2.hsb) (by rw [ek]; exact hins) ⟨_, hkey⟩
  dsimp only [BeamcProofs.CertCheck.CutWalk.startP] at hbr
  rw [← hbr] at he0 he_len
  obtain ⟨v, hv⟩ := lastAt_some ⟨e0, he0, hst0⟩
  obtain ⟨e, he, hst, he2⟩ := lastAt_mem hv
  cases l'' with
  | true =>
    have hv_len : v.val.length = 0 := by
      have := he_len e he hst
      rwa [he2] at this
    exact .inr ⟨e, he, hst, by rw [he2]; exact List.eq_nil_of_length_eq_zero hv_len⟩
  | false =>
    have hv_len : v.val.length = ds.val.length + 1 := by
      have := he_len e he hst
      rwa [he2] at this
    have hbar_len : res0.val.length = ds.val.length + 1 := by rwa [← hres_eq]
    have hres_eq_v : res0.val = v.val := by
      rw [heq_len0 (by rw [hlast0 v hv, hv_len, ← hbar_len, hres0_len]), hlast0 v hv]
    exact .inl ⟨⟨e, he, hst, by rw [he2, ← hres_eq_v, ← hres_eq]⟩,
      z.2.1.step, b'', k'',
      fun px hpx' => by
        have hpx_eq : px = X.cert.paths.val[pi.val] :=
          Option.some.inj (hpx'.symm.trans (List.getElem?_eq_getElem hpx))
        rw [hpx_eq, ← hn, ← est]; exact hpz,
      by rw [ho_sr, e_sr]⟩

theorem bar_pair (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (notSend : op ≠ certcheck_mach.path_check.B_SEND)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (small : X.f.blocks.val.length < 2 ^ 32) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧ σ1.currentModule = X.m ∧
      AtBarrier X.f X.base σ1 ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      ((∃ b k sb ins key, PairRow X σ1 b k sb ins key ∧ op = key.1 ∧ imm.val = key.2.1.val ∧
        args.val.length = key.2.2.val.length ∧
        (∀ d m fn us eg, ins = .CallBif d m fn us eg → ResNamed ar psT ps' step) ∧
        -- a paired result of the barrier is a destination of the row (SRC-ROW-AT-DST), so has the destination type
        ((∀ ds pa tf, ins ≠ .Prim ds .MapGetElements pa (some tf)) →
          ∀ {T : BeamcCore.Opt.ssa.ValType},
          (∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
          X.f.val_types.val[d.val]? = some T) → SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr →
          ar2.overflow = false → ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some T) ∧
        -- the barrier's results are the paired values
        ((∀ ds pa tf, ins ≠ .Prim ds .MapGetElements pa (some tf)) →
          SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false → ResNamed ar psT ps' step) ∧
        (∀ vs, (∀ d a x, ins ≠ .Prim d .ReRaise a x) →
          (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) → AllTy X.f key.2.2.val .Term →
          (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs) ∧
        -- at any row, `ReRaise`'s too, whose raw stack trace is its tuple in memory
        (∀ vs, (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) → AllTy X.f key.2.2.val .Term →
          (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
          ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
            WordIs X u (heapView X.arch X.prog σt) (argWord j) v) ∧
        -- result count for `MapGetElements`: `ds.len` when `fl = none`, `ds.len + 1` when `fl = some _`
        (∀ ds pa fl, ins = .Prim ds .MapGetElements pa fl →
          SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.results.val.length = (if fl.isSome then ds.val.length + 1 else ds.val.length) ∧
          (fl.isSome = true →
            ((∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = bar.results.val) ∧
              ∃ (ss : Std.U32) (b0 k0 : Std.Usize),
                (∀ px, X.cert.paths.val[pi.val]? = some px →
                  px.pairs.val[psT.bars.val.length]? = some (step, ss)) ∧
                certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
                  ok (some (b0, k0, false))) ∨
              (∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = []))) ∧
        -- the paired source row at this barrier's index is `(b, k)`
        (∀ px ss b0 k0,
          X.cert.paths.val[pi.val]? = some px →
          px.pairs.val[psT.bars.val.length]? = some (step, ss) →
          certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b0, k0, false)) →
          b0.val = b ∧ k0.val = k)) ∨
      (op = certcheck_mach.path_check.B_CALL_BIF ∧ ∃ (m fn : U32) (vs : List FullVal) (own : Bool),
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ (if own then [1#u64] else []) ∧
        BifRow X σ1 m fn vs own ∧ (own = true → ResNamed ar psT ps' step) ∧
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
        ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs) ∨
      (op = certcheck_mach.path_check.B_TAIL_APPLY ∧ imm.val = [] ∧
        -- its paired result is a node of the target's own
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (m fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vm vf : FullVal) (vs : List FullVal),
          ApplyRow X σ1 b sb m fn us vm vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vm :: vf :: vs))) := by
  have na := lk.op hsg hi
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := srcPart_of_stop R ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  rw [hseen] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have preY : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  rcases src arS0 psS0 wS0 hs with ⟨b0, k0, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, -, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · exfalso
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al preY hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, coh1, frz, pk, -⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv
      BeamcProofs.CertCheck.BootShape.termLane hs sy hnp hmod hpcσ env S link eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have heldZ := src_sync_held hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have nov0 := (src_sync_facts_of hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0
    (fun _ _ => by omega)).2.2.2.2.1
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have resEq : SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results = res := by
    intro sf tr ct no2 bar hbT
    obtain ⟨-, res1, r1, r2, -⟩ := tgt_bar_pend R gcG ht hs hpc hsg sf ct hi hte no2 p2
    rw [r2] at hbT
    cases Option.some.inj hbT
    rw [hbar] at r1
    exact (congrArg (·.results) (Option.some.inj r1)).symm
  have ns := safeFrom_now at1.safe
  -- an exception edge's block
  have hand : ∀ {k : Nat} {d m fn us} {t : BeamcCore.Opt.ssa.BlockId},
      sb.instrs.val[k]? = some (.CallBif d m fn us (some t)) →
      (t : U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] :=
    fun h => handler_ok S.struct small h2.hsb h
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy)
      (BeamcProofs.CertCheck.Walk.facts_back (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres).1 fa)).1
  -- a pair whose operands the source reads, `a` an arena after it: what its words are
  have finW : ∀ {a2 a3 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      {vs : List FullVal},
      certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
      Fr a3 a → EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
      AllTy X.f key.2.2.val .Term →
      (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
      args.val.length = key.2.2.val.length ∧ ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
        WordIs X u (heapView X.arch X.prog σt) (argWord j) v := by
    intro a2 a3 a q w1 w2 rr key vs hpb Fe fF Fa dom ty reads
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    have Fc : Fr a2 a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    obtain ⟨nov2, pc2⟩ := fr_down Fc nova bd
    have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pc2.length_le bd
    have p02 : absArena z.1 <+: absArena a2 := Fa.2 nov2 bd2
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (ext_prefix (p02.trans pc2))
    have preS : arS.nodes.val <+: a.nodes.val := ext_prefix ((frz.trans (Fa.trans Fc)).2 nova bd)
    have env2 := envDenote_prefix at1.env p02
    obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, vle, snd, mvs⟩ := bar_val coh1 fa preA fF
      BeamcProofs.CertCheck.BootShape.termLane side aliveLt envT hnames.2.1
      (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
      (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8)
    obtain ⟨-, -, rec3⟩ := id (hrec z.2.1 logZ)
    obtain ⟨bar2, hb2, runs⟩ := SameArgs.pair_barrier_runs hpb
    rw [hbz] at hb2
    cases hb2
    have runs := fun j hj => (runs j hj).mono Fe
    obtain ⟨bar3, n, hb3, hn, hlen⟩ := pair_barrier_len hpb
    obtain ⟨bar4, hb4, hop4, -⟩ := CallVals.pair_barrier_op hpb
    rw [hbz] at hb3 hb4
    cases hb3
    cases hb4
    have hop4 : op = key.1 := hop4
    have hn0 : n = 0#usize := by
      rw [← hop4, spArgs_zero na] at hn
      exact (Result.ok_injective hn).symm
    have hlen : args.val.length = key.2.2.val.length := by
      rw [hn0] at hlen
      simpa using hlen
    have key2 := words_of_runs runs nova bd env2 dom S.raw envT fF.2.2.1 ty
      (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec z.2.1 logZ).1 ls hls)) vle
      (mvs z.2.1 (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
        (past_stop R hi (fun _ h => by cases h) hep mvi hs fF (p3.trans (ext_prefix (p02.trans pc2))) heldZ envT hlit
          hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
            (lt_of_lt_of_le hj (preY.trans preA).length_le) h)) reads
    refine ⟨hlen, fun j u v hu hv => ?_⟩
    obtain ⟨hj, y', ri, k2⟩ := key2 j u v hu hv
    have hj : j < args.val.length := hj
    rw [old _ (RetWords.resolveAll_lt R hres ia fa.2.2.1 fa.1 j hj (nn j hj)),
      words cohE hP.1.1.2.2 hP.1.1.2.1 j hj] at k2
    exact ⟨y', fun n => Option.some.inj (ri.1 n), fun r => by rw [← hnames.2.2]; exact ri.2 r, k2⟩
  -- at operands that are no raw stack traces they are the values
  have fin : ∀ {a2 a3 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      {vs : List FullVal},
      certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
      Fr a3 a → EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
      (∀ u ∈ key.2.2.val, ¬ BeamcProofs.SsaSym.Ext.RawId X.f u) →
      AllTy X.f key.2.2.val .Term →
      (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
      ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
    intro a2 a3 a q w1 w2 rr key vs hpb Fe fF Fa dom nr ty reads
    obtain ⟨len, key2⟩ := finW hpb Fe fF Fa dom ty reads
    have hl := (SameArgs.reads_at reads).1
    unfold ArgsRepr
    rw [List.forall₂_iff_get]
    refine ⟨by simp; omega, fun j h1 h3 => ?_⟩
    have hj : j < key.2.2.val.length := by
      have h : j < args.val.length := by simpa using h1
      omega
    obtain ⟨y', e, -, k2⟩ := key2 j _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem h3)
    rw [e (nr _ (List.getElem_mem hj))] at k2
    simpa using k2
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  · -- an SSA row
    have r' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have fF := endFacts_sync hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 r')
    have runs := next_runs h2 hstep hl
    have hleft := h2.left
    have hsb := h2.hsb
    have hbu := h2.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft
    subst hleft
    obtain ⟨-, -, takes, r, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
    simp only at hl
    subst hl
    obtain rfl := row_left_none hl1
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq fF hbz logZ p3 at1 frz hn runs
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, hedge, s3, a2, hsym, nov2, hbn⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
    rcases hbn with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind⟩ |
      ⟨⟨ds, pa, e, eins⟩, hkind, key, ps1, a3p, rr, w1p, ps2, ar4, flag, hkey, hpb, nov3, hlen, -, hpd, -, -, -, -, -, hara⟩
    swap
    · subst eins
      subst hara
      rw [hbu, hsb] at hbk
      cases hbk
      obtain ⟨hkop, hkimm⟩ := mapGet_barrier_key hkey
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hop5 : op = key.1 := hbop
      have hna := key_arith hkey (hop5 ▸ na)
      have Fe : Fr a3p a := BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpd
      have Fz : Fr arz a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
      have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
      have klen : args.val.length = key.2.2.val.length := by
        obtain ⟨_, n, hb3, hn, h⟩ := pair_barrier_len hpb
        rw [hbz] at hb3; cases hb3
        rw [← hop5, spArgs_zero na] at hn
        cases Result.ok_injective hn
        simpa using h
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey, hna⟩⟩, at1.safe,
        .inl ⟨b', k.val, sb, .Prim ds .MapGetElements pa (some e), key,
          ⟨rows, hsb, hins, at1.pc, hkey, (fun _ _ _ _ _ e' => by cases e'), S.raw, S.uniq,
            fun ds' pop' us' fl' heq hmap => by
              cases heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
            fun _ _ _ _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro ⟨_, _, _, _, _, h⟩; cases h)⟩,
          hbop, hbimm, klen, (fun _ _ _ _ _ e' => by cases e'),
          (fun nm => absurd rfl (nm ds pa e)),
          (fun nm => absurd rfl (nm ds pa e)),
          (fun vs np sub ty reads => fin hpb Fe fF Fz (fun u hu => dom u (sub u hu))
            (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
              np u (sub u hu)) ty reads),
          (fun vs sub ty reads => (finW hpb Fe fF Fz (fun u hu => dom u (sub u hu)) ty reads).2),
          (fun ds' pa' fl' heq sf tr ct no2 bar hbT => by
            cases heq
            have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
              simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]; have := fF.2.1; omega
            have nova : a.overflow = false := fF.1.2.2.1
            have Fc : Fr a2 a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
            have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE :=
              Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
            obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey hna
            have hres1 : rr = res := by
              obtain ⟨bar', hb1', e', -⟩ := pair_barrier_shape hpb
              rw [hbz] at hb1'; cases hb1'; exact e'
            have hds_l : s3.defs.val.length = ds.val.length := by
              have := congrArg List.length hd0
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
            have hlen_eq : bar.results.val.length = ds.val.length + 1 := by
              rw [resEq sf tr ct no2 bar hbT, ← hres1, hlen, hds_l]
            refine ⟨by simpa using hlen_eq, fun _ =>
              mapGet_bar_res_of_pair R gcG hA ht hpc hsg sf ct hi hte hs h1 h2 hins hkey hpb hn hnb0 logZ curZ hbT hlen_eq⟩),
          (fun px ss b0 k0 hpx' hpair hsr => by
            have epx : px = X.cert.paths.val[pi.val] := Option.some.inj (hpx'.symm.trans (List.getElem?_eq_getElem hpx))
            subst epx
            have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
              intro he; have := h2.blk; rw [he] at this; simp at this
            obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
            have rest := rtg_to_last h1 chE last
            obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
            have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
              rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
            obtain ⟨c, paired⟩ := walk_count h1 nb c0
              ⟨by omega, fun j hj => by have hj' : j < psS0.next_pair.val := hj; omega⟩ rest h2.going
            obtain ⟨barz, hb1, hpz, -⟩ := pair_barrier_pairs hpb
            obtain ⟨r1, -, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
            have hnp_eq : psz.next_pair.val = psT.bars.val.length := (r4 paired).1.symm.trans (curZ.trans hn)
            rw [hnp_eq] at hpz
            have ess : ss = psz.step := congrArg Prod.snd (Option.some.inj (hpair.symm.trans hpz))
            subst ess
            obtain ⟨arm, harm, hfr⟩ := h2.harm
            have hr1 : psz.step.val = x'.2.1.step.val + k.val := by
              have : (0#usize : Std.Usize).val = 0 := rfl
              simpa [this] using r1
            obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
            obtain ⟨b'', k'', l'', e, eb, ek⟩ := src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr
              hr1 (List.getElem?_eq_some_iff.mp hins).1 runs hsr
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact ⟨eb.trans hbw, ek⟩)⟩⟩
    rw [hbu, hsb] at hbk
    cases hbk
    obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    have hop5 : op = key.1 := hbop
    have hna := key_arith hkey (hop5 ▸ na)
    have plain : ∀ a b c d, ins ≠ .Send a b c d := by
      rintro _ _ _ _ rfl
      have h := hkey
      unfold certcheck_mach.path_check.barrier_key at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      exact notSend (hbop.trans (by rw [← e]))
    obtain rfl : a = a3 := by
      cases hbind with
      | results _ _ e => exact e
      | send h => exact absurd h (plain _ _ _ _)
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    have Fe : Fr a3p a := BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
    have Fc : Fr a2 a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have Fz : Fr arz a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (ext_prefix ((Fz.trans Fc).2 nova bd))
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey hna
    have hres1 : rr = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hpb
      rw [hbz] at hb1
      cases hb1
      exact e
    have resTy : ∀ {T : BeamcCore.Opt.ssa.ValType},
        (∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
        X.f.val_types.val[d.val]? = some T) → ∀ r ∈ rr.val, ∀ u, ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some T := by
      intro T ty r hr u hu
      cases hbind with
      | send h => exact absurd h (plain _ _ _ _)
      | results _ _ _ dst1 =>
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hr
        have hjd : j < (s3.defs.val.map (·.1)).length := by
          rw [List.length_map, hlen]
          exact hj
        have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd
          (dst1 j _ r (List.getElem?_eq_getElem hjd) (by rw [List.getElem?_eq_getElem hj, ej]))
        rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at h
        have e : u = (s3.defs.val.map (·.1))[j] := by
          have h := Option.some.inj h
          injection h
        have m : u ∈ s3.defs.val.map (·.1) := by
          rw [e]
          exact List.getElem_mem hjd
        rw [hd0] at m
        exact ty u m
    have resVal : (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results = res) →
        ar2.overflow = false → ∀ r ∈ rr.val, r ∈ res.val → ∃ u, ar.nodes.val[r.val]? = some (.Val u) := by
      intro resNew no2 r hr hr'
      cases hbind with
      | send h => exact absurd h (plain _ _ _ _)
      | results _ _ _ dst1 =>
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hr
        have hjd : j < (s3.defs.val.map (·.1)).length := by
          rw [List.length_map, hlen]
          exact hj
        have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd
          (dst1 j _ r (List.getElem?_eq_getElem hjd) (by rw [List.getElem?_eq_getElem hj, ej]))
        obtain ⟨vals, arf, res0, _, hvals, l1, hfin, hb1⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
        have hb2 : ps'.bars.val[psT.bars.val.length]? =
            some { step, op, imm, args, results := res0, epoch := st.epoch } := by
          rw [hb1]
          simp
        obtain rfl : res0 = res := resNew _ hb2
        have gF := BeamcProofs.CertCheck.CutWalk.finishBarrier_grow gcG.2 hfin
        have no1 : arf.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF no2
        have pre1 : arf.nodes.val <+: a.nodes.val :=
          gF.1.trans ((p2.trans p3).trans (ext_prefix ((Fz.trans Fc).2 nova bd)))
        by_cases lt : r.val < ar.nodes.val.length
        · have h0 := List.getElem?_eq_getElem lt
          have h1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? preA h0
          rw [h] at h1
          exact ⟨_, h0.trans h1.symm⟩
        · rcases l1.2.2.2 r hr' with hv | hv
          · have resV : BeamcProofs.CertCheck.ResVal.ResVal psT ar := by
              have ht' := ht
              unfold TgtAt at ht'
              obtain ⟨_, _, _, w1, ar3', st0', env', rd', ar4, br, bf, trs, al', -, -, hpr, -, -, hw⟩ := ht'
              have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
                (walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
              exact BeamcProofs.CertCheck.ResVal.resVal_run R gcG (WalkRun.iter hw hi) (.inr fun _ h => by cases h)
                (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env' rd' lits bf br trs al') rfl hpr no4)
            rcases BeamcProofs.CertCheck.ResVal.valsVal_of hvals resV r hv with hV | ⟨j, hj⟩
            · exact hV
            · exfalso
              have h1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hj
              rw [h] at h1
              cases h1
          · exfalso
            obtain ⟨-, lt1⟩ := hv no1
            have h0 := List.getElem?_eq_getElem lt1
            have h1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre1 h0
            rw [h] at h1
            obtain ⟨k', hk'⟩ := l1.2.2.1 no1 r.val _ (by omega) h0
            rw [hk'] at h1
            cases h1
    have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
    have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
    have klen : args.val.length = key.2.2.val.length := by
      obtain ⟨_, n, hb3, hn, h⟩ := pair_barrier_len hpb
      rw [hbz] at hb3
      cases hb3
      rw [← hop5, spArgs_zero na] at hn
      cases Result.ok_injective hn
      simpa using h
    refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey, hna⟩⟩, at1.safe,
      .inl ⟨b', k.val, sb, ins, key, ⟨rows, hsb, hins, at1.pc, hkey,
          fun _ _ _ _ _ e => hand (hins.trans (congrArg some e)), S.raw, S.uniq,
          fun ds' pop' us' fl' heq hmap => by
            subst heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
          fun _ _ _ _ heq => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
            (by rw [heq]; rintro ⟨_, _, _, _, _, h⟩; cases h)⟩, hbop, hbimm, klen, fun _ _ _ _ _ e => ?_,
        fun _ _ ty sf tr ct no2 bar hbT r hr => ?_,
        fun _ sf tr ct no2 => .inl fun bar hbT r hr => ?_,
        fun vs np sub ty reads => fin hpb Fe fF Fz (fun u hu => dom u (sub u hu))
          (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) ins (List.mem_of_getElem? hins)
            np u (sub u hu)) ty reads,
        fun vs sub ty reads => (finW hpb Fe fF Fz (fun u hu => dom u (sub u hu)) ty reads).2,
        fun ds' pa' fl' heq sf tr ct no2 bar hbT => by
          have hds_l : s3.defs.val.length = ds'.val.length := by
            have := congrArg List.length hd0
            rw [heq] at this
            simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
          cases fl' with
          | none =>
            refine ⟨by rw [resEq sf tr ct no2 bar hbT, ← hres1, ← hlen, hds_l]; simp, fun h => by cases h⟩
          | some e' =>
            subst heq
            have hlen1 := src_row_mapGet_some_len_bv hrow (by rw [hbu]; exact hsb) hins huses hsy hsym hkind hkey hpb
            have hlen_eq : bar.results.val.length = ds'.val.length + 1 := by
              rw [resEq sf tr ct no2 bar hbT, ← hres1, hlen1, hds_l]
            refine ⟨by simpa using hlen_eq, fun _ =>
              mapGet_bar_res_of_pair R gcG hA ht hpc hsg sf ct hi hte hs h1 h2 hins hkey hpb hn hnb0 logZ curZ hbT hlen_eq⟩,
        (fun px ss b0 k0 hpx' hpair hsr => by
          have epx : px = X.cert.paths.val[pi.val] := Option.some.inj (hpx'.symm.trans (List.getElem?_eq_getElem hpx))
          subst epx
          have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
            intro he; have := h2.blk; rw [he] at this; simp at this
          obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
          have rest := rtg_to_last h1 chE last
          obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
          have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
            rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
          obtain ⟨c, paired⟩ := walk_count h1 nb c0
            ⟨by omega, fun j hj => by have hj' : j < psS0.next_pair.val := hj; omega⟩ rest h2.going
          obtain ⟨barz, hb1, hpz, -⟩ := pair_barrier_pairs hpb
          obtain ⟨r1, -, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
          have hnp_eq : psz.next_pair.val = psT.bars.val.length := (r4 paired).1.symm.trans (curZ.trans hn)
          rw [hnp_eq] at hpz
          have ess : ss = psz.step := congrArg Prod.snd (Option.some.inj (hpair.symm.trans hpz))
          subst ess
          obtain ⟨arm, harm, hfr⟩ := h2.harm
          have hr1 : psz.step.val = x'.2.1.step.val + k.val := by
            have : (0#usize : Std.Usize).val = 0 := rfl
            simpa [this] using r1
          obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
          obtain ⟨b'', k'', l'', e, eb, ek⟩ := src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr
            hr1 (List.getElem?_eq_some_iff.mp hins).1 runs hsr
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          exact ⟨eb.trans hbw, ek⟩)⟩⟩
    · subst e
      exact .inr (bif_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hins hkey hpb runs hn)
    · rw [resEq sf tr ct no2 bar hbT, ← hres1] at hr
      exact resTy ty r hr
    · rw [resEq sf tr ct no2 bar hbT] at hr
      exact resVal (fun bar hb => resEq sf tr ct no2 bar hb) no2 r (by rw [hres1]; exact hr) hr
  · -- a `TailCallBif` or a `TailCallApply`: the src walk ends there
    have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he
      have := h2.blk
      rw [he] at this; simp at this
    have nb : ∀ e, fo ≠ .Bad e := by
      intro e he
      have := hbad e he
      subst this
      exact src_walk_nv hwalk he
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    obtain ⟨e1, -⟩ := walk_exit_tail (rtg_to_last h1 chE last) last nb h2 hidx hleft hst
    simp only at e1
    subst e1
    have fF := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
    have reach' : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b', sb.instrs.val.length) := hidx ▸ at1.reach
    have rows := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
    have pcT : σ1.frame.point.pc = blockPc X.f X.base b' + sb.instrs.val.length := by rw [← hidx]; exact at1.pc
    -- the pair's one result is a node of the target's own
    have own : ∀ {a2 : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
        {rr : alloc.vec.Vec U32} {r' : U32}
        {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
        certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 =
          ok (some rr, arE, q, w2) → Fr z.1 a2 → res.val = [r'] →
        SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u) := by
      intro a2 q w1 w2 rr r' key hpb Fz hr' sf tr ct no2 bar hbT r hr u hu
      have bd : (absArena arE).length < BeamcProofs.SsaSym.NONE := by
        simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
        have := fF.2.1; omega
      have preA : ar.nodes.val <+: arE.nodes.val := ((p1.trans p2).trans p3).trans
        (ext_prefix ((Fz.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb)).2 fF.1.2.2.1 bd))
      have one : bar.results.val = [r'] := by
        rw [resEq sf tr ct no2 bar hbT]
        exact hr'
      obtain ⟨n, hf, -⟩ := tail_fresh R gcG hA ht hpc hsg sf ct hi hte no2 hs h1 h2 hidx hleft hst hn bar r' hbT one
      rw [one] at hr
      obtain rfl := List.mem_singleton.mp hr
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at hf
      cases hf
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩
    swap
    · -- a `TailCallApply`
      obtain ⟨-, uses, ops, a2, ts', us, rr, r', hsy, -, hus, hpb, hr', -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb hterm
      have hus : us.val = m :: fn :: bargs.val := by
        rw [apply_operands_val hus, BeamcProofs.Ssa.deref_val]
      have dom := term_scoped_apply S.pterm reach' h2.hsb hterm hus
      obtain ⟨vm, vf, vs, rm, rf, reads⟩ := tailApply_reads rows h2.hsb at1.md pcT hterm ns
      have Fz : Fr z.1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1
      cases hb1
      have e' : rr = res := by
        obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hpb
        rw [hbz] at hb1
        cases hb1
        exact e
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inr ⟨pcT, hleft⟩⟩, at1.safe,
        .inr (.inr ⟨hbop, by simpa [alloc.vec.Vec.new] using hbimm, own hpb Fz (by rw [← e']; exact hr'),
          b', sb, m, fn, bargs, vm, vf, vs,
          ⟨rows, h2.hsb, hterm, pcT, rm, rf, reads⟩,
          fin hpb (Fr.refl _) fF Fz (by rw [hidx]; exact dom)
            (fun u hu => S.raw.term sb (List.mem_of_getElem? h2.hsb) u (by
              have hu : u ∈ us.val := hu
              rw [hterm]
              rw [hus] at hu
              exact hu))
            (by show AllTy X.f us.val .Term; rw [hus]; exact SameArgs.tailApply_types wf h2.hsb hterm) ?_⟩)⟩
      show (us.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = _
      rw [hus]
      simp [List.mapM_cons, rm, rf, reads]
    obtain ⟨uses, ops, a2, kimm, rr, hsy, hpb, hkimm⟩ := term_bif_syms hst hsb hterm
    have dom := term_scoped_bif S.pterm reach' h2.hsb hterm
    obtain ⟨vs, reads⟩ := tailBif_reads rows h2.hsb at1.md pcT hterm ns
    have Fz : Fr z.1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
    obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    obtain ⟨_, _, res', r', hp', hr', -⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
    have e' : res' = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hp'
      rw [hbz] at hb1
      cases hb1
      exact e
    have hr1 : res.val = [r'] := by rw [← e']; exact hr'
    refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inr ⟨pcT, hleft⟩⟩, at1.safe,
      .inr (.inl ⟨hbop, m, fn, vs, false, by simpa using hbimm.trans hkimm, .tail rfl rows h2.hsb hterm pcT reads,
        (fun h => by cases h),
        fun sf tr ct no2 bar hbT r hr u hu => absurd hu (own hpb Fz hr1 sf tr ct no2 bar hbT r hr u),
        fin hpb (Fr.refl _) fF Fz (by rw [hidx]; exact dom)
          (fun u hu => S.raw.term sb (List.mem_of_getElem? h2.hsb) u (by rw [hterm]; exact hu))
          (SameArgs.tailBif_types wf h2.hsb hterm) reads⟩)⟩
  · -- a `CallBif` that the path says raised
    obtain ⟨z', t', a', hstep, hl, -⟩ := id hrais
    obtain ⟨psr, st1', -, hrow, frn, frv⟩ := raisedAt_step hstep hl
    obtain ⟨t2, a2', ar2', ps2', w2', ins, uses, argsv, a1, a2, s3, -, hrow2, hins, huses, hsy, -, -, hedge, hsym, nov2, tk,
      hnil⟩ := raisedAt_exc h2 hrais
    rw [hrow] at hrow2
    have er := Result.ok_injective hrow2
    simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
    rcases tk with ⟨hnotMap, -, hexit, key, rr, a3, ps3, w3, ps4, hkey, hpb, nov3, -, hnm, hex, -⟩ |
        ⟨⟨ds0, pa0, rfl⟩, hkind, -, key, rr, a3, ps3, w3, ps4, hkey, hpb, nov3, -, ⟨flag, -, hpd⟩, -⟩
    swap
    · obtain ⟨tne, tb, htb, hpar⟩ := prim_handler_ok S.struct small h2.hsb hins
      obtain ⟨hkop, hkimm⟩ := mapGet_barrier_key hkey
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hop5 : op = key.1 := hbop
      have hna := key_arith hkey (hop5 ▸ na)
      have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he; have := h2.blk; rw [he] at this; simp at this
      have fF : EndFacts X.f X.linked z'.1 := by
        obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
        obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, -⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
        · rw [bind_params_nil htb hpar hnil] at hbd
          have hL : z'.2.1 = psL := by
            have := Result.ok_injective hbd
            simpa using this
          rw [← hL] at hs1
          exact endFacts_sync hA hs (b0 := cutBlock X c) (.inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
        · obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk', hbad', -⟩ := src_walk_of_accepted hA
          obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
          have nb' : ∀ e, fo ≠ .Bad e := by
            intro e he; have := hbad' e he; subst this; exact src_walk_nv hwalk' he
          obtain ⟨biE, gE, chE', last'⟩ := src_walk_trace hwalk' nb' hne
          have hdone : walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]
              (z'.1, z'.2.1, z'.2.2.1, .Edge t' a', bi1, false) =
              ok (done (.Edge t' a', z'.1, z'.2.1, z'.2.2.1)) := by
            unfold walkBody certcheck_mach.path_check.src_walk_loop1.body; simp
          have hreach := rtg_to_last (h1.tail hs1) chE' last'
          have heq : (z'.1, z'.2.1, z'.2.2.1, .Edge t' a', bi1, false) = (arE, psE, wE, fo, biE, gE) := by
            rcases Relation.ReflTransGen.cases_head hreach with e | ⟨_, hcont, _⟩
            · exact e
            · unfold ContStep at hcont; rw [hdone] at hcont; cases Result.ok_injective hcont
          have harE : z'.1 = arE := congrArg (·.1) heq
          rw [harE]
          exact end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk'
      have Fe : Fr a3 z'.1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpd
      have Fz : Fr z.1 a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
      have rows := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach h2.hsb hins huses
      have klen : args.val.length = key.2.2.val.length := by
        obtain ⟨_, n, hb3, hn, h⟩ := pair_barrier_len hpb
        rw [hbz] at hb3; cases hb3
        rw [← hop5, spArgs_zero na] at hn
        cases Result.ok_injective hn
        simpa using h
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inl ⟨_, _, key, hins, at1.pc, hkey, hna⟩⟩, at1.safe,
        .inl ⟨b', z.2.2.2.1.val, sb, .Prim ds0 .MapGetElements pa0 (some t'), key,
          ⟨rows, h2.hsb, hins, at1.pc, hkey, (fun _ _ _ _ _ e' => by cases e'), S.raw, S.uniq,
            fun ds' pop' us' fl' heq hmap => by
              cases heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
            fun _ _ _ _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro ⟨_, _, _, _, _, h⟩; cases h)⟩,
          hbop, hbimm, klen, (fun _ _ _ _ _ e' => by cases e'),
          (fun nm => absurd rfl (nm ds0 pa0 t')),
          (fun nm => absurd rfl (nm ds0 pa0 t')),
          (fun vs np sub ty reads => fin hpb Fe fF Fz (fun u hu => dom u (sub u hu))
            (fun u hu => S.raw.row sb (List.mem_of_getElem? h2.hsb) _ (List.mem_of_getElem? hins)
              np u (sub u hu)) ty reads),
          (fun vs sub ty reads => (finW hpb Fe fF Fz (fun u hu => dom u (sub u hu)) ty reads).2),
          (fun ds' pa' fl' heq sf tr ct no2 bar hbT => by
            cases heq
            have bd : (absArena z'.1).length < BeamcProofs.SsaSym.NONE := by
              simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]; have := fF.2.1; omega
            have nova : z'.1.overflow = false := fF.1.2.2.1
            have Fc : Fr a2 z'.1 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
            have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE :=
              Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
            obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey hna
            have hres1 : rr = res := by
              obtain ⟨bar', hb1', e', -⟩ := pair_barrier_shape hpb
              rw [hbz] at hb1'; cases hb1'; exact e'
            have hds_l : s3.defs.val.length = ds0.val.length := by
              have := congrArg List.length hd0
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
            have hlen1 := src_row_mapGet_taken_len_bv hrow (by rw [h2.hbu]; exact h2.hsb) hins huses hsy hsym hkind hkey hpb
            have hlen_eq : bar.results.val.length = ds0.val.length + 1 := by
              rw [resEq sf tr ct no2 bar hbT, ← hres1, hlen1, hds_l]
            refine ⟨by simpa using hlen_eq, fun _ =>
              mapGet_bar_res_of_pair R gcG hA ht hpc hsg sf ct hi hte hs h1 h2 hins hkey hpb hn hnb0 logZ curZ hbT hlen_eq⟩),
          (fun px ss b0 k0 hpx' hpair hsr => by
            have epx : px = X.cert.paths.val[pi.val] := Option.some.inj (hpx'.symm.trans (List.getElem?_eq_getElem hpx))
            subst epx
            have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
              intro he; have := h2.blk; rw [he] at this; simp at this
            obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
            have rest := rtg_to_last h1 chE last
            obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
            have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
              rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
            obtain ⟨c, paired⟩ := walk_count h1 nb c0
              ⟨by omega, fun j hj => by have hj' : j < psS0.next_pair.val := hj; omega⟩ rest h2.going
            obtain ⟨barz, hb1, hpz, -⟩ := pair_barrier_pairs hpb
            obtain ⟨r1, r2, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
            have hnp_eq : z.2.1.next_pair.val = psT.bars.val.length := (r4 paired).1.symm.trans (curZ.trans hn)
            rw [hnp_eq] at hpz
            have ess : ss = z.2.1.step := congrArg Prod.snd (Option.some.inj (hpair.symm.trans hpz))
            subst ess
            obtain ⟨arm, harm, hfr⟩ := h2.harm
            have hr1 : z.2.1.step.val = x'.2.1.step.val + z.2.2.2.1.val := by
              have : (0#usize : Std.Usize).val = 0 := rfl
              simpa [this] using r1
            have runs : fr ≠ ssa_sym.sym.NONE → z.2.2.2.1.val ≤ fr.val := fun hne =>
              Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hne, rfl⟩
            obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
            obtain ⟨b'', k'', l'', e, eb, ek⟩ := src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr
              hr1 (List.getElem?_eq_some_iff.mp hins).1 runs hsr
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact ⟨eb.trans hbw, ek⟩)⟩⟩
    have notPrim : ∀ ds1 pa1 t1, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.Prim ds1 .MapGetElements pa1 (some t1)) :=
      fun ds1 pa1 t1 hpr => hnotMap ds1 pa1 t1 (Option.some.inj (hins.symm.trans hpr))
    obtain ⟨d0, m0, fn0, xs0, t0, hins0⟩ := (raised_callBif hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais).resolve_right
      fun ⟨ds1, pa1, t1, hpr⟩ => absurd hpr (notPrim ds1 pa1 t1)
    obtain rfl := Option.some.inj (hins0.symm.trans hins)
    have entry := raised_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hrais hn notPrim
    obtain rfl : t0 = t' := Option.some.inj ((callBif_sym_exit hsym).symm.trans hexit)
    obtain ⟨tne, tb, htb, hpar⟩ := hand hins
    obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    have hkop : key.1 = certcheck_mach.path_check.B_CALL_BIF := by
      have h := hkey
      unfold certcheck_mach.path_check.barrier_key at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      rw [← e]
    have codes : certcheck_mach.path_check.B_CALL_BIF = mach_verify.segprod.B_CALL_BIF := by
      unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_BIF
      rfl
    obtain ⟨_, m, f, us, fail, hcb, hkimm, hkus⟩ := key_callBif hkey (hkop.trans codes)
      (fun _ _ _ _ _ e => (hand (hins.trans (congrArg some e))).1)
    obtain ⟨-, e1, e2, e3, e4⟩ := BeamcCore.Opt.ssa.SsaInstr.CallBif.inj hcb
    rw [← e1, ← e2, ← e4] at hkimm
    rw [← e3] at hkus
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he
      have := h2.blk
      rw [he] at this; simp at this
    -- where the walk is: at the edge's block, or past the last one
    have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t0.val 0 z'.1 z'.2.1 := by
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
      obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
      · rw [bind_params_nil htb hpar hnil] at hbd
        have hL : z'.2.1 = psL := by
          have := Result.ok_injective hbd
          simpa using this
        rw [← hL] at hs1
        exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
      · obtain ⟨arm, harm, hfr⟩ := h2.harm
        obtain ⟨bb, hbb, hbv⟩ := Option.map_eq_some_iff.mp h2.blk
        rw [hbl] at harm hbb
        refine .inr ⟨hpc, hpx, _, t0, a', bi1, false, h1.tail hs1, ?_, hnil,
          ⟨bb, arm, fr, sb, t0, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn,
            .inl ⟨d0, m0, fn0, xs0, by rw [frv]; exact hins⟩⟩, rfl, rfl⟩
        unfold walkBody certcheck_mach.path_check.src_walk_loop1.body
        simp
    have fF := endFacts_sync hA hs sync
    have Fe : Fr a3 z'.1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex
    have Fz : Fr z.1 a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    have bd : (absArena z'.1).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have bd3 : (absArena a3).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fe.2 fF.1.2.2.1 bd).length_le bd
    have preA : ar.nodes.val <+: a3.nodes.val := ((p1.trans p2).trans p3).trans
      (ext_prefix ((Fz.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb)).2 nov3 bd3))
    have hres1 : rr = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hpb
      rw [hbz] at hb1
      cases hb1
      exact e
    have ty := SameArgs.callBif_types wf h2.hsb hins
    have rows := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
    have dom : ∀ u ∈ xs0.val, DefDominates X.f u (b', z.2.2.2.1.val) :=
      BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach h2.hsb hins huses
    have edge : ∀ t : BeamcCore.Opt.ssa.BlockId, some t0 = some t →
        ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := fun t e => by
      cases e
      exact ⟨tb, htb, hpar⟩
    obtain ⟨vs, reads⟩ := callBif_reads rows h2.hsb at1.md at1.pc hins edge ns
    subst hkus
    refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inl ⟨_, _, key, hins, at1.pc, hkey, rfl⟩⟩, at1.safe,
      .inr (.inl ⟨hbop.trans hkop, m0, fn0, vs, true, hbimm.trans hkimm,
        .row rfl edge rows h2.hsb hins at1.pc reads ty.1, fun _ => .inr entry,
        fun sf tr ct no2 bar hbT r hr u hu => ?_, fin hpb Fe fF Fz dom
          (fun u hu => S.raw.row sb (List.mem_of_getElem? h2.hsb) _ (List.mem_of_getElem? hins) (by intros; simp) u
            (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu)) ty.2 reads⟩)⟩
    -- the pair's results are the path's own new words
    exfalso
    rw [resEq sf tr ct no2 bar hbT, ← hres1] at hr
    unfold certcheck_mach.path_check.results_named at hnm
    rw [if_pos rfl] at hnm
    obtain ⟨k', hk'⟩ := all_fresh_spec hnm r (by rw [BeamcProofs.Ssa.deref_val]; exact hr)
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at hk'
    cases hk'

/-- **The pair at the machine's builtin call** (`bar_pair`): the source runs silently to its row of the builtin the
barrier names, and the argument words represent the values it reads there. `own`: the immediate's third word, that the
row has an exception edge. -/
theorem bif_pair (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_BIF)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (small : X.f.blocks.val.length < 2 ^ 32) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace) (m fn : U32) (vs : List FullVal) (own : Bool),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧ σ1.currentModule = X.m ∧
      AtBarrier X.f X.base σ1 ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ (if own then [1#u64] else []) ∧
      BifRow X σ1 m fn vs own ∧ (own = true → ResNamed ar psT ps' step) ∧
      -- a paired result of the barrier is the row's destination (SRC-ROW-AT-DST), so a term
      (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
      ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  obtain ⟨σ1, tr1, st1, er1, pk, md, ab, safe, arms⟩ := bar_pair R gcG hA ht hpc hsg hi hte
    (fun e => by
      rw [e] at hopE
      unfold mach_verify.segprod.B_CALL_BIF at hopE
      exact key_ne.2.2.1 hopE) hb hseen fa nnv lk lf stat
    small wf hreg al8 hres nn words
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, -, named, resTy, -, fin, -, -, -⟩ |
    ⟨-, m, fn, vs, own, himm, row, named, resTy, repr⟩ | ⟨e, -⟩
  · obtain ⟨dst, m, f, us, fail, rfl, hkimm, hkus⟩ := key_callBif r.hkey (hbop.symm.trans hopE)
      (fun _ _ _ _ _ e => (r.edge _ _ _ _ _ e).1)
    have ty := SameArgs.callBif_types wf r.hb r.hk
    have edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
        ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := fun t e =>
      (r.edge dst m f us t (congrArg (fun x => BeamcCore.Opt.ssa.SsaInstr.CallBif dst m f us x) e)).2
    obtain ⟨vs, reads⟩ := callBif_reads r.code r.hb md r.pc r.hk edge (safeFrom_now safe)
    subst hkus
    exact ⟨σ1, tr1, m, f, vs, fail.isSome, st1, er1, pk, md, ab, safe, hbimm.trans hkimm,
      .row rfl edge r.code r.hb r.hk r.pc reads ty.1, fun _ => named _ _ _ _ _ rfl,
      resTy (by intro _ _ _ h; cases h) (fun d hd => by
        obtain rfl : d = dst := List.mem_singleton.mp hd
        exact ty.1),
      fin vs (by intros; simp) (fun _ h => h) ty.2 reads⟩
  · exact ⟨σ1, tr1, m, fn, vs, own, st1, er1, pk, md, ab, safe, himm, row, named, resTy, repr⟩
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_TAIL_APPLY; decide)

/-- `bif_pair`'s argument words alone. -/
theorem bif_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_BIF)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (small : X.f.blocks.val.length < 2 ^ 32) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  obtain ⟨_, _, _, _, vs, _, -, -, -, -, -, -, -, -, -, -, h⟩ := bif_pair R gcG hA ht hpc hsg hi hte hopE hb hseen fa
    nnv lk lf stat small wf hreg al8 hres nn words
  exact ⟨vs, h⟩

end BeamcProofs.CertCheck.BifVals
