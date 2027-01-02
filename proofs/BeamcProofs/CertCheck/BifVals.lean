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
      · obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact absurd (Result.ok_injective h) (by simp)
        | some imm =>
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Option.some.inj (Result.ok_injective h)
          subst e
          simp [certcheck_mach.path_check.B_PRIM] at hop
      · exact absurd (Result.ok_injective h) (by simp)
    | none =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact absurd (Result.ok_injective h) (by simp)
        | some imm =>
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Option.some.inj (Result.ok_injective h)
          subst e
          exact absurd hop key_ne.2.2.2.2.2.1
      · exact absurd (Result.ok_injective h) (by simp)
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
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

/-- The other barriers' codes are not a dynamic apply's. -/
theorem key_ne_apply : certcheck_mach.path_check.B_CALL_DIRECT ≠ 3#u32 ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ 3#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 3#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 3#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 3#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 3#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 3#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 3#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

/-- The key's loop appends the arguments. -/
theorem key_loop_val {args a out : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key_loop args a 0#usize = ok out) : out.val = a.val ++ args.val := by
  unfold certcheck_mach.path_check.barrier_key_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec BeamcCore.Opt.ssa.ValId × Usize) =>
      certcheck_mach.path_check.barrier_key_loop.body args x.1 x.2)
    (fun x => x.2.val ≤ args.val.length ∧ x.1.val = a.val ++ args.val.take x.2.val)
    (fun y => y.val = a.val ++ args.val) ?_ ?_ (a, 0#usize) out ⟨Nat.zero_le _, by simp⟩ h
  · rintro ⟨u, k⟩ y' ⟨-, ih⟩ hb
    unfold certcheck_mach.path_check.barrier_key_loop.body at hb
    dsimp only at hb ih
    split at hb
    · obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨a1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have s := UScalar.add_equiv k 1#usize
      rw [hk1] at s
      simp at s
      have hv : k1.val = k.val + 1 := by omega
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ ha1, ih, hv, List.take_succ_eq_append_getElem hlt, List.append_assoc]
    · cases Result.ok_injective hb
  · rintro ⟨u, k⟩ y' ⟨le, ih⟩ hb
    unfold certcheck_mach.path_check.barrier_key_loop.body at hb
    dsimp only at hb ih le
    split at hb
    · obtain ⟨x, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨a1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · next hk =>
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have ge : args.val.length ≤ k.val := by
        have : ¬ k.val < (alloc.vec.Vec.len args).val := hk
        simp [alloc.vec.Vec.len] at this
        omega
      rw [ih, List.take_of_length_le ge]

/-- `fun_operands_loop` appends the slice of arguments. -/
theorem fun_operands_loop_val {args : Slice BeamcCore.Opt.ssa.ValId} {a out : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.fun_operands_loop args a 0#usize = ok out) : out.val = a.val ++ args.val := by
  unfold certcheck_mach.path_check.fun_operands_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec BeamcCore.Opt.ssa.ValId × Usize) =>
      certcheck_mach.path_check.fun_operands_loop.body args x.1 x.2)
    (fun x => x.2.val ≤ args.val.length ∧ x.1.val = a.val ++ args.val.take x.2.val)
    (fun y => y.val = a.val ++ args.val) ?_ ?_ (a, 0#usize) out ⟨Nat.zero_le _, by simp⟩ h
  · rintro ⟨u, k⟩ y' ⟨-, ih⟩ hb
    unfold certcheck_mach.path_check.fun_operands_loop.body at hb
    dsimp only at hb ih
    split at hb
    · obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨a1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      have s := UScalar.add_equiv k 1#usize
      rw [hk1] at s
      simp at s
      have hv : k1.val = k.val + 1 := by omega
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ ha1, ih, hv, List.take_succ_eq_append_getElem hlt, List.append_assoc]
    · cases Result.ok_injective hb
  · rintro ⟨u, k⟩ y' ⟨le, ih⟩ hb
    unfold certcheck_mach.path_check.fun_operands_loop.body at hb
    dsimp only at hb ih le
    split at hb
    · obtain ⟨x, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨a1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · next hk =>
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have ge : args.val.length ≤ k.val := by
        have : ¬ k.val < (Slice.len args).val := hk
        simp [Slice.len] at this
        omega
      rw [ih, List.take_of_length_le ge]

/-- `fun_operands` prepends the fun value to its arguments. -/
theorem fun_operands_val {fn : BeamcCore.Opt.ssa.ValId} {args : Slice BeamcCore.Opt.ssa.ValId}
    {out : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.fun_operands fn args = ok out) : out.val = fn :: args.val := by
  unfold certcheck_mach.path_check.fun_operands at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [fun_operands_loop_val h, BeamcProofs.Ssa.push_ok _ _ _ ha1]
  simp

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_CALL_APPLY` is a `CallApply`**, the key's operands its module, its function and its
arguments. -/
theorem key_callApply {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = certcheck_mach.path_check.B_CALL_APPLY) :
    ∃ dst m f us fail, ins = .CallApply dst m f us fail ∧ key.2.1.val = [] ∧ key.2.2.val = m :: f :: us.val := by
  unfold certcheck_mach.path_check.B_CALL_APPLY at hop
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case CallApply dst m f us fail =>
    obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    refine ⟨dst, m, f, us, fail, rfl, by simp [alloc.vec.Vec.new], ?_⟩
    show a2.val = _
    rw [key_loop_val ha2, BeamcProofs.Ssa.push_ok _ _ _ ha1, BeamcProofs.Ssa.push_ok _ _ _ ha]
    simp [alloc.vec.Vec.new]
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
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
      exact absurd hop key_ne_apply.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne_apply.1
      | exact absurd hop key_ne_apply.2.1
      | exact absurd hop key_ne_apply.2.2.1
      | exact absurd hop key_ne_apply.2.2.2.1
      | exact absurd hop key_ne_apply.2.2.2.2.1
      | exact absurd hop key_ne_apply.2.2.2.2.2.2.1
      | exact absurd hop key_ne_apply.2.2.2.2.2.2.2
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

/-- The other barriers' codes are not `CallFun`'s. -/
theorem key_ne_callFun : certcheck_mach.path_check.B_CALL_DIRECT ≠ 5#u32 ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ 5#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 5#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 5#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 5#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 5#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 5#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 5#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_MAKE_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_CALL_FUN` is a `CallFun`**, the key's operands its function and its arguments. -/
theorem key_callFun {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = certcheck_mach.path_check.B_CALL_FUN) :
    ∃ dst f us fail, ins = .CallFun dst f us fail ∧ key.2.1.val = [] ∧ key.2.2.val = f :: us.val := by
  unfold certcheck_mach.path_check.B_CALL_FUN at hop
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case CallFun dst f us fail =>
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨dst, f, us, fail, rfl, by simp [alloc.vec.Vec.new],
      by simpa [BeamcProofs.Ssa.deref_val] using fun_operands_val hv⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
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
      exact absurd hop key_ne_callFun.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne_callFun.1
      | exact absurd hop key_ne_callFun.2.1
      | exact absurd hop key_ne_callFun.2.2.1
      | exact absurd hop key_ne_callFun.2.2.2.1
      | exact absurd hop key_ne_callFun.2.2.2.2.1
      | exact absurd hop key_ne_callFun.2.2.2.2.2.2.1
      | exact absurd hop key_ne_callFun.2.2.2.2.2.2.2
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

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
      · obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact absurd (Result.ok_injective h) (by simp)
        | some imm =>
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Option.some.inj (Result.ok_injective h)
          subst e
          simp [certcheck_mach.path_check.B_PRIM] at hop
      · exact absurd (Result.ok_injective h) (by simp)
    | none =>
      dsimp only at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact absurd (Result.ok_injective h) (by simp)
        | some imm =>
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Option.some.inj (Result.ok_injective h)
          subst e
          exact absurd hop key_ne_makeFun.2.2.2.2.2.1
      · exact absurd (Result.ok_injective h) (by simp)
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
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

/-- The other barriers' codes are not `send`'s. -/
theorem key_ne_send : certcheck_mach.path_check.B_CALL_DIRECT ≠ 4#u32 ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ 4#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 4#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 4#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 4#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 4#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 4#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 4#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_SEND` is a `Send`**: the key has no immediate, and its operands are the destination and the
message. -/
theorem key_send {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = mach_verify.segprod.B_SEND) :
    ∃ dst pid msg reds, ins = .Send dst pid msg reds ∧ key.2.1.val = [] ∧ key.2.2.val = [pid, msg] := by
  unfold certcheck_mach.path_check.barrier_key at h
  unfold mach_verify.segprod.B_SEND at hop
  cases ins
  case Send dst pid msg reds =>
    obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨dst, pid, msg, reds, rfl, rfl, BeamcProofs.SsaSym.Ext.cc_uses_eq ha⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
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
      exact absurd hop key_ne_send.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne_send.1
      | exact absurd hop key_ne_send.2.1
      | exact absurd hop key_ne_send.2.2.1
      | exact absurd hop key_ne_send.2.2.2.1
      | exact absurd hop key_ne_send.2.2.2.2.1
      | exact absurd hop key_ne_send.2.2.2.2.2.2.1
      | exact absurd hop key_ne_send.2.2.2.2.2.2.2
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

/-- **A `TailCallBif`'s pair is of its operands**, in an arena its operands' symbols grew (`src_term_bif`, which does
not say where that arena comes from): either `B_CALL_BIF` (a key of `ps.bifs`) or static `B_TAIL_APPLY` with
`imm = [ma, fa]` (not a key of `ps.bifs`). -/
theorem term_bif_syms {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : ssa_sym.ssa.TermSym} {blk : BeamcCore.Opt.ssa.SsaBlock} {ma fa : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args) :
    ∃ (uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ops : alloc.vec.Vec U32)
      (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (op : U32) (imm : alloc.vec.Vec U64) (res : alloc.vec.Vec U32),
      certcheck_mach.path_check.syms ar f ps (alloc.vec.Vec.deref uses) = ok (ops, ar1) ∧
      certcheck_mach.path_check.pair_barrier ar1 f px ps (op, imm, args) w =
        ok (some res, ar', ps', w') ∧
      imm.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] ∧
      (op = certcheck_mach.path_check.B_CALL_BIF ∨ op = certcheck_mach.path_check.B_TAIL_APPLY) := by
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
  have htail : ∃ op1 imm1 v1,
      imm1.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] ∧
      (op1 = certcheck_mach.path_check.B_CALL_BIF ∨ op1 = certcheck_mach.path_check.B_TAIL_APPLY) ∧
      (do
        let (paired, ar2, ps1, work1) ←
          certcheck_mach.path_check.pair_barrier ar1 f px ps (op1, imm1, v1) w
        if ar2.overflow then
          ok (certcheck_mach.path_check.SrcOut.Bad opt_verify.REJECT_SIZE, ar2, ps1, work1)
        else
          match paired with
          | none => ok (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_SYNC, ar2, ps1, work1)
          | some res =>
            let i2 := alloc.vec.Vec.len res
            if i2 = 1#usize then
              let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) res 0#usize
              let vs ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) i3
              ok (certcheck_mach.path_check.SrcOut.Exit (ssa_sym.ssa.TermSym.Return vs), ar2, ps1, work1)
            else
              ok (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_SYNC, ar2, ps1, work1)) =
        ok (certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w') ∧
      v1 = args := by
    obtain ⟨⟨op1, imm1, v1⟩, hpair, h6⟩ := (bind_eq_ok _ _ _).mp h6
    cases c2 : b2
    · replace hpair := iteB_f c2 hpair
      obtain ⟨i2, hi2, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      obtain ⟨imm, himm, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      obtain ⟨i3, hi3, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      obtain ⟨imm', himm', hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      obtain ⟨v2, hv2, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv2
      cases Result.ok_injective hv2
      have ep := Result.ok_injective hpair
      simp only [Prod.mk.injEq] at ep
      obtain ⟨rfl, rfl, rfl⟩ := ep
      have hmi : i2 = UScalar.cast .U64 ma := by simpa [lift] using (Result.ok_injective hi2).symm
      have hfi : i3 = UScalar.cast .U64 fa := by simpa [lift] using (Result.ok_injective hi3).symm
      refine ⟨_, imm', args, ?_, .inr rfl, h6, rfl⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ himm', BeamcProofs.Ssa.push_ok _ _ _ himm, hmi, hfi]
      simp [alloc.vec.Vec.new]
    · replace hpair := iteB_t c2 hpair
      obtain ⟨imm, himm, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      obtain ⟨v2, hv2, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
      rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv2
      cases Result.ok_injective hv2
      have ep := Result.ok_injective hpair
      simp only [Prod.mk.injEq] at ep
      obtain ⟨rfl, rfl, rfl⟩ := ep
      exact ⟨_, imm, args, by simpa using BeamcProofs.RouteB.E2.bif_imm_val himm, .inl rfl, h6, rfl⟩
  obtain ⟨op1, imm1, v1, himm1, hkind, h6', rfl⟩ := htail
  obtain ⟨⟨paired, ar2, ps1, w1⟩, hpb, h6'⟩ := (bind_eq_ok _ _ _).mp h6'
  cases c3 : ar2.overflow
  case true => exact absurd (iteB_t c3 h6') bad
  replace h6' := iteB_f c3 h6'
  cases paired with
  | none => exact absurd h6' bad
  | some res =>
    by_cases c4 : alloc.vec.Vec.len res = 1#usize
    · replace h6' := iteP_t c4 h6'
      obtain ⟨_, -, h6'⟩ := (bind_eq_ok _ _ _).mp h6'
      obtain ⟨_, -, h6'⟩ := (bind_eq_ok _ _ _).mp h6'
      have e := Result.ok_injective h6'
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, rfl⟩ := e
      exact ⟨uses, ops, ar1, op1, imm1, res, hs, hpb, himm1, hkind⟩
    · exact absurd (iteP_f c4 h6') bad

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
  have h' : BeamcCore.Opt.opt.ir.push_all a1 args = ok us := h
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

/-- **A `TailCallFun`'s operands are defined** where it is reached. -/
theorem term_scoped_fun {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {fn : BeamcCore.Opt.ssa.ValId} {args us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk) (hfun : blk.term = .TailCallFun fn args)
    (hus : us.val = fn :: args.val) : ∀ u ∈ us.val, DefDominates f u (b, blk.instrs.val.length) := by
  have max := us.property
  rw [hus] at max
  simp only [List.length_cons] at max
  obtain ⟨o1, e1, v1⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) fn (by simp [alloc.vec.Vec.new]; omega))
  have v : o1.val = [fn] := by rw [v1]; simp [alloc.vec.Vec.new]
  obtain ⟨r, er, hr⟩ := BeamcProofs.SsaSym.Ext.push_all_ex (alloc.vec.Vec.deref args) o1
    (by rw [v, BeamcProofs.Ssa.deref_val]; simp only [List.length_cons, List.length_nil]; omega)
  intro u hu
  refine pterm b blk hb reach r ?_ u ?_
  · rw [hfun]
    unfold BeamcCore.Opt.opt.ir.term_uses
    exact (bind_eq_ok _ _ _).2 ⟨o1, e1, er⟩
  · rw [hr, v, BeamcProofs.Ssa.deref_val]
    simpa [hus] using hu

/-- **A `TailCallFun`'s function and arguments are `Term`s.** -/
theorem tailFun_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hfun : sb.term = .TailCallFun fn args) :
    BeamcProofs.SsaSym.AllTy f (fn :: args.val) .Term := by
  have h := (wf.2 b sb hb).2
  rw [hfun] at h
  obtain ⟨hf, ha⟩ := h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hf
  · exact ha u hu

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

/-- **A `TailCallFun` that is not stuck reads its function and its arguments.** -/
theorem tailFun_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hfun : sb.term = .TailCallFun fn args)
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vf vs, (operand X.entry fn).read σ.frame.regs = some vf ∧
      (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  rw [BeamcProofs.CertCheck.BifReturn.step_tailFun rows hb md pc hfun] at ns
  simp only [execTerm] at ns
  cases hf : (operand X.entry fn).read σ.frame.regs with
  | none => simp only [hf] at ns; exact absurd rfl ns
  | some vf =>
    cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
    | none => simp only [hf, hr] at ns; exact absurd rfl ns
    | some vs => exact ⟨vf, vs, rfl, rfl⟩

/-- **A `CallApply` that is not stuck reads its module, its function and its arguments** (`tailApply_reads`). -/
theorem callApply_reads {σ : State World} {vals : List Operand} {o1 o2 : Operand} {mode : CallMode}
    (hs : FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ (.callApply o1 o2 vals mode))
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vm vf vs, o1.read σ.frame.regs = some vm ∧ o2.read σ.frame.regs = some vf ∧
      vals.mapM (Operand.read σ.frame.regs) = some vs := by
  rw [hs] at ns
  simp only [execTerm] at ns
  cases hm : o1.read σ.frame.regs with
  | none => simp only [hm] at ns; exact absurd rfl ns
  | some vm =>
    cases hf : o2.read σ.frame.regs with
    | none => simp only [hm, hf] at ns; exact absurd rfl ns
    | some vf =>
      cases hr : vals.mapM (Operand.read σ.frame.regs) with
      | none => simp only [hm, hf, hr] at ns; exact absurd rfl ns
      | some vs => exact ⟨vm, vf, vs, rfl, rfl, rfl⟩

/-- **A `CallFun` that is not stuck reads its function and its arguments** (`tailFun_reads`). -/
theorem callFun_reads {σ : State World} {vals : List Operand} {o1 : Operand} {mode : CallMode}
    (hs : FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ (.callClosure o1 vals mode))
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vf vs, o1.read σ.frame.regs = some vf ∧ vals.mapM (Operand.read σ.frame.regs) = some vs := by
  rw [hs] at ns
  simp only [execTerm] at ns
  cases hf : o1.read σ.frame.regs with
  | none => simp only [hf] at ns; exact absurd rfl ns
  | some vf =>
    cases hr : vals.mapM (Operand.read σ.frame.regs) with
    | none => simp only [hf, hr] at ns; exact absurd rfl ns
    | some vs => exact ⟨vf, vs, rfl, rfl⟩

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

/-- **The source at a `CallApply` row** without an exception edge: its registers hold the module `vm`, the function
`vf` and the arguments `vs`; its destination is a term. `nc`: the row has no handler edge, which its lowering is read
under. -/
structure CallApplyRow {World : Type} (X : CutCtx World) (σ : State World) (b k : Nat)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (dst m fn : BeamcCore.Opt.ssa.ValId)
    (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vm vf : FullVal) (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.CallApply dst m fn us none)
  nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.CallApply dst m fn us none)
  pc : σ.frame.point.pc = blockPc X.f X.base b + k
  mod : (operand X.entry m).read σ.frame.regs = some vm
  func : (operand X.entry fn).read σ.frame.regs = some vf
  args : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs
  ty : X.f.val_types.val[dst.val]? = some .Term

/-- **The source at a `CallBif` paired with a packed export `B_CALL_APPLY` barrier** (`call_bif_apply_row`):
no exception edge (`exit_block exc = ok NONE`), its registers hold the arguments `vs`, and `dst` is a term. -/
structure CallBifApplyRow {World : Type} (X : CutCtx World) (σ : State World) (b k : Nat)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId) (m fn : U32)
    (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.CallBif dst m fn bargs none)
  nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.CallBif dst m fn bargs none)
  pc : σ.frame.point.pc = blockPc X.f X.base b + k
  args : (bargs.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs
  ty : X.f.val_types.val[dst.val]? = some .Term

/-- **The source at a `CallBif` with an exception edge `some xt` paired with a packed export `B_CALL_APPLY`
trampoline barrier** (`imm = [1#u64]`): its registers hold the arguments `vs`, and `dst` is a term. -/
structure CallBifApplyTrampRow {World : Type} (X : CutCtx World) (σ : State World) (b k : Nat)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId) (m fn : U32)
    (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (xt : BeamcCore.Opt.ssa.BlockId)
    (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.CallBif dst m fn bargs (some xt))
  het : ∃ xh, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base xt = some xh
  pc : σ.frame.point.pc = blockPc X.f X.base b + k
  args : (bargs.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs
  ty : X.f.val_types.val[dst.val]? = some .Term

/-- **The source at a `TailCallFun`**: its registers hold the fun `vf` and the arguments `vs`. -/
structure FunRow {World : Type} (X : CutCtx World) (σ : State World) (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (fn : BeamcCore.Opt.ssa.ValId) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vf : FullVal)
    (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  term : sb.term = .TailCallFun fn us
  pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length
  func : (operand X.entry fn).read σ.frame.regs = some vf
  args : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs

/-- **The source at a `CallFun` row** without an exception edge: its registers hold the fun `vf` and the arguments
`vs`; its destination is a term. -/
structure CallFunRow {World : Type} (X : CutCtx World) (σ : State World) (b k : Nat)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (dst fn : BeamcCore.Opt.ssa.ValId)
    (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vf : FullVal) (vs : List FullVal) : Prop where
  code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  hb : X.f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.CallFun dst fn us none)
  nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.CallFun dst fn us none)
  pc : σ.frame.point.pc = blockPc X.f X.base b + k
  func : (operand X.entry fn).read σ.frame.regs = some vf
  args : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs
  ty : X.f.val_types.val[dst.val]? = some .Term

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
    · rcases hmap with rfl | rfl | rfl | rfl
      · simp only [certcheck_mach.path_check.instr_sym, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hsym
        obtain ⟨b1, -, hsym⟩ := (bind_eq_ok _ _ _).mp hsym
        cases hb1 : b1
        · rw [hb1] at hsym; simp only [Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym notExt
        · rw [hb1] at hsym; simp only [↓reduceIte] at hsym
          obtain ⟨b2, hb2_ok, hsym⟩ := (bind_eq_ok _ _ _).mp hsym
          cases hb2 : b2
          · rw [hb2] at hsym; simp only [Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym notExt
          · rw [hb2] at hb2_ok
            have hty := BeamcProofs.SsaSym.Ext.map_prim_args_ok_sound hb2_ok (.inl rfl)
            simp only [BeamcProofs.Ssa.deref_val] at hty
            refine ⟨?_, ?_, ?_⟩
            · intro u hu; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu; exact hty.1 j hj
            · rintro (h | h) <;> cases h
            · intro _ d hd; exact hty.2 trivial d hd
      · exact absurd rfl hmge
      · rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim hsym with ⟨hd, -, -, -, -, -⟩ | hext
        · cases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hd).1 rfl
        · exact absurd hext notExt
      · rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim hsym with ⟨hd, -, -, -, -, -⟩ | hext
        · cases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hd).1 rfl
        · exact absurd hext notExt

private theorem prim_none_exit_none {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {args : Slice U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {pop0 : BeamcCore.Opt.ssa.PrimOp}
    {pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hsym : certcheck_mach.path_check.instr_sym ar f (.Prim ds pop0 pa none) args = ok (s3, ar'))
    (hb_ok : certcheck_mach.path_check.prim_defs_ok ds.deref pop0 pa.deref false = ok true)
    (hkind : s3.kind = .Raising ∨ s3.kind = .Effect) :
    s3.exit = none := by
  rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim hsym with ⟨-, -, -, v, -, rfl⟩ | hext
  · rfl
  · have hnotSup : s3.kind ≠ .Unsupported := by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)
    have hother : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena},
        (do let r ← ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported; ok (r, a)) ≠ ok (s3, ar') := by
      intro a ho
      simp only [ssa_sym.ssa.other, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ho
      exact hnotSup (congrArg (·.kind) ho.1.symm)
    have hpop := (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb_ok).2
    have hbase : ssa_sym.ssa.instr_sym ar f (.Prim ds pop0 pa none) args ≠ ok (s3, ar') := by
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
              · rcases hpop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, _, rfl⟩, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  (try dsimp only at h; exact hother h)
              · exact hother h
          · obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · rcases hpop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, _, rfl⟩, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                (try dsimp only at h; exact hother h)
            · exact hother h
    unfold ssa_sym.ssa.instr_sym_ext at hext
    dsimp only at hext
    split at hext
    · split at hext
      · rcases hpop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, _, rfl⟩, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          (try dsimp only at hext; exact absurd hext hbase)
      · exact absurd hext hbase
    · exact absurd hext hbase

/-- **The source at a row paired with a barrier** (key `key`). `edge`: the block of a `CallBif`'s exception edge has an
id and takes no parameter; `noCaught`: no other row has a handler edge. -/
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
  noCaught : (∀ d m fn us eg, ins ≠ .CallBif d m fn us eg) →
    (∀ d fn us eg, ins ≠ .CallDirect d fn us eg) → BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base ins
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

/-- At operands that are no raw stack traces, the words are the values. -/
theorem argsRepr_of_words {World : Type} {X : CutCtx World} {us : List BeamcCore.Opt.ssa.ValId}
    {h : BeamcProofs.Sim.HeapView} {argWord : Nat → BitVec 64} {vs : List FullVal} (len : us.length = vs.length)
    (nr : ∀ u ∈ us, ¬ BeamcProofs.SsaSym.Ext.RawId X.f u)
    (w : ∀ (j : Nat) u v, us[j]? = some u → vs[j]? = some v → WordIs X u h (argWord j) v) :
    ArgsRepr h ((List.range us.length).map argWord) vs := by
  unfold ArgsRepr
  rw [List.forall₂_iff_get]
  refine ⟨by simp; omega, fun j h1 h3 => ?_⟩
  have hj : j < us.length := by simpa using h1
  obtain ⟨y, e, -, k2⟩ := w j _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem h3)
  rw [e (nr _ (List.getElem_mem hj))] at k2
  simpa using k2

set_option maxHeartbeats 1000000 in
/-- **The source at the row paired with a call's barrier**, whichever barrier it is, at any valuation the invariant
allows: the source runs silently to the row, where the walk's position holds (`barrier_ready`), and rule 6's words, the
machine's argument words, represent the operands' values there. An arithmetic barrier has one argument more than its
row has operands (`sp_args`). -/
private theorem pair_at_with_runs (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {pw : BeamcProofs.CertCheck.PendPin.Rets} {σs : State World}
    {σt : BeamcProofs.Sim.MachEv.State World}
    -- the walk's valuation, the machine read as it is
    {Zn : BeamcProofs.CertCheck.Region.Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {rv : Std.U32 → FullVal → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState σt.m)
      (heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin (heapView X.arch X.prog σt) ma)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j)
    -- a start of the path's source walk
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ∃ (hpx : pi.val < X.cert.paths.val.length) (x' : WSt) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (bu : Std.Usize) (fr : Std.U32) (z : BState) (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace) (Es : Env),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
      PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z ∧
      z.2.1.next_pair.val = psT.bars.val.length ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧
      BeamcProofs.RouteB.Cut.Word.SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 ∧
      (EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es) ∧
      (ValLinkV z.1 z.1 vn Es ∧ VnIn z.1 vn) ∧ DeadIsMapGet z.1 z.2.1 psT vn Es ∧ BeamcProofs.CertCheck.PendPin.PendVal pw z.1 psT vn Es ∧
      -- a pair whose operands the source reads, `a` an arena after it
      (∀ {a2 a3 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
        {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
        {vs : List FullVal},
        certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
        Fr a3 a → EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
        AllTy X.f key.2.2.val .Term →
        (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
        ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
          WordIs X u (heapView X.arch X.prog σt) (argWord j) v) ∧
      (∀ {a2 a : BeamcCore.Opt.ssa_sym.sym.Arena} {us : List BeamcCore.Opt.ssa.ValId} {off : Nat} {vs : List FullVal},
        Fr a2 a →
        (∀ j < us.length, BeamcProofs.RouteB.Checker.Rule6Args.ArgRun X.f z.2.1 us (args.val.drop off) st.epoch a2 a j) →
        EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ us, DefDominates X.f u (b', z.2.2.2.1.val)) →
        AllTy X.f us .Term →
        (us.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
        ∀ (j : Nat) u v, us[j]? = some u → vs[j]? = some v →
          WordIs X u (heapView X.arch X.prog σt) (argWord (off + j)) v) ∧
      (∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena} {j : Nat} {id : U32} {c : U64},
        Fr z.1 a → EndFacts X.f X.linked a →
        j < args.val.length → args.val[j]? = some id →
        a.nodes.val[id.val]? = some (.Imm c) → argWord j = c.bv) := by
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
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  rcases src arS0 psS0 wS0 hs with ⟨b0, k0, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · exfalso
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al preY hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, coh1, frz, pk⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv
      BeamcProofs.CertCheck.BootShape.termLane hs sy hnp hmod hpcσ env S link
      (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
  obtain ⟨tr1, st1, er1, pk⟩ := sil.1.andThen st1 er1 pk.1
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have heldZ := src_sync_held hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have nov0 := (src_sync_facts_of hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0
    (fun _ _ => by omega)).2.2.2.2.1
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy)
      (BeamcProofs.CertCheck.Walk.facts_back (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres).1 fa)).1
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨⟨novz, bdz, -⟩, -⟩ := src_sync_facts_of hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (fun _ he => absurd he hne)
  have gz : arS.nodes.val <+: z.1.nodes.val := ext_prefix (frz.2 novz (by omega))
  refine ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, ⟨envT, hlit, hnames⟩,
    (ValLinkV.grow gz vin link), DeadIsMapGet.grow gz vin hnd, pend.of_push gz rfl fun _ hb => hb, ?_, ?_, ?_⟩
  · intro a2 a3 a q w1 w2 rr key vs hpb Fe fF Fa dom ty reads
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
      BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
      (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
      (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8 hnc)
    obtain ⟨-, -, rec3⟩ := id (hrec z.2.1 logZ)
    obtain ⟨bar2, hb2, runs⟩ := SameArgs.pair_barrier_runs hpb
    rw [hbz] at hb2
    cases hb2
    have runs := fun j hj => (runs j hj).mono Fe
    have key2 := words_of_runs runs nova bd env2 dom S.raw envT fF.2.2.1 ty
      (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec z.2.1 logZ).1 ls hls)) vle
      (mvs z.2.1 (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
        (past_stop R hi (fun _ h => by cases h) hep mvi hs fF (p3.trans (ext_prefix (p02.trans pc2))) heldZ envT hlit
          hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
            (lt_of_lt_of_le hj (preY.trans preA).length_le) h)) reads
    intro j u v hu hv
    obtain ⟨hj, y', ri, k2⟩ := key2 j u v hu hv
    have hj : j < args.val.length := hj
    rw [old _ (RetWords.resolveAll_lt R hres ia fa.2.2.1 fa.1 j hj (nn j hj)),
      words cohE hP.1.1.2.2 hP.1.1.2.1 j hj] at k2
    exact ⟨y', fun n => Option.some.inj (ri.1 n), fun r => by rw [← hnames.2.2]; exact ri.2 r, k2⟩
  · intro a2 a us off vs Fc runs fF Fa dom ty reads
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    obtain ⟨nov2, pc2⟩ := fr_down Fc nova bd
    have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pc2.length_le bd
    have p02 : absArena z.1 <+: absArena a2 := Fa.2 nov2 bd2
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (ext_prefix (p02.trans pc2))
    have preS : arS.nodes.val <+: a.nodes.val := ext_prefix ((frz.trans (Fa.trans Fc)).2 nova bd)
    have env2 := envDenote_prefix at1.env p02
    obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, vle, snd, mvs⟩ := bar_val coh1 fa preA fF
      BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
      (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
      (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8 hnc)
    obtain ⟨-, -, rec3⟩ := id (hrec z.2.1 logZ)
    have key2 := words_of_runs runs nova bd env2 dom S.raw envT fF.2.2.1 ty
      (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec z.2.1 logZ).1 ls hls)) vle
      (mvs z.2.1 (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
        (past_stop R hi (fun _ h => by cases h) hep mvi hs fF (p3.trans (ext_prefix (p02.trans pc2))) heldZ envT hlit
          hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
            (lt_of_lt_of_le hj (preY.trans preA).length_le) h)) reads
    intro j u v hu hv
    obtain ⟨hj, y', ri, k2⟩ := key2 j u v hu hv
    have hj' : off + j < args.val.length := by
      have : j < (args.val.drop off).length := hj
      rw [List.length_drop] at this; omega
    have hdrop : (args.val.drop off)[j]'(by rw [List.length_drop]; omega) = args.val[off + j]'hj' :=
      List.getElem_drop
    rw [hdrop, old _ (RetWords.resolveAll_lt R hres ia fa.2.2.1 fa.1 (off + j) hj' (nn (off + j) hj')),
      words cohE hP.1.1.2.2 hP.1.1.2.1 (off + j) hj'] at k2
    exact ⟨y', fun n => Option.some.inj (ri.1 n), fun r => by rw [← hnames.2.2]; exact ri.2 r, k2⟩
  · intro a j id c Fa fF hj hget hna
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    have p0a : absArena z.1 <+: absArena a := Fa.2 nova bd
    have preA : ar.nodes.val <+: a.nodes.val := ((p1.trans p2).trans p3).trans (ext_prefix p0a)
    have preS : arS.nodes.val <+: a.nodes.val := ext_prefix ((frz.trans Fa).2 nova bd)
    obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, -, -, -⟩ := bar_val coh1 fa preA fF
      BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
      (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
      (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8 hnc)
    have hid_lt : id.val < ar.nodes.val.length := by
      have := RetWords.resolveAll_lt R hres ia fa.2.2.1 fa.1 j hj (nn j hj)
      have e := List.getElem?_eq_getElem hj; rw [hget] at e; rw [Option.some.inj e.symm] at this; exact this
    have hn_ar : ar.nodes.val[id.val]? = some (.Imm c) := by
      have h := List.getElem?_eq_getElem hid_lt
      obtain ⟨t, ht⟩ := preA
      rw [← ht, List.getElem?_append_left hid_lt] at hna
      exact hna
    have he := List.getElem?_eq_getElem hj; rw [hget] at he
    rw [← words cohE hP.1.1.2.2 hP.1.1.2.1 j hj, ← Option.some.inj he]
    exact (cohE.pv.imm id.val c (by simp [wArena, hn_ar]; rfl)).trans
      (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, UScalar.bv_toNat, Nat.mod_eq_of_lt c.hmax]))

theorem pair_at (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {pw : BeamcProofs.CertCheck.PendPin.Rets} {σs : State World}
    {σt : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {rv : Std.U32 → FullVal → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState σt.m)
      (heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin (heapView X.arch X.prog σt) ma)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ∃ (hpx : pi.val < X.cert.paths.val.length) (x' : WSt) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (bu : Std.Usize) (fr : Std.U32) (z : BState) (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace) (Es : Env),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
      PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z ∧
      z.2.1.next_pair.val = psT.bars.val.length ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧
      BeamcProofs.RouteB.Cut.Word.SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 ∧
      (EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es) ∧
      (ValLinkV z.1 z.1 vn Es ∧ VnIn z.1 vn) ∧ BeamcProofs.CertCheck.CutWalk.DeadIsMapGet z.1 z.2.1 psT vn Es ∧
      BeamcProofs.CertCheck.PendPin.PendVal pw z.1 psT vn Es ∧
      ∀ {a2 a3 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
        {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
        {vs : List FullVal},
        certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
        Fr a3 a → EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
        AllTy X.f key.2.2.val .Term →
        (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
        ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
          WordIs X u (heapView X.arch X.prog σt) (argWord j) v := by
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, envT, vl, nd, pv, pw1, -, -⟩ :=
    pair_at_with_runs R gcG hA ht hpc hsg hi hte coh zin mvi al src fa nnv lk lf stat hreg al8 hnc hres nn words hs
  exact ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, envT, vl, nd, pv, pw1⟩

/-- **The row paired with a dynamic apply's barrier is a `CallApply`** the source reads its operands at: the key's
operands are its module, its function and its arguments, all terms. -/
theorem PairRow.callApply {World : Type} {X : CutCtx World} {σ : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (r : PairRow X σ b k sb ins key)
    (hop : key.1 = certcheck_mach.path_check.B_CALL_APPLY) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (md : σ.currentModule = X.m) (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ dst m fn us vm vf vs, CallApplyRow X σ b k sb dst m fn us vm vf vs ∧ ins = .CallApply dst m fn us none ∧
      key.2.1.val = [] ∧ (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) ∧
      AllTy X.f key.2.2.val .Term ∧
      (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some (vm :: vf :: vs) := by
  obtain ⟨dst, m, fn, us, fail, rfl, himm, hus⟩ := key_callApply r.hkey hop
  have nc := r.noCaught (by nofun) (by nofun)
  obtain ⟨rfl, hs⟩ := BeamcProofs.CertCheck.BifReturn.step_callApply r.code r.hb md r.pc r.hk nc
  obtain ⟨vm, vf, vs, rm, rf, reads⟩ := callApply_reads hs ns
  have ty := SameArgs.callApply_types wf r.hb r.hk
  refine ⟨dst, m, fn, us, vm, vf, vs, ⟨r.code, r.hb, r.hk, nc, r.pc, rm, rf, reads, ty.1⟩, rfl, himm,
    fun u hu => ?_, by rw [hus]; exact ty.2, ?_⟩
  · rw [hus] at hu
    exact hu
  · rw [hus]
    simp [List.mapM_cons, rm, rf, reads]

/-- **The row paired with a closure call's barrier is a `CallFun`** the source reads its operands at: the key's
operands are its function and its arguments, all terms. -/
theorem PairRow.callFun {World : Type} {X : CutCtx World} {σ : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (r : PairRow X σ b k sb ins key)
    (hop : key.1 = certcheck_mach.path_check.B_CALL_FUN) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (md : σ.currentModule = X.m) (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ dst fn us vf vs, CallFunRow X σ b k sb dst fn us vf vs ∧ ins = .CallFun dst fn us none ∧
      key.2.1.val = [] ∧ (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) ∧
      AllTy X.f key.2.2.val .Term ∧
      (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some (vf :: vs) := by
  obtain ⟨dst, fn, us, fail, rfl, himm, hus⟩ := key_callFun r.hkey hop
  have nc := r.noCaught (by nofun) (by nofun)
  obtain ⟨rfl, hs⟩ := BeamcProofs.CertCheck.BifReturn.step_callFun r.code r.hb md r.pc r.hk nc
  obtain ⟨vf, vs, rf, reads⟩ := callFun_reads hs ns
  have ty := SameArgs.callFun_types wf r.hb r.hk
  refine ⟨dst, fn, us, vf, vs, ⟨r.code, r.hb, r.hk, nc, r.pc, rf, reads, ty.1⟩, rfl, himm,
    fun u hu => ?_, by rw [hus]; exact ty.2, ?_⟩
  · rw [hus] at hu
    exact hu
  · rw [hus]
    simp [List.mapM_cons, rf, reads]

/-- **The accepted `call_bif_apply_row_loop` emits one `ArgRun` per operand, reading `b.args[2..]`.** -/
private theorem call_bif_apply_row_loop_runs
    {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {b : certcheck_mach.path_check.Bar} (hb : ps.bars.val[ps.next_bar.val]? = some b)
    {bargs : Slice BeamcCore.Opt.ssa.ValId} (hlen : b.args.val.length = bargs.val.length + 2)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work work' : Std.U64} {ok0 : Bool} {i0 : Usize}
    (h : certcheck_mach.path_check.call_bif_apply_row_loop
      ar f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
      ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
      ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs work b.epoch ok0 i0 = ok (ar', work', true)) :
    ok0 = true ∧ Fr ar ar' ∧
      ∀ j, i0.val ≤ j → j < bargs.val.length →
        BeamcProofs.RouteB.Checker.Rule6Args.ArgRun f ps bargs.val (b.args.val.drop 2) b.epoch ar ar' j := by
  unfold certcheck_mach.path_check.call_bif_apply_row_loop at h
  have gen : ∀ n (a0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (ok1 : Bool) (i : Usize),
      bargs.val.length - i.val ≤ n →
      certcheck_mach.path_check.call_bif_apply_row_loop.body
        f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
        ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
        ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b.epoch a0 w0 ok1 i =
        ok (ControlFlow.done (ar', work', true)) ∨
      (∃ a1 w1 ok2 i1,
        certcheck_mach.path_check.call_bif_apply_row_loop.body
          f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b.epoch a0 w0 ok1 i =
          ok (ControlFlow.cont (a1, w1, ok2, i1)) ∧
        loop (fun (a, w, o, k) => certcheck_mach.path_check.call_bif_apply_row_loop.body
          f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b.epoch a w o k) (a1, w1, ok2, i1) =
          ok (ar', work', true)) →
      ok1 = true ∧ Fr a0 ar' ∧
        ∀ j, i.val ≤ j → j < bargs.val.length →
          BeamcProofs.RouteB.Checker.Rule6Args.ArgRun f ps bargs.val (b.args.val.drop 2) b.epoch a0 ar' j := by
    intro n
    induction n with
    | zero =>
      intro a0 w0 ok1 i hle hstep
      have hge : bargs.val.length ≤ i.val := by omega
      have hlt : ¬ (i < Slice.len bargs) := by simp [Slice.len]; omega
      rcases hstep with hdone | ⟨a1, w1, ok2, i1, hcont, -⟩
      · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hdone
        rw [if_neg hlt] at hdone
        have e := Result.ok_injective hdone
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨rfl, Fr.refl _, fun _ h1 h2 => absurd h2 (by omega)⟩
      · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hcont
        rw [if_neg hlt] at hcont
        cases Result.ok_injective hcont
    | succ n ih =>
      intro a0 w0 ok1 i hle hstep
      by_cases hlt : i < Slice.len bargs
      · rcases hstep with hdone | ⟨a1, w1, ok2, i1, hcont, hrest⟩
        · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hdone
          rw [if_pos hlt] at hdone
          cases ok1
          · rw [if_neg (by decide)] at hdone
            have e := Result.ok_injective hdone
            simp at e
          · rw [if_pos rfl] at hdone
            obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            obtain ⟨⟨_, _, _⟩, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
            cases Result.ok_injective hdone
        · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hcont
          rw [if_pos hlt] at hcont
          cases ok1
          · rw [if_neg (by decide)] at hcont
            cases Result.ok_injective hcont
          · rw [if_pos rfl] at hcont
            obtain ⟨vi, hvi, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            obtain ⟨b', hb', hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            obtain ⟨i10, hi10, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            obtain ⟨i11, hi11, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            obtain ⟨⟨ok2', a1', w1'⟩, harg, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            obtain ⟨i9, hi9, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcont
            have e := Result.ok_injective hcont
            simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            obtain ⟨ltb, hb'_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb'
            have hbeq : b' = b := by
              have := List.getElem?_eq_getElem ltb
              rw [← hb'_eq, hb] at this
              exact Option.some.inj this.symm
            subst hbeq
            have hi10v : i10.val = i.val + 2 := by
              have := UScalar.add_equiv i 2#usize; rw [hi10] at this; simp at this; exact this.2.1
            have hi9v : i9.val = i.val + 1 := by
              have := UScalar.add_equiv i 1#usize; rw [hi9] at this; simp at this; exact this.2.1
            have hlt_b : i.val < bargs.val.length := by simpa [Slice.len] using hlt
            have ⟨_, hvi_eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvi
            have ⟨lt_a, hi11_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi11
            have fr_step : Fr a0 a1' := BeamcProofs.RouteB.Checker.Rule6Args.gt_arg_ok _ harg
            rw [loop.eq_def] at hrest
            obtain ⟨r1, hr1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
            have hsub :
                certcheck_mach.path_check.call_bif_apply_row_loop.body
                  f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
                  ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
                  ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b'.epoch a1' w1' ok2' i9 =
                  ok (ControlFlow.done (ar', work', true)) ∨
                ∃ a2 w2 ok3 i2,
                  certcheck_mach.path_check.call_bif_apply_row_loop.body
                    f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
                    ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
                    ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b'.epoch a1' w1' ok2' i9 =
                    ok (ControlFlow.cont (a2, w2, ok3, i2)) ∧
                  loop (fun (a, w, o, k) => certcheck_mach.path_check.call_bif_apply_row_loop.body
                    f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
                    ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
                    ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs b'.epoch a w o k) (a2, w2, ok3, i2) =
                    ok (ar', work', true) := by
              cases r1 with
              | done rv =>
                have := Result.ok_injective hrest
                exact Or.inl (this ▸ hr1)
              | cont cv =>
                exact Or.inr ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2, hr1, hrest⟩
            obtain ⟨hok2, fr1, prev⟩ := ih a1' w1' ok2' i9 (by omega) hsub
            subst hok2
            refine ⟨rfl, fr_step.trans fr1, fun j hj1 hj2 => ?_⟩
            by_cases hej : j = i.val
            · subst hej
              refine ⟨hlt_b, by simp [List.length_drop]; omega, a0, a1', w0, w1', Fr.refl _, ?_, fr1⟩
              rw [List.getElem_drop]
              have hidx : 2 + i.val = i10.val := by rw [hi10v]; omega
              have hvi_b : vi = bargs.val[i.val]'hlt_b := hvi_eq
              simpa [hvi_b, hidx, hi11_eq] using harg
            · obtain ⟨hj', ha', a0', a1'', w0', w1'', f1, hok, f2⟩ := prev j (by rw [hi9v]; omega) hj2
              exact ⟨hj', ha', a0', a1'', w0', w1'', fr_step.trans f1, hok, f2⟩
      · have hge : bargs.val.length ≤ i.val := by simpa [Slice.len] using hlt
        rcases hstep with hdone | ⟨_, _, _, _, hcont, -⟩
        · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hdone
          rw [if_neg hlt] at hdone
          have e := Result.ok_injective hdone
          simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨rfl, Fr.refl _, fun _ h1 h2 => absurd h2 (by omega)⟩
        · unfold certcheck_mach.path_check.call_bif_apply_row_loop.body at hcont
          rw [if_neg hlt] at hcont
          cases Result.ok_injective hcont
  rw [loop.eq_def] at h
  obtain ⟨r0, hr0, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  refine gen (bargs.val.length - i0.val) ar work ok0 i0 (Nat.le_refl _) ?_
  cases r0 with
  | done rv =>
    have := Result.ok_injective hrest
    exact Or.inl (this ▸ hr0)
  | cont cv =>
    exact Or.inr ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2, hr0, hrest⟩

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
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1))
    (hexit : s3.exit = some t)
    (htne : (t : Std.U32) ≠ ssa_sym.sym.NONE) :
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
    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩ | ⟨-, has, -⟩
    · exact h'
    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
    · simp [BeamcProofs.SsaSym.Ext.funArityPrim] at has
  rw [hk1_eq] at h
  rcases hk1b with hk1e | hk1e <;> (rw [hk1e] at h; dsimp only at h) <;>
  · obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb3 : b3
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hb3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb3 h
    obtain ⟨handler, hhh, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb4t : b4 = true := by
      unfold certcheck_mach.path_check.is_prim_branch_only at hb4
      have hk1' : key.1 = certcheck_mach.path_check.B_PRIM := by
        unfold certcheck_mach.path_check.barrier_key at hkey
        simp only [Std.bind_ok] at hkey
        obtain ⟨b0, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at h1
        · obtain ⟨o, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          cases o with
          | none => cases Result.ok_injective h2
          | some pk =>
            obtain ⟨v, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
            have hpk := Option.some.inj (Result.ok_injective h3)
            rw [← hpk]
        · cases Result.ok_injective h1
      rw [if_pos hk1'] at hb4
      have hh' : handler = t := by
        unfold certcheck_mach.path_check.exit_block at hhh
        rw [hexit] at hhh
        exact (Result.ok_injective hhh).symm
      rw [hh'] at hb4
      have := Result.ok_injective hb4
      rw [this.symm]
      simp [htne]
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb4t h
    unfold certcheck_mach.path_check.prim_bo_row at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if (r.deref.len != i2) = true then _ else _) = _ at h
    cases hlr : (r.deref.len != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : r.deref.len = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv s3.defs.deref.len 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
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
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1))
    (hexit : s3.exit = some t)
    (htne : (t : Std.U32) ≠ ssa_sym.sym.NONE) :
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
    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩ | ⟨-, has, -⟩
    · exact h'
    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
    · simp [BeamcProofs.SsaSym.Ext.funArityPrim] at has
  rw [hk1_eq] at h
  rcases hk1b with hk1e | hk1e <;> (rw [hk1e] at h; dsimp only at h) <;>
  · obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb3 : b3
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hb3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb3 h
    obtain ⟨handler, hhh, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb4t : b4 = true := by
      unfold certcheck_mach.path_check.is_prim_branch_only at hb4
      have hk1' : key.1 = certcheck_mach.path_check.B_PRIM := by
        unfold certcheck_mach.path_check.barrier_key at hkey
        simp only [Std.bind_ok] at hkey
        obtain ⟨b0, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at h1
        · obtain ⟨o, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          cases o with
          | none => cases Result.ok_injective h2
          | some pk =>
            obtain ⟨v, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
            have hpk := Option.some.inj (Result.ok_injective h3)
            rw [← hpk]
        · cases Result.ok_injective h1
      rw [if_pos hk1'] at hb4
      have hh' : handler = t := by
        unfold certcheck_mach.path_check.exit_block at hhh
        rw [hexit] at hhh
        exact (Result.ok_injective hhh).symm
      rw [hh'] at hb4
      have := Result.ok_injective hb4
      rw [this.symm]
      simp [htne]
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb4t h
    unfold certcheck_mach.path_check.prim_bo_row at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if (r.deref.len != i2) = true then _ else _) = _ at h
    cases hlr : (r.deref.len != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : r.deref.len = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv s3.defs.deref.len 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
    omega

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
  obtain ⟨vals0, nres0, ar10, res0, hlast0, heq_len0, hres0_len, hb10⟩ :=
    BeamcProofs.CertCheck.CutWalk.tgt_event_bar_vals hte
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hpr0, -, -, -, -, _, _⟩ := ht0
    exact paired_results_src_row_ok hpr0 hpz_mem
  obtain ⟨o_sr, ho_sr⟩ := hsr_ex
  obtain ⟨b'', k'', l'', e_sr, eb, ek⟩ := src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr
    (by simpa using r1) (List.getElem?_eq_some_iff.mp hins).1 runs ho_sr
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
      tgt_rest R ht hy hs
    unfold TgtAt at ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, haspS, hwS⟩ := ht
    obtain ⟨-, -, -, ⟨_, hps0S⟩⟩ := apply_src_projs_fields haspS
    obtain ⟨nET, wET⟩ := walkRun_append_mstep runT hwS
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
    have hpwET := bars_pairwise_lt_bv sf wET rfl cr0 (by rw [hps0S]; rfl)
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
  obtain ⟨_, _, _, w1, ar3, st0', stM', env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, -, -, -, hasp, hw⟩ := ht
  obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := apply_src_projs_fields hasp
  have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  obtain ⟨⟨e0, he0, hst0⟩, he_len⟩ := paired_results_mapGet_entry hpr hpz_mem huniq
    (b := b'') (k := k'') (l := l'')
    (by rw [ho_sr, e_sr])
    (by rw [eb, hbw]; exact h2.hsb) (by rw [ek]; exact hins) ⟨_, hkey⟩
  rw [hps0] at hbr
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

set_option maxHeartbeats 800000 in
theorem bar_pair_gen (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nd : op ≠ mach_verify.segprod.B_CALL_DIRECT)
    (nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm)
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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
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
      ((op = certcheck_mach.path_check.B_CALL_BIF ∨ op = certcheck_mach.path_check.B_TAIL_APPLY) ∧
        ∃ (m fn : U32) (vs : List FullVal) (own : Bool),
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ (if own then [1#u64] else []) ∧
        BifRow X σ1 m fn vs own ∧ (own = true → ResNamed ar psT ps' step) ∧
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
        ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs ∧
        (op = certcheck_mach.path_check.B_TAIL_APPLY → ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
          RowsAt X.names X.code X.m X.f X.base X.entry X.link b ∧ X.f.blocks.val[b]? = some sb ∧
          sb.term = .TailCallBif m fn us ∧ σ1.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length ∧
          (us.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs)) ∨
      (op = certcheck_mach.path_check.B_TAIL_APPLY ∧ imm.val = [] ∧
        -- its paired result is a node of the target's own
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (m fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vm vf : FullVal) (vs : List FullVal),
          ApplyRow X σ1 b sb m fn us vm vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vm :: vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_TAIL_FUN ∧ imm.val = [] ∧
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vf : FullVal) (vs : List FullVal),
          FunRow X σ1 b sb fn us vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_CALL_APPLY ∧
        ((imm.val = [] ∧
          ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
            (m fn : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vs : List FullVal),
            args.val.length = bargs.val.length + 2 ∧
            CallBifApplyRow X σ1 b k sb dst m fn bargs vs ∧
            (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
              ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
                ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
            ArgsRepr (heapView X.arch X.prog σt)
              ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs ∧
            FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m.val) ∧
            FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom fn.val)) ∨
          (imm.val = [1#u64] ∧
            ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
              (m fn : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
              (xt : BeamcCore.Opt.ssa.BlockId) (vs : List FullVal),
              args.val.length = bargs.val.length + 2 ∧
              CallBifApplyTrampRow X σ1 b k sb dst m fn bargs xt vs ∧
              ArgsRepr (heapView X.arch X.prog σt)
                ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs ∧
              FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m.val) ∧
              FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom fn.val))))) := by
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := srcPart_of_stop R ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  rw [hseen] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1,
      ⟨envT, hlit, hnames⟩, -, -, -, pairW, pairW_runs, pair_imm⟩ :=
    pair_at_with_runs R gcG hA ht hpc hsg hi hte coh zin mvi al src fa nnv lk lf stat hreg al8 hnc hres nn words hs
  have S := stat Es envT hlit hnames
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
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
    exact ⟨hlen, pairW hpb Fe fF Fa dom ty reads⟩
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
    rw [len]
    exact argsRepr_of_words (by have := (SameArgs.reads_at reads).1; omega) nr key2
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
    simp only at hq fF hbz logZ p3 at1 hn runs
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at hq; omega)
    rcases hbr with ⟨hedge, s3, a2, hsym, nov2, hbn⟩ |
      ⟨dst, m_at, f_at, bargs, exc, b2, handler, rfl, hb2, hb2op, hexc0, hhat0, hcb⟩
    swap
    · -- `CallBif` paired with a packed export `B_CALL_APPLY` barrier (`call_bif_apply_row`)
      rw [hbu, hsb] at hbk
      cases hbk
      obtain ⟨ts, ss, b2', res', s3, ar3', ar4', -, hb2', -, -, hb2op', hb2imm, hlen_b, hres_eq, hres_len,
        ⟨ar1m, ar2m, w1l, hloop, hov2m, ⟨_, _, _, _, hm_imm, hf_imm⟩⟩, hsym', hov', hnamed,
        hbars_eq, hdec_eq, h6v, h7v, -, -, hnone'⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      rw [hb2] at hb2'; cases hb2'
      rw [hbz] at hb2; cases hb2
      have hfr4_a : ∃ ar1x ar2x ar3x ar4x w1x sx,
          (∃ i4 mw, ssa_sym.sym.Arena.imm a1 i4 = ok (mw, ar1x)) ∧
          (∃ i5 fw, ssa_sym.sym.Arena.imm ar1x i5 = ok (fw, ar2x)) ∧
          certcheck_mach.path_check.call_bif_apply_row_loop ar2x X.f psz.env psz.readable psz.lits
            psz.lit_at psz.lits_ep psz.bars psz.next_bar psz.next_pair psz.next_dec
            psz.step psz.epoch psz.bifs psz.mem psz.heap psz.heap0 psz.room psz.bar_res
            psz.decided psz.term_res psz.gc_epochs psz.stack_lo psz.stack_hi psz.alive
            psz.moved psz.past psz.seed psz.lit_tuples psz.src_projs psz.src_proj_words
            bargs.deref wz st.epoch true 0#usize = ok (ar3x, w1x, true) ∧
          certcheck_mach.path_check.instr_sym ar3x X.f (.CallBif dst m_at f_at bargs exc) argsv.deref = ok (sx, ar4x) ∧
          Fr ar4x a := by
        by_cases hnone : handler = ssa_sym.sym.NONE
        · exact ⟨ar1m, ar2m, ar3', ar4', w1l, s3, ⟨_, _, hm_imm⟩, ⟨_, _, hf_imm⟩, hloop, hsym',
            by rw [(hnone' hnone).1]; exact Fr.refl _⟩
        · have hcb' := hcb
          unfold certcheck_mach.path_check.call_bif_apply_row at hcb'
          by_cases hnp : psz.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
          · rw [if_pos hnp] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hnp] at hcb'
          by_cases hnb : psz.next_bar ≥ psz.bars.len
          · rw [if_pos hnb] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hnb] at hcb'
          obtain ⟨⟨ts0, ss0⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨b0', hb0', hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨lt_b0, hb0'_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0'
          have hb0'_eq : b0' = { step, op, imm, args, results := res, epoch := st.epoch } := by
            have := hbz; rw [List.getElem?_eq_getElem lt_b0] at this
            rw [hb0'_get]; exact Option.some.inj this
          subst hb0'_eq
          obtain ⟨imm_ok, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hts0 : ts0 != step
          · rw [if_pos hts0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hts0] at hcb'
          by_cases hss0 : ss0 != psz.step
          · rw [if_pos hss0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hss0] at hcb'
          by_cases hop0 : op != certcheck_mach.path_check.B_CALL_APPLY
          · rw [if_pos hop0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hop0] at hcb'
          cases imm_ok
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          obtain ⟨i30, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hlen0 : alloc.vec.Vec.len args != i30
          · rw [if_pos hlen0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hlen0] at hcb'
          obtain ⟨i40, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨mw0, ar10⟩, hm0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i50, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨fw0, ar20⟩, hf0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ar20.overflow = true then _ else _) = _ at hcb'
          by_cases hov0 : ar20.overflow = true
          · rw [if_pos hov0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hov0] at hcb'
          obtain ⟨mg0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨fg0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hmg0 : mg0 != mw0
          · rw [if_pos hmg0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hmg0] at hcb'
          by_cases hfg0 : fg0 != fw0
          · rw [if_pos hfg0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hfg0] at hcb'
          obtain ⟨⟨ar30, w10, ok10⟩, hl0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          dsimp only at hcb'
          cases ok10
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          obtain ⟨b10, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨res0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i60, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i70, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨s0, ar40⟩, hs0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ar40.overflow = true then _ else _) = _ at hcb'
          by_cases hov40 : ar40.overflow = true
          · rw [if_pos hov40] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hov40] at hcb'
          by_cases hlen40 : alloc.vec.Vec.len s0.defs != alloc.vec.Vec.len res0
          · rw [if_pos hlen40] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hlen40] at hcb'
          obtain ⟨bn0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          cases bn0
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          have hne' : (handler != ssa_sym.sym.NONE) = true := by simpa [bne] using hnone
          rw [if_pos hne'] at hcb'
          obtain ⟨⟨ex0, ar50, ps10, w20⟩, hexd0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ex0 = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb'
          by_cases hex0 : ex0 = certcheck_mach.path_check.EXC_RAISED
          · rw [if_pos hex0] at hcb'
            obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hex0] at hcb'
          by_cases hex1 : ex0 != opt_verify.VALID
          · rw [if_pos hex1] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hex1] at hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          have heq_a : ar50 = a := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hcb')).2).1
          exact ⟨ar10, ar20, ar30, ar40, w10, s0, ⟨i40, mw0, hm0⟩, ⟨i50, fw0, hf0⟩, hl0, hs0,
            heq_a ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hexd0⟩
      obtain ⟨ar1x, ar2x, ar3x, ar4x, w1x, sx, ⟨_, _, hm_immx⟩, ⟨_, _, hf_immx⟩, hloopx, hsymx, hfr4x⟩ := hfr4_a
      have hrepr_common :
          args.val.length = bargs.val.length + 2 ∧
          ∃ vs, ArgsRepr (heapView X.arch X.prog σt)
            ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs ∧
            (exc = none → (bargs.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs) := by
        obtain ⟨-, fr_loop, runs_l⟩ := call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloopx
        have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
          simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
          have := fF.2.1; omega
        have nova : a.overflow = false := fF.1.2.2.1
        have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
        have ty := SameArgs.callBif_types wf hsb hins
        obtain ⟨vs, reads⟩ := callBif_reads rows hsb at1.md at1.pc hins
          (fun t ht => by subst ht; exact (handler_ok S.struct small hsb hins).2) (safeFrom_now at1.safe)
        have hlen_args : args.val.length = bargs.val.length + 2 := by
          simpa using hlen_b
        have hlen_vs : vs.length = bargs.val.length := (SameArgs.reads_at reads).1
        have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
        have hfr3_a : Fr ar3x a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsymx).trans hfr4x
        have hrepr : ArgsRepr (heapView X.arch X.prog σt)
            ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs := by
          have key2 := pairW_runs (a2 := ar2x) (a := a) (off := 2) (us := bargs.val)
            (fr_loop.trans hfr3_a)
            (fun j hj => by
              simpa using (runs_l j (Nat.zero_le j) (by simpa using hj)).mono hfr3_a)
            fF ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_immx).trans
                (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_immx)))
            (fun u hu => dom u hu) ty.2 reads
          refine argsRepr_of_words hlen_vs.symm
            (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
              (by intros; nofun) u hu)
            (fun j u v hu hv => key2 j u v hu hv)
        exact ⟨hlen_args, vs, hrepr, fun _ => reads⟩
      by_cases hnone : handler = ssa_sym.sym.NONE
      swap
      · have hb2imm1 : imm.val = [1#u64] := by
          simpa [bne, hnone] using hb2imm
        obtain ⟨key0, hkey0⟩ : ∃ key, certcheck_mach.path_check.barrier_key
            (.CallBif dst m_at f_at bargs exc) = ok (some key) := by
          unfold certcheck_mach.path_check.barrier_key
          simp only [hexc0, Std.bind_ok, bne_self_eq_false]
          obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m_at f_at (handler != ssa_sym.sym.NONE) = ok v := by
            unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
            have hmax : 2 < Usize.max := by
              rcases System.Platform.numBits_eq with h | h <;>
                simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
            have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
              simp only [alloc.vec.Vec.new, List.length_nil]
              exact Nat.lt_trans (by decide : 0 < 2) hmax
            obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
              (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m_at) hlen0)
            have hlen1 : v1.val.length < Usize.max := by
              rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
              exact Nat.lt_trans (by decide : 1 < 2) hmax
            obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
              (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 f_at) hlen1)
            have hlen2 : v2.val.length < Usize.max := by
              rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
                List.length_cons, List.length_nil]
              exact hmax
            obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
              (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
            exact ⟨v3, by
              have hne : (handler != ssa_sym.sym.NONE) = true := by simpa [bne] using hnone
              simp only [lift, hne, ↓reduceIte, Std.bind_ok]
              rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
          rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
          exact ⟨_, rfl⟩
        obtain ⟨hlen_c, vs_c, hrepr_c, -⟩ := hrepr_common
        obtain ⟨xt, hxt_eq⟩ : ∃ xt, exc = some xt := by
          cases exc with
          | none =>
            unfold certcheck_mach.path_check.exit_block at hexc0
            exact absurd (Result.ok_injective hexc0).symm hnone
          | some xt => exact ⟨xt, rfl⟩
        have hreads_c : (bargs.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs_c := by
          have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
          obtain ⟨vs', reads'⟩ := callBif_reads rows hsb at1.md at1.pc hins
            (fun t ht => by
              cases Option.some.inj (hxt_eq.symm.trans ht)
              rw [hxt_eq] at hins
              exact (handler_ok S.struct small hsb hins).2)
            (safeFrom_now at1.safe)
          have hlen_vs' : vs'.length = bargs.val.length := (SameArgs.reads_at reads').1
          have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
          have ty := SameArgs.callBif_types wf hsb hins
          have key2 := pairW_runs (a2 := ar2x) (a := a) (off := 2) (us := bargs.val)
            ((call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloopx).2.1.trans
              ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsymx).trans hfr4x))
            (fun j hj => by
              simpa using ((call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloopx).2.2 j (Nat.zero_le j) (by simpa using hj)).mono
                ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsymx).trans hfr4x))
            fF ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_immx).trans
                (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_immx)))
            (fun u hu => dom u hu) ty.2 reads'
          have hrepr' : ArgsRepr (heapView X.arch X.prog σt)
              ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs' :=
            argsRepr_of_words hlen_vs'.symm
              (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
                (by intros; nofun) u hu)
              (fun j u v hu hv => key2 j u v hu hv)
          have hvs_eq : vs' = vs_c := BeamcProofs.CertCheck.WorldAhead.argsRepr_functional hrepr' hrepr_c
          rwa [← hvs_eq]
        have hmf_repr_c :
            FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m_at.val) ∧
            FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom f_at.val) := by
          have hcb' := hcb
          unfold certcheck_mach.path_check.call_bif_apply_row at hcb'
          by_cases hnp : psz.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
          · rw [if_pos hnp] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hnp] at hcb'
          by_cases hnb : psz.next_bar ≥ psz.bars.len
          · rw [if_pos hnb] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hnb] at hcb'
          obtain ⟨⟨ts0, ss0⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨b0', hb0', hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨lt_b0, hb0'_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0'
          have hb0'_eq : b0' = { step, op, imm, args, results := res, epoch := st.epoch } := by
            have := hbz; rw [List.getElem?_eq_getElem lt_b0] at this
            rw [hb0'_get]; exact Option.some.inj this
          subst hb0'_eq
          obtain ⟨imm_ok, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hts0 : ts0 != step
          · rw [if_pos hts0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hts0] at hcb'
          by_cases hss0 : ss0 != psz.step
          · rw [if_pos hss0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hss0] at hcb'
          by_cases hop0 : op != certcheck_mach.path_check.B_CALL_APPLY
          · rw [if_pos hop0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hop0] at hcb'
          cases imm_ok
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          obtain ⟨i30, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hlen0 : alloc.vec.Vec.len args != i30
          · rw [if_pos hlen0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hlen0] at hcb'
          obtain ⟨i40, hi40, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨mw0, ar10⟩, hm0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i50, hi50, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨fw0, ar20⟩, hf0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ar20.overflow = true then _ else _) = _ at hcb'
          by_cases hov0 : ar20.overflow = true
          · rw [if_pos hov0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hov0] at hcb'
          obtain ⟨mg0, hmg_get, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨fg0, hfg_get, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          by_cases hmg0 : mg0 != mw0
          · rw [if_pos hmg0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hmg0] at hcb'
          by_cases hfg0 : fg0 != fw0
          · rw [if_pos hfg0] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hfg0] at hcb'
          obtain ⟨⟨ar30, w10, ok10⟩, hl0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          dsimp only at hcb'
          cases ok10
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          obtain ⟨b10, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨res0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i60, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨i70, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨⟨s0, ar40⟩, hs0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ar40.overflow = true then _ else _) = _ at hcb'
          by_cases hov40 : ar40.overflow = true
          · rw [if_pos hov40] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hov40] at hcb'
          by_cases hlen40 : alloc.vec.Vec.len s0.defs != alloc.vec.Vec.len res0
          · rw [if_pos hlen40] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hlen40] at hcb'
          obtain ⟨bn0, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          cases bn0
          · exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          have hne' : (handler != ssa_sym.sym.NONE) = true := by simpa [bne] using hnone
          rw [if_pos hne'] at hcb'
          obtain ⟨⟨ex0, ar50, ps10, w20⟩, hexd0, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          change (if ex0 = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb'
          by_cases hex0 : ex0 = certcheck_mach.path_check.EXC_RAISED
          · rw [if_pos hex0] at hcb'
            obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hex0] at hcb'
          by_cases hex1 : ex0 != opt_verify.VALID
          · rw [if_pos hex1] at hcb'
            exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hex1] at hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          have heq_a : ar50 = a := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hcb')).2).1
          have hfr40 : Fr ar40 a := heq_a ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hexd0
          have harg0_eq : args.val[0]? = some mw0 := by
            obtain ⟨lt0, eq0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmg_get
            have hmw : mg0 = mw0 := UScalar.eq_of_val_eq (by simpa [bne] using hmg0)
            have lt0' : 0 < args.val.length := by simpa using lt0
            rw [List.getElem?_eq_getElem lt0']
            exact congrArg some (eq0.symm.trans hmw)
          have harg1_eq : args.val[1]? = some fw0 := by
            obtain ⟨lt1, eq1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hfg_get
            have hfw : fg0 = fw0 := UScalar.eq_of_val_eq (by simpa [bne] using hfg0)
            have lt1' : 1 < args.val.length := by simpa using lt1
            rw [List.getElem?_eq_getElem lt1']
            exact congrArg some (eq1.symm.trans hfw)
          have enc_val : ∀ {id : U32} {t : U64}, BeamcCore.CertCheck.abi.encode_atom id = ok t →
              t.val = id.val * 64 + 11 := by
            intro id t h
            have br : BeamcCore.CertCheck.abi.encode_atom id = beamc_core.abi.encode_atom id := by
              simp only [BeamcCore.CertCheck.abi.encode_atom, beamc_core.abi.encode_atom,
                BeamcCore.CertCheck.abi.IMMED2_SHIFT, beamc_core.abi.IMMED2_SHIFT,
                BeamcCore.CertCheck.abi.TAG_ATOM, beamc_core.abi.TAG_ATOM]
            obtain ⟨t', e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec id
            rw [br, e] at h
            rw [← Result.ok_injective h]; exact hv
          have hm_id := enc_val hi40
          have hf_id := enc_val hi50
          have hlt0 : 0 < args.val.length := (List.getElem?_eq_some_iff.mp harg0_eq).1
          have hlt1 : 1 < args.val.length := (List.getElem?_eq_some_iff.mp harg1_eq).1
          have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
            simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]; have := fF.2.1; omega
          have nova : a.overflow = false := fF.1.2.2.1
          have F2_a : Fr ar20 a :=
            (call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hl0).2.1.trans
              ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hs0).trans hfr40)
          have F1_a : Fr ar10 a := (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf0).trans F2_a
          have Fz_a : Fr arz a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm0).trans F1_a)
          have har1_a : ar10.nodes.val <+: a.nodes.val := ext_prefix (F1_a.2 nova bd)
          have har2_a : ar20.nodes.val <+: a.nodes.val := ext_prefix (F2_a.2 nova bd)
          have hn_mw_a : a.nodes.val[mw0.val]? = some (.Imm i40) := by
            unfold ssa_sym.sym.Arena.imm at hm0
            exact (BeamcProofs.CertCheck.AddSound.intern_node hm0 har1_a
              (by
                cases h : ar10.overflow with
                | false => rfl
                | true => exact absurd (F1_a.1 h) (by simp [nova]))).1
          have hn_fw_a : a.nodes.val[fw0.val]? = some (.Imm i50) := by
            unfold ssa_sym.sym.Arena.imm at hf0
            exact (BeamcProofs.CertCheck.AddSound.intern_node hf0 har2_a
              (by
                cases h : ar20.overflow with
                | false => rfl
                | true => exact absurd (F2_a.1 h) (by simp [nova]))).1
          have hm_bv : argWord 0 = BitVec.ofNat 64 (encodeAtom m_at.val).toNat := by
            rw [pair_imm Fz_a fF hlt0 harg0_eq hn_mw_a]
            apply BitVec.eq_of_toNat_eq
            have hm32 : m_at.val < 2 ^ 32 := m_at.hmax
            change i40.val = (UInt64.ofNat (m_at.val * 64 + 11)).toNat % 2 ^ 64
            rw [hm_id]; simp [UInt64.toNat_ofNat]; omega
          have hf_bv : argWord 1 = BitVec.ofNat 64 (encodeAtom f_at.val).toNat := by
            rw [pair_imm Fz_a fF hlt1 harg1_eq hn_fw_a]
            apply BitVec.eq_of_toNat_eq
            have hf32 : f_at.val < 2 ^ 32 := f_at.hmax
            change i50.val = (UInt64.ofNat (f_at.val * 64 + 11)).toNat % 2 ^ 64
            rw [hf_id]; simp [UInt64.toNat_ofNat]; omega
          exact ⟨hm_bv ▸ BeamcProofs.Sim.fullRepr_atom m_at.hmax,
            hf_bv ▸ BeamcProofs.Sim.fullRepr_atom f_at.hmax⟩
        have het_c : ∃ xh, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base xt = some xh := by
          obtain ⟨i1, hi1_v, hi1_h⟩ := hhat0 hnone
          have he_val : handler.val = xt.val := by
            rw [hxt_eq] at hexc0
            unfold certcheck_mach.path_check.exit_block at hexc0
            have := Result.ok_injective hexc0
            rw [← this]
          have hsome := BeamcProofs.SsaSym.Ext.handlerAt_some (hi1_v.trans he_val) hi1_h
          cases hh : BeamcProofs.Opt.Extracted.CoreToFullSsa.handlerAt X.f xt with
          | none => simp [hh] at hsome
          | some kind =>
            exact ⟨⟨blockPc X.f X.base xt.val, kind⟩, by
              simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget, hh]⟩
        have rows_c := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
        have ty_c := SameArgs.callBif_types wf hsb hins
        exact ⟨σ1, tr1, st1, er1, pk, at1.md,
          ⟨b', sb, hsb, .inl ⟨k.val, _, key0, hins, at1.pc, hkey0, rfl, rfl⟩⟩,
          at1.safe, .inr (.inr (.inr (.inr ⟨hb2op', .inr ⟨hb2imm1, b', k.val, sb, dst, m_at, f_at, bargs, xt, vs_c,
            hlen_c, ⟨rows_c, hsb, hxt_eq ▸ hins, het_c, at1.pc, hreads_c, ty_c.1⟩,
            hrepr_c, hmf_repr_c.1, hmf_repr_c.2⟩⟩)))⟩
      obtain ⟨har'_eq, hndec'⟩ := hnone' hnone
      have hb2imm0 : imm.val = [] := by
        simpa [bne, hnone] using hb2imm
      have hna_exc : exc = none := by
        cases exc with
        | none => rfl
        | some t =>
          unfold certcheck_mach.path_check.exit_block at hexc0
          have ht0 : t = ssa_sym.sym.NONE := by
            have := Result.ok_injective hexc0; rwa [hnone] at this
          exact absurd ht0 (handler_ok S.struct small hsb hins).1
      subst hna_exc
      obtain ⟨-, fr_loop, runs_l⟩ := call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloop
      have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
        simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
        have := fF.2.1; omega
      have nova : a.overflow = false := fF.1.2.2.1
      have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
      have ty := SameArgs.callBif_types wf hsb hins
      obtain ⟨vs, reads⟩ := callBif_reads rows hsb at1.md at1.pc hins (by intros; cases ‹_›) (safeFrom_now at1.safe)
      have hlen_args : args.val.length = bargs.val.length + 2 := by
        have h0 := congrArg (fun x => x.args.val.length) (Option.some.inj (hbz.symm.trans (by rw [hbz])))
        simpa using hlen_b
      obtain ⟨key0, hkey0⟩ : ∃ key, certcheck_mach.path_check.barrier_key
          (.CallBif dst m_at f_at bargs none) = ok (some key) := by
        unfold certcheck_mach.path_check.barrier_key certcheck_mach.path_check.exit_block
        simp only [Std.bind_ok, ne_eq, bne_self_eq_false]
        obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m_at f_at false = ok v := by
          unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
          have hmax : 1 < Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
          have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
            simp only [alloc.vec.Vec.new, List.length_nil]
            exact Nat.lt_trans Nat.zero_lt_one hmax
          obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m_at) hlen0)
          have hlen1 : v1.val.length < Usize.max := by
            rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]; exact hmax
          obtain ⟨v2, hv2, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 f_at) hlen1)
          exact ⟨v2, by
            simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
        rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
        exact ⟨_, rfl⟩
      have hres_ty : SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term := by
        intro sf tr ct no2 bar hbT r hr u hu
        have hre := resEq sf tr ct no2 bar hbT
        rw [hre] at hr
        dsimp only at hres_eq
        rw [← hres_eq] at hr
        have hdefs : s3.defs.val.map (·.1) = [dst] := by
          have hs := hsym'
          unfold certcheck_mach.path_check.instr_sym at hs
          simp only [Std.bind_ok] at hs
          obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective he)
          unfold alloc.vec.Vec.push at hd
          try dsimp only at hd
          split at hd
          · rw [← Result.ok_injective hd]; simp
          · simp at hd
        have hrr_len : res'.val.length = 1 := by
          rw [hres_len, ← List.length_map (·.1), hdefs]; rfl
        obtain ⟨r0, hr0⟩ : ∃ r0, res'.val = [r0] := List.length_eq_one_iff.mp hrr_len
        have hr_eq : r = r0 := by rw [hr0] at hr; simpa using hr
        subst hr_eq
        have hnode : a.nodes.val[r.val]? = some (.Val dst) := by
          unfold certcheck_mach.path_check.results_named at hnamed
          simp only [Bool.false_eq_true, ↓reduceIte] at hnamed
          have h := BeamcProofs.SsaSym.Ext.results_are_dsts_at hnamed 0
            (d := dst) (r := r)
            (by rw [BeamcProofs.Ssa.deref_val, hdefs]; rfl)
            (by rw [BeamcProofs.Ssa.deref_val, hr0]; rfl)
          rwa [← har'_eq] at h
        have hsz : ar.nodes.val <+: a.nodes.val := by
          have Fz_pre : Fr arz a := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy |>.trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_imm).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm).trans
                (fr_loop.trans (har'_eq ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))))
          exact ((p1.trans p2).trans p3).trans (ext_prefix (Fz_pre.2 nova bd))
        have hu' := BeamcProofs.CertCheck.AddSound.prefix_getElem? hsz hu
        rw [hnode] at hu'
        cases Option.some.inj hu'
        exact ty.1
      have hlen_vs : vs.length = bargs.val.length := (SameArgs.reads_at reads).1
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
      have hrepr : ArgsRepr (heapView X.arch X.prog σt)
          ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs := by
        have hfr3_a : Fr ar3' a := har'_eq ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'
        have key2 := pairW_runs (a2 := ar2m) (a := a) (off := 2) (us := bargs.val)
          (fr_loop.trans hfr3_a)
          (fun j hj => by
            simpa using (runs_l j (Nat.zero_le j) (by simpa using hj)).mono hfr3_a)
          fF ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_imm).trans
              (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm)))
          (fun u hu => dom u hu) ty.2 reads
        refine argsRepr_of_words hlen_vs.symm
          (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
            (by intros; nofun) u hu)
          (fun j u v hu hv => key2 j u v hu hv)
      have hmf_repr :
          FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m_at.val) ∧
          FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom f_at.val) := by
        obtain ⟨ba, i4, mw, ar1m', i5, fw, ar2m', hba, hi4, hm_imm', hi5, hf_imm', harg0, harg1, -,
          ar3m', ar4m', w1m', sm', hloop', hsym'', hnone_ar⟩ :=
          BeamcProofs.SsaSym.Ext.call_bif_apply_row_atoms hcb
        rw [hbz] at hba; cases hba
        have enc_val : ∀ {id : U32} {t : U64}, BeamcCore.CertCheck.abi.encode_atom id = ok t →
            t.val = id.val * 64 + 11 := by
          intro id t h
          have br : BeamcCore.CertCheck.abi.encode_atom id = beamc_core.abi.encode_atom id := by
            simp only [BeamcCore.CertCheck.abi.encode_atom, beamc_core.abi.encode_atom,
              BeamcCore.CertCheck.abi.IMMED2_SHIFT, beamc_core.abi.IMMED2_SHIFT,
              BeamcCore.CertCheck.abi.TAG_ATOM, beamc_core.abi.TAG_ATOM]
          obtain ⟨t', e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec id
          rw [br, e] at h
          rw [← Result.ok_injective h]; exact hv
        have hm_id := enc_val hi4
        have hf_id := enc_val hi5
        have hlt0 : 0 < args.val.length := by omega
        have hlt1 : 1 < args.val.length := by omega
        have Fz_a : Fr arz a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
          ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_imm).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm).trans
              (fr_loop.trans (har'_eq ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))))
        obtain ⟨-, fr_loop', -⟩ := call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloop'
        have F2_a : Fr ar2m' a := by
          have ha4 : ar4m' = a := (hnone_ar hnone).symm
          exact fr_loop'.trans (ha4 ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'')
        have F1_a : Fr ar1m' a := (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm').trans F2_a
        have har1_a : ar1m'.nodes.val <+: a.nodes.val := ext_prefix (F1_a.2 nova bd)
        have har2_a : ar2m'.nodes.val <+: a.nodes.val := ext_prefix (F2_a.2 nova bd)
        have hn_mw_a : a.nodes.val[mw.val]? = some (.Imm i4) := by
          unfold ssa_sym.sym.Arena.imm at hm_imm'
          exact (BeamcProofs.CertCheck.AddSound.intern_node hm_imm' har1_a
            (by
              cases h : ar1m'.overflow with
              | false => rfl
              | true => exact absurd (F1_a.1 h) (by simp [nova]))).1
        have hn_fw_a : a.nodes.val[fw.val]? = some (.Imm i5) := by
          unfold ssa_sym.sym.Arena.imm at hf_imm'
          exact (BeamcProofs.CertCheck.AddSound.intern_node hf_imm' har2_a
            (by
              cases h : ar2m'.overflow with
              | false => rfl
              | true => exact absurd (F2_a.1 h) (by simp [nova]))).1
        have hm_bv : argWord 0 = BitVec.ofNat 64 (encodeAtom m_at.val).toNat := by
          rw [pair_imm Fz_a fF hlt0 harg0 hn_mw_a]
          apply BitVec.eq_of_toNat_eq
          have hm32 : m_at.val < 2 ^ 32 := m_at.hmax
          change i4.val = (UInt64.ofNat (m_at.val * 64 + 11)).toNat % 2 ^ 64
          rw [hm_id]
          simp [UInt64.toNat_ofNat]
          omega
        have hf_bv : argWord 1 = BitVec.ofNat 64 (encodeAtom f_at.val).toNat := by
          rw [pair_imm Fz_a fF hlt1 harg1 hn_fw_a]
          apply BitVec.eq_of_toNat_eq
          have hf32 : f_at.val < 2 ^ 32 := f_at.hmax
          change i5.val = (UInt64.ofNat (f_at.val * 64 + 11)).toNat % 2 ^ 64
          rw [hf_id]
          simp [UInt64.toNat_ofNat]
          omega
        exact ⟨hm_bv ▸ BeamcProofs.Sim.fullRepr_atom m_at.hmax,
          hf_bv ▸ BeamcProofs.Sim.fullRepr_atom f_at.hmax⟩
      exact ⟨σ1, tr1, st1, er1, pk, at1.md,
        ⟨b', sb, hsb, .inl ⟨k.val, _, key0, hins, at1.pc, hkey0, rfl, rfl⟩⟩, at1.safe,
        .inr (.inr (.inr (.inr ⟨hb2op', .inl ⟨hb2imm0, b', k.val, sb, dst, m_at, f_at, bargs, vs, hlen_args,
          ⟨rows, hsb, hins, rfl, at1.pc, reads, ty.1⟩,
          hres_ty, hrepr, hmf_repr.1, hmf_repr.2⟩⟩)))⟩
    rcases hbn with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind, hbA, hleaf⟩ |
      ⟨hkind, key, ps1, a3p, rr, w1p, handler, hkey, hpb, nov3, -, his, hpd⟩
    swap
    · rw [hbu, hsb] at hbk
      cases hbk
      have hk_prim : key.1 = 7#u32 ∧ handler ≠ ssa_sym.sym.NONE := by
        unfold certcheck_mach.path_check.is_prim_branch_only at his
        by_cases hp : key.1 = certcheck_mach.path_check.B_PRIM
        · rw [if_pos hp] at his
          have := Result.ok_injective his
          exact ⟨by simpa [certcheck_mach.path_check.B_PRIM] using hp, by simpa [bne] using this⟩
        · rw [if_neg hp] at his; cases Result.ok_injective his
      have ⟨ds, pop0, pa, fl0, hins_eq⟩ : ∃ ds pop0 pa fl0, ins = .Prim ds pop0 pa fl0 := by
        unfold certcheck_mach.path_check.barrier_key at hkey
        have h7 : certcheck_mach.path_check.B_PRIM = 7#u32 := by
          unfold certcheck_mach.path_check.B_PRIM; decide
        cases ins <;> simp only [Std.bind_ok] at hkey
        case Prim ds pop0 pa fl0 => exact ⟨ds, pop0, pa, fl0, rfl⟩
        all_goals
          first
          | (cases Result.ok_injective hkey)
          | (iterate 6 (try (rw [bind_eq_ok] at hkey; obtain ⟨_, _, hkey⟩ := hkey));
             have e := Option.some.inj (Result.ok_injective hkey);
             rw [← e] at hk_prim;
             simp [certcheck_mach.path_check.B_CALL_DIRECT, certcheck_mach.path_check.B_CALL_BIF,
               certcheck_mach.path_check.B_CALL_APPLY, certcheck_mach.path_check.B_SEND,
               certcheck_mach.path_check.B_CALL_FUN, certcheck_mach.path_check.B_ADD,
               certcheck_mach.path_check.B_SUB, certcheck_mach.path_check.B_MUL,
               certcheck_mach.path_check.B_MAKE_FUN,
               certcheck_mach.path_check.B_PRIM] at hk_prim;
             try (exact absurd hk_prim.1 (by decide)))
      subst hins_eq
      have hmapGet : pop0 = .MapGetElements ∧ ∃ e, fl0 = some e := by
        have hlen_pd : rr.val.length = s3.defs.val.length + 1 := by
          unfold certcheck_mach.path_check.prim_bo_row at hpd
          obtain ⟨i2, hi2, hpd⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpd
          cases hlr2 : (rr.deref.len != i2)
          case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr2 hpd) (fun h => by have := Result.ok_injective h; cases this)
          have hrv : rr.val.length = i2.val := by
            have : rr.deref.len = i2 := by simpa [bne] using hlr2
            simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
          have hi2v : i2.val = s3.defs.val.length + 1 := by
            have := UScalar.add_equiv s3.defs.deref.len 1#usize
            rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
          omega
        have ⟨h0, hhh, h0_ne⟩ : ∃ h0, certcheck_mach.path_check.exit_block s3.exit = ok h0 ∧ h0 ≠ ssa_sym.sym.NONE := by
          unfold certcheck_mach.path_check.src_row at hrow
          obtain ⟨blk0, hb0, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
          obtain ⟨hlt_b0, hb0_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0
          have hblk0 : blk0 = sb := by
            have hlt_b0' : b' < X.f.blocks.val.length := by rw [← hbu]; exact hlt_b0
            rw [List.getElem?_eq_getElem hlt_b0'] at hsb
            exact hb0_eq.trans (by simp [hbu, Option.some.inj hsb])
          subst hblk0
          obtain ⟨ins0, hi0, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
          obtain ⟨hlt_i0, hi0_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi0
          have hins0 : ins0 = .Prim ds pop0 pa fl0 := by
            rw [List.getElem?_eq_getElem hlt_i0] at hins; exact hi0_eq.trans (Option.some.inj hins)
          subst hins0
          rw [huses, Std.bind_ok] at hrow
          dsimp only at hrow
          rw [hsy, Std.bind_ok] at hrow
          change (if a1.overflow = true then _ else _) = _ at hrow
          cases hov1 : a1.overflow
          · rw [hov1] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
            obtain ⟨b1, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
            cases hb1 : b1
            · rw [hb1] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
              obtain ⟨b2, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
              cases hb2 : b2
              · rw [hb2] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
                rw [hsym, Std.bind_ok] at hrow
                change (if a2.overflow = true then _ else _) = _ at hrow
                cases hov2 : a2.overflow
                · rw [hov2] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
                  obtain ⟨k1, hk1, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                  have hk1_eq : k1 = s3.kind := by
                    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩ | ⟨hse, -, hke | hke⟩
                    · exact h'
                    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
                    · exact hke.trans hse.symm
                    · exfalso
                      rw [hke] at hrow; dsimp only at hrow
                      split at hrow
                      · cases Result.ok_injective hrow
                      · obtain ⟨b3, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                        split at hrow
                        · obtain ⟨b4, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                          split at hrow
                          · split at hrow
                            · cases Result.ok_injective hrow
                            · obtain ⟨i2, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                              split at hrow
                              · cases Result.ok_injective hrow
                              · obtain ⟨i3, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                                split at hrow
                                · cases Result.ok_injective hrow
                                · obtain ⟨⟨_, _⟩, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                                  obtain ⟨⟨_, _⟩, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                                  obtain ⟨_, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                                  obtain ⟨⟨_, _⟩, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                                  have heq_p := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hrow)).2).2).1
                                  have hpe := congrArg (·.next_pair) heq_p.symm
                                  dsimp only at hpe
                                  rw [hpe] at hq; omega
                          · cases Result.ok_injective hrow
                        · obtain ⟨⟨vi, i1⟩, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                          change (if i1 = ssa_sym.sym.NONE then _ else _) = _ at hrow
                          split at hrow
                          · cases Result.ok_injective hrow
                          · obtain ⟨_, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                            obtain ⟨⟨_, _⟩, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                            have heq_p := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hrow)).2).2).1
                            have hpe := congrArg (·.next_pair) heq_p.symm
                            dsimp only at hpe
                            rw [hpe] at hq; omega
                  rw [hk1_eq] at hrow
                  rcases hkind with hk1e | hk1e <;> (rw [hk1e] at hrow; dsimp only at hrow) <;>
                  · obtain ⟨b3, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                    cases hb3 : b3
                    · rw [hb3] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow; cases Result.ok_injective hrow
                    · rw [hb3] at hrow; simp only [↓reduceIte] at hrow
                      obtain ⟨h0, hh0, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                      obtain ⟨bt, -, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                      cases hbt : bt
                      · rw [hbt] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
                        simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at hrow
                        change (if a3p.overflow = true then _ else _) = _ at hrow
                        cases hov3 : a3p.overflow
                        · rw [hov3] at hrow; simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hrow
                          obtain ⟨b4, hb4, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
                          cases hb4t : b4
                          · rw [hb4t] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
                            cases hlr : (s3.defs.len != rr.len)
                            · have hlen0 : rr.val.length = s3.defs.val.length := by
                                have : s3.defs.len = rr.len := by simpa [bne] using hlr
                                simpa [alloc.vec.Vec.len] using (congrArg (·.val) this).symm
                              omega
                            · exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr hrow) (fun h => by have := Result.ok_injective h; cases this)
                          · rw [hb4t] at hb4
                            unfold certcheck_mach.path_check.is_prim_branch_only at hb4
                            rw [if_pos (by simpa [certcheck_mach.path_check.B_PRIM] using hk_prim.1)] at hb4
                            exact ⟨h0, hh0, by simpa [bne] using Result.ok_injective hb4⟩
                        · rw [hov3] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
                      · rw [hbt] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
                · rw [hov2] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
              · rw [hb2] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
            · rw [hb1] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
          · rw [hov1] at hrow; exact absurd (Result.ok_injective hrow) (by simp)
        unfold certcheck_mach.path_check.exit_block at hhh
        cases fl0 with
        | none =>
          exfalso
          have hb_ok : certcheck_mach.path_check.prim_defs_ok ds.deref pop0 pa.deref false = ok true := by
            unfold certcheck_mach.path_check.barrier_key at hkey
            dsimp only at hkey
            obtain ⟨b, hb, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
            cases b
            · exact absurd (Result.ok_injective hkey) (by simp)
            · exact hb
          have hno : s3.exit = none := prim_none_exit_none hsym hb_ok hkind
          rw [hno] at hhh
          exact h0_ne (Result.ok_injective hhh).symm
        | some e =>
          have hpop : pop0 = .MapGetElements := by
            unfold certcheck_mach.path_check.barrier_key at hkey
            dsimp only at hkey
            obtain ⟨b, hb_ok, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
            cases hb : b
            · rw [hb] at hkey; exact absurd (Result.ok_injective hkey) (by simp)
            · rw [hb] at hb_ok
              exact (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb_ok).1 rfl
          exact ⟨hpop, e, rfl⟩
      obtain ⟨rfl, e, rfl⟩ := hmapGet
      have hlen : rr.val.length = s3.defs.val.length + 1 := by
        unfold certcheck_mach.path_check.prim_bo_row at hpd
        obtain ⟨i2, hi2, hpd⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpd
        cases hlr : (rr.deref.len != i2)
        case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr hpd) (fun h => by have := Result.ok_injective h; cases this)
        have hrv : rr.val.length = i2.val := by
          have : rr.deref.len = i2 := by simpa [bne] using hlr
          simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
        have hi2v : i2.val = s3.defs.val.length + 1 := by
          have := UScalar.add_equiv s3.defs.deref.len 1#usize
          rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
        omega
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hop5 : op = key.1 := hbop
      have hna := key_arith hkey (hop5 ▸ na)
      have Fe : Fr a3p a := BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hpd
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
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey, hna (hop5 ▸ nm), rfl⟩⟩, at1.safe,
        .inl ⟨b', k.val, sb, .Prim ds .MapGetElements pa (some e), key,
          ⟨rows, hsb, hins, at1.pc, hkey, (fun _ _ _ _ _ e' => by cases e'), S.raw, S.uniq,
            fun _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h),
            fun ds' pop' us' fl' heq hmap => by
              cases heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
            fun _ _ _ _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h)⟩,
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
            obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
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
    have hna := key_arith hkey (hop5 ▸ na) (hop5 ▸ nm)
    have hnfs := pair_notFunArity hpb hkey hbz nf
    obtain rfl : a = a3 := hbA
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
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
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
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hr
      have hjd : j < (s3.defs.val.map (·.1)).length := by
        rw [List.length_map, hlen]
        exact hj
      have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd
        (hleaf j _ r (List.getElem?_eq_getElem hjd) (by rw [List.getElem?_eq_getElem hj, ej]))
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
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hr
      have hjd : j < (s3.defs.val.map (·.1)).length := by
        rw [List.length_map, hlen]
        exact hj
      have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd
        (hleaf j _ r (List.getElem?_eq_getElem hjd) (by rw [List.getElem?_eq_getElem hj, ej]))
      obtain ⟨vals, arf, res0, _, hvals, l1, hfin, hb1⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
      obtain ⟨st1, hfin, cs, rfl⟩ := hfin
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
            obtain ⟨_, _, _, w1, ar3', st0', stM', env', rd', ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al',
              -, -, hpr, -, hsm', -, -, hasp, hw⟩ := ht'
            obtain ⟨pre4s, ovf4s, -, ⟨_, hps⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
            have no4s : ar4s.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
              (walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
            have no4 : ar4.overflow = false := by
              cases e : ar4.overflow
              · rfl
              · have := ovf4s e; rw [this] at no4s; cases no4s
            have rv4 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4 :=
              BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := ps0) (by rw [hps]; rfl) hpr no4
            exact BeamcProofs.CertCheck.ResVal.resVal_run R gcG (WalkRun.iter hw hi) (.inr fun _ h => by cases h)
              (rv4.mono pre4s)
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
    refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey, hna, hnfs⟩⟩, at1.safe,
      .inl ⟨b', k.val, sb, ins, key, ⟨rows, hsb, hins, at1.pc, hkey,
          fun _ _ _ _ _ e => hand (hins.trans (congrArg some e)), S.raw, S.uniq,
          fun nb nd => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right (by
            rintro (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩)
            · exact nb _ _ _ _ _ e
            · exact nd _ _ _ _ e),
          fun ds' pop' us' fl' heq hmap => by
            subst heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
          fun _ _ _ _ heq => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
            (by rw [heq]; rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h)⟩, hbop, hbimm, klen, fun _ _ _ _ _ e => ?_,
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
            obtain ⟨tne, -, -, -⟩ := prim_handler_ok S.struct small hsb hins
            have hexit : s3.exit = some e' := by
              rcases BeamcProofs.SsaSym.Ext.wrap_ext_map_get_some hsym with ⟨-, -, -, v, -, rfl⟩ | hext
              · rfl
              · have hnotSup : s3.kind ≠ .Unsupported := by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)
                have hother : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena},
                    (do let r ← ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported; ok (r, a0)) ≠ ok (s3, a2) := by
                  intro a0 ho
                  simp only [ssa_sym.ssa.other, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ho
                  exact hnotSup (congrArg (·.kind) ho.1.symm)
                have hbase : ssa_sym.ssa.instr_sym a1 X.f (.Prim ds' .MapGetElements pa' (some e')) argsv.deref ≠ ok (s3, a2) := by
                  intro h'
                  unfold ssa_sym.ssa.instr_sym at h'
                  dsimp only at h'
                  split at h'
                  · exact hother h'
                  · split at h'
                    · exact hother h'
                    · obtain ⟨vi, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                      obtain ⟨dt, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                      obtain ⟨b1, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                      split at h'
                      · obtain ⟨b2, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                        split at h'
                        · exact hother h'
                        · obtain ⟨b3, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                          split at h' <;> exact hother h'
                      · obtain ⟨b3, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                        split at h' <;> exact hother h'
                unfold ssa_sym.ssa.instr_sym_ext at hext
                dsimp only at hext
                split at hext
                · split at hext <;> exact absurd hext hbase
                · exact absurd hext hbase
            have hlen1 := src_row_mapGet_some_len_bv hrow (by rw [hbu]; exact hsb) hins huses hsy hsym hkind hkey hpb hexit tne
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
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · -- a `TailCallBif`
      obtain ⟨uses, ops, a2, kop, kimm, rr, hsy, hpb, hkimm, hkop⟩ := term_bif_syms hst hsb hterm
      have dom := term_scoped_bif S.pterm reach' h2.hsb hterm
      obtain ⟨vs, reads⟩ := tailBif_reads rows h2.hsb at1.md pcT hterm ns
      have Fz : Fr z.1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1
      cases hb1
      have hkop' : op = certcheck_mach.path_check.B_CALL_BIF ∨ op = certcheck_mach.path_check.B_TAIL_APPLY := by
        rcases hkop with rfl | rfl
        · exact .inl hbop
        · exact .inr hbop
      obtain ⟨_, _, _, res', r', hp', hr', -⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
      have e' : res' = res := by
        obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hp'
        rw [hbz] at hb1
        cases hb1
        exact e
      have hr1 : res.val = [r'] := by rw [← e']; exact hr'
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inr ⟨pcT, hleft⟩⟩, at1.safe,
        .inr (.inl ⟨hkop', m, fn, vs, false, by simpa using hbimm.trans hkimm, .tail rfl rows h2.hsb hterm pcT reads,
          (fun h => by cases h),
          fun sf tr ct no2 bar hbT r hr u hu => absurd hu (own hpb Fz hr1 sf tr ct no2 bar hbT r hr u),
          fin hpb (Fr.refl _) fF Fz (by rw [hidx]; exact dom)
            (fun u hu => S.raw.term sb (List.mem_of_getElem? h2.hsb) u (by rw [hterm]; exact hu))
            (SameArgs.tailBif_types wf h2.hsb hterm) reads,
          fun _ => ⟨b', sb, _, rows, h2.hsb, hterm, pcT, reads⟩⟩)⟩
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
        .inr (.inr (.inl ⟨hbop, by simpa [alloc.vec.Vec.new] using hbimm, own hpb Fz (by rw [← e']; exact hr'),
          b', sb, m, fn, bargs, vm, vf, vs,
          ⟨rows, h2.hsb, hterm, pcT, rm, rf, reads⟩,
          fin hpb (Fr.refl _) fF Fz (by rw [hidx]; exact dom)
            (fun u hu => S.raw.term sb (List.mem_of_getElem? h2.hsb) u (by
              have hu : u ∈ us.val := hu
              rw [hterm]
              rw [hus] at hu
              exact hu))
            (by show AllTy X.f us.val .Term; rw [hus]; exact SameArgs.tailApply_types wf h2.hsb hterm) ?_⟩))⟩
      show (us.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = _
      rw [hus]
      simp [List.mapM_cons, rm, rf, reads]
    · -- a `TailCallFun`
      obtain ⟨-, uses, ops, a2, ts', us, rr, r', hsy, -, hus, hpb, hr', -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb hterm
      have hus : us.val = fn :: bargs.val := by
        rw [fun_operands_val hus, BeamcProofs.Ssa.deref_val]
      have dom := term_scoped_fun S.pterm reach' h2.hsb hterm hus
      obtain ⟨vf, vs, rf, reads⟩ := tailFun_reads rows h2.hsb at1.md pcT hterm ns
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
        .inr (.inr (.inr (.inl ⟨hbop, by simpa [alloc.vec.Vec.new] using hbimm, own hpb Fz (by rw [← e']; exact hr'),
          b', sb, fn, bargs, vf, vs,
          ⟨rows, h2.hsb, hterm, pcT, rf, reads⟩,
          fin hpb (Fr.refl _) fF Fz (by rw [hidx]; exact dom)
            (fun u hu => S.raw.term sb (List.mem_of_getElem? h2.hsb) u (by
              have hu : u ∈ us.val := hu
              rw [hterm]
              rw [hus] at hu
              exact hu))
            (by show AllTy X.f us.val .Term; rw [hus]; exact tailFun_types wf h2.hsb hterm) ?_⟩)))⟩
      show (us.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = _
      rw [hus]
      simp [List.mapM_cons, rf, reads]
  · -- a `CallBif` that the path says raised
    obtain ⟨z', t', a', hstep, hl, -⟩ := id hrais
    obtain ⟨psr, st1', -, hrow, frn, frv⟩ := raisedAt_step hstep hl
    obtain ⟨t2, a2', ar2', ps2', w2', ins, uses, argsv, a1, -, hrow2, hins, huses, hsy, -, -, htk,
      hnil⟩ := raisedAt_exc h2 hrais
    rcases htk with ⟨hedge, a2, s3, hsym, nov2, tk⟩ |
      ⟨dst0, m0, f0, bargs0, exc0, b20, hins0, hb20, hb2op0, hexc0, hne0, hhat0, hcb0⟩
    swap
    · rw [hbz] at hb20; cases hb20
      obtain ⟨hb2imm1, hlen_b, ar1m, ar2m, ar3m, w1m, s3m, ar4m, hm_imm, hf_imm, hloop, hsym', hfr4_a⟩ :
          imm.val = [1#u64] ∧
          args.val.length = bargs0.val.length + 2 ∧
          ∃ ar1m ar2m ar3m w1m s3m ar4m,
            (∃ i4 m_want, ssa_sym.sym.Arena.imm a1 i4 = ok (m_want, ar1m)) ∧
            (∃ i5 f_want, ssa_sym.sym.Arena.imm ar1m i5 = ok (f_want, ar2m)) ∧
            certcheck_mach.path_check.call_bif_apply_row_loop ar2m X.f z.2.1.env z.2.1.readable z.2.1.lits
              z.2.1.lit_at z.2.1.lits_ep z.2.1.bars z.2.1.next_bar z.2.1.next_pair z.2.1.next_dec
              z.2.1.step z.2.1.epoch z.2.1.bifs z.2.1.mem z.2.1.heap z.2.1.heap0 z.2.1.room z.2.1.bar_res
              z.2.1.decided z.2.1.term_res z.2.1.gc_epochs z.2.1.stack_lo z.2.1.stack_hi z.2.1.alive
              z.2.1.moved z.2.1.past z.2.1.seed z.2.1.lit_tuples z.2.1.src_projs z.2.1.src_proj_words
              bargs0.deref z.2.2.1 st.epoch true 0#usize = ok (ar3m, w1m, true) ∧
            certcheck_mach.path_check.instr_sym ar3m X.f ins argsv.deref = ok (s3m, ar4m) ∧
            Fr ar4m ar2' := by
        unfold certcheck_mach.path_check.call_bif_apply_row at hcb0
        by_cases hnp : z.2.1.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
        · rw [if_pos hnp] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hnp] at hcb0
        by_cases hnb : z.2.1.next_bar ≥ z.2.1.bars.len
        · rw [if_pos hnb] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hnb] at hcb0
        obtain ⟨⟨ts0, ss0⟩, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨b0', hb0', hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨lt_b0, hb0'_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0'
        have hb0'_eq : b0' = { step, op, imm, args, results := res, epoch := st.epoch } := by
          have := hbz; rw [List.getElem?_eq_getElem lt_b0] at this
          rw [hb0'_get]; exact Option.some.inj this
        subst hb0'_eq
        obtain ⟨imm_ok, himm0, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        by_cases hts0 : ts0 != step
        · rw [if_pos hts0] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hts0] at hcb0
        by_cases hss0 : ss0 != z.2.1.step
        · rw [if_pos hss0] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hss0] at hcb0
        by_cases hop0 : op != certcheck_mach.path_check.B_CALL_APPLY
        · rw [if_pos hop0] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hop0] at hcb0
        cases imm_ok
        · exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        have himm_val : imm.val = [1#u64] := by
          have hne' : (t2 != ssa_sym.sym.NONE) = true := by simpa [bne] using hne0
          rw [if_pos hne'] at himm0
          by_cases hlen1 : alloc.vec.Vec.len imm = 1#usize
          · rw [if_pos hlen1] at himm0
            obtain ⟨v0, hv0, himm0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp himm0
            have hv1 : v0 = 1#u64 := by simpa using Result.ok_injective himm0
            obtain ⟨_, hv0_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hv0
            have hlen1' : imm.val.length = 1 := by
              have := congrArg UScalar.val hlen1; simpa [alloc.vec.Vec.len] using this
            cases hlist : imm.val with
            | nil => simp [hlist] at hlen1'
            | cons hd tl =>
              cases tl with
              | cons _ _ => simp [hlist] at hlen1'
              | nil =>
                simp [hlist] at hv0_get
                have : hd = 1#u64 := hv0_get.symm.trans hv1
                simp [this]
          · rw [if_neg hlen1] at himm0
            cases Result.ok_injective himm0
        obtain ⟨i3, hi3, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        by_cases hlen_ne : alloc.vec.Vec.len args != i3
        · rw [if_pos hlen_ne] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hlen_ne] at hcb0
        have hlen_b' : args.val.length = bargs0.val.length + 2 := by
          have h1 : args.val.length = i3.val := by
            simpa [bne, alloc.vec.Vec.len] using hlen_ne
          have h2 : i3.val = bargs0.val.length + 2 := by
            have := UScalar.add_equiv (Slice.len bargs0.deref) 2#usize
            rw [hi3] at this; simp at this; simpa [BeamcProofs.Ssa.deref_val] using this.2.1
          exact h1.trans h2
        obtain ⟨i4, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨⟨m_want, ar1m⟩, hm_imm, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨i5, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨⟨f_want, ar2m⟩, hf_imm, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        change (if ar2m.overflow = true then _ else _) = _ at hcb0
        by_cases hov2m : ar2m.overflow = true
        · rw [if_pos hov2m] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov2m] at hcb0
        obtain ⟨m_got, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨f_got, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        by_cases hmne : m_got != m_want
        · rw [if_pos hmne] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hmne] at hcb0
        by_cases hfne : f_got != f_want
        · rw [if_pos hfne] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hfne] at hcb0
        obtain ⟨⟨ar3m, w1m, ok1m⟩, hloop, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        dsimp only at hcb0
        cases ok1m
        · exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        obtain ⟨b1m, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨resm, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨i6m, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨i7m, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        obtain ⟨⟨s3m, ar4m⟩, hsym', hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        change (if ar4m.overflow = true then _ else _) = _ at hcb0
        by_cases hov4m : ar4m.overflow = true
        · rw [if_pos hov4m] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov4m] at hcb0
        by_cases hlen4m : alloc.vec.Vec.len s3m.defs != alloc.vec.Vec.len resm
        · rw [if_pos hlen4m] at hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hlen4m] at hcb0
        obtain ⟨bnm, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        cases bnm
        · exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        have hne_t2 : (t2 != ssa_sym.sym.NONE) = true := by simpa [bne] using hne0
        rw [if_pos hne_t2] at hcb0
        obtain ⟨⟨exm, ar5m, ps1m, w2m⟩, hexdm, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
        change (if exm = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb0
        have hfr4m : Fr ar4m ar2' := by
          by_cases hexm : exm = certcheck_mach.path_check.EXC_RAISED
          · rw [if_pos hexm] at hcb0
            obtain ⟨_, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
            have ha5 : ar5m = ar2' := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hcb0)).2).1
            exact ha5 ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hexdm
          rw [if_neg hexm] at hcb0
          by_cases hex1m : exm != opt_verify.VALID
          · rw [if_pos hex1m] at hcb0
            exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
          rw [if_neg hex1m] at hcb0
          obtain ⟨_, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
          obtain ⟨_, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
          obtain ⟨_, -, hcb0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0
          exact absurd (Result.ok_injective hcb0) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        exact ⟨himm_val, hlen_b', ar1m, ar2m, ar3m, w1m, s3m, ar4m, ⟨i4, m_want, hm_imm⟩, ⟨i5, f_want, hf_imm⟩, hloop, hsym', hfr4m⟩
      obtain ⟨_, _, hm_imm⟩ := hm_imm
      obtain ⟨_, _, hf_imm⟩ := hf_imm
      have hlen_d : args.val.length = bargs0.deref.val.length + 2 := by
        rw [BeamcProofs.Ssa.deref_val]; exact hlen_b
      obtain ⟨-, fr_loop, runs_l⟩ := call_bif_apply_row_loop_runs hbz hlen_d hloop
      have rows := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
      have ty := SameArgs.callBif_types wf h2.hsb (hins0 ▸ hins)
      obtain ⟨vs_c, reads_c⟩ := callBif_reads rows h2.hsb at1.md at1.pc (hins0 ▸ hins)
        (fun t ht => by subst ht; exact (handler_ok S.struct small h2.hsb (hins0 ▸ hins)).2) (safeFrom_now at1.safe)
      have hlen_vs_c : vs_c.length = bargs0.val.length := (SameArgs.reads_at reads_c).1
      have dom_c := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach h2.hsb hins huses
      have fF_c : EndFacts X.f X.linked ar2' := by
        have hne_c : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
          intro he; have := h2.blk; rw [he] at this; simp at this
        have rfl_ar : z'.1 = ar2' := by
          rw [hrow] at hrow2
          have er := Result.ok_injective hrow2
          simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
          exact er.2.1
        have ht_eq : t' = t2 := by
          rw [hrow] at hrow2
          have er := Result.ok_injective hrow2
          simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
          exact er.1.1
        obtain ⟨tne, tb, htb, hpar⟩ : (t' : Std.U32) ≠ ssa_sym.sym.NONE ∧
            ∃ tb, X.f.blocks.val[t'.val]? = some tb ∧ tb.params.val = [] := by
          cases exc0 with
          | none =>
            unfold certcheck_mach.path_check.exit_block at hexc0
            exact absurd (Result.ok_injective hexc0) hne0.symm
          | some tx =>
            unfold certcheck_mach.path_check.exit_block at hexc0
            have htx : t' = tx := ht_eq.trans (Result.ok_injective hexc0).symm
            rw [htx]
            have hins_cb : sb.instrs.val[z.2.2.2.1.val]? = some (.CallBif dst0 m0 f0 bargs0 (some tx)) :=
              hins.trans (congrArg some hins0)
            exact handler_ok S.struct small h2.hsb hins_cb
        have ha_eq : a' = a2' := by
          rw [hrow] at hrow2
          have er := Result.ok_injective hrow2
          simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
          exact er.1.2
        obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne_c
        obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, -⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
        · rw [bind_params_nil htb hpar (ha_eq.symm ▸ hnil)] at hbd
          have hL : z'.2.1 = psL := by
            have := Result.ok_injective hbd
            simpa using this
          rw [← hL] at hs1
          exact rfl_ar ▸ endFacts_sync hA hs (b0 := cutBlock X c) (.inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
        · obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk', hbad', -⟩ := src_walk_of_accepted hA
          obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
          have nb' : ∀ e, fo ≠ .Bad e := by
            intro e he; have := hbad' e he; subst this; exact src_walk_nv hwalk' he
          obtain ⟨biE, gE, chE', last'⟩ := src_walk_trace hwalk' nb' hne_c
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
          exact rfl_ar ▸ harE ▸ end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk'
      have hrepr_c : ArgsRepr (heapView X.arch X.prog σt)
          ((List.range bargs0.val.length).map fun j => argWord (2 + j)) vs_c := by
        have hfr3_a : Fr ar3m ar2' := (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym').trans hfr4_a
        have key2 := pairW_runs (a2 := ar2m) (a := ar2') (off := 2) (us := bargs0.val)
          (fr_loop.trans hfr3_a)
          (fun j hj => by
            rw [BeamcProofs.Ssa.deref_val] at runs_l
            exact (runs_l j (Nat.zero_le j) hj).mono hfr3_a)
          fF_c
          ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_imm).trans
              (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm)))
          (fun u hu => dom_c u (by
            have : u ∈ BeamcProofs.SsaSym.Ext.symOperands ins := by rw [hins0]; exact hu
            exact this)) ty.2 reads_c
        refine argsRepr_of_words hlen_vs_c.symm
          (fun u hu => S.raw.row sb (List.mem_of_getElem? h2.hsb) (.CallBif dst0 m0 f0 bargs0 exc0)
            (List.mem_of_getElem? (hins0 ▸ hins)) (by intros; nofun) u hu)
          (fun j u v hu hv => key2 j u v hu hv)
      obtain ⟨key0, hkey0⟩ : ∃ key, certcheck_mach.path_check.barrier_key
          (.CallBif dst0 m0 f0 bargs0 exc0) = ok (some key) := by
        unfold certcheck_mach.path_check.barrier_key
        simp only [hexc0, Std.bind_ok, bne_self_eq_false]
        obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m0 f0 (t2 != ssa_sym.sym.NONE) = ok v := by
          unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
          have hmax : 2 < Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
          have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
            simp only [alloc.vec.Vec.new, List.length_nil]
            exact Nat.lt_trans (by decide : 0 < 2) hmax
          obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m0) hlen0)
          have hlen1 : v1.val.length < Usize.max := by
            rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
            exact Nat.lt_trans (by decide : 1 < 2) hmax
          obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 f0) hlen1)
          have hlen2 : v2.val.length < Usize.max := by
            rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
              List.length_cons, List.length_nil]
            exact hmax
          obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
          exact ⟨v3, by
            have hne' : (t2 != ssa_sym.sym.NONE) = true := by simpa [bne] using hne0
            simp only [lift, hne', ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
        rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs0, Std.bind_ok]
        exact ⟨_, rfl⟩
      subst hins0
      have ⟨xt0, hxt0⟩ : ∃ xt0, exc0 = some xt0 := by
        cases exc0 with
        | none =>
          unfold certcheck_mach.path_check.exit_block at hexc0
          exact absurd (Result.ok_injective hexc0).symm hne0
        | some xt0 => exact ⟨xt0, rfl⟩
      have hmf_repr_0 :
          FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m0.val) ∧
          FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom f0.val) := by
        have hcb0' := hcb0
        have heq_imm : ∃ i4 i5 mw fw ar1 ar2 ar3 w1 s3 ar4,
            BeamcCore.CertCheck.abi.encode_atom m0 = ok i4 ∧
            BeamcCore.CertCheck.abi.encode_atom f0 = ok i5 ∧
            args.val[0]? = some mw ∧ args.val[1]? = some fw ∧
            ssa_sym.sym.Arena.imm a1 i4 = ok (mw, ar1) ∧
            ssa_sym.sym.Arena.imm ar1 i5 = ok (fw, ar2) ∧
            certcheck_mach.path_check.call_bif_apply_row_loop ar2 X.f z.2.1.env z.2.1.readable z.2.1.lits
              z.2.1.lit_at z.2.1.lits_ep z.2.1.bars z.2.1.next_bar z.2.1.next_pair z.2.1.next_dec
              z.2.1.step z.2.1.epoch z.2.1.bifs z.2.1.mem z.2.1.heap z.2.1.heap0 z.2.1.room z.2.1.bar_res
              z.2.1.decided z.2.1.term_res z.2.1.gc_epochs z.2.1.stack_lo z.2.1.stack_hi z.2.1.alive
              z.2.1.moved z.2.1.past z.2.1.seed z.2.1.lit_tuples z.2.1.src_projs z.2.1.src_proj_words
              bargs0.deref z.2.2.1 st.epoch true 0#usize = ok (ar3, w1, true) ∧
            certcheck_mach.path_check.instr_sym ar3 X.f (.CallBif dst0 m0 f0 bargs0 exc0) argsv.deref = ok (s3, ar4) ∧
            Fr ar4 ar2' := by
          unfold certcheck_mach.path_check.call_bif_apply_row at hcb0'
          by_cases hnp : z.2.1.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
          · rw [if_pos hnp] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hnp] at hcb0'
          by_cases hnb : z.2.1.next_bar ≥ z.2.1.bars.len
          · rw [if_pos hnb] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hnb] at hcb0'
          obtain ⟨⟨ts0, ss0⟩, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨b0', hb0', hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨lt_b0, hb0'_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0'
          have hb0'_eq : b0' = { step, op, imm, args, results := res, epoch := st.epoch } := by
            have := hbz; rw [List.getElem?_eq_getElem lt_b0] at this; rw [hb0'_get]; exact Option.some.inj this
          subst hb0'_eq
          obtain ⟨imm_ok, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          by_cases hts0 : ts0 != step
          · rw [if_pos hts0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hts0] at hcb0'
          by_cases hss0 : ss0 != z.2.1.step
          · rw [if_pos hss0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hss0] at hcb0'
          by_cases hop0 : op != certcheck_mach.path_check.B_CALL_APPLY
          · rw [if_pos hop0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hop0] at hcb0'
          cases imm_ok
          · cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          obtain ⟨i3, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          by_cases hlen0 : alloc.vec.Vec.len args != i3
          · rw [if_pos hlen0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hlen0] at hcb0'
          obtain ⟨i4, hi4, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨⟨mw, ar1⟩, hm, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨i5, hi5, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨⟨fw, ar2⟩, hf, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          change (if ar2.overflow = true then _ else _) = _ at hcb0'
          by_cases hov2 : ar2.overflow = true
          · rw [if_pos hov2] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hov2] at hcb0'
          obtain ⟨mg, hmg, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨fg, hfg, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          by_cases hmg0 : mg != mw
          · rw [if_pos hmg0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hmg0] at hcb0'
          by_cases hfg0 : fg != fw
          · rw [if_pos hfg0] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hfg0] at hcb0'
          obtain ⟨⟨ar3, w1, ok1⟩, hl, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          dsimp only at hcb0'
          cases ok1
          · cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨resm, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          obtain ⟨⟨s3, ar4⟩, hs3, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          change (if ar4.overflow = true then _ else _) = _ at hcb0'
          by_cases hov4 : ar4.overflow = true
          · rw [if_pos hov4] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hov4] at hcb0'
          by_cases hlen4 : alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len resm
          · rw [if_pos hlen4] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          rw [if_neg hlen4] at hcb0'
          obtain ⟨bnm, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          cases bnm
          · cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          have hne_t2 : (t2 != ssa_sym.sym.NONE) = true := by simpa [bne] using hne0
          rw [if_pos hne_t2] at hcb0'
          obtain ⟨⟨exm, ar5m, _, _⟩, hexdm, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
          change (if exm = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb0'
          have hfr4m : Fr ar4 ar2' := by
            by_cases hexm : exm = certcheck_mach.path_check.EXC_RAISED
            · rw [if_pos hexm] at hcb0'
              obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
              have ha5 : ar5m = ar2' := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hcb0')).2).1
              exact ha5 ▸ BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hexdm
            rw [if_neg hexm] at hcb0'
            by_cases hex1m : exm != opt_verify.VALID
            · rw [if_pos hex1m] at hcb0'; cases (Prod.mk.inj (Result.ok_injective hcb0')).1
            rw [if_neg hex1m] at hcb0'
            obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
            obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
            obtain ⟨_, -, hcb0'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb0'
            cases (Prod.mk.inj (Result.ok_injective hcb0')).1
          obtain ⟨lt0, eq0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmg
          obtain ⟨lt1, eq1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hfg
          have hmw : mg = mw := UScalar.eq_of_val_eq (by simpa [bne] using hmg0)
          have hfw : fg = fw := UScalar.eq_of_val_eq (by simpa [bne] using hfg0)
          refine ⟨i4, i5, mw, fw, ar1, ar2, ar3, w1, s3, ar4, hi4, hi5,
            by rw [List.getElem?_eq_getElem (by simpa using lt0)]; exact congrArg some (eq0.symm.trans hmw),
            by rw [List.getElem?_eq_getElem (by simpa using lt1)]; exact congrArg some (eq1.symm.trans hfw),
            hm, hf, hl, hs3, hfr4m⟩
        obtain ⟨i4, i5, mw, fw, ar1, ar2, ar3, w1, s3, ar4, hi4, hi5, harg0, harg1, hm, hf, hl, hs3, hfr4m⟩ := heq_imm
        have enc_val : ∀ {id : U32} {t : U64}, BeamcCore.CertCheck.abi.encode_atom id = ok t →
            t.val = id.val * 64 + 11 := by
          intro id t h
          have br : BeamcCore.CertCheck.abi.encode_atom id = beamc_core.abi.encode_atom id := by
            simp only [BeamcCore.CertCheck.abi.encode_atom, beamc_core.abi.encode_atom,
              BeamcCore.CertCheck.abi.IMMED2_SHIFT, beamc_core.abi.IMMED2_SHIFT,
              BeamcCore.CertCheck.abi.TAG_ATOM, beamc_core.abi.TAG_ATOM]
          obtain ⟨t', e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec id
          rw [br, e] at h; rw [← Result.ok_injective h]; exact hv
        have hm_id := enc_val hi4
        have hf_id := enc_val hi5
        have hlt0 : 0 < args.val.length := (List.getElem?_eq_some_iff.mp harg0).1
        have hlt1 : 1 < args.val.length := (List.getElem?_eq_some_iff.mp harg1).1
        have bd : (absArena ar2').length < BeamcProofs.SsaSym.NONE := by
          simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]; have := fF_c.2.1; omega
        have nova : ar2'.overflow = false := fF_c.1.2.2.1
        have F2_a : Fr ar2 ar2' := (call_bif_apply_row_loop_runs hbz hlen_d hl).2.1.trans
          ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hs3).trans hfr4m)
        have F1_a : Fr ar1 ar2' := (BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf).trans F2_a
        have Fz_a : Fr _ ar2' := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
          ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm).trans F1_a)
        have har1_a : ar1.nodes.val <+: ar2'.nodes.val := ext_prefix (F1_a.2 nova bd)
        have har2_a : ar2.nodes.val <+: ar2'.nodes.val := ext_prefix (F2_a.2 nova bd)
        have hn_mw_a : ar2'.nodes.val[mw.val]? = some (.Imm i4) := by
          unfold ssa_sym.sym.Arena.imm at hm
          exact (BeamcProofs.CertCheck.AddSound.intern_node hm har1_a
            (by cases h : ar1.overflow with
                | false => rfl
                | true => exact absurd (F1_a.1 h) (by simp [nova]))).1
        have hn_fw_a : ar2'.nodes.val[fw.val]? = some (.Imm i5) := by
          unfold ssa_sym.sym.Arena.imm at hf
          exact (BeamcProofs.CertCheck.AddSound.intern_node hf har2_a
            (by cases h : ar2.overflow with
                | false => rfl
                | true => exact absurd (F2_a.1 h) (by simp [nova]))).1
        have hm_bv : argWord 0 = BitVec.ofNat 64 (encodeAtom m0.val).toNat := by
          rw [pair_imm Fz_a fF_c hlt0 harg0 hn_mw_a]
          apply BitVec.eq_of_toNat_eq
          have hm32 : m0.val < 2 ^ 32 := m0.hmax
          change i4.val = (UInt64.ofNat (m0.val * 64 + 11)).toNat % 2 ^ 64
          rw [hm_id]; simp [UInt64.toNat_ofNat]; omega
        have hf_bv : argWord 1 = BitVec.ofNat 64 (encodeAtom f0.val).toNat := by
          rw [pair_imm Fz_a fF_c hlt1 harg1 hn_fw_a]
          apply BitVec.eq_of_toNat_eq
          have hf32 : f0.val < 2 ^ 32 := f0.hmax
          change i5.val = (UInt64.ofNat (f0.val * 64 + 11)).toNat % 2 ^ 64
          rw [hf_id]; simp [UInt64.toNat_ofNat]; omega
        exact ⟨hm_bv ▸ BeamcProofs.Sim.fullRepr_atom m0.hmax,
          hf_bv ▸ BeamcProofs.Sim.fullRepr_atom f0.hmax⟩
      have het_0 : ∃ xh, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base xt0 = some xh := by
        obtain ⟨i1, hi1_v, hi1_h⟩ := hhat0
        have he_val : t2.val = xt0.val := by
          rw [hxt0] at hexc0
          unfold certcheck_mach.path_check.exit_block at hexc0
          have := Result.ok_injective hexc0
          rw [← this]
        have hsome := BeamcProofs.SsaSym.Ext.handlerAt_some (hi1_v.trans he_val) hi1_h
        cases hh : BeamcProofs.Opt.Extracted.CoreToFullSsa.handlerAt X.f xt0 with
        | none => simp [hh] at hsome
        | some kind =>
          exact ⟨⟨blockPc X.f X.base xt0.val, kind⟩, by
            simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget, hh]⟩
      exact ⟨σ1, tr1, st1, er1, pk, at1.md,
        ⟨b', sb, h2.hsb, .inl ⟨z.2.2.2.1.val, _, key0, hins, at1.pc, hkey0, rfl, rfl⟩⟩,
        at1.safe, .inr (.inr (.inr (.inr ⟨hb2op0, .inr ⟨hb2imm1, b', z.2.2.2.1.val, sb, dst0, m0, f0, bargs0, xt0, vs_c,
          hlen_b, ⟨rows, h2.hsb, hxt0 ▸ hins, het_0, at1.pc, reads_c, ty.1⟩, hrepr_c, hmf_repr_0.1, hmf_repr_0.2⟩⟩)))⟩
    rw [hrow] at hrow2
    have er := Result.ok_injective hrow2
    simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
    rcases tk with ⟨hkind, hexit, key, rr, a3, ps3, w3, ps4, hkey, hpb, nov3, hlen_tk, hnm, hex, -⟩ |
        ⟨hkind, hexit, key, rr, a3, ps3, w3, hkey, hpb, nov3, his, hpd⟩
    swap
    · obtain ⟨ds0, pa0, t0, hins0⟩ : ∃ ds0 pa0 t0, ins = .Prim ds0 .MapGetElements pa0 (some t0) := by
        rcases raised_call_exc hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais with
          ⟨d0, m0, fn0, xs0, t0, hcb⟩ | ⟨ds0, fn0, xs0, t0, hcd, -⟩ | ⟨ds0, pa0, t0, hpr⟩
        · exfalso
          have e := Option.some.inj (hins.symm.trans hcb)
          subst e
          unfold certcheck_mach.path_check.barrier_key at hkey
          iterate 6 (try (rw [bind_eq_ok] at hkey; obtain ⟨_, _, hkey⟩ := hkey))
          have hk := Option.some.inj (Result.ok_injective hkey)
          unfold certcheck_mach.path_check.is_prim_branch_only at his
          rw [← hk] at his
          simp [certcheck_mach.path_check.B_CALL_BIF, certcheck_mach.path_check.B_PRIM] at his
        · exfalso
          have e := Option.some.inj (hins.symm.trans hcd)
          subst e
          unfold certcheck_mach.path_check.barrier_key at hkey
          iterate 6 (try (rw [bind_eq_ok] at hkey; obtain ⟨_, _, hkey⟩ := hkey))
          have hk := Option.some.inj (Result.ok_injective hkey)
          unfold certcheck_mach.path_check.is_prim_branch_only at his
          rw [← hk] at his
          simp [certcheck_mach.path_check.B_CALL_DIRECT, certcheck_mach.path_check.B_PRIM] at his
        · exact ⟨ds0, pa0, t0, Option.some.inj (hins.symm.trans hpr)⟩
      subst hins0
      have ht0 : t0 = t' := by
        rcases BeamcProofs.SsaSym.Ext.wrap_ext_map_get_some hsym with ⟨-, -, -, ⟨_, -, hse⟩⟩ | hext
        · rw [hse] at hexit; exact Option.some.inj hexit
        · exfalso
          have hnotSup : s3.kind ≠ .Unsupported := by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)
          have hother : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena},
              (do let r ← ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported; ok (r, a0)) ≠ ok (s3, a2) := by
            intro a0 ho
            simp only [ssa_sym.ssa.other, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ho
            exact hnotSup (congrArg (·.kind) ho.1.symm)
          have hbase : ssa_sym.ssa.instr_sym a1 X.f (.Prim ds0 .MapGetElements pa0 (some t0)) argsv.deref ≠ ok (s3, a2) := by
            intro h'
            unfold ssa_sym.ssa.instr_sym at h'
            dsimp only at h'
            split at h'
            · exact hother h'
            · split at h'
              · exact hother h'
              · obtain ⟨vi, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                obtain ⟨dt, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                obtain ⟨b1, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                split at h'
                · obtain ⟨b2, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                  split at h'
                  · exact hother h'
                  · obtain ⟨b3, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                    split at h' <;> exact hother h'
                · obtain ⟨b3, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
                  split at h' <;> exact hother h'
          unfold ssa_sym.ssa.instr_sym_ext at hext
          dsimp only at hext
          split at hext
          · split at hext <;> exact absurd hext hbase
          · exact absurd hext hbase
      subst t0
      obtain ⟨tne, tb, htb, hpar⟩ := prim_handler_ok S.struct small h2.hsb hins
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
      have Fe : Fr a3 z'.1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hpd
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
      refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inl ⟨_, _, key, hins, at1.pc, hkey, hna (hop5 ▸ nm), rfl⟩⟩, at1.safe,
        .inl ⟨b', z.2.2.2.1.val, sb, .Prim ds0 .MapGetElements pa0 (some t'), key,
          ⟨rows, h2.hsb, hins, at1.pc, hkey, (fun _ _ _ _ _ e' => by cases e'), S.raw, S.uniq,
            fun _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h),
            fun ds' pop' us' fl' heq hmap => by
              cases heq; exact mapOk_of_instr_sym hsym (by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)) hmap,
            fun _ _ _ _ _ => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
              (by rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h)⟩,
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
            obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
            have hres1 : rr = res := by
              obtain ⟨bar', hb1', e', -⟩ := pair_barrier_shape hpb
              rw [hbz] at hb1'; cases hb1'; exact e'
            have hds_l : s3.defs.val.length = ds0.val.length := by
              have := congrArg List.length hd0
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
            have hlen1 := src_row_mapGet_taken_len_bv hrow (by rw [h2.hbu]; exact h2.hsb) hins huses hsy hsym hkind hkey hpb hexit tne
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
    have hnotMap : ∀ ds1 pa1 t1, ins ≠ .Prim ds1 .MapGetElements pa1 (some t1) := by
      intro ds1 pa1 t1 heq; subst heq
      obtain ⟨tne, -, -, -⟩ := prim_handler_ok S.struct small h2.hsb hins
      have ht1 : t1 = t' := by
        rcases BeamcProofs.SsaSym.Ext.wrap_ext_map_get_some hsym with ⟨-, -, -, ⟨_, -, hse⟩⟩ | hext
        · rw [hse] at hexit; exact Option.some.inj hexit
        · exfalso
          have hnotSup : s3.kind ≠ .Unsupported := by rcases hkind with h | h <;> (rw [h]; rintro ⟨⟩)
          have hother : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena},
              (do let r ← ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported; ok (r, a0)) ≠ ok (s3, a2) := by
            intro a0 ho
            simp only [ssa_sym.ssa.other, bind_ok, Result.ok.injEq, Prod.mk.injEq] at ho
            exact hnotSup (congrArg (·.kind) ho.1.symm)
          have hbase : ssa_sym.ssa.instr_sym a1 X.f (.Prim ds1 .MapGetElements pa1 (some t1)) argsv.deref ≠ ok (s3, a2) := by
            intro h'
            simp only [ssa_sym.ssa.instr_sym, core.option.Option.is_some, ↓reduceIte] at h'
            exact hother h'
          unfold ssa_sym.ssa.instr_sym_ext at hext
          dsimp only at hext
          split at hext
          · split at hext <;> exact absurd hext hbase
          · exact absurd hext hbase
      subst t1
      have hlen1 := src_row_mapGet_taken_len_bv hrow (by rw [h2.hbu]; exact h2.hsb) hins huses hsy hsym hkind hkey hpb hexit tne
      have : s3.defs.val.length = rr.val.length := by
        simpa [alloc.vec.Vec.len] using congrArg (·.val) hlen_tk
      omega
    have notPrim : ∀ ds1 pa1 t1, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.Prim ds1 .MapGetElements pa1 (some t1)) :=
      fun ds1 pa1 t1 hpr => hnotMap ds1 pa1 t1 (Option.some.inj (hins.symm.trans hpr))
    obtain ⟨d0, m0, fn0, xs0, t0, hins0⟩ := (raised_call_exc hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais).resolve_right
      (by
        rintro (⟨ds1, fn1, xs1, t1, he, -⟩ | ⟨ds1, pa1, t1, hpr⟩)
        · obtain ⟨bar, hb1, hbop, -⟩ := pair_barrier_op hpb
          rw [hbz] at hb1; cases hb1
          rw [he] at hins; cases hins
          unfold certcheck_mach.path_check.barrier_key at hkey
          obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
          have hk := Option.some.inj (Result.ok_injective hkey)
          apply nd
          dsimp only at hbop
          rw [hbop, ← hk]
          unfold certcheck_mach.path_check.B_CALL_DIRECT mach_verify.segprod.B_CALL_DIRECT
          rfl
        · exact absurd hpr (notPrim ds1 pa1 t1))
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
    refine ⟨σ1, tr1, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inl ⟨_, _, key, hins, at1.pc, hkey, rfl, rfl⟩⟩, at1.safe,
      .inr (.inl ⟨.inl (hbop.trans hkop), m0, fn0, vs, true, hbimm.trans hkimm,
        .row rfl edge rows h2.hsb hins at1.pc reads ty.1, fun _ => .inr entry,
        fun sf tr ct no2 bar hbT r hr u hu => ?_, fin hpb Fe fF Fz dom
          (fun u hu => S.raw.row sb (List.mem_of_getElem? h2.hsb) _ (List.mem_of_getElem? hins) (by intros; simp) u
            (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu)) ty.2 reads,
        fun h => absurd (hbop.trans hkop |>.symm.trans h)
          (by unfold certcheck_mach.path_check.B_CALL_BIF certcheck_mach.path_check.B_TAIL_APPLY; decide)⟩)⟩
    -- the pair's results are the path's own new words
    exfalso
    rw [resEq sf tr ct no2 bar hbT, ← hres1] at hr
    unfold certcheck_mach.path_check.results_named at hnm
    rw [if_pos rfl] at hnm
    obtain ⟨k', hk'⟩ := all_fresh_spec hnm r (by rw [BeamcProofs.Ssa.deref_val]; exact hr)
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at hk'
    cases hk'

/-- Wrapper of `bar_pair_gen` that excludes static `B_TAIL_APPLY`. -/
theorem bar_pair (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nd : op ≠ mach_verify.segprod.B_CALL_DIRECT)
    (nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm)
    (notStaticTail : op = certcheck_mach.path_check.B_TAIL_APPLY → imm.val = [])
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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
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
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (m fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vm vf : FullVal) (vs : List FullVal),
          ApplyRow X σ1 b sb m fn us vm vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vm :: vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_TAIL_FUN ∧ imm.val = [] ∧
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vf : FullVal) (vs : List FullVal),
          FunRow X σ1 b sb fn us vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_CALL_APPLY ∧
        ((imm.val = [] ∧
          ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
            (m fn : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vs : List FullVal),
            args.val.length = bargs.val.length + 2 ∧
            CallBifApplyRow X σ1 b k sb dst m fn bargs vs ∧
            (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
              ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
                ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
            ArgsRepr (heapView X.arch X.prog σt)
              ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs ∧
            FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m.val) ∧
            FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom fn.val)) ∨
          (imm.val = [1#u64] ∧
            ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
              (m fn : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
              (xt : BeamcCore.Opt.ssa.BlockId) (vs : List FullVal),
              args.val.length = bargs.val.length + 2 ∧
              CallBifApplyTrampRow X σ1 b k sb dst m fn bargs xt vs ∧
              ArgsRepr (heapView X.arch X.prog σt)
                ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs ∧
              FullRepr (heapView X.arch X.prog σt) (argWord 0) (.atom m.val) ∧
              FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom fn.val))))) := by
  obtain ⟨σ1, tr1, r1, r2, r3, r4, r5, r6, arms⟩ := bar_pair_gen R gcG hA ht hpc hsg hi hte na nm nd nf
    hb hseen fa nnv lk lf stat small wf hreg al8 hnc hres nn words
  refine ⟨σ1, tr1, r1, r2, r3, r4, r5, r6, ?_⟩
  rcases arms with a | ⟨hop, m, fn, vs, own, himm, hbr, hrn, hty, hrep, -⟩ | a | a | a
  · exact .inl a
  · rcases hop with hcb | hta
    · exact .inr (.inl ⟨hcb, m, fn, vs, own, himm, hbr, hrn, hty, hrep⟩)
    · rw [notStaticTail hta] at himm; cases himm
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inr a)))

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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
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
    (by
      rw [hopE]
      unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_ADD
        mach_verify.segprod.B_SUB
      decide)
    (by rw [hopE]; unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_MUL; decide)
    (by rw [hopE]; unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_CALL_DIRECT; decide)
    (by
      rintro ⟨ho, -⟩
      rw [hopE] at ho
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_BIF at ho
      exact absurd ho (by decide))
    (fun e => by
      rw [e] at hopE
      unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_TAIL_APPLY at hopE
      cases hopE) hb hseen fa nnv lk lf stat
    small wf hreg al8 hnc hres nn words
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, -, named, resTy, -, fin⟩ |
    ⟨-, m, fn, vs, own, himm, row, named, resTy, repr⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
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
      fin.1 vs (by intros; simp) (fun _ h => h) ty.2 reads⟩
  · exact ⟨σ1, tr1, m, fn, vs, own, st1, er1, pk, md, ab, safe, himm, row, named, resTy, repr⟩
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_TAIL_FUN; decide)
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_CALL_APPLY; decide)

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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  obtain ⟨_, _, _, _, vs, _, -, -, -, -, -, -, -, -, -, -, h⟩ := bif_pair R gcG hA ht hpc hsg hi hte hopE hb hseen fa
    nnv lk lf stat small wf hreg al8 hnc hres nn words
  exact ⟨vs, h⟩

/-- **`bar_pair`'s argument words at a packed export `B_CALL_APPLY` barrier.** -/
theorem bifApply_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_APPLY)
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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt)
      ((List.range (args.val.length - 2)).map fun j => argWord (2 + j)) vs := by
  obtain ⟨σ1, tr1, st1, er1, pk, md, ab, safe, arms⟩ := bar_pair R gcG hA ht hpc hsg hi hte
    (by
      rw [hopE]
      unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD
        mach_verify.segprod.B_SUB
      decide)
    (by
      rw [hopE]
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_MUL
      decide)
    (by
      rw [hopE]
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide)
    (by
      rw [hopE]
      unfold IsFunArity mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM
      intro ⟨h, _⟩; exact absurd h (by decide))
    (fun e => by
      rw [e] at hopE
      unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at hopE
      cases hopE) hb hseen fa nnv lk lf stat
    small wf hreg al8 hnc hres nn words
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, -, hlen, -, -, -, fin, -⟩ |
    ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hca⟩
  · obtain ⟨dst, m, f, us, fail, rfl, -, hkus⟩ := key_callApply r.hkey
      (hbop.symm.trans (hopE.trans (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl)))
    obtain ⟨vm, vf, vs, rm, rf, reads⟩ := callApply_reads
      (BeamcProofs.CertCheck.BifReturn.step_callApply r.code r.hb md r.pc r.hk (r.noCaught (by nofun) (by nofun))).2
      (safeFrom_now safe)
    have ty := SameArgs.callApply_types wf r.hb r.hk
    have hr := fin (vm :: vf :: vs) (by intros; simp) (fun u hu => by rw [hkus] at hu; exact hu)
      (by rw [hkus]; exact ty.2) (by rw [hkus]; simp [List.mapM_cons, rm, rf, reads])
    have hlen' : args.val.length - 2 = vs.length := by
      rw [hlen, hkus]; simp [List.length_cons]
      have := (SameArgs.reads_at reads).1; omega
    refine ⟨vs, ?_⟩
    rw [hlen']
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen'], fun j h1 h2 => ?_⟩
    have hj : 2 + j < args.val.length := by simp at h1; omega
    have hget := (List.forall₂_iff_get.mp hr).2 (2 + j) (by simp [hj]) (by simp; omega)
    simpa [List.getElem_map, List.getElem_range] using hget
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_BIF; decide)
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · rw [e] at hopE
    exact absurd hopE (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
  · rcases hca with ⟨-, b, k, sb, dst, m, fn, bargs, vs, hlen_args, row, -, repr, -, -⟩ |
      ⟨-, b, k, sb, dst, m, fn, bargs, xt, vs, hlen_args, row, repr, -, -⟩
    · have hlen' : args.val.length - 2 = bargs.val.length := by omega
      exact ⟨vs, hlen' ▸ repr⟩
    · have hlen' : args.val.length - 2 = bargs.val.length := by omega
      exact ⟨vs, hlen' ▸ repr⟩


/-- `bif_vals` generalized to any `B_CALL_BIF` or `B_TAIL_APPLY` barrier. -/
theorem bif_vals_gen (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_BIF ∨ op = mach_verify.segprod.B_TAIL_APPLY)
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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  have na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op := by
    rcases hopE with rfl | rfl
    · unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_BIF
        mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
      decide
    · unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_TAIL_APPLY
        mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
      decide
  have nm : op ≠ mach_verify.segprod.B_MUL := by
    rcases hopE with rfl | rfl
    · unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_MUL; decide
    · unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_MUL; decide
  have nd : op ≠ mach_verify.segprod.B_CALL_DIRECT := by
    rcases hopE with rfl | rfl
    · unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_CALL_DIRECT; decide
    · unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide
  have nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm := by
    rintro ⟨ho, -⟩
    rcases hopE with rfl | rfl
    · unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM at ho
      exact absurd ho (by decide)
    · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM at ho
      exact absurd ho (by decide)
  obtain ⟨σ1, tr1, -, -, -, md, -, safe, arms⟩ := bar_pair_gen R gcG hA ht hpc hsg hi hte na nm nd nf
    hb hseen fa nnv lk lf stat small wf hreg al8 hnc hres nn words
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, -, -, -, -, -, fin, -⟩ |
    ⟨-, m, fn, vs, own, -, -, -, -, repr⟩ |
    ⟨-, -, -, b, sb, m, fn, us, vm, vf, vs, -, repr⟩ |
    ⟨e, -⟩ | ⟨e, -⟩
  · rcases hopE with hcb | hta
    · obtain ⟨dst, m, f, us, fail, rfl, -, hkus⟩ := key_callBif r.hkey (hbop.symm.trans hcb)
        (fun _ _ _ _ _ e => (r.edge _ _ _ _ _ e).1)
      have ty := SameArgs.callBif_types wf r.hb r.hk
      have edge : ∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t →
          ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := fun t e =>
        (r.edge dst m f us t (congrArg (fun x => BeamcCore.Opt.ssa.SsaInstr.CallBif dst m f us x) e)).2
      obtain ⟨vs, reads⟩ := callBif_reads r.code r.hb md r.pc r.hk edge (safeFrom_now safe)
      subst hkus
      exact ⟨vs, fin vs (by intros; simp) (fun _ h => h) ty.2 reads⟩
    · exfalso
      have hko : key.1 = 8#u32 := by
        have := hbop.symm.trans hta
        unfold mach_verify.segprod.B_TAIL_APPLY at this
        exact this
      have hk := r.hkey
      unfold certcheck_mach.path_check.barrier_key at hk
      have hne8 : certcheck_mach.path_check.B_CALL_DIRECT ≠ 8#u32 ∧
          certcheck_mach.path_check.B_CALL_BIF ≠ 8#u32 ∧
          certcheck_mach.path_check.B_CALL_APPLY ≠ 8#u32 ∧
          certcheck_mach.path_check.B_SEND ≠ 8#u32 ∧
          certcheck_mach.path_check.B_CALL_FUN ≠ 8#u32 ∧
          certcheck_mach.path_check.B_MAKE_FUN ≠ 8#u32 ∧
          certcheck_mach.path_check.B_PRIM ≠ 8#u32 ∧
          certcheck_mach.path_check.B_ADD ≠ 8#u32 ∧
          certcheck_mach.path_check.B_SUB ≠ 8#u32 ∧
          certcheck_mach.path_check.B_MUL ≠ 8#u32 := by
        unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
          certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND
          certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN
          certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD
          certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_MUL
        decide
      cases ins
      all_goals try (exact absurd (Result.ok_injective hk) (by simp))
      case Prim _ _ _ o =>
        dsimp only at hk
        obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        split at hk
        swap
        · exact absurd (Result.ok_injective hk) (by simp)
        obtain ⟨o1, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        cases o1 with
        | none => exact absurd (Result.ok_injective hk) (by simp)
        | some _ =>
          obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
          have e := Option.some.inj (Result.ok_injective hk)
          subst e
          exact absurd hko hne8.2.2.2.2.2.2.1
      case CallBif _ _ _ _ _ =>
        obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        have e := Option.some.inj (Result.ok_injective hk)
        subst e
        exact absurd hko hne8.2.1
      all_goals
        iterate 6 (try (rw [bind_eq_ok] at hk; obtain ⟨_, _, hk⟩ := hk))
        have e := Option.some.inj (Result.ok_injective hk)
        subst e
        first
          | exact absurd hko hne8.1
          | exact absurd hko hne8.2.1
          | exact absurd hko hne8.2.2.1
          | exact absurd hko hne8.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.2.2.2.2.1
          | exact absurd hko hne8.2.2.2.2.2.2.2.2.2
  · exact ⟨vs, repr.1⟩
  · exact ⟨vm :: vf :: vs, repr⟩
  · exfalso
    rcases hopE with hcb | hta
    · rw [e] at hcb
      exact absurd hcb (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_TAIL_FUN; decide)
    · rw [e] at hta
      exact absurd hta (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exfalso
    rcases hopE with hcb | hta
    · rw [e] at hcb
      exact absurd hcb (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_CALL_APPLY; decide)
    · rw [e] at hta
      exact absurd hta (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_CALL_APPLY; decide)

end BeamcProofs.CertCheck.BifVals
