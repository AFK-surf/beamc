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
  noCaught : (∀ d m fn us eg, ins ≠ .CallBif d m fn us eg) → BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base ins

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
      σt.proc.ctxAddrs a = false)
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
      (ValLinkV z.1 z.1 vn Es ∧ VnIn z.1 vn) ∧ BeamcProofs.CertCheck.PendPin.PendVal pw z.1 psT vn Es ∧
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
    hnames, ⟨link, vin⟩, pend, eps, reach, safe⟩ |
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
      BeamcProofs.CertCheck.BootShape.termLane hs sy hnp hmod hpcσ env S link eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  obtain ⟨tr1, st1, er1, pk⟩ := sil.1.andThen st1 er1 pk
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
    (ValLinkV.grow gz vin link), pend.of_push gz rfl fun _ hb => hb, ?_, ?_, ?_⟩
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
      σt.proc.ctxAddrs a = false)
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
      (ValLinkV z.1 z.1 vn Es ∧ VnIn z.1 vn) ∧ BeamcProofs.CertCheck.PendPin.PendVal pw z.1 psT vn Es ∧
      ∀ {a2 a3 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
        {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
        {vs : List FullVal},
        certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
        Fr a3 a → EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
        AllTy X.f key.2.2.val .Term →
        (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
        ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
          WordIs X u (heapView X.arch X.prog σt) (argWord j) v := by
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, envT, vl, pv, pw1, -, -⟩ :=
    pair_at_with_runs R gcG hA ht hpc hsg hi hte coh zin mvi al src fa nnv lk lf stat hreg al8 hnc hres nn words hs
  exact ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, envT, vl, pv, pw1⟩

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
  have nc := r.noCaught (by nofun)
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
  have nc := r.noCaught (by nofun)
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
      ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs work b.epoch ok0 i0 = ok (ar', work', true)) :
    ok0 = true ∧ Fr ar ar' ∧
      ∀ j, i0.val ≤ j → j < bargs.val.length →
        BeamcProofs.RouteB.Checker.Rule6Args.ArgRun f ps bargs.val (b.args.val.drop 2) b.epoch ar ar' j := by
  unfold certcheck_mach.path_check.call_bif_apply_row_loop at h
  have gen : ∀ n (a0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (ok1 : Bool) (i : Usize),
      bargs.val.length - i.val ≤ n →
      certcheck_mach.path_check.call_bif_apply_row_loop.body
        f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
        ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
        ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b.epoch a0 w0 ok1 i =
        ok (ControlFlow.done (ar', work', true)) ∨
      (∃ a1 w1 ok2 i1,
        certcheck_mach.path_check.call_bif_apply_row_loop.body
          f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b.epoch a0 w0 ok1 i =
          ok (ControlFlow.cont (a1, w1, ok2, i1)) ∧
        loop (fun (a, w, o, k) => certcheck_mach.path_check.call_bif_apply_row_loop.body
          f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b.epoch a w o k) (a1, w1, ok2, i1) =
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
                  ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b'.epoch a1' w1' ok2' i9 =
                  ok (ControlFlow.done (ar', work', true)) ∨
                ∃ a2 w2 ok3 i2,
                  certcheck_mach.path_check.call_bif_apply_row_loop.body
                    f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
                    ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
                    ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b'.epoch a1' w1' ok2' i9 =
                    ok (ControlFlow.cont (a2, w2, ok3, i2)) ∧
                  loop (fun (a, w, o, k) => certcheck_mach.path_check.call_bif_apply_row_loop.body
                    f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
                    ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
                    ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed bargs b'.epoch a w o k) (a2, w2, ok3, i2) =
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
`xs`, resolved; `words`: what they hold. -/
theorem bar_pair (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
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
      σt.proc.ctxAddrs a = false)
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
        -- a paired result of the barrier is a destination of the row (SRC-ROW-AT-DST), so a term
        ((∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
          X.f.val_types.val[d.val]? = some .Term) → SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr →
          ar2.overflow = false → ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
        -- the barrier's results are the paired values
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false → ResNamed ar psT ps' step) ∧
        (∀ vs, (∀ d a x, ins ≠ .Prim d .ReRaise a x) →
          (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) → AllTy X.f key.2.2.val .Term →
          (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs) ∧
        -- at any row, `ReRaise`'s too, whose raw stack trace is its tuple in memory
        ∀ vs, (∀ u ∈ key.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) → AllTy X.f key.2.2.val .Term →
          (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
          ∀ (j : Nat) u v, key.2.2.val[j]? = some u → vs[j]? = some v →
            WordIs X u (heapView X.arch X.prog σt) (argWord j) v) ∨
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
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vm :: vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_TAIL_FUN ∧ imm.val = [] ∧
        (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? ≠ some (.Val u)) ∧
        ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (fn : BeamcCore.Opt.ssa.ValId)
          (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vf : FullVal) (vs : List FullVal),
          FunRow X σ1 b sb fn us vf vs ∧
          ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) (vf :: vs)) ∨
      (op = certcheck_mach.path_check.B_CALL_APPLY ∧ imm.val = [] ∧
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
          FullRepr (heapView X.arch X.prog σt) (argWord 1) (.atom fn.val))) := by
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := srcPart_of_stop R ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  rw [hseen] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1,
      ⟨envT, hlit, hnames⟩, -, -, pairW, pairW_runs, pair_imm⟩ :=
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
    rw [hbu, hsb] at hbk
    cases hbk
    rcases hbr with ⟨hedge, s3, a2, hsym, nov2, hkind, key, psp, a3p,
      rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, -, hbA, dst1⟩ |
      ⟨dst, m_at, f_at, bargs, exc, b2, rfl, hb2, hb2op, hexc0, hcb⟩
    swap
    · -- `CallBif` paired with a packed export `B_CALL_APPLY` barrier (`call_bif_apply_row`)
      obtain ⟨ts, ss, b2', res', s3, ar3', -, hb2', -, -, hb2op', hb2imm, hlen_b, hres_eq, hres_len,
        ⟨ar1m, ar2m, w1l, hloop, hov2m, ⟨_, _, _, _, hm_imm, hf_imm⟩⟩, hsym', hov', hnamed,
        hbars_eq, hdec_eq, h6v, h7v⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      rw [hb2] at hb2'; cases hb2'
      rw [hbz] at hb2; cases hb2
      have hna_exc : exc = none := by
        cases exc with
        | none => rfl
        | some t =>
          unfold certcheck_mach.path_check.exit_block at hexc0
          have ht0 : t = ssa_sym.sym.NONE := Result.ok_injective hexc0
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
          exact BeamcProofs.SsaSym.Ext.results_are_dsts_at hnamed 0
            (by simpa [alloc.vec.Vec.deref, hdefs])
            (by simpa [alloc.vec.Vec.deref, hr0])
        have hsz : ar.nodes.val <+: a.nodes.val := by
          have Fz_pre : Fr arz a := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy |>.trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hm_imm).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ hf_imm).trans
                (fr_loop.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))))
          exact ((p1.trans p2).trans p3).trans (ext_prefix (Fz_pre.2 nova bd))
        have hu' := BeamcProofs.CertCheck.AddSound.prefix_getElem? hsz hu
        rw [hnode] at hu'
        cases Option.some.inj hu'
        exact ty.1
      have hlen_vs : vs.length = bargs.val.length := (SameArgs.reads_at reads).1
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
      have hrepr : ArgsRepr (heapView X.arch X.prog σt)
          ((List.range bargs.val.length).map fun j => argWord (2 + j)) vs := by
        have key2 := pairW_runs (a2 := ar2m) (a := a) (off := 2) (us := bargs.val)
          (fr_loop.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))
          (fun j hj => by
            simpa using (runs_l j (Nat.zero_le j) (by simpa using hj)).mono
              (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))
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
          ar3m', w1m', sm', hloop', hsym''⟩ :=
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
              (fr_loop.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'))))
        obtain ⟨-, fr_loop', -⟩ := call_bif_apply_row_loop_runs (by rw [hbz]) hlen_b hloop'
        have F2_a : Fr ar2m' a := fr_loop'.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym'')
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
        ⟨b', sb, hsb, .inl ⟨k.val, _, key0, hins, at1.pc, hkey0, rfl⟩⟩, at1.safe,
        .inr (.inr (.inr (.inr ⟨hb2op', hb2imm, b', k.val, sb, dst, m_at, f_at, bargs, vs, hlen_args,
          ⟨rows, hsb, hins, rfl, at1.pc, reads, ty.1⟩,
          hres_ty, hrepr, hmf_repr.1, hmf_repr.2⟩)))⟩
    obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    have hop5 : op = key.1 := hbop
    have hna := key_arith hkey (hop5 ▸ na) (hop5 ▸ nm)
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
    have resTy : (∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
        X.f.val_types.val[d.val]? = some .Term) → ∀ r ∈ rr.val, ∀ u, ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term := by
      intro ty r hr u hu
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
            obtain ⟨_, _, _, w1, ar3', st0', stM', env', rd', ar4, br, bf, trs, al', -, -, hpr, -, hsm', -, hw⟩ := ht'
            have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
              (walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
            exact BeamcProofs.CertCheck.ResVal.resVal_run R gcG (WalkRun.iter hw hi) (.inr fun _ h => by cases h)
              (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env' rd' lits bf br trs al') rfl hpr no4)
          exact BeamcProofs.CertCheck.ResVal.valsVal_of hvals resV r hv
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
          fun nb => (BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right
            (by rintro ⟨_, _, _, _, _, e⟩; exact nb _ _ _ _ _ e)⟩, hbop, hbimm, klen, fun _ _ _ _ _ e => ?_,
        fun ty sf tr ct no2 bar hbT r hr => ?_,
        fun sf tr ct no2 => .inl fun bar hbT r hr => ?_,
        fun vs np sub ty reads => fin hpb Fe fF Fz (fun u hu => dom u (sub u hu))
          (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) ins (List.mem_of_getElem? hins)
            np u (sub u hu)) ty reads,
        fun vs sub ty reads => (finW hpb Fe fF Fz (fun u hu => dom u (sub u hu)) ty reads).2⟩⟩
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
      obtain ⟨n, hf⟩ := tail_fresh R gcG hA ht hpc hsg sf ct hi hte no2 hs h1 h2 hidx hleft hst hn bar r' hbT one
      rw [one] at hr
      obtain rfl := List.mem_singleton.mp hr
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at hf
      cases hf
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · -- a `TailCallBif`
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
    have entry := raised_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hrais hn
    obtain ⟨d0, m0, fn0, xs0, t0, hins0⟩ := raised_callBif hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais
    obtain ⟨z', t', a', hstep, hl, -⟩ := id hrais
    obtain ⟨psr, st1', -, hrow, frn, frv⟩ := raisedAt_step hstep hl
    obtain ⟨t2, a2', ar2', ps2', w2', ins, uses, argsv, a1, a2, s3, -, hrow2, hins, huses, hsy, -, -, -, hsym, -, tk,
      hnil⟩ := raisedAt_exc h2 hrais
    rw [hrow] at hrow2
    have er := Result.ok_injective hrow2
    simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
    obtain rfl := Option.some.inj (hins0.symm.trans hins)
    obtain ⟨-, hexit, key, rr, a3, ps3, w3, ps4, hkey, hpb, nov3, -, hnm, hex, -⟩ := id tk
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
          ⟨bb, arm, fr, sb, d0, m0, fn0, xs0, t0, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn,
            by rw [frv]; exact hins⟩, rfl, rfl⟩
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
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false)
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
    hb hseen fa nnv lk lf stat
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
      .row rfl edge r.code r.hb r.hk r.pc reads ty.1, fun _ => named _ _ _ _ _ rfl, resTy (fun d hd => by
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
      σt.proc.ctxAddrs a = false)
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
      σt.proc.ctxAddrs a = false)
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
      decide) hb hseen fa nnv lk lf stat
    small wf hreg al8 hnc hres nn words
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, -, hlen, -, -, -, fin, -⟩ |
    ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, b, k, sb, dst, m, fn, bargs, vs, hlen_args, row, -, repr, -, -⟩
  · obtain ⟨dst, m, f, us, fail, rfl, -, hkus⟩ := key_callApply r.hkey
      (hbop.symm.trans (hopE.trans (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl)))
    obtain ⟨vm, vf, vs, rm, rf, reads⟩ := callApply_reads
      (BeamcProofs.CertCheck.BifReturn.step_callApply r.code r.hb md r.pc r.hk (r.noCaught (by nofun))).2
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
  · have hlen' : args.val.length - 2 = bargs.val.length := by omega
    exact ⟨vs, hlen' ▸ repr⟩

end BeamcProofs.CertCheck.BifVals
