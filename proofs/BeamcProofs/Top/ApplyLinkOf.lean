import BeamcProofs.RouteB.Checker.ApplyFunPreRun
import BeamcProofs.RouteB.Checker.RtOutApplyMfa
import BeamcProofs.Top.CallStackRoots
import BeamcProofs.Top.CutCallers
import BeamcProofs.Top.CutExportArity
import BeamcProofs.Top.CutInst
import BeamcProofs.Top.CutPropCode
import BeamcProofs.Top.EntryLink
import BeamcProofs.Top.ExportsAgree
import BeamcProofs.Top.ImageLambdas
import BeamcProofs.Top.NativeExportsX86Cert

/-!
# `ApplyLink` of a certified run's CUT program (TAIL-APPLY-RUN)

`RtOutApplyMfa.ApplyLink` is what a dynamic apply asks of the linked program. By field:

* `code` (`apply_code`): the producer takes a `CallRt ApplyMfa` only as a resolver's call, tail or not, whose check
  against `0` goes to a propagation block;
* `rows` (`apply_rows`): where the call is no tail call, the producer took it only with equal roots at the resolver's
  safepoint and at its `CallInd`'s (`same_safepoint_roots`), and the StackMap rows are the safepoints'
  (`CallStackRoots`);
* `nonzero`, `function` (`function_inst`): an address the resolver finds is the x-entry of the function the export's row
  names (`ExportsAgree.entry_row`), which the lowered program exports under that name (`CutInst.exports_lowOf`), of as
  many parameters as the row's arity (`CutExportArity`), all terms (`CutEntryTerms`);
* `missing` (`missing_inst`): a name with no row is not exported by the lowered program either, so the link answers it:
  a builtin there is a BIF-first name (R-RT-BIFTABLE, `LoadsImage.bifTable`). Of the names that are not BIF first;
* `applies` (`ApplyUnwrapRow.isApply_eq_of_table`): the program and the runtime name their atoms by one table, so they
  unwrap `erlang:apply/2,3` alike;
* `code0` (`funcAt_zero`): no x-entry is `0`, the code word of a fun of another module's name;
* `lambda` (`lambda_inst`): the x-entry of a lambda of the image is that of the lowered program's local fun
  (`ImageLambdas.lambda_lowered`), which has at most 256 parameters (CUT-NPARAMS).

`applyLink_inst`: `ApplyLink` at a finished encoding of a certified run.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.ApplyLinkOf

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls TailRes tailRes_mfa)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink)
open BeamcProofs.RouteB.Checker.ApplyFunPreRun (applyFun_cases)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun (applyMfa_cases)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow (isApply_eq_of_table)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode Loads)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (foldPcs foldPcs_length propCode_fold)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.MacroWindow (resolver_ops tail_ops)
open BeamcProofs.RouteB.Checker.PropCodeOf
open BeamcProofs.RouteB.Checker.ResolverTgt (resolver_prop tail_prop)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyLink)
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN BifFirstN not_builtin_of_not_bifFirstN
  programExt_exports_of_none)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.Top.CutCallers (UlensOk)
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode (codeFacts_of)
open BeamcProofs.Top.ExportsAgree (entry_row exportId_eq_find)
open BeamcProofs.Top.ExportsX86Cert (xentry_ne_zero_of_certified)
open BeamcProofs.Top.General

variable {World : Type}

/-! ## The code after the call -/

private theorem not_tramp_callRt {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} {rt : beamc_core.mach.MachOp}
    (ho : mf.ops.val[pos.val]? = some rt) (hnot : ∀ f k, rt ≠ .CallFunc f k) :
    mach_verify.segprod.resolver_tramp_at p mf pos ≠ ok true := by
  intro htr
  unfold mach_verify.segprod.resolver_tramp_at at htr
  obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  dsimp only at htr
  by_cases hge6 : i6 ≥ alloc.vec.Vec.len mf.ops
  · rw [ite_eq_left hge6] at htr; exact absurd (Result.ok_injective htr) Bool.false_ne_true
  · rw [ite_eq_right hge6] at htr
    obtain ⟨r0, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have e0 := BeamcProofs.RouteB.Checker.ResolverTgt.index_of (v := mf.ops) (i := pos) ho
    rw [e0, bind_ok] at htr
    have hbind : ∀ (r : Result Bool) (k : Bool → Result Bool),
        r = ok false → (do let x ← r; k x) = ok true → k false = ok true := by
      rintro _ _ rfl h
      rw [bind_ok] at h
      exact h
    have htr := hbind _ _ (by cases rt with | CallFunc f k => exact absurd rfl (hnot f k) | _ => rfl) htr
    obtain ⟨i2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo1, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨cmp_ok, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨i3, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    cases mo2 with
    | Jcc c label =>
      cases c with
      | Eq =>
        dsimp only at htr
        obtain ⟨i4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        obtain ⟨mo3, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        obtain ⟨call_ok, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        obtain ⟨i5, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        obtain ⟨mo4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        cases mo4 with
        | Label l =>
          dsimp only at htr
          obtain ⟨i6', -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨mo5, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨chk_cmp_ok, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨mo6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨chk_jcc_ok, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          exact absurd (Result.ok_injective htr) Bool.false_ne_true
        | _ => exact absurd (Result.ok_injective htr) Bool.false_ne_true
      | _ => exact absurd (Result.ok_injective htr) Bool.false_ne_true
    | _ => exact absurd (Result.ok_injective htr) Bool.false_ne_true

/-- **After a dynamic apply's call**: the check against `0`, then the block that loads the non-value. -/
theorem apply_code {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    {rd : RunData} (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .ApplyMfa n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[c.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨l, o1, o2, hb⟩ : ∃ l, (W g).mf.ops.val[c.pos.val + 1]? = some (.CmpRI c.pB.ri.cret 0#i32) ∧
      (W g).mf.ops.val[c.pos.val + 2]? = some (.Jcc .Eq l) ∧
      mach_verify.segprod.prop_block c.pB (W g).mf l = ok true := by
    rcases applyMfa_cases hC (X.noErr ci hci) hop with hT | ⟨-, h⟩
    · obtain ⟨l, _, o1, o2, -, -⟩ := tail_ops (tailRes_mfa hT)
      exact ⟨l, o1, o2, tail_prop (tailRes_mfa hT) o2⟩
    · obtain ⟨l, _, o1, o2, -⟩ := resolver_ops h
      refine ⟨l, o1, o2, ?_⟩
      rcases resolver_prop h o2 with hb | htr
      · exact hb
      · exact absurd htr (not_tramp_callRt (hop ▸ c.atOp) (by nofun))
  have R := ((X.inv ci hci).lp j c hC).2
  rw [prop_block_congr R] at hb
  rw [R.ri] at o1
  obtain ⟨a, bpcs, hl, hblen, hpc, hb0, hld, -⟩ := block_of F (F.jump _ l (.inr ⟨_, o2⟩)) hb
  have jpc : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 2) :: bpcs) :=
    propCode_cons hpc hb0 (.jcc o2 hl fun k' h' => F.uniq l _ _ h' hl)
      (fun c' l' h => by rw [hl] at h; cases h) (fun r' i' h => by rw [hl] at h; cases h) (by rw [o2]; simp)
  have hpc' : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 1) :: (c.pos.val + 2) :: bpcs) := by
    obtain ⟨p0, st, ⟨last, hlast, hr⟩, cj, cc, once⟩ := jpc
    refine ⟨Nat.succ_pos _, ?_, ⟨last, by rw [List.getLast?_cons_cons]; exact hlast, hr⟩, ?_, ?_, ?_⟩
    · rintro (_ | k) hk
      · exact .cmp o1 F.cret (.inr rfl)
      · exact st k (Nat.lt_of_succ_lt_succ hk)
    · rintro (_ | k) hk l' h'
      · exact ⟨_, _, o1⟩
      · exact cj k (Nat.lt_of_succ_lt_succ hk) l' h'
    · rintro (_ | k) hk r' i' h'
      · simp [o2] at h'
      · exact cc k (Nat.lt_of_succ_lt_succ hk) r' i' h'
    · rintro (_ | k) (_ | m) hk hm hkm f f' h' h''
      · exact absurd hkm (Nat.lt_irrefl 0)
      · simp [o1] at h'
      · exact absurd hkm (Nat.not_lt_zero _)
      · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f f' h' h''
  exact ⟨_, (c.pos.val + 1) :: (c.pos.val + 2) :: bpcs, by simp; omega, code, hpc', rfl,
    by obtain ⟨k, hk, hkle, d, w, hm⟩ := hld; exact ⟨k + 2, by simp; omega, Nat.zero_le _, d, w, by simpa using hm⟩,
    _, _, o1, rfl⟩

/-- **After a dynamic fun call**: the check against `0`, then the block that loads the non-value. -/
theorem applyFun_code {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    {rd : RunData} (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .ApplyFun n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[c.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨l, o1, o2, hb⟩ : ∃ l, (W g).mf.ops.val[c.pos.val + 1]? = some (.CmpRI c.pB.ri.cret 0#i32) ∧
      (W g).mf.ops.val[c.pos.val + 2]? = some (.Jcc .Eq l) ∧
      mach_verify.segprod.prop_block c.pB (W g).mf l = ok true := by
    rcases applyFun_cases hC (X.noErr ci hci) hop with hT | ⟨-, h⟩
    · obtain ⟨l, _, o1, o2, -, -⟩ := tail_ops (tailRes_mfa hT)
      exact ⟨l, o1, o2, tail_prop (tailRes_mfa hT) o2⟩
    · obtain ⟨l, _, o1, o2, -⟩ := resolver_ops h
      refine ⟨l, o1, o2, ?_⟩
      rcases resolver_prop h o2 with hb | htr
      · exact hb
      · exact absurd htr (not_tramp_callRt (hop ▸ c.atOp) (by nofun))
  have R := ((X.inv ci hci).lp j c hC).2
  rw [prop_block_congr R] at hb
  rw [R.ri] at o1
  obtain ⟨a, bpcs, hl, hblen, hpc, hb0, hld, -⟩ := block_of F (F.jump _ l (.inr ⟨_, o2⟩)) hb
  have jpc : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 2) :: bpcs) :=
    propCode_cons hpc hb0 (.jcc o2 hl fun k' h' => F.uniq l _ _ h' hl)
      (fun c' l' h => by rw [hl] at h; cases h) (fun r' i' h => by rw [hl] at h; cases h) (by rw [o2]; simp)
  have hpc' : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 1) :: (c.pos.val + 2) :: bpcs) := by
    obtain ⟨p0, st, ⟨last, hlast, hr⟩, cj, cc, once⟩ := jpc
    refine ⟨Nat.succ_pos _, ?_, ⟨last, by rw [List.getLast?_cons_cons]; exact hlast, hr⟩, ?_, ?_, ?_⟩
    · rintro (_ | k) hk
      · exact .cmp o1 F.cret (.inr rfl)
      · exact st k (Nat.lt_of_succ_lt_succ hk)
    · rintro (_ | k) hk l' h'
      · exact ⟨_, _, o1⟩
      · exact cj k (Nat.lt_of_succ_lt_succ hk) l' h'
    · rintro (_ | k) hk r' i' h'
      · simp [o2] at h'
      · exact cc k (Nat.lt_of_succ_lt_succ hk) r' i' h'
    · rintro (_ | k) (_ | m) hk hm hkm f f' h' h''
      · exact absurd hkm (Nat.lt_irrefl 0)
      · simp [o1] at h'
      · exact absurd hkm (Nat.not_lt_zero _)
      · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f f' h' h''
  exact ⟨_, (c.pos.val + 1) :: (c.pos.val + 2) :: bpcs, by simp; omega, code, hpc', rfl,
    by obtain ⟨k, hk, hkle, d, w, hm⟩ := hld; exact ⟨k + 2, by simp; omega, Nat.zero_le _, d, w, by simpa using hm⟩,
    _, _, o1, rfl⟩

/-! ## The two safepoints of a dynamic apply -/

/-- `same_root` accepts equal roots only. -/
theorem same_root_eq {a b : beamc_core.abi.StackMapRoot} (h : mach_verify.segprod.same_root a b = ok true) :
    a = b := by
  obtain ⟨la, ka, sa⟩ := a
  obtain ⟨lb, kb, sb⟩ := b
  unfold mach_verify.segprod.same_root at h
  simp only [BeamcCore.CertCheck.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq,
    BeamcCore.CertCheck.abi.GcRootKind.Insts.CoreCmpPartialEqGcRootKind.eq, bind_ok] at h
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i h1
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i h2
  have h3 : sa = sb := of_decide_eq_true (Result.ok_injective h)
  subst h3
  cases la <;> cases lb <;> cases ka <;> cases kb <;>
    simp [read_discriminant, beamc_core.abi.GcLocKind.read_discriminant,
      beamc_core.abi.GcRootKind.read_discriminant] at h1 h2 ⊢

/-- **`same_safepoint` accepts two safepoints of the function's with equal roots only.** -/
theorem same_safepoint_roots {mf : BeamcCore.Mach.mach.PhysMachFunction} {a b : U32}
    (h : mach_verify.segprod.same_safepoint mf a b = ok true) :
    ∃ (ha : a.val < mf.safepoints.val.length) (hb : b.val < mf.safepoints.val.length),
      (mf.safepoints.val[a.val]).roots.val = (mf.safepoints.val[b.val]).roots.val := by
  have ca : (UScalar.cast .Usize a).val = a.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have cb : (UScalar.cast .Usize b).val = b.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  unfold mach_verify.segprod.same_safepoint at h
  simp only [lift, bind_ok] at h
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  obtain ⟨ms, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ms1, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h1
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  simp only [ca] at l1 e1
  simp only [cb] at l2 e2
  refine ⟨l1, l2, ?_⟩
  rw [← e1, ← e2]
  have hla : (alloc.vec.Vec.len ms.roots).val = ms.roots.val.length := by simp [alloc.vec.Vec.len]
  have hlb : (alloc.vec.Vec.len ms1.roots).val = ms1.roots.val.length := by simp [alloc.vec.Vec.len]
  unfold mach_verify.segprod.same_safepoint_loop at h
  refine BeamcProofs.Top.Orch.loop_ind _ (fun (z : Bool × Usize) => ms.roots.val.length - z.2.val)
    (fun z => z.1 = true → ms.roots.val.length = ms1.roots.val.length ∧
      ∀ j : Nat, j < z.2.val → ms.roots.val[j]? = ms1.roots.val[j]?)
    (fun r => r = true → ms.roots.val = ms1.roots.val) ?_ _ true ?_ h rfl
  · rintro ⟨eq, i⟩ hinv
    dsimp only at hinv
    simp only [mach_verify.segprod.same_safepoint_loop.body]
    constructor
    · intro y hy
      split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · rename_i hne
          have hy' := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at hy'
          subst hy'
          exact fun hc => absurd hc hne
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at hy'
        subst hy'
        intro hc
        obtain ⟨hlen, hall⟩ := hinv hc
        have hge' : ¬ i.val < (alloc.vec.Vec.len ms.roots).val := hge
        refine List.ext_getElem? fun j => ?_
        rcases Nat.lt_or_ge j i.val with hj | hj
        · exact hall j hj
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · intro x' hx
      split at hx
      · rename_i hlt
        have hlt' : i.val < (alloc.vec.Vec.len ms.roots).val := hlt
        split at hx
        · rename_i heq
          obtain ⟨ra, hra, hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
          obtain ⟨rb, hrb, hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
          obtain ⟨eq1, hs, hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
          obtain ⟨i2, hi2, hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
          have hi2v := BeamcProofs.Top.Orch.add1_ok _ _ hi2
          have hx' := Result.ok_injective hx
          simp only [ControlFlow.cont.injEq] at hx'
          subst hx'
          obtain ⟨hlen, hall⟩ := hinv heq
          refine ⟨fun he => ⟨hlen, fun j hj => ?_⟩, by dsimp only; omega⟩
          dsimp only at he hj
          subst he
          rcases Nat.lt_or_ge j i.val with h' | h'
          · exact hall j h'
          · obtain rfl : j = i.val := by omega
            rw [BeamcProofs.RouteB.E2.vidx_some hra, BeamcProofs.RouteB.E2.vidx_some hrb, same_root_eq hs]
        · cases Result.ok_injective hx
      · cases Result.ok_injective hx
  · intro hc
    dsimp only at hc
    have e : alloc.vec.Vec.len ms.roots = alloc.vec.Vec.len ms1.roots := of_decide_eq_true hc
    refine ⟨by rw [← hla, ← hlb, e], fun j hj => ?_⟩
    simp at hj

/-- **The StackMap rows after a dynamic apply's resolver and after its `CallInd` have the same roots**, where the call
is no tail call. -/
theorem apply_rows {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .ApplyMfa n) (nT : ¬ TailRes (W g) c) :
    E.prog.stackRoots g (c.pos.val + 1) = E.prog.stackRoots g (c.pos.val + 4) := by
  have hmf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have code := ops_of L hmf
  have at_ : ∀ q, E.prog.opAt g q = (W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, code]
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨⟨imm, args, roots, ws, hr⟩, h⟩ := (applyMfa_cases hC (X.noErr ci hci) hop).resolve_left nT
  obtain ⟨l, n1, -, -, o3⟩ := resolver_ops h
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨-, hcall, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa_step e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨sp1, q, sp2, s1, hq, s2, same⟩, -⟩ :=
    BeamcProofs.RouteB.E2.apply_mfa_call_ok hcall
  obtain ⟨b1, b2, eqr⟩ := same_safepoint_roots same
  -- both safepoints are named
  have named : ∀ {k : Nat} {op : beamc_core.mach.MachOp} {sp : U32}, (W g).mf.ops.val[k]? = some op →
      mach_verify.cert.collecting_safepoint op = ok (some sp) → sp ≠ opt_verify.seg.NONE := by
    intro k op sp ho hs e
    obtain ⟨_, h1, -⟩ := st.rowNamed (progIn_of L) g k op sp ((at_ k).trans ho) hs
    exact h1 (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have read : ∀ {q : Usize} {op : beamc_core.mach.MachOp} {sp sp' : U32}, (W g).mf.ops.val[q.val]? = some op →
      (∃ s, op = .CallRt s sp' ∨ ∃ r, op = .CallInd r sp') →
      mach_verify.segprod.call_safepoint (W g).mf q = ok sp → sp = sp' := by
    intro q op sp sp' ho hs h
    have hlt := (List.getElem?_eq_some_iff.mp ho).1
    unfold mach_verify.segprod.call_safepoint at h
    try dsimp only at h
    split at h
    · rename_i hge
      have hge' : (alloc.vec.Vec.len (W g).mf.ops).val ≤ q.val := hge
      simp [alloc.vec.Vec.len] at hge'
      omega
    · obtain ⟨op', hop', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (BeamcProofs.RouteB.E2.vidx_some hop').symm.trans ho
      rcases hs with ⟨s, rfl | ⟨r, rfl⟩⟩ <;> exact (Result.ok_injective h).symm
  have o0 : (W g).mf.ops.val[c.pos.val]? = some (.CallRt .ApplyMfa n) := c.atOp.trans (congrArg some hop)
  have o3' : (W g).mf.ops.val[q.val]? = some (.CallInd c.pB.ri.cret n1) := by rw [hq]; exact o3
  obtain rfl := read o0 ⟨_, .inl rfl⟩ s1
  obtain rfl := read o3' ⟨.Yield, .inr ⟨_, rfl⟩⟩ s2
  have r1 := CallStackRoots.stackRoots_call L.roots hmf s1 (named o0 rfl) b1
  have r2 := CallStackRoots.stackRoots_call L.roots hmf s2 (named o3' rfl) b2
  rw [hq] at r2
  exact r1.trans ((congrArg (fun rs => some (rs.filterMap
    (BeamcProofs.Sim.F0.CertBridge.rootAbs MachEv.Arch.x86.csrs))) eqr).trans r2.symm)

/-- **The StackMap rows after a dynamic fun call's resolver and after its `CallInd` have the same roots**, where the
call is no tail call. -/
theorem applyFun_rows {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .ApplyFun n) (nT : ¬ TailRes (W g) c) :
    E.prog.stackRoots g (c.pos.val + 1) = E.prog.stackRoots g (c.pos.val + 4) := by
  have hmf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have code := ops_of L hmf
  have at_ : ∀ q, E.prog.opAt g q = (W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, code]
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨⟨imm, args, roots, ws, hr⟩, h⟩ := (applyFun_cases hC (X.noErr ci hci) hop).resolve_left nT
  obtain ⟨l, n1, -, -, o3⟩ := resolver_ops h
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨-, hcall, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyFun_step e
  obtain ⟨-, -, -, -, -, -, -, -, ⟨sp1, q, sp2, s1, hq, s2, same⟩, -⟩ :=
    BeamcProofs.RouteB.E2.apply_fun_call_ok hcall
  obtain ⟨b1, b2, eqr⟩ := same_safepoint_roots same
  have named : ∀ {k : Nat} {op : beamc_core.mach.MachOp} {sp : U32}, (W g).mf.ops.val[k]? = some op →
      mach_verify.cert.collecting_safepoint op = ok (some sp) → sp ≠ opt_verify.seg.NONE := by
    intro k op sp ho hs e
    obtain ⟨_, h1, -⟩ := st.rowNamed (progIn_of L) g k op sp ((at_ k).trans ho) hs
    exact h1 (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have read : ∀ {q : Usize} {op : beamc_core.mach.MachOp} {sp sp' : U32}, (W g).mf.ops.val[q.val]? = some op →
      (∃ s, op = .CallRt s sp' ∨ ∃ r, op = .CallInd r sp') →
      mach_verify.segprod.call_safepoint (W g).mf q = ok sp → sp = sp' := by
    intro q op sp sp' ho hs h
    have hlt := (List.getElem?_eq_some_iff.mp ho).1
    unfold mach_verify.segprod.call_safepoint at h
    try dsimp only at h
    split at h
    · rename_i hge
      have hge' : (alloc.vec.Vec.len (W g).mf.ops).val ≤ q.val := hge
      simp [alloc.vec.Vec.len] at hge'
      omega
    · obtain ⟨op', hop', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (BeamcProofs.RouteB.E2.vidx_some hop').symm.trans ho
      rcases hs with ⟨s, rfl | ⟨r, rfl⟩⟩ <;> exact (Result.ok_injective h).symm
  have o0 : (W g).mf.ops.val[c.pos.val]? = some (.CallRt .ApplyFun n) := c.atOp.trans (congrArg some hop)
  have o3' : (W g).mf.ops.val[q.val]? = some (.CallInd c.pB.ri.cret n1) := by rw [hq]; exact o3
  obtain rfl := read o0 ⟨_, .inl rfl⟩ s1
  obtain rfl := read o3' ⟨.Yield, .inr ⟨_, rfl⟩⟩ s2
  have r1 := CallStackRoots.stackRoots_call L.roots hmf s1 (named o0 rfl) b1
  have r2 := CallStackRoots.stackRoots_call L.roots hmf s2 (named o3' rfl) b2
  rw [hq] at r2
  exact r1.trans ((congrArg (fun rs => some (rs.filterMap
    (BeamcProofs.Sim.F0.CertBridge.rootAbs MachEv.Arch.x86.csrs))) eqr).trans r2.symm)

/-! ## The export table -/

section
variable {mode : U64} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness} {extra : Slice ssa.FuncId}
  {st : Stages}

/-- The export rows of the lowered program are the selected one's. -/
theorem exports_low {target : Target} (cs : CompileSpec mode raw target wit extra st) :
    st.low.exports.val = st.mach.exports.val ∧ (lowOf st).exports.val = st.mach.exports.val := by
  have h1 := select_exports cs.selected
  have h2 := lower_exports cs.lowered
  refine ⟨by rw [h1], ?_⟩
  rw [h1, h2]
  rfl

/-- **A lowered function's parameters are terms**, as many as its entry block's. -/
theorem params_low [CertMode mode] {target : Target} (cs : CompileSpec mode raw target wit extra st) {g : Nat}
    {lf : BeamcCore.Mach.lower_rt.LowFunction} (hlf : st.low.functions.val[g]? = some lf) :
    ∃ b0, lf.ssa.blocks.val[0]? = some b0 ∧ lf.ssa.param_types.val.length = b0.params.val.length ∧
      ∀ t ∈ lf.ssa.param_types.val, t = .Term := by
  have cert : certified mode = true := CertMode.certified
  have code := CutEntryTerms.recheck_code (cs.rechecked cert) g lf hlf
  obtain ⟨⟨h0, -, hpar, hpt, -⟩, -⟩ := BeamcProofs.Ssa.verify_struct lf.ssa code
  obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions cs.lowered
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hlf
  have hp : g < st.optimized.functions.val.length := by omega
  have same := (Sim.SsaToMach.LowerRtProgram.DomainShape.certified_ids (CertMode.lowerRt (mode := mode))
    (each g hg hp)).2
  rw [hgv] at same
  have hcore : st.core.functions.val[g]? = some st.optimized.functions.val[g] := by
    rw [← optimized_eq_core cs.optimized cert]
    exact List.getElem?_eq_getElem hp
  refine ⟨lf.ssa.blocks.val[0], List.getElem?_eq_getElem h0, by omega, fun t ht => ?_⟩
  rw [same] at ht
  exact CutEntryTerms.lift_param_types cs.lifted g _ hcore t ht

variable {obj : Image} {bootRet : BitVec 64} {literals : ConstArea} {addrOf : String → Option (BitVec 64)}
  {final out : BeamcCore.Verify.encode.CompiledProgram} {w : BeamcCore.Verify.encode.EncodeWitness}
  {sites : alloc.vec.Vec (U32 × U32)} {steps : alloc.vec.Vec (alloc.vec.Vec U32)}
  {rets : alloc.vec.Vec (alloc.vec.Vec (U32 × Bool))} {link : BeamcProofs.Frontend.Linkage}
  {lowered : FullSsa.Program} {ft : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {End : Type} {ends : BeamcCore.Orch.PipelineEnds End} {eR e1 : End}
  {out0 : BeamcCore.Verify.encode.CompiledProgram}

/-- The instance's export table is the run's own output's. -/
theorem exportOf_inst (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (driver : DriverAgrees obj (Image.ofProgram out0)) (m f a : Nat) :
    (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf m f a =
      ((Image.ofProgram out0).entries m f a).map (BitVec.ofNat 64) := by
  obtain ⟨-, -, h1, -⟩ := enc.agrees
  obtain ⟨-, -, h2, -⟩ := driver
  show ((Image.ofProgram final).entries m f a).map (BitVec.ofNat 64) = _
  rw [← h1, h2]

/-- **An address the resolver finds** is not null, and is the x-entry of a function of term parameters that the lowered
program exports under the name. -/
theorem function_inst [CertMode mode] (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (driver : DriverAgrees obj (Image.ofProgram out0)) {runtime : Runtime World}
    (built : programExt (lowOf st) (linkExternal link) ft = some lowered)
    (names : runtime.atomNames = (alloc.vec.Vec.deref (lowOf st).atom_table).val)
    {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs E p t D W) {m f a : Nat} {v : BitVec 64}
    (found : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf
      m f a = some v) :
    v ≠ 0 ∧ ∃ g, g < st.mach.functions.val.length ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.funcAt v =
        some g ∧ m = (D g).lf.ssa.mod_atom.val ∧
      lowered.exports m f a = .function (baseOf (lowOf st) (D g).lf.ssa) ∧
      (D g).lf.ssa.param_types.val.length = a ∧ ∀ ty ∈ (D g).lf.ssa.param_types.val, ty = .Term := by
  rw [exportOf_inst enc driver, Option.map_eq_some_iff] at found
  obtain ⟨e, he, rfl⟩ := found
  obtain ⟨nz, ⟨r1, r2, r3, id⟩, hfind, lt, cf, hcf, hx⟩ := entry_row hfin he
  have lt : id.val < st.mach.functions.val.length := lt
  have hcf : out0.funcs.val[id.val]? = some cf := hcf
  obtain ⟨lowEx, exs⟩ := exports_low cs
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := cs.functionIds
  have hlf := (A.acc id.val lt).lf
  have row : (lowOf st).functions.val[id.val]? = some (D id.val).lf.ssa := by
    rw [hp_lowOf, List.getElem?_map, hlf]
    rfl
  have idv : (D id.val).lf.ssa.id = id := UScalar.eq_of_val_eq (ids _ _ row)
  have sel : (programLink (funIndex := none) (lowOf st)).exportId m f a = some id := by
    rw [exportId_eq_find, exs, hfind]
    rfl
  have callee := (baseOf_spec ids row).1
  rw [idv] at callee
  -- the row's arity is the entry block's parameter count
  have key := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  obtain ⟨b0, hb0, plen, terms⟩ := params_low cs hlf
  have lowIds : ∀ (g : Nat) (lf : BeamcCore.Mach.lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.id.val = g := by
    intro g lf hg
    refine ids g lf.ssa ?_
    rw [hp_lowOf, List.getElem?_map, hg]
    rfl
  have ar := CutExportArity.export_arity_of_cut h rfl lowIds (r1, r2, r3, id)
    (by rw [lowEx]; exact List.mem_of_find?_eq_some hfind) id.val _ b0 hlf idv hb0
  have ar : r3.val = b0.params.val.length := ar
  refine ⟨?_, id.val, lt, ?_, (export_mod cs sel hlf).symm, (exports_lowOf cs built names m f a id _ _ sel callee).1,
    by rw [plen, ← ar]; exact key.2, terms⟩
  · -- the address is `x`, which fits
    intro z
    have z1 := congrArg BitVec.toNat z
    have fits : e < 2 ^ 64 := by
      rw [← hx]
      scalar_tac
    simp only [BitVec.toNat_ofNat] at z1
    rw [Nat.mod_eq_of_lt fits] at z1
    exact nz (by simpa using z1)
  · refine enc.progOf.funcAt _ _ ?_
    obtain ⟨-, -, -, -, -, -, -, hfu, -⟩ := driver
    rw [hfu]
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf, hx]

/-- **A name that is not in the export table**, and is not BIF first, is undefined in the lowered program. -/
theorem missing_inst (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (driver : DriverAgrees obj (Image.ofProgram out0))
    (built : programExt (lowOf st) (linkExternal link) ft = some lowered) (exact_ : BifFirstExactN link link.names)
    {m f a : Nat} (notFirst : ¬ BifFirstN link.names m f a)
    (none_ : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf
      m f a = none) :
    lowered.exports m f a = .undefined := by
  rw [exportOf_inst enc driver, Option.map_eq_none_iff] at none_
  have hsel : (programLink (funIndex := none) (lowOf st)).exportId m f a = none := by
    rw [exportId_eq_find, (exports_low cs).2, Option.map_eq_none_iff]
    cases hfind : st.mach.exports.val.find? (fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a) with
    | none => rfl
    | some r =>
      exfalso
      have key := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      have im := (finish_checked_exports ends eR e1 st.mach .LinuxX86_64 true out0 hfin).1 r
        (List.mem_of_find?_eq_some hfind)
      rw [key.1.1, key.1.2, key.2, none_] at im
      cases im
  rw [programExt_exports_of_none built hsel]
  exact linkExternal_undefined (not_builtin_of_not_bifFirstN exact_ notFirst)

/-- **No function's x-entry is `0`.** -/
theorem funcAt_zero (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets) :
    (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.funcAt 0 =
      none := by
  show x86FuncAt out st.mach.functions.val.length 0 = none
  unfold x86FuncAt
  rw [dif_neg]
  rintro ⟨g, lt, e⟩
  exact xentry_ne_zero_of_certified enc.layout g lt (by simpa using e)

/-- **A lambda of the image** has at most 256 parameters, and the function at its x-entry is the lowered program's local
fun of that index. -/
theorem lambda_inst [CertMode mode] (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (linked : LinkedRowsChecked st.beam st.mach out0) (driver : DriverAgrees obj (Image.ofProgram out0))
    (lambdas : literals.lambda = obj.lambdaCode)
    (built : programExt (lowOf st) (linkExternal link) (some st.funIndex) = some lowered)
    {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs E p t D W) {m index arity n : Nat} {code : UInt64}
    (found : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      addrOf).prog.literals.lambda m index arity n = some code) :
    arity + n ≤ 256 ∧ ∀ g,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.modAtom g = m →
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.funIndexAt g =
        some index →
      g < st.mach.functions.val.length ∧ m = (D g).lf.ssa.mod_atom.val ∧
        lowered.funs m index = some ⟨baseOf (lowOf st) (D g).lf.ssa, ⟨arity, n⟩⟩ ∧
        (D g).lf.ssa.param_types.val.length = arity + n ∧ ∀ ty ∈ (D g).lf.ssa.param_types.val, ty = .Term := by
  obtain ⟨few, honly⟩ := ImageLambdas.lambda_lowered cs hfin linked driver enc.progOf lambdas built h found
  refine ⟨few, fun g hm hi => ?_⟩
  obtain ⟨lt, lf, hlf, facts⟩ := honly g hm hi
  rw [(A.acc g lt).lf] at hlf
  obtain rfl := Option.some.inj hlf
  exact ⟨lt, facts⟩

/-- **After a non-tail packed MFA resolver's `B_CALL_APPLY` barrier**: the check against `0`, then the block that
loads the non-value. -/
theorem packed_code {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    {rd : RunData} (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {f n : U32} (hop : c.op = .CallFunc f n) (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    {op : U32} {imm : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step (.Barrier op imm xs roots) ws))
    (hexp : op = mach_verify.segprod.B_CALL_APPLY) (noTramp : imm.val = []) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm', ops[c.pos.val + 1]? = some (.CmpRI r imm') ∧ imm'.bv.signExtend 64 = 0 := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hres, -, ⟨tramp, htr, himm⟩, -⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf e hexp
  have R := ((X.inv ci hci).lp j c hC).2
  have htr_false : tramp = false := by
    cases tramp
    · rfl
    · simp [noTramp] at himm
  subst htr_false
  have hres' : mach_verify.segprod.resolver_call_at c.pB (W g).mf c.pos = ok true := by
    rw [BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_call_at_congr
      (BeamcProofs.CertCheck.SegprodTrace.one_op_ext c.eq).rest]
    exact hres
  have hnt : mach_verify.segprod.resolver_tramp_at c.pB (W g).mf c.pos = ok false := by
    rw [← BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr
      (BeamcProofs.CertCheck.SegprodTrace.one_op_ext c.eq).rest]
    exact htr
  obtain ⟨l, _, o1, o2, -⟩ := resolver_ops hres'
  have hb : mach_verify.segprod.prop_block c.pB (W g).mf l = ok true := by
    rcases resolver_prop hres' o2 with hb | ht
    · exact hb
    · rw [hnt] at ht; exact absurd (Result.ok_injective ht) Bool.false_ne_true
  rw [prop_block_congr R] at hb
  rw [R.ri] at o1
  obtain ⟨a, bpcs, hl, hblen, hpc, hb0, hld, -⟩ := block_of F (F.jump _ l (.inr ⟨_, o2⟩)) hb
  have jpc : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 2) :: bpcs) :=
    propCode_cons hpc hb0 (.jcc o2 hl fun k' h' => F.uniq l _ _ h' hl)
      (fun c' l' h => by rw [hl] at h; cases h) (fun r' i' h => by rw [hl] at h; cases h) (by rw [o2]; simp)
  have hpc' : PropCode (wprog E p t mach'.functions.val.length D W rd).arch
      (wprog E p t mach'.functions.val.length D W rd).prog g (W g).mf.ops.val ((c.pos.val + 1) :: (c.pos.val + 2) :: bpcs) := by
    obtain ⟨p0, st, ⟨last, hlast, hr'⟩, cj, cc, once⟩ := jpc
    refine ⟨Nat.succ_pos _, ?_, ⟨last, by rw [List.getLast?_cons_cons]; exact hlast, hr'⟩, ?_, ?_, ?_⟩
    · rintro (_ | k) hk
      · exact .cmp o1 F.cret (.inr rfl)
      · exact st k (Nat.lt_of_succ_lt_succ hk)
    · rintro (_ | k) hk l' h'
      · exact ⟨_, _, o1⟩
      · exact cj k (Nat.lt_of_succ_lt_succ hk) l' h'
    · rintro (_ | k) hk r' i' h'
      · simp [o2] at h'
      · exact cc k (Nat.lt_of_succ_lt_succ hk) r' i' h'
    · rintro (_ | k) (_ | m) hk hm hkm f' f'' h' h''
      · exact absurd hkm (Nat.lt_irrefl 0)
      · simp [o1] at h'
      · exact absurd hkm (Nat.not_lt_zero _)
      · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f' f'' h' h''
  exact ⟨_, (c.pos.val + 1) :: (c.pos.val + 2) :: bpcs, by simp; omega, code, hpc', rfl,
    by obtain ⟨k, hk, hkle, d, w, hm⟩ := hld; exact ⟨k + 2, by simp; omega, Nat.zero_le _, d, w, by simpa using hm⟩,
    _, _, o1, rfl⟩

/-- **The StackMap rows after a non-tail packed MFA resolver's `B_CALL_APPLY` barrier and after its `CallInd` have
the same roots.** -/
theorem packed_rows {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {f n : U32} (hop : c.op = .CallFunc f n) (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    {op : U32} {imm : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step (.Barrier op imm xs roots) ws))
    (hexp : op = mach_verify.segprod.B_CALL_APPLY) :
    E.prog.stackRoots g (c.pos.val + 1) = E.prog.stackRoots g (c.pos.val + 4) := by
  have hmf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have code := ops_of L hmf
  have at_ : ∀ q, E.prog.opAt g q = (W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, code]
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hres, -⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf e hexp
  have R := ((X.inv ci hci).lp j c hC).2
  have hres' : mach_verify.segprod.resolver_call_at c.pB (W g).mf c.pos = ok true := by
    rw [BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_call_at_congr
      (BeamcProofs.CertCheck.SegprodTrace.one_op_ext c.eq).rest]
    exact hres
  obtain ⟨l, n1, -, -, o3⟩ := resolver_ops hres'
  have ⟨sp1, q, sp2, s1, hq, s2, same⟩ : ∃ sp1 q sp2,
      mach_verify.segprod.call_safepoint (W g).mf c.pos = ok sp1 ∧
      c.pos + 3#usize = ok q ∧
      mach_verify.segprod.call_safepoint (W g).mf q = ok sp2 ∧
      mach_verify.segprod.same_safepoint (W g).mf sp1 sp2 = ok true := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, hbr⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf e
    rcases hbr with ⟨hb, -⟩ | ⟨-, -, -, -, hpe, -⟩
    · rw [hexp] at hb
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hb
      cases hb
    · exact (BeamcProofs.RouteB.Checker.GuardPreRun.packed_export_call_info hpe).2.2.2.2.2.2.1
  obtain ⟨b1, b2, eqr⟩ := same_safepoint_roots same
  have named : ∀ {k : Nat} {op' : beamc_core.mach.MachOp} {sp : U32}, (W g).mf.ops.val[k]? = some op' →
      mach_verify.cert.collecting_safepoint op' = ok (some sp) → sp ≠ opt_verify.seg.NONE := by
    intro k op' sp ho hs e'
    obtain ⟨_, h1, -⟩ := st.rowNamed (progIn_of L) g k op' sp ((at_ k).trans ho) hs
    exact h1 (by rw [e']; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have read : ∀ {q' : Usize} {op' : beamc_core.mach.MachOp} {sp sp' : U32}, (W g).mf.ops.val[q'.val]? = some op' →
      (∃ s, op' = .CallRt s sp' ∨ (∃ r, op' = .CallInd r sp') ∨ (∃ f', op' = .CallFunc f' sp')) →
      mach_verify.segprod.call_safepoint (W g).mf q' = ok sp → sp = sp' := by
    intro q' op' sp sp' ho hs h
    have hlt := (List.getElem?_eq_some_iff.mp ho).1
    unfold mach_verify.segprod.call_safepoint at h
    try dsimp only at h
    split at h
    · rename_i hge
      have hge' : (alloc.vec.Vec.len (W g).mf.ops).val ≤ q'.val := hge
      simp [alloc.vec.Vec.len] at hge'
      omega
    · obtain ⟨op'', hop', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (BeamcProofs.RouteB.E2.vidx_some hop').symm.trans ho
      rcases hs with ⟨s, rfl | ⟨r, rfl⟩ | ⟨f', rfl⟩⟩ <;> exact (Result.ok_injective h).symm
  have o0 : (W g).mf.ops.val[c.pos.val]? = some (.CallFunc f n) := c.atOp.trans (congrArg some hop)
  have hqv : q.val = c.pos.val + 3 := by
    have := UScalar.add_equiv c.pos 3#usize; rw [hq] at this; simpa using this.2.1
  have o3' : (W g).mf.ops.val[q.val]? = some (.CallInd c.pB.ri.cret n1) := by
    rw [hqv]; exact o3
  obtain rfl := read o0 ⟨.Yield, .inr (.inr ⟨_, rfl⟩)⟩ s1
  obtain rfl := read o3' ⟨.Yield, .inr (.inl ⟨_, rfl⟩)⟩ s2
  have r1 := CallStackRoots.stackRoots_call L.roots hmf s1 (named o0 rfl) b1
  have r2 := CallStackRoots.stackRoots_call L.roots hmf s2 (named o3' rfl) b2
  rw [hqv] at r2
  exact r1.trans ((congrArg (fun rs => some (rs.filterMap
    (BeamcProofs.Sim.F0.CertBridge.rootAbs MachEv.Arch.x86.csrs))) eqr).trans r2.symm)

/-- **`ApplyLink` at a finished encoding of a certified run** (TAIL-APPLY-RUN), under the loader's names. -/
theorem applyLink_inst [CertMode mode] (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (linked : LinkedRowsChecked st.beam st.mach out0) (driver : DriverAgrees obj (Image.ofProgram out0))
    (lambdas : literals.lambda = obj.lambdaCode) {runtime : Runtime World}
    (built : programExt (lowOf st) (linkExternal link) (some st.funIndex) = some lowered)
    (loads : link.names = obj.atoms) (bifTable : BifFirstExactN link link.names) (interned : RuntimeAtomsAgree link.names runtime)
    {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs
      (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
        runtime lowered st addrOf) (lowOf st) (some st.funIndex) D W)
    (U : UlensOk (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog
      rd.ulens) :
    ApplyLink (wprog (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        addrOf) runtime lowered st addrOf) (lowOf st) (some st.funIndex) st.mach.functions.val.length D W rd)
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf := by
  -- the loader's names are the selected program's, so the lowered program's
  have names := atomsOf_layout enc.layout enc.agrees enc.atoms loads
  have eqs := atomsEq_of_compileSpec cs CertMode.certified
  have lowNames : (alloc.vec.Vec.deref (lowOf st).atom_table).val = link.names := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, names]
    exact (eqs.1.trans eqs.2.1).symm
  have found := fun {m f a : Nat} {v : BitVec 64} => function_inst (m := m) (f := f) (a := a) (v := v) cs enc hfin
    driver built ((RuntimeAtomsAgree.names interned).trans lowNames.symm) h A
  have atoms : ∀ n, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      addrOf).prog.atomName n = st.mach.atom_table.val.getD n "" :=
    (instX86_vals (st := st) (img := Image.ofProgram final) (out := out) (w := w) (addrs := steps)
      (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := addrOf)
      (by funext k; unfold directBifKey; rw [atomsOf_layout enc.layout enc.agrees enc.atoms rfl])).atomName
  refine ⟨fun m f a v hv => (found hv).1, fun m f a v _ hv => ?_, fun m f a _ hn notFirst => ?_,
    isApply_eq_of_table atoms ((RuntimeAtomsAgree.names interned).trans names), funcAt_zero enc,
    fun m index arity n code hl => ?_,
    fun g hg ci j cl hC n hop => ?_, fun g hg ci j cl hC n hop nT =>
      apply_rows (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop nT,
    fun g hg ci j cl hC n hop => ?_, fun g hg ci j cl hC n hop nT =>
      applyFun_rows (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop nT,
    fun g hg ci j cl hC f n hop hf op imm xs roots ws hr hexp noTramp => ?_,
    fun g hg ci j cl hC f n hop hf op imm xs roots ws hr hexp =>
      packed_rows (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop hf hr hexp⟩
  · obtain ⟨-, g, lt, at_, hm, hx, len, terms⟩ := found hv
    exact ⟨g, lt, at_, hm, hx, len, terms⟩
  · refine missing_inst cs enc hfin driver built bifTable ?_ hn
    rw [names]
    exact notFirst
  · obtain ⟨few, honly⟩ := lambda_inst cs enc hfin linked driver lambdas built h A hl
    exact ⟨few, fun _ g _ hm hi => honly g hm hi⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ :=
      apply_code (rd := rd) (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop
    exact ⟨ops, pcs, U g ops _ h2 h3.1 (by omega), h2, h3, h4, h5, h6⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ :=
      applyFun_code (rd := rd) (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop
    exact ⟨ops, pcs, U g ops _ h2 h3.1 (by omega), h2, h3, h4, h5, h6⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ :=
      packed_code (rd := rd) (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop hf hr hexp noTramp
    exact ⟨ops, pcs, U g ops _ h2 h3.1 (by omega), h2, h3, h4, h5, h6⟩

end

end BeamcProofs.Top.ApplyLinkOf
