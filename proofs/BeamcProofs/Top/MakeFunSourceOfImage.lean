import BeamcProofs.Top.MakeFunLinkOfImage
import BeamcProofs.Top.LiftMakeFunLink
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.CertCheck.XregWrites

/-!
# The source function of a compiled `MakeFun` (`MAKEFUN-CALL-RUN` (b), the static half)

`RouteB.E2.MakeFunSource` says which source function the callee `f` of a `CallRt MakeFun` is. Here every
field follows from what a certified compile run checked, for the source program of the lowered functions
(`lowOf st`, the walk's) and the run's FunT table (`Stages.funIndex`).

* `lowered_conv`: certified lowering keeps each function's calling convention.
* `funIndex_unique`: a FunT index names one function of its module (the decoder's distinct indices).
* `site_lookback`: at a call with a site (`closure_rows::make_fun_site`, the ops right before it), the
  producer's look-backs (`segprod::xentry_before` / `count_before`) read the site's callee and capture
  count. No register needs to differ from another: every op of the site writes its own register, so a
  look-back that found something found it there.
* `makeFunSource_of_op`: `MakeFunSource` for every `CallRt MakeFun` of a certified run.
* `makeFun_compiled`: for a `CallRt MakeFun` the producer accepted, `t14_makeFun_source` with its
  `MakeFunSource` discharged.

Not here (the walk's, LV): that the source instruction the walk stands at is the `MakeFun d f free` of
this barrier, and that the run into the call is a `LineRun`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.MakeFunSourceOfImage

open BeamcProofs.Spec BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.ImageFuns
open BeamcProofs.Top.MakeFunLinkOfImage
open BeamcProofs.RouteB.E2
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## Lowering keeps the calling convention -/

section Conv
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Sim.SsaToMach
open BeamcProofs.Sim.SsaToMach.LowerRtProgram BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

/-- Certified lowering of one function keeps its calling convention (`certified_header` for `conv`). -/
theorem certified_conv {f : ssa.SsaFunction} {all : U32} {mode : U64} {lf : lower_rt.LowFunction}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) :
    lf.ssa.conv = f.conv := by
  obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert run
  have e : lf.ssa.conv = g0.conv :=
    congrArg (fun h => h.conv) (certified_function_shape inserted rebuilt).1
  rcases cs with ⟨-, rfl⟩ | ⟨-, -, -, -, hsplit⟩
  · exact e
  · obtain ⟨-, -, -, -, c, -⟩ := LowerRtSplitWide.Outer.split_checked_spec hsplit
    exact e.trans c

/-- Certified lowering keeps each function's calling convention at its row. -/
theorem lowered_conv {p : ssa.SsaProgram} {target : Target} {mode : U64} {low : lower_rt.LowProgram}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low)) {i : Nat}
    {f : ssa.SsaFunction} {lf : lower_rt.LowFunction} (hf : p.functions.val[i]? = some f)
    (hlf : low.functions.val[i]? = some lf) : lf.ssa.conv = f.conv := by
  obtain ⟨_, _, -, each⟩ := lower_program_functions run
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hlf
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  exact certified_conv cert (each i hi hp)

end Conv

/-! ## A FunT index names one function of its module -/

section Unique
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftFunIndex (funIndexOf_some)
open private decodedMember from BeamcProofs.Top.MakeFunLinkOfImage

/-- **The run's FunT table names one function per index of a module**: the decoder refuses a module
with two FunT entries of one index. -/
theorem funIndex_unique {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {mod id id' k n : Nat} (key : st.funIndex mod id = some (k, n))
    (keyed : (st.funIndex mod id').map Prod.fst = some k) : id' = id := by
  obtain ⟨plan, prepared, planProg, -, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  rw [Stages.funIndex_of_prepared prepared] at key keyed
  obtain ⟨j, M, mc, atK, hmc, firstK, fe, entry, callee, named, hcallee, hfeI, -⟩ := funIndexOf_some key
  have atK' := atK
  rw [List.getElem?_zip_eq_some, planProg] at atK'
  have mMem := List.mem_of_getElem? atK'.1
  obtain ⟨bytes, d, hd, rfl⟩ :=
    decodedMember spec.decoded M (by rw [← spec.program]; exact mMem)
  obtain ⟨indicesDistinct, -⟩ := DecodeProj.funs_unique_of_decoded hd
  have same := LiftMakeFunLink.funIndexOf_unique atK firstK indicesDistinct entry named
    (id := id') (by rw [hmc, keyed, hfeI])
  rw [same, hcallee]

end Unique

/-! ## The site and the look-backs read the same callee and capture count -/

section LookBack
open BeamcCore.CertCheck
open beamc_core.mach (MachOp)

private theorem sub_val {a b c : Std.Usize} (h : a - b = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

private theorem slice_at {α} {v : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := BeamcProofs.CertCheck.Samples.sidx_ok h
  rw [e]; exact List.getElem?_eq_getElem hi

private theorem array_at {α} {n : Std.Usize} {v : Array α n} {i : Std.Usize} {x : α}
    (h : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    exact hy

theorem xentry_load_some {op : MachOp} {r : Std.U8} {g : Std.U32}
    (h : BeamcCore.Orch.closure_rows.xentry_load op r = ok g)
    (hne : g ≠ BeamcCore.Orch.closure_rows.NO_COUNT) : op = .LeaSym r (.XEntry g) := by
  unfold BeamcCore.Orch.closure_rows.xentry_load at h
  split at h
  all_goals first
    | exact absurd (Result.ok_injective h).symm hne
    | skip
  split at h
  all_goals first
    | exact absurd (Result.ok_injective h).symm hne
    | skip
  split at h
  · rename_i e
    cases Result.ok_injective h
    rw [e]
  · exact absurd (Result.ok_injective h).symm hne

theorem imm_load_some {op : MachOp} {r : Std.U8} {k : Std.U32}
    (h : BeamcCore.Orch.closure_rows.imm_load op r = ok (some k)) :
    ∃ imm : Std.U64, op = .MovRI r imm ∧ imm.val = k.val := by
  unfold BeamcCore.Orch.closure_rows.imm_load at h
  split at h
  all_goals first
    | exact absurd (Result.ok_injective h) (by simp)
    | skip
  rename_i dst imm
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨rfl, hlt⟩ := c
    simp only [lift, bind_ok] at h
    cases Option.some.inj (Result.ok_injective h)
    refine ⟨imm, rfl, ?_⟩
    symm
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  · exact absurd (Result.ok_injective h) (by simp)

theorem reg_copy_true {op : MachOp} {d s : Std.U8}
    (h : BeamcCore.Orch.closure_rows.reg_copy op d s = ok true) : op = .MovRR d s := by
  cases op
  case MovRR d' s' =>
    have c : (decide (d' = d) && decide (s' = s)) = true := Result.ok_injective h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
    rw [c.1, c.2]
  all_goals exact absurd (Result.ok_injective (show ok false = ok true from h)) Bool.false_ne_true

/-- **What a site is**: the three argument loads right before the call, the capture count an immediate or
a copy of the arity register. -/
theorem site_loads {ops : Slice MachOp} {k : Std.Usize} {args : Std.U8 × Std.U8 × Std.U8}
    {f u n : Std.U32}
    (h : BeamcCore.Orch.closure_rows.make_fun_site ops k args = ok (some (f, u, n))) :
    3 ≤ k.val ∧ ops.val[k.val - 3]? = some (.LeaSym args.1 (.XEntry f)) ∧
      (∃ iu : Std.U64, ops.val[k.val - 2]? = some (.MovRI args.2.1 iu) ∧ iu.val = u.val) ∧
      ((∃ im : Std.U64, ops.val[k.val - 1]? = some (.MovRI args.2.2 im) ∧ im.val = n.val) ∨
        (ops.val[k.val - 1]? = some (.MovRR args.2.2 args.2.1) ∧ n = u)) := by
  obtain ⟨code, arity, free⟩ := args
  unfold BeamcCore.Orch.closure_rows.make_fun_site at h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i hk
  have hk3 : 3 ≤ k.val := by scalar_tac
  try dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨callee, hcallee, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨user, huser, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi : i.val = k.val - 3 := by have := sub_val hi; simp at this; omega
  have vi1 : i1.val = k.val - 2 := by have := sub_val hi1; simp at this; omega
  have a0 := slice_at hmo
  have a1 := slice_at hmo1
  rw [vi] at a0
  rw [vi1] at a1
  cases user with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some user1 =>
    try dsimp only at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
    have vi2 : i2.val = k.val - 1 := by have := sub_val hi2; simp at this; omega
    have a2 := slice_at hmo2
    rw [vi2] at a2
    cases count with
    | none => exact absurd (Result.ok_injective h) (by simp)
    | some n1 =>
      try dsimp only at h
      split at h
      · exact absurd (Result.ok_injective h) (by simp)
      rename_i hne
      have e := Option.some.inj (Result.ok_injective h)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have l0 := xentry_load_some hcallee hne
      obtain ⟨iu, l1, hiu⟩ := imm_load_some huser
      subst l0; subst l1
      refine ⟨hk3, a0, ⟨iu, a1, hiu⟩, ?_⟩
      cases o with
      | some m =>
        try dsimp only at hcount
        cases Option.some.inj (Result.ok_injective hcount)
        obtain ⟨im, l2, him⟩ := imm_load_some ho
        subst l2
        exact Or.inl ⟨im, a2, him⟩
      | none =>
        try dsimp only at hcount
        obtain ⟨mo3, hmo3, hcount⟩ := (bind_eq_ok _ _ _).mp hcount
        obtain ⟨b, hb, hcount⟩ := (bind_eq_ok _ _ _).mp hcount
        cases b with
        | false => exact absurd (Result.ok_injective hcount) (by simp)
        | true =>
          simp only [↓reduceIte] at hcount
          cases Option.some.inj (Result.ok_injective hcount)
          have a3 := slice_at hmo3
          rw [vi2] at a3
          rw [reg_copy_true hb] at a3
          exact Or.inr ⟨a3, rfl⟩

/-- A look-back stops at a writer: what it found is not before one. -/
private theorem writer_le {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8} {j q pos : Nat}
    {op : MachOp} (nw : NoWriter mf r (j + 1) pos) (hq : q < pos) (hop : mf.ops.val[q]? = some op)
    (hw : mach_verify.segprod.may_write op r = ok true) : q ≤ j := by
  by_contra hlt
  obtain ⟨op', hop', hw'⟩ := nw q (by omega) hq
  rw [hop] at hop'
  cases Option.some.inj hop'
  rw [hw] at hw'
  cases Result.ok_injective hw'

/-- **The site and the look-backs agree**: at a call with a site naming callee `f` and capture count `n`,
`xentry_before` on the code register finds nothing but `f`, and `count_before` on the count register
nothing but `n`. -/
theorem site_lookback {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    {args : Std.U8 × Std.U8 × Std.U8} {f u n f' : Std.U32} {n' : Std.U64}
    (site : BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref mf.ops) pos args =
      ok (some (f, u, n)))
    (hf : mach_verify.segprod.xentry_before mf pos args.1 = ok (some f'))
    (hn : mach_verify.segprod.count_before mf pos args.2.2 = ok (some n')) :
    f' = f ∧ n'.val = n.val := by
  obtain ⟨h3, l0, ⟨iu, l1, hiu⟩, l2⟩ := site_loads site
  rw [FunIndexTableSem.deref_val] at l0 l1 l2
  constructor
  · obtain ⟨j, hj, hop, nw⟩ := xentry_before_sound hf
    have hle := writer_le nw (by omega) l0 (by simp [mach_verify.segprod.may_write])
    have cases3 : j = pos.val - 3 ∨ j = pos.val - 2 ∨ j = pos.val - 1 := by omega
    rcases cases3 with rfl | rfl | rfl
    · rw [l0] at hop
      simp only [Option.some.injEq, MachOp.LeaSym.injEq, beamc_core.mach.SymRef.XEntry.injEq] at hop
      exact hop.2.symm
    · rw [l1] at hop; cases hop
    · rcases l2 with ⟨im, l2, -⟩ | ⟨l2, -⟩ <;> (rw [l2] at hop; cases hop)
  · rcases count_before_some hn with hn | ⟨q, s, hq, hcp, hn⟩
    swap
    · -- the count is a copy of the arity register, and the site read the same copy
      rw [show q.val = pos.val - 1 by omega] at hcp
      rcases l2 with ⟨im, l2, -⟩ | ⟨l2, rfl⟩
      · rw [l2] at hcp; cases hcp
      · rw [l2] at hcp
        simp only [Option.some.injEq, MachOp.MovRR.injEq, true_and] at hcp
        subst hcp
        obtain ⟨j, hj, hop, nw⟩ := const_before_sound hn
        have hle := writer_le nw (by omega) l1 (by simp [mach_verify.segprod.may_write])
        obtain rfl : j = pos.val - 2 := by omega
        rw [l1] at hop
        simp only [Option.some.injEq, MachOp.MovRI.injEq, true_and] at hop
        rw [← hop, hiu]
    obtain ⟨j, hj, hop, nw⟩ := const_before_sound hn
    rcases l2 with ⟨im, l2, him⟩ | ⟨l2, -⟩
    · have hle := writer_le nw (by omega) l2 (by simp [mach_verify.segprod.may_write])
      obtain rfl : j = pos.val - 1 := by omega
      rw [l2] at hop
      simp only [Option.some.injEq, MachOp.MovRI.injEq, true_and] at hop
      rw [← hop, him]
    · have hle := writer_le nw (by omega) l2 (by simp [mach_verify.segprod.may_write])
      obtain rfl : j = pos.val - 1 := by omega
      rw [l2] at hop; cases hop

/-- The registers the site reads are the target's argument registers 1, 2, 3. -/
theorem make_fun_args_regs {t : BeamcCore.Opt.Target} {args : Std.U8 × Std.U8 × Std.U8}
    (h : BeamcCore.Orch.closure_rows.make_fun_args t = ok args) :
    (BeamcProofs.CertCheck.CutArgLoc.regArgs t)[1]? = some args.1.val ∧
      (BeamcProofs.CertCheck.CutArgLoc.regArgs t)[2]? = some args.2.1.val ∧
      (BeamcProofs.CertCheck.CutArgLoc.regArgs t)[3]? = some args.2.2.val := by
  unfold BeamcCore.Orch.closure_rows.make_fun_args at h
  cases t <;> dsimp only at h <;>
    (obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
     obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
     obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
     cases Result.ok_injective h
     have a := array_at hi
     have b := array_at hi1
     have c := array_at hi2
     simp [BeamcCore.Orch.mach.X86_ARGS, BeamcCore.Orch.mach.A64_ARGS, Array.make] at a b c
     subst a; subst b; subst c
     simp [BeamcProofs.CertCheck.CutArgLoc.regArgs])

/-- The producer's argument register `i` is the target's. -/
theorem ri_arg {t : BeamcCore.Opt.Target} {rg : mach_verify.segprod.Regs} {i : Nat} {r : Std.U8}
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok rg)
    (h : rg.args.val[i]? = some r) :
    (BeamcProofs.CertCheck.CutArgLoc.regArgs t)[i]? = some r.val := by
  obtain ⟨ri, hri, hrg⟩ := hri
  rw [(BeamcProofs.CertCheck.SegprodGcSite.regs_of_fields hrg).1] at h
  rw [← BeamcProofs.CertCheck.CutArgLoc.reg_info_args hri, List.getElem?_map, h]; rfl

end LookBack

/-! ## `MakeFunSource` of a compiled `MakeFun` -/

/-- **The source function of every `CallRt MakeFun` of a certified run** (`MAKEFUN-CALL-RUN` (b), the
static half): the site's callee `f` is function `f` of the lowered program, verified, and with the run's
FunT table and the site's capture count `n` it is a `MakeFunSource`. The premises are those of
`makeFunLink_of_op`. -/
theorem makeFunSource_of_op {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {W : Type} {arch : Arch} {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode) {caller : Nat}
    (syms : ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf →
      (prog.consts caller).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {pf : BeamcCore.Mach.mach.PhysMachFunction} {j : Std.Usize} {safepoint : Std.U32}
    (hpf : st.mach.functions.val[caller]? = some pf)
    (hop : pf.ops.val[j.val]? = some (.CallRt .MakeFun safepoint)) :
    ∃ (args : Std.U8 × Std.U8 × Std.U8) (f u n : Std.U32)
      (lf : BeamcCore.Mach.lower_rt.LowFunction) (k : Nat),
      BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) j args =
        ok (some (f, u, n)) ∧
      st.low.functions.val[f.val]? = some lf ∧
      BeamcCore.Opt.ssa.verify.verify_code lf.ssa = ok 0#u8 ∧
      n.val ≤ lf.ssa.param_types.val.length ∧
      MakeFunSource prog caller f.val (lowOf st) st.funIndex lf.ssa lf.ssa.id k n.val := by
  have certified := CertMode.certified (mode := bm)
  obtain ⟨args, f, u, n, mf, hargs, hsite, -, -, hmc⟩ :=
    machClosure_of_makeFun ends eR e1 st.mach target true out hfin hpf hop
  obtain ⟨g, -, -, -, hg, -, -, hboxed, -⟩ := closure_params spec hfin linked hmc
  obtain ⟨args', f', u', n', g', lf, k, hargs', hsite', hg', hlf, hid, hmod, hpar, key, hle, hu, link⟩ :=
    makeFunLink_of_op spec hfin linked driver image lambdas syms hpf hop
  rw [hargs] at hargs'
  cases Result.ok_injective hargs'
  rw [hsite] at hsite'
  have e := Option.some.inj (Result.ok_injective hsite')
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [hg] at hg'
  cases Option.some.inj hg'
  have opt := spec.optimized
  simp only [OptimizeStep, certified, ↓reduceIte] at opt
  have hconv := lowered_conv (CertMode.lowerRt (mode := bm)) spec.lowered
    (by rw [opt.2]; exact hg) hlf
  rw [← hmod] at key link
  refine ⟨args, f, u, n, lf, k, hargs, hsite, hlf, CutEntryTerms.recheck_code (spec.rechecked certified)
    f.val lf hlf, by rw [hpar]; exact hle, ?_⟩
  exact {
    func := hid
    row := by rw [lowOf_functions, hid, List.getElem?_map, hlf]; rfl
    same := rfl
    key := by rw [hid]; exact key
    unique := fun g' _ _ keyed => by rw [hid]; exact funIndex_unique spec key keyed
    boxed := hconv.trans hboxed
    link := by rw [hpar, ← hu]; exact link }

/-- **T14-MAKEFUN on a certified run**: a `CallRt MakeFun` of the run's program that the producer accepted
returns the closure the source's `MakeFun d f free` builds, `f` the callee of its barrier. It is
`t14_makeFun_source` with `MakeFunSource` discharged; `src` is what `check_program_cut` gives
(`sigsOf_loop0`). -/
theorem makeFun_compiled {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {W : Type} {arch : Arch} {abi : Abi} {runtime : Runtime W} {obj : Image}
    (driver : DriverAgrees obj (Image.ofProgram out))
    {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode) {caller : Nat}
    (syms : ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf →
      (prog.consts caller).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {pf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {safepoint : Std.U32}
    (hpf : st.mach.functions.val[caller]? = some pf)
    (hop : pf.ops.val[pos.val]? = some (.CallRt .MakeFun safepoint))
    {q q' : BeamcCore.CertCheck.mach_verify.segprod.Prod}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp sp' : Std.I64} {start : Std.Usize}
    {on_path on' : alloc.vec.Vec Std.U32} {first prev first' prev' : Std.U32}
    {sub sub' : alloc.vec.Vec BeamcCore.CertCheck.mach_verify.segprod.Task}
    {o : BeamcCore.CertCheck.mach_verify.segprod.Op}
    (accepted : BeamcCore.CertCheck.mach_verify.segprod.one_op q pf sigs atoms ar
      (.CallRt .MakeFun safepoint) pos sp start on_path first prev sub =
        ok (.Ok o, q', ar', sp', on', first', prev', sub'))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
      BeamcCore.CertCheck.mach_verify.segprod.regs_of ri = ok q.ri)
    (cargs : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs target)
    (src : SigsOf st.low.functions.val sigs.val) :
    ∃ (f : Std.U32) (n : Std.U64) (j k : Nat) (lf : BeamcCore.Mach.lower_rt.LowFunction), j < pos.val ∧
      Straight pf.ops.val j pos.val ∧
      (∃ words ar1, BeamcCore.CertCheck.mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) =
          ok (.Ok words, ar1) ∧
        ∃ ws roots imm, imm.val = [UScalar.cast .U64 f] ∧
          o = .Step (.Barrier BeamcCore.CertCheck.mach_verify.linear.table.BAR_MAKE_FUN imm words roots)
            ws) ∧
      st.low.functions.val[f.val]? = some lf ∧
      MakeFunSource prog caller f.val (lowOf st) st.funIndex lf.ssa lf.ssa.id k n.val ∧
      ∀ (fs : BeamcCore.Opt.ssa.SsaFunction) (base : Nat) (entry : List BeamcCore.Opt.ssa.ValId)
        (d : BeamcCore.Opt.ssa.ValId) (free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
        free.val.length = n.val →
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr fs base entry (.MakeFun d lf.ssa.id free)
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (lowOf st) (some st.funIndex)) =
          some (.prim ⟨.makeFun (.local lf.ssa.mod_atom.val k (lf.ssa.param_types.val.length - n.val)),
            free.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry),
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d], none⟩) ∧
        ∀ (ms : Nat → MState) (s s' : State W) (tr : Trace) (w₁ : W),
          LineRun pf.ops.val ms j pos.val → s.m = ms pos.val → s.m.env = prog.consts caller →
          RowSem.holds arch abi prog runtime .makeFun s tr w₁ s' →
          tr = [] ∧ w₁ = s.proc.world ∧ ∃ caps, caps.length = free.val.length ∧
            ArgsRepr (heapView arch prog s) ((List.range n.val).map (fun i => xWord abi s i)) caps ∧
            FullRepr (heapView arch prog s') (s'.m.regs arch.retReg)
              (.fn (.local lf.ssa.mod_atom.val k (lf.ssa.param_types.val.length - n.val)) caps) := by
  obtain ⟨args, fs0, us, ns, lf, k, hargs, hsite, hlf, ver, -, ms⟩ :=
    makeFunSource_of_op spec hfin linked driver image lambdas syms hpf hop
  obtain ⟨g1, -, g3⟩ := make_fun_args_regs hargs
  -- what the producer's look-backs read is the site's
  obtain ⟨-, -, a1, f0, ha1, hf0, a3, n0, ha3, hn0, hn0le, -, -, -, -, -, -, -, -, -, words0, ar0, hx0,
    ws0, roots0, imm0, himm0, ho0⟩ := t14_makeFun accepted
  have ea1 : a1 = args.1 := by
    have h := ri_arg ri ha1
    rw [g1] at h
    exact UScalar.eq_of_val_eq (Option.some.inj h).symm
  have ea3 : a3 = args.2.2 := by
    have h := ri_arg ri ha3
    rw [g3] at h
    exact UScalar.eq_of_val_eq (Option.some.inj h).symm
  subst ea1; subst ea3
  obtain ⟨ef, en⟩ := site_lookback hsite hf0 hn0
  subst ef
  -- and the barrier's
  obtain ⟨f, n, j, hj, hn32, hst, ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, main⟩ :=
    t14_makeFun_source (abi := abi) (prog := prog) (runtime := runtime) accepted ri cargs src
  have eo := ho0.symm.trans ho
  simp only [BeamcCore.CertCheck.mach_verify.segprod.Op.Step.injEq,
    BeamcCore.CertCheck.opt_verify.seg.StepKind.Barrier.injEq] at eo
  obtain ⟨⟨-, eimm, ewords, -⟩, -⟩ := eo
  have ef : f0 = f := by
    rw [eimm, himm] at himm0
    have h := congrArg (·.val) (List.cons.inj himm0).1
    simp only [u32_u64_val] at h
    exact UScalar.eq_of_val_eq h.symm
  subst ef
  have en' : n.val = ns.val := by
    have l0 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx0).1
    have l1 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1
    rw [ewords] at l0
    rw [u64_u32_val n0 hn0le] at l0
    have c : (UScalar.cast .U32 n).val = n.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    rw [c] at l1
    omega
  rw [← en'] at ms
  refine ⟨f0, n, j, k, lf, hj, hst, ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, hlf, ms, ?_⟩
  intro fs base entry d free hfree
  exact main (lowOf st) st.funIndex lf lf.ssa.id caller k fs base entry d free hlf ver ms hfree

end BeamcProofs.Top.MakeFunSourceOfImage
