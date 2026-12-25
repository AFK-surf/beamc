import BeamcProofs.RouteB.E2.T14MakeFunCall

/-!
# A `MakeFun` call's argument registers (GUARD-PRE's `makeFun`; LV)

`t14_makeFun_call` says what an accepted `CallRt MakeFun` returned once its row holds. `makeFun_regs` is the half that
does not need the row: on every straight run into the call the three argument registers hold the callee's x-entry, the
closure's arity and its capture count. The row's domain (`RowSem.pre .makeFun`) asks for them before the step is known
to exist: `RouteB/Checker/MakeFunPreRun.lean`, over `Top.CutMakeFun.makeFunLinked_wprog`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String}
  {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp sp' : Std.I64} {start : Std.Usize}
  {on_path on' : alloc.vec.Vec Std.U32} {first prev first' prev' : Std.U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : mach_verify.segprod.Op}

/-- **The argument registers of a `CallRt MakeFun` the producer accepted**: its barrier is `[f]` on `xreg_words n`, and
on every straight run into the call from the ops the producer read, argument 1 is `f`'s x-entry symbol, argument 2 is
`f`'s parameter count less `n`, and argument 3 is `n`. -/
theorem makeFun_regs {safepoint} {t : BeamcCore.Opt.Target} {arch : Arch}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok p.ri)
    (args : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t) :
    ∃ (f : Std.U32) (n : Std.U64) (np fv : Std.U32) (j : Nat), j < pos.val ∧
      Straight mf.ops.val j pos.val ∧ sigs.val[f.val]? = some (np, fv) ∧ n.val ≤ 65535 ∧
      (∃ words ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) = ok (.Ok words, ar1) ∧
        ∃ ws roots imm, imm.val = [UScalar.cast .U64 f] ∧
          o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm words roots) ws) ∧
      ∀ st : Nat → MState, LineRun mf.ops.val st j pos.val →
        arch.arg (st pos.val) 1 = (st pos.val).env.syms (.XEntry f) ∧
        (arch.arg (st pos.val) 2).toNat = np.val - n.val ∧ (arch.arg (st pos.val) 3).toNat = n.val := by
  obtain ⟨-, -, a1, f, ha1, hf, a3, n, ha3, hn, n16, a2, k, ha2, hk, np, fv, hsig, -, hkv, words, ar1,
    hx, ws, roots, imm, himm, ho⟩ := t14_makeFun h
  obtain ⟨j1, hj1, s1, v1⟩ := xentry_before_value hf
  obtain ⟨j2, hj2, s2, v2⟩ := const_before_value_straight hk
  obtain ⟨j3, hj3, s3, v3⟩ := count_before_value_straight hn
  have hs : Straight mf.ops.val (min j1 (min j2 j3)) pos.val := by
    rcases min_choice j1 (min j2 j3) with e | e
    · rw [e]; exact s1
    · rw [e]
      rcases min_choice j2 j3 with e | e
      · rw [e]; exact s2
      · rw [e]; exact s3
  refine ⟨f, n, np, fv, min j1 (min j2 j3), by omega, hs, hsig, n16,
    ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, fun st run => ?_⟩
  have g1 := (arg_of_ri (st pos.val) ri args ha1).trans (v1 st (run.mono (by omega)))
  have g2 := (arg_of_ri (st pos.val) ri args ha2).trans (v2 st (run.mono (by omega)))
  have g3 := (arg_of_ri (st pos.val) ri args ha3).trans (v3 st (run.mono (by omega)))
  exact ⟨g1, by rw [g2, ← hkv]; rfl, by rw [g3]; rfl⟩

end BeamcProofs.RouteB.E2
