import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.ScalarEval
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.AbiReal

/-!
# The entry location of a BEAM argument (`cut_arg_loc`; BOOT-ARGS-CTXWORDS, G7)

The one definition of where argument `j` of a compiled function sits at its entry, shared by the
boot (`bootAt_cut`, BOOT-ARGS-CTXWORDS) and the native hop's entry stub and exports:
register `cArgs[j]` for `j < |cArgs|`, else the process context's x-register word at byte
offset `CTX_OFF_X_REGS + 8 (j - |cArgs|)` (`certcheck_mach.rs` `cut_arg_loc` / `cut_abi`).

`cut_abi_arg_locs`: the `Abi` that `cut_abi` builds for `nparams` parameters (within
`cut_args_fit`) has exactly these locations, argument by argument. `regArgs` is the target's
argument registers (`mach::reg_info`), the `MachEv` arch's `cArgs` (`regArgs_x86`, `regArgs_a64`).
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 1000000

namespace BeamcProofs.CertCheck.CutArgLoc

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.Samples (sidx_ok)

/-- The byte offset of x-register word 0 in the process context (`abi::CTX_OFF_X_REGS`). -/
def ctxOffXRegs : Nat := 104

theorem ctxOffXRegs_eq : (abi.CTX_OFF_X_REGS).val = (ctxOffXRegs : Int) := by
  unfold abi.CTX_OFF_X_REGS ctxOffXRegs; rfl

/-- Where an argument sits at the entry. -/
inductive ArgLoc where
  | reg (r : Nat)
  | ctx (off : Nat)
  deriving DecidableEq, Repr

/-- **The entry location of argument `j`** (`cut_arg_loc`). -/
def argLoc (cArgs : List Nat) (j : Nat) : ArgLoc :=
  if j < cArgs.length then .reg (cArgs.getD j 0) else .ctx (ctxOffXRegs + 8 * (j - cArgs.length))

/-- `ctxOffXRegs` is the real ABI's offset of x register 0, with stride 8 (`MachEv`'s `xAddr`). -/
theorem abiReal_ctxOff_xReg (i : Nat) :
    BeamcProofs.Sim.F0.AbiWitness.abiReal.ctxOff (.xReg i) = ctxOffXRegs + 8 * i := rfl

/-- An argument past the argument registers sits in the real ABI's x-register word
`j - |cArgs|`. -/
theorem argLoc_ctx_xReg {cArgs : List Nat} {j : Nat} (hj : cArgs.length ≤ j) :
    argLoc cArgs j =
      .ctx (BeamcProofs.Sim.F0.AbiWitness.abiReal.ctxOff (.xReg (j - cArgs.length))) := by
  rw [abiReal_ctxOff_xReg]
  simp [argLoc, Nat.not_lt.mpr hj]

/-- A checker location is the argument location `a`. -/
def ArgLoc.Is : ArgLoc → BeamcCore.Opt.certfmt.MachLoc → Prop
  | .reg r, .Reg u => u.val = r
  | .ctx o, .CtxWord u => u.val = o
  | _, _ => False

/-- The target's argument registers (`mach::reg_info(target).args`). -/
def regArgs : BeamcCore.Opt.Target → List Nat
  | .LinuxX86_64 => [7, 6, 2, 1, 8, 9]
  | .LinuxAArch64 | .MacOSAArch64 => [0, 1, 2, 3, 4, 5, 6, 7]

theorem regArgs_x86 : regArgs .LinuxX86_64 = BeamcProofs.Sim.MachEv.Arch.x86.cArgs := rfl

theorem regArgs_a64 : regArgs .LinuxAArch64 = BeamcProofs.Sim.MachEv.Arch.a64.cArgs := rfl

theorem reg_info_args {t : BeamcCore.Opt.Target} {ri}
    (h : mach.reg_info t = ok ri) : ri.args.val.map (fun x : Std.U8 => x.val) = regArgs t := by
  cases t <;>
    simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at h <;> subst h <;>
    first
    | (unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ARGS; rfl)
    | (unfold beamc_core.mach.A64_REGS beamc_core.mach.A64_ARGS; rfl)
    | (simp [beamc_core.mach.X86_REGS, beamc_core.mach.X86_ARGS, regArgs, Array.make, Array.to_slice])
    | (simp [beamc_core.mach.A64_REGS, beamc_core.mach.A64_ARGS, regArgs, Array.make, Array.to_slice])
    | decide

/-- The ctx-word offset `cut_abi` computes for argument `n + d` (`d < CTX_X_REG_COUNT`). -/
theorem ctx_off_val (d : Std.Usize) (hd : d.val < 16) {i3 i4 : Std.I32}
    (h3 : 8#i32 * UScalar.hcast .I32 d = ok i3) (h4 : abi.CTX_OFF_X_REGS + i3 = ok i4) :
    (IScalar.hcast .U32 i4).val = ctxOffXRegs + 8 * d.val := by
  have hc : (UScalar.hcast .I32 d).val = (d.val : Int) := by
    rw [UScalar.hcast_val_eq]
    first
    | (rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)])
    | (simp only [IScalarTy.numBits]; rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)])
    | (simp [Int.bmod]; omega)
  have h8 : (8#i32 : Std.I32).val = 8 := by simp
  obtain ⟨z3, hz3, hz3v⟩ := BeamcProofs.imul_ok (8#i32) (UScalar.hcast .I32 d)
    (by rw [h8, hc]; simp [IScalar.min, I32.min, IScalarTy.numBits, I32.numBits]; omega)
    (by rw [h8, hc]; simp [IScalar.max, I32.max, IScalarTy.numBits, I32.numBits]; omega)
  rw [hz3] at h3
  have e3 : z3 = i3 := Result.ok_injective h3
  subst e3
  have v3 : z3.val = 8 * (d.val : Int) := by rw [hz3v, h8, hc]
  obtain ⟨z4, hz4, hz4v⟩ := BeamcProofs.iadd_ok abi.CTX_OFF_X_REGS z3
    (by
      unfold IScalar.inBounds
      rw [ctxOffXRegs_eq, v3]; unfold ctxOffXRegs
      simp [IScalar.min, IScalar.max, I32.min, I32.max, IScalarTy.numBits, I32.numBits]; omega)
  rw [hz4] at h4
  have e4 : z4 = i4 := Result.ok_injective h4
  subst e4
  have v4 : z4.val = (ctxOffXRegs : Int) + 8 * (d.val : Int) := by rw [hz4v, v3, ctxOffXRegs_eq]
  have hnn : 0 ≤ z4.val := by rw [v4]; omega
  have hlt : z4.val < 2 ^ 32 := by rw [v4]; unfold ctxOffXRegs; omega
  first
  | (rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; rw [v4]; unfold ctxOffXRegs; omega)
  | (simp [IScalar.hcast_val_eq]; rw [v4]; unfold ctxOffXRegs; omega)
  | (rw [IScalar.hcast_val_eq]; rw [Int.toNat_emod hnn (by norm_num)]; rw [v4]; unfold ctxOffXRegs; omega)

/-- **The argument locations of `cut_abi`**: for `nparams` within `cut_args_fit`, location `j`
of the `Abi` is `argLoc (regArgs target) j`. -/
theorem cut_abi_arg_locs {target : BeamcCore.Opt.Target} {names : Slice String}
    {frame_size : Std.U32} {nparams : Std.Usize} {mask : Std.U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {abi' : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi_lits target names frame_size nparams mask lts = ok abi')
    (hfit : nparams.val ≤ (regArgs target).length + 16) :
    abi'.arg_locs.val.length = nparams.val ∧
      ∀ j (hj : j < abi'.arg_locs.val.length),
        (argLoc (regArgs target) j).Is (abi'.arg_locs.val[j]) := by
  unfold certcheck_mach.path_check.cut_abi_lits at h
  obtain ⟨ri, hri, h⟩ := (bind_eq_ok _ _ _).mp h
  have hargs := reg_info_args hri
  obtain ⟨locs, hlocs, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the rest only builds the record around `locs`
  have hal : abi'.arg_locs = locs := by
    repeat' (first
      | (have := Result.ok_injective h; subst this; rfl)
      | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h))
  rw [hal]
  have hn : (Slice.len ri.args).val = (regArgs target).length := by
    rw [← hargs]; simp
  unfold certcheck_mach.path_check.cut_abi_lits_loop at hlocs
  refine loop_success _
    (fun x : alloc.vec.Vec BeamcCore.Opt.certfmt.MachLoc × Std.Usize =>
      x.1.val.length = x.2.val ∧ x.2.val ≤ nparams.val ∧
        ∀ j (hj : j < x.1.val.length), (argLoc (regArgs target) j).Is (x.1.val[j]))
    (fun r : alloc.vec.Vec BeamcCore.Opt.certfmt.MachLoc => r.val.length = nparams.val ∧
        ∀ j (hj : j < r.val.length), (argLoc (regArgs target) j).Is (r.val[j]))
    ?_ ?_ _ _ ⟨by simp, by simp, fun j hj => by simp at hj⟩ hlocs
  · rintro ⟨v, i⟩ ⟨v', i'⟩ ⟨hlen, hle, hall⟩ step
    unfold certcheck_mach.path_check.cut_abi_lits_loop.body at step
    dsimp only at step ⊢
    split at step
    · rename_i hlt
      have hlt' : i.val < nparams.val := hlt
      obtain ⟨v1, hv1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi1v := BeamcProofs.Ssa.add1_ok _ _ hi1
      have := Result.ok_injective step
      simp only [cont.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      -- the pushed location
      have hnew : ∃ l, v1.val = v.val ++ [l] ∧ (argLoc (regArgs target) i.val).Is l := by
        split at hv1
        · rename_i hin
          have hin' : i.val < (regArgs target).length := by rw [← hn]; exact hin
          obtain ⟨r, hr, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
          obtain ⟨hrl, rfl⟩ := sidx_ok hr
          simp only [lift, bind_ok] at hv1
          set r2 := UScalar.cast .U32 (ri.args.val[i.val]) with hr2'
          refine ⟨.Reg r2, BeamcProofs.Ssa.push_ok _ _ _ hv1, ?_⟩
          have ha : argLoc (regArgs target) i.val = .reg ((regArgs target).getD i.val 0) := by
            simp [argLoc, hin']
          rw [ha]
          show r2.val = _
          have hg : (regArgs target).getD i.val 0 = (ri.args.val[i.val]).val := by
            rw [← hargs]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl]
          rw [hg, hr2', UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ri.args.val[i.val]).bv.isLt (by decide))
        · rename_i hin
          have hge : (regArgs target).length ≤ i.val := by
            rw [← hn]; exact Nat.le_of_not_lt (fun hl => hin hl)
          obtain ⟨d, hd, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
          simp only [lift, bind_ok] at hv1
          obtain ⟨i3, hi3, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
          obtain ⟨i4, hi4, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
          try simp only [lift, bind_ok] at hv1
          have hdv : d.val = i.val - (regArgs target).length := by
            have e := UScalar.sub_equiv i (Slice.len ri.args)
            rw [hd] at e
            rw [← hn]
            first
            | exact e.2.1
            | (have := e.2.1; omega)
            | (simp only at e; omega)
            | (simp at e; omega)
          refine ⟨.CtxWord (IScalar.hcast .U32 i4), BeamcProofs.Ssa.push_ok _ _ _ hv1, ?_⟩
          have ha : argLoc (regArgs target) i.val =
              .ctx (ctxOffXRegs + 8 * (i.val - (regArgs target).length)) := by
            simp [argLoc, Nat.not_lt.mpr hge]
          rw [ha]
          show (IScalar.hcast .U32 i4).val = _
          rw [ctx_off_val d (by omega) hi3 hi4, hdv]
      obtain ⟨l, hv1e, hl⟩ := hnew
      refine ⟨by rw [hv1e]; simp [hlen, hi1v], by omega, fun j hj => ?_⟩
      simp only [hv1e, List.length_append, List.length_singleton] at hj
      by_cases hji : j < v.val.length
      · have := hall j hji
        simp only [hv1e, List.getElem_append_left hji]
        exact this
      · have hj' : j = v.val.length := by omega
        subst hj'
        simp only [hv1e, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        rw [hlen]; exact hl
    · have := Result.ok_injective step
      simp at this
  · rintro ⟨v, i⟩ r ⟨hlen, hle, hall⟩ step
    unfold certcheck_mach.path_check.cut_abi_lits_loop.body at step
    dsimp only at step hlen hle hall
    split at step
    · obtain ⟨v1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have := Result.ok_injective step
      simp at this
    · rename_i hge
      have := Result.ok_injective step
      simp only [done.injEq] at this
      subst this
      have : nparams.val ≤ i.val := Nat.le_of_not_lt (fun hl => hge hl)
      exact ⟨by omega, hall⟩

end BeamcProofs.CertCheck.CutArgLoc
