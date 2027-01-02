import BeamcProofs.RouteB.Checker.CallersRun
import BeamcProofs.Top.CutPropCode

/-!
# `CallersStat` of an accepted program (EXC-UNWIND-MULTI, P4)

`CallersRun.callers_run`'s premise on the program, for `CutProg.wprog` of an accepted `check_program_cut`, from
`CutPropCode.call_code` and `ind_code` (the check and the propagation code after a call), `CutCallNt.callNt_of` (every
`CallInd` is a resolver's) and `check_segment` (`NextOk`). `UlensOk` asks the lengths of propagation codes the run is
given (`RunData.ulens`, any list) to hold every length a code of the program may have, as `ulensOf` does; `raiseCode_of`
is `CutPropCode.raise_code` with its length among them.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutCallers

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.ListedCuts (checkMach_cutRow)
open BeamcProofs.RouteB.Checker.CallersRun (CallersStat)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.NtOfCallProp
open BeamcProofs.RouteB.Checker.RetSiteOf (nextOk_of_check_segment)
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Top.CutCallNt
open BeamcProofs.Top.CutCallProp
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}

/-- **The lengths hold every propagation code's**: at most three times the function's length plus three
(handles a tail-merged `Jmp` in `prop_block`). -/
def UlensOk (prog : MachEv.Prog) (ulens : List Nat) : Prop :=
  ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (L : Nat), prog.funcs[g]? = some ops → 0 < L →
    L ≤ 4 * ops.length + 3 → L ∈ ulens

/-- **Lengths that hold every propagation code's** of a program: up to four times the ops of the whole program and three. -/
def ulensOf (prog : MachEv.Prog) : List Nat :=
  (List.range (4 * (prog.funcs.map (·.length)).sum + 3)).map (· + 1)

theorem ulensOf_ok (prog : MachEv.Prog) : UlensOk prog (ulensOf prog) := by
  intro g ops L hg h0 hL
  have h1 : ops.length ≤ (prog.funcs.map (·.length)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨ops, List.mem_of_getElem? hg, rfl⟩)
  exact List.mem_map.mpr ⟨L - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel h0⟩

/-- Each is a length (`FollowRun.follow_of`'s `ulens`). -/
theorem ulensOf_pos (prog : MachEv.Prog) : ∀ L ∈ ulensOf prog, 0 < L := by
  intro L h
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
  exact Nat.succ_pos n

/-- There is one (`follow_of`'s `hne`). -/
theorem ulensOf_ne (prog : MachEv.Prog) : ∃ L, L ∈ ulensOf prog :=
  ⟨1, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩

/-- **`CallersStat` of an accepted program.** -/
theorem callersStat_of (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (U : UlensOk E.prog rd.ulens) : CallersStat (wprog E p t mach'.functions.val.length D W rd) where
  calls := by
    obtain ⟨nt, cret, C⟩ := callProp_of_cut h
    obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
    refine ⟨NtIn nt, ntSet_of C (codeOf L) fun f hf => ?_, fun g pc f sf hop ht => ?_⟩
    · rw [thunkOf_eq rd L]
      exact reserved_none (by omega)
    · rcases call_code rd h L A C hop ht with h1 | hlc | ⟨K, ops, ho, hs⟩
      · exact .inl h1
      · exact .inr (.inl hlc)
      · refine .inr (.inr ⟨K, fun fr e1 e2 => ?_⟩)
        obtain ⟨L', h1, h2⟩ := hs fr e1 e2
        have h3 : 0 < L' := by
          obtain ⟨_, pcs, -, hc, hl, -⟩ := h2
          rw [← hl]
          exact hc.1
        exact ⟨L', U g ops L' ho h3 (by omega), h2⟩
  ind := by
    obtain ⟨-, -, -, hi⟩ := callNt_of (rd := rd) h L A
    obtain ⟨nt, cret, C⟩ := callProp_of_cut h
    intro g pc r sf hop
    rcases ind_code rd h L A C hop with hlc | ⟨K, ops, ho, hs⟩
    · exact .inl hlc
    · rcases hi g pc r sf hop with ⟨q3, hq3, lf, labels, hlf, mf, hmf, hlab, hh⟩ | hres
      · exfalso
        obtain ⟨qK, lK, hqK, K_ind⟩ := K
        have ho_mf : (alloc.vec.Vec.deref mf.ops).val[q3.val]? = some (.CallInd r sf) := by
          rw [deref_val, hq3]
          have ho' := hop
          unfold MachEv.Prog.opAt at ho'
          rw [ops_of L hmf] at ho'
          simpa using ho'
        obtain ⟨l_chk, hlbl⟩ := handler_checked_next_label ho_mf hh
        obtain ⟨imm, _, hcmp, -⟩ := K_ind.cmp
        have em : (W g).mf = mf := (A.mf g (List.getElem?_eq_some_iff.mp hmf).1).trans
          (Option.some.inj ((A.acc g (List.getElem?_eq_some_iff.mp hmf).1).mf.symm.trans hmf))
        rw [em, hqK, ← hq3] at hcmp
        rw [deref_val] at hlbl
        rw [hlbl] at hcmp; cases hcmp
      · refine .inr ⟨hres, K, fun fr e1 e2 => ?_⟩
        obtain ⟨L', h1, h2⟩ := hs fr e1 e2
        have h3 : 0 < L' := by
          obtain ⟨_, pcs, -, hc, hl, -⟩ := h2
          rw [← hl]
          exact hc.1
        exact ⟨L', U g ops L' ho h3 (by omega), h2⟩
  next g hg ci hci := by
    have hd := A.acc g hg
    have hci' : ci.val < (D g).segs.val.length := hci
    obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
    obtain ⟨_, s, _, -, hs, -, -, hck, -⟩ := (checkMach_cutRow hd.listed).2 ci.val (by omega)
    rw [List.getElem?_eq_getElem hci'] at hs
    cases hs
    exact nextOk_of_check_segment hck

/-- **After a `CallRt Raise`** the producer has a call at, its propagation code, of a length the run has. -/
theorem raiseCode_of (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (U : UlensOk E.prog rd.ulens) {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .Raise n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32),
      pcs.length ∈ (wprog E p t mach'.functions.val.length D W rd).ulens ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ ops[c.pos.val + 1]? = some (.Jmp l) := by
  obtain ⟨ops, pcs, l, h1, h2, h3, h4⟩ := raise_code (rd := rd) (progStruct_of_cut h) L A hg hC hop
  exact ⟨ops, pcs, l, U g ops _ h2 h3.1 (by omega), h2, h3, h4⟩

end BeamcProofs.Top.CutCallers
