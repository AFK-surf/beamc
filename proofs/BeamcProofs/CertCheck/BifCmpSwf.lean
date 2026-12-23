import BeamcProofs.CertCheck.SegprodBifCmp
import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.CertCheck.SegCheckSound

/-!
# The writes of the producer's `B_BIFCMP` step are well formed (LV, for OPEN-SIDE's `swf`)

`check_segment` lets a write go to memory at address `NONE` (`mach_tree_ok` takes `NONE`), so `Walk.SegWF` of a step asks
`MemAddrs` besides. A `B_BIFCMP` step writes registers and flags only (`origin_noMem`: the clobbers of a call that returns
in one register), so its `SegWF` is `check_segment`'s alone (`segWF_bifcmp`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BifCmpSwf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SegprodBifCmp
open BeamcProofs.CertCheck.SegCheckSound
open BeamcProofs.RouteB.Checker.MachInv

/-- **A `B_BIFCMP` step of the producer writes no memory.** -/
theorem origin_noMem {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {c : Call mf sigs atoms} {arF : XA} {j : Nat} {a : SymStep}
    (o : OriginAt c arF j a) (hop : RtOp c.op)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots) :
    ∀ w ∈ a.writes.val, ∀ x wd, w.loc ≠ .Mem x wd := by
  cases o with
  | inCall lo hb same pre =>
    exfalso
    have eb := one_op_extB hop c.eq
    exact eb.new _ _ lo hb |>.same same _ _ _ _ hk rfl
  | @stepped kind ws hr hj same pre =>
    have hkind : kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots := by
      have s1 := same.1
      simp only [fresh] at s1
      rw [hk] at s1
      cases kind <;> simp_all [skel]
    subst hkind
    have heq := c.eq
    rw [hr] at heq
    obtain ⟨k, hk'⟩ := step_bifcmp_op hop heq
    have heq' := heq
    rw [hk'] at heq'
    obtain ⟨-, -, _a3, _ex, _x, _y, _z, _a1, _a2, _ar1, _ar2, ar3, ws0, ar4, _n, i4, _ar5, _q, ws1,
      _args, _v, -, -, -, -, -, -, -, hcc, _e, -, -, -, -, h0, hws1, -, -, ho⟩ :=
      BeamcProofs.RouteB.E2.one_op_bifCmp heq'
    have hwr : a.writes = ws := same.2.1.symm
    have hws : ws = ws1 := by
      simp only [mach_verify.segprod.Op.Step.injEq] at ho
      exact ho.2
    obtain ⟨ph, t, e, hn⟩ := BeamcProofs.CertCheck.BifCmpEff.pinnedKept_shape
      (c := UScalar.cast .U32 c.pB.ri.cret) (by simp) hcc
    have no : ∀ w ∈ ws0.val, ∀ x wd, w.loc ≠ .Mem x wd := by
      intro w hw x wd hl
      rw [e] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · cases hl
      · rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨-, r, hr'⟩ := hn w hw
          rw [hr'] at hl; cases hl
        · rw [List.mem_singleton] at hw; subst hw; cases hl
    intro w hw x wd hl
    rw [hwr, hws, hws1] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact no w hw x wd hl
    · exact no _ (List.getElem_mem _) x wd hl

/-- **`SegWF` of a `B_BIFCMP` step** of a segment `check_segment` accepts in the producer's arena `ar`, in every arena `T`
the walk has it in. `hop`: the machine runs the step's call as a runtime call (`rtOp_of_callee`). -/
theorem segWF_bifcmp {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {s : opt_verify.seg.Segment} {arF ar T : XA}
    {C : Nat → Option (Call mf sigs atoms)} (I : Inv mf sigs atoms p0 s.steps.val arF C)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hck : opt_verify.seg.check_segment ar s = ok true) (pre : wArena ar <+: wArena T)
    {j : Nat} {stp : SymStep} (hs : s.steps.val[j]? = some stp)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots)
    (hop : ∀ c, C j = some c → RtOp c.op) :
    BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref stp.writes) := by
  obtain ⟨c, hc, o, -⟩ := I.get _ _ hs
  have no := origin_noMem o (hop c hc) hk
  refine BeamcProofs.CertCheck.Walk.SegWF.mono pre (segWF_of_check_segment wf hck hs ?_)
  intro k hk' x wd hl
  exact absurd hl (no _ (by rw [← BeamcProofs.Ssa.deref_val stp.writes]; exact List.getElem_mem hk') x wd)

end BeamcProofs.CertCheck.BifCmpSwf
