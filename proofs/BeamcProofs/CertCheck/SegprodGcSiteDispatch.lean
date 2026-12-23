import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.SegprodGcStubMach
import BeamcProofs.CertCheck.SegprodEnter
import BeamcProofs.CertCheck.SegprodLabelPos
import BeamcProofs.Sim.F0.Det

/-!
# E2 `SegSound`, the `Gc` branch (G7)

`SegprodDispatch.segSound` covers the `Float` steps. This file is its `Gc` branch: a `Gc` step the
producer pushed, given the machine's step at that point, is a `GcSite` (`GcMachProd`), which
`gcMach_of_site` turns into `WalkGcStep.GcPrem`'s `GcMach`.

* `segSound_gc_callRt`: an inline `CallRt Yield | GcAlloc` (origin `stepped`): `e2_gcCallRt` and
  `gcSite_collect`. The step's own `Gc` fields are what the walk sees (`kind = Gc sp roots kept
  room`); `Reg NONE ∉ roots` (the checker's `roots_ok`, `roots_ok_noNone`) rules out the refused
  cases of `e2_gcCallRt` (not `Framed`, safepoint index out of range), so the safepoint row exists
  and every root is a `RootOf` it.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodGcSiteDispatch

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.SegprodGcSite
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.CertCheck.SegprodTrace (Call)

variable {W : Type}

/-! `segSound_gc_callRt` / `segSound_gc_stub` are left out of this branch (on the `GcSite` before CSR-PHYSREG-ROOT). -/


open BeamcProofs.Ssa (bind_eq_ok) in
set_option maxHeartbeats 1000000 in
/-- `one_op` on a `Jcc` is `jcc`, keeping the stack offset and the path. -/
theorem one_op_jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {label : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond label) pos sp start onPath first prev
      sub = ok (r, p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.jcc p mf ar pos sp cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub') ∧ sp' = sp ∧ onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨r1, p1, ar1, f1, pr1, sb1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨hx, rfl, rfl⟩

/-! ## The walk's stack offset: `0` or `-frame` (`OffOK`)

`one_op` moves the offset only at `FrameEnter` (to `-frame`) and `FrameExit` (from `-frame` to
`0`), every other op keeps it (`call_offset`); a segment starts at `0` or at the framed offset
`fr` (`StartsOf`, `FramedOf`). So every call the walk reaches from a segment start reads an offset
`0` or `-frame`: `offOK_start` at the start, `offOK_follows` / `offOK_armFollows` along each link
(`LinkAt`). At a collecting stub (`segSound_gc_stub`) the producer's own refusal of an unframed
stub (`Reg NONE`) then leaves `-frame`. -/

/-- The producer's stack offset is `0` or the framed `-frame_size`. -/
def OffOK (mf : BeamcCore.Mach.mach.PhysMachFunction) (d : I64) : Prop :=
  d.val = 0 ∨ d.val = -(mf.frame_size.val : Int)

open BeamcProofs.CertCheck.SegprodTrace in
/-- A segment start: `0` (the entry) or the framed offset `fr` (`FramedOf`). -/
theorem offOK_start {mf : BeamcCore.Mach.mach.PhysMachFunction} {p0 : mach_verify.segprod.Prod}
    {fr : I64} (hfr : FramedOf mf p0 fr) {d : I64} (hd : d = 0#i64 ∨ d = fr) : OffOK mf d := by
  rcases hd with rfl | rfl
  · exact .inl rfl
  · cases hs : core.option.Option.is_some p0.frame
    · rw [hfr.2 hs]; exact .inl rfl
    · have e := hfr.1 hs
      right
      have hf : (UScalar.hcast .I64 mf.frame_size).val = mf.frame_size.val := by
        rw [UScalar.hcast_val_eq]
        have hB := mf.frame_size.hBounds
        simp only [UScalarTy.numBits] at hB
        apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
      have hB := mf.frame_size.hBounds
      simp only [UScalarTy.numBits] at hB
      obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (IScalar.neg_step (UScalar.hcast .I64 mf.frame_size) (by scalar_tac))
      have er := Result.ok_injective (e.symm.trans hr)
      subst er
      rw [hrv, hf]

open BeamcProofs.CertCheck.SegprodTrace in
/-- One accepted call keeps `OffOK` from its entry to its exit. -/
theorem offOK_call {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    (h : OffOK mf c.sp) : OffOK mf c.sp' := by
  obtain ⟨hE, hX, hK⟩ := call_offset c hr
  by_cases e1 : ∃ f, c.op = .FrameEnter f
  · obtain ⟨f, hf⟩ := e1; exact .inr (hE f hf)
  · by_cases e2 : ∃ f, c.op = .FrameExit f
    · obtain ⟨f, hf⟩ := e2
      obtain ⟨h1, h2⟩ := hX f hf
      left; omega
    · rw [hK (fun f hf => e1 ⟨f, hf⟩) (fun f hf => e2 ⟨f, hf⟩)]; exact h

open BeamcProofs.CertCheck.SegprodTrace in
theorem offOK_exit {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {e : Pt} (he : c.exit = some e)
    (h : OffOK mf c.sp) : OffOK mf e.2 := by
  unfold Call.exit at he
  cases hr : c.r with
  | Ok o =>
    have := offOK_call c hr h
    rw [hr] at he
    cases o <;> simp at he <;> subst he <;> exact this
  | Err _ => rw [hr] at he; simp at he

open BeamcProofs.CertCheck.SegprodTrace in
theorem offOK_absorb {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {x y : Pt} (a : Absorb mf sigs atoms p0 x y) (h : OffOK mf x.2) :
    OffOK mf y.2 := by
  induction a with
  | refl x => exact h
  | goto c hx hr np lp nc rest ih =>
    apply ih
    have : c.sp = _ := congrArg Prod.snd hx
    exact offOK_call c hr (this ▸ h)

open BeamcProofs.CertCheck.SegprodTrace in
/-- **`OffOK` along a link** (`LinkAt`'s `next`): the following call reads `OffOK`. -/
theorem offOK_follows {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {c c' : Call mf sigs atoms} (f : Follows p0 c c')
    (h : OffOK mf c.sp) : OffOK mf c'.sp := by
  rcases f with rfl | ⟨e, he, a, -⟩
  · exact h
  · exact offOK_absorb a (offOK_exit c he h)

open BeamcProofs.CertCheck.SegprodTrace in
/-- **`OffOK` along a branch arm** (`LinkAt`'s `Branch`): a `Jcc` keeps the offset on both arms. -/
theorem offOK_armFollows {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {c c' : Call mf sigs atoms} {th : Bool}
    (f : ArmFollows p0 c th c') (h : OffOK mf c.sp) : OffOK mf c'.sp := by
  rcases f with ⟨-, rfl⟩ | ⟨e, he, a, -⟩
  · exact h
  · apply offOK_absorb a
    unfold Call.armExit at he
    cases hop : c.op <;> rw [hop] at he <;> simp at he
    subst he
    exact h

/-- A function with neither a frame nor saved CSRs passes `frame_fits` (`0 ≤ 0`). -/
theorem frame_fits_zero {mf : BeamcCore.Mach.mach.PhysMachFunction} (hz : mf.frame_size = 0#u32)
    (hm : mf.saved_csr_mask = 0#u8) : mach_verify.segprod.frame_fits mf = ok true := by
  obtain ⟨v, hv, hmap⟩ := BeamcProofs.RouteB.E2.CsrSlots.saved_csrs_eq_savedCsrs mf
  have hm0 : mf.saved_csr_mask.val = 0 := by rw [hm]; rfl
  rw [hm0] at hmap
  have hl : v.val = [] := by simpa [BeamcProofs.Sim.MachEv.savedCsrs] using hmap
  have hlv : alloc.vec.Vec.len v = 0#usize := by
    first
      | (apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hl])
      | (unfold alloc.vec.Vec.len; simp [hl])
      | (simp [alloc.vec.Vec.len, hl])
  unfold mach_verify.segprod.frame_fits
  have c0 : UScalar.cast UScalarTy.U64 (0#usize) = 0#u64 := by
    first | rfl | decide | (apply UScalar.eq_of_val_eq; simp)
  have c1 : UScalar.cast UScalarTy.U64 (0#u32) = 0#u64 := by
    first | rfl | decide | (apply UScalar.eq_of_val_eq; simp)
  have m0 : (8#u64 * 0#u64 : Result U64) = ok 0#u64 := by first | rfl | decide
  have e2 : (1#u64 <<< 31#i32 : Result U64) = ok 2147483648#u64 := by rfl
  have r0 : (0#u64 % 8#u64 : Result U64) = ok 0#u64 := by first | rfl | decide
  rw [hv]
  simp only [bind_ok, lift, hlv, hz, c0, c1, m0, e2, r0]
  first | rfl | decide | simp

/-- **`produce` passes `frame_fits`** for every function it accepts: a nonzero frame by its own
check (`produce_frame_ok`), a zero one has no saved CSRs (`ERR_FRAME`), so `0 ≤ 0`. -/
theorem frame_fits_of_produce {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Usize}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nblocks sigs atoms = ok (.Ok out, ar')) :
    mach_verify.segprod.frame_fits mf = ok true := by
  obtain ⟨hmf, hff⟩ := BeamcProofs.RouteB.E2.produce_frame_ok h
  by_cases hz : mf.frame_size = 0#u32
  · refine frame_fits_zero hz ?_
    by_contra hm
    exact hmf hm hz
  · exact hff hz

/-! ## Producer glue: x86-64's register table, the label table

`segSound_gc_stub`'s producer/machine agreement from what `produce` fixes: its register roles are
x86-64's (`produce` refuses any other target, `ERR_TARGET`; `ri ← reg_info target; regs_of ri`), so SP is
`Arch.x86.spReg` and the argument registers are neither SP, `ctx` nor a callee-saved register;
its label table meets `LP` (`Inv.lp`), which with the certificate checker's label facts
(`LabelsBelow`, F0's `LabelsUnique`: `ProgOk.labels`, `cert.rs` why 54) gives `LabelsAgree`; and
`LabelsBelow` leaves no `Label NONE`. -/

open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok add1_ok) in
/-- `is_arg_reg p d = ok true`: `d` is one of `p`'s argument registers. -/
theorem is_arg_reg_mem {p : mach_verify.segprod.Prod} {d : U8}
    (h : mach_verify.segprod.is_arg_reg p d = ok true) : d ∈ p.ri.args.val := by
  unfold mach_verify.segprod.is_arg_reg mach_verify.segprod.is_arg_reg_loop at h
  refine loop_ind _ (fun z => p.ri.args.val.length - z.2.val) (fun z => z.1 = true → d ∈ p.ri.args.val)
    (fun z => z = true → d ∈ p.ri.args.val) ?_ _ _ (by simp) h rfl
  rintro ⟨fd, j⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.is_arg_reg_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact hI
  · intro z' hz
    dsimp only at hz
    split at hz
    · rename_i hlt
      have hlt' : j.val < p.ri.args.val.length := by simpa using hlt
      obtain ⟨y, hy, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨j1, hj1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e3 := add1_ok _ _ hj1
      refine ⟨fun hf => ?_, by simp only; omega⟩
      dsimp only at hf
      split at hf1
      · rename_i heq
        first
          | (rw [← heq]; exact List.getElem_mem _)
          | (simp only [beq_iff_eq] at heq; rw [← heq]; exact List.getElem_mem _)
          | simp_all
      · cases Result.ok_injective hf1
        exact hI hf
    · simp at hz

/-- x86-64's argument registers (`rdi rsi rdx rcx r8 r9`) are neither SP (4), `ctx` (15) nor a
callee-saved register (3, 5, 12). -/
theorem x86_args_apart {a : U8} (ha : a ∈ beamc_core.mach.X86_REGS.args.val) :
    a.val ≠ 4 ∧ a.val ≠ 15 ∧ a.val ≠ 3 ∧ a.val ≠ 5 ∧ a.val ≠ 12 := by
  unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ARGS at ha
  simp [Array.to_slice, Array.make] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The argument registers of a producer with x86-64's register roles. -/
theorem args_x86 {p : mach_verify.segprod.Prod}
    (hri : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok p.ri) {d : U8}
    (hd : mach_verify.segprod.is_arg_reg p d = ok true) :
    d.val ≠ 4 ∧ d.val ≠ 15 ∧ d.val ≠ 3 ∧ d.val ≠ 5 ∧ d.val ≠ 12 := by
  have hm := is_arg_reg_mem hd
  obtain ⟨ha, -, -⟩ := regs_of_fields hri
  rw [ha] at hm
  exact x86_args_apart hm

open BeamcProofs.CertCheck.SegprodGcStubMach in
/-- `ArgsApart` from x86-64's register roles. -/
theorem argsApart_x86 {p : mach_verify.segprod.Prod}
    (hri : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok p.ri) : ArgsApart p := by
  intro d hd
  obtain ⟨n1, n2, -⟩ := args_x86 hri hd
  obtain ⟨-, xs, xc⟩ := ri_x86 hri
  rw [xs, xc]
  exact ⟨n1, n2⟩

open BeamcProofs.CertCheck.SegprodGcStubMach in
/-- No op is `Label NONE`: labels are below `num_labels`, a `u32`. -/
theorem noLabelNone_of {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (below : BeamcProofs.CertCheck.SegprodTrace.LabelsBelow mf) : NoLabelNone mf.ops.val := by
  intro k hk
  have h := below k _ hk
  have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt_verify.seg.NONE core.num.U32.MAX
    rfl
  have hb := mf.num_labels.hBounds
  simp only [UScalarTy.numBits] at hb
  omega

open BeamcProofs.CertCheck.SegprodGcStubMach in
open BeamcProofs.CertCheck.SegprodTrace (LP LabelsBelow labelPosOK_of_lp label_at_val labelAt) in
/-- `LabelsAgree` from the producer's label table (`LP`) and the program's labels being below
`num_labels` and placed once. -/
theorem labelsAgree_of {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hlp : LP mf p.label_pos) (below : LabelsBelow mf)
    (u : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val) : LabelsAgree p mf.ops.val := by
  intro l t k ht htn hk
  have hv := label_at_val ht htn
  have hne : labelAt p l ≠ mach_verify.segprod.NOPOS.val := by
    rw [← hv]
    intro e
    exact htn (UScalar.eq_of_val_eq e)
  have hl := labelPosOK_of_lp hlp below l hne ⟨k, hk⟩
  rw [← hv] at hl
  exact u l k t.val hk hl

section stub
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach

/-- **The scan just before its `Jmp back`**: an accepted scan ends with that jump, which sets `back`
and keeps the saves and restores. The machine's run through the stub (`PostRun`) ends at `scE`, at the
jump: `PostRun` passes only scans with `back = NONE`, so none ends at `scF`. -/
theorem scan_before_back {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : I64} {sc0 scF : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 scF)
    (h0 : sc0.back = opt_verify.seg.NONE) (hF : scF.back ≠ opt_verify.seg.NONE) :
    ∃ scE, Relation.ReflTransGen (ScanStep p mf frame) sc0 scE ∧
      mf.ops.val[scE.i.val]? = some (.Jmp scF.back) ∧ scE.back = opt_verify.seg.NONE ∧
      scE.called = true ∧ scF.saves = scE.saves ∧ scF.loads = scE.loads := by
  cases h with
  | refl => exact absurd h0 hF
  | @tail scE _ hrun hs =>
    obtain ⟨hb, op, hop, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; exact absurd (keep.back.trans hb) hF
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; exact absurd (keep.back.trans hb) hF
    | MovRI d imm =>
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hso; exact absurd (h.trans hb) hF
    | Store src base off =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hso; exact absurd (h.trans hb) hF
    | Load dst base off =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hso; exact absurd (h.trans hb) hF
    | CallRt sym safepoint =>
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hso; exact absurd (h.trans hb) hF
    | GrowStack fr =>
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hso; exact absurd (h.trans hb) hF
    | Jmp label =>
      obtain ⟨hc, -, -, -, -, -, -, -, hsv, hld, hj⟩ := hso
      rcases hj with ⟨-, -, -, tgt, -, -, -, -, h⟩ | ⟨-, -, h⟩
      · exact absurd (h.trans hb) hF
      · exact ⟨scE, hrun, by rw [h]; exact hop, hb, hc, hsv, hld⟩
    | _ => exact hso.elim

end stub

end BeamcProofs.CertCheck.SegprodGcSiteDispatch
