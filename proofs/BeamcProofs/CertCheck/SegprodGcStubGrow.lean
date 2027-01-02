import BeamcProofs.CertCheck.SegprodGcSiteDispatch
import BeamcProofs.CertCheck.SegprodGcStubTrack

/-!
# The cold stub of a stack growth (GCSITE-STUB-GROW; G7)

`SegprodGcSiteDispatch.segSound_gc_stub` covers the collecting stubs (`CallRt Yield | GcAlloc`). This
file covers the other kind `stub_at` accepts, a stub around `GrowStack` (`collects = false`,
`sp = NONE`). The scan admits no save and no argument move before the growth (`ScanOp`'s `GrowStack`)
and every restore is a save, so the stub is labels, the growth and jumps:

* `preRun_quiet`, `postRun_quiet`: such a run leaves every read of the machine (registers, memory,
  flags) as it was;
* `segSound_gc_stubGrow`: the producer's `Gc{NONE, roots, [], room}` step is a `GcSite` from the op
  after the stub's label to its `Jmp back`, by `gcSite_keep` at the growth.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodGcStubGrow

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh hiding MState
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.SegprodGcSite
open BeamcProofs.CertCheck.SegprodGcSiteDispatch
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt RegHome SavedOk savedKeep_of_keep csrSite_homeCsr
  homeCsr_reg homeCsr_slot)

section run

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : I64}

/-- **Before the call, a scan with no save and no argument move is labels only**: the machine's reads
at the call are those at the scan's start. -/
theorem preRun_quiet {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hr : PreRun p mf frame sc m sc' m') (hpc : m.pc = sc.i.val) (hmv : sc'.moved = false)
    (hsv : sc'.saves.val = []) :
    sc.moved = false ∧ Reads.ofState m' = Reads.ofState m ∧ m'.pc = sc'.i.val := by
  induction hr with
  | refl => exact ⟨hmv, rfl, hpc⟩
  | @step sc sc1 sc2 m m1 m2 hs hc step hr1 ih =>
    obtain ⟨-, op, hop, hso⟩ := hs
    rw [← hpc] at hop
    cases op with
    | Label x =>
      obtain ⟨-, -, hi, hm⟩ := hso
      have e := step_label hop step
      obtain ⟨h1, h2, h3⟩ := ih (by rw [e]; simp [MState.adv, hpc, hi]) hmv hsv
      exact ⟨hm ▸ h1, h2.trans (by rw [e]; rfl), h3⟩
    | MovRR d s =>
      obtain ⟨-, -, -, hi, hm⟩ := hso
      have e := step_movRR hop step
      obtain ⟨h1, -, -⟩ := ih (by rw [e]; simp [MState.adv, MState.set, hpc, hi]) hmv hsv
      rw [hm] at h1; cases h1
    | MovRI d imm =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, hm⟩ := hso
      have e := step_movRI hop step
      obtain ⟨h1, -, -⟩ := ih (by rw [e]; simp [MState.adv, MState.set, hpc, hi]) hmv hsv
      rw [hm] at h1; cases h1
    | Store src base off =>
      obtain ⟨-, -, -, -, h, -⟩ := hso
      have hp := hr1.saves_prefix
      rw [hsv, List.prefix_nil, h] at hp
      simp at hp
    | Load dst base off =>
      obtain ⟨h0, -, -, -, h1, -⟩ := hso
      rw [hc, h0] at h1; cases h1
    | CallRt sym sp => obtain ⟨-, -, h1, -⟩ := hso; rw [hc] at h1; cases h1
    | GrowStack fr => obtain ⟨-, h1, -⟩ := hso; rw [hc] at h1; cases h1
    | Jmp l => obtain ⟨h0, -, h1, -⟩ := hso; rw [hc, h0] at h1; cases h1
    | _ => exact hso.elim

/-- **After the call, a scan with no restore is labels and jumps only**: the machine's reads at the
`Jmp back` are those right after the call. -/
theorem postRun_quiet {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    (hr : PostRun p mf frame sc m sc' m') (hc : sc.called = true) (hpc : m.pc = sc.i.val)
    (hld : sc'.loads.val = []) : Reads.ofState m' = Reads.ofState m := by
  induction hr with
  | refl => rfl
  | @step sc sc1 sc2 m m1 m2 hs hb hnj step hr1 ih =>
    have hc1 := scan_called_mono hs hc
    obtain ⟨-, op, hop0, hso⟩ := hs
    have hop := hop0
    rw [← hpc] at hop
    cases op with
    | Label x =>
      obtain ⟨-, -, hi, -⟩ := hso
      have e := step_label hop step
      exact (ih hc1 (by rw [e]; simp [MState.adv, hpc, hi]) hld).trans (by rw [e]; rfl)
    | Load dst base off =>
      obtain ⟨-, -, h, -⟩ := hso
      have hp := hr1.loads_prefix
      rw [hld, List.prefix_nil, h] at hp
      simp at hp
    | Jmp l => exact absurd hop0 (hnj l)
    | MovRR d s => obtain ⟨h, -⟩ := hso; rw [hc] at h; cases h
    | MovRI d imm => obtain ⟨h, -⟩ := hso; rw [hc] at h; cases h
    | Store src base off => obtain ⟨h, -⟩ := hso; rw [hc] at h; cases h
    | CallRt sym sp => obtain ⟨h, -⟩ := hso; rw [hc] at h; cases h
    | GrowStack fr => obtain ⟨h, -⟩ := hso; rw [hc] at h; cases h
    | _ => exact hso.elim
  | @hop sc sc1 sc2 m m1 m2 m3 l hs hb hop0 step1 step2 hr1 ih =>
    have hl0 : sc.loads.val = [] := by
      have hp := (scan_loads_prefix hs).trans hr1.loads_prefix
      rwa [hld, List.prefix_nil] at hp
    have hpc2 := (post_hop (mB := m) hla (by rw [hl0]; exact PostInv.start _ _ m) hs hpc hb hnone hop0
      step1 step2).2
    have hop := hop0
    rw [← hpc] at hop
    obtain ⟨k, hk, rfl⟩ := step_jmp hop step1
    have hl2 : mf.ops.val[(m.goto k).pc]? = some (.Label l) := by
      simpa [MState.goto, LabelAt] using hk
    have e := step_label hl2 step2
    exact (ih (scan_called_mono hs hc) hpc2 hld).trans (by rw [e]; rfl)

/-- After the call the scan's saves stay. -/
theorem scanStep_saves_called {x y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) x y) (hx : x.called = true) : y.saves = x.saves := by
  induction h with
  | refl => rfl
  | tail h1 hs ih => exact (scan_saves_called hs (scan_called_mono hs (scan_sp_called h1 hx).1)).trans ih

/-- The call of a stub that does not collect is a stack growth: what `stub_runs` gives at the call is the op
`segSound_gc_stubGrow` asks for. -/
theorem grow_of_callAt {sp : U32} {op : beamc_core.mach.MachOp} (h : CallAt sp false op) :
    ∃ fr, op = .GrowStack fr := by
  rcases h with ⟨-, -, -, h⟩ | ⟨h, -⟩
  · cases h
  · exact h

end run

variable {W : Type}

/-- Two states of one function whose machines read the same have the same words at the CSR homes. -/
theorem homeCsr_reads {arch : Arch} {P : Prog} {s : State W} {m : MState}
    (e : Reads.ofState m = Reads.ofState s.m) (r : Nat) :
    homeCsr arch P { s with m := m } r = homeCsr arch P s r := by
  have hr : m.regs = s.m.regs := congrArg Reads.reg e
  have hm : m.mem = s.m.mem := congrArg Reads.mem e
  by_cases h : RegHome arch P s r
  · have h' : RegHome arch P { s with m := m } r := fun he => by
      show saveSlot arch P s.func (m.regs arch.spReg) r = none
      rw [hr]; exact h he
    rw [homeCsr_reg h, homeCsr_reg h']
    exact congrFun hr r
  · unfold RegHome at h
    rw [Classical.not_imp] at h
    obtain ⟨he, hs⟩ := h
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hs
    have ha' : saveSlot arch P s.func (m.regs arch.spReg) r = some a := by rw [hr]; exact ha
    rw [homeCsr_slot he ha, homeCsr_slot (s := { s with m := m }) he ha']
    show m.mem.read64 a = s.m.mem.read64 a
    rw [hm]

set_option maxHeartbeats 1000000 in
/-- **`segSound_gc_stubGrow`** (E2, T6 cold stub of a stack growth): a `one_op` call on `Jcc cond label`
that returned `Ok`, `label` a stub's that does not collect (`stub_at`), pushed a
`Gc{NONE, roots, [], room}` step at `prev'`. The stub's scan up to its `Jmp back` is exposed as in
`segSound_gc_stub` (its premises on the producer are explained there), and has neither saves nor
restores. For any run of the machine through the stub in lock step with it (`PreRun` / the growth
`s → s'` / `PostRun`, from `SegprodGcStubTrack.stub_runs`) whose growth satisfies the `.grow` row (non-collecting, keeping
`growKeeps`):

* the machine reads the same just after the stub's label (`m0`, at `i0`; `step_label` from the label) as at the growth, and at the `Jmp back` (`mF`)
  as right after it, so `HeapZoneOf.heapZone_keep` at the growth gives `heapZone`;
* the step is a `GcSite` from `m0` to `mF`, with the words at the CSR homes the growth's on both sides.

`Reg NONE ∉ roots` (the checker's `roots_ok`) refuses a stub branched to at a nonzero offset, so the
roots are the argument registers. -/
theorem segSound_gc_stubGrow {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {cond : beamc_core.mach.Cond} {label : U32}
    (hop : c.op = .Jcc cond label) {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at c.pB mf label = ok (some stub)) (hcolS : stub.collects = false)
    (hri : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok c.pB.ri)
    (hlp : BeamcProofs.CertCheck.SegprodTrace.LP mf c.pB.label_pos)
    (below : BeamcProofs.CertCheck.SegprodTrace.LabelsBelow mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val) :
    ∃ (roots kept : alloc.vec.Vec opt_verify.seg.Loc) (room : U32) (sg : opt_verify.seg.SymStep)
      (frame : I64) (i0 : Usize) (scE : mach_verify.segprod.StubScan),
      c.pA.steps.val[c.prev'.val]? = some sg ∧ sg.kind = .Gc stub.sp roots kept room ∧
      (∀ j (b : opt_verify.seg.SymStep), c.pB.steps.val.length ≤ j → c.pA.steps.val[j]? = some b →
        IsGc b.kind → j = c.prev'.val) ∧
      c.sp' = c.sp ∧ stub.sp = opt_verify.seg.NONE ∧ kept.val = [] ∧
      ScanAt c.pB label i0 ∧ FrameIs c.pB frame ∧
      Relation.ReflTransGen (ScanStep c.pB mf frame) (scan0 i0) scE ∧
      mf.ops.val[scE.i.val]? = some (.Jmp stub.back) ∧ scE.back = opt_verify.seg.NONE ∧
      scE.called = true ∧ scE.sp = stub.sp ∧ scE.collects = false ∧
      (opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        c.sp = 0#i64 ∧ roots.val = argLocs c.pB ∧ c.arA = c.arB) ∧
      ∀ {a b : mach_verify.segprod.StubScan} {m0 mC mB mF : MState},
        m0.pc = (scan0 i0).i.val → PreRun c.pB mf frame (scan0 i0) m0 a mC →
        ScanStep c.pB mf frame a b → b.called = true → PostRun c.pB mf frame b mB scE mF →
        mB.pc = b.i.val → ∀ {fr : U32}, mf.ops.val[mC.pc]? = some (.GrowStack fr) →
        (Reads.ofState m0 = Reads.ofState mC ∧ Reads.ofState mF = Reads.ofState mB) ∧
        ∀ {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
          {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
            List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
          {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        s.m = mC → s'.m = mB →
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = false → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) → row.regsKept = Arch.x86.growKeeps →
        opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
          {pin' : Nat → Option (BitVec 64)}
          {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
          {en : Bool} {sv : alloc.vec.Vec opt_verify.seg.Loc},
        certcheck_mach.with_csrs (alloc.vec.Vec.deref kept) = ok sv →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          HeapZone Zn' ar1 st1 st' E ρ id) →
        HomesAt Arch.x86 P { s with m := m0 } en Zn ar1 st1 PE →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                       csr := fun k => some (homeCsr Arch.x86 P { s' with m := mF } k),
                       live := GcLiveAt en (Reads.ofState m0) (alloc.vec.Vec.deref roots) ar1 E ρ }) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx →
        (en = false → ∀ i, i < 16 → row.ctxWrites (.xReg i) = false) →
        (∀ i, i < 16 → i < abi.xRegs ∧ abi.ctxOff (.xReg i) = 0x68 + 8 * i) →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → E.ctx = s.proc.ctxAddr) →
        GcSite Zn Zn' (Reads.ofState m0) (Reads.ofState mF) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (pin := pin') vn (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) ar1 st1 st'
          (homeCsr Arch.x86 P { s' with m := mF }) en PE PE' ∧
        ∀ r, homeCsr Arch.x86 P { s with m := m0 } r = homeCsr Arch.x86 P s r ∧
          homeCsr Arch.x86 P { s' with m := mF } r = homeCsr Arch.x86 P s' r := by
  have h := c.eq
  rw [hr] at h
  generalize c.op = op at h hop
  subst hop
  obtain ⟨hj, hsp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_stub (by simpa [hop] using c.atOp) hst (by simp) h
  obtain ⟨roots, kept, hgc, hroots, -, -, -⟩ := jcc_stub_gc hst hj
  obtain ⟨q, -, -, sg, hsg, room, -, hk, huniq⟩ := hgc
  obtain ⟨rr, -, hsplit, hbr⟩ := hroots
  obtain ⟨pos0, hpos, hnp, frame, hf0, hf1, i0, scF, hi0, hrunF, -, hback, hbne, hspF, hcolF, -, -, -, -,
    hls, -⟩ := stub_at_spec hst
  obtain ⟨a₀, b₀, scE, hpre₀, hab₀, ha₀, hb₀, hrest₀, hbE, hjmp, hEF⟩ := scan_split hrunF hback hbne
  have hrun : Relation.ReflTransGen (ScanStep c.pB mf frame) (scan0 i0) scE :=
    ((preScan_scan hpre₀).tail hab₀).trans hrest₀
  obtain ⟨hcE, hspE, hcolE⟩ := scan_sp_called hrest₀ hb₀
  obtain ⟨-, hspF', hcolF'⟩ := scan_sp_called (hrest₀.trans hEF) hb₀
  -- the scan collects nowhere, so its call is the growth: no safepoint, and no save before it
  have hcolb : b₀.collects = false := by rw [← hcolF', hcolF, hcolS]
  obtain ⟨op₀, hop₀, hcall₀⟩ := callAt_of_scan hab₀ ha₀ hb₀
  have hgrow₀ : (∃ fr, op₀ = .GrowStack fr) ∧ b₀.sp = opt_verify.seg.NONE := by
    rcases hcall₀ with ⟨-, -, -, h1⟩ | h1
    · rw [hcolb] at h1; cases h1
    · exact h1
  obtain ⟨⟨fr₀, rfl⟩, hspb⟩ := hgrow₀
  have hsvb : b₀.saves.val = [] := by
    obtain ⟨-, op, hop, hso⟩ := id hab₀
    rw [hop₀] at hop
    cases hop
    obtain ⟨-, -, -, -, -, -, -, -, -, h1, -, -, -, -, h2⟩ := hso
    rw [h1, h2]
  have hldE : scE.loads.val = [] := by
    have h1 : scF.loads.val = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
      have := hls y hy
      rw [scanStep_saves_called (hrest₀.trans hEF) hb₀, hsvb] at this
      cases this
    have h2 := scanStep_loads hEF
    rwa [h1, List.prefix_nil] at h2
  have hspN : stub.sp = opt_verify.seg.NONE := by rw [← hspF, hspF', hspb]
  have hkept : kept.val = [] := (hsplit.1 hspN).2
  have hgr : mach_verify.segprod.gc_roots c.pB mf c.arB opt_verify.seg.NONE c.sp = ok (roots, c.arA) := by
    rcases hbr with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd hspN h1
  have hroots0 : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
      c.sp = 0#i64 ∧ roots.val = argLocs c.pB ∧ c.arA = c.arB := by
    intro noNone
    have hf : Framed mf opt_verify.seg.NONE c.sp := by
      by_contra hf
      rw [(gc_roots_refused hgr (.inl hf)).1] at noNone
      exact noNone (List.mem_singleton_self _)
    have h0 : c.sp = 0#i64 := by simpa [Framed] using hf
    exact ⟨h0, gc_roots_args hgr h0⟩
  refine ⟨roots, kept, room, sg, frame, i0, scE, hsg, hk, huniq, hsp, hspN, hkept, ⟨pos0, hpos, hnp, hi0⟩,
    ⟨hf0, hf1⟩, hrun, hjmp, hbE, hcE, by rw [hspE, hspb, hspN], hcolE.trans hcolb, hroots0, ?_⟩
  intro a b m0 mC mB mF hpc0 hpre hab hbc hpost hpcB fr hopG
  have hla : LabelsAgree c.pB mf.ops.val := labelsAgree_of hlp below uniq
  have hnone : NoLabelNone mf.ops.val := noLabelNone_of below
  have hpcC : mC.pc = a.i.val := preRun_pc hpre hpc0
  obtain ⟨hmva, hsva⟩ : a.moved = false ∧ a.saves.val = [] := by
    obtain ⟨-, op, hop, hso⟩ := id hab
    rw [← hpcC, hopG] at hop
    cases hop
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := hso
    exact ⟨h1, h2⟩
  have e0 : Reads.ofState m0 = Reads.ofState mC := (preRun_quiet hpre hpc0 hmva hsva).2.1.symm
  have eF : Reads.ofState mF = Reads.ofState mB := postRun_quiet hla hnone hpost hbc hpcB hldE
  refine ⟨⟨e0, eF⟩, ?_⟩
  intro abi P runtime signals row s s' tr hsC hsB sat hcol hres hws xg hkeeps noNone
    Zn Zn' ar1 st1 st' pin' vn PE PE' en sv hsv heapZone hm frame' zStack zCtx
  subst hsC
  subst hsB
  obtain ⟨-, hroots, -⟩ := hroots0 noNone
  obtain ⟨hfn, hent, hspS⟩ : s'.func = s.func ∧ s'.entered = s.entered ∧
      s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by
    have h := sat
    unfold RowSat at h
    simp only [hres] at h
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  have hspM : mF.regs Arch.x86.spReg = m0.regs Arch.x86.spReg := by
    have h1 : m0.regs = s.m.regs := congrArg Reads.reg e0
    have h2 : mF.regs = s'.m.regs := congrArg Reads.reg eF
    rw [h1, h2]; exact hspS
  have savedOk : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true →
      SavedOk Arch.x86 r.val := by
    intro r hr
    rcases with_csrs_mem hsv _ (by simpa [alloc.vec.Vec.deref] using loc_in_reg hr) with h | ⟨r', e, h⟩
    · simp [alloc.vec.Vec.deref, hkept] at h
    · cases e; exact .inl h
  have hcsr : CsrSite Zn (Reads.ofState m0) (Reads.ofState mF) (homeCsr Arch.x86 P { s' with m := mF }) en
      (alloc.vec.Vec.deref sv) ar1 st1 st' PE :=
    csrSite_homeCsr (s := { s with m := m0 }) (s' := { s' with m := mF }) hm hfn hspM
      (fun h => hent.trans h) (fun h => .inl (hent.symm.trans h)) savedOk
  intro hctx habi hctxAddr
  rw [e0] at heapZone frame' hcsr hctxAddr
  rw [eF] at hcsr
  refine ⟨?_, fun r => ⟨homeCsr_reads e0 r, homeCsr_reads eF r⟩⟩
  rw [e0, eF]
  exact gcSite_keep sat hcol hres hws xg (p := c.pB) (by simpa [alloc.vec.Vec.deref] using hroots)
    (fun r hr => hkeeps ▸ (ri_x86 hri).1 r hr) heapZone (savedKeep_of_keep sat hcol hres hws xg savedOk)
    hcsr frame' zStack zCtx hctx habi hctxAddr

end BeamcProofs.CertCheck.SegprodGcStubGrow
