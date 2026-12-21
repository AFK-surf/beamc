import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.SegprodGcStubMach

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

namespace BeamcProofs.CertCheck.SegprodGcDispatch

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

set_option maxHeartbeats 1000000 in
/-- **`segSound_gc_callRt`** (E2, T6 inline): a `Gc{safepoint, roots, kept, room}` step pushed by a
`one_op` call on `CallRt Yield | GcAlloc` at the machine's `pc` is a `GcSite` of the machine's
collecting step, in any well-formed checker arena extending the call's. `kept` is empty, the
stack offset unchanged, no writes. Named premises: the row (`RowSat`, collecting, resuming at the
next op, writing no slot), `MfIn`, `safepoint ≠ NONE` and `Reg NONE ∉ roots` (checker), and
`gcSite_collect`'s `pin` / `heapZone` / `homeKeep` / zones. -/
theorem segSound_gc_callRt {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {sym : beamc_core.mach.RtSym} {safepoint : U32} (hop : c.op = .CallRt sym safepoint)
    (hs : GcSym sym)
    {sp0 room : U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : kind = .Gc sp0 roots kept room) :
    sp0 = safepoint ∧ kept.val = [] ∧ room = 0#u32 ∧ ws.val = [] ∧ c.sp' = c.sp ∧
      BeamcProofs.CertCheck.AddSound.Grows c.arB c.arA ∧
      ∀ {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
        {signals : W → List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
        {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = true → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) →
        MfIn Arch.x86.csrs P s.func mf → s.m.pc = c.pos.val →
        safepoint ≠ opt_verify.seg.NONE → opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState},
        WFC ar1 → c.arA.nodes.val <+: ar1.nodes.val → c.arA.overflow = false →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ →
          s.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv) →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
          ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
          (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
            (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
              s'.read l = g (s.read l)) →
          HeapZone Zn' ar1 st' E ρ g) →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → ∀ e ∈ st'.mem.val, ∀ k,
          (wArena ar1)[e.2.2.val]? = some (.Csr k) →
            (Reads.ofState s'.m).mem.read64 (ρ e.1.val) = (Reads.ofState s.m).mem.read64 (ρ e.1.val)) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx →
        GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref kept) ar1 st1 st' := by
  have h := c.eq
  rw [hr] at h
  have atOp := c.atOp
  generalize c.op = op at h hop atOp
  subst hop
  obtain ⟨roots0, hk0, hw, hsp, hg, hrow, href⟩ := e2_gcCallRt hs h
  rw [hk] at hk0
  cases hk0
  refine ⟨rfl, rfl, rfl, hw, hsp, hg, ?_⟩
  intro abi P runtime signals row s s' tr sat hc hres hws xg hin hpc hn noNone
    Zn Zn' ar1 st1 st' wf pre no pin heapZone homeKeep zStack zCtx
  have refused : ¬ (roots.val = [.Reg opt_verify.seg.NONE]) := by
    intro e; rw [e] at noNone; exact noNone (List.mem_singleton_self _)
  have hf : Framed mf safepoint c.sp := by
    by_contra hf; exact refused (href (.inl hf)).1
  have hl : safepoint.val < mf.safepoints.val.length := by
    by_contra hl; exact refused (href (.inr ⟨hn, by omega⟩)).1
  have hop' : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint) := hpc ▸ atOp
  exact gcSite_collect sat hc hres hws xg hin hop' hn hl (by simpa [alloc.vec.Vec.deref] using hrow hl hn hf) (by simpa [alloc.vec.Vec.deref] using noNone) (by simp [alloc.vec.Vec.deref]) wf pre no pin
    heapZone homeKeep zStack zCtx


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

section stub
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach

set_option maxHeartbeats 4000000 in
/-- **`segSound_gc_stub`** (E2, T6 cold stub): a `one_op` call on `Jcc cond label` that returned `Ok`,
`label` a collecting stub's (`stub_at`), pushed a `Gc{stub.sp, roots, kept, room}` step at `prev'`.
The stub's scan (`scan0 i0 →* scF`, in frame `frame`) is exposed for the machine's run; for any run
of the machine through the stub in lock step with it (`PreRun` / the call / `PostRun`) whose call
`s → s'` satisfies a collecting row, the step is a `GcSite` from the stub's label (`m0`) to its
`Jmp back` (`mF`), in any well-formed checker arena extending the call's. Named premises: the
producer/machine agreement (`hspR`, `ArgsApart`, `LabelsAgree`, no `Jmp NONE`, `argsNotCsr`), the
checker's `Reg NONE ∉ roots`, the walk's stack offset `spo = -frame` (`hspo`) and its CSR homes
(`hcarryHome`, `csr_home_nodes`), `frame_fits` (`produce`, `produce_frame_ok`), and
`e2_gcStubProd`'s machine facts. -/
theorem segSound_gc_stub {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {cond : beamc_core.mach.Cond} {label : U32}
    (hop : c.op = .Jcc cond label) {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at c.pB mf label = ok (some stub)) (hcolS : stub.collects = true)
    (hff : mach_verify.segprod.frame_fits mf = ok true) :
    ∃ (roots kept : alloc.vec.Vec opt_verify.seg.Loc) (room : U32) (sg : opt_verify.seg.SymStep)
      (frame : I64) (i0 : Usize) (scF : mach_verify.segprod.StubScan),
      c.pA.steps.val[c.prev'.val]? = some sg ∧ sg.kind = .Gc stub.sp roots kept room ∧
      c.sp' = c.sp ∧ stub.sp ≠ opt_verify.seg.NONE ∧ stub.sp.val < mf.safepoints.val.length ∧
      Relation.ReflTransGen (ScanStep c.pB mf frame) (scan0 i0) scF ∧
      scF.back = stub.back ∧ scF.sp = stub.sp ∧
      ∀ {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
        {signals : W → List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
        {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = true → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) →
        Arch.x86.spReg = c.pB.ri.sp.val → ArgsApart c.pB → LabelsAgree c.pB mf.ops.val →
        (∀ (i : Nat) (l : U32), mf.ops.val[i]? = some (.Jmp l) → l ≠ opt_verify.seg.NONE) →
        ∀ {a b : mach_verify.segprod.StubScan} {m0 mF : BeamcProofs.Sim.MState},
        m0.pc = (scan0 i0).i.val → PreRun c.pB mf frame (scan0 i0) m0 a s.m →
        ScanStep c.pB mf frame a b → b.called = true → PostRun c.pB mf frame b s'.m scF mF →
        s'.m.pc = b.i.val →
        MfIn Arch.x86.csrs P s.func mf →
        ∀ {sym : beamc_core.mach.RtSym}, mf.ops.val[s.m.pc]? = some (.CallRt sym stub.sp) →
        ((s.m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ s.stackTop.toNat →
        (s.m.regs Arch.x86.spReg).toNat % 8 = 0 →
        (∀ l ∈ callerRoots Arch.x86 P s, ∀ a, l = Loc.slot a →
          (a.toNat : Int) + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∨
            ((s.m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ a.toNat) →
        Separated Arch.x86 abi s → s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat →
        opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        (∀ d : U8, mach_verify.segprod.is_arg_reg c.pB d = ok true →
          d.val ≠ 3 ∧ d.val ≠ 5 ∧ d.val ≠ 12) →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState},
        WFC ar1 → c.arA.nodes.val <+: ar1.nodes.val → c.arA.overflow = false →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ →
          s.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv) →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
          ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
          (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
            (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
              s'.read l = g (s.read l)) →
          HeapZone Zn' ar1 st' E ρ g) →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → ∀ e ∈ st'.mem.val, ∀ k,
          (wArena ar1)[e.2.2.val]? = some (.Csr k) →
          InStack Arch.x86 s (ρ e.1.val).toNat ∧ (ρ e.1.val).toNat % 8 = 0) →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ →
          ∀ e ∈ st'.mem.val, ∀ k, (wArena ar1)[e.2.2.val]? = some (.Csr k) →
          Loc.slot (ρ e.1.val) ∉ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites) →
        (∀ e ∈ st'.mem.val, ∀ k, (wArena ar1)[e.2.2.val]? = some (.Csr k) →
          ∃ r, (r, e.1) ∈ st1.csr_homes.val) →
        ∀ {arH0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {slotsV : alloc.vec.Vec (U32 × I64)}
          {homes : alloc.vec.Vec (U32 × U32)},
        certcheck_mach.csr_home_nodes arH0 (alloc.vec.Vec.deref slotsV) = ok (homes, arS) →
        st1.csr_homes = homes → arS.nodes.val <+: ar1.nodes.val → arS.overflow = false →
        slotsV.val.map (fun p => (p.1.val, p.2.val)) =
          BeamcProofs.RouteB.E2.CsrSlots.slotsSpec [3, 5, 12] mf.saved_csr_mask.val →
        c.sp.val = -(mf.frame_size.val : Int) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx →
        GcSite Zn Zn' (Reads.ofState m0) (Reads.ofState mF) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref kept) ar1 st1 st' := by
  have h := c.eq
  rw [hr] at h
  generalize c.op = op at h hop
  subst hop
  obtain ⟨hj, hsp, -⟩ := one_op_jcc h
  obtain ⟨roots, kept, hgc, hroots, hok, hcs⟩ := jcc_stub_gc hst hj
  obtain ⟨hn, hl⟩ := hcs hcolS
  obtain ⟨q, -, -, sg, hsg, room, -, hk⟩ := hgc
  obtain ⟨rr, hsplitEq, -, hbr⟩ := hroots
  obtain ⟨more, hmoreEq, hsub, -⟩ : ∃ more,
      mach_verify.segprod.stub_row_roots mf c.arB stub.sp c.sp stub.slots = ok (more, c.arA) ∧
      (∀ l ∈ roots.val, l ∈ rr.val ∨ l ∈ more.val) ∧ ∀ l ∈ rr.val, l ∈ roots.val := by
    rcases hbr with ⟨e, -⟩ | ⟨-, hb⟩
    · exact absurd e hn
    · exact hb
  obtain ⟨-, hmore⟩ := stub_row_roots_spec hmoreEq
  obtain ⟨frame, i0, scF, hrun, hback, -, hspS, hfin, hls, hsl, hreg, hslots, hnn, hslotF, hnc,
    hsplit, hkeptNR, hokRow, hbelow, hfit⟩ := stub_prod_facts hst hsplitEq hok hff
  refine ⟨roots, kept, room, sg, frame, i0, scF, hsg, hk, hsp, hn, hl, hrun, hback, hspS, ?_⟩
  intro abi P runtime signals row s s' tr sat hcol hres hws xg hspR hargs hla hnone a b m0 mF hpc0
    hpre hab hbc hpost hpcB hin sym hopS hframeIn hsp8 hcallers hsep hlo noNone argsNotCsr
    Zn Zn' ar1 st1 st' wf pre no pin heapZone homeIn homeNotRoot hcarryHome arH0 arS slotsV homes
    hstartH hst1 hpreS hnoS hslotsV hspo zStack zCtx
  exact e2_gcStubProd (roots := alloc.vec.Vec.deref roots) (kept := alloc.vec.Vec.deref kept) sat hcol hres hws xg hspR hargs hla hnone rfl rfl rfl rfl hpc0 hpre hab hbc
    hpost hpcB hfin hls hsl hreg hslots hsplit (by simp [alloc.vec.Vec.deref]) (fun l hm => hsub l (by simpa [alloc.vec.Vec.deref] using hm)) hin hopS hn hl hnn hkeptNR
    hslotF hframeIn hsp8 hcallers hsep hlo (hmore hl) (hokRow hn hl) (by simpa [alloc.vec.Vec.deref] using noNone) argsNotCsr hnc wf pre no
    pin heapZone homeIn homeNotRoot hbelow hcarryHome hstartH hst1 hpreS hnoS hslotsV rfl hfit hspo
    rfl zStack zCtx

end stub

end BeamcProofs.CertCheck.SegprodGcDispatch
