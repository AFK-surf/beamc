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
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt CsrHomesHeld SavedOk savedKeep_of_row csrSite_homeCsr)

variable {W : Type}

set_option maxHeartbeats 1000000 in
/-- **`segSound_gc_callRt`** (E2, T6 inline): a `Gc{safepoint, roots, kept, room}` step pushed by a
`one_op` call on `CallRt Yield | GcAlloc` at the machine's `pc` is a `GcSite` of the machine's
collecting step, in any well-formed checker arena extending the call's. `kept` is empty, the
stack offset unchanged, no writes. Named premises: the row (`RowSat`, collecting, resuming at the
next op, writing no slot), `MfIn`, `safepoint ≠ NONE` and `Reg NONE ∉ roots` (checker), and
`gcSite_collect`'s `pin` / `heapZone` / `frame` / zones. `saved` is `apply_gc`'s `with_csrs kept`; its
registers and the entry words come from `HomesAt` and CSR-HOMES-HELD at the call (`savedKeep_of_row`,
`csrSite_homeCsr`: the entry words after are those at the homes, `homeCsr` of `s'`). -/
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
        {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
          List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
        {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = true → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) →
        MfIn Arch.x86.csrs P s.func mf → s.m.pc = c.pos.val →
        safepoint ≠ opt_verify.seg.NONE → opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
          {pin' : Nat → Option (BitVec 64)}
          {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
          {en : Bool} {sv : alloc.vec.Vec opt_verify.seg.Loc},
        certcheck_mach.with_csrs (alloc.vec.Vec.deref kept) = ok sv →
        WFC ar1 → c.arA.nodes.val <+: ar1.nodes.val → c.arA.overflow = false →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E →
          s.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv) →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
          (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
            (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
              s'.read l = g (s.read l)) →
          HeapZone Zn' ar1 st1 st' E ρ g ∧
            ∀ b k w, 0 < w.val →
              certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
              b ∈ st1.ctx_slots.val → b.val < ar1.nodes.val.length →
              (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
              Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val) →
        HomesAt Arch.x86 P s en Zn ar1 st1 PE → CsrHomesHeld Arch.x86 ar1 st1 en →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                       csr := fun k => some (homeCsr Arch.x86 P s' k),
                       live := GcLiveAt en (Reads.ofState s.m) (alloc.vec.Vec.deref roots) ar1 E ρ }) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx → en = true →
        GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (pin := pin') vn (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) ar1 st1 st'
          (homeCsr Arch.x86 P s') en PE PE' := by
  have h := c.eq
  rw [hr] at h
  have atOp := c.atOp
  generalize c.op = op at h hop atOp
  subst hop
  obtain ⟨-, rootsG, -, -, hroots, hkG, -⟩ := one_op_callRtGc hs h
  obtain ⟨roots0, hk0, hw, hsp, hg, -, hrow, href⟩ := e2_gcCallRt hs h
  rw [hk] at hk0 hkG
  cases hk0
  cases hkG
  refine ⟨rfl, rfl, rfl, hw, hsp, hg, ?_⟩
  intro abi P runtime signals row s s' tr sat hc hres hws xg hin hpc hn noNone
    Zn Zn' ar1 st1 st' pin' vn PE PE' en sv hsv wf pre no pin heapZone hm held frame zStack zCtx hEn
  have refused : ¬ (roots.val = [.Reg opt_verify.seg.NONE]) := by
    intro e; rw [e] at noNone; exact noNone (List.mem_singleton_self _)
  have hf : Framed mf safepoint c.sp := by
    by_contra hf; exact refused (href (.inl hf)).1
  have hl : safepoint.val < mf.safepoints.val.length := by
    by_contra hl; exact refused (href (.inr ⟨hn, by omega⟩)).1
  have hop' : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint) := hpc ▸ atOp
  have savedOk : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true →
      SavedOk Arch.x86 r.val := by
    intro r hr
    rcases BeamcProofs.CertCheck.SegprodGcStubMach.with_csrs_mem hsv _
      (by simpa [alloc.vec.Vec.deref] using loc_in_reg hr) with h | ⟨r', e, h⟩
    · simp [alloc.vec.Vec.deref] at h
    · cases e; exact .inl h
  obtain ⟨hfn, hent, hspS⟩ : s'.func = s.func ∧ s'.entered = s.entered ∧
      s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by
    have h := sat
    unfold RowSat at h
    simp only [hres] at h
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  exact gcSite_collect sat hc hres hws xg hin hop' hn hl (by simpa [alloc.vec.Vec.deref] using hrow hl hn hf) (by simpa [alloc.vec.Vec.deref] using noNone) wf pre no pin
    heapZone
    (savedKeep_of_row sat hc hres hws xg savedOk (by
      simpa [alloc.vec.Vec.deref] using
        BeamcProofs.CertCheck.GcRootsCover.ownRoots_callRt hin hop' hroots hn hl hf) hm held)
    (csrSite_homeCsr hm hfn hspS (fun h => hent.trans h) (fun h => .inl (hent.symm.trans h)) savedOk)
    frame zStack zCtx hEn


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
    · rw [hfr.2.1 hs]; exact .inl rfl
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
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {x y : Pt} (a : Absorb mf sigs atoms p0 x y)
    (h : OffOK mf x.2) :
    OffOK mf y.2 := by
  induction a with
  | refl x => exact h
  | goto c hx hr np ok nc rest ih =>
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
    {cuts : Slice (U32 × U32)}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar')) :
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
      scE.called = true ∧ scF.saves = scE.saves ∧ scF.loads = scE.loads ∧ scF.sp = scE.sp := by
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
      obtain ⟨hc, -, -, -, -, -, -, hsp, hsv, hld, hj⟩ := hso
      rcases hj with ⟨-, -, -, tgt, -, -, -, -, h⟩ | ⟨-, -, h⟩
      · exact absurd (h.trans hb) hF
      · exact ⟨scE, hrun, by rw [h]; exact hop, hb, hc, hsv, hld, hsp⟩
    | _ => exact hso.elim

set_option maxHeartbeats 3000000 in
/-- **`segSound_gc_stub`** (E2, T6 cold stub): a `one_op` call on `Jcc cond label` that returned `Ok`,
`label` a collecting stub's (`stub_at`), pushed a `Gc{stub.sp, roots, kept, room}` step at `prev'`.
The stub's scan up to its `Jmp back` (`scan0 i0 →* scE`, from the op after the label, `ScanAt`, in the
producer's frame, `FrameIs`) is exposed for the machine's run, which `SegprodGcStubTrack.stub_runs` cuts at
the call from any trajectory through the stub; for any run
of the machine through the stub in lock step with it (`PreRun` / the call / `PostRun`) whose call
`s → s'` satisfies a collecting row, the step is a `GcSite` from the op after the stub's label (`m0`, at `i0`) to its
`Jmp back` (`mF`), in any well-formed checker arena extending the call's. Producer premises:
x86-64's register roles (`hri`: `regs_of (reg_info target)` with `target = LinuxX86_64`, which `produce` alone accepts, `ERR_TARGET`), the label table
(`hlp`: `Inv.lp`), `frame_fits` (`frame_fits_of_produce`), the walk's offset (`hoff`: `OffOK`,
which gives `spo = -frame`); program premises (the certificate checker's `ProgOk.labels`):
`LabelsBelow`, F0's `LabelsUnique`; the checker's `Reg NONE ∉ roots`, its CSR homes
(`HomesAt` at the stub's label) and CSR-HOMES-HELD; and the machine's own facts (the run through the
stub, the collecting row, the frame and stack layout, `heapZone`). The entry words after the step are
those at the homes at the `Jmp back`, which are the ones the call left (last conjunct). -/
theorem segSound_gc_stub {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {cond : beamc_core.mach.Cond} {label : U32}
    (hop : c.op = .Jcc cond label) {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at c.pB mf label = ok (some stub)) (hcolS : stub.collects = true)
    (hff : mach_verify.segprod.frame_fits mf = ok true) (hoff : OffOK mf c.sp)
    (hri : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok c.pB.ri)
    (hlp : BeamcProofs.CertCheck.SegprodTrace.LP mf c.pB.label_pos)
    (below : BeamcProofs.CertCheck.SegprodTrace.LabelsBelow mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val) :
    ∃ (roots kept : alloc.vec.Vec opt_verify.seg.Loc) (room : U32) (sg : opt_verify.seg.SymStep)
      (frame : I64) (i0 : Usize) (scE : mach_verify.segprod.StubScan),
      c.pA.steps.val[c.prev'.val]? = some sg ∧ sg.kind = .Gc stub.sp roots kept room ∧
      (∀ j (b : opt_verify.seg.SymStep), c.pB.steps.val.length ≤ j → c.pA.steps.val[j]? = some b →
        IsGc b.kind → j = c.prev'.val) ∧
      c.sp' = c.sp ∧ stub.sp ≠ opt_verify.seg.NONE ∧ stub.sp.val < mf.safepoints.val.length ∧
      ScanAt c.pB label i0 ∧ FrameIs c.pB frame ∧
      Relation.ReflTransGen (ScanStep c.pB mf frame) (scan0 i0) scE ∧
      mf.ops.val[scE.i.val]? = some (.Jmp stub.back) ∧ scE.back = opt_verify.seg.NONE ∧
      scE.called = true ∧ scE.sp = stub.sp ∧
      ∀ {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
        {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
          List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
        {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = true → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) →
        ∀ {a b : mach_verify.segprod.StubScan} {m0 mF : BeamcProofs.Sim.MState},
        m0.pc = (scan0 i0).i.val → PreRun c.pB mf frame (scan0 i0) m0 a s.m →
        ScanStep c.pB mf frame a b → b.called = true → PostRun c.pB mf frame b s'.m scE mF →
        s'.m.pc = b.i.val →
        MfIn Arch.x86.csrs P s.func mf →
        ∀ {sym : beamc_core.mach.RtSym}, mf.ops.val[s.m.pc]? = some (.CallRt sym stub.sp) →
        ((s.m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ s.stackTop.toNat →
        (s.m.regs Arch.x86.spReg).toNat % 8 = 0 →
        (∀ l ∈ callerRoots Arch.x86 P s, ∀ a, l = Loc.slot a →
          (a.toNat : Int) + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∨
            ((s.m.regs Arch.x86.spReg).toNat : Int) + ((mf.frame_size.val : Int) -
              8 * (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length) ≤ a.toNat) →
        Separated Arch.x86 abi s → s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat →
        opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
          {pin' : Nat → Option (BitVec 64)}
          {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
          {en : Bool} {sv : alloc.vec.Vec opt_verify.seg.Loc},
        certcheck_mach.with_csrs (alloc.vec.Vec.deref kept) = ok sv →
        WFC ar1 → c.arA.nodes.val <+: ar1.nodes.val → c.arA.overflow = false →
        (∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E →
          s.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv) →
        (RootsAt abi P row s s' (Reads.ofState m0) (Reads.ofState mF) Zn ar1 st1 PE (alloc.vec.Vec.deref roots) →
          ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
          (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
            (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
              s'.read l = g (s.read l)) →
          HeapZone Zn' ar1 st1 st' E ρ g ∧
            ∀ b k w, 0 < w.val →
              certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
              b ∈ st1.ctx_slots.val → b.val < ar1.nodes.val.length →
              (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
              Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val) →
        HomesAt Arch.x86 P { s with m := m0 } en Zn ar1 st1 PE → CsrHomesHeld Arch.x86 ar1 st1 en →
        (RootsAt abi P row s s' (Reads.ofState m0) (Reads.ofState mF) Zn ar1 st1 PE (alloc.vec.Vec.deref roots) →
          ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
          PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                       csr := fun k => some (homeCsr Arch.x86 P { s' with m := mF } k),
                       live := GcLiveAt en (Reads.ofState m0) (alloc.vec.Vec.deref roots) ar1 E ρ }) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx → en = true →
        GcSite Zn Zn' (Reads.ofState m0) (Reads.ofState mF) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (pin := pin') vn (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) ar1 st1 st'
          (homeCsr Arch.x86 P { s' with m := mF }) en PE PE' ∧
        ∀ r ∈ Arch.x86.csrs,
          homeCsr Arch.x86 P { s with m := m0 } r = homeCsr Arch.x86 P s r ∧
          homeCsr Arch.x86 P { s' with m := mF } r = homeCsr Arch.x86 P s' r := by
  have h := c.eq
  rw [hr] at h
  generalize hcop : c.op = op at h hop
  subst hop
  obtain ⟨hj, hsp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_stub (by rw [c.atOp, hcop]) hst (by simp) h
  obtain ⟨roots, kept, hgc, hroots, hok, hcs, -⟩ := jcc_stub_gc hst hj
  obtain ⟨hn, hl⟩ := hcs hcolS
  obtain ⟨q, -, -, sg, hsg, room, -, hk, huniq⟩ := hgc
  obtain ⟨rr, hsplitEq, -, hbr⟩ := hroots
  obtain ⟨more, hmoreEq, hsub, -, hregR⟩ : ∃ more,
      mach_verify.segprod.stub_row_roots mf c.arB stub.sp c.sp stub.slots = ok (more, c.arA) ∧
      (∀ l ∈ roots.val, l ∈ rr.val ∨ l ∈ more.val) ∧ (∀ l ∈ rr.val, l ∈ roots.val) ∧
      (∀ r : U32, r ∉ stub.regs.val → opt_verify.seg.Loc.Reg r ∈ more.val →
        opt_verify.seg.Loc.Reg r ∈ roots.val) := by
    rcases hbr with ⟨e, -⟩ | ⟨-, hb⟩
    · exact absurd e hn
    · exact hb
  obtain ⟨-, hmore⟩ := stub_row_roots_spec hmoreEq
  obtain ⟨frame, i0, scF, hat0, hfis, hrunF, hback, hbne, hspF, hfin, hls, hsl, hreg, hslots, hnn, hslotF, hnc,
    hsplit, hkeptNR, hokRow, hbelow, hfit⟩ := stub_prod_facts hst hsplitEq hok hff
  obtain ⟨scE, hrun, hjmp, hbE, hcE, hsv, hld, hspE⟩ := scan_before_back hrunF rfl (by rw [hback]; exact hbne)
  rw [hback] at hjmp
  rw [hsv] at hfin hls hsl hreg hslots hnn hslotF hnc
  rw [hld] at hls hsl
  refine ⟨roots, kept, room, sg, frame, i0, scE, hsg, hk, huniq, hsp, hn, hl, hat0, hfis, hrun, hjmp, hbE,
    hcE, hspE.symm.trans hspF, ?_⟩
  intro abi P runtime signals row s s' tr sat hcol hres hws xg a b m0 mF hpc0
    hpre hab hbc hpost hpcB hin sym hopS hframeIn hsp8 hcallers hsep hlo noNone
    Zn Zn' ar1 st1 st' pin' vn PE PE' en sv hsv wf pre no pin heapZone hm held frame' zStack zCtx hEn
  have hspR : Arch.x86.spReg = c.pB.ri.sp.val := (ri_x86 hri).2.1.symm
  have hargs : ArgsApart c.pB := argsApart_x86 hri
  have hla : LabelsAgree c.pB mf.ops.val := labelsAgree_of hlp below uniq
  have hnone : NoLabelNone mf.ops.val := noLabelNone_of below
  have argsNotCsr : ∀ d : U8, mach_verify.segprod.is_arg_reg c.pB d = ok true →
      d.val ≠ 3 ∧ d.val ≠ 5 ∧ d.val ≠ 12 := fun d hd => by
    obtain ⟨-, -, h3, h5, h12⟩ := args_x86 hri hd
    exact ⟨h3, h5, h12⟩
  have hregsNone : opt_verify.seg.NONE ∉ stub.regs.val := by
    rw [hreg]
    intro hm
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
    have h256 := scan_saves_small hrun rfl x hx
    rw [hx1] at h256
    have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt_verify.seg.NONE core.num.U32.MAX
      rfl
    omega
  -- a stub at an unframed offset has the root `Reg NONE` (refused)
  have hf : Framed mf stub.sp c.sp := by
    by_contra hf
    have hin' := hregR _ hregsNone (stub_row_roots_unframed hmoreEq hf)
    exact noNone hin'
  -- framed with a safepoint, the offset is nonzero or the frame empty, and `OffOK` leaves `-frame`
  have hspo : c.sp.val = -(mf.frame_size.val : Int) := by
    have hf' := hf
    unfold Framed at hf'
    simp only [hn, ↓reduceIte] at hf'
    rcases hoff with h0 | h0
    · rcases hf' with hne | hz
      · exact absurd (IScalar.eq_of_val_eq (by simpa using h0)) hne
      · rw [h0, hz]; simp
    · exact h0
  -- the row's register roots are callee-saved, so no stub register, and so roots of the step
  have ownRoots : ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots s.func (s.m.pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ (alloc.vec.Vec.deref roots).val := by
    intro r hr
    rw [stackRoots_callRt hin hopS hn hl, Option.getD_some, List.mem_filterMap] at hr
    obtain ⟨x, hx, hxr⟩ := hr
    have hroot := isRegRoot_of_abs hxr
    have hmoreR := stub_row_roots_cover hmoreEq hn hl hf x hx r hroot
    have h3 : r.val = 3 ∨ r.val = 5 ∨ r.val = 12 := by
      have := List.mem_of_getElem? hroot.2.2
      simpa using this
    have hns : r ∉ stub.regs.val := by
      rw [hreg]
      intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      have := hnc y hy; omega
    simpa [alloc.vec.Vec.deref] using hregR r hns hmoreR
  have savedIn : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true →
      opt_verify.seg.Loc.Reg r ∈ kept.val ∨ r.val ∈ Arch.x86.csrs := by
    intro r hr
    rcases with_csrs_mem hsv _ (by simpa [alloc.vec.Vec.deref] using loc_in_reg hr) with h | ⟨r', e, h⟩
    · exact .inl (by simpa [alloc.vec.Vec.deref] using h)
    · cases e; exact .inr h
  exact e2_gcStubProd (roots := alloc.vec.Vec.deref roots) (saved := alloc.vec.Vec.deref sv) sat hcol
    hres hws xg hspR hargs hla hnone rfl rfl rfl rfl hpc0 hpre hab hbc hpost hpcB hfin hls hsl hreg
    hslots hsplit savedIn ownRoots
    (fun l hm => hsub l (by simpa [alloc.vec.Vec.deref] using hm)) hin hopS hn hl hnn hkeptNR hslotF
    hframeIn hsp8 hcallers hsep hlo (hmore hl) (hokRow hn hl)
    (by simpa [alloc.vec.Vec.deref] using noNone) argsNotCsr hnc wf pre no pin heapZone hm held hbelow
    hfit frame' zStack zCtx hEn

end stub

end BeamcProofs.CertCheck.SegprodGcSiteDispatch
