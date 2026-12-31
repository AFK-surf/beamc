import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.StoreKeep

/-!
# E2 T6: `GcSite` (v4) at an inline collection point (P3)

`GcMachProd.GcSite` (#1733 v4, on `Reads` and zones) from the machine's step at an inline
collection point (`RowSat` of its row, resuming at the next op, writing no stack slot) and the
producer's `Gc` step (`SegprodGcInline.e2_gcCallRt` / `e2_gcGrow`), with
`R = Reads.ofState s.m`, `R' = Reads.ofState s'.m`:

* `gcSite_collect`: a collecting row (`CallRt Yield`, `CallRt GcAlloc`): `g` is the `RelocFn`
  of `RowSat`'s collect branch (beside `Relocated`), `view'` is `heapView s'`; the roots are a
  safepoint row's `RootOf`s;
* `gcSite_keep`: a non-collecting row (`MachOp::GrowStack`, the `.grow` row): `g = id`,
  `view' = heapView s'` (`ReprKept`); the roots are the argument registers, which the row keeps.

`saved` is `with_csrs kept`, the callee-saved registers here (segprod's inline `Gc` step has
`kept = []`). `GcSite.keptReg` and `GcSite.csr` are taken as they are; `CsrSiteMach.lean` gives both
at a row resuming at the next op.
Named premises: `Reg NONE ∉ roots` (from `check_segment`'s acceptance by `roots_ok_noNone`:
`roots_ok` refuses `Reg(NONE)`, which `gc_roots` makes for an out-of-range CSR index and a
negative slot offset; a `RootOf` slot has a non-negative offset, `gc_roots_row`), `pin` (the producer's `PinInv`: SP is
`SpEntry + sp`), the checker's arena extends the producer's (`wf`, `pre`, `no`), for `GrowStack`
the argument registers are among the row's kept ones, and one fact about the coherent
valuation that `Coh` does not carry yet (RULES.md `HEAP-ZONE`, owner V2). The old view's pin
`E.view ≤ heapView s` (VIEW-PIN) is `GcSite.move`'s hypothesis (#1780, from `CohAt`), and the new
view is `heapView s'` itself (`view' = hv'`):
* `heapZone` (HEAP-ZONE): the term words the collected state names, at their relocated bases,
  lie in the new heap zone `Zn'.heap`; and `Zn'` keeps `Zn`'s stack and `ctx` zones.
-/

namespace BeamcProofs.CertCheck.SegprodGcSite

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.WalkGcStep (SavedKeep)
open BeamcProofs.CertCheck.Region (Zones TermWord)
open BeamcProofs.CertCheck.EvalStable (evalC)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn)

variable {W : Type}

/-- `HeapView.Le` is reflexive. -/
theorem viewLe_refl' (h : BeamcProofs.Sim.HeapView) : h.Le h :=
  .refl h

/-- `loc_in` of an empty list finds nothing. -/
theorem loc_in_nil {ls : Slice opt_verify.seg.Loc} (h0 : ls.val = []) (r : U32) :
    certcheck_mach.loc_in ls (.Reg r) = ok true → False := by
  intro h
  have := loc_in_reg h
  rw [h0] at this
  exact List.not_mem_nil this

/-! ## An immediate's representation reads no memory -/

theorem tag3 {w : BitVec 64} (h : w &&& 3#64 = 3#64) : w.toNat % 4 = 3 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at this
  have h3 : (3#64).toNat = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

theorem RefinesVal.imm {m m' : BeamcProofs.Spec.Mem} :
    ∀ {u : UInt64} {o : BeamcProofs.Spec.Val}, u.toNat % 4 = 3 →
      BeamcProofs.Spec.RefinesVal m u o → BeamcProofs.Spec.RefinesVal m' u o := by
  intro u o t rv
  cases rv with
  | small h => exact .small h
  | atom h => exact .atom h
  | nil => exact .nil
  | pid h => exact .pid h
  | cons al lt =>
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at t; omega
  | tuple al lt =>
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at t; omega
  | float al lt =>
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at t; omega
  | bignum al lt =>
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at t; omega

theorem ofNat_tag {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 3) :
    ¬ (BitVec.ofNat 64 (p + k) &&& 3#64 = 3#64) := fun h => by
  have := tag3 h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **An immediate-tagged word represents the same value in every view**: none of its
representations reads the view (the boxed and list cases have primary tag `10` / `01`). -/
theorem FullRepr.imm {h h' : HeapView} :
    ∀ {w : BitVec 64} {v : BeamcProofs.Spec.FullVal}, w &&& 3#64 = 3#64 → FullRepr h w v → FullRepr h' w v
  | w, _, t, .legacy ⟨old, rv, eq⟩ hc =>
    .legacy ⟨old, RefinesVal.imm (by
      have := tag3 t
      simp only [wordU, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt w.isLt]; exact this) rv, eq⟩ hc
  | _, _, t, .binary al lt _ => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .subBinary al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .cons al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .tuple al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .closure al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .flatMap al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .hamtMap al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .exportFun al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, t, .entity al lt .. => absurd t (ofNat_tag al lt (by omega))
  | _, _, _, .port hn => .port hn

/-! ## The site -/

/-- The zone clause of `GcSite.move` for a relocation `g` (HEAP-ZONE's conclusion), for the nodes the base
state `st1` names: a barrier's new result is none of them (BAR-RES-NEW). -/
def HeapZone (Zn' : Zones) (ar1 : Arena) (st1 st' : Coh.MState) (E : WEnv) (ρ : Nat → BitVec 64)
    (g : BitVec 64 → BitVec 64) : Prop :=
  ∀ b k w, 0 < w.val → TermWord b k w st' → BeamcProofs.CertCheck.Live.StateNode st1 b.val →
    ((wArena ar1)[b.val]?.any isValueNode) = true →
    (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
    Zn'.heap (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val

/-- The frame part of `RowSat` at a row resuming at the next op with no written stack slots. -/
theorem rowSat_frame {arch : Arch} {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat arch abi P runtime signals row s tr s')
    (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s) :
    s'.m.regs arch.spReg = s.m.regs arch.spReg ∧
    s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg ∧
    (∀ r ∈ row.regsKept, s'.m.regs r = s.m.regs r) ∧
    (∀ f, CtxReal abi f → row.ctxWrites f = false → ctxWord abi s' f = ctxWord abi s f ∨
      (row.collects = true ∧ (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i))) ∧
    (∀ a, InStack arch s a → a % 8 = 0 →
      s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
      (row.collects = true ∧
        Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m)
          row.ctxWrites)) ∧
    (if row.collects then
      Relocated arch abi P (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      RelocFn arch abi P (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m)
        row.ctxWrites → s'.m.regs r = s.m.regs r)
    else
      (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
      ReprKept arch P s s' ∧ s'.proc.dict = s.proc.dict ∧ s'.proc.peers = s.proc.peers ∧
      (row.sem.ownsMailbox = false →
        s'.proc.mailbox.take s.proc.mailbox.length = s.proc.mailbox)) := by
  unfold RowSat at sat
  simp only [hres] at sat
  obtain ⟨⟨-, -, -, -, hsp⟩, -, -, -, -, -, -, -, -, hctx, hkept, hcw, hst, hcol, -⟩ := sat
  have hcol' : (if row.collects then
      Relocated arch abi P (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      RelocFn arch abi P (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m)
        row.ctxWrites → s'.m.regs r = s.m.regs r)
    else
      (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
      ReprKept arch P s s' ∧ s'.proc.dict = s.proc.dict ∧ s'.proc.peers = s.proc.peers ∧
      (row.sem.ownsMailbox = false →
        s'.proc.mailbox.take s.proc.mailbox.length = s.proc.mailbox)) := by
    split
    · next h => simp only [h, ↓reduceIte] at hcol; exact ⟨hcol.1 xg, hcol.2.1 xg, hcol.2.2⟩
    · next h => simp only [h, Bool.false_eq_true, ↓reduceIte] at hcol; exact ⟨hcol.1, hcol.2.1, hcol.2.2.1 xg, hcol.2.2.2.1, hcol.2.2.2.2.1, hcol.2.2.2.2.2.1⟩
  refine ⟨hsp, hctx, hkept, hcw, fun a ha h8 => ?_, hcol'⟩
  rcases hst trivial a ha h8 with hw | h | h
  · exfalso
    obtain ⟨base, len, hm, -, -⟩ := hw
    rw [hws] at hm
    exact List.not_mem_nil hm
  · exact .inl h
  · exact .inr h

/-- **`GcSite` across a collecting row** (general form): the machine's step `s → s'` satisfies a
collecting row resuming at `pc + 1`, and each producer root is carried by one root location `l`
of that row (`machRoots` at `pc + 1`): its word before the event is `s.read l`, after it
`s'.read l`. `R` / `R'` are the reads at the producer's `Gc` step, which may be other states
than `s` / `s'`: at a T6 cold stub (G7, `e2_gcStubProd`) the `Gc` step spans
saves → `CallRt` → restores, a register root `r` being carried by its save slot. `Coh` is taken
on `R`. At an inline `CallRt` `R = Reads.ofState s.m`, `l` is the root itself
(`gcSite_collect_mem`). `keptReg` (`SavedKeep`) and `csr` (`CsrSite`, the entry CSR words after the
event): at an inline `CallRt` from `CsrSiteMach.savedKeep_of_row` / `csrSite_homeCsr`; at a cold
stub (`R` / `R'` around the saves and restores) the user's, for the stub's own saves and restores
(RULES GCSITE-COLLECT-HOMEKEEP, G7). -/
theorem gcSite_collect_at {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {R R' : Reads} {roots saved : Slice opt_verify.seg.Loc}
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
    {csrW : Nat → BitVec 64} {en : Bool}
    (regAt : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      ∃ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        R.reg r.val = s.read l ∧ R'.reg r.val = s'.read l)
    (slotAt : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E →
      ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ∃ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
          R.mem.read64 (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ R ad.val) = s.read l ∧
          R'.mem.read64 (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ R ad.val) = s'.read l)
    (heapZone : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → E.valNode = vn →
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
          Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val)
    (keptReg : SavedKeep R R' roots saved ar1 st1)
    (csr : CsrSite Zn R R' csrW en saved ar1 st1 st' PE)
    (frame : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
      PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                   csr := fun k => some (csrW k), live := GcLiveAt en R roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx)
    (hEn : en = true) :
    GcSite Zn Zn' R R' (heapView Arch.x86 P s) (heapView Arch.x86 P s') (pin := pin') vn roots saved ar1 st1 st' csrW en PE PE' := by
  obtain ⟨-, -, -, -, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, ↓reduceIte] at hcol
  obtain ⟨hrel, hfn, -⟩ := hcol
  obtain ⟨hrep, -, -, -, -, -⟩ := hrel
  obtain ⟨g, gImm, gRoots⟩ := hfn
  refine ⟨fun E ρ φ coh hP hpin evn cv le => ?_, keptReg, csr,
    fun h => Bool.noConfusion (hEn.symm.trans h), zStack, zCtx⟩
  have guard : ∀ {x : BitVec 64}, (x &&& 3#64 = 3#64 ∨ ∃ v, FullRepr E.view x v) →
      (x &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) x v) :=
    fun h => h.imp_right fun ⟨v, hv⟩ => ⟨v, FullRepr.mono le hv⟩
  refine ⟨g, heapView Arch.x86 P s', rfl, frame E ρ φ coh hP hpin evn cv le,
    fun h => Bool.noConfusion (hEn.symm.trans h), gImm, fun r hr => ?_, fun ad w hm => ?_,
    fun w v t hv => FullRepr.imm t hv, heapZone E ρ φ coh hP evn cv le g gImm gRoots⟩
  · obtain ⟨l, hm, e, e'⟩ := regAt r hr
    rw [e, e']
    exact ⟨fun h => gRoots _ hm (guard h), fun v hv => hrep _ hm v hv⟩
  · obtain ⟨l, hm', e, e'⟩ := slotAt E ρ φ coh hP ad w hm
    rw [e, e']
    exact ⟨fun h => gRoots _ hm' (guard h), fun v hv => hrep _ hm' v hv⟩

/-- **`GcSite` at a collecting row, from root membership**: the machine's step satisfies a
collecting row that resumes at `pc + 1`, and every producer root is a root of that row
(`machRoots` at `pc + 1`): a register root directly, a slot root at its address under `Coh`.
Shared by the inline `CallRt` (`gcSite_collect`) and the T6 cold stubs (G7, `e2_gcStubProd`),
whose roots are the stub-saved registers and the unsaved register roots. -/
theorem gcSite_collect_mem {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {roots saved : Slice opt_verify.seg.Loc}
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
    {csrW : Nat → BitVec 64} {en : Bool}
    (regIn : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      Loc.reg r.val ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites)
    (slotIn : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E →
      ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        Loc.slot (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState s.m) ad.val) ∈
          machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites)
    (heapZone : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → E.valNode = vn →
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
          Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val)
    (keptReg : SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1)
    (csr : CsrSite Zn (Reads.ofState s.m) (Reads.ofState s'.m) csrW en saved ar1 st1 st' PE)
    (frame : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
      PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                   csr := fun k => some (csrW k), live := GcLiveAt en (Reads.ofState s.m) roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx) (hEn : en = true) :
    GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView Arch.x86 P s) (heapView Arch.x86 P s') (pin := pin') vn roots saved ar1 st1 st' csrW en PE PE' :=
  gcSite_collect_at sat hc hres hws xg (fun r hr => ⟨_, regIn r hr, rfl, rfl⟩)
    (fun E ρ φ coh hP ad w hm => ⟨_, slotIn E ρ φ coh hP ad w hm, rfl, rfl⟩) heapZone keptReg csr frame zStack zCtx hEn

/-- **`GcSite` at a collecting inline `CallRt`** (`Yield`, `GcAlloc`): the machine's step
satisfies a collecting row, and the producer's roots are `RootOf` the call's safepoint row
(`e2_gcCallRt`, safepoint present). -/
theorem gcSite_collect {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf)
    {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {sp : I64} {ar : XA} {roots saved : Slice opt_verify.seg.Loc}
    (hall : ∀ l ∈ roots.val, RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar l)
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val)
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
    {csrW : Nat → BitVec 64} {en : Bool}
    (wf : WFC ar1) (pre : ar.nodes.val <+: ar1.nodes.val) (no : ar.overflow = false)
    (pin : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E →
      s.m.regs Arch.x86.spReg = E.spEntry + sp.bv)
    (heapZone : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → E.valNode = vn →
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
          Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val)
    (keptReg : SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1)
    (csr : CsrSite Zn (Reads.ofState s.m) (Reads.ofState s'.m) csrW en saved ar1 st1 st' PE)
    (frame : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
      PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                   csr := fun k => some (csrW k), live := GcLiveAt en (Reads.ofState s.m) roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx) (hEn : en = true) :
    GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView Arch.x86 P s) (heapView Arch.x86 P s') (pin := pin') vn roots saved ar1 st1 st' csrW en PE PE' :=
  gcSite_collect_mem sat hc hres hws xg
    (rootOf_reg_loc_in (abi := abi) (liveX := row.liveX s.m) (written := row.ctxWrites)
      hin hop hn hl hall noNone)
    (fun E ρ φ coh hP ad w hm =>
      rootOf_slot_evalC (abi := abi) (liveX := row.liveX s.m) (written := row.ctxWrites)
        hin hop hn hl (hall _ hm) wf pre no coh.small coh.pv (Reads.ofState s.m) (pin E ρ φ coh hP))
    heapZone keptReg csr frame zStack zCtx hEn

/-- **`GcSite` at an inline `MachOp::GrowStack`** (the `.grow` row, non-collecting): the
producer's roots are the argument registers (`e2_gcGrow`), which the row keeps; `g = id`. -/
theorem gcSite_keep {arch : Arch} {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat arch abi P runtime signals row s tr s')
    (hc : row.collects = false) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {p : mach_verify.segprod.Prod} {roots saved : Slice opt_verify.seg.Loc}
    (hroots : roots.val = argLocs p) (hargs : ∀ r ∈ p.ri.args.val, r.val ∈ row.regsKept)
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop}
    {csrW : Nat → BitVec 64} {en : Bool}
    (heapZone : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView arch P s) →
      HeapZone Zn' ar1 st1 st' E ρ id ∧
        ∀ b k w, 0 < w.val →
          certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
          b ∈ st1.ctx_slots.val → b.val < ar1.nodes.val.length →
          (relocW (wArena ar1) E id ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
          Zn'.cursor (relocW (wArena ar1) E id ρ b.val + k.bv).toNat w.val)
    (keptReg : SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1)
    (csr : CsrSite Zn (Reads.ofState s.m) (Reads.ofState s'.m) csrW en saved ar1 st1 st' PE)
    (frame : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin' ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView arch P s) →
      PE' { E with view := heapView arch P s', epoch := st'.epoch.val,
                   csr := fun k => some (csrW k), live := GcLiveAt en (Reads.ofState s.m) roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx)
    (hctx : en = false → ∀ i, i < 16 → row.ctxWrites (.xReg i) = false)
    (habi : ∀ i, i < 16 → i < abi.xRegs ∧ abi.ctxOff (.xReg i) = 0x68 + 8 * i)
    (hctxAddr : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E →
      E.ctx = s.proc.ctxAddr) :
    GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView arch P s) (heapView arch P s') (pin := pin') vn roots saved ar1 st1 st' csrW en PE PE' := by
  obtain ⟨-, -, hkr, hcw, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcol
  have rk : ReprKept arch P s s' := hcol.2.2.1
  have keep := argLocs_kept hroots hargs hkr
  refine ⟨fun E ρ φ coh hP hpin evn cv le => ?_, keptReg, csr, ?_, zStack, zCtx⟩
  · refine ⟨id, heapView arch P s', rfl, frame E ρ φ coh hP hpin evn cv le,
      fun _ => ⟨fun _ => rfl, fun w v hv => rk.1 w v (FullRepr.mono le hv)⟩,
      fun _ _ => rfl, fun r hr => ?_,
      fun ad w hm => (argLocs_no_mem hroots hm).elim,
      fun w v t hv => FullRepr.imm t hv, heapZone E ρ φ coh hP evn cv le⟩
    have e : s'.m.regs r.val = s.m.regs r.val := keep r hr
    refine ⟨fun _ => e, fun v hv => ?_⟩
    show FullRepr _ (s'.m.regs r.val) v
    rw [e]
    exact rk.1 _ _ hv
  · intro hen a hslot E ρ φ coh hP
    obtain ⟨b, k, hb, hcb, hoff⟩ := BeamcProofs.CertCheck.ApplyGcMem.is_ctx_x_slot_sound hslot
    obtain ⟨i, hi, hk⟩ := BeamcProofs.CertCheck.StoreKeep.ctx_x_reg_offset_val hoff
    have ea : ρ a.val = ρ b.val + k.bv :=
      BeamcProofs.CertCheck.MemReadSem.base_off_sound
        (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal List.prefix_rfl coh.pv) hb
    have eb : ρ b.val = s.proc.ctxAddr := by
      rw [coh.pv.ctx b.val hcb, hctxAddr E ρ φ coh hP]
    have ek : k.bv = BitVec.ofNat 64 (abi.ctxOff (.xReg i)) := by
      apply BitVec.eq_of_toInt_eq
      have e : k.bv.toInt = k.val := rfl
      have hk' : k.val = ((0x68 + 8 * i : Nat) : Int) := hk
      have hx : abi.ctxOff (.xReg i) = 0x68 + 8 * i := (habi i hi).2
      rw [e, hk', hx, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hlt : 0x68 + 8 * i < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt, ite_eq_left (by omega : 2 * (0x68 + 8 * i) < 2 ^ 64)]
    have hctxEq : s'.proc.ctxAddr = s.proc.ctxAddr := by
      unfold RowSat at sat; simp only [hres] at sat
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := sat; exact h
    have hcw' := hcw (.xReg i) (habi i hi).1 (hctx hen i hi)
    rcases hcw' with hcw' | ⟨hcol', -⟩
    · simp only [ctxWord] at hcw'
      show s'.m.mem.read64 (ρ a.val) = s.m.mem.read64 (ρ a.val)
      rw [ea, eb, ek]; rw [hctxEq] at hcw'; exact hcw'
    · rw [hc] at hcol'; cases hcol'

/-! ## The producer's registers are x86-64's (`ri` ↔ `Arch.x86`) -/

private theorem spec_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

/-- `regs_of` copies the argument registers, SP and `ctx` of a `RegInfo`. -/
theorem regs_of_fields {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of ri = ok r) :
    r.args.val = ri.args.val ∧ r.sp = ri.sp ∧ r.ctx = ri.ctx := by
  unfold mach_verify.segprod.regs_of at h
  obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  obtain ⟨w, read, shape⟩ := (spec_ok _ _).mp
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 ri.args (fun _ _ => rfl))
  cases Result.ok_injective (read.symm.trans h1)
  exact ⟨congrArg Slice.val shape.symm, rfl, rfl⟩

/-- x86-64's `RegInfo` (`mach.rs` `X86_REGS`) against `Arch.x86`: the argument registers are
among the ones `GrowStack` keeps, SP and `ctx` are the same registers. -/
theorem x86_regs_arch :
    (∀ a ∈ beamc_core.mach.X86_REGS.args.val, a.val ∈ Arch.x86.growKeeps) ∧
    beamc_core.mach.X86_REGS.sp.val = Arch.x86.spReg ∧ beamc_core.mach.X86_REGS.ctx.val = Arch.x86.ctxReg := by
  unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ARGS
  refine ⟨?_, rfl, rfl⟩
  intro a ha
  simp [Array.to_slice, Array.make] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The producer's `ri` is x86-64's** (`produce` with `target = LinuxX86_64`:
`ri ← reg_info target; regs_of ri`): `gcSite_keep`'s `hargs` for the `.grow` row, and the SP of
`PinInv` (`p.ri.sp`) is `Arch.x86.spReg`. -/
theorem ri_x86 {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok r) :
    (∀ a ∈ r.args.val, a.val ∈ Arch.x86.growKeeps) ∧ r.sp.val = Arch.x86.spReg ∧
      r.ctx.val = Arch.x86.ctxReg := by
  obtain ⟨ha, hs, hc⟩ := regs_of_fields h
  obtain ⟨xa, xs, xc⟩ := x86_regs_arch
  exact ⟨fun a m => xa a (ha ▸ m), hs ▸ xs, hc ▸ xc⟩

/-! ## A CSR home's address (`CsrSiteMach.HomesAt.slot`) -/

/-- **A CSR home's address under `PathVal`** (K2 12-19, the evaluation half of
`homeAddr`): a node `SpEntry + Imm c` (`WalkGcStep.SpImm`, the shape `csr_home_nodes`
builds) has the word `E.spEntry + c`. The address of every `csr_homes` node, with its CSR's
`slotsSpec` offset, is `CsrHomesAt.csr_home_nodes_spec`. -/
theorem spImm_addr {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) {a : Nat}
    (h : BeamcProofs.CertCheck.WalkGcStep.SpImm A a) :
    ∃ c : U64, A[a]? ≠ none ∧ ρ a = E.spEntry + BitVec.ofNat 64 c.val ∧
      ∃ s i : U32, A[a]? = some (.Add s i) ∧ A[s.val]? = some .SpEntry ∧ A[i.val]? = some (.Imm c) := by
  obtain ⟨s, i, c, ha, hs, hi⟩ := h
  refine ⟨c, by rw [ha]; simp, ?_, s, i, ha, hs, hi⟩
  have e2 : ρ s.val = E.spEntry := pv.spEntry _ hs
  have e3 : ρ i.val = BitVec.ofNat 64 c.val := pv.imm _ c hi
  rw [pv.add a s i ha]
  show ρ s.val + ρ i.val = _
  rw [e2, e3]

/-- `spImm_addr` under `Coh` (lead 12-19 06:43, CSR-MEM-AT-HOME's evaluation half; that every
`csr_homes` node has its CSR's save-slot address is `CsrHomesAt.csr_home_nodes_spec`): at a coherent step a `SpImm` node of the arena has the word
`E.spEntry + c`. -/
theorem spImm_addr_coh {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena}
    {st : Coh.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (coh : Coh Zn R ar st E ρ φ) {a : Nat}
    (h : BeamcProofs.CertCheck.WalkGcStep.SpImm (wArena ar) a) :
    ∃ c : U64, ρ a = E.spEntry + BitVec.ofNat 64 c.val ∧
      ∃ s i : U32, (wArena ar)[a]? = some (.Add s i) ∧ (wArena ar)[s.val]? = some .SpEntry ∧
        (wArena ar)[i.val]? = some (.Imm c) := by
  obtain ⟨c, -, hv, hs⟩ := spImm_addr coh.pv h
  exact ⟨c, hv, hs⟩

end BeamcProofs.CertCheck.SegprodGcSite
