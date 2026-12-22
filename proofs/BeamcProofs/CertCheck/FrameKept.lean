import BeamcProofs.CertCheck.BifCmpWalk

/-!
# FRAME-KEPT: the carried frame words survive a `B_BIFCMP` call (P1, 12-21)

`BifCmpWalk.cohAt_bifcmp`'s named premise `kept`: every frame write `noncollect_frame_carry`
carries across the call reads the same word after the call as before it.

What the checker establishes of a carried write (`frameCarry_addr`): its address is `SpEntry + k`
(`base_off`), in the stack region (`region_of = RG_STACK`), with `sk ≤ k` and `k + 8 ≤ 8`, where
`SpEntry + sk` is the call's stack pointer (the barrier's 4th argument, `base_off`). So it is a
word of the current frame at or above the call's `sp` (`frame_write_kept`).

What the call does (`RowKeepsFrame`, a named premise from BifCmp's row, V1b's
BIFCMP-ROW-TRUSTED (d) / U-RT-BIFCMP): it writes the `ctx` fields and the return-address slot
below `sp`, so a frame word at an offset `j` in `[sk, 0]` from `SpEntry` that is apart from every
`ctx` field keeps its word. The `ctx` fields need not lie below `sp` (a `ctx` address may be
numerically at or above `sp`, Fable 12-20 P2): a carried word is apart from them because the
epoch's zones separate the stack from `ctx` (`Zones.stack_ctx`, through `RegionFacts.stack` /
`RegionFacts.ctx`), which `kept_of_row` uses.

* `frameKept_addr`, `frameCarry_addr`: the checker side.
* `kept_of_row`: `kept` from `RowKeepsFrame` (the runtime row, stated on the machine's `sp`) and
  `SpArg` (BIFCMP-SP-ARG: the barrier's 4th argument is that `sp`).
* `cohAtP_bifcmp_row`: `BifCmpWalk.cohAtP_bifcmp` with `kept` discharged that way.
-/

namespace BeamcProofs.CertCheck.FrameKept

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.CertCheck.BifCmpWalk
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.Ssa (bind_eq_ok)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- `is_sp_entry` answers `true` only on a `SpEntry` node. -/
theorem isSpEntry_true {ar : Arena} {b : U32} (h : certcheck_mach.is_sp_entry ar b = ok true) :
    ar.nodes.val[b.val]? = some .SpEntry := by
  unfold certcheck_mach.is_sp_entry at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n <;> first | exact e | (simp at h)

theorem sat_val (x y : I64) :
    (core.num.I64.saturating_add x y).val =
      max (-9223372036854775808) (min 9223372036854775807 (x.val + y.val)) := by
  have e : (core.num.I64.saturating_add x y) =
      ⟨BitVec.ofInt 64 (max (IScalar.min .I64) (min (IScalar.max .I64) (x.val + y.val)))⟩ := rfl
  rw [e, IScalar.min_I64_eq, IScalar.max_I64_eq]
  show (BitVec.ofInt 64 _).toInt = _
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> omega

/-- Where a carried write lies (the checks of `frame_write_kept` before its apartness loop). -/
def FrameAddr (ar : Arena) (st : MState) (sk : I64) (e : U32 × U8 × U32) : Prop :=
  ∃ b k, certcheck_mach.base_off ar e.1 = ok (b, k) ∧ ar.nodes.val[b.val]? = some .SpEntry ∧
    certcheck_mach.region_of ar st e.1 e.2.1 = ok certcheck_mach.RG_STACK ∧
    sk.val ≤ k.val ∧ k.val + e.2.1.val ≤ 8

/-- **`frame_write_kept`, the address**: `SpEntry + k` in the stack region, `sk ≤ k`, `k + w ≤ 8`. -/
theorem frameKept_addr {ar : Arena} {st : MState} {i : Usize} {a : U32} {w : U8} {v : U32}
    {sk : I64} (h : certcheck_mach.frame_write_kept ar st i a w v sk = ok true) :
    FrameAddr ar st sk (a, w, v) := by
  unfold certcheck_mach.frame_write_kept at h
  split at h
  · simp at h
  obtain ⟨⟨b, k⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hb1t
    subst hb1t
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    rename_i hne
    split at h
    · simp at h
    rename_i hk
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    rename_i h8
    have er : r = certcheck_mach.RG_STACK := by
      first | (simp at hne; exact UScalar.eq_of_val_eq hne) | simpa using hne
    subst er
    have hi2v : i2 = UScalar.hcast .I64 w := by
      simp only [lift] at hi2; exact (Result.ok_injective hi2).symm
    have hi3v : i3 = core.num.I64.saturating_add k i2 := by
      simp only [lift] at hi3; exact (Result.ok_injective hi3).symm
    have hwb0 : (w.val : Int) < 256 := by have := w.hBounds; simp at this; omega
    have hwv : (UScalar.hcast .I64 w).val = w.val := by
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.I64_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have h8' : i3.val ≤ 8 := by scalar_tac
    have hkv : sk.val ≤ k.val := by scalar_tac
    have hkmax : k.val < 2 ^ 63 := by simpa using k.hmax
    have hkmin : -2 ^ 63 ≤ k.val := by simpa using k.hmin
    rw [hi3v, sat_val, hi2v, hwv] at h8'
    exact ⟨b, k, hb, isSpEntry_true hb1, hr, hkv, by dsimp only; omega⟩
  · simp at h

/-- What a carried entry is, with its address (`Carried` and `FrameAddr`). -/
def CarriedF (ar : Arena) (st : MState) (sk : I64) (e : U32 × U8 × U32) : Prop :=
  Carried ar st e ∧ FrameAddr ar st sk e

theorem frameCarryF_loop {ar : Arena} {st : MState} {sk : I64}
    {out res : alloc.vec.Vec (U32 × U8 × U32)} {i : Usize}
    (h : certcheck_mach.noncollect_frame_carry_loop ar st out sk i = ok res)
    (hout : ∀ e ∈ out.val, CarriedF ar st sk e) : ∀ e ∈ res.val, CarriedF ar st sk e := by
  unfold certcheck_mach.noncollect_frame_carry_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.noncollect_frame_carry_loop.body ar st sk x.1 x.2)
    (fun x => ∀ e ∈ x.1.val, CarriedF ar st sk e)
    (fun y => ∀ e ∈ y.val, CarriedF ar st sk e) ?_ ?_ (out, i) res hout h
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨⟨a, w, v⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hxl, hxe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro e he
      split at ho3
      · rename_i hbt
        subst hbt
        rw [BeamcProofs.Ssa.push_ok _ _ _ ho3] at he
        rcases List.mem_append.mp he with he | he
        · exact I e he
        · simp at he
          subst he
          exact ⟨⟨i1.val, hxl, hxe.symm, frameKept_spec hb⟩, frameKept_addr hb⟩
      · cases Result.ok_injective ho3
        exact I e he
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨o1, i1⟩ y I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact I

/-- **NONCOLLECT-FRAME-CARRY, where it carries from**: every carried entry is a write of the epoch
with the later writes apart, at `SpEntry + k` in the stack region, `sk ≤ k`, `k + w ≤ 8`, where the
barrier's 4th argument is `SpEntry + sk`. -/
theorem frameCarry_addr {ar : Arena} {st : MState} {op : U32} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.noncollect_frame_carry ar st op args = ok carry) :
    ∀ e ∈ carry.val, ∃ i1 sb sk, args.val[3]? = some i1 ∧
      certcheck_mach.base_off ar i1 = ok (sb, sk) ∧ ar.nodes.val[sb.val]? = some .SpEntry ∧
      CarriedF ar st sk e := by
  unfold certcheck_mach.noncollect_frame_carry at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  (try dsimp only at h) <;> split at h
  · (try dsimp only at h) <;> split at h
    · cases Result.ok_injective h; intro e he; simp at he
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hil, hie⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
    obtain ⟨⟨sb, sk⟩, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    (try dsimp only at h) <;> split at h
    · rename_i hb1t
      subst hb1t
      intro e he
      refine ⟨i1, sb, sk, ?_, hsb, isSpEntry_true hb1,
        frameCarryF_loop h (fun e he => by simp at he) e he⟩
      rw [hie]; exact List.getElem?_eq_getElem hil
    · cases Result.ok_injective h; intro e he; simp at he
  · cases Result.ok_injective h; intro e he; simp at he

/-- **What BifCmp's row guarantees of the frame** (named premise, a runtime fact; BIFCMP-ROW-TRUSTED
(d), U-RT-BIFCMP, V1b): the call writes only the `ctx` fields and the return-address slot below the
machine's stack pointer (`R.reg spR`, register `spR` before the call), so a word at an offset `j`
from `SpEntry` in `[sk, 0]`, where `SpEntry + sk` **is** the machine's stack pointer (the hypothesis
`hsp`), in the epoch's stack zone (so no 64-bit wrap: B 12-21 P2), that is apart from every `ctx` field reads the same after the call (`R'`) as before it
(`R`). The rule is stated on 8-byte aligned offsets (V1b's `bifCmp_stack_kept`), and only
of environments the walk's `P` holds of (`P` can then give `E.spEntry % 8 = 0`: Fable 12-21). -/
def RowKeepsFrame (P : WEnv → Prop) (Zn : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (spR : Nat) (A : Arena)
    (S : MState) : Prop :=
  ∀ E ρ φ, Coh Zn { R' with mem := R.mem } A S E ρ φ → P E →
    ∀ sk : I64, R.reg spR = E.spEntry + sk.bv →
      ∀ j : I64, sk.val ≤ j.val → j.val ≤ 0 → j.val % 8 = 0 →
        Zn.stack (E.spEntry + j.bv).toNat 8 → (E.spEntry + j.bv).toNat + 8 ≤ 2 ^ 64 →
        (∀ off : I64, certcheck_mach.ctx_real_offset off = ok true →
          BeamcProofs.CertCheck.Region.Sep (E.spEntry + j.bv).toNat 8 (E.ctx + off.bv).toNat 8) →
        R'.mem.read64 (E.spEntry + j.bv) = R.mem.read64 (E.spEntry + j.bv)

/-- **FRAME-CARRY-ALIGNED** (named premise; V1b 12-21: `Sim/BifCmpStackKept.lean`'s stack rule is
stated on 8-byte aligned words): every carried write is at an 8-aligned offset from `SpEntry`.
Closed by a fail-closed check in `frame_write_kept` (carry only `k % 8 = 0`, V1b), after which
`frameKept_addr` gives it. -/
def CarryAligned (A : Arena) (carry : alloc.vec.Vec (U32 × U8 × U32)) : Prop :=
  ∀ e ∈ carry.val, ∀ b k, certcheck_mach.base_off A e.1 = ok (b, k) → k.val % 8 = 0

/-- **BIFCMP-SP-ARG** (named premise, the bridge from the producer to the machine; B 12-21 on
#2105): the barrier's 4th argument (`segprod`'s `sp_node`, which the checker only checks to be
`SpEntry`-based) denotes the machine's stack pointer at the call: `SpEntry + sk = R.reg spR`. Asked
only of environments the walk's predicate `P` holds of (`Frame`: `spEntry` the run's entry SP): `Coh`
alone does not fix `E.spEntry`, since no state register holds the stack pointer. -/
def SpArg (P : WEnv → Prop) (Zn : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (spR : Nat) (A : Arena)
    (S : MState) (args : Slice U32) : Prop :=
  ∀ E ρ φ, Coh Zn { R' with mem := R.mem } A S E ρ φ → P E →
    ∀ i1 sb sk, args.val[3]? = some i1 → certcheck_mach.base_off A i1 = ok (sb, sk) →
      A.nodes.val[sb.val]? = some .SpEntry → R.reg spR = E.spEntry + sk.bv

/-- **FRAME-KEPT from the row**: a carried write is a stack-region word of the frame at or above
the call's `sp` (`frameCarry_addr`); it is apart from every `ctx` field because the epoch's zones
separate the stack from `ctx` (`RegionFacts.stack`, `RegionFacts.ctx`, `Zones.stack_ctx`); so
`RowKeepsFrame` keeps its word. -/
theorem kept_of_row {P : WEnv → Prop} {R R' : Reads} {spR : Nat} {A : Arena} {S : MState} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (row : RowKeepsFrame P Zn R R' spR A S) (spArg : SpArg P Zn R R' spR A S args)
    (align : CarryAligned A carry)
    (hcar : certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
      mach_verify.segprod.B_BIFCMP args = ok carry) :
    ∀ E ρ φ, Coh Zn { R' with mem := R.mem } A S E ρ φ → P E → ∀ e ∈ carry.val,
      R'.mem.read64 (ρ e.1.val) = R.mem.read64 (ρ e.1.val) := by
  intro E ρ φ hc hP e he
  obtain ⟨i1, sb, sk, h3, hsb, hsbn, ⟨⟨m, hm, hme, -⟩, b, k, hb, hbn, hr, hsk, hk8⟩⟩ :=
    frameCarry_addr hcar e he
  -- the width is 8
  have w8 : e.2.1 = 8#u8 := by
    have := hc.mem8 _ (List.getElem_mem hm)
    rw [← hme]; exact this
  rw [w8] at hr hk8
  have hk0 : k.val ≤ 0 := by simp at hk8; omega
  -- the address is `SpEntry + k`
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
  have ea := BeamcProofs.CertCheck.MemReadSem.base_off_sound val hb
  have eb := BeamcProofs.CertCheck.Region.baseWord_eq hc.pv hbn
  have eaddr : ρ e.1.val = E.spEntry + k.bv := by
    have : ρ e.1.val = ρ b.val + k.bv := ea
    rw [this, ← eb]; rfl
  -- the word lies in the stack zone
  rw [BeamcProofs.CertCheck.Region.region_of_eq] at hr
  obtain ⟨⟨b', k'⟩, hb', hr⟩ := (bind_eq_ok _ _ _).mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by
    have := Result.ok_injective hb'; simp only [Prod.mk.injEq] at this; exact this
  obtain ⟨n, hn, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  rw [hbn] at hn'
  cases Option.some.inj hn'
  rcases BeamcProofs.CertCheck.Region.regionAt_cases hr (by unfold certcheck_mach.RG_STACK certcheck_mach.RG_NONE; decide) with ⟨-, -, hs⟩ |
    ⟨hc', -⟩ | ⟨hne, -⟩
  · have hzz := hc.region.stack k 8#u8 (by decide) hs
    have hz := hzz.2
    have apart : ∀ off : I64, certcheck_mach.ctx_real_offset off = ok true →
        BeamcProofs.CertCheck.Region.Sep (E.spEntry + k.bv).toNat 8 (E.ctx + off.bv).toNat 8 :=
      fun off ho => Zn.stack_ctx _ _ _ _ hz (hc.region.ctx off ho).2
    rw [eaddr]
    exact row E ρ φ hc hP sk (spArg E ρ φ hc hP i1 sb sk h3 hsb hsbn) k hsk hk0 (align e he b k hb) hz hzz.1 apart
  · cases hc'
  · exact absurd rfl hne

/-- **BIFCMP-WALK with FRAME-KEPT from the row** (`cohAtP_bifcmp`, `kept` given by
`kept_of_row`). -/
theorem cohAtP_bifcmp_row {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : ∀ {Zn} A S, (∃ a A0 S0, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) =
        ok (a, A0, S0) ∧ A = A0 ∧ S = S0) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ → P E → P E →
      StepEffect (wArena A) E R (BeamcProofs.CertCheck.BifCmpWalk.callReads (alloc.vec.Vec.deref stp.writes).val R (R'))
        (alloc.vec.Vec.deref stp.writes).val)
    (regs1 : ∀ a A0 S0 A S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      ∀ r x, RegHolds S r x → ¬ BeamcProofs.CertCheck.BifCmpWalk.WritesReg (alloc.vec.Vec.deref stp.writes).val r →
        (R').reg r = R.reg r)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes)) (cmp : CmpAt cm R st)
    (spR : Nat)
    (row : ∀ a A0 S0 A S,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      RowKeepsFrame P Zn R R' spR A S)
    (spArg : ∀ a A0 S0 A S,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      SpArg P Zn R R' spR A S (alloc.vec.Vec.deref args))
    (align : ∀ a A0 S0 A S carry,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
        mach_verify.segprod.B_BIFCMP (alloc.vec.Vec.deref args) = ok carry → CarryAligned A carry)
    (memOpen : ma st'.epoch.val = some R'.mem)
    (siaW : ∀ a A0 S0 A S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      InArena (A, S)) :
    CohAtP P Zn R' hv cm ma vn pin lits (ar', st') :=
  cohAtP_bifcmp hP R R' s choices stp h hstp hk c fa sia nnv nobad eff regs1 swf cmp
    (fun a A0 S0 A S carry hr hw hcar =>
      kept_of_row (row a A0 S0 A S hr hw) (spArg a A0 S0 A S hr hw)
        (align a A0 S0 A S carry hr hw hcar) hcar) memOpen siaW

end BeamcProofs.CertCheck.FrameKept
