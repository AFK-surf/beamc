import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.SegprodGcStub
import BeamcProofs.Sim.F0.FinishMach

/-!
# E2 T6 cold stub, consumer side: the stub's machine steps give `GcSite`

A cold stub saves each of its registers to `[sp + off]`, calls the collecting runtime row, and
restores the registers from the same slots. This file carries the stub's register words across
that sequence: a register whose save slot is a root moves with the slot (`regAt` of
`gcSite_collect_at`); one whose slot is not a root is restored unchanged (`keptAt`), since
`rowSat_frame` keeps every stack word that is not a root of the row.

Part (a): the `Load` step and the save/restore round trip of one slot.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top MachEv

/-- The step of a general-register `Load`. -/
theorem machStep_load_eq {ops : List mach.MachOp} {m m' : MState} {d b : Std.U8} {off : Std.I32}
    (h : MachStep ops m m') (hs : ops[m.pc]? = some (.Load d b off)) :
    m' = (m.load64 d.val b.val off).adv := by
  cases h <;> simp_all

/-- A save to `[base + off]` followed, with the slot unchanged in between, by a restore from the
same slot through the same base value gives back the saved word. -/
theorem restore_of_save {m m₁ : MState} {r d b : Nat} {off : Std.I32}
    (base : m₁.regs b = m.regs b)
    (slot : m₁.mem.read64 (m.addr b off) = (m.store64 r b off).mem.read64 (m.addr b off)) :
    (m₁.load64 d b off).regs d = m.regs r := by
  have ha : m₁.addr b off = m.addr b off := by simp only [MState.addr, base]
  simp only [MState.load64, MState.set, Function.update_self, ha, slot, MState.store64,
    Memory.read64_write64_same]

end BeamcProofs.Sim.F0

namespace BeamcProofs.CertCheck.SegprodGcSite

open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- Part (c): a stack word that is not a root of a collecting row resuming at the next op is
kept by the row. A non-root save slot therefore still holds the saved register at the restore. -/
theorem slot_kept_of_notRoot {arch : Arch} {abi : Abi} {P : Prog}
    {runtime : BeamcProofs.Spec.Runtime W}
    {signals : W → List BeamcProofs.Spec.FullVal → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat arch abi P runtime signals row s tr s')
    (hres : row.resumes = .next) (hws : row.writtenSlots s.m = []) {a : Nat}
    (inS : InStack arch s a) (al : a % 8 = 0)
    (notRoot : Loc.slot (BitVec.ofNat 64 a) ∉
      machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites) :
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) := by
  obtain ⟨-, -, -, -, hst, -⟩ := rowSat_frame sat hres hws
  rcases hst a inS al with h | ⟨-, h⟩
  · exact h
  · exact (notRoot h).elim

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcInline (stackRoots_callRt)
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs rootRaw)

/-- Part (b): a `StackSlot` root `off` of the stub's safepoint row is the machine root
`SP + off` at the stub's collecting `CallRt`. A saved register whose save slot is such a root
therefore reads, before and after the row, as that machine root (`regAt`). -/
theorem stubSlot_mach {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {x : beamc_core.abi.StackMapRoot} (hx : x ∈ (mf.safepoints.val[safepoint.val]).roots.val)
    (hk : x.loc_kind = .StackSlot) (h0 : 0 ≤ x.reg_or_slot.val) :
    Loc.slot (s.m.regs Arch.x86.spReg + BitVec.ofNat 64 x.reg_or_slot.val.toNat) ∈
      machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  simp only [machRoots, List.mem_append, List.mem_map]
  refine .inl (.inl (.inl ⟨FLoc.slot x.reg_or_slot.val.toNat, ?_, rfl⟩))
  rw [stackRoots_callRt hin hop hn hl, Option.getD_some, List.mem_filterMap]
  exact ⟨x, hx, by simp only [rootAbs, rootRaw, if_pos h0, hk]⟩

open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok add1_ok)

theorem cast_i32_of_i16 (x : Std.I16) : (IScalar.cast .I32 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  have h1 := BitVec.two_mul_toInt_lt (x := I16.bv x)
  have h2 := BitVec.le_two_mul_toInt (x := I16.bv x)
  have hv : x.val = (I16.bv x).toInt := rfl
  simp only [IScalarTy.I32_numBits_eq, IScalarTy.I16_numBits_eq] at *
  rw [hv, show Min.min 32 16 = 16 from rfl]
  apply Int.bmod_eq_of_le <;> simp <;> omega

/-- A `StackSlot` root at offset `off`. -/
def SlotAt (off : I32) (x : beamc_core.abi.StackMapRoot) : Prop :=
  x.loc_kind = .StackSlot ∧ x.reg_or_slot.val = off.val

/-- `slot_root`'s loop: it finds exactly a `StackSlot` root at `off`. -/
theorem slot_root_loop_spec {off : I32} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} {b : Bool}
    (h : mach_verify.segprod.slot_root_loop off false rs 0#usize = ok b) :
    b = true ↔ ∃ x ∈ rs.val, SlotAt off x := by
  unfold mach_verify.segprod.slot_root_loop at h
  refine loop_ind _ (fun st => rs.val.length - st.2.val)
    (fun st => st.2.val ≤ rs.val.length ∧
      (st.1 = true ↔ ∃ k, ∃ hk : k < rs.val.length, k < st.2.val ∧ SlotAt off rs.val[k]))
    (fun b => b = true ↔ ∃ x ∈ rs.val, SlotAt off x) ?_ _ _
    ⟨by simp, by simp⟩ h
  rintro ⟨found, i⟩ ⟨hi, hf⟩
  simp only at hi hf ⊢
  constructor
  · intro b hb
    unfold mach_verify.segprod.slot_root_loop.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp at hb
    · rename_i hn
      have := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at this
      subst this
      have hil : i.val = rs.val.length := by
        have : ¬ i.val < rs.val.length := by simpa using hn
        omega
      rw [hf]
      constructor
      · rintro ⟨k, hk, -, hs⟩
        exact ⟨_, List.getElem_mem hk, hs⟩
      · rintro ⟨x, hx, hs⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact ⟨k, hk, by omega, hs⟩
  · intro x' hx
    unfold mach_verify.segprod.slot_root_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < rs.val.length := by simpa using hlt
      obtain ⟨y, hy, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e := add1_ok _ _ hi3
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      have step : ∀ k, ∀ hk : k < rs.val.length, (k < i3.val ↔ k < i.val ∨ k = i.val) := by
        intro k _; omega
      have cur : f1 = true ↔ found = true ∨ SlotAt off rs.val[i.val] := by
        unfold SlotAt
        generalize hk : rs.val[i.val].loc_kind = kd at hf1
        cases kd with
        | PhysReg => obtain rfl := Result.ok_injective hf1; simp
        | SavedCsrMask => obtain rfl := Result.ok_injective hf1; simp
        | StackSlot =>
          obtain ⟨c, hc, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have hcv : c.val = rs.val[i.val].reg_or_slot.val := by
            rw [← cast_i32_of_i16]; exact congrArg IScalar.val (Result.ok_injective hc).symm
          split at hf1
          · rename_i heq
            obtain rfl := Result.ok_injective hf1
            subst heq
            simp [hcv]
          · rename_i hne
            obtain rfl := Result.ok_injective hf1
            have : rs.val[i.val].reg_or_slot.val ≠ off.val := by
              intro e'; apply hne; apply IScalar.eq_of_val_eq; rw [hcv, e']
            simp [this]
      rw [cur, hf]
      constructor
      · rintro (⟨k, hk, hlk, hs⟩ | hs)
        · exact ⟨k, hk, by omega, hs⟩
        · exact ⟨i.val, hlt', by omega, hs⟩
      · rintro ⟨k, hk, hlk, hs⟩
        rcases Nat.lt_or_ge k i.val with h1 | h1
        · exact .inl ⟨k, hk, h1, hs⟩
        · have : k = i.val := by omega
          subst this
          exact .inr hs
    · simp at hx

/-- **`slot_root`**: `true` exactly for a row with a `StackSlot` root at `off`. -/
theorem slot_root_spec {mf : BeamcCore.Mach.mach.PhysMachFunction} {sp : U32} {off : I32} {b : Bool}
    (h : mach_verify.segprod.slot_root mf sp off = ok b) (hn : sp ≠ opt_verify.seg.NONE)
    (hl : sp.val < mf.safepoints.val.length) :
    b = true ↔ ∃ x ∈ (mf.safepoints.val[sp.val]).roots.val, SlotAt off x := by
  unfold mach_verify.segprod.slot_root at h
  simp only [bne_iff_ne, ne_eq, hn, not_false_eq_true, ↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = sp.val := by
    rw [← (Result.ok_injective hi)]; exact SegprodGcInline.cast_usize_u32 sp
  have hl' : i < alloc.vec.Vec.len mf.safepoints := by
    show i.val < _; simpa [hiv] using hl
  rw [ite_cond_eq_true _ _ (eq_true hl')] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi2v : i2 = i := (Result.ok_injective hi2).symm.trans (Result.ok_injective hi)
  subst hi2v
  obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hms
  have := slot_root_loop_spec h
  simpa [hiv] using this

open BeamcProofs.CertCheck.SegprodGcInline (loc_in_reg rootOf_reg_mach gc_roots_row RowSlotsNonneg RootOf)
open BeamcProofs.CertCheck.SegprodGcStub (StubRoots StubKept SavedRoot SavedKept)
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.SsaSym.W

/-- The machine address of the save slot `[SP + off]` of a nonnegative offset. -/
abbrev saveAt (sp : BitVec 64) (off : I32) : BitVec 64 := sp + BitVec.ofNat 64 off.val.toNat

/-- **(d) `GcSite` at a cold stub's collecting `CallRt`.** `s` is the state at the call (after
the saves), `s'` after it (before the restores); `R` reads the stub's entry, `R'` its exit.
The stub's facts: `saved` (each save slot holds its register's entry word at the call),
`restored` (each restore reads its slot after the call), `unsaved` (the other registers are the
call's), `curOnly` (a save slot is a machine root only as a slot of the stub's own row). The
producer's: `StubRoots` / `StubKept` over `gc_roots(stub.sp)` (`e2_gcStubProd`). -/
theorem gcSite_stub {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : W → List BeamcProofs.Spec.FullVal → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) (nn : RowSlotsNonneg mf)
    {sym : beamc_core.mach.RtSym} {stub : mach_verify.segprod.Stub}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym stub.sp))
    (hn : stub.sp ≠ opt_verify.seg.NONE) (hl : stub.sp.val < mf.safepoints.val.length)
    {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp : I64}
    {more : alloc.vec.Vec opt_verify.seg.Loc} {roots kept : Slice opt_verify.seg.Loc}
    (hmore : mach_verify.segprod.gc_roots p mf ar stub.sp sp = ok (more, ar'))
    (hroots : StubRoots mf stub more.val roots.val) (hkept : StubKept mf stub kept.val)
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val)
    {R R' : Reads}
    (saved : ∀ i (h1 : i < stub.regs.val.length) (h2 : i < stub.slots.val.length),
      s.m.mem.read64 (saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i]) =
        R.reg stub.regs.val[i].val)
    (restored : ∀ i (h1 : i < stub.regs.val.length) (h2 : i < stub.slots.val.length),
      R'.reg stub.regs.val[i].val =
        s'.m.mem.read64 (saveAt (s'.m.regs Arch.x86.spReg) stub.slots.val[i]))
    (unsaved : ∀ r : U32, r ∉ stub.regs.val →
      R.reg r.val = s.m.regs r.val ∧ R'.reg r.val = s'.m.regs r.val)
    (slotStack : ∀ i (h2 : i < stub.slots.val.length),
      0 ≤ stub.slots.val[i].val ∧
      InStack Arch.x86 s (saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i]).toNat ∧
      (saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i]).toNat % 8 = 0)
    (curOnly : ∀ i (h2 : i < stub.slots.val.length),
      Loc.slot (saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i]) ∈
        machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
      mach_verify.segprod.slot_root mf stub.sp stub.slots.val[i] = ok true)
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    (viewPin : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
      E.view.Le (heapView Arch.x86 P s))
    (heapZone : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
      ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
      (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
          s'.read l = g (s.read l)) →
      HeapZone Zn' ar1 st' E ρ g)
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx) :
    GcSite Zn Zn' R R' roots kept ar1 st1 st' := by
  obtain ⟨hsp, -, -, -, -, -⟩ := rowSat_frame sat hres hws
  have rootsAll := (gc_roots_row hmore hn hl).2
  refine gcSite_collect_at sat hc hres hws ?_ ?_ ?_ viewPin heapZone zStack zCtx
  · -- keptAt: a kept register's save slot is no root, so the call keeps it.
    intro r hr
    obtain ⟨i, h1, h2, e, hsr⟩ := hkept _ (loc_in_reg hr)
    cases e
    obtain ⟨-, inS, al⟩ := slotStack i h2
    have notRoot : Loc.slot (BitVec.ofNat 64
        (saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i]).toNat) ∉
        machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      intro m
      have := Result.ok_injective ((curOnly i h2 m).symm.trans hsr)
      simp at this
    have k := slot_kept_of_notRoot sat hres hws inS al notRoot
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at k
    rw [restored i h1 h2, hsp, k, saved i h1 h2]
  · -- regAt
    intro r hr
    have hm := loc_in_reg hr
    rcases hroots _ hm with ⟨i, h1, h2, e, hsr⟩ | ⟨hmo, r', e, hnr⟩
    · cases e
      obtain ⟨x, hx, hk, hv⟩ := (slot_root_spec hsr hn hl).mp rfl
      have h0 : 0 ≤ x.reg_or_slot.val := nn _ (List.getElem_mem hl) x hx hk
      have hm' := stubSlot_mach (abi := abi) (liveX := row.liveX s.m) (written := row.ctxWrites)
        hin hop hn hl hx hk h0
      have ea : s.m.regs Arch.x86.spReg + BitVec.ofNat 64 x.reg_or_slot.val.toNat =
          saveAt (s.m.regs Arch.x86.spReg) stub.slots.val[i] := by
        simp only [saveAt, hv]
      rw [ea] at hm'
      refine ⟨_, hm', (saved i h1 h2).symm, ?_⟩
      rw [restored i h1 h2, hsp]
      rfl
    · cases e
      have hne : r ≠ opt_verify.seg.NONE := by rintro rfl; exact noNone hm
      have hrm := rootOf_reg_mach (abi := abi) (liveX := row.liveX s.m) (written := row.ctxWrites)
        hin hop hn hl (rootsAll _ hmo) hne
      obtain ⟨e1, e2⟩ := unsaved r hnr
      exact ⟨_, hrm, e1, e2⟩
  · -- slotAt: a stub's roots are registers only.
    intro E ρ φ coh ad w hm
    have h := hroots _ hm
    simp [SavedRoot] at h

end BeamcProofs.CertCheck.SegprodGcSite
