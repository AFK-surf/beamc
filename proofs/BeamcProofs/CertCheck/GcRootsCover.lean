import BeamcProofs.CertCheck.SegprodGcInline

/-!
# `gc_roots` lists every register root of a safepoint row (GC-ROOTS-COVER; P3, CSR-PHYSREG-ROOT)

`SegprodGcInline.gc_roots_row` says every listed root is one of the row. This is the converse for
registers: every `PhysReg` entry of the row is listed (`gc_roots_cover`), so a callee-saved register
the checker does not see as a root (`loc_in roots (Reg r) = false`, `loc_in_false`) is no root of
this frame's row (`ownRoots_callRt`, the premise `ownRoots` of `CsrSiteMach.savedKeep_of_row`).
-/

namespace BeamcProofs.CertCheck.GcRootsCover

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok add1_ok)
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline

/-- Entry `x` of a row is the register root `r`. -/
def IsRegRoot (x : beamc_core.abi.StackMapRoot) (r : Nat) : Prop :=
  x.loc_kind = .PhysReg ∧ 0 ≤ x.reg_or_slot.val ∧
    ([3, 5, 12] : List Nat)[x.reg_or_slot.val.toNat]? = some r

/-- One entry of a safepoint row (`gc_roots`' loop 2 body): the list only grows, and a register root
is added. -/
theorem root_step_cover {sp : I64} {x : beamc_core.abi.StackMapRoot}
    {ar ar2 : XA} {rts rts2 : alloc.vec.Vec opt_verify.seg.Loc}
    (h : (match x.loc_kind with
      | beamc_core.abi.GcLocKind.PhysReg =>
        do
        let idx ← lift (IScalar.cast .I64 x.reg_or_slot)
        let v ←
          if idx >= 0#i64
          then
            do
            let i2 ← lift (IScalar.hcast .Usize idx)
            let s ← lift (Array.to_slice mach.X86_CSR)
            let i3 := Slice.len s
            if i2 < i3
            then
              let i4 ← lift (IScalar.hcast .Usize idx)
              let i5 ← Array.index_usize mach.X86_CSR i4
              let i6 ← lift (UScalar.cast .U32 i5)
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg i6)
            else
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
                opt_verify.seg.NONE)
          else
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
        ok (ar, v)
      | beamc_core.abi.GcLocKind.StackSlot =>
        do
        let i2 ← lift (IScalar.cast .I64 x.reg_or_slot)
        if i2 < 0#i64
        then
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
          ok (ar, roots2)
        else
          let i3 ← lift (IScalar.cast .I64 x.reg_or_slot)
          let i4 ← sp + i3
          let (a, ar2) ← mach_verify.segprod.sp_node ar i4
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Mem a 8#u8)
          ok (ar2, roots2)
      | beamc_core.abi.GcLocKind.SavedCsrMask => ok (ar, rts)) = ok (ar2, rts2)) :
    (∀ l ∈ rts.val, l ∈ rts2.val) ∧
      ∀ r : U32, IsRegRoot x r.val → opt_verify.seg.Loc.Reg r ∈ rts2.val := by
  cases hk : x.loc_kind <;> rw [hk] at h <;> simp only [lift, bind_ok] at h
  · obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hval : (IScalar.cast .I64 x.reg_or_slot).val = x.reg_or_slot.val :=
      IScalar.val_mod_pow_greater_numBits _ _ (by decide)
    have sub : ∀ {l0 : opt_verify.seg.Loc}, alloc.vec.Vec.push rts l0 = ok v →
        (∀ l ∈ rts.val, l ∈ v.val) ∧ l0 ∈ v.val := fun hp => by
      rw [Ssa.push_ok _ _ _ hp]
      exact ⟨fun l hl => List.mem_append_left _ hl, by simp⟩
    by_cases hc : IScalar.cast .I64 x.reg_or_slot ≥ 0#i64
    · rw [if_pos hc] at hv
      simp only [lift, bind_ok, Slice.len] at hv
      split at hv
      · obtain ⟨i5, h5, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨hi5, rfl⟩ := aidx_ok _ _ _ h5
        refine ⟨(sub hv).1, ?_⟩
        rintro r ⟨-, h0, hr⟩
        have hu : (IScalar.hcast .Usize (IScalar.cast .I64 x.reg_or_slot)).val =
            x.reg_or_slot.val.toNat := by
          rw [IScalar.hcast_val_eq, hval]
          have := x.reg_or_slot.hBounds
          rw [Int.emod_eq_of_lt h0 (by
            rcases System.Platform.numBits_eq with e | e <;>
              simp [UScalarTy.numBits, IScalarTy.numBits, e] at this ⊢ <;> omega)]
        rw [← hu, csr_idx _ hi5] at hr
        have er := UScalar.eq_of_val_eq (Option.some.inj hr)
        rw [← er]
        exact (sub hv).2
      · rename_i hge
        refine ⟨(sub hv).1, ?_⟩
        rintro r ⟨-, h0, hr⟩
        exfalso
        apply hge
        have hu : (IScalar.hcast .Usize (IScalar.cast .I64 x.reg_or_slot)).val =
            x.reg_or_slot.val.toNat := by
          rw [IScalar.hcast_val_eq, hval]
          have := x.reg_or_slot.hBounds
          rw [Int.emod_eq_of_lt h0 (by
            rcases System.Platform.numBits_eq with e | e <;>
              simp [UScalarTy.numBits, IScalarTy.numBits, e] at this ⊢ <;> omega)]
        have h3 := (List.getElem?_eq_some_iff.mp hr).1
        simp only [UScalar.lt_equiv]
        rw [hu]
        simpa [Array.to_slice, x86_csr_val] using h3
    · rw [if_neg hc] at hv
      refine ⟨(sub hv).1, ?_⟩
      rintro r ⟨-, h0, _⟩
      refine absurd ?_ hc
      simp only [GE.ge, IScalar.le_equiv, hval]
      simpa using h0
  · split at h
    · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨fun l hl => ?_, fun r hr => by rw [IsRegRoot, hk] at hr; cases hr.1⟩
      rw [Ssa.push_ok _ _ _ hr2]; exact List.mem_append_left _ hl
    · obtain ⟨i3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨fun l hl => ?_, fun r hr => by rw [IsRegRoot, hk] at hr; cases hr.1⟩
      rw [Ssa.push_ok _ _ _ hr2]; exact List.mem_append_left _ hl
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun l hl => hl, fun r hr => by rw [IsRegRoot, hk] at hr; cases hr.1⟩

/-- **GC-ROOTS-COVER**: at a safepoint row, every register root of the row is listed. -/
theorem gc_roots_cover {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar'))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    (hf : Framed mf safepoint sp) :
    ∀ x ∈ (mf.safepoints.val[safepoint.val]).roots.val, ∀ r : U32, IsRegRoot x r.val →
      opt_verify.seg.Loc.Reg r ∈ roots.val := by
  unfold mach_verify.segprod.gc_roots at h
  rw [cwf_true hf] at h
  simp only [bind_ok] at h
  rw [if_pos trivial, if_pos (by simpa [bne_iff_ne] using hn)] at h
  simp only [lift, bind_ok] at h
  rw [if_neg (by simp only [GE.ge, UScalar.le_equiv, cast_usize_u32, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at h
  rw [if_neg hn] at h
  obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, hms'⟩ := vidx_ok _ _ _ hms
  have ems : ms = mf.safepoints.val[safepoint.val] := by
    rw [hms']; congr 1; exact cast_usize_u32 _
  rw [← ems]
  generalize ms.roots = rs at h ⊢
  unfold mach_verify.segprod.gc_roots_loop1 at h
  have key := loop_ind _ (fun x => rs.val.length - x.2.2.val)
    (fun x => ∀ j (hj : j < rs.val.length), j < x.2.2.val → ∀ r : U32, IsRegRoot rs.val[j] r.val →
      opt_verify.seg.Loc.Reg r ∈ x.2.1.val)
    (fun y => ∀ j (hj : j < rs.val.length), ∀ r : U32, IsRegRoot rs.val[j] r.val →
      opt_verify.seg.Loc.Reg r ∈ y.1.val)
    ?_ _ _ (fun j _ hj => by simp at hj) h
  · intro x hx r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact key j hj r hr
  rintro ⟨ar1, rts, i⟩ inv
  dsimp only at inv ⊢
  unfold mach_verify.segprod.gc_roots_loop1.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have hge' : ¬ i.val < rs.val.length := by simpa using hge
      exact fun j hj r hr => inv j hj (by omega) r hr
  · intro x' hx
    split at hx
    · obtain ⟨r0, hrr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hrr
      obtain ⟨⟨ar2, rts2⟩, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      obtain ⟨sub, new⟩ := root_step_cover h2
      refine ⟨fun j hj hlt r hr => ?_, by simp only; omega⟩
      dsimp only at hlt ⊢
      by_cases hji : j = i.val
      · subst hji; exact new r hr
      · exact sub _ (inv j hj (by omega) r hr)
    · simp at hx

/-- `loc_in` misses no member. -/
theorem loc_in_false {ls : Slice opt_verify.seg.Loc} {r : U32}
    (h : certcheck_mach.loc_in ls (.Reg r) = ok false) : opt_verify.seg.Loc.Reg r ∉ ls.val := by
  unfold certcheck_mach.loc_in certcheck_mach.loc_in_loop at h
  have key := loop_ind _ (fun x => ls.val.length - x.2.val)
    (fun x => x.1 = false → ∀ j (hj : j < ls.val.length), j < x.2.val → ls.val[j] ≠ .Reg r)
    (fun y => y = false → ∀ j (hj : j < ls.val.length), ls.val[j] ≠ .Reg r) ?_ _ _
    (fun _ j _ hj => by simp at hj) h rfl
  · intro hm
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    exact key j hj he
  rintro ⟨found, i⟩ inv
  dsimp only at inv ⊢
  unfold certcheck_mach.loc_in_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have hge' : ¬ i.val < ls.val.length := by simpa [Slice.len] using hge
      exact fun hf j hj => inv hf j hj (by omega)
  · intro x' hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < ls.val.length := by simpa [Slice.len] using hlt
      obtain ⟨l1, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h1
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      refine ⟨fun hf j hj hlt2 => ?_, by simp only; omega⟩
      dsimp only at hf hlt2
      subst hf
      cases b with
      | true =>
        simp only [↓reduceIte] at hf1
        exact absurd (Result.ok_injective hf1) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hf1
        by_cases hji : j = i.val
        · subst hji
          intro he
          rw [he] at hb
          simp [opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, read_discriminant,
            opt_verify.seg.Loc.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq] at hb
        · exact inv (Result.ok_injective hf1) j hj (by omega)
    · simp at hx

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs rootRaw)

/-- **`ownRoots` from the call's StackMap row** (`CsrSiteMach.savedKeep_of_row`): `row` says the
program's row after op `pc` is the safepoint's. -/
theorem ownRoots_of_row {P : Prog} {g pc : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {safepoint : U32} (hl : safepoint.val < mf.safepoints.val.length)
    (row : P.stackRoots g (pc + 1) =
      some ((mf.safepoints.val[safepoint.val]).roots.val.filterMap (rootAbs Arch.x86.csrs)))
    {p : mach_verify.segprod.Prod} {ar ar' : XA} {sp : I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar'))
    (hn : safepoint ≠ opt_verify.seg.NONE)
    (hf : Framed mf safepoint sp) :
    ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots g (pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val := by
  intro r hr
  rw [row, Option.getD_some, List.mem_filterMap] at hr
  obtain ⟨x, hx, hxr⟩ := hr
  refine gc_roots_cover h hn hl hf x hx r ?_
  by_cases h0 : 0 ≤ x.reg_or_slot.val
  · cases hk : x.loc_kind <;> simp only [rootAbs, rootRaw, if_pos h0, hk] at hxr
    · refine ⟨hk, h0, ?_⟩
      rw [x86_csrs] at hxr
      obtain ⟨n, hn', e⟩ := Option.map_eq_some_iff.mp hxr
      cases e
      exact hn'
    · cases hxr
    · cases hxr
  · simp only [rootAbs, rootRaw, if_neg h0] at hxr
    cases hxr

/-- **`ownRoots` at an inline `CallRt`**: a `PhysReg` root of the call's StackMap row is listed by
the producer. -/
theorem ownRoots_callRt {P : Prog} {g pc : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P g mf) {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[pc]? = some (.CallRt sym safepoint))
    {p : mach_verify.segprod.Prod} {ar ar' : XA} {sp : I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar'))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    (hf : Framed mf safepoint sp) :
    ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots g (pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val :=
  ownRoots_of_row hl (stackRoots_callRt hin hop hn hl) h hn hf

end BeamcProofs.CertCheck.GcRootsCover
