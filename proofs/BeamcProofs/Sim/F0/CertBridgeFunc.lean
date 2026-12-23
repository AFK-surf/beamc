/-
# The Bridge, step 5: `check_func_cert`

The tables `check_func_cert` builds (`block_row`, `label_at`) and its verdict, read on the mirror.
-/
import BeamcProofs.Sim.F0.CertBridgeTop
import BeamcProofs.Sim.F0.CertBridgeProbe
import BeamcProofs.Sim.F0.CertBridgeClone
import BeamcProofs.Sim.F0.CertBridgeProgram

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open Result
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- `row_step` accepting: the row count grows by the block's length plus one, within `u32`. -/
theorem row_step_ok {n n2 : U32} {add : Usize} {fits : Bool}
    (h : mach_verify.cert.row_step n add = .ok (n2, fits)) :
    (fits = true → n2.val = n.val + add.val + 1) ∧ (fits = false → n2 = n) := by
  unfold mach_verify.cert.row_step at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := usub_val hi
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi1v := lift_ok hi1
  subst hi1v
  by_cases hlt : add < UScalar.cast .Usize i
  · rw [if_pos hlt] at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v := lift_ok hi2
    subst hi2v
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    injection e with e1 e2
    subst e1 e2
    have hc : (UScalar.cast .Usize i).val = i.val := U32.cast_Usize_val_eq i
    have hlt2 : add.val < 4294967295 - n.val := by
      have := (UScalar.lt_equiv _ _).mp hlt
      rw [hc, hiv.2, none_val] at this
      simpa [NONE] using this
    have hadd : (UScalar.cast .U32 add).val = add.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    refine ⟨fun _ => ?_, fun q => absurd q (by decide)⟩
    rw [(uadd_val hi4).1, (uadd_val hi3).1, hadd]; rfl
  · rw [if_neg hlt] at h
    have e := Result.ok_injective h
    injection e with e1 e2
    subst e1 e2
    exact ⟨fun q => absurd q (by decide), fun _ => rfl⟩

/-- **`check_func_cert`'s first loop** builds `block_row`: ending with `rows_ok`, the first row of
every block (`blockPc`) and the row count, every step within `u32`. -/
theorem func_loop0_ok {f : ssa.SsaFunction} :
    ∀ m (acc : alloc.vec.Vec U32) (n : U32) (b : Usize) (ok0 : Bool)
      (res : alloc.vec.Vec U32 × U32 × Bool),
      f.blocks.val.length - b.val = m → b.val ≤ f.blocks.val.length →
      acc.val.map (·.val) = (List.range b.val).map (blockPc f 0) → n.val = blockPc f 0 b.val →
      mach_verify.cert.check_func_cert_loop0 f.blocks acc n b ok0 = .ok res → res.2.2 = true →
      res.1.val.map (·.val) = (List.range f.blocks.val.length).map (blockPc f 0) ∧
        res.2.1.val = blockPc f 0 f.blocks.val.length := by
  intro m
  induction m with
  | zero =>
    intro acc n b ok0 res hm hb hacc hn h hres
    rw [mach_verify.cert.check_func_cert_loop0.eq_def] at h
    try dsimp only at h
    rcases ite_eq_iff.mp h with ⟨hlt, h⟩ | ⟨hlt, h⟩
    · have : b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · have e := (Result.ok_injective h).symm
      subst e
      have hbe : b.val = f.blocks.val.length := by omega
      exact ⟨by rw [hacc, hbe], by rw [hn, hbe]⟩
  | succ m ih =>
    intro acc n b ok0 res hm hb hacc hn h hres
    rw [mach_verify.cert.check_func_cert_loop0.eq_def] at h
    try dsimp only at h
    rcases ite_eq_iff.mp h with ⟨hlt, h⟩ | ⟨hlt, h⟩
    · have hlt' : b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rcases ite_eq_iff.mp h with ⟨hok, h⟩ | ⟨hok, h⟩
      · obtain ⟨acc1, hacc1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hacc1v := Ssa.push_ok _ _ _ hacc1
        obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hsb'⟩ := vidx_ok _ _ _ hsb
        obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n2, fits⟩ := st
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hb1v := add1_ok _ _ hb1
        have hblk : f.blocks.val[b.val]? = some sb := by rw [List.getElem?_eq_getElem hlt', hsb']
        have rs := row_step_ok hst
        -- the step fits: otherwise the rest of the loop answers `false`
        have hfits : fits = true := by
          cases fits
          · exfalso
            rw [mach_verify.cert.check_func_cert_loop0.eq_def] at h
            try dsimp only at h
            rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases ite_eq_iff.mp h with ⟨q, _⟩ | ⟨_, h⟩
              · cases q
              · rw [← Result.ok_injective h] at hres; cases hres
            · rw [← Result.ok_injective h] at hres; cases hres
          · rfl
        subst hfits
        have hn2 := rs.1 rfl
        refine ih acc1 n2 b1 true res (by omega) (by omega) ?_ ?_ h hres
        · rw [hacc1v, hb1v, List.map_append, hacc, List.range_succ, List.map_append]
          simp [hn]
        · rw [hn2, hn, hb1v, blockPc_succ f hblk]
          simp [alloc.vec.Vec.len]
      · rw [← Result.ok_injective h] at hres
        simp_all
    · have : ¬ b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega

/-- Once `labels_ok` is false, the label loop answers false. -/
theorem func_loop1_false {ops : alloc.vec.Vec mach.MachOp} :
    ∀ m (la : alloc.vec.Vec U32) (i : Usize) (res : alloc.vec.Vec U32 × Bool),
      ops.val.length - i.val = m →
      mach_verify.cert.check_func_cert_loop1 ops la i false = .ok res → res.2 = false := by
  intro m
  induction m with
  | zero =>
    intro la i res hm h
    rw [mach_verify.cert.check_func_cert_loop1.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt; have : i.val < ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · rw [← Result.ok_injective h]
  | succ m ih =>
    intro la i res hm h
    rw [mach_verify.cert.check_func_cert_loop1.eq_def] at h
    try dsimp only at h
    split at h
    · obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨la1, ok2⟩ := st
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have hok2 : ok2 = false := by
        cases mo
        case Label l =>
          simp only [lift, bind_ok] at hst
          split at hst
          · exact (Prod.mk.inj (Result.ok_injective hst).symm).2
          · obtain ⟨i5, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
            split at hst
            · exact (Prod.mk.inj (Result.ok_injective hst).symm).2
            · obtain ⟨pm, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              exact (Prod.mk.inj (Result.ok_injective hst).symm).2
        all_goals exact (Prod.mk.inj (Result.ok_injective hst).symm).2
      subst hok2
      exact ih la1 i2 res (by omega) h
    · rename_i hlt; rw [← Result.ok_injective h]

/-- What `check_func_cert`'s label loop keeps of `label_at` after the ops before `i`. -/
structure LabelInv (ops : List mach.MachOp) (i : Nat) (la : List U32) : Prop where
  snd : ∀ l (q : U32), la[l]? = some q → q.val ≠ NONE →
    q.val < i ∧ ∃ l' : U32, l'.val = l ∧ ops[q.val]? = some (.Label l')
  cmp : ∀ (l : U32) q, q < i → ops[q]? = some (.Label l) → ∃ w : U32, la[l.val]? = some w ∧ w.val = q

theorem labelInv_zero {ops : List mach.MachOp} {la : List U32} (hnone : ∀ w ∈ la, w.val = NONE) :
    LabelInv ops 0 la where
  snd := fun l q hq hn => absurd (hnone q (List.mem_of_getElem? hq)) hn
  cmp := fun _ _ hq _ => absurd hq (Nat.not_lt_zero _)

/-- **`check_func_cert`'s label loop**: ending with `labels_ok`, `label_at` is the ops' label
table. -/
theorem func_loop1_ok {ops : alloc.vec.Vec mach.MachOp} (hsmall : ops.val.length + 3 ≤ NONE) :
    ∀ m (la : alloc.vec.Vec U32) (i : Usize) (ok1 : Bool) (res : alloc.vec.Vec U32 × Bool),
      ops.val.length - i.val = m → i.val ≤ ops.val.length → LabelInv ops.val i.val la.val →
      mach_verify.cert.check_func_cert_loop1 ops la i ok1 = .ok res → res.2 = true →
      ok1 = true ∧ LabelInv ops.val ops.val.length res.1.val ∧ res.1.val.length = la.val.length := by
  intro m
  induction m with
  | zero =>
    intro la i ok1 res hm hi inv h hres
    rw [mach_verify.cert.check_func_cert_loop1.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt; have : i.val < ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · have e := (Result.ok_injective h).symm
      subst e
      have hie : i.val = ops.val.length := by omega
      exact ⟨hres, hie ▸ inv, rfl⟩
  | succ m ih =>
    intro la i ok1 res hm hi inv h hres
    rw [mach_verify.cert.check_func_cert_loop1.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : i.val < ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hmo'⟩ := vidx_ok _ _ _ hmo
      have hopi : ops.val[i.val]? = some mo := by rw [List.getElem?_eq_getElem hlt', hmo']
      obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨la1, ok2⟩ := st
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have hrec := ih la1 i2 ok2 res (by omega) (by omega)
      have hloop := h
      -- a step that keeps `label_at` and the flag
      have keep : la1 = la → ok2 = ok1 → (∀ l, mo ≠ .Label l) →
          ok1 = true ∧ LabelInv ops.val ops.val.length res.1.val ∧
            res.1.val.length = la.val.length := by
        intro e1 e2 nl
        rw [e1, e2] at h
        refine ih la i2 ok1 res (by omega) (by omega) ⟨?_, ?_⟩ h hres
        · intro l q hq hn
          obtain ⟨a, b⟩ := inv.snd l q hq hn
          exact ⟨by omega, b⟩
        · intro l q hq hop
          by_cases hqi : q = i.val
          · subst hqi; rw [hopi] at hop; exact absurd (Option.some.inj hop) (nl l)
          · exact inv.cmp l q (by omega) hop
      cases mo
      case Label l =>
        simp only [lift, bind_ok] at hst
        have hlv : (UScalar.cast .Usize l).val = l.val := U32.cast_Usize_val_eq l
        by_cases hge : UScalar.cast .Usize l >= alloc.vec.Vec.len la
        · rw [if_pos hge] at hst
          cases Result.ok_injective hst
          exact absurd (func_loop1_false _ _ _ _ rfl hloop) (by rw [hres]; decide)
        rw [if_neg hge] at hst
        have hlt2 : l.val < la.val.length := by
          have := hge; simp only [ge_iff_le, not_le] at this
          simpa [alloc.vec.Vec.len, hlv] using this
        obtain ⟨i5, hi5, hst⟩ := (bind_eq_ok _ _ _).mp hst
        obtain ⟨_, hi5'⟩ := vidx_ok _ _ _ hi5
        by_cases hne : (i5 != mach_verify.cert.NONE) = true
        · rw [if_pos hne] at hst
          cases Result.ok_injective hst
          exact absurd (func_loop1_false _ _ _ _ rfl hloop) (by rw [hres]; decide)
        rw [if_neg hne] at hst
        have hi5n : i5.val = NONE := by
          have e : i5.val = (mach_verify.cert.NONE).val := by simpa using hne
          rw [e, none_val]
        obtain ⟨pm, hpm, hst⟩ := (bind_eq_ok _ _ _).mp hst
        obtain ⟨_, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hpm
        have hcastI : (UScalar.cast .U32 i).val = i.val :=
          BeamcProofs.Lift.AtomTable.cast_usize_u32 i (by simp [NONE] at hsmall; omega)
        obtain ⟨pv, back⟩ := pm
        have e := Result.ok_injective hst
        simp only [Prod.mk.injEq] at e
        obtain ⟨hla1e, hok2e⟩ := e
        have hla1 : la1.val = la.val.set l.val (UScalar.cast .U32 i) := by
          rw [← hla1e]; have := hset (UScalar.cast .U32 i); rw [hlv] at this; exact this
        have hold : la.val[l.val]? = some i5 := by rw [List.getElem?_eq_getElem hlt2, hi5']; simp [hlv]
        have inv1 : LabelInv ops.val i2.val la1.val := by
          constructor
          · intro l0 q hq hn
            rw [hla1] at hq
            by_cases hl0 : l0 = l.val
            · subst hl0
              rw [List.getElem?_set_self hlt2] at hq
              cases Option.some.inj hq
              exact ⟨by rw [hcastI]; omega, l, rfl, by rw [hcastI, hopi]⟩
            · rw [List.getElem?_set_ne (Ne.symm hl0)] at hq
              obtain ⟨a, b⟩ := inv.snd l0 q hq hn
              exact ⟨by omega, b⟩
          · intro l1 q hq hop
            rw [hla1]
            by_cases hqi : q = i.val
            · subst hqi
              rw [hopi] at hop
              have : l = l1 := by
                have := Option.some.inj hop
                cases this; rfl
              subst this
              exact ⟨_, List.getElem?_set_self hlt2, hcastI⟩
            · obtain ⟨w, hw, hwv⟩ := inv.cmp l1 q (by omega) hop
              by_cases hl1 : l1.val = l.val
              · exfalso
                rw [hl1, hold] at hw
                cases Option.some.inj hw
                have : q < NONE := by simp [NONE] at hsmall ⊢; omega
                omega
              · exact ⟨w, by rw [List.getElem?_set_ne (Ne.symm hl1)]; exact hw, hwv⟩
        obtain ⟨hok, inv2, hlen⟩ := hrec inv1 hloop hres
        exact ⟨by rw [hok2e]; exact hok, inv2, by rw [hlen, hla1, List.length_set]⟩
      all_goals
        have e := Result.ok_injective hst
        simp only [Prod.mk.injEq] at e
        exact keep e.1.symm e.2.symm (fun _ q => by cases q)
    · rename_i hlt; have : ¬ i.val < ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega

/-- At the end of the label loop the table is the ops' (`LabelsOf`). -/
theorem labelsOf_of_inv {ops : List mach.MachOp} {la : List U32}
    (inv : LabelInv ops ops.length la) : LabelsOf ops (la.map (·.val)) where
  sound := by
    intro l q hpos hq
    unfold labelPos at hpos
    rw [List.getElem?_map] at hpos
    cases hl : la[l]? with
    | none => rw [hl] at hpos; exact absurd hpos.symm (by simpa using hq)
    | some w =>
      rw [hl] at hpos
      simp only [Option.map_some, Option.getD_some] at hpos
      subst hpos
      obtain ⟨_, l', hl', hop⟩ := (inv.snd l w hl hq)
      exact ⟨l', hl', hop⟩
  complete := by
    intro l q hop
    have hq : q < ops.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
    obtain ⟨w, hw, hwv⟩ := inv.cmp l q hq hop
    unfold labelPos
    rw [List.getElem?_map, hw]
    simp [hwv]

/-- The Lean `Arch` of a target. -/
def archOfTarget : Target → Arch
  | .LinuxX86_64 => Arch.x86
  | .LinuxAArch64 => Arch.a64
  | .MacOSAArch64 => Arch.a64

theorem slice_to_vec_id {α} {inst : core.clone.Clone α} (hc : ∀ a, inst.clone a = ok a)
    (s : Slice α) : alloc.slice.Slice.to_vec inst s = ok { slice := s } := by
  unfold alloc.slice.Slice.to_vec Slice.clone
  simp only [bind_tc_eq]
  rw [list_clone_id hc, bind_ok, bind_ok]
  congr 2
  apply Slice.ext
  first | simp [Slice.val_from] | simp [Slice.from_val] | rfl

/-- **`arch_of`** is the target's `Arch`. -/
theorem arch_of_ok {t : Target} {a : RArch} (h : mach_verify.cert.arch_of t = .ok a) :
    ArchRel a (archOfTarget t) := by
  have hc : ∀ x : U8, (core.clone.CloneU8).clone x = ok x := fun _ => rfl
  cases t <;>
  · unfold mach_verify.cert.arch_of at h
    simp only [lift, bind_ok, slice_to_vec_id hc] at h
    cases Result.ok_injective h
    constructor <;>
      simp [archOfTarget, Arch.x86, Arch.a64, mach_verify.cert.X86_CARGS, mach_verify.cert.X86_CSRS,
        mach_verify.cert.A64_CARGS, mach_verify.cert.A64_CSRS, mach_verify.cert.NO_REG,
        Array.to_slice, Array.make, core.num.U8.MAX, U8.rMax, Slice.from_val]
    all_goals (first | rfl | decide)

/-- A row whose `rowLocOk` holds at every position has ascending ids. -/
theorem ascending_of_rowLocOk {fx : Fx} {ls : List RLoc}
    (hall : ∀ t, t < ls.length → rowLocOk fx (ls.map locAbs) t = true) : Ascending ls := by
  intro j hj
  have q := hall (j + 1) hj
  simp only [rowLocOk, List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (show j < ls.length by omega), Option.map_some, locAbs,
    Bool.and_eq_true, decide_eq_true_eq] at q
  exact q.2

variable {x : RFx} {arch : Arch}

/-- `code_row` accepting row `i` checks its ids ascending (the location loop). -/
theorem code_row_asc (ar : ArchRel x.a arch) {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {b k i : Usize} (h : mach_verify.cert.code_row x prog b k i = .ok (.Ok ())) :
    ∀ r, x.cert.rows.val[i.val]? = some r → Ascending r.loc.val := by
  intro r0 hr0
  unfold mach_verify.cert.code_row at h
  obtain ⟨blk, hblk, h⟩ := bind_ok_iff.mp h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have hraw := row_raw ho
  rw [hr0] at hraw
  subst hraw
  simp only at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  obtain ⟨lok, hlok, h⟩ := bind_ok_iff.mp h
  have hlok' := locs_loop_ok (arch := arch) ar _ 0#usize true lok rfl hlok
  split at h
  swap
  · simp at h
  rename_i hlokt
  rw [hlokt] at hlok'
  apply ascending_of_rowLocOk (fx := absFx x arch)
  intro t ht
  have hall := hlok'.symm
  simp only [Bool.true_and, List.all_eq_true, List.mem_range] at hall
  have := hall t (by simpa using ht)
  simpa using this

/-- **`check_row` accepting row `i` checks its ids ascending**, with no premise on the other rows:
a `Branch`'s row has no location. -/
theorem check_row_asc (ar : ArchRel x.a arch) {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {b k i : Usize} (h : mach_verify.cert.check_row x prog b k i = .ok (.Ok ())) :
    ∀ r, x.cert.rows.val[i.val]? = some r → Ascending r.loc.val := by
  unfold mach_verify.cert.check_row at h
  obtain ⟨blk, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨br, -, h⟩ := bind_ok_iff.mp h
  split at h
  · intro r0 hr0
    obtain ⟨r, hr, hrow⟩ := branch_row_ok (arch := arch) h
    have hr' : r = rowAbs r0 := by
      have : (absFx x arch).row i.val = some (rowAbs r0) := by
        simp [Fx.row, absFx, List.getElem?_map, hr0]
      rw [hr] at this
      exact Option.some.inj this
    subst hr'
    simp only [branchRow, Bool.and_eq_true, rowAbs, List.isEmpty_map, List.isEmpty_iff] at hrow
    rw [hrow.1.1.2]
    intro j hj
    simp at hj
  · exact code_row_asc ar h

/-- Every row index below the row count is row `k` of some block `b`. -/
theorem rows_covered (f : ssa.SsaFunction) :
    ∀ B, B ≤ f.blocks.val.length → ∀ i, i < blockPc f 0 B →
      ∃ b blk, b < B ∧ f.blocks.val[b]? = some blk ∧ ∃ k, k ≤ blk.instrs.val.length ∧
        i = blockPc f 0 b + k := by
  intro B
  induction B with
  | zero => intro _ i hi; simp [blockPc] at hi
  | succ B ih =>
    intro hB i hi
    have hBl : B < f.blocks.val.length := by omega
    have hblk : f.blocks.val[B]? = some f.blocks.val[B] := List.getElem?_eq_getElem hBl
    rw [blockPc_succ f hblk] at hi
    by_cases hlt : i < blockPc f 0 B
    · obtain ⟨b, blk, hb, hbk, k, hk, he⟩ := ih (by omega) i hlt
      exact ⟨b, blk, by omega, hbk, k, hk, he⟩
    · exact ⟨B, _, by omega, hblk, i - blockPc f 0 B, by omega, by omega⟩

/-- `nsaved`'s loop counts the csrs whose mask bit is set (`savedCsrs`). -/
theorem nsaved_loop_ok {a : RArch} {mask : U8} (hlen : a.csrs.val.length ≤ 8) :
    ∀ k (i : Usize) (n r : U64), a.csrs.val.length - i.val = k → i.val ≤ a.csrs.val.length →
      mach_verify.cert.nsaved_loop a mask i n = .ok r →
      r.val = n.val + (savedCsrs ((a.csrs.val.map (·.val)).drop i.val) (mask.val / 2 ^ i.val)).length := by
  intro k
  induction k with
  | zero =>
    intro i n r hk hi h
    rw [mach_verify.cert.nsaved_loop.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt; have : i.val < a.csrs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp [savedCsrs]
  | succ k ih =>
    intro i n r hk hi h
    rw [mach_verify.cert.nsaved_loop.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : i.val < a.csrs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have h8 : i < 8#usize := by
        have : i.val < 8 := by omega
        exact (UScalar.lt_equiv _ _).mpr (by simpa using this)
      rw [if_pos h8] at h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, hvp⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (U8.ShiftRight_spec mask i (by first | omega | (simp; omega)))
      rw [hv] at hi2
      have e2 := Result.ok_injective hi2
      subst e2
      simp only [lift, bind_ok] at h
      obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi4v := add1_ok _ _ hi4
      have hr := ih i4 n1 r (by omega) (by omega) h
      rw [hr, hi4v]
      have hbit : ((v &&& 1#u8) = 1#u8) ↔ (mask.val / 2 ^ i.val) % 2 = 1 := by
        rw [UScalar.eq_equiv, UScalar.val_and, hvp.1, Nat.shiftRight_eq_div_pow]
        show mask.val / 2 ^ i.val &&& 1 = 1 ↔ _
        rw [Nat.and_one_is_mod]
      rw [List.drop_eq_getElem_cons (i := i.val) (by simpa using hlt'), savedCsrs]
      have hdiv : mask.val / 2 ^ i.val / 2 = mask.val / 2 ^ (i.val + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv]
      by_cases hb : (v &&& 1#u8) = 1#u8
      · rw [if_pos hb] at hn1
        have := (uadd_val hn1).1
        rw [if_pos (hbit.mp hb)]
        simp [this]; omega
      · rw [if_neg hb] at hn1
        cases Result.ok_injective hn1
        rw [if_neg (fun q => hb (hbit.mpr q))]
        simp
    · rename_i hlt; have : ¬ i.val < a.csrs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega

/-- **`save_bytes`** is `saveBytes` of a program whose `savedCsrMask` is the function's mask. -/
theorem save_bytes_ok {a : RArch} {arch : Arch} (ar : ArchRel a arch) (hlen : a.csrs.val.length ≤ 8)
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {P : Prog} {g : Nat}
    (hmask : P.savedCsrMask g = mf.saved_csr_mask.val) {s : U64}
    (h : mach_verify.cert.save_bytes a mf = .ok s) : s.val = saveBytes arch P g := by
  unfold mach_verify.cert.save_bytes at h
  obtain ⟨lr, hlr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnv := nsaved_loop_ok (mask := mf.saved_csr_mask) hlen _ 0#usize 0#u64 n rfl (by simp) hn
  have hi1v := (uadd_val hi1).1
  have hlrv : lr.val = if arch.lr.isSome then 1 else 0 := by
    rw [← ar.lr]
    split at hlr <;> (cases Result.ok_injective hlr; simp_all)
  have h' : UScalar.mul 8#u64 i1 = ok s := h
  have e := UScalar.mul_equiv (8#u64) i1
  rw [h'] at e
  have hs : s.val = 8 * i1.val := by have := e.2.1; simpa using this
  unfold saveBytes Prog.saved
  rw [hs, hi1v, hnv, hlrv, hmask, ← ar.csrs]
  simp

/-- The CSR save area is at least 8 bytes per saved CSR (`saveBytes` adds the link register's
slot where the target has one). -/
theorem savedCsrs_le_saveBytes (arch : Arch) (P : Prog) (g : Nat) :
    8 * (savedCsrs arch.csrs (P.savedCsrMask g)).length ≤ saveBytes arch P g := by
  unfold saveBytes Prog.saved
  split <;> omega

/-- **`frame_fits`** answering `true`. -/
theorem frame_fits_ok {frame save : U64} (h : mach_verify.cert.frame_fits frame save = .ok true) :
    frame.val = 0 ∨ (save.val ≤ frame.val ∧ frame.val < 2 ^ 31) := by
  unfold mach_verify.cert.frame_fits at h
  by_cases h0 : frame = 0#u64
  · left; rw [h0]; rfl
  rw [if_neg h0] at h
  by_cases hs : save ≤ frame
  · rw [if_pos hs] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv : i.val = 2 ^ 31 := by
      have e : (1#u64 <<< 31#i32 : Result U64) = ok 2147483648#u64 := by rfl
      rw [e] at hi; cases Result.ok_injective hi; rfl
    have hlt := Result.ok_injective h
    right
    refine ⟨(UScalar.le_equiv _ _).mp hs, ?_⟩
    rw [← hiv]
    exact (UScalar.lt_equiv _ _).mp (by simpa using hlt.symm)
  · rw [if_neg hs] at h; exact absurd (Result.ok_injective h) (by decide)

/-- A block index of a vector is a `Usize`. -/
theorem usize_of_lt {α} {v : alloc.vec.Vec α} {b : Nat} (hb : b < v.val.length) :
    ∃ bu : Usize, bu.val = b := by
  have := v.property
  exact ⟨UScalar.ofNatCore b (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

/-- **`check_func_cert`'s verdict on its `Fx`**, from the facts each of its steps gives: the
mirror's `checkFunc` holds. -/
theorem checkFunc_of (ar : ArchRel x.a arch) {prog : BeamcCore.Mach.lower_rt.LowProgram}
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    (hne : x.f.blocks.val ≠ [])
    (hbr : x.block_row.val.map (·.val) = (List.range x.f.blocks.val.length).map (blockPc x.f 0))
    (hrows : x.cert.rows.val.length = blockPc x.f 0 x.f.blocks.val.length)
    (hpar : x.frame.val = 0 ∨ (x.frame.val + arch.raPush) % 16 = 0)
    (hfit : mach_verify.cert.frame_fits x.frame x.save = .ok true)
    (hentry : mach_verify.cert.entry_cert x = .ok true)
    (hblocks : ∀ b : Usize, b.val < x.f.blocks.val.length →
      mach_verify.cert.check_block x prog b = .ok (.Ok ()))
    (hrif : mach_verify.cert.roots_in_frame x = .ok true) :
    checkFunc (absFx x arch) prog.atom_table.val (prog.functions.val.map (·.ssa)) = true := by
  have hbrow : ∀ b, b < x.f.blocks.val.length → x.block_row.val[b]?.map (·.val) = some (blockPc x.f 0 b) := by
    intro b hb
    rw [← List.getElem?_map, hbr, List.getElem?_map, List.getElem?_range hb]; rfl
  -- every row is checked, so every row is ascending
  have asc : RowsAscending x := by
    intro r hr
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
    have hi' : i < blockPc x.f 0 x.f.blocks.val.length := by rw [← hrows]; exact hi
    obtain ⟨b, blk, hb, hblk, k, hk, hik⟩ := rows_covered x.f _ le_rfl i hi'
    obtain ⟨bu, hbu⟩ := usize_of_lt hb
    obtain ⟨blk', hblk', rows⟩ := check_block_ok (hblocks bu (by rw [hbu]; exact hb))
    rw [hbu, hblk] at hblk'
    cases Option.some.inj hblk'
    obtain ⟨base, hbase, kk, ii, hkk, hii, hrow⟩ := rows k hk
    have hbv : base.val = blockPc x.f 0 b := by
      have := hbrow b hb
      rw [← hbu, hbase] at this
      simpa [hbu] using this
    have hiv : ii.val = i := by rw [hii, hbv, hik]
    exact check_row_asc (arch := arch) ar hrow r (by rw [hiv, List.getElem?_eq_getElem hi, hri])
  unfold checkFunc
  have hfit' := frame_fits_ok hfit
  have hent := entry_cert_true ar hentry
  have hall : (List.range (absFx x arch).f.blocks.val.length).all
      (checkBlock (absFx x arch) prog.atom_table.val (prog.functions.val.map (·.ssa))) = true := by
    rw [List.all_eq_true]
    intro b hb
    rw [List.mem_range] at hb
    obtain ⟨bu, hbu⟩ := usize_of_lt (v := x.f.blocks) (by simpa using hb)
    have := check_block_mirror (arch := arch) ar asc hsmall (hblocks bu (by rw [hbu]; simpa using hb))
    rw [hbu] at this
    exact this
  have e1 : decide ((absFx x arch).f.blocks.val ≠ []) = true := decide_eq_true hne
  have e2 : decide ((absFx x arch).rows.length =
      blockPc (absFx x arch).f 0 (absFx x arch).f.blocks.val.length) = true :=
    decide_eq_true (by rw [absFx_rows, List.length_map, hrows]; rfl)
  have e3 : decide ((absFx x arch).frame = 0 ∨
      ((absFx x arch).frame + (absFx x arch).arch.raPush) % 16 = 0) = true := decide_eq_true hpar
  have e4 : decide ((absFx x arch).frame = 0 ∨ ((absFx x arch).save ≤ (absFx x arch).frame ∧
      (absFx x arch).frame < 2 ^ 31)) = true := decide_eq_true hfit'
  rw [e1, e2, e3, e4, hent, hall, roots_in_frame_ok (arch := arch) hrif]; rfl

theorem urem16 {x z : U64} (h : x % 16#u64 = ok z) : z.val = x.val % 16 := by
  have e : x % 16#u64 = ok ⟨BitVec.umod x.bv (16#u64).bv⟩ := by
    show UScalar.rem x 16#u64 = _
    unfold UScalar.rem
    rfl
  rw [e] at h
  have h' := (Result.ok_injective h).symm
  subst h'
  have um : ∀ (a b : BitVec 64), (a.umod b).toNat = a.toNat % b.toNat := fun a b => by
    show (a % b).toNat = _
    exact BitVec.toNat_umod ..
  show (BitVec.umod x.bv _).toNat = x.bv.toNat % 16
  rw [um]
  rfl

/-- The extracted 65 test (`(mask as u32) >> |csrs| != 0 || (frame == 0 && mask != 0)` refuses)
passing: the mask names only the CSRs, and none without a frame (`n < 32`: the CSR list is short). -/
theorem csr_mask_of {mask : U8} {n : Usize} {frame : U64} {i15 : U32}
    (hn : n.val < 32)
    (h15 : (UScalar.cast .U32 mask : U32) >>> (UScalar.cast .U32 n : U32) = .ok i15)
    (hz : ¬ (i15 != 0#u32) = true)
    (hfr : frame = 0#u64 → ¬ (mask != 0#u8) = true) :
    mask.val / 2 ^ n.val = 0 ∧ (frame.val = 0 → mask.val = 0) := by
  have v12 : (UScalar.cast .U32 mask : U32).val = mask.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have v14 : (UScalar.cast .U32 n : U32).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hy : (UScalar.cast .U32 n : U32).val < UScalarTy.U32.numBits := by
    rw [v14]; simp [UScalarTy.numBits]; omega
  have v15 : i15.val = (UScalar.cast .U32 mask : U32).val >>> (UScalar.cast .U32 n : U32).val := by
    simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
      if_pos hy] at h15
    have e := Result.ok_injective h15
    rw [← e]
    show ((UScalar.cast .U32 mask : U32).bv.ushiftRight (UScalar.cast .U32 n : U32).val).toNat = _
    exact BitVec.toNat_ushiftRight _ _
  have hz' : i15.val = 0 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
    rw [hz]; rfl
  refine ⟨?_, fun hf => ?_⟩
  · rw [← Nat.shiftRight_eq_div_pow, ← v12, ← v14, ← v15, hz']
  · have := hfr (UScalar.eq_of_val_eq (by rw [hf]; rfl))
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    rw [this]; rfl

/-- `ty_of` reads the value type table. -/
theorem ty_of_some {f : ssa.SsaFunction} {v : ssa.ValId} {t : ssa.ValType}
    (h : mach_verify.cert.ty_of f v = .ok (some t)) : f.val_types.val[v.val]? = some t := by
  unfold mach_verify.cert.ty_of at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := lift_ok hi
  subst hiv
  have hc : (UScalar.cast .Usize v).val = v.val := U32.cast_Usize_val_eq v
  dsimp only at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v := lift_ok hi2
    subst hi2v
    obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hvt
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    rw [hc] at hlt
    rw [List.getElem?_eq_getElem hlt]
    simp only [hc]
  · cases Result.ok_injective h

/-- `entry_params_term`'s loop accepting: every entry parameter from `j` on is a `Term`. -/
theorem entry_params_term_loop_true {f : ssa.SsaFunction} {entry : alloc.vec.Vec ssa.ValId} :
    ∀ n (j : Usize) (ok1 : Bool), entry.val.length - j.val = n →
      mach_verify.cert.entry_params_term_loop f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types entry ok1 j = .ok true →
      ok1 = true ∧ ∀ k (hk : k < entry.val.length), j.val ≤ k →
        f.val_types.val[(entry.val[k]).val]? = some .Term := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    rw [mach_verify.cert.entry_params_term_loop] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hj
        have : j.val < entry.val.length := by simpa [alloc.vec.Vec.len] using hj
        omega
      · rename_i hok _
        refine ⟨hok, fun k hk hjk => absurd hk (by omega)⟩
    · rename_i hok
      cases Result.ok_injective h
      simp at hok
  | succ n ih =>
    intro j ok1 hn h
    rw [mach_verify.cert.entry_params_term_loop] at h
    dsimp only at h
    split at h
    · rename_i hok
      split at h
      · rename_i hj
        have hj' : j.val < entry.val.length := by simpa [alloc.vec.Vec.len] using hj
        obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hvi'⟩ := vidx_ok _ _ _ hvi
        obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hj1v := add1_ok _ _ hj1
        obtain ⟨hok2t, rest⟩ := ih j1 ok2 (by omega) h
        subst hok2t
        have hbt : b = true := by
          cases b
          · simp at hok2
          · rfl
        subst hbt
        have hot : o = some .Term := by
          rcases o with _ | vt
          · cases Result.ok_injective hb
          · cases vt <;> first | rfl | (cases Result.ok_injective hb)
        subst hot
        have here : f.val_types.val[vi.val]? = some .Term := ty_of_some ho
        refine ⟨hok, fun k hk hjk => ?_⟩
        rcases Nat.lt_or_ge k (j.val + 1) with l | g
        · have e : k = j.val := by omega
          subst e
          rw [← hvi']; exact here
        · exact rest k hk (by omega)
      · rename_i hj
        have : ¬ j.val < entry.val.length := by simpa [alloc.vec.Vec.len] using hj
        omega
    · rename_i hok
      cases Result.ok_injective h
      simp at hok

/-- **`entry_params_term` accepting** (reason 67): every entry parameter is a `Term`. -/
theorem entry_params_term_true {f : ssa.SsaFunction} {b0 : ssa.SsaBlock}
    (hb0 : f.blocks.val[0]? = some b0) (h : mach_verify.cert.entry_params_term f = .ok true) :
    ∀ v ∈ b0.params.val, f.val_types.val[v.val]? = some .Term := by
  unfold mach_verify.cert.entry_params_term at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, hsb'⟩ := vidx_ok _ _ _ hsb
  have e : sb = b0 := by
    have h2 : f.blocks.val[(0#usize : Usize).val]? = some sb := by
      rw [hsb']; exact List.getElem?_eq_getElem hl
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, hb0] at h2
    exact (Option.some.inj h2).symm
  subst e
  obtain ⟨-, all⟩ := entry_params_term_loop_true _ 0#usize true rfl h
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact all k hk (by simp)

/-- `export_arities_ok`'s loop accepting: every export from `e` on naming `fi` has arity `n`. -/
theorem export_arities_ok_loop_true {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : ssa.FuncId}
    {n : Usize} :
    ∀ m (e : Usize) (ok1 : Bool), prog.exports.val.length - e.val = m →
      mach_verify.cert.export_arities_ok_loop prog fi n ok1 e = .ok true →
      ok1 = true ∧ ∀ k (hk : k < prog.exports.val.length), e.val ≤ k →
        (prog.exports.val[k]).2.2.2 = fi → (prog.exports.val[k]).2.2.1.val = n.val := by
  intro m
  induction m with
  | zero =>
    intro e ok1 hm h
    rw [mach_verify.cert.export_arities_ok_loop] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ he
        have : e.val < prog.exports.val.length := by simpa [alloc.vec.Vec.len] using he
        omega
      · rename_i hok _
        exact ⟨hok, fun k hk hek => absurd hk (by omega)⟩
    · rename_i hok
      cases Result.ok_injective h
      simp at hok
  | succ m ih =>
    intro e ok1 hm h
    rw [mach_verify.cert.export_arities_ok_loop] at h
    dsimp only at h
    split at h
    · rename_i hok
      split at h
      · rename_i he
        have he' : e.val < prog.exports.val.length := by simpa [alloc.vec.Vec.len] using he
        obtain ⟨⟨x0, x1, a, fid⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hx'⟩ := vidx_ok _ _ _ hx
        obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
        have he1v := add1_ok _ _ he1
        obtain ⟨hok2t, rest⟩ := ih e1 ok2 (by omega) h
        subst hok2t
        have here : fid = fi → a.val = n.val := by
          intro hf
          rw [if_pos hf] at hok2
          obtain ⟨i1, hi1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          have hi1v := lift_ok hi1
          subst hi1v
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i hne
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
            have := congrArg UScalar.val hne
            rw [U32.cast_Usize_val_eq] at this
            exact this
        refine ⟨hok, fun k hk hek hfk => ?_⟩
        rcases Nat.lt_or_ge k (e.val + 1) with l | g
        · have ek : k = e.val := by omega
          subst ek
          rw [← hx'] at hfk ⊢
          exact here hfk
        · exact rest k hk (by omega) hfk
      · rename_i he
        have : ¬ e.val < prog.exports.val.length := by simpa [alloc.vec.Vec.len] using he
        omega
    · rename_i hok
      cases Result.ok_injective h
      simp at hok

/-- **`export_arities_ok` accepting** (reason 68): every export naming `f` has its entry block's
arity. -/
theorem export_arities_ok_true {prog : BeamcCore.Mach.lower_rt.LowProgram} {f : ssa.SsaFunction}
    {b0 : ssa.SsaBlock} (hb0 : f.blocks.val[0]? = some b0)
    (h : mach_verify.cert.export_arities_ok prog f = .ok true) :
    ∀ x ∈ prog.exports.val, x.2.2.2 = f.id → x.2.2.1.val = b0.params.val.length := by
  unfold mach_verify.cert.export_arities_ok at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, hsb'⟩ := vidx_ok _ _ _ hsb
  have e : sb = b0 := by
    have h2 : f.blocks.val[(0#usize : Usize).val]? = some sb := by
      rw [hsb']; exact List.getElem?_eq_getElem hl
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, hb0] at h2
    exact (Option.some.inj h2).symm
  subst e
  obtain ⟨-, all⟩ := export_arities_ok_loop_true _ 0#usize true rfl h
  intro x hx hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := all k hk (by simp) hf
  rw [this]; simp [alloc.vec.Vec.len]

/-- **What reason 69 leaves** of a literal-pool address (`literal_lea_ok`): the target is x86-64 and
the literal is admitted (`lit_admitted`: a pointer literal of covered kinds). -/
def LitLeaOk (prog : BeamcCore.Mach.lower_rt.LowProgram) (target : Target)
    (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∀ (k : Nat) d l, mf.ops.val[k]? = some (.LeaSym d (.Literal l)) →
    target = .LinuxX86_64 ∧
      mach_verify.cert.lit_admitted (alloc.vec.Vec.deref prog.literals)
          (alloc.vec.Vec.deref prog.atom_table) l = .ok 0#u16

/-- `literal_op_ok` accepting a literal's `LeaSym`. -/
theorem literal_op_ok_lit {prog : BeamcCore.Mach.lower_rt.LowProgram} {x86 : Bool} {d : U8} {l : U32}
    (h : mach_verify.cert.literal_op_ok prog x86 (.LeaSym d (.Literal l)) = .ok true) :
    x86 = true ∧ mach_verify.cert.lit_admitted (alloc.vec.Vec.deref prog.literals)
          (alloc.vec.Vec.deref prog.atom_table) l = .ok 0#u16 := by
  unfold mach_verify.cert.literal_op_ok at h
  dsimp only at h
  split at h
  · rename_i hx
    obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
    have e := Result.ok_injective h
    simp only [decide_eq_true_eq] at e
    subst e
    exact ⟨hx, hi⟩
  · cases Result.ok_injective h

/-- `literal_lea_ok`'s loop accepting: every op from `k` on that takes a literal's address is
admitted, on x86-64. -/
theorem literal_lea_ok_loop_true {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {x86 : Bool} :
    ∀ m (k : Usize) (ok1 : Bool), mf.ops.val.length - k.val = m →
      mach_verify.cert.literal_lea_ok_loop prog mf x86 ok1 k = .ok true →
      ok1 = true ∧ ∀ j (hj : j < mf.ops.val.length), k.val ≤ j →
        ∀ d l, mf.ops.val[j] = .LeaSym d (.Literal l) →
          x86 = true ∧ mach_verify.cert.lit_admitted (alloc.vec.Vec.deref prog.literals)
          (alloc.vec.Vec.deref prog.atom_table) l = .ok 0#u16 := by
  intro m
  induction m with
  | zero =>
    intro k ok1 hm h
    rw [mach_verify.cert.literal_lea_ok_loop] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hk
        have : k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        omega
      · rename_i hok _
        exact ⟨hok, fun j hj hkj => absurd hj (by omega)⟩
    · rename_i hok
      cases Result.ok_injective h
      simp at hok
  | succ m ih =>
    intro k ok1 hm h
    rw [mach_verify.cert.literal_lea_ok_loop] at h
    dsimp only at h
    split at h
    · rename_i hok
      split at h
      · rename_i hk
        have hk' : k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hmo'⟩ := vidx_ok _ _ _ hmo
        obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hk1v := add1_ok _ _ hk1
        obtain ⟨hok2t, rest⟩ := ih k1 ok2 (by omega) h
        subst hok2t
        refine ⟨hok, fun j hj hkj d l hlit => ?_⟩
        rcases Nat.lt_or_ge j (k.val + 1) with lt | ge
        · have e : j = k.val := by omega
          subst e
          rw [hmo', hlit] at hok2
          exact literal_op_ok_lit hok2
        · exact rest j hj (by omega) d l hlit
      · rename_i hk
        have : ¬ k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        omega
    · rename_i hok
      cases Result.ok_injective h
      simp at hok

/-- **`literal_lea_ok` accepting** (reason 69). -/
theorem literal_lea_ok_true {prog : BeamcCore.Mach.lower_rt.LowProgram} {target : Target}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : mach_verify.cert.literal_lea_ok prog target mf = .ok true) : LitLeaOk prog target mf := by
  unfold mach_verify.cert.literal_lea_ok at h
  obtain ⟨x86, hx, h⟩ := bind_ok_iff.mp h
  obtain ⟨-, all⟩ := literal_lea_ok_loop_true _ 0#usize true rfl h
  intro k d l hk
  obtain ⟨hkl, e⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hx86, adm⟩ := all k hkl (by simp) d l e
  subst hx86
  refine ⟨?_, adm⟩
  unfold mach_verify.cert.is_x86_64 at hx
  cases target <;> simp at hx <;> rfl

/-- **`check_func_cert` accepting function `fi`** (the Bridge's top theorem for one function): its
`Fx` is function `fi`'s SSA, `mf`, `cert`, the target's `Arch`, the frame and save area of `mf`,
the ops' label table and the blocks' first rows, and the mirror's `checkFunc` holds on it.
No premise: the bounds the Rust checker's casts need (block parameters below `NONE`, block
lengths within `u32`) are checked by #1324's code (`entry_body`, `jump_row`, `row_step`). -/
theorem check_func_cert_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ())) :
    ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (x : RFx),
      prog.functions.val[fi.val]? = some lf ∧ x.f = lf.ssa ∧ x.mf = mf ∧ x.cert = cert ∧
      ArchRel x.a (archOfTarget target) ∧ x.frame.val = mf.frame_size.val ∧
      mach_verify.cert.save_bytes x.a mf = .ok x.save ∧
      LabelsOf mf.ops.val (x.label_at.val.map (·.val)) ∧
      x.block_row.val.map (·.val) = (List.range lf.ssa.blocks.val.length).map (blockPc lf.ssa 0) ∧
      mf.ops.val.length + 3 ≤ NONE ∧ x.label_at.val.length = mf.num_labels.val ∧
      mf.mod_atom = lf.ssa.mod_atom ∧
      (∃ b0, lf.ssa.blocks.val[0]? = some b0 ∧ mf.nparams.val = b0.params.val.length ∧
        (∀ v ∈ b0.params.val, lf.ssa.val_types.val[v.val]? = some .Term) ∧
        (∀ x ∈ prog.exports.val, x.2.2.2 = lf.ssa.id → x.2.2.1.val = b0.params.val.length) ∧
        LitLeaOk prog target mf) ∧
      mf.nparams.val ≤ 256 ∧
      (mach_verify.cert.frame_depth_ok x = .ok true ∧ mach_verify.cert.csr_mask_roots_ok x = .ok true) ∧
      mach_verify.cert.pinned_safe_ok x = .ok true ∧
      mach_verify.cert.jump_distance_ok (alloc.vec.Vec.deref mf.ops)
        (alloc.vec.Vec.deref x.label_at) = .ok true ∧
      (mf.saved_csr_mask.val / 2 ^ x.a.csrs.val.length = 0 ∧
        (x.frame.val = 0 → mf.saved_csr_mask.val = 0)) ∧
      mach_verify.cert.register_class_ok x = .ok true ∧
      checkFunc (absFx x (archOfTarget target)) prog.atom_table.val
        (prog.functions.val.map (·.ssa)) = true := by
  unfold mach_verify.cert.check_func_cert at h
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rename_i hfi
  obtain ⟨lf, hlf, h⟩ := bind_ok_iff.mp h
  obtain ⟨hfil, hlf'⟩ := vidx_ok _ _ _ hlf
  have hlfget : prog.functions.val[fi.val]? = some lf := by
    rw [List.getElem?_eq_getElem hfil, hlf']
  have hlfmem : lf ∈ prog.functions.val := List.mem_of_getElem? hlfget
  obtain ⟨bne, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rename_i hb1f
  have hne : lf.ssa.blocks.val ≠ [] := by
    intro q
    simp only [alloc.vec.Vec.is_empty] at hb1
    rw [← Result.ok_injective hb1] at hb1f
    simp [alloc.vec.Vec.length, q] at hb1f
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hmod, h⟩
  · simp at h
  have hmod' : mf.mod_atom = lf.ssa.mod_atom := UScalar.eq_of_val_eq (by simpa using hmod)
  obtain ⟨a, ha, h⟩ := bind_ok_iff.mp h
  have ar := arch_of_ok ha
  have hncsr : (alloc.vec.Vec.len a.csrs).val < 32 := by
    have hl := congrArg List.length ar.csrs
    simp only [List.length_map] at hl
    have e : (alloc.vec.Vec.len a.csrs).val = a.csrs.val.length := by simp [alloc.vec.Vec.len]
    rw [e]
    cases target <;> simp [archOfTarget, Arch.x86, Arch.a64] at hl <;> omega
  obtain ⟨n1, hn1, h⟩ := bind_ok_iff.mp h
  have hn1v := lift_ok hn1
  subst hn1v
  obtain ⟨sb0, hsb0, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsb0l, hsb0'⟩ := vidx_ok _ _ _ hsb0
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hnp, h⟩
  · simp at h
  obtain ⟨n3, hn3, h⟩ := bind_ok_iff.mp h
  have hn3v := lift_ok hn3
  subst hn3v
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hca, h⟩
  · simp at h
  have hnpeq : mf.nparams.val = sb0.params.val.length := by
    simpa [U32.cast_Usize_val_eq, alloc.vec.Vec.len] using hnp
  have hnca : mf.nparams.val ≤ 256 := by
    have := hca
    simp only [gt_iff_lt, not_lt] at this
    have := (UScalar.le_equiv _ _).mp this
    simpa [U32.cast_Usize_val_eq, BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS] using this
  have hb0 : lf.ssa.blocks.val[0]? = some sb0 := by
    rw [hsb0']; exact List.getElem?_eq_getElem hsb0l
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb2t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hept := entry_params_term_true hb0 (hb2t ▸ hb2)
  obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb3t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hexp := export_arities_ok_true hb0 (hb3t ▸ hb3)
  obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb4t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hnolit := literal_lea_ok_true (hb4t ▸ hb4)
  obtain ⟨st, hst, h⟩ := bind_ok_iff.mp h
  obtain ⟨block_row, n, rows_ok⟩ := st
  rcases ite_eq_iff.mp h with ⟨hrok, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have l0 := func_loop0_ok (f := lf.ssa) _ (alloc.vec.Vec.new U32) 0#u32
    0#usize true _ rfl (by simp) (by simp [alloc.vec.Vec.new]) (by simp [blockPc]) hst hrok
  have hbr := l0.1
  have hn := l0.2
  clear hst
  simp only [lift, bind_ok] at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rename_i hrn
  have hrows : cert.rows.val.length = blockPc lf.ssa 0 lf.ssa.blocks.val.length := by
    have hv : cert.rows.val.length = n.val := by simpa using hrn
    rw [hv, ← hn]
  obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
  have hi5v := (usub_val hi5).2
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rename_i hops
  have hsmall : mf.ops.val.length + 3 ≤ NONE := by
    have hc : (UScalar.cast .Usize mach_verify.cert.NONE).val = NONE := by
      rw [U32.cast_Usize_val_eq, none_val]
    have := hops
    simp only [gt_iff_lt, not_lt] at this
    have hle := (UScalar.le_equiv _ _).mp this
    simp only [alloc.vec.Vec.len] at hle
    rw [hi5v, hc] at hle
    simp [NONE] at hle ⊢
    omega
  obtain ⟨la0, hla0, h⟩ := bind_ok_iff.mp h
  have hla0v : la0.val = ([] : List U32).resize (UScalar.cast .Usize mf.num_labels).val mach_verify.cert.NONE := by
    obtain ⟨v, hv, hvp⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize mf.num_labels) mach_verify.cert.NONE rfl)
    rw [hv] at hla0
    cases Result.ok_injective hla0
    simpa [alloc.vec.Vec.new] using hvp
  have hla0len : la0.val.length = mf.num_labels.val := by
    rw [hla0v]; simp [List.resize, U32.cast_Usize_val_eq]
  have hla0none : ∀ w ∈ la0.val, w.val = NONE := by
    intro w hw
    rw [hla0v] at hw
    simp [List.resize] at hw
    rw [hw.2, none_val]
  obtain ⟨st1, hst1, h⟩ := bind_ok_iff.mp h
  obtain ⟨label_at1, labels_ok⟩ := st1
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  rename_i hlok
  have l1 := func_loop1_ok hsmall _ la0 0#usize true _ rfl (by simp) (labelInv_zero hla0none) hst1 hlok
  have hlabels : LabelsOf mf.ops.val (label_at1.val.map (·.val)) := labelsOf_of_inv l1.2.1
  clear hst1
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · -- a frameless function
    rename_i hf0
    obtain ⟨i7, hi7, h⟩ := bind_ok_iff.mp h
    obtain ⟨sf, hsf, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_function] at hsf
    cases Result.ok_injective hsf
    obtain ⟨pmf, hpmf, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_physfn] at hpmf
    cases Result.ok_injective hpmf
    obtain ⟨fc, hfc, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_cert] at hfc
    cases Result.ok_injective hfc
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hb2t
    obtain ⟨i15, hi15, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hz, h⟩
    · simp at h
    rw [if_pos hf0] at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hm, h⟩
    · simp at h
    have hcsr := csr_mask_of (frame := UScalar.cast .U64 mf.frame_size) hncsr hi15 hz (fun _ => hm)
    obtain ⟨brif, hbrif, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hbrift
    obtain ⟨bcm, hbcm, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hbcmt
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hb3t
    obtain ⟨res, hres, h⟩ := bind_ok_iff.mp h
    obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
    cases res with
    | Err e =>
      simp only [core.result.Result.is_ok] at hb4
      cases Result.ok_injective hb4
      simp at h
    | Ok u =>
    cases u
    simp only [core.result.Result.is_ok] at hb4
    cases Result.ok_injective hb4
    have l2 := func_loop2_ok prog (by cases prog; rfl) _ 0#usize _ rfl hres
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb5t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b6, hb6, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb6t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b7, hb7, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb7t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b8, hb8, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb8t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    refine ⟨lf, ⟨a, lf.ssa, mf, UScalar.cast .U64 mf.frame_size, i7, label_at1, block_row, cert⟩,
      hlfget, rfl, rfl, rfl, ar, U32.cast_U64_val_eq _, hi7, hlabels, hbr, hsmall,
      by rw [l1.2.2, hla0len], hmod', ⟨sb0, hb0, hnpeq, hept, hexp, hnolit⟩, hnca, ⟨by rw [← hb5t]; exact hb5, by rw [← hbcmt]; exact hbcm⟩, by rw [← hb6t]; exact hb6,
      by rw [← hb7t]; exact hb7,
      by simpa [alloc.vec.Vec.len, U32.cast_U64_val_eq] using hcsr, by rw [← hb8t]; exact hb8, ?_⟩
    refine checkFunc_of ar hsmall hne hbr hrows ?_ (by rw [← hb2t]; exact hb2)
      (by rw [← hb3t]; exact hb3) (fun b hb => (l2.2 b (by simp) hb))
      (by rw [← hbrift]; exact hbrif)
    left
    rw [hf0]; rfl
  · -- a function with a frame
    rename_i hf0
    obtain ⟨i8, hi8, h⟩ := bind_ok_iff.mp h
    obtain ⟨i9, hi9, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i h16
    obtain ⟨i10, hi10, h⟩ := bind_ok_iff.mp h
    obtain ⟨sf, hsf, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_function] at hsf
    cases Result.ok_injective hsf
    obtain ⟨pmf, hpmf, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_physfn] at hpmf
    cases Result.ok_injective hpmf
    obtain ⟨fc, hfc, h⟩ := bind_ok_iff.mp h
    rw [mv_clone_cert] at hfc
    cases Result.ok_injective hfc
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hb2t
    obtain ⟨i15, hi15, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hz, h⟩
    · simp at h
    rw [if_neg hf0] at h
    have hcsr := csr_mask_of (frame := UScalar.cast .U64 mf.frame_size) hncsr hi15 hz (fun e => absurd e hf0)
    obtain ⟨brif, hbrif, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hbrift
    obtain ⟨bcm, hbcm, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hbcmt
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rename_i hb3t
    obtain ⟨res, hres, h⟩ := bind_ok_iff.mp h
    obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
    cases res with
    | Err e =>
      simp only [core.result.Result.is_ok] at hb4
      cases Result.ok_injective hb4
      simp at h
    | Ok u =>
    cases u
    simp only [core.result.Result.is_ok] at hb4
    cases Result.ok_injective hb4
    have l3 := func_loop5_ok prog (by cases prog; rfl) _ 0#usize _ rfl hres
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb5t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b6, hb6, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb6t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b7, hb7, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb7t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨c, -⟩
    swap
    · exact absurd rfl c
    obtain ⟨b8, hb8, h⟩ := bind_ok_iff.mp h
    rcases ite_eq_iff.mp h with ⟨hb8t, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    refine ⟨lf, ⟨a, lf.ssa, mf, UScalar.cast .U64 mf.frame_size, i10, label_at1, block_row, cert⟩,
      hlfget, rfl, rfl, rfl, ar, U32.cast_U64_val_eq _, hi10, hlabels, hbr, hsmall,
      by rw [l1.2.2, hla0len], hmod', ⟨sb0, hb0, hnpeq, hept, hexp, hnolit⟩, hnca, ⟨by rw [← hb5t]; exact hb5, by rw [← hbcmt]; exact hbcm⟩, by rw [← hb6t]; exact hb6,
      by rw [← hb7t]; exact hb7,
      by simpa [alloc.vec.Vec.len, U32.cast_U64_val_eq] using hcsr, by rw [← hb8t]; exact hb8, ?_⟩
    refine checkFunc_of ar hsmall hne hbr hrows ?_ (by rw [← hb2t]; exact hb2)
      (by rw [← hb3t]; exact hb3) (fun b hb => (l3.2 b (by simp) hb))
      (by rw [← hbrift]; exact hbrif)
    right
    have hi8v := (uadd_val hi8).1
    have hi9v := urem16 hi9
    have h0 : i9.val = 0 := by rw [h16]; rfl
    rw [hi9v, hi8v] at h0
    rw [← ar.raPush]
    simpa [U32.cast_U64_val_eq] using h0

/-- `Fx.rootsAfter` read off a machine function (`ops`, StackMap rows): what `absFx` gives. -/
def rootsAfterMf (csrs : List Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) :
    Option (List FLoc) :=
  if k = 0 then none
  else match mf.ops.val[k - 1]? with
    | some (.CallFunc _ sp) => if sp.val = 2 ^ 32 - 1 then none else
        (mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs csrs)))[sp.val]?
    | some (.CallRt _ sp) => if sp.val = 2 ^ 32 - 1 then none else
        (mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs csrs)))[sp.val]?
    | _ => none

theorem rootsAfter_absFx {x : RFx} {arch : Arch} (k : Nat) :
    (absFx x arch).rootsAfter k = rootsAfterMf arch.csrs x.mf k := rfl

/-- How machine function `mf` sits in the Lean program `P` as function `g`: its ops, frame size,
saved-CSR mask and StackMap rows (the program side of `Fits`). -/
structure MfIn (csrs : List Nat) (P : Prog) (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction) :
    Prop where
  hops : P.funcs[g]? = some mf.ops.val
  frame : P.frameSize g = mf.frame_size.val
  mask : P.savedCsrMask g = mf.saved_csr_mask.val
  roots : ∀ k rs, rootsAfterMf csrs mf k = some rs → P.stackRoots g k = some rs
  rootsFrom : ∀ k rs, P.stackRoots g k = some rs →
    rs ∈ mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs csrs))

theorem archOfTarget_real (t : Target) :
    archOfTarget t = Arch.x86 ∨ archOfTarget t = Arch.a64 := by
  cases t <;> simp [archOfTarget]

/-- **`fits_of_check`**: `check_func_cert` accepting `mf` for function `fi`, with `mf` function `g`
of the Lean program (`MfIn`), gives an `Fx` that `Fits` the program and passes `checkFunc`. -/
theorem fits_of_check {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ()))
    {P : Prog} {g : Nat} (hin : MfIn (archOfTarget target).csrs P g mf) :
    ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (x : RFx),
      prog.functions.val[fi.val]? = some lf ∧ x.f = lf.ssa ∧ x.mf = mf ∧ x.cert = cert ∧
      Fits (absFx x (archOfTarget target)) P g ∧
      checkFunc (absFx x (archOfTarget target)) prog.atom_table.val
        (prog.functions.val.map (·.ssa)) = true := by
  obtain ⟨lf, x, hlf, hf, hmf, hcert, ar, hframe, hsave, hlabels, hbr, hsmall, -, -, -, -, -, -, -, -, -, hcheck⟩ :=
    check_func_cert_ok h
  subst hmf
  refine ⟨lf, x, hlf, hf, rfl, hcert, ?_, hcheck⟩
  have hcsrs : x.a.csrs.val.length ≤ 8 := by
    have := congrArg List.length ar.csrs
    rw [List.length_map] at this
    rw [this]
    cases target <;> simp [archOfTarget, Arch.x86, Arch.a64]
  exact {
    hops := hin.hops
    frame := by rw [hin.frame, absFx_frame, hframe]
    save := by rw [absFx_save, absFx_arch, save_bytes_ok ar hcsrs hin.mask hsave]
    labels := by rw [absFx_labels, absFx_ops]; exact hlabels
    real := by rw [absFx_arch]; exact archOfTarget_real target
    roots := fun k rs hk => hin.roots k rs (by rw [← rootsAfter_absFx]; exact hk)
    rootsFrom := fun k rs hk => by rw [absFx_safepoints]; exact hin.rootsFrom k rs hk
    small := by rw [absFx_ops]; exact hsmall
    blockRow := by
      intro b hb
      rw [absFx_blockRow, absFx_f] at *
      rw [hbr, List.getElem?_map, List.getElem?_range (by rwa [hf] at hb), hf]
      rfl }

/-- **The Bridge for a whole program**: `check_program_strict` accepting the Mach program `mach`
of `low` gives, for every function `g` sitting in the Lean program `P` (`MfIn`), an `Fx` of
function `g` that `Fits` `P` and passes the mirror's `checkFunc`. -/
theorem program_fits_of_check {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {ctx : Slice U64}
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {P : Prog} (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g]) :
    ∀ g (hg : g < mach.functions.val.length), ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (x : RFx),
      low.functions.val[g]? = some lf ∧ x.f = lf.ssa ∧ x.mf = mach.functions.val[g] ∧
      Fits (absFx x (archOfTarget target)) P g ∧
      checkFunc (absFx x (archOfTarget target)) low.atom_table.val
        (low.functions.val.map (·.ssa)) = true := by
  intro g hg
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf, x, hlf, hf, hmf, -, hfits, hcheck⟩ := fits_of_check hc (hin i.val hg)
  exact ⟨lf, x, hlf, hf, hmf, hfits, hcheck⟩

end BeamcProofs.Sim.F0.CertBridge
