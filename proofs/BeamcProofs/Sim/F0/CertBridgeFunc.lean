/-
# The Bridge, step 5: `check_func_cert`

The tables `check_func_cert` builds (`block_row`, `label_at`) and its verdict, read on the mirror.
-/
import BeamcProofs.Sim.F0.CertBridgeTop
import BeamcProofs.Sim.F0.CertBridgeProbe

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok push_ok)
open Result
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- **`check_func_cert`'s first loop** builds `block_row`: the first row of every block
(`blockPc`), and the row count. `hinstrs`: a block's length fits the `u32` it is cast to. -/
theorem func_loop0_ok {f : ssa.SsaFunction}
    (hinstrs : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32) :
    ∀ m (acc : alloc.vec.Vec U32) (n : U32) (b : Usize) (res : alloc.vec.Vec U32 × U32),
      f.blocks.val.length - b.val = m → b.val ≤ f.blocks.val.length →
      acc.val.map (·.val) = (List.range b.val).map (blockPc f 0) → n.val = blockPc f 0 b.val →
      mach_verify.cert.check_func_cert_loop0 f.blocks acc n b = .ok res →
      res.1.val.map (·.val) = (List.range f.blocks.val.length).map (blockPc f 0) ∧
        res.2.val = blockPc f 0 f.blocks.val.length := by
  intro m
  induction m with
  | zero =>
    intro acc n b res hm hb hacc hn h
    rw [mach_verify.cert.check_func_cert_loop0.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt; have : b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · have e := (Result.ok_injective h).symm
      subst e
      have hbe : b.val = f.blocks.val.length := by omega
      exact ⟨by rw [hacc, hbe], by rw [hn, hbe]⟩
  | succ m ih =>
    intro acc n b res hm hb hacc hn h
    rw [mach_verify.cert.check_func_cert_loop0.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨acc1, hacc1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hacc1v := push_ok _ _ _ hacc1
      obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hsb'⟩ := vidx_ok _ _ _ hsb
      simp only [lift, bind_ok] at h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb1v := add1_ok _ _ hb1
      have hsbmem : sb ∈ f.blocks.val := by rw [hsb']; exact List.getElem_mem _
      have hlen := hinstrs sb hsbmem
      have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len sb.instrs)).val =
          sb.instrs.val.length := by
        rw [UScalar.cast_val_eq]
        simp only [alloc.vec.Vec.len]
        exact Nat.mod_eq_of_lt (by simpa using hlen)
      have hi3v := (uadd_val hi3).1
      have hn1v := (uadd_val hn1).1
      have hblk : f.blocks.val[b.val]? = some sb := by rw [List.getElem?_eq_getElem hlt', hsb']
      refine ih acc1 n1 b1 res (by omega) (by omega) ?_ ?_ h
      · rw [hacc1v, hb1v, List.map_append, hacc, List.range_succ, List.map_append]
        simp [hn]
      · rw [hn1v, hi3v, hcast, hn, hb1v, blockPc_succ f hblk]
        simp; omega
    · rename_i hlt; have : ¬ b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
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

/-- **`check_row` accepting row `i` checks its ids ascending** (the location loop), with no
premise on the other rows. -/
theorem check_row_asc (ar : ArchRel x.a arch) {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {b k i : Usize} (h : mach_verify.cert.check_row x prog b k i = .ok (.Ok ())) :
    ∀ r, x.cert.rows.val[i.val]? = some r → Ascending r.loc.val := by
  intro r0 hr0
  unfold mach_verify.cert.check_row at h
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

end BeamcProofs.Sim.F0.CertBridge
