/-
L1 (stage 101, Route B): a checked two-pass map lookup, translated, meets the chain contract.

From `map_get_chunks_ok`, the translated rows are the rows of an `MGChain` (pass 1 into fresh
temporaries, the last chunk, pass 2 into the destinations) whose wide row is the translation of the
original `MapGetElements`, and `MGChain.contract` applies.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideAssemble
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideMapGet

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.AssembleMG

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Kinds Chain Xlate Assemble MapGet

variable {World : Type}

/-- A checked lookup row reads the map and its tile of `args`. -/
theorem mgrow_shape {fail : Option ssa.BlockId} {row : ssa.SsaInstr} {map : ssa.ValId}
    {args : List ssa.ValId} {q len : Nat} (h : Check.MGRow fail row map args q len) :
    ∃ rd ra, row = .Prim rd .MapGetElements ra fail ∧ rd.val.length = len ∧
      ra.val = map :: (args.drop (1 + q)).take len := by
  obtain ⟨rd, ra, hrow, hrd, hra, ⟨h0, hm⟩, hb, hel⟩ := h
  refine ⟨rd, ra, hrow, hrd, ?_⟩
  apply List.ext_getElem
  · simp [hra]; omega
  intro i h1 h2
  cases i with
  | zero => simpa using hm
  | succ i =>
    simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    rw [hel i h1 (by omega)]

/-- A pass-2 (or last) row writes its tile of the destinations. -/
theorem mgdsts_dst {row : ssa.SsaInstr} {dsts : List ssa.ValId} {q n0 : Nat} {rd : alloc.vec.Vec ssa.ValId}
    {po : ssa.PrimOp} {ra : alloc.vec.Vec ssa.ValId} {rf : Option ssa.BlockId}
    (h : Check.MGDsts row dsts q false n0) (hrow : row = .Prim rd po ra rf) :
    rd.val = (dsts.drop q).take rd.val.length := by
  obtain ⟨rd', po', ra', rf', hrow', hb, hel⟩ := h
  rw [hrow] at hrow'
  simp only [ssa.SsaInstr.Prim.injEq] at hrow'
  obtain ⟨rfl, -, -, -⟩ := hrow'
  apply List.ext_getElem
  · simp; omega
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_drop]
  exact (hel i h1 (by omega)).2 rfl

/-- A pass-1 row writes `n0 + q + i`. -/
theorem mgdsts_tmp {row : ssa.SsaInstr} {dsts : List ssa.ValId} {q n0 : Nat} {rd : alloc.vec.Vec ssa.ValId}
    {po : ssa.PrimOp} {ra : alloc.vec.Vec ssa.ValId} {rf : Option ssa.BlockId}
    (h : Check.MGDsts row dsts q true n0) (hrow : row = .Prim rd po ra rf) :
    rd.val.map (·.val) = (List.range rd.val.length).map (n0 + q + ·) := by
  obtain ⟨rd', po', ra', rf', hrow', hb, hel⟩ := h
  rw [hrow] at hrow'
  simp only [ssa.SsaInstr.Prim.injEq] at hrow'
  obtain ⟨rfl, -, -, -⟩ := hrow'
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (hel i (by simpa using h1) (by simp at h1; omega)).1 rfl

/-- The destinations of a row (`[]` otherwise). -/
def rdOf : ssa.SsaInstr → List ssa.ValId
  | .Prim rd _ _ _ => rd.val
  | _ => []

/-- A lookup row's translation. -/
theorem instr_get {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {fb : Option Nat}
    (exit : continuation f base fail = some fb) :
    instr f base entry (.Prim rd .MapGetElements ra fail) link =
      some (.prim ⟨.getMapElements, ra.val.map (operand entry), rd.val.map (slot entry), fb⟩) :=
  instr_prim (by simp) rfl (by simp [resultRep]) exit

theorem Q_mono_le {Q : Nat → Nat} {L : Nat} (mono : ∀ j < L, Q j ≤ Q (j + 1)) :
    ∀ i j, i ≤ j → j ≤ L → Q i ≤ Q j := by
  intro i j hij hjL
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (mono j (by omega))

/-- **A checked two-pass lookup meets the chain contract under the translation.** -/
theorem mapGet_contract {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rows : Slice ssa.SsaInstr} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType} {fb : Option Nat}
    (h : lower_rt.map_get_chunks_ok rows (alloc.vec.Vec.deref dsts) (alloc.vec.Vec.deref args) fail n0 types =
      ok true)
    (exit : continuation f base fail = some fb)
    (argsBelow : ∀ v ∈ args.val, v.val < n0.val) (dstBelow : ∀ v ∈ dsts.val, v.val < n0.val)
    (dstsNodup : dsts.val.Nodup) (argsNotDst : ∀ v ∈ args.val, v ∉ dsts.val)
    (runtime : Runtime World) (m : Nat) :
    ∃ c : MGChain,
      rows.val.mapM (fun r => instr f base entry r link) = some (c.rows.map Block.prim) ∧
      instr f base entry (.Prim dsts .MapGetElements args fail) link = some (.prim c.wide) ∧
      c.rows.length = rows.val.length ∧ c.WF ∧ c.L = rows.val.length / 2 ∧
      (∀ r, c.fresh r → ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val) ∧
      Contract runtime m c.rows c.L c.wide c.fresh := by
  obtain ⟨odd, ha, alen, Q, Q0, lead, hL, lastRow, lastDsts, QL, -, -⟩ := Check.map_get_chunks_ok_spec h
  have deref_d : (alloc.vec.Vec.deref dsts).val = dsts.val := by simp [alloc.vec.Vec.deref]
  have deref_a : (alloc.vec.Vec.deref args).val = args.val := by simp [alloc.vec.Vec.deref]
  simp only [deref_d, deref_a] at ha alen lead lastRow lastDsts QL
  set L := rows.val.length / 2 with hLdef
  have rlen : rows.val.length = 2 * L + 1 := by omega
  let Q' := fun j => if j ≤ L then Q j else dsts.val.length
  have mono : ∀ j < L + 1, Q' j ≤ Q' (j + 1) := by
    intro j hj
    by_cases jL : j < L
    · simp only [Q', show j ≤ L by omega, show j + 1 ≤ L by omega, ite_true]
      exact (lead j jL).2
    · simp only [Q', show j ≤ L by omega, show ¬ j + 1 ≤ L by omega, ite_true, ite_false]
      have : j = L := by omega
      subst this; exact QL
  let ktile := fun j => (args.val.drop (1 + Q' j)).take (Q' (j + 1) - Q' j)
  let dtile := fun j => (dsts.val.drop (Q' j)).take (Q' (j + 1) - Q' j)
  let c : MGChain :=
    { map := operand entry args.val[0]
      keys := (List.range (L + 1)).map fun j => (ktile j).map (operand entry)
      dsts := (List.range (L + 1)).map fun j => (dtile j).map (slot entry)
      temps := (List.range L).map fun j => (rdOf (rows.val.getD j (.ConstNil 0#u32))).map (slot entry)
      fb := fb }
  have cC : c.C = L + 1 := by simp [c, MGChain.C]
  have cL : c.L = L := by simp [MGChain.L, cC]
  have keyAt : ∀ j ≤ L, c.key j = (ktile j).map (operand entry) := by
    intro j hj
    simp only [MGChain.key, c]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have dstAt : ∀ j ≤ L, c.dst j = (dtile j).map (slot entry) := by
    intro j hj
    simp only [MGChain.dst, c]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have tmpAt : ∀ j < L, c.tmp j = (rdOf (rows.val.getD j (.ConstNil 0#u32))).map (slot entry) := by
    intro j hj
    simp only [MGChain.tmp, c]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  -- each row's translation
  have rowAt : ∀ i (hi : i < rows.val.length),
      instr f base entry rows.val[i] link = some (.prim (c.row (c.key (c.chunkOf i)) (c.outOf i))) := by
    intro i hi
    by_cases i1 : i < L
    · obtain ⟨⟨h1, h2, r1, r2, d1, d2⟩, -⟩ := lead i i1
      obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape r1
      rw [hrow, instr_get exit]
      simp only [MGChain.chunkOf, MGChain.outOf, cL, show i ≤ L by omega, i1, ite_true,
        keyAt i (by omega), tmpAt i i1, MGChain.row]
      have hk : ktile i = (args.val.drop (1 + Q i)).take (Q (i + 1) - Q i) := by
        simp only [ktile, Q', if_pos (show i ≤ L by omega), if_pos (show i + 1 ≤ L by omega)]
      simp [hra, hk, rdOf, List.getD_eq_getElem?_getD, hi, hrow, c]
    · by_cases i2 : i = L
      · subst i2
        obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape lastRow
        have hd := mgdsts_dst lastDsts hrow
        rw [hrow, instr_get exit]
        simp only [MGChain.chunkOf, MGChain.outOf, cL, Nat.le_refl, Nat.lt_irrefl, ite_true, ite_false,
          keyAt L (Nat.le_refl _), dstAt L (Nat.le_refl _), MGChain.row]
        have hk : ktile L = (args.val.drop (1 + Q L)).take (dsts.val.length - Q L) := by
          simp only [ktile, Q', if_pos (Nat.le_refl L), if_neg (show ¬ L + 1 ≤ L by omega)]
        have hdt : dtile L = (dsts.val.drop (Q L)).take (dsts.val.length - Q L) := by
          simp only [dtile, Q', if_pos (Nat.le_refl L), if_neg (show ¬ L + 1 ≤ L by omega)]
        rw [hrd] at hd
        simp only [← hLdef] at hd hra
        simp [hra, hk, hdt, hd, c]
      · obtain ⟨j, rfl⟩ : ∃ j, i = L + 1 + j := ⟨i - L - 1, by omega⟩
        have jL : j < L := by omega
        obtain ⟨⟨h1, h2, r1, r2, d1, d2⟩, -⟩ := lead j jL
        obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape r2
        have hd := mgdsts_dst d2 hrow
        rw [hrow, instr_get exit]
        simp only [MGChain.chunkOf, MGChain.outOf, cL, show ¬ L + 1 + j ≤ L by omega,
          show ¬ L + 1 + j < L by omega, ite_false, show L + 1 + j - L - 1 = j by omega,
          keyAt j (by omega), dstAt j (by omega), MGChain.row]
        have hk : ktile j = (args.val.drop (1 + Q j)).take (Q (j + 1) - Q j) := by
          simp only [ktile, Q', if_pos (show j ≤ L by omega), if_pos (show j + 1 ≤ L by omega)]
        have hdt : dtile j = (dsts.val.drop (Q j)).take (Q (j + 1) - Q j) := by
          simp only [dtile, Q', if_pos (show j ≤ L by omega), if_pos (show j + 1 ≤ L by omega)]
        rw [hrd] at hd
        simp [hra, hk, hdt, hd, c]
  have crl : c.rows.length = rows.val.length := by rw [MGChain.rows_length, cL]; omega
  have Q'0 : Q' 0 = 0 := by simp [Q', Q0]
  have Q'end : Q' (L + 1) = dsts.val.length := by simp [Q']
  have Q'le : ∀ j ≤ L + 1, Q' j ≤ dsts.val.length := by
    intro j hj; rw [← Q'end]; exact Q_mono_le mono j (L + 1) hj (Nat.le_refl _)
  -- flattened tiles
  have dflat : ((List.range (L + 1)).map dtile).flatten = dsts.val := by
    rw [tiles_flatten dsts.val Q' (L + 1) mono, Q'0, Q'end]; simp
  have kflat : ((List.range (L + 1)).map ktile).flatten = args.val.drop 1 := by
    have t := tiles_flatten (args.val.drop 1) Q' (L + 1) mono
    simp only [List.drop_drop] at t
    rw [Q'0, Q'end] at t
    simp only [ktile]
    rw [t]
    simp only [Nat.sub_zero, Nat.add_zero]
    exact List.take_of_length_le (by simp; omega)
  have cdflat : c.dsts.flatten = dsts.val.map (slot entry) := by
    simp only [c]; rw [← dflat, List.map_flatten, List.map_map]; rfl
  have ckflat : c.keys.flatten = (args.val.drop 1).map (operand entry) := by
    simp only [c]; rw [← kflat, List.map_flatten, List.map_map]; rfl
  have argsSplit : args.val.map (operand entry) = c.map :: c.keys.flatten := by
    rw [ckflat]
    have e : args.val[0] :: args.val.drop 1 = args.val := by
      simpa using List.cons_getElem_drop_succ (l := args.val) (n := 0) (h := ha)
    conv_lhs => rw [← e]
    simp [c]
  -- pass-1 destinations
  have tmpVals : ∀ j < L, ∀ a ∈ rdOf (rows.val.getD j (.ConstNil 0#u32)),
      n0.val + Q j ≤ a.val ∧ a.val < n0.val + Q (j + 1) := by
    intro j hj a ha'
    obtain ⟨⟨h1, h2, r1, r2, d1, d2⟩, mj⟩ := lead j hj
    obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape r1
    have hv := mgdsts_tmp d1 hrow
    have hr : rdOf (rows.val.getD j (.ConstNil 0#u32)) = rd.val := by
      rw [List.getD_eq_getElem _ _ h1, hrow]; rfl
    rw [hr] at ha'
    have : a.val ∈ rd.val.map (·.val) := List.mem_map_of_mem ha'
    rw [hv, hrd] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.mp this
    simp only [List.mem_range] at hi
    omega
  have tmpNodup : ∀ j < L, (rdOf (rows.val.getD j (.ConstNil 0#u32))).Nodup := by
    intro j hj
    obtain ⟨⟨h1, h2, r1, r2, d1, d2⟩, mj⟩ := lead j hj
    obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape r1
    have hv := mgdsts_tmp d1 hrow
    have hr : rdOf (rows.val.getD j (.ConstNil 0#u32)) = rd.val := by
      rw [List.getD_eq_getElem _ _ h1, hrow]; rfl
    rw [hr]
    apply List.Nodup.of_map (·.val)
    rw [hv]
    exact List.Nodup.map (fun x y e => by simpa using e) List.nodup_range
  have tempsMem : ∀ r ∈ c.temps.flatten, ∃ j < L, ∃ a ∈ rdOf (rows.val.getD j (.ConstNil 0#u32)),
      r = slot entry a := by
    intro r hr
    simp only [c, List.mem_flatten, List.mem_map, List.mem_range] at hr
    obtain ⟨l, ⟨j, hj, rfl⟩, hl⟩ := hr
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hl
    exact ⟨j, hj, a, ha', rfl⟩
  have tempsBig : ∀ r ∈ c.temps.flatten, ∀ a : ssa.ValId, r = slot entry a → n0.val ≤ a.val := by
    intro r hr a e
    obtain ⟨j, hj, b, hb, rfl⟩ := tempsMem r hr
    have := slot_injective entry e
    subst this
    have := tmpVals j hj b hb
    omega
  have wf : c.WF := by
    refine ⟨by rw [cC]; omega, by simp [c, MGChain.C], by rw [cL]; simp [c], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [cC] at hj
      rw [dstAt j (by omega), keyAt j (by omega)]
      have := Q'le (j + 1) (by omega)
      simp [ktile, dtile]; omega
    · intro j hj
      rw [cL] at hj
      rw [tmpAt j hj, keyAt j (by omega)]
      obtain ⟨⟨h1, h2, r1, r2, d1, d2⟩, mj⟩ := lead j hj
      obtain ⟨rd, ra, hrow, hrd, hra⟩ := mgrow_shape r1
      have hr : rdOf (rows.val.getD j (.ConstNil 0#u32)) = rd.val := by
        rw [List.getD_eq_getElem _ _ h1, hrow]; rfl
      have := Q'le (j + 1) (by omega)
      simp only [List.length_map, hr, hrd, ktile, List.length_take, List.length_drop]
      simp only [Q', show j ≤ L by omega, show j + 1 ≤ L by omega, ite_true] at this ⊢
      omega
    · rw [cdflat]; exact List.Nodup.map (slot_injective entry) dstsNodup
    · simp only [c]
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        simp only [List.mem_range] at hj
        exact List.Nodup.map (slot_injective entry) (tmpNodup j hj)
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := L))
        intro i j hi hj lt x hx hy
        simp only [List.mem_range] at hi hj
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hy
        have be := slot_injective entry e
        rw [be] at hb
        have v1 := tmpVals i hi a ha'
        have v2 := tmpVals j hj a hb
        have := Q_mono_le (fun k hk => (lead k hk).2) (i + 1) j (by omega) (by omega)
        omega
    · intro r hr ht
      rw [cdflat] at hr
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      have := tempsBig _ ht d rfl
      have := dstBelow d hd
      omega
    · intro o ho s hs
      rw [← argsSplit] at ho
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ho
      simp only [operand, Operand.param.injEq] at hs
      have sa : s = slot entry a := by omega
      subst sa
      refine ⟨fun ht => ?_, fun hd => ?_⟩
      · have := tempsBig _ ht a rfl
        have := argsBelow a ha'
        omega
      · rw [cdflat] at hd
        obtain ⟨d, hd', e⟩ := List.mem_map.mp hd
        have := slot_injective entry e
        subst this
        exact argsNotDst d ha' hd'
  have freshSlots : ∀ r, c.fresh r → ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val := by
    intro r hr
    obtain ⟨j, hj, a, ha', rfl⟩ := tempsMem r hr
    exact ⟨a, rfl, by have := tmpVals j hj a ha'; omega⟩
  refine ⟨c, ?_, ?_, crl, wf, cL, freshSlots, MGChain.contract wf⟩
  · apply mapM_of_getElem (by simp [crl])
    intro i h1 h2
    rw [rowAt i h1]
    simp only [List.getElem_map, Option.some.injEq, Block.prim.injEq]
    exact (MGChain.rows_getElem (by simpa using h2)).symm
  · rw [instr_get exit, argsSplit, ← cdflat]; rfl

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.AssembleMG
