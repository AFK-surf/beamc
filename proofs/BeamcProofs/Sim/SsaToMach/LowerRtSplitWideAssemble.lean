/-
L1 (stage 101, Route B): a checked map update chain, translated, meets the chain contract.

From `map_put_chain_ok` (the checker's acceptance), the translated rows are a well-formed `Chain1`
whose wide row is the translation of the original `MapPutAssoc` / `MapPutExact`, and the rows
compute it (`Chain1.contract`), given that the original's operands and destination are values
below the first fresh value `n0`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideXlate
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSem

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Assemble

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Kinds Chain Xlate

variable {World : Type}

/-- Consecutive tiles of `l` flatten to the slice they cover. -/
theorem tiles_flatten {α : Type} (l : List α) (P : Nat → Nat) :
    ∀ k, (∀ j < k, P j ≤ P (j + 1)) →
      ((List.range k).map fun j => (l.drop (P j)).take (P (j + 1) - P j)).flatten =
        (l.drop (P 0)).take (P k - P 0)
  | 0, _ => by simp
  | k + 1, mono => by
    have ih := tiles_flatten l P k (fun j hj => mono j (by omega))
    have le : P 0 ≤ P k := by
      clear ih
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ihk => exact Nat.le_trans (ihk (fun j hj => mono j (by omega))) (mono k (by omega))
    rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton,
      List.flatten_singleton]
    have mk := mono k (by omega)
    have split : P (k + 1) - P 0 = (P k - P 0) + (P (k + 1) - P k) := by omega
    rw [split, List.take_add, List.drop_drop]
    congr 3
    omega

/-- **A checked map update chain meets the chain contract under the translation.** -/
theorem mapPut_contract {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rows : Slice ssa.SsaInstr} {kind : U8} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType} {fb : Option Nat}
    (hk : lower_rt.map_put_kind op = ok kind) (nz : kind.val ≠ 0)
    (h : lower_rt.map_put_chain_ok rows kind (alloc.vec.Vec.deref dsts) (alloc.vec.Vec.deref args) fail n0 types =
      ok true)
    (exit : continuation f base fail = some fb)
    (argsBelow : ∀ v ∈ args.val, v.val < n0.val) (dstBelow : ∀ v ∈ dsts.val, v.val < n0.val)
    (runtime : Runtime World) (m : Nat) :
    ∃ (c : Chain1) (p : Prim),
      rows.val.mapM (fun r => instr f base entry r link) = some (c.rows.map Block.prim) ∧
      instr f base entry (.Prim dsts op args fail) link = some (.prim (c.wide p)) ∧
      c.k = rows.val.length ∧ c.WF ∧ c.temps.length = rows.val.length - 1 ∧
      (∀ r ∈ c.temps, ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val) ∧
      Contract runtime m c.rows (c.k - 1) (c.wide p) (· ∈ c.temps) := by
  obtain ⟨hd, ha, dlen, rpos, ⟨P, P0, Pn, each⟩, -, -⟩ := Check.map_put_chain_ok_spec hk nz h
  have deref_d : (alloc.vec.Vec.deref dsts).val = dsts.val := by simp [alloc.vec.Vec.deref]
  have deref_a : (alloc.vec.Vec.deref args).val = args.val := by simp [alloc.vec.Vec.deref]
  simp only [deref_d, deref_a] at hd ha dlen each Pn
  have ch : Check.Chain op fail rows.val dsts.val[0].val n0.val args.val true := by
    refine ⟨rpos, ha, P, P0, Pn, fun c hc => ⟨?_, fun _ => (each c hc).2⟩⟩
    have := (each c hc).1
    simpa [Check.chainCur] using this
  obtain ⟨h0, P', shape, P'0, P'n, mono, dval, even⟩ := shape_of_chain ch
  have opP : ∃ exact : Bool, prim op = some (if exact then .putMapExact else .putMapAssoc) ∧
      ∀ a b c, op ≠ .Bif a b c := by
    rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z
    · exact ⟨false, rfl, by simp⟩
    · exact ⟨true, rfl, by simp⟩
    · omega
  obtain ⟨exact, hp, notBif⟩ := opP
  set p : Prim := if exact then .putMapExact else .putMapAssoc with hpdef
  set D := fun j => dstOf (rows.val.getD j (.ConstNil 0#u32))
  set A := fun j => (args.val.drop (P' j)).take (P' (j + 1) - P' j)
  set k := rows.val.length
  have rep : ∀ ds, resultRep f ds p = p := by intro ds; cases exact <;> simp [p, resultRep]
  let c := chainOf entry k fb args.val[0] (fun _ => p) D A
  have ck : c.k = k := chainOf_k _ _ _ _ _ _ _
  -- destinations: `n0 + j` before the last, the original's at the last
  have dlast : D (k - 1) = dsts.val[0] := by
    apply valId_eq
    rw [dval (k - 1) (by omega)]
    simp [Check.chainDst, show k - 1 + 1 = k by omega]
  have dmid : ∀ j, j + 1 < k → (D j).val = n0.val + j := by
    intro j hj
    rw [dval j (by omega)]
    simp [Check.chainDst, show j + 1 ≠ k by omega]
  have dst0 := dstBelow dsts.val[0] (List.getElem_mem _)
  have distinct : ∀ i j, i < k → j < k → D i = D j → i = j := by
    intro i j hi hj e
    have ev : (D i).val = (D j).val := by rw [e]
    by_cases li : i + 1 = k <;> by_cases lj : j + 1 = k
    · omega
    · have := dmid j (by omega)
      have : i = k - 1 := by omega
      subst this; rw [dlast] at ev; omega
    · have := dmid i (by omega)
      have : j = k - 1 := by omega
      subst this; rw [dlast] at ev; omega
    · have := dmid i (by omega); have := dmid j (by omega); omega
  have tileSub : ∀ j < k, ∀ v ∈ A j, v ∈ args.val := by
    intro j hj v hv
    exact List.mem_of_mem_drop (List.mem_of_mem_take hv)
  have reads : ∀ v, (v = args.val[0] ∨ ∃ j < k, v ∈ A j) → ∀ j, j + 1 < k → v ≠ D j := by
    intro v hv j hj e
    have below : v.val < n0.val := by
      rcases hv with rfl | ⟨i, hi, hvi⟩
      · exact argsBelow _ (List.getElem_mem _)
      · exact argsBelow v (tileSub i hi v hvi)
    rw [e, dmid j hj] at below
    omega
  have wf : c.WF := chainOf_wf (by omega) distinct reads
  have flat : args.val = args.val[0] :: ((List.range k).map A).flatten := by
    rw [tiles_flatten args.val P' k (fun j hj => mono j hj), P'0, P'n]
    rw [List.take_of_length_le (by simp)]
    simpa using (List.cons_getElem_drop_succ (l := args.val) (n := 0) (h := h0)).symm
  have tempsFresh : ∀ r ∈ c.temps, ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val := by
    intro r hr
    simp only [c, chainOf, List.mem_map, List.mem_range] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    exact ⟨D j, rfl, by rw [dmid j (by omega)]; omega⟩
  refine ⟨c, p, ?_, ?_, ck, wf, by simp [c, chainOf], tempsFresh, ?_⟩
  · exact chain_translate shape (fun j _ => notBif) (fun j _ => hp) (fun j _ => rep _) exit
  · have hdv : dsts.val = [D (k - 1)] := by
      rw [dlast]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp dlen
      simp [hx]
    exact wide_translate notBif hp (rep _) exit hdv flat
  · have sem : c.Sem runtime m p := by
      refine SemChain.putMap_sem c runtime m exact (fun j hj => ?_) (fun j hj => ?_) (by omega)
      · rw [ck] at hj
        show (c.chunks.getD j (.gcSafepoint 0, [])).1 = p
        have hl : j < c.chunks.length := by simp [c, chainOf]; omega
        rw [List.getD_eq_getElem _ _ hl]
        simp [c, chainOf]
      · rw [ck] at hj
        have e := even rfl j hj
        have m1 := mono j hj
        have bound : P' (j + 1) ≤ args.val.length := by
          clear e m1
          have : ∀ i, j + 1 ≤ i → i ≤ k → P' (j + 1) ≤ P' i := by
            intro i hi hik
            induction i with
            | zero => omega
            | succ i ihi =>
              by_cases eq : j + 1 = i + 1
              · rw [eq]
              · exact Nat.le_trans (ihi (by omega) (by omega)) (mono i (by omega))
          rw [← P'n]; exact this k (by omega) (Nat.le_refl _)
        simp only [c, chainOf, Chain1.args, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_map, A,
          List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega)]
        exact e
    exact Chain1.contract wf sem

/-- Well-formedness from the destination values: `n0 + j` before the last, `dv < n0` at the last,
operands below `n0`. -/
theorem wf_of_dvals {entry : List ssa.ValId} {k n0 dv : Nat} {fb : Option Nat} {a0 : ssa.ValId}
    {P : Nat → Prim} {D : Nat → ssa.ValId} {A : Nat → List ssa.ValId} (pos : 0 < k)
    (dval : ∀ j < k, (D j).val = Check.chainDst k n0 dv j) (dvb : dv < n0) (a0b : a0.val < n0)
    (ab : ∀ j < k, ∀ v ∈ A j, v.val < n0) : (chainOf entry k fb a0 P D A).WF := by
  have dlast : (D (k - 1)).val = dv := by
    rw [dval (k - 1) (by omega)]; simp [Check.chainDst, show k - 1 + 1 = k by omega]
  have dmid : ∀ j, j + 1 < k → (D j).val = n0 + j := by
    intro j hj; rw [dval j (by omega)]; simp [Check.chainDst, show j + 1 ≠ k by omega]
  refine chainOf_wf pos ?_ ?_
  · intro i j hi hj e
    have ev : (D i).val = (D j).val := by rw [e]
    by_cases li : i + 1 = k <;> by_cases lj : j + 1 = k
    · omega
    · have := dmid j (by omega)
      have : i = k - 1 := by omega
      subst this; omega
    · have := dmid i (by omega)
      have : j = k - 1 := by omega
      subst this; omega
    · have := dmid i (by omega); have := dmid j (by omega); omega
  · intro v hv j hj e
    have below : v.val < n0 := by
      rcases hv with rfl | ⟨i, hi, hvi⟩
      · exact a0b
      · exact ab i hi v hvi
    rw [e, dmid j hj] at below
    omega

/-- The operation of a row (`TypeTest Float` otherwise, never read). -/
def opOf : ssa.SsaInstr → ssa.PrimOp
  | .Prim _ op _ _ => op
  | _ => .FloatBox

/-- The index chunk of a record update row. -/
def idxOf : ssa.SsaInstr → List Nat
  | .Prim _ (.UpdateRecord _ ri _) _ _ => ri.val.map (·.val)
  | _ => []

/-- **A checked record update chain meets the chain contract under the translation.** -/
theorem updateRecord_contract {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rows : Slice ssa.SsaInstr} {size : U32} {idxs : alloc.vec.Vec U32} {inplace : Bool}
    {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType} {fb : Option Nat}
    (h : lower_rt.update_record_chain_ok rows size (alloc.vec.Vec.deref idxs) (alloc.vec.Vec.deref dsts)
      (alloc.vec.Vec.deref args) fail n0 types = ok true)
    (exit : continuation f base fail = some fb)
    (argsBelow : ∀ v ∈ args.val, v.val < n0.val) (dstBelow : ∀ v ∈ dsts.val, v.val < n0.val)
    (runtime : Runtime World) (m : Nat) :
    ∃ (c : Chain1) (p : Prim),
      rows.val.mapM (fun r => instr f base entry r link) = some (c.rows.map Block.prim) ∧
      instr f base entry (.Prim dsts (.UpdateRecord size idxs inplace) args fail) link =
        some (.prim (c.wide p)) ∧
      c.k = rows.val.length ∧ c.WF ∧ c.temps.length = rows.val.length - 1 ∧
      (∀ r ∈ c.temps, ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val) ∧
      Contract runtime m c.rows (c.k - 1) (c.wide p) (· ∈ c.temps) := by
  obtain ⟨hd, ha, dlen, rpos, ⟨P, P0, Pn, each⟩, -, -⟩ := Check.update_record_chain_ok_spec h
  have deref_d : (alloc.vec.Vec.deref dsts).val = dsts.val := by simp [alloc.vec.Vec.deref]
  have deref_a : (alloc.vec.Vec.deref args).val = args.val := by simp [alloc.vec.Vec.deref]
  have deref_i : (alloc.vec.Vec.deref idxs).val = idxs.val := by simp [alloc.vec.Vec.deref]
  simp only [deref_d, deref_a, deref_i] at hd ha dlen each Pn
  set k := rows.val.length
  set D := fun j => dstOf (rows.val.getD j (.ConstNil 0#u32))
  set A := fun j => (args.val.drop (P j + 1)).take (P (j + 1) - P j)
  set ops := fun j => opOf (rows.val.getD j (.ConstNil 0#u32))
  set I := fun j => (idxs.val.drop (P j)).take (P (j + 1) - P j) |>.map (·.val)
  have h0 : 0 < args.val.length := by omega
  -- per row facts
  have rowAt : ∀ j (hj : j < k), ∃ rd ri ip ra, rows.val[j] = .Prim rd (.UpdateRecord size ri ip) ra fail ∧
      rd.val = [D j] ∧ (D j).val = Check.chainDst k n0.val dsts.val[0].val j ∧
      ri.val.map (·.val) = I j ∧ ra.val = (if j = 0 then args.val[0] else D (j - 1)) :: A j ∧
      ops j = .UpdateRecord size ri ip ∧ P j ≤ P (j + 1) ∧ P (j + 1) ≤ idxs.val.length := by
    intro j hj
    obtain ⟨rd, ri, ip, ra, hrow, hdv, hril, hral, ⟨hra0, hcur⟩, hpp, hp', hel⟩ := each j hj
    have dj : D j = rd.val.headD 0#u32 := by
      show dstOf (rows.val.getD j _) = _
      rw [List.getD_eq_getElem _ _ hj, hrow]; rfl
    obtain ⟨x, hx⟩ : ∃ x, rd.val = [x] := by
      cases hr : rd.val with
      | nil => simp [hr] at hdv
      | cons x t => cases t with
        | nil => exact ⟨x, rfl⟩
        | cons _ _ => simp [hr] at hdv
    have hDx : D j = x := by rw [dj, hx]; rfl
    refine ⟨rd, ri, ip, ra, hrow, by rw [hx, hDx], ?_, ?_, ?_, ?_, hpp, hp'⟩
    · rw [hDx]; simpa [hx] using hdv
    · simp only [I]
      apply List.ext_getElem
      · simp; omega
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have hi : i < ri.val.length := by simpa using h1
      have := (hel i hi (by omega) (by omega) (by omega)).1
      rw [this]
    · apply List.ext_getElem
      · simp [A, hral]; omega
      intro i h1 h2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        apply valId_eq
        rw [hcur]
        by_cases j0 : j = 0
        · simp [j0, Check.chainCur]
        · simp only [j0, ite_false, Check.chainCur]
          obtain ⟨rd', ri', ip', ra', hrow', hdv', -⟩ := each (j - 1) (by omega)
          have dj' : D (j - 1) = rd'.val.headD 0#u32 := by
            show dstOf (rows.val.getD (j - 1) _) = _
            rw [List.getD_eq_getElem _ _ (show j - 1 < k by omega), hrow']; rfl
          obtain ⟨x', hx'⟩ : ∃ x', rd'.val = [x'] := by
            cases hr : rd'.val with
            | nil => simp [hr] at hdv'
            | cons x t => cases t with
              | nil => exact ⟨x, rfl⟩
              | cons _ _ => simp [hr] at hdv'
          rw [dj', hx']
          simp [hx'] at hdv'
          simp [hdv']
      | succ i =>
        simp only [List.getElem_cons_succ, A, List.getElem_take, List.getElem_drop]
        have := (hel i (by omega) (by omega) (by omega) (by simp [hral] at h1; omega)).2
        rw [this]; congr 1; omega
    · show opOf (rows.val.getD j _) = _
      rw [List.getD_eq_getElem _ _ hj, hrow]; rfl
  have shape : ChainShape rows.val fail args.val[0] ops D A := ⟨rpos, fun j hj => by
    obtain ⟨rd, ri, ip, ra, hrow, hd', -, -, ha', hop, -⟩ := rowAt j hj
    exact ⟨rd, ra, by rw [hrow, hop], hd', ha'⟩⟩
  let Pp := fun j => Prim.updateRecord size.val (I j)
  let c := chainOf entry k fb args.val[0] Pp D A
  have ck : c.k = k := chainOf_k _ _ _ _ _ _ _
  have dst0 := dstBelow dsts.val[0] (List.getElem_mem _)
  have tileSub : ∀ j < k, ∀ v ∈ A j, v ∈ args.val := fun j _ v hv =>
    List.mem_of_mem_drop (List.mem_of_mem_take hv)
  have wf : c.WF := wf_of_dvals (by omega) (fun j hj => by obtain ⟨_, _, _, _, _, _, hv, _⟩ := rowAt j hj; exact hv)
    dst0 (argsBelow _ (List.getElem_mem _)) (fun j hj v hv => argsBelow v (tileSub j hj v hv))
  have mono : ∀ j < k, P j ≤ P (j + 1) := fun j hj => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, m1, _⟩ := rowAt j hj; exact m1
  -- the wide operation is the concatenated chunks
  have hpw : prim (.UpdateRecord size idxs inplace) =
      some (.updateRecord size.val ((List.range k).map I).flatten) := by
    have t := tiles_flatten idxs.val P k mono
    rw [P0, Pn] at t
    simp only [List.drop_zero, Nat.sub_zero, List.take_length] at t
    have e : ((List.range k).map I).flatten =
        (((List.range k).map fun j => (idxs.val.drop (P j)).take (P (j + 1) - P j)).flatten).map (·.val) := by
      rw [List.map_flatten, List.map_map]; rfl
    rw [e, t]; rfl
  have tempsFresh : ∀ r ∈ c.temps, ∃ v : ssa.ValId, r = slot entry v ∧ n0.val ≤ v.val := by
    intro r hr
    simp only [c, chainOf, List.mem_map, List.mem_range] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    obtain ⟨_, _, _, _, _, _, hv, _⟩ := rowAt j (by omega)
    refine ⟨D j, rfl, ?_⟩
    rw [hv]; simp [Check.chainDst, show j + 1 ≠ k by omega]
  refine ⟨c, .updateRecord size.val ((List.range k).map I).flatten, ?_, ?_, ck, wf, by simp [c, chainOf],
    tempsFresh, ?_⟩
  · refine chain_translate shape (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) exit
    · obtain ⟨_, _, _, _, _, _, _, _, _, hop, _⟩ := rowAt j hj; rw [hop]; simp
    · obtain ⟨_, ri, _, _, _, _, _, hri, _, hop, _⟩ := rowAt j hj; rw [hop]; simp [prim, Pp, hri]
    · simp [Pp, resultRep]
  · have hdv : dsts.val = [D (k - 1)] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp dlen
      rw [hx]; congr 1
      apply valId_eq
      obtain ⟨_, _, _, _, _, _, hv, _⟩ := rowAt (k - 1) (by omega)
      rw [hv]; simp [Check.chainDst, show k - 1 + 1 = k by omega, hx]
    have flat : args.val = args.val[0] :: ((List.range k).map A).flatten := by
      simp only [A]
      have t := tiles_flatten (args.val.drop 1) P k mono
      simp only [List.drop_drop] at t
      have e : ∀ j, 1 + P j = P j + 1 := fun j => by omega
      simp only [e] at t
      rw [t, P0, List.take_of_length_le (by simp; omega)]
      simpa using (List.cons_getElem_drop_succ (l := args.val) (n := 0) (h := h0)).symm
    exact wide_translate (by simp) hpw (by simp [resultRep]) exit hdv flat
  · have opj : ∀ j < c.k, c.op j = .updateRecord size.val (I j) := by
      intro j hj
      rw [ck] at hj
      show (c.chunks.getD j (.gcSafepoint 0, [])).1 = _
      rw [List.getD_eq_getElem _ _ (by simp [c, chainOf]; omega)]
      simp [c, chainOf, Pp]
    have lenj : ∀ j < c.k, (c.args j).length = (I j).length := by
      intro j hj
      rw [ck] at hj
      show (c.chunks.getD j (.gcSafepoint 0, [])).2.length = _
      rw [List.getD_eq_getElem _ _ (by simp [c, chainOf]; omega)]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, m1, m2⟩ := rowAt j hj
      simp [c, chainOf, A, I]
      omega
    have sem := SemChain.updateRecord_sem c runtime m size.val I opj lenj (by omega)
    rw [ck] at sem
    exact Chain1.contract wf sem

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Assemble
