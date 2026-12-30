/-
L1 (stage 101, Route B): the reference translation of a checked chunk.

The rows `split_chunks_ok` accepts for a one-result wide instruction (`map_put_chain_ok`,
`update_record_chain_ok`) are a chain of single-destination `Prim` rows, each reading the previous
row's result first. Their translation is the row list of a `Chain1` whose head is the translated
first operand, whose temporaries are the slots of the intermediate destinations, and whose
destination is the slot of the last row's.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideKinds
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCheck

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Xlate

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Kinds Chain

/-- `mapM` by elements. -/
theorem mapM_of_getElem {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ j (h1 : j < xs.length) (h2 : j < ys.length), g xs[j] = some ys[j]) → xs.mapM g = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | x :: xs, y :: ys, len, each => by
    have h0 := each 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have rest := mapM_of_getElem (g := g) (xs := xs) (ys := ys) (by simpa using len)
      (fun j h1 h2 => by
        have r := each (j + 1) (by simp; omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at r
        exact r)
    simp [List.mapM_cons, h0, rest]

/-- A single-destination `Prim` row whose operation translates to `p` and keeps its representation. -/
theorem instr_prim {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {p : Prim}
    {fb : Option Nat} (notBif : ∀ a b c, op ≠ .Bif a b c) (hp : prim op = some p)
    (rep : resultRep f rd.val p = p) (exit : continuation f base fail = some fb) :
    instr f base entry (.Prim rd op ra fail) link =
      some (.prim ⟨p, ra.val.map (operand entry), rd.val.map (slot entry), fb⟩) := by
  cases op
  case Bif a b c => exact absurd rfl (notBif a b c)
  all_goals first
    | (simp only [instr, hp, rep, exit, Option.bind_eq_bind, Option.pure_def, Option.bind_some]; done)
    | simp_all [instr, prim]

/-- The shape of a chain of single-destination rows: row `j` is `ops j` writing `D j`, reading
`a0` (first row) or `D (j - 1)` and then `A j`. -/
structure ChainShape (rows : List ssa.SsaInstr) (fail : Option ssa.BlockId) (a0 : ssa.ValId)
    (ops : Nat → ssa.PrimOp) (D : Nat → ssa.ValId) (A : Nat → List ssa.ValId) : Prop where
  pos : 0 < rows.length
  row : ∀ j (h : j < rows.length), ∃ rd ra, rows[j] = .Prim rd (ops j) ra fail ∧ rd.val = [D j] ∧
    ra.val = (if j = 0 then a0 else D (j - 1)) :: A j

/-- The `Chain1` of a chain shape under the translation. -/
def chainOf (entry : List ssa.ValId) (k : Nat) (fb : Option Nat) (a0 : ssa.ValId) (P : Nat → Prim)
    (D : Nat → ssa.ValId) (A : Nat → List ssa.ValId) : Chain1 where
  head := operand entry a0
  chunks := (List.range k).map fun j => (P j, (A j).map (operand entry))
  temps := (List.range (k - 1)).map fun j => slot entry (D j)
  dst := slot entry (D (k - 1))
  fb := fb

theorem chainOf_k (entry : List ssa.ValId) (k : Nat) (fb : Option Nat) (a0 : ssa.ValId) (P : Nat → Prim)
    (D : Nat → ssa.ValId) (A : Nat → List ssa.ValId) : (chainOf entry k fb a0 P D A).k = k := by
  simp [chainOf, Chain1.k]

/-- **The translation of a chain is its `Chain1`'s rows.** -/
theorem chain_translate {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rows : List ssa.SsaInstr} {fail : Option ssa.BlockId} {a0 : ssa.ValId} {ops : Nat → ssa.PrimOp}
    {D : Nat → ssa.ValId} {A : Nat → List ssa.ValId} {P : Nat → Prim} {fb : Option Nat}
    (shape : ChainShape rows fail a0 ops D A)
    (notBif : ∀ j < rows.length, ∀ a b c, ops j ≠ .Bif a b c)
    (hp : ∀ j < rows.length, prim (ops j) = some (P j))
    (rep : ∀ j < rows.length, resultRep f [D j] (P j) = P j)
    (exit : continuation f base fail = some fb) :
    rows.mapM (fun r => instr f base entry r link) =
      some ((chainOf entry rows.length fb a0 P D A).rows.map Block.prim) := by
  apply mapM_of_getElem (by simp [Chain1.rows_length, chainOf_k])
  intro j h1 h2
  obtain ⟨rd, ra, hrow, hd, ha⟩ := shape.row j h1
  rw [hrow, instr_prim (notBif j h1) (hp j h1) (by rw [hd]; exact rep j h1) exit]
  simp only [List.getElem_map, Chain1.rows, List.getElem_range, Chain1.row, hd, ha, Option.some.injEq,
    Block.prim.injEq]
  have hk : j < rows.length := h1
  simp only [chainOf, Chain1.op, Chain1.args, Chain1.cur, Chain1.out, Chain1.k, List.length_map,
    List.length_range, List.map_cons, List.map_nil]
  simp only [PrimBlock.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD, hk]
  · by_cases j0 : j = 0
    · subst j0; simp [List.getD_eq_getElem?_getD, hk]
    · have : j - 1 < rows.length - 1 := by omega
      simp [j0, List.getD_eq_getElem?_getD, hk, this, operand]
  · by_cases last : j + 1 = rows.length
    · have : j = rows.length - 1 := by omega
      subst this; simp [last]
    · have : j < rows.length - 1 := by omega
      simp [last, List.getD_eq_getElem?_getD, this]
  · trivial

/-- **The chain is well formed** when its destinations are distinct and its operands are none of
the intermediate destinations. -/
theorem chainOf_wf {entry : List ssa.ValId} {k : Nat} {fb : Option Nat} {a0 : ssa.ValId} {P : Nat → Prim}
    {D : Nat → ssa.ValId} {A : Nat → List ssa.ValId} (pos : 0 < k)
    (distinct : ∀ i j, i < k → j < k → D i = D j → i = j)
    (reads : ∀ v, (v = a0 ∨ ∃ j < k, v ∈ A j) → ∀ j, j + 1 < k → v ≠ D j) :
    (chainOf entry k fb a0 P D A).WF where
  pos := by rw [chainOf_k]; exact pos
  temps_len := by simp [chainOf, Chain1.k]
  nodup := by
    simp only [chainOf]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    exact distinct i j (by omega) (by omega) (slot_injective entry e)
  dst_fresh := by
    simp only [chainOf, List.mem_map, List.mem_range, not_exists, not_and]
    intro j hj e
    have := distinct j (k - 1) (by omega) (by omega) (slot_injective entry e)
    omega
  reads_fresh := by
    intro o ho s hs
    simp only [chainOf, List.mem_map, List.mem_range, not_exists, not_and]
    intro j hj e
    simp only [chainOf, List.mem_cons, List.map_map, List.mem_flatten, List.mem_map, List.mem_range,
      Function.comp] at ho
    rcases ho with rfl | ⟨l, ⟨i, hi, rfl⟩, hl⟩
    · simp only [operand, Operand.param.injEq] at hs
      exact reads a0 (.inl rfl) j (by omega) (slot_injective entry (by omega))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      simp only [operand, Operand.param.injEq] at hs
      exact reads v (.inr ⟨i, hi, hv⟩) j (by omega) (slot_injective entry (by omega))

/-- **The wide row is the translation of the original instruction.** -/
theorem wide_translate {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {p : Prim}
    {fb : Option Nat} {k : Nat} {a0 : ssa.ValId} {P : Nat → Prim} {D : Nat → ssa.ValId}
    {A : Nat → List ssa.ValId} (notBif : ∀ a b c, op ≠ .Bif a b c) (hp : prim op = some p)
    (rep : resultRep f rd.val p = p) (exit : continuation f base fail = some fb)
    (hd : rd.val = [D (k - 1)]) (ha : ra.val = a0 :: ((List.range k).map A).flatten) :
    instr f base entry (.Prim rd op ra fail) link = some (.prim ((chainOf entry k fb a0 P D A).wide p)) := by
  rw [instr_prim notBif hp rep exit]
  simp [Chain1.wide, chainOf, hd, ha, List.map_flatten, List.map_map, Function.comp_def]

/-- The destination of a single-destination `Prim` row (`0` otherwise). -/
def dstOf : ssa.SsaInstr → ssa.ValId
  | .Prim rd _ _ _ => rd.val.headD 0#u32
  | _ => 0#u32

theorem valId_eq {a b : ssa.ValId} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

/-- **A checked one-operation chain has the chain shape**: row `j` writes `dstOf rows[j]`, whose
value is `chainDst`, and reads the previous destination (or `args[0]`) and its tile of `args`. -/
theorem shape_of_chain {op : ssa.PrimOp} {fail : Option ssa.BlockId} {rows : List ssa.SsaInstr}
    {dst n0 : Nat} {args : List ssa.ValId} {even : Bool}
    (ch : Check.Chain op fail rows dst n0 args even) :
    ∃ (h0 : 0 < args.length) (P : Nat → Nat),
      ChainShape rows fail args[0] (fun _ => op) (fun j => dstOf (rows.getD j (.ConstNil 0#u32)))
        (fun j => (args.drop (P j)).take (P (j + 1) - P j)) ∧
      P 0 = 1 ∧ P rows.length = args.length ∧ (∀ j < rows.length, P j ≤ P (j + 1)) ∧
      (∀ j < rows.length, (dstOf (rows.getD j (.ConstNil 0#u32))).val = Check.chainDst rows.length n0 dst j) ∧
      (even = true → ∀ j < rows.length, (P (j + 1) - P j) % 2 = 0) := by
  obtain ⟨pos, h0, P, P0, Pn, each⟩ := ch
  have dstAt : ∀ j (hj : j < rows.length), ∃ rd ra, rows[j] = .Prim rd op ra fail ∧
      rd.val = [dstOf (rows.getD j (.ConstNil 0#u32))] ∧
      (dstOf (rows.getD j (.ConstNil 0#u32))).val = Check.chainDst rows.length n0 dst j := by
    intro j hj
    obtain ⟨⟨rd, ra, hrow, hd, -⟩, -⟩ := each j hj
    refine ⟨rd, ra, hrow, ?_, ?_⟩
    · obtain ⟨x, hx⟩ : ∃ x, rd.val = [x] := by
        cases hr : rd.val with
        | nil => simp [hr] at hd
        | cons x t => cases t with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp [hr] at hd
      rw [hx]; simp [List.getD_eq_getElem?_getD, hj, hrow, dstOf, hx]
    · have : rd.val.map (·.val) = [Check.chainDst rows.length n0 dst j] := hd
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hrow, dstOf]
      cases hr : rd.val with
      | nil => simp [hr] at this
      | cons x t => simp_all
  refine ⟨h0, P, ⟨pos, ?_⟩, P0, Pn, fun j hj => ?_, fun j hj => by obtain ⟨_, _, _, _, hv⟩ := dstAt j hj; exact hv,
    fun ev j hj => (each j hj).2 ev⟩
  rotate_left
  · obtain ⟨⟨_, _, _, _, _, _, hpp, _⟩, _⟩ := each j hj; exact hpp
  intro j hj
  obtain ⟨⟨rd, ra, hrow, hd, hlen, ⟨hra, hcur⟩, hpp, hp', hargs⟩, -⟩ := each j hj
  obtain ⟨rd', ra', hrow', hd', -⟩ := dstAt j hj
  rw [hrow] at hrow'
  simp only [ssa.SsaInstr.Prim.injEq] at hrow'
  obtain ⟨rfl, -, rfl, -⟩ := hrow'
  refine ⟨rd, ra, hrow, hd', ?_⟩
  apply List.ext_getElem
  · simp [hlen]; omega
  intro i h1 h2
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    apply valId_eq
    rw [hcur]
    by_cases j0 : j = 0
    · simp [j0]
    · simp only [j0, if_false]
      obtain ⟨_, _, _, _, hv⟩ := dstAt (j - 1) (by omega)
      rw [hv]
  | succ i =>
    simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    exact hargs i (by omega) (by simp [hlen] at h1; omega)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Xlate
