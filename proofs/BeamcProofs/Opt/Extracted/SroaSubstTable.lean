import BeamcProofs.Opt.Extracted.SroaTermReads
import BeamcProofs.Opt.Extracted.SinkReads
import BeamcProofs.Opt.Extracted.ResolveAvoids
/-
  The substitution of one call edit.

  Substituting uses keeps every instruction's destinations and side exit,
  and every terminator's arms (`subst_shape`, `armTargets_subst`). The
  projection pass maps each dropped projection's destination to the matching
  fresh result and leaves every other entry alone (`projection_forwarded`,
  `ProjectionScan.entries`). The fresh results lie past the caller's values,
  so the production resolution keeps that table: a use is replaced by its
  projection's result exactly when it is a dropped destination
  (`CallEdit.lookup_cases`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok)
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets)

section Shape

/-- Substituting uses keeps an instruction's destinations and side exit. -/
theorem subst_shape {x x' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (rewrite : opt.ir.instr_subst_uses x table = ok x') :
    verifierDestinations x' = verifierDestinations x ∧ sideExit x' = sideExit x := by
  cases x
  case RecvWait v exit =>
    cases v with
    | none =>
      simp only [opt.ir.instr_subst_uses] at rewrite
      cases Result.ok_injective rewrite
      exact ⟨rfl, rfl⟩
    | some t =>
      simp only [opt.ir.instr_subst_uses, bind_eq_ok] at rewrite
      obtain ⟨_, _, rewrite⟩ := rewrite
      cases Result.ok_injective rewrite
      exact ⟨rfl, rfl⟩
  all_goals simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals exact ⟨rfl, rfl⟩

private theorem index_at {cases : alloc.vec.Vec ssa.SwitchCase} {k : Usize} (inside : k.val < cases.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SwitchCase) cases k =
      ok (cases.val[k.val]'inside) := by
  obtain ⟨v, hv, hvEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.index_usize_spec cases k (by scalar_tac))
  exact hvEq ▸ hv

private theorem arms_body_congr {cases cases' : alloc.vec.Vec ssa.SwitchCase}
    (lengths : cases'.val.length = cases.val.length)
    (targets : ∀ (j : Nat) (sc sc' : ssa.SwitchCase), cases.val[j]? = some sc → cases'.val[j]? = some sc' →
      sc'.target = sc.target) :
    opt.ir.term_arms_loop.body cases' = opt.ir.term_arms_loop.body cases := by
  funext out k
  simp only [opt.ir.term_arms_loop.body]
  have lenEq : alloc.vec.Vec.len cases' = alloc.vec.Vec.len cases := by
    apply UScalar.eq_of_val_eq
    simp [lengths]
  rw [lenEq]
  split
  · rename_i inside
    have kIn : k.val < cases.val.length := by scalar_tac
    have kIn' : k.val < cases'.val.length := by omega
    have same := targets k.val _ _ (List.getElem?_eq_getElem kIn) (List.getElem?_eq_getElem kIn')
    rw [index_at kIn, index_at kIn']
    simp only [bind_ok, same]
  · rfl

/-- Substituting uses keeps a terminator's arms. -/
theorem term_subst_arms {term term' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (rewrite : opt.ir.term_subst_uses term table = ok term') :
    ∀ out, opt.ir.term_arms term' out = opt.ir.term_arms term out := by
  cases term
  case Switch val kind cases defBb defArgs =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨cases', scanned, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
    cases Result.ok_injective rewrite
    obtain ⟨lengths, targets⟩ := SubstReads.term_subst_cases_preserves scanned
    intro out
    simp only [opt.ir.term_arms, opt.ir.term_arms_loop]
    rw [arms_body_congr lengths fun j sc sc' at_ at' =>
      (targets j (Nat.zero_le _) (List.getElem?_eq_some_iff.mp at_).1 sc sc' at_ at').1]
  all_goals simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals intro out; rfl

theorem armTargets_subst {term term' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (rewrite : opt.ir.term_subst_uses term table = ok term') : armTargets term' = armTargets term := by
  have same : BeamcProofs.Ssa.termTargets term' = BeamcProofs.Ssa.termTargets term := by
    cases term
    case Switch val kind cases defBb defArgs =>
      simp only [opt.ir.term_subst_uses, lift, bind_ok] at rewrite
      obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
      obtain ⟨cases', scanned, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
      obtain ⟨_, _, rewrite⟩ := (bind_eq_ok _ _ _).mp rewrite
      cases Result.ok_injective rewrite
      obtain ⟨lengths, targets⟩ := SubstReads.term_subst_cases_preserves scanned
      have kept : cases'.val.map (·.target) = cases.val.map (·.target) := by
        refine List.ext_getElem (by simp [lengths]) fun j h h' => ?_
        have inside : j < cases.val.length := by simpa using h'
        have inside' : j < cases'.val.length := by simpa using h
        rw [List.getElem_map, List.getElem_map]
        exact (targets j (Nat.zero_le _) inside _ _ (List.getElem?_eq_getElem inside)
          (List.getElem?_eq_getElem inside')).1
      simp only [BeamcProofs.Ssa.termTargets, kept]
    all_goals simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
    all_goals
      repeat' first
        | obtain ⟨_, changed, rewrite⟩ := rewrite
        | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
          rw [bind_eq_ok] at rewrite
      cases Result.ok_injective rewrite
    all_goals rfl
  rw [armTargets, armTargets, same]

end Shape

section Filter

variable {α : Type} (keep : α → Bool)

/-- The kept elements strictly before a position. -/
def keptBefore (xs : List α) (k : Nat) : Nat := ((xs.take k).filter keep).length

theorem filter_at {xs : List α} {k : Nat} {x : α} (at_ : xs[k]? = some x) (kept : keep x = true) :
    (xs.filter keep)[keptBefore keep xs k]? = some x := by
  induction xs generalizing k with
  | nil => simp at at_
  | cons y rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      simp [keptBefore, kept]
    | succ k =>
      simp only [List.getElem?_cons_succ] at at_
      have step := ih at_
      by_cases ky : keep y = true
      · simpa [keptBefore, List.filter_cons, ky] using step
      · simpa [keptBefore, List.filter_cons, ky] using step

theorem filter_from {xs : List α} {k' : Nat} {x : α} (at_ : (xs.filter keep)[k']? = some x) :
    ∃ k, xs[k]? = some x ∧ keep x = true ∧ keptBefore keep xs k = k' := by
  induction xs generalizing k' with
  | nil => simp at at_
  | cons y rest ih =>
    by_cases ky : keep y = true
    · rw [List.filter_cons_of_pos ky] at at_
      cases k' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        exact ⟨0, rfl, ky, by simp [keptBefore]⟩
      | succ k' =>
        obtain ⟨k, atK, kx, count⟩ := ih (by simpa using at_)
        exact ⟨k + 1, by simpa using atK, kx, by simp [keptBefore, ky] at count ⊢; omega⟩
    · rw [List.filter_cons_of_neg ky] at at_
      obtain ⟨k, atK, kx, count⟩ := ih at_
      exact ⟨k + 1, by simpa using atK, kx, by simpa [keptBefore, List.filter_cons, ky] using count⟩

theorem keptBefore_lt {xs : List α} {k₁ k₂ : Nat} {x : α} (ordered : k₁ < k₂) (at_ : xs[k₁]? = some x)
    (kept : keep x = true) : keptBefore keep xs k₁ < keptBefore keep xs k₂ := by
  induction xs generalizing k₁ k₂ with
  | nil => simp at at_
  | cons y rest ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      cases k₁ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        simp [keptBefore, kept]
      | succ k₁ =>
        have step := ih (k₁ := k₁) (k₂ := k₂) (by omega) (by simpa using at_)
        by_cases ky : keep y = true
        · simp only [keptBefore, List.take_succ_cons, List.filter_cons, ky, ite_true, List.length_cons] at step ⊢
          omega
        · simpa [keptBefore, List.filter_cons, ky] using step

end Filter

section Table

/-- A projection of the tuple in one of the rows. -/
def Dropped (rows : Blocks) (t d : ssa.ValId) (index : U32) : Prop :=
  ∃ row ∈ rows.val, ssa.SsaInstr.TupleGet d t index ∈ row.instrs.val

/-- Each entry is fixed, or maps a dropped destination to its element. -/
def Entries (rows : Blocks) (t : ssa.ValId) (elements table : Values) : Prop :=
  ∀ (v w : ssa.ValId), table.val[v.val]? = some w →
    w = v ∨ ∃ index, Dropped rows t v index ∧ elements.val[index.val]? = some w

/-- Every selected destination maps to its element. -/
def Forwarded (selected : ssa.ValId → U32 → Prop) (elements table : Values) : Prop :=
  ∀ d index, selected d index → ∃ w, elements.val[index.val]? = some w ∧ table.val[d.val]? = some w

variable {t : ssa.ValId} {elements initial final : Values}

theorem ProjectionScan.entries {old emitted result : Instructions} {n : Usize}
    (scan : ProjectionScan t elements old initial emitted n final result) {rows : Blocks}
    (inRows : ∀ d index, ssa.SsaInstr.TupleGet d t index ∈ old.val → Dropped rows t d index)
    (start : Entries rows t elements initial) : Entries rows t elements final := by
  induction scan with
  | start => exact start
  | @append i next before after prior more instr _ read step _ ih =>
    cases step with
    | kept => exact ih
    | @erased dst index value isGet found =>
      subst isGet
      intro v w entry
      have castDst : (UScalar.cast .Usize dst).val = dst.val := by simp
      rw [alloc.vec.Vec.set_val_eq, castDst, List.getElem?_set] at entry
      split at entry
      · rename_i same
        have sameId : dst = v := UScalar.eq_of_val_eq same
        subst sameId
        split at entry
        · cases Option.some.inj entry
          exact .inr ⟨index, inRows _ _ (List.mem_of_getElem? read), found⟩
        · cases entry
      · exact ih v w entry

theorem ProjectionScan.forwarded {old emitted result : Instructions} {n : Usize}
    (scan : ProjectionScan t elements old initial emitted n final result) {D : ssa.ValId → U32 → Prop}
    (inD : ∀ d index, ssa.SsaInstr.TupleGet d t index ∈ old.val → D d index)
    (same : ∀ d i i', D d i → D d i' → i = i')
    (fits : ∀ d i, D d i → d.val < initial.val.length)
    {S : ssa.ValId → U32 → Prop} (sub : ∀ d i, S d i → D d i) (start : Forwarded S elements initial) :
    final.val.length = initial.val.length ∧
      Forwarded (fun d i => S d i ∨ ssa.SsaInstr.TupleGet d t i ∈ old.val.take n.val) elements final := by
  induction scan with
  | start =>
    refine ⟨rfl, fun d i member => ?_⟩
    rcases member with s | m
    · exact start d i s
    · simp at m
  | @append i next before after prior more instr _ read step inc ih =>
    obtain ⟨length, held⟩ := ih
    have takeNext : old.val.take next.val = old.val.take i.val ++ [instr] := by
      rw [inc, List.take_add_one, read]; rfl
    have inOld : ∀ d j, ssa.SsaInstr.TupleGet d t j ∈ old.val.take next.val → D d j := fun d j m =>
      inD d j (List.mem_of_mem_take m)
    cases step with
    | kept notGet _ =>
      refine ⟨length, fun d j member => held d j ?_⟩
      rcases member with s | m
      · exact .inl s
      · rw [takeNext, List.mem_append, List.mem_singleton] at m
        rcases m with m | m
        · exact .inr m
        · exact (notGet d j m.symm).elim
    | @erased dst index value isGet found =>
      subst isGet
      have dstD : D dst index := inD _ _ (List.mem_of_getElem? read)
      have dstFits := fits _ _ dstD
      have castDst : (UScalar.cast .Usize dst).val = dst.val := by simp
      refine ⟨by simp [alloc.vec.Vec.set_val_eq, length], fun d j member => ?_⟩
      have inDj : D d j := by
        rcases member with s | m
        · exact sub _ _ s
        · exact inOld d j m
      rw [alloc.vec.Vec.set_val_eq, castDst]
      by_cases sameD : d = dst
      · subst sameD
        obtain rfl := same _ _ _ inDj dstD
        exact ⟨value, found, List.getElem?_set_self (by rw [length]; exact dstFits)⟩
      · rw [List.getElem?_set_ne (fun h => sameD (UScalar.eq_of_val_eq h).symm)]
        apply held d j
        rcases member with s | m
        · exact .inl s
        · rw [takeNext, List.mem_append, List.mem_singleton] at m
          rcases m with m | m
          · exact .inr m
          · simp only [ssa.SsaInstr.TupleGet.injEq] at m
            exact (sameD m.1).elim

/-- The dropped projections of the rows before a cursor. -/
def DroppedBefore (rows : Blocks) (t : ssa.ValId) (bb : Nat) (d : ssa.ValId) (index : U32) : Prop :=
  ∃ j row, j < bb ∧ rows.val[j]? = some row ∧ ssa.SsaInstr.TupleGet d t index ∈ row.instrs.val

/-- **The projection pass forwards every dropped destination** to its
element, when the destinations fit the table and each has one index. -/
theorem projection_forwarded {source out : Blocks}
    (run : opt.sroa.rewrite_calls_loop1_loop1 t elements source initial 0#usize = ok (out, final))
    (same : ∀ d i i', Dropped source t d i → Dropped source t d i' → i = i')
    (fits : ∀ d i, Dropped source t d i → d.val < initial.val.length) :
    final.val.length = initial.val.length ∧ Forwarded (Dropped source t) elements final := by
  obtain ⟨_, length, held⟩ := projection_rows_with
    (fun table bb => table.val.length = initial.val.length ∧ Forwarded (DroppedBefore source t bb) elements table)
    run ⟨rfl, fun d i ⟨_, _, lt, _⟩ => absurd lt (Nat.not_lt_zero _)⟩
    (fun bb row table table' emitted kept ⟨length, held⟩ at_ scan => by
      obtain ⟨length', held'⟩ := scan.forwarded (D := Dropped source t)
        (fun d index member => ⟨row, List.mem_of_getElem? at_, member⟩) same
        (fun d i dropped => length ▸ fits d i dropped)
        (fun d i ⟨j, row', _, at', member⟩ => ⟨row', List.mem_of_getElem? at', member⟩) held
      refine ⟨length'.trans length, fun d i ⟨j, row', lt, at', member⟩ => held' d i ?_⟩
      by_cases earlier : j < bb
      · exact .inl ⟨j, row', earlier, at', member⟩
      · obtain rfl : j = bb := by omega
        rw [at_] at at'
        cases Option.some.inj at'
        right
        rw [List.take_of_length_le (by simp)]
        exact member)
  refine ⟨length, fun d i ⟨row, member, get⟩ => held d i ?_⟩
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  exact ⟨j, row, (List.getElem?_eq_some_iff.mp atJ).1, atJ, get⟩

theorem identity_subst_length {count : Usize} {table : Values}
    (created : opt.rewrite.identity_subst count = ok table) : table.val.length = count.val := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine Extracted.loop_partial _
    (fun (values, index) => values.val.length = index.val ∧ index.val ≤ count.val)
    (fun values => values.val.length = count.val)
    ?_ _ ⟨rfl, Nat.zero_le _⟩ _ created
  rintro ⟨values, index⟩ ⟨length, inside⟩
  constructor
  · intro result finished
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i past
      cases ControlFlow.done.inj (Result.ok_injective finished)
      change ¬ index.val < count.val at past
      omega
  · rintro ⟨next, later⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    · rename_i continues
      simp only [bind_eq_ok] at step
      obtain ⟨pushed, appended, advanced, counted, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      change pushed.val.length = advanced.val ∧ advanced.val ≤ count.val
      rw [push_ok _ _ _ appended, List.length_append, List.length_singleton, length, add1_ok _ _ counted]
      exact ⟨rfl, Nat.succ_le_of_lt continues⟩
    · simp at step

theorem identity_entries {count : Usize} {table : Values} (created : opt.rewrite.identity_subst count = ok table)
    (rows : Blocks) (t : ssa.ValId) (elements : Values) : Entries rows t elements table := by
  intro v w entry
  left
  apply UScalar.eq_of_val_eq
  rw [identity_subst_entries created v.val w entry]
  exact Nat.mod_eq_of_lt (by scalar_tac)

end Table

/-- Every value a function defines is below its value count. -/
def DefsBelow (g : ssa.SsaFunction) : Prop :=
  ∀ blk ∈ g.blocks.val, ∀ v ∈ verifierBlockDefinitions blk, v.val < g.val_types.val.length

theorem DefsBelow.get {g : ssa.SsaFunction} (below : DefsBelow g) {t d : ssa.ValId} {i : U32}
    (dropped : Dropped g.blocks t d i) : d.val < g.val_types.val.length := by
  obtain ⟨row, member, get⟩ := dropped
  exact below row member d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, get, by simp [verifierDestinations]⟩))

/-- In a function with unique definitions, a destination has one projection. -/
theorem Dropped.unique {g : ssa.SsaFunction} (unique : SinkLayout.UniqueDefs g) {t d : ssa.ValId} {i i' : U32}
    (first : Dropped g.blocks t d i) (second : Dropped g.blocks t d i') : i = i' := by
  have site {i : U32} (dropped : Dropped g.blocks t d i) :
      ∃ b k blk, g.blocks.val[b]? = some blk ∧ blk.instrs.val[k]? = some (.TupleGet d t i) ∧
        SinkLayout.Defines g d b (some k) := by
    obtain ⟨row, member, get⟩ := dropped
    obtain ⟨b, atB⟩ := List.getElem?_of_mem member
    obtain ⟨k, atK⟩ := List.getElem?_of_mem get
    exact ⟨b, k, row, atB, atK, row, _, atB, atK, by simp [verifierDestinations]⟩
  obtain ⟨b, k, blk, atB, get, defines⟩ := site first
  obtain ⟨b', k', blk', atB', get', defines'⟩ := site second
  obtain ⟨rfl, sameK⟩ := SinkLayout.Defines.unique unique defines defines'
  cases sameK
  rw [atB] at atB'
  cases Option.some.inj atB'
  have := get.symm.trans get'
  simp only [Option.some.injEq, ssa.SsaInstr.TupleGet.injEq] at this
  exact this.2.2

end BeamcProofs.Opt.Extracted.Sroa
