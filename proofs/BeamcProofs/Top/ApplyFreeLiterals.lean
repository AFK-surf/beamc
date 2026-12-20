import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals
import BeamcProofs.Spec.ApplyFreeVal

/-!
# The literal pool of a narrow program is `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 4)

`literal_applyFree`: every value the lowering's literal table holds for a program the narrow check
accepts is `ApplyFree` over the program's atom table: the pool holds no export fun naming
`erlang:apply/2,3` (`pool_no_apply_of_narrow`, LIT-POOL-NO-APPLY-FUN), and the literal translation
(`literalNodeSpec`) builds no `.legacy` fun.
-/

namespace BeamcProofs.Top.ApplyFreeLiterals

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcProofs.Spec
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Top.NarrowLiterals

/-- The atom names of a core program, read as `IsApplyName` reads them. -/
def coreNames (core : ssa.SsaProgram) (n : Nat) : String :=
  (alloc.vec.Vec.deref core.atom_table).val.getD n ""

theorem not_apply_of_noApplyFun {core : ssa.SsaProgram} {m f : U32} {a : U32}
    (h : NoApplyFun core (.ExternalFun m f a)) : ¬ IsApplyName (coreNames core) m.val f.val a.val := by
  rintro ⟨hm, hf, ha⟩
  apply h m f a rfl
  unfold coreNames at hm hf
  refine ⟨?_, ?_, ha⟩
  · cases e : (alloc.vec.Vec.deref core.atom_table).val[m.val]? with
    | none => simp [List.getD_eq_getElem?_getD, e] at hm
    | some x => simp [List.getD_eq_getElem?_getD, e] at hm; rw [hm]
  · cases e : (alloc.vec.Vec.deref core.atom_table).val[f.val]? with
    | none => simp [List.getD_eq_getElem?_getD, e] at hf
    | some x => simp [List.getD_eq_getElem?_getD, e] at hf; rw [hf]

theorem mem_canonPairs {p : FullVal × FullVal} :
    ∀ {entries acc : List (FullVal × FullVal)},
      p ∈ entries.foldl (fun acc (k, v) => FullVal.insertKey k v acc) acc → p ∈ entries ∨ p ∈ acc
  | [], acc, h => .inr h
  | (k, v) :: rest, acc, h => by
    rcases mem_canonPairs (entries := rest) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases FullVal.mem_insertKey h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · exact .inr h

variable {names : Nat → String}

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hr rest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨a, ha, r⟩ := forall₂_mem_right rest b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem literalNodeSpec_applyFree (records : List ssa.SsaRecordDef) {pre : Array (Option FullVal)}
    (hpre : ∀ j w, pre[j]?.join = some w → w.ApplyFree names) {node : ssa.LitNode}
    (hnode : ∀ m f a, node = .ExternalFun m f a → ¬ IsApplyName names m.val f.val a.val)
    {v : FullVal} (h : literalNodeSpec records pre node = some v) : v.ApplyFree names := by
  have child : ∀ (id : U32) w, pre[id.val]?.join = some w → w.ApplyFree names :=
    fun id w hw => hpre _ w hw
  cases node with
  | Small n => simp only [literalNodeSpec] at h; cases h; exact .int _
  | BigInt neg bytes => simp only [literalNodeSpec] at h; cases h; exact .int _
  | Atom id => simp only [literalNodeSpec] at h; cases h; exact .atom _
  | Nil => simp only [literalNodeSpec] at h; cases h; exact .nil
  | FloatBits bits => simp only [literalNodeSpec] at h; cases h; exact .floatBits _
  | Tuple ids =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    refine .tuple fun x hx => ?_
    obtain ⟨id, -, hid⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp hvs) x hx
    exact child id x hid
  | Cons hd tl =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact .cons (child hd a ha) (child tl b hb)
  | Binary bytes size =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, -, rfl⟩ := h
    exact .bitstring _
  | Map keys values =>
    simp only [literalNodeSpec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨pairs, hpairs, rfl⟩ := h
      have hp : ∀ q ∈ pairs, q.1.ApplyFree names ∧ q.2.ApplyFree names := by
        intro q hq
        obtain ⟨⟨k, w⟩, -, hkw⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp hpairs) q hq
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] at hkw
        obtain ⟨x, hx, y, hy, rfl⟩ := hkw
        exact ⟨child k x hx, child w y hy⟩
      have hc : ∀ q ∈ FullVal.canonPairs pairs, q.1.ApplyFree names ∧ q.2.ApplyFree names := by
        intro q hq
        unfold FullVal.canonPairs at hq
        rcases mem_canonPairs hq with hq | hq
        · exact hp q hq
        · cases hq
      exact .map (fun q hq => (hc q hq).1) (fun q hq => (hc q hq).2)
  | ExternalFun m f a =>
    simp only [literalNodeSpec] at h
    cases h
    exact .exportedFn (hnode m f a rfl) (fun _ hx => by cases hx)
  | NativeRecord m n _ fnames values =>
    simp only [literalNodeSpec] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨layout, -, h⟩ := h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fields, hfields, rfl⟩ := h
      refine .record fun q hq => ?_
      obtain ⟨⟨fid, w⟩, -, hq'⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp hfields) q hq
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at hq'
      obtain ⟨x, hx, rfl⟩ := hq'
      exact child w x hx

/-- **Every literal of a narrow program is `ApplyFree`.** -/
theorem literal_applyFree {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ i v, (programLink (funIndex := none) core).literal i = some v →
      v.ApplyFree (coreNames core) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro v hv
    cases hnode : core.literals.val[i]? with
    | none =>
      exfalso
      have hk : core.literals.val.length ≤ i := List.getElem?_eq_none_iff.mp hnode
      have : (literalTable core)[i]? = none :=
        Array.getElem?_eq_none (by rw [literalTable_size]; exact hk)
      simp only [programLink, this, Option.join] at hv
      cases hv
    | some node =>
      obtain ⟨pre, size, agree, slot⟩ := programLink_literal_slot hnode
      rw [slot] at hv
      have hk : i < core.literals.val.length := (List.getElem?_eq_some_iff.mp hnode).1
      have hna := pool_no_apply_of_narrow narrow i hk
      refine literalNodeSpec_applyFree core.records.val (fun j w hw => ?_) (fun m f a he => ?_) hv
      · by_cases hj : j < i
        · rw [agree j hj] at hw
          exact ih j hj w hw
        · have : pre[j]? = none := Array.getElem?_eq_none (by omega)
          rw [this] at hw
          cases hw
      · have hn : core.literals.val[i] = node := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hnode)
        rw [hn, he] at hna
        exact not_apply_of_noApplyFun hna

end BeamcProofs.Top.ApplyFreeLiterals
