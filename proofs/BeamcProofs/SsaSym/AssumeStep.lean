import BeamcProofs.SsaSym.SrcWalk

/-!
# ASSUME-STEP (B3): the walk's env relation across the joined step

R3's `assume_step` (`certcheck_mach.rs`, RULES "ASSUME-STEP") joins the two arms of a src `Branch`
on `c1` at the false edge's block `F`: `c1` false goes to `F` directly; `c1` true runs `T` (markers and
pure one-def rows) and takes `c2`'s false edge to `F` with the same argument symbols. After the check
T's defs are unbound (`NONE`) and not readable, so the walk claims nothing about them.

This file holds the pieces of the two-step lemma that do not depend on the extraction of
`assume_step`: forgetting bindings only weakens `EnvDenote`.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open Spec FullMachine FullSsa

/-- **Forget**: a walk state that keeps a subset of the bound entries (every entry it still binds is
bound to the same node before) and makes readable only values that were unbound and readable before
satisfies `EnvDenote` wherever the old one did. ASSUME-STEP's `NONE` + `readable[u] = false` on T's
defs is such a state. -/
theorem envDenote_forget {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos)
    (keep : ∀ (v : ssa.ValId) (i : Nat), (envOf ps')[v.val]? = some i → i ≠ NONE →
      (envOf ps)[v.val]? = some i)
    (rd : ∀ (v : ssa.ValId), (envOf ps')[v.val]? = some NONE → ps'.readable.val[v.val]? = some true →
      (envOf ps)[v.val]? = some NONE ∧ ps.readable.val[v.val]? = some true) :
    EnvDenote ar E f entry ps' regs pos := by
  obtain ⟨e1, e2, e3, e4⟩ := env
  refine ⟨fun v i hv ni => e1 v i (keep v i hv ni) ni, fun v hv r => ?_, e3,
    fun v i hv ni => e4 v i (keep v i hv ni) ni⟩
  obtain ⟨h1, h2⟩ := rd v hv r
  exact e2 v h1 h2

end BeamcProofs.SsaSym.Ext

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Opt.Extracted.CoreToFullSsa

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

theorem readable_index_mut {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u : Usize} {x : Bool}
    {back : Bool → alloc.vec.Vec Bool} (b : Bool)
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) ps.readable u = ok (x, back)) :
    (back b).val = ps.readable.val.set u.val b := by
  rw [alloc.vec.Vec.index_mut_slice_index] at hm
  unfold alloc.vec.Vec.index_mut_usize at hm
  obtain ⟨y, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
  simp [alloc.vec.Vec.set_val_eq]

/-- **`assume_row`** accepted a row: it is `src_row`'s operand interning and `instr_sym`, then either
a marker (nothing changes) or a pure one-def row whose symbol is bound into `env` and whose value
is made not readable (the old entry saved). -/
theorem assume_row_ok {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    ∃ uses args ar1 s3,
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧
      ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.edge_into_handler f ins = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar') ∧
      ar'.overflow = false ∧
      ((s3.kind = .Marker ∧ ps' = ps ∧ saved' = saved) ∨
       (s3.kind = .Pure ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
          vi.val < ps.env.val.length ∧ vi.val < ps.readable.val.length ∧
          ∃ e r, ps' = { ps with env := e, readable := r } ∧
          envOf ps' = (envOf ps).set vi.val i1.val ∧
          r.val = ps.readable.val.set vi.val false ∧
          ∃ (u : Usize) (old : U32), u.val = vi.val ∧ saved'.val = saved.val ++ [(u, old)])) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_row at h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  cases ov1 : ar1.overflow
  case true => have e := Result.ok_injective (iteB_t ov1 h); simp at e
  replace h := iteB_f ov1 h
  bindv h as b with hb
  cases b
  case true => have e := Result.ok_injective (iteB_t rfl h); simp at e
  replace h := iteB_f rfl h
  bindv h as b1 with he
  cases b1
  case true => have e := Result.ok_injective (iteB_t rfl h); simp at e
  replace h := iteB_f rfl h
  bindv h as ⟨s3, ar2⟩ with hq
  cases ov2 : ar2.overflow
  case true => have e := Result.ok_injective (iteB_t ov2 h); simp at e
  replace h := iteB_f ov2 h
  refine ⟨uses, args, ar1, s3, hu, hs, ov1, hb, he, ?_⟩
  cases hk : s3.kind <;> rw [hk] at h
  case Marker =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    exact ⟨hq, ov2, .inl ⟨rfl, rfl, rfl⟩⟩
  case Pure =>
    cases c1 : (alloc.vec.Vec.len s3.defs != 1#usize)
    case true => have e := Result.ok_injective (iteB_t c1 h); simp at e
    replace h := iteB_f c1 h
    bindv h as ⟨vi, i1⟩ with hx
    by_cases c2 : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (iteP_t c2 h); simp at e
    replace h := iteP_f c2 h
    bindv h as u with hu2
    by_cases c3 : u >= alloc.vec.Vec.len ps.env
    · have e := Result.ok_injective (iteP_t c3 h); simp at e
    replace h := iteP_f c3 h
    by_cases c4 : u >= alloc.vec.Vec.len ps.readable
    · have e := Result.ok_injective (iteP_t c4 h); simp at e
    replace h := iteP_f c4 h
    bindv h as i4 with hi4
    bindv h as saved1 with hsv
    bindv h as ⟨x1, back⟩ with hm1
    bindv h as ⟨x2, back1⟩ with hm2
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    have uv := cast_usize_val hu2
    obtain ⟨y, hy⟩ := len_one (v := s3.defs) (by rw [c1]; decide)
    obtain ⟨lt0, ex0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    have h0 : s3.defs.val[(0#usize).val]? = some (vi, i1) := by
      rw [List.getElem?_eq_getElem lt0, ← ex0]
    have hdefs : s3.defs.val = [(vi, i1)] := by
      rw [hy] at h0 ⊢; simp at h0; rw [h0]
    refine ⟨hq, ov2, .inr ⟨rfl, vi, i1, hdefs, ?_, ?_, ?_, back i1, back1 false, rfl,
      envOf_index_mut i1 hu2 hm1, by rw [readable_index_mut false hm2, uv], u, i4, uv, ?_⟩⟩
    · intro e; apply c2; apply UScalar.eq_of_val_eq; rw [e, none_val]
    · have : ¬ (alloc.vec.Vec.len ps.env ≤ u) := c3
      simp [alloc.vec.Vec.len] at this; omega
    · have : ¬ (alloc.vec.Vec.len ps.readable ≤ u) := c4
      simp [alloc.vec.Vec.len] at this; omega
    · exact BeamcProofs.Ssa.push_ok _ _ _ hsv
  all_goals (have e := Result.ok_injective h; simp at e)


theorem index_mut_set {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v u = ok (x, back)) (y : α) :
    u.val < v.val.length ∧ (back y).val = v.val.set u.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at hm
  unfold alloc.vec.Vec.index_mut_usize at hm
  obtain ⟨z, hz, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
  refine ⟨?_, by simp [alloc.vec.Vec.set_val_eq]⟩
  obtain ⟨lt, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ (by
    rw [alloc.vec.Vec.index_slice_index]; exact hz)
  exact lt

/-- `q` keeps `p`'s entry or unbinds it at a saved index. -/
def Unbinds (saved : List (Usize × U32)) (p q : List U32) : Prop :=
  q.length = p.length ∧
  (∀ v : Nat, q[v]? = p[v]? ∨ (q[v]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ ∃ x ∈ saved, x.1.val = v))

/-- `assume_cond`'s second loop unbinds every saved index and nothing else. -/
theorem assume_cond_loop1_ok {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {saved : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop1 ps saved 0#usize = ok ps') :
    ∃ e, ps' = { ps with env := e } ∧ Unbinds saved.val ps.env.val e.val ∧
      ∀ x ∈ saved.val, e.val[x.1.val]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) => q.2.val ≤ saved.val.length ∧
      ∃ e, q.1 = { ps with env := e } ∧ Unbinds saved.val ps.env.val e.val ∧
      ∀ x ∈ saved.val.take q.2.val, e.val[x.1.val]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (fun (r : BeamcCore.CertCheck.certcheck_mach.path_check.P) => ∃ e, r = { ps with env := e } ∧
      Unbinds saved.val ps.env.val e.val ∧
      ∀ x ∈ saved.val, e.val[x.1.val]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE)
    ?_ ?_ _ _ ⟨by simp, ps.env, rfl, ⟨rfl, fun v => .inl rfl⟩, by simp⟩ h
  · rintro ⟨q, j⟩ ⟨q', j'⟩ ⟨hj, e, rfl, ⟨el, he⟩, hn⟩ hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop1.body at hb
    dsimp only at hb
    split at hb
    case isFalse => simp at hb
    rename_i hlt
    obtain ⟨⟨i1, o⟩, hx, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨y, back⟩, hm, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨j1, hj1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    have e' := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨lt0, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    obtain ⟨ilt, hset⟩ := index_mut_set hm BeamcCore.CertCheck.ssa_sym.sym.NONE
    have jv : j1.val = j.val + 1 := by
      have := UScalar.add_equiv j 1#usize
      rw [hj1] at this; simp at this; simpa using this.2.1
    have hjl : j.val < saved.val.length := by simpa [alloc.vec.Vec.len] using hlt
    refine ⟨show j1.val ≤ _ by omega, back BeamcCore.CertCheck.ssa_sym.sym.NONE, rfl, ⟨by simp [hset, el], fun v => ?_⟩, ?_⟩
    · rw [hset]
      by_cases hv : v = i1.val
      · subst hv
        exact .inr ⟨by simp [List.getElem?_set_self ilt], (i1, o), by
          have : saved.val[j.val] = (i1, o) := by rw [← ex]
          rw [← this]; exact List.getElem_mem _, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm hv)]; exact he v
    · intro x hxm
      rw [hset]
      rw [jv, List.take_add_one] at hxm
      rcases List.mem_append.mp hxm with hm' | hm'
      · by_cases hv : x.1.val = i1.val
        · rw [hv, List.getElem?_set_self ilt]
        · rw [List.getElem?_set_ne (Ne.symm hv)]; exact hn x hm'
      · have : saved.val[j.val]? = some (i1, o) := by rw [List.getElem?_eq_getElem lt0, ← ex]
        rw [this] at hm'
        simp only [Option.toList_some, List.mem_singleton] at hm'
        subst hm'
        simp [List.getElem?_set_self ilt]
  · rintro ⟨q, j⟩ r ⟨hj, e, rfl, hu, hn⟩ hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop1.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨⟨i1, o⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
      obtain ⟨⟨y, back⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
      obtain ⟨j1, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
      simp at hb
    rename_i hge
    have e' := Result.ok_injective hb
    simp only [ControlFlow.done.injEq] at e'
    subst e'
    have hjl : saved.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hge
    refine ⟨e, rfl, hu, fun x hx => hn x ?_⟩
    rw [List.take_of_length_le (by omega)]; exact hx


/-- T's rows `0 … k-1`, each accepted by `assume_row` (the walk state threaded through). -/
inductive AssumeRows (f : ssa.SsaFunction) (blk : ssa.SsaBlock) (ar0 : ssa_sym.sym.Arena)
    (ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P) :
    Nat → ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop
  | nil : AssumeRows f blk ar0 ps0 0 ar0 ps0
  | snoc {k : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {saved saved' : alloc.vec.Vec (Usize × U32)} {ins : ssa.SsaInstr}
      (kk : Usize) (hkk : kk.val = k)
      (prev : AssumeRows f blk ar0 ps0 k ar ps) (hk : blk.instrs.val[k]? = some ins)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.assume_row ar f ps ins saved = ok (true, ar', ps', saved')) :
      AssumeRows f blk ar0 ps0 (k + 1) ar' ps'

/-- What T's rows did to the walk state: only `env` / `readable` change; a value is either as at the
start or made not readable, and every saved index is not readable. -/
def SavedInv (ps0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (saved : List (Usize × U32)) : Prop :=
  ps = { ps0 with env := ps.env, readable := ps.readable } ∧
  (envOf ps).length = (envOf ps0).length ∧ ps.readable.val.length = ps0.readable.val.length ∧
  (∀ v : Nat, ((envOf ps)[v]? = (envOf ps0)[v]? ∧ ps.readable.val[v]? = ps0.readable.val[v]?) ∨
    (ps.readable.val[v]? = some false ∧ ∃ x ∈ saved, x.1.val = v)) ∧
  ∀ x ∈ saved, ps.readable.val[x.1.val]? = some false

theorem SavedInv.row {ps0 ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ar ar' : ssa_sym.sym.Arena}
    {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (inv : SavedInv ps0 ps saved.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.assume_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    SavedInv ps0 ps' saved'.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd⟩ := assume_row_ok row
  rcases hd with keep | pure
  · obtain ⟨-, rfl, rfl⟩ := keep
    exact inv
  obtain ⟨-, vi, i1, -, -, lenv, lenr, e, r, rfl, henv, hr, u, old, uv, hs⟩ := pure
  obtain ⟨eq0, le, lr, each, sv⟩ := inv
  refine ⟨?_, ?_, ?_, fun v => ?_, fun x hx => ?_⟩
  · conv_lhs => rw [eq0]
  · rw [henv, List.length_set, le]
  · simp [hr, lr]
  · by_cases hv : v = vi.val
    · subst hv
      exact .inr ⟨by simp [hr, List.getElem?_set_self lenr], (u, old), by simp [hs], uv⟩
    · rcases each v with ⟨h1, h2⟩ | ⟨h1, x, hx, hxv⟩
      · left; constructor
        · rw [henv, List.getElem?_set_ne (Ne.symm hv)]; exact h1
        · simp only [hr, List.getElem?_set_ne (Ne.symm hv)]; exact h2
      · right; refine ⟨by simp only [hr, List.getElem?_set_ne (Ne.symm hv)]; exact h1, x, by simp [hs, hx], hxv⟩
  · rw [hs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hv : x.1.val = vi.val
      · rw [hv, hr, List.getElem?_set_self lenr]
      · rw [hr, List.getElem?_set_ne (Ne.symm hv)]; exact sv x hx
    · simp at hx; subst hx; rw [uv, hr, List.getElem?_set_self lenr]


theorem savedInv_refl (ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P) : SavedInv ps0 ps0 [] :=
  ⟨rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩, fun _ h => by simp at h⟩

/-- `assume_cond`'s first loop, run to the end with every row accepted: T's rows as `AssumeRows`. -/
theorem assume_cond_loop0_ok {f : ssa.SsaFunction} {t : Usize} {sb : ssa.SsaBlock}
    {ar0 ar : ssa_sym.sym.Arena} {ps0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {saved : alloc.vec.Vec (Usize × U32)}
    (hsb : f.blocks.val[t.val]? = some sb)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop0 ar0 f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.blocks f.val_types ps0 t (alloc.vec.Vec.new _) true 0#usize =
      ok (ar, ps, saved, true)) :
    AssumeRows f sb ar0 ps0 sb.instrs.val.length ar ps ∧ SavedInv ps0 ps saved.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P ×
        alloc.vec.Vec (Usize × U32) × Bool × Usize) => q.2.2.2.1 = true →
      q.2.2.2.2.val ≤ sb.instrs.val.length ∧ AssumeRows f sb ar0 ps0 q.2.2.2.2.val q.1 q.2.1 ∧
        SavedInv ps0 q.2.1 q.2.2.1.val)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P ×
        alloc.vec.Vec (Usize × U32) × Bool) => r.2.2.2 = true →
      AssumeRows f sb ar0 ps0 sb.instrs.val.length r.1 r.2.1 ∧ SavedInv ps0 r.2.1 r.2.2.1.val)
    ?_ ?_ _ _ (fun _ => ⟨by simp, .nil, by simpa using savedInv_refl ps0⟩) h rfl
  · rintro ⟨a, q, sv, o, j⟩ ⟨a', q', sv', o', j'⟩ inv hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop0.body at hb
    dsimp only at hb inv ⊢
    obtain ⟨sb', hsb', hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
    have esb : f.blocks.val[t.val] = sb := by
      rw [List.getElem?_eq_getElem lt] at hsb; exact Option.some.inj hsb
    split at hb
    case isFalse => simp at hb
    rename_i hk
    split at hb
    case isFalse => simp at hb
    rename_i ho
    obtain ⟨si, hsi, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨o2, a1, q1, sv1⟩, hrow, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨j1, hj1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    have e' := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e'
    intro ho2
    subst ho2
    obtain ⟨jle, rows, sinv⟩ := inv ho
    have jv : j1.val = j.val + 1 := by
      have := UScalar.add_equiv j 1#usize
      rw [hj1] at this; simp at this; simpa using this.2.1
    obtain ⟨lti, exi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsi
    have hjl : j.val < sb.instrs.val.length := by rw [← esb]; simpa [alloc.vec.Vec.len] using hk
    have hins : sb.instrs.val[j.val]? = some si := by
      rw [← esb, List.getElem?_eq_getElem lti, exi]
    refine ⟨by rw [jv]; omega, ?_, sinv.row hrow⟩
    rw [jv]
    exact .snoc j rfl rows hins hrow
  · rintro ⟨a, q, sv, o, j⟩ r inv hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond_loop0.body at hb
    dsimp only at hb inv ⊢
    obtain ⟨sb', hsb', hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
    have esb : f.blocks.val[t.val] = sb := by
      rw [List.getElem?_eq_getElem lt] at hsb; exact Option.some.inj hsb
    split at hb
    · rename_i hk
      split at hb
      · obtain ⟨si, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨o2, a1, q1, sv1⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨j1, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        simp at hb
      · have e' := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e'
        subst e'
        intro ho; simp_all
    · rename_i hk
      have e' := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      intro ho
      obtain ⟨jle, rows, sinv⟩ := inv ho
      have : sb.instrs.val.length ≤ j.val := by rw [← esb]; simpa [alloc.vec.Vec.len] using hk
      have jeq : j.val = sb.instrs.val.length := by omega
      exact ⟨jeq ▸ rows, sinv⟩


theorem same_syms_ok {a b : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.same_syms a b = ok true) : a.val = b.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hl
  have hlen : a.val.length = b.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl
    have := congrArg (·.val) hl
    simpa [Slice.len] using this
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Usize) => q.1 = true → q.2.val ≤ a.val.length ∧
      ∀ j (hj : j < q.2.val), a.val[j]? = b.val[j]?)
    (fun (r : Bool) => r = true → ∀ j, j < a.val.length → a.val[j]? = b.val[j]?)
    ?_ ?_ _ _ (fun _ => ⟨by simp, fun j hj => by simp at hj⟩) h rfl
  · exact List.ext_getElem? (fun j => by
      by_cases hj : j < a.val.length
      · exact post j hj
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
  · rintro ⟨eq, i⟩ ⟨eq', i'⟩ inv hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    case isFalse => simp at hb
    rename_i hi
    split at hb
    case isFalse => simp at hb
    rename_i he
    obtain ⟨x, hx, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨y, hy, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨i4, hi4, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    have e' := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    intro hxy
    have hxy' : x = y := by simpa using hxy
    obtain ⟨ile, prev⟩ := inv he
    have iv : i4.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [hi4] at this; simp at this; simpa using this.2.1
    have hil : i.val < a.val.length := by simpa [Slice.len] using hi
    have ex : a.val[i.val]? = some x := by
      have := (Slice.index_usize_spec a i (by simpa [Slice.length] using hil))
      rw [hx] at this; simp at this; rw [this]; exact List.getElem?_eq_getElem _
    have ey : b.val[i.val]? = some y := by
      have := (Slice.index_usize_spec b i (by simp [Slice.length]; omega))
      rw [hy] at this; simp at this; rw [this]; exact List.getElem?_eq_getElem _
    refine ⟨by rw [iv]; omega, fun j hj => ?_⟩
    rw [iv] at hj
    by_cases hji : j = i.val
    · subst hji; rw [ex, ey, hxy']
    · exact prev j (by omega)
  · rintro ⟨eq, i⟩ r inv hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨x, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨y, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨i4, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        simp at hb
      · have e' := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e'
        subst e'; intro h'; simp_all
    · rename_i hi
      have e' := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      intro h' j hj
      obtain ⟨ile, prev⟩ := inv h'
      have : a.val.length ≤ i.val := by simpa [Slice.len] using hi
      exact prev j (by omega)


theorem branch_join_ok {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {fe : ssa.BlockId × alloc.vec.Vec U32} {c2 : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.branch_join ts fe = ok c2)
    (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ edges2 e2, ts = .Goto c2 edges2 ∧ edges2.val.length = 2 ∧ edges2.val[1]? = some e2 ∧
      e2.1 = fe.1 ∧ e2.2.val = fe.2.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.branch_join at h
  cases ts with
  | Goto cond edges =>
    try dsimp only at h
    split at h
    case isFalse => exact absurd (Result.ok_injective h).symm hc
    rename_i hcn
    split at h
    case isFalse => exact absurd (Result.ok_injective h).symm hc
    rename_i hl
    obtain ⟨⟨bi, v⟩, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bi1, v1⟩ := fe
    try dsimp only at h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b
    case false => exact absurd (Result.ok_injective (iteB_f rfl h)).symm hc
    replace h := iteB_t rfl h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b1
    case false => exact absurd (Result.ok_injective (iteB_f rfl h)).symm hc
    replace h := iteB_t rfl h
    cases Result.ok_injective h
    obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    have hlen : edges.val.length = 2 := by
      have := congrArg (·.val) hl
      simpa [alloc.vec.Vec.len] using this
    refine ⟨edges, (bi, v), rfl, hlen, ?_, ?_, by
      have := same_syms_ok hb1; simpa only [BeamcProofs.Ssa.deref_val] using this⟩
    · have h1 : edges.val[(1#usize).val]? = some (bi, v) := by rw [List.getElem?_eq_getElem lt, ← ex]
      simpa using h1
    · unfold BeamcCore.CertCheck.ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq at hb
      have := Result.ok_injective hb
      simpa using this
  | _ => exact absurd (Result.ok_injective h).symm hc


theorem slice_index_ok {α : Type} {sl : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize sl i = ok x) : sl.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

theorem vec_is_empty_ok {α : Type} {v : alloc.vec.Vec α}
    (h : alloc.vec.Vec.is_empty v = ok true) : v.val = [] := by
  unfold alloc.vec.Vec.is_empty at h
  have := Result.ok_injective h
  simpa [alloc.vec.Vec.len] using this

/-- **`assume_cond`** found the joined block: `edges[0]` goes, with no arguments, to a block T without
parameters ending in a Branch; T's rows were all accepted (`AssumeRows`); T's Branch on `c2`
has its false edge to `edges[1]`'s block with the same argument symbols; the returned walk state
unbinds T's defs (made not readable by the rows). -/
theorem assume_cond_ok {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {c2 : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond ar f ps edges = ok (c2, ar', ps'))
    (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ (bi : ssa.BlockId) (v : alloc.vec.Vec U32) (sb : ssa.SsaBlock) (ar1 : ssa_sym.sym.Arena)
      (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (saved : alloc.vec.Vec (Usize × U32))
      (uses : alloc.vec.Vec ssa.ValId) (ops : alloc.vec.Vec U32)
      (edges2 : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)) (e2 e1 : ssa.BlockId × alloc.vec.Vec U32),
      edges.val[0]? = some (bi, v) ∧ v.val = [] ∧ f.blocks.val[bi.val]? = some sb ∧ sb.params.val = [] ∧
      AssumeRows f sb ar ps sb.instrs.val.length ar1 ps1 ∧ SavedInv ps ps1 saved.val ∧
      ar1.overflow = false ∧
      BeamcCore.CertCheck.ssa.verify.term_uses sb.term (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar1 f ps1 uses.deref = ok (ops, ar') ∧
      ar'.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym sb.term ops.deref =
        ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto c2 edges2) ∧
      edges2.val.length = 2 ∧ edges2.val[1]? = some e2 ∧ edges.val[1]? = some e1 ∧
      e2.1 = e1.1 ∧ e2.2.val = e1.2.val ∧
      ∃ e, ps' = { ps1 with env := e } ∧ Unbinds saved.val ps1.env.val e.val ∧
        ∀ x ∈ saved.val, e.val[x.1.val]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond at h
  have nope : ∀ {a : ssa_sym.sym.Arena} {q : BeamcCore.CertCheck.certcheck_mach.path_check.P},
      (ok (BeamcCore.CertCheck.ssa_sym.sym.NONE, a, q) : Result _) = ok (c2, ar', ps') → False :=
    fun e => hc (congrArg Prod.fst (Result.ok_injective e)).symm
  obtain ⟨⟨bi, v⟩, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases c1 : t >= alloc.vec.Vec.len f.blocks
  · exact (nope (iteP_t c1 h)).elim
  replace h := iteP_f c1 h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b
  case false => exact (nope (iteB_f rfl h)).elim
  replace h := iteB_t rfl h
  obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1
  case false => exact (nope (iteB_f rfl h)).elim
  replace h := iteB_t rfl h
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b2
  case false => exact (nope (iteB_f rfl h)).elim
  replace h := iteB_t rfl h
  obtain ⟨⟨ar1, ps1, saved, ok1⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, c2'⟩, hc2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ps2, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  cases ok1
  case false =>
    have := Result.ok_injective (iteB_f rfl hc2)
    simp only [Prod.mk.injEq] at this
    exact (hc this.2.symm).elim
  replace hc2 := iteB_t rfl hc2
  -- the block
  have tv := cast_usize_val ht
  obtain ⟨tlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have hsbv : f.blocks.val[bi.val]? = some f.blocks.val[t.val] := by
    rw [← tv]; exact List.getElem?_eq_getElem tlt
  obtain ⟨rows, sinv⟩ := assume_cond_loop0_ok (List.getElem?_eq_getElem tlt) hl0
  obtain ⟨⟨v1, v2, i1, b3, i2⟩, hif, hc2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc2
  have e2 := Result.ok_injective hc2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  cases ov1 : ar1.overflow
  case true =>
    rw [ov1] at hif
    have := Result.ok_injective (iteB_t rfl hif)
    simp only [Prod.mk.injEq] at this
    exact (hc this.2.2.2.2.symm).elim
  rw [ov1] at hif
  replace hif := iteB_f rfl hif
  obtain ⟨sb1, hsb1, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
  obtain ⟨tlt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
  obtain ⟨uses, hu, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
  obtain ⟨⟨ops, ar3⟩, hs, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
  obtain ⟨i3, hi3, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
  have e3 := Result.ok_injective hif
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e3
  cases ov3 : ar3.overflow
  case true => rw [ov3] at hi3; exact (hc (Result.ok_injective (iteB_t rfl hi3)).symm).elim
  rw [ov3] at hi3
  replace hi3 := iteB_f rfl hi3
  obtain ⟨b4, hb4, hi3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi3
  cases b4
  case true => exact (hc (Result.ok_injective (iteB_t rfl hi3)).symm).elim
  replace hi3 := iteB_f rfl hi3
  obtain ⟨ts, hts, hi3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi3
  obtain ⟨p1, hp1, hi3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi3
  obtain ⟨edges2, e2', hts', hl2, he2, hbi, hv2⟩ := branch_join_ok hi3 hc
  subst hts'
  obtain ⟨e, rfl, hun, hnone⟩ := assume_cond_loop1_ok hl1
  have hx0 := slice_index_ok hx
  have hp1' := slice_index_ok hp1
  refine ⟨bi, v, f.blocks.val[t.val], ar1, ps1, saved, uses, ops, edges2, e2', p1, hx0,
    vec_is_empty_ok hb, hsbv, vec_is_empty_ok hb1, rows, sinv, ov1, hu, (by rw [← ov3]; exact hs), rfl, hb4, hts, hl2, he2,
    hp1', hbi, hv2, e, rfl, hun, hnone⟩


variable {World : Type}

theorem ResSteps.snoc {runtime : Runtime World} {code : Program} {s0 s1 s2 : State World} {t1 e : Trace}
    (h : ResSteps runtime code s0 t1 s1)
    (st : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s1 = .next e s2) :
    ResSteps runtime code s0 (t1 ++ e) s2 := by
  induction h with
  | refl s => simpa using ResSteps.step st (.refl s2)
  | step h1 _ ih => rw [List.append_assoc]; exact .step h1 (ih st)

theorem ResSteps.trans {runtime : Runtime World} {code : Program} {s0 s1 s2 : State World} {t1 t2 : Trace}
    (h : ResSteps runtime code s0 t1 s1) (h2 : ResSteps runtime code s1 t2 s2) :
    ResSteps runtime code s0 (t1 ++ t2) s2 := by
  induction h with
  | refl s => simpa using h2
  | step h1 _ ih => rw [List.append_assoc]; exact .step h1 (ih h2)

theorem safeFrom_steps {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (h : ResSteps runtime code s tr s') : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s' := by
  induction h with
  | refl => exact safe
  | step h1 _ ih => exact ih (safeFrom_next safe h1)

/-- An accepted `assume_row` only extends the arena. -/
theorem assume_row_prefix {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (bound : (absArena ar').length < NONE) : absArena ar <+: absArena ar' ∧ ar'.overflow = false := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, he, hq, nov2, -⟩ := assume_row_ok h
  have pre12 := (instr_sym_realizes hq nov2 bound).1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt pre12.length_le bound
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
  have pre01 := syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
  exact ⟨pre01.trans pre12, nov2⟩

theorem assumeRows_prefix {f : ssa.SsaFunction} {sb : ssa.SsaBlock} {ar0 : ssa_sym.sym.Arena}
    {ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P} :
    ∀ {k ar ps}, AssumeRows f sb ar0 ps0 k ar ps → (absArena ar).length < NONE → absArena ar0 <+: absArena ar := by
  intro k ar ps h
  induction h with
  | nil => intro _; exact List.prefix_refl _
  | snoc kk hkk prev hk row ih =>
    intro bound
    have p := (assume_row_prefix row bound).1
    exact (ih (Nat.lt_of_le_of_lt p.length_le bound)).trans p

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **T's rows run in the source** (the `c1`-true arm of ASSUME-STEP): from T's entry, the rows
`assume_cond` accepted step the source to the end of T's rows, keeping `EnvDenote` for the walk state
the rows left (T's defs bound, not readable). -/
theorem assume_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {t : Usize} {sb : ssa.SsaBlock} {ar0 : ssa_sym.sym.Arena}
    {ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {E : Env} {s0 : State World}
    (rowsT : RowsAt names code m f base entry link t.val) (hsb : f.blocks.val[t.val]? = some sb)
    (at0 : s0.currentModule = m ∧ s0.frame.point.pc = blockPc f base t.val + 0)
    (env0 : EnvDenote (absArena ar0) E f entry ps0 s0.frame.regs (t.val, 0))
    (wf0 : (absArena ar0).WF)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[t.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach0 : BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0))
    (safe0 : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s0) (dsafe : DstSafe f) :
    ∀ {k ar ps}, AssumeRows f sb ar0 ps0 k ar ps → (absArena ar).length + 4 < NONE →
      ∃ s' tr, ResSteps runtime code s0 tr s' ∧ eraseInternalEvents tr = [] ∧
        s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val + k ∧
        EnvDenote (absArena ar) E f entry ps s'.frame.regs (t.val, k) ∧ (absArena ar).WF ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, k) := by
  intro k ar ps h
  induction h with
  | nil => intro _; exact ⟨s0, [], .refl s0, rfl, at0.1, at0.2, env0, wf0, reach0⟩
  | @snoc k ar ar' ps ps' saved saved' ins kk hkk prev hk row ih =>
    intro bound
    obtain ⟨p, nov⟩ := assume_row_prefix row (by omega)
    have boundp : (absArena ar).length + 4 < NONE := by have := p.length_le; omega
    obtain ⟨s1, tr1, steps, er1, md1, pc1, env1, wf1, rc1⟩ := ih boundp
    obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, he, hq, nov2, hd⟩ := assume_row_ok row
    subst hkk
    -- the row's effect on a state that keeps `readable`
    obtain ⟨ps'', eff, fg⟩ : ∃ ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P,
        RowEff E s3 ar' ar' ps ps'' ∧ Forgets ps'' ps' := by
      rcases hd with ⟨hk', eps, -⟩ | ⟨hk', vi, i1, hdefs, ne, -, lenr, e, r, rfl, henv, hr, -⟩
      · exact ⟨ps, .inl ⟨hk', rfl, rfl, rfl⟩, Forgets.of_eq (by rw [eps]) (by rw [eps])⟩
      · refine ⟨{ ps with env := e }, .inr (.inl ⟨hk', rfl, vi, i1, hdefs, ne, henv, rfl⟩), ?_⟩
        refine ⟨fun v i hv _ => hv, fun v hv rv => ⟨hv, ?_⟩⟩
        simp only [hr] at rv ⊢
        by_cases hvv : v.val = vi.val
        · rw [hvv, List.getElem?_set_self lenr] at rv; simp at rv
        · rwa [List.getElem?_set_ne (Ne.symm hvv)] at rv
    obtain ⟨s2, tr2, hstep, er2, md2, pc2, env2, wf2, rc2, -⟩ :=
      row_step_core runtime code names rowsT hsb hk hu hs nov1 hn hq nov2 eff ⟨md1, pc1⟩ env1 wf1 nov
        bound literals hnames noCaught uniq pscope rc1 (safeFrom_steps safe0 steps) dsafe
    refine ⟨s2, tr1 ++ tr2, steps.snoc hstep, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, md2, pc2,
      fg.envDenote env2, wf2, rc2⟩

end BeamcProofs.SsaSym.Ext
