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
    ∃ (bi : ssa.BlockId) (tu : Usize) (v : alloc.vec.Vec U32) (sb : ssa.SsaBlock) (ar1 : ssa_sym.sym.Arena)
      (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (saved : alloc.vec.Vec (Usize × U32))
      (uses : alloc.vec.Vec ssa.ValId) (ops : alloc.vec.Vec U32)
      (edges2 : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)) (e2 e1 : ssa.BlockId × alloc.vec.Vec U32),
      edges.val[0]? = some (bi, v) ∧ tu.val = bi.val ∧ v.val = [] ∧ f.blocks.val[bi.val]? = some sb ∧ sb.params.val = [] ∧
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
  refine ⟨bi, t, v, f.blocks.val[t.val], ar1, ps1, saved, uses, ops, edges2, e2', p1, hx0, tv,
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


/-- **`assume_step`** accepted: the arm is the false edge of a two-edge `Branch`; `assume_cond`
found `c2`; the decision justifies `c2` false with `(c1, true)` pushed; `decided` is put back. -/
theorem assume_step_ok {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {d : BeamcCore.CertCheck.certfmt.Decision} {c1 arm : U32}
    {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_step ar f px ps d c1 edges arm false w =
      ok (true, ar', ps', w')) :
    arm = 1#u32 ∧ ∃ (c2 : U32) (ar3 : ssa_sym.sym.Arena) (ps3 : BeamcCore.CertCheck.certcheck_mach.path_check.P)
      (v : alloc.vec.Vec (U32 × Bool)),
      BeamcCore.CertCheck.certcheck_mach.path_check.assume_cond ar f ps edges = ok (c2, ar3, ps3) ∧
      c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧
      alloc.vec.Vec.push ps3.decided (c1, true) = ok v ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar3 { ps3 with decided := v } px d c2 false w =
        ok (true, ar', w') ∧
      ∃ v1 : alloc.vec.Vec (U32 × Bool), v1.val = ps3.decided.val ∧ ps' = { ps3 with decided := v1 } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_step at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases ha : arm = 1#u32
  swap
  · rw [if_pos (by simpa using ha)] at h; simp at h
  rw [if_neg (by simp [ha])] at h
  refine ⟨ha, ?_⟩
  split at h
  · simp at h
  obtain ⟨⟨c2, ar3, ps3⟩, hc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hcn : c2 = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · simp [hcn] at h
  change (if c2 = BeamcCore.CertCheck.ssa_sym.sym.NONE then _ else _) = _ at h
  rw [if_neg hcn] at h
  obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok1, ar4, w4⟩, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v1, hv1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  refine ⟨c2, ar3, ps3, v, hc, hcn, hv, hj, v1, ?_, rfl⟩
  have pv := BeamcProofs.Ssa.push_ok _ _ _ hv
  unfold alloc.vec.Vec.resize at hv1
  rw [if_pos (by simp [alloc.vec.Vec.len, alloc.vec.Vec.length, pv])] at hv1
  have := congrArg (·.val) (Result.ok_injective hv1)
  rw [← this]
  simp [pv, alloc.vec.Vec.len, List.resize]

/-! ## The joined step in the source (`src_assume_sound`) -/

local notation "PCP" => BeamcCore.CertCheck.certcheck_mach.path_check.P

/-- The walk's bound entries lie in the arena: the part of `EnvDenote` that needs no source state
(ASSUME-STEP's `c1`-false run checks T's rows the source never runs). -/
def InEnv (ar : ssa_sym.sym.Arena) (ps : PCP) : Prop :=
  ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE → j < (absArena ar).length

theorem src_val_in {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : PCP} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (inA : InEnv ar ps) (ne : i.val ≠ NONE) : i.val < (absArena ar').length := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd none_val ne
  · bindv h as i2 with hi2
    have i2v := cast_usize_val hi2
    bindv h as i3 with hi3
    obtain ⟨lt3, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
    have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
      simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      obtain ⟨lt5, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
      have i4v := cast_usize_val hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have same : (ps.env.val[i4.val]'lt5) = (ps.env.val[i2.val]'lt3) := by
        simp only [i4v, i2v]
      rw [same] at ne ⊢
      exact inA u _ get ne
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · have r := intern_spec (show BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar
          (BeamcCore.Opt.ssa_sym.sym.Node.Val u) = ok (i, ar') from h) nov bound
        exact (List.getElem?_eq_some_iff.mp r.get).1
      · unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
        obtain ⟨-, found⟩ := (const_outer _ _ _ _ _ (cgood_init f u ar) h).2.1 nov bound
        exact (found ne).1

/-- What `syms`'s loop keeps, without source state. -/
def SymsIn (ar0 ar1 : ssa_sym.sym.Arena) (out : List U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧
  (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧ ∀ a ∈ out, a.val ≠ NONE → a.val < (absArena ar1).length)

theorem syms_loop_in {f : ssa.SsaFunction} {ps : PCP} {vs : Slice ssa.ValId} {ar0 : ssa_sym.sym.Arena}
    (inA0 : InEnv ar0 ps) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      i.val = out.val.length → i.val ≤ vs.val.length → SymsIn ar0 ar out.val →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      SymsIn ar0 ar' out'.val ∧ out'.val.length = vs.val.length := by
  intro ar out i out' ar' hi hle0 inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.2.2.val = st.2.1.val.length ∧ st.2.2.val ≤ vs.val.length ∧ SymsIn ar0 st.1 st.2.1.val)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      SymsIn ar0 r.2 r.1.val ∧ r.1.val.length = vs.val.length)
    ?_ ?_ _ _ ⟨hi, hle0, inv⟩ h
  · rintro ⟨ar1, out1, i1⟩ x' ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      have o2 := BeamcProofs.Ssa.push_ok _ _ _ hpush
      have i3v : i3.val = i1.val + 1 := by
        have := UScalar.add_equiv i1 1#usize; rw [hi3] at this; simp at this; omega
      have ltv : i1.val < vs.val.length := by simpa using hlt
      dsimp only
      refine ⟨by simp [i3v, o2, hi1], by omega, fun o => src_val_ov hsv (inv1.1 o), fun nov2 bound2 => ?_⟩
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      have pre12 := src_val_prefix hsv nov2 bound2
      obtain ⟨pre01, olds⟩ := inv1.2 nov1 (Nat.lt_of_le_of_lt pre12.length_le bound2)
      refine ⟨pre01.trans pre12, fun a ha ne => ?_⟩
      rw [o2] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact Nat.lt_of_lt_of_le (olds a ha ne) pre12.length_le
      · simp only [List.mem_singleton] at ha
        subst ha
        exact src_val_in hsv nov2 bound2
          (fun v j hv nj => Nat.lt_of_lt_of_le (inA0 v j hv nj) pre01.length_le) ne
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      refine ⟨inv1, ?_⟩
      have : vs.val.length ≤ i1.val := by simpa using hge
      omega

/-- `syms` without source state: an extension, the symbols in it, one per operand. -/
theorem syms_in {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : PCP}
    {vs : Slice ssa.ValId} {args : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps vs = ok (args, ar1))
    (nov : ar1.overflow = false) (bound : (absArena ar1).length < NONE)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (inA : InEnv ar ps) :
    absArena ar <+: absArena ar1 ∧ (∀ a ∈ args.val, a.val < (absArena ar1).length) ∧
      args.val.length = vs.val.length := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at h
  have init : SymsIn ar ar [] := ⟨id, fun _ _ => ⟨List.prefix_refl _, fun a ha => absurd ha (by simp)⟩⟩
  obtain ⟨inv, hlen⟩ := syms_loop_in inA ar (alloc.vec.Vec.new U32) 0#usize args ar1
    (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [alloc.vec.Vec.new] using init) h
  obtain ⟨pre, get⟩ := inv.2 nov bound
  have nn := has_none_false hn
  exact ⟨pre, fun a ha => get a ha (nn a (by simpa using ha)), hlen⟩

/-- An accepted `assume_row` keeps the walk's entries in the arena and the arena well-formed. -/
theorem assume_row_in {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps ps' : PCP}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.assume_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (bound : (absArena ar').length < NONE) (inA : InEnv ar ps) (wf : (absArena ar).WF) :
    InEnv ar' ps' ∧ (absArena ar').WF := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, -, hq, nov2, hd⟩ := assume_row_ok h
  have rel := instr_sym_realizes hq nov2 bound
  have p12 := rel.1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt p12.length_le bound
  obtain ⟨p01, inS, slen⟩ := syms_in hs nov1 bound1 hn inA
  have wf1 : (absArena ar1).WF := by
    have hs' := hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs'
    exact syms_loop_wf ar wf ar _ _ args ar1 (fun _ _ => wf) hs' nov1 bound1
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hl : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [List.length_map, slen, BeamcProofs.Ssa.deref_val, huses]
  have hin : ∀ a ∈ args.val.map (·.val), a < (absArena ar1).length := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact inS x hx
  have p02 := p01.trans p12
  rcases hd with ⟨hk, rfl, -⟩ | ⟨hk, vi, i1, hdefs, ne, lenv, -, e, r, rfl, henv, -⟩
  · exact ⟨fun v j hv nj => Nat.lt_of_lt_of_le (inA v j hv nj) p02.length_le,
      realized_wf_of rel wf1 hl hin (by simp [absInstrSym, absKind, hk]) (by simp [absInstrSym, absKind, hk])⟩
  · refine ⟨fun v j hv nj => ?_,
      realized_wf_of rel wf1 hl hin (by simp [absInstrSym, absKind, hk]) (by simp [absInstrSym, absKind, hk])⟩
    rw [henv] at hv
    by_cases hvv : v.val = vi.val
    · rw [hvv, List.getElem?_set_self (by simpa [envOf] using lenv)] at hv
      cases hv
      obtain ⟨t, hrc, R⟩ := rel_pure rel hk hdefs
      rcases realized_lt_or_none R ((recipe_ok (f := f) hl hin).1 vi t hrc) with lt | hn'
      · exact lt
      · exact absurd hn' ne
    · rw [List.getElem?_set_ne (Ne.symm hvv)] at hv
      exact Nat.lt_of_lt_of_le (inA v j hv nj) p02.length_le

theorem assumeRows_in {f : ssa.SsaFunction} {sb : ssa.SsaBlock} {ar0 : ssa_sym.sym.Arena} {ps0 : PCP}
    (inA0 : InEnv ar0 ps0) (wf0 : (absArena ar0).WF) :
    ∀ {k ar ps}, AssumeRows f sb ar0 ps0 k ar ps → (absArena ar).length < NONE →
      InEnv ar ps ∧ (absArena ar).WF := by
  intro k ar ps h
  induction h with
  | nil => intro _; exact ⟨inA0, wf0⟩
  | snoc kk hkk prev hk row ih =>
    intro bound
    have p := (assume_row_prefix row bound).1
    obtain ⟨i1, w1⟩ := ih (Nat.lt_of_le_of_lt p.length_le bound)
    exact assume_row_in row bound i1 w1

/-- Unbinding the saved indices after T's rows forgets: against the state after the rows, and against
the state before them. -/
theorem forgets_unbind {ps0 ps1 q : PCP} {saved : List (Usize × U32)} {e : alloc.vec.Vec U32}
    (sinv : SavedInv ps0 ps1 saved) (un : Unbinds saved ps1.env.val e.val)
    (hn : ∀ x ∈ saved, e.val[x.1.val]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (qe : q.env = e) (qr : q.readable = ps1.readable) :
    Forgets ps1 q ∧ Forgets ps0 q := by
  have ev : ∀ (p : PCP) (v : Nat), (envOf p)[v]? = (p.env.val[v]?).map (·.val) := by
    intro p v; simp [envOf]
  have F1 : Forgets ps1 q := by
    refine ⟨fun v i hv ni => ?_, fun v hv r => ?_⟩
    · rw [ev, qe] at hv
      rcases un.2 v.val with h | ⟨h, -⟩
      · rw [ev, ← h]; exact hv
      · rw [h] at hv
        simp only [Option.map_some] at hv
        exact (ni (by rw [← Option.some.inj hv, none_val])).elim
    · rw [qr] at r
      rw [ev, qe] at hv
      rcases un.2 v.val with h | ⟨-, x, hx, hxv⟩
      · exact ⟨by rw [ev, ← h]; exact hv, r⟩
      · have := sinv.2.2.2.2 x hx
        rw [hxv, r] at this
        cases this
  refine ⟨F1, fun v i hv ni => ?_, fun v hv r => ?_⟩
  · have h1 := F1.1 v i hv ni
    rcases sinv.2.2.2.1 v.val with ⟨he, -⟩ | ⟨-, x, hx, hxv⟩
    · rw [← he]; exact h1
    · have := hn x hx
      rw [hxv] at this
      rw [ev, qe, this] at hv
      simp only [Option.map_some] at hv
      exact (ni (by rw [← Option.some.inj hv, none_val])).elim
  · obtain ⟨h1, r1⟩ := F1.2 v hv r
    rcases sinv.2.2.2.1 v.val with ⟨he, hr⟩ | ⟨hr, -⟩
    · exact ⟨by rw [← he]; exact h1, by rw [← hr]; exact r1⟩
    · rw [hr] at r1; cases r1

/-- A two-edge `Goto` is a `Branch`'s. -/
theorem term_sym_two {t : ssa.SsaTerm} {ops : Slice U32} {c : U32}
    {es : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.term_sym t ops = ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto c es))
    (hl : es.val.length = 2) : ∃ c t1 a1 t2 a2, t = .Branch c t1 a1 t2 a2 := by
  have teq := term_sym_eq h
  cases t <;> simp only [absTermSym, termSym, TermSym.goto.injEq, reduceCtorEq] at teq
  case Branch => exact ⟨_, _, _, _, _, rfl⟩
  case Jump =>
    have := congrArg List.length teq.2
    simp [hl] at this

/-- **`justifies` rejecting only extends the arena** (row `JUSTIFIES-GROW`, OPEN, B3): a property of
the checker function, still to be proved (the simple decision kinds and the word rules hold; the
Derive path is not yet assembled). ASSUME-STEP's first `justifies` (of `c1`) returns `false`. -/
def JustifiesGrow : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
    ar'.overflow = false → (absArena ar').length < NONE →
    absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF)

/-- `Ok` reads only the walk's literals and alive sets, not `decided`: `RunOk`'s `Ok` (`Ok.lits`). The
`c2` justification runs with `(c1, true)` pushed. -/
def OkLitsAnyDecided (Ok : ssa_sym.sym.Arena → PCP → Prop) : Prop :=
  ∀ a q q', q'.lits = q.lits → q'.lit_at = q.lit_at → q'.alive = q.alive → Ok a q → Ok a q'

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, ASSUME-STEP** (`src_term`'s `Goto` arm 1 accepted by `assume_step`, then `bind_params`
for `F`): the source reaches row 0 of `F` with the walk's state, in one step (`c1` false: the
`F` edge) or in several (`c1` true: the edge to T, T's rows, T's `c2`-false edge to `F`, the
decision justifying `c2` false under `(c1, true)`). No dominance premise: T's defs are unbound. -/
theorem src_assume_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar1 ar' : ssa_sym.sym.Arena} {ps ps' ps'' : PCP} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)} {e : ssa.BlockId × alloc.vec.Vec U32}
    (rowsOf : ∀ (bb : Nat) (bk : ssa.SsaBlock), f.blocks.val[bb]? = some bk →
      RowsAt names code m f base entry link bb)
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1))
    (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false)
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (he : edges.val[arm.val]? = some e) (het : e.1 = t) (hav : a = e.2)
    (hA : AssumeOut ar1 f px ps cond edges arm w ar' ps' w')
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ (bb : Nat) (bk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[bb]? = some bk → ins ∈ bk.instrs.val → NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    {Ok : ssa_sym.sym.Arena → PCP → Prop} (just : JustifiesFails E Ok) (okAny : OkLitsAnyDecided Ok)
    (okT : Ok ar' ps) (jgrow : JustifiesGrow)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f)
    (dtrue : DecidedTrue E (absArena ar') ps) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ DecidedTrue E (absArena ar') ps'' := by
  obtain ⟨hc1, hl2, d, ps1, ar2, w1, hnd, hj1, nov2, hst, nov'⟩ := hA
  obtain ⟨rfl, c2, ar3, ps3, v, hac, hc2, hv, hj2, v1, hv1, rfl⟩ := assume_step_ok hst
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  obtain ⟨bi, tu, vT, sb, arR, psR, saved, usesT, opsT, edges2, e2, e1, hx0, tuv, hvT, hsbT, hpT,
    rowsR, sinv, novR, huT, hsT, nov3, hnT, htsT, hl2T, he2, he1, he21, he22, eT, rfl, hun, hnone⟩ :=
    assume_cond_ok hac hc2
  rw [BeamcProofs.Ssa.deref_val] at hx0 he1
  -- the arenas
  have bnd' : (absArena ar').length < NONE := by omega
  obtain ⟨p3, wk3, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj2 nov' bnd'
  have bnd3 : (absArena ar3).length < NONE := Nat.lt_of_le_of_lt p3.length_le bnd'
  have hsT' := hsT
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hsT'
  have pR3 : absArena arR <+: absArena ar3 :=
    syms_loop_prefix arR arR _ _ _ _ (fun _ _ => List.prefix_refl _) hsT' nov3 bnd3
  have bndR : (absArena arR).length < NONE := Nat.lt_of_le_of_lt pR3.length_le bnd3
  have p2R : absArena ar2 <+: absArena arR := assumeRows_prefix rowsR bndR
  have bnd2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt p2R.length_le bndR
  obtain ⟨p12, wk12⟩ := jgrow _ _ _ _ _ _ _ _ _ hj1 nov2 bnd2
  have bnd1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt p12.length_le bnd2
  have p1' : absArena ar1 <+: absArena ar' := p12.trans (p2R.trans (pR3.trans p3))
  have hs' := hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs'
  have p01 : absArena ar <+: absArena ar1 :=
    syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs' nov1 bnd1
  -- the walk state's fields
  have dR : psR.decided = ps.decided := by rw [sinv.1]
  have fgs := forgets_unbind (q := { { psR with env := eT } with decided := v1 }) sinv hun hnone rfl rfl
  have hDT : DecidedTrue E (absArena ar') ps'' := by
    intro p hp hnw
    rw [(bind_params_keeps bind).1] at hp
    change p ∈ v1.val at hp
    rw [hv1] at hp
    change p ∈ psR.decided.val at hp
    rw [dR] at hp
    exact dtrue p hp hnw
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, bparams⟩ := bind_params_spec bind
  -- the source's condition
  obtain ⟨c, t1, a1, t2, a2, hjt⟩ := term_sym_two hts hl2
  obtain ⟨-, cb, hcb⟩ := branch_cond_bool runtime code names (rowsOf _ _ hb) hb hjt hu hs nov1 hn hts
    at_ env wf bnd1 pterm reach safe dsafe
  have h10 : decide ((1#u32) = 0#u32) = false := by decide
  cases cb
  · -- `c1` false: the source takes the `F` edge directly
    have inE : InEnv ar2 { ps with next_dec := n } := fun v j hv nj =>
      Nat.lt_of_lt_of_le (env.1 v j hv nj).1 (p01.trans p12).length_le
    have eff : absArena ar1 <+: absArena ar' ∧ ((absArena ar1).WF → (absArena ar').WF) ∧
        Forgets ps { { psR with env := eT } with decided := v1 } ∧
        (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
          ((denoteFails (absArena ar') E cond.val).isSome ∨ (denote (absArena ar') E cond.val).isSome) →
          denoteFails (absArena ar') E cond.val = some (decide ((1#u32) = 0#u32)) ∨
          denote (absArena ar') E cond.val = some (.bool (decide ((1#u32) = 0#u32)))) := by
      refine ⟨p1', fun wf1 => wk3 ?_, fgs.2, fun _ _ => .inr ?_⟩
      · obtain ⟨-, wfR⟩ := assumeRows_in inE (wk12 wf1) rowsR bndR
        exact syms_loop_wf arR wfR arR _ _ opsT ar3 (fun _ _ => wfR) hsT' nov3 bnd3
      · rw [h10, denote_prefix E p1' _ (denote_lt hcb), hcb]
    obtain ⟨s', tr, h1, h2, h3, h4, h5, h6, h7⟩ := edge_step_core runtime code names (rowsOf _ _ hb) hb hj
      hu hs nov1 hn hts he het hav eff ⟨tblk, ht, hpl, br, bothers, bparams⟩ at_ env wf nov' bound
      uniq pterm reach safe struct dsafe
    exact ⟨s', tr ++ [], .step h1 (.refl _), by simpa using h2, h3, h4, h5, h6, h7, hDT⟩
  · -- `c1` true: the edge to T, T's rows, T's `c2`-false edge to `F`
    have e0 : edges.val[(0#u32).val]? = some (bi, vT) := by simpa using hx0
    have effT : absArena ar1 <+: absArena ar1 ∧ ((absArena ar1).WF → (absArena ar1).WF) ∧
        Forgets ps ps ∧
        (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
          ((denoteFails (absArena ar1) E cond.val).isSome ∨ (denote (absArena ar1) E cond.val).isSome) →
          denoteFails (absArena ar1) E cond.val = some (decide ((0#u32) = 0#u32)) ∨
          denote (absArena ar1) E cond.val = some (.bool (decide ((0#u32) = 0#u32)))) :=
      ⟨List.prefix_refl _, id, Forgets.of_eq rfl rfl, fun _ _ => .inr (by rw [hcb]; rfl)⟩
    have bspecT : ∃ tblk, f.blocks.val[bi.val]? = some tblk ∧ tblk.params.val.length = vT.deref.val.length ∧
        ps.readable = ps.readable ∧
        (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps)[w.val]? = (envOf ps)[w.val]?) ∧
        (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < vT.deref.val.length),
          (envOf ps)[(tblk.params.val[q]'h1).val]? = some (vT.deref.val[q]'h2).val) :=
      ⟨sb, hsbT, by simp [hpT, hvT], rfl, fun _ _ => rfl, fun _ q h1 => by simp [hpT] at h1⟩
    have bndT : (absArena ar1).length + 4 < NONE := by have := p1'.length_le; omega
    obtain ⟨s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1⟩ := edge_step_core runtime code names
      (rowsOf _ _ hb) hb hj hu hs nov1 hn hts e0 rfl rfl effT bspecT at_ env wf nov1 bndT
      uniq pterm reach safe struct dsafe
    -- T's rows
    have hsbT' : f.blocks.val[tu.val]? = some sb := by rw [tuv]; exact hsbT
    have env1' : EnvDenote (absArena ar2) E f entry { ps with next_dec := n } s1.frame.regs (tu.val, 0) := by
      rw [tuv]; exact envDenote_prefix env1 p12
    have safe1 := safeFrom_next safe st1
    obtain ⟨s2, tr2, steps2, er2, md2, pc2, env2, wf2, rc2⟩ :=
      assume_rows_sound runtime code names (rowsOf _ _ hsbT') hsbT' ⟨md1, by rw [pc1, tuv]; rfl⟩ env1'
        (wk12 wf1) literals hnames (fun bk ins hbk hins => noCaught _ bk ins hbk hins) uniq pscope
        (by rw [tuv]; exact rc1) safe1 dsafe rowsR (by have := pR3.length_le; have := p3.length_le; omega)
    -- T's terminator: `c2`'s false edge to `F`
    have dT : DecidedTrue E (absArena ar') { { psR with env := eT } with decided := v } := by
      intro p hp hnw
      change p ∈ v.val at hp
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · change p ∈ psR.decided.val at hp
        rw [dR] at hp
        exact dtrue p hp hnw
      · simp only [List.mem_singleton] at hp
        subst hp
        refine .inr ?_
        show denote (absArena ar') E cond.val = some (.bool true)
        rw [denote_prefix E p1' _ (denote_lt hcb), hcb]
    have okA : Ok ar' { { psR with env := eT } with decided := v } :=
      okAny _ ps _ (by rw [sinv.1]) (by rw [sinv.1]) (by rw [sinv.1]) okT
    have h21 : e1 = e := by
      have : edges.val[1]? = some e := by simpa using he
      rw [he1] at this; exact Option.some.inj this
    subst h21
    have eff2 : absArena ar3 <+: absArena ar' ∧ ((absArena ar3).WF → (absArena ar').WF) ∧
        Forgets psR { { psR with env := eT } with decided := v1 } ∧
        (c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
          ((denoteFails (absArena ar') E c2.val).isSome ∨ (denote (absArena ar') E c2.val).isSome) →
          denoteFails (absArena ar') E c2.val = some (decide ((1#u32) = 0#u32)) ∨
          denote (absArena ar') E c2.val = some (.bool (decide ((1#u32) = 0#u32)))) :=
      ⟨p3, wk3, fgs.1, fun _ hs2 => by rw [h10]; exact dn okA dT hs2⟩
    have e2' : edges2.val[(1#u32).val]? = some e2 := by simpa using he2
    have hval : a.deref.val = e2.2.deref.val := by
      simp only [BeamcProofs.Ssa.deref_val]; rw [hav]; exact he22.symm
    rw [hval] at hpl bparams
    have hjT : (∃ d a, sb.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, sb.term = .Branch c t1 a1 t2 a2 :=
      .inr (term_sym_two htsT hl2T)
    obtain ⟨s3, tr3, st3, er3, md3, pc3, env3, wf3, rc3⟩ := edge_step_core runtime code names
      (rowsOf _ _ hsbT') hsbT' hjT huT hsT nov3 hnT htsT e2' (by rw [he21]; exact het) rfl eff2
      ⟨tblk, ht, hpl, br, bothers, bparams⟩ ⟨md2, pc2⟩ env2 wf2 nov' bound
      uniq pterm rc2 (safeFrom_steps safe1 steps2) struct dsafe
    refine ⟨s3, tr1 ++ (tr2 ++ tr3), .step st1 (steps2.snoc st3), ?_, md3, pc3, env3, wf3, rc3, hDT⟩
    simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2, er3]

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, a `Goto` edge out of a block** (`src_term = Edge t a`, then `bind_params`), whichever way
`srcGoto` accepted it: one source step (`src_edge_sound`) or ASSUME-STEP's joined run
(`src_assume_sound`). -/
theorem src_goto_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : PCP} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rowsOf : ∀ (bb : Nat) (bk : ssa.SsaBlock), f.blocks.val[bb]? = some bk →
      RowsAt names code m f base entry link bb)
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hterm : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ (bb : Nat) (bk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[bb]? = some bk →
      ins ∈ bk.instrs.val → NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    {Ok : ssa_sym.sym.Arena → PCP → Prop} (just : JustifiesFails E Ok)
    (okAny : OkLitsAnyDecided Ok) (okT : Ok ar' ps) (jgrow : JustifiesGrow)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f)
    (dtrue : DecidedTrue E (absArena ar') ps) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ DecidedTrue E (absArena ar') ps'' := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, -⟩ :=
    src_term_goto hterm hb hj
  by_cases hA : AssumeOut ar1 f px ps cond edges arm w ar' ps' w'
  · exact src_assume_sound runtime code names rowsOf hb hj hu hs nov1 hn hts he het hav hA bind at_ env
      wf bound literals hnames noCaught uniq pscope pterm reach just okAny okT jgrow safe struct dsafe dtrue
  · obtain ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, h8⟩ := src_edge_sound runtime code names (rowsOf _ _ hb)
      hb hj hterm bind at_ env wf nov bound uniq pterm reach just (fun a q q' h1 h2 h3 _ h => okAny a q q' h1 h2 h3 h) okT safe struct dsafe dtrue
      (fun uses' ops' ar1' cond' edges' hu' hs' hts' => by
        rw [hu] at hu'
        cases Result.ok_injective hu'
        rw [hs] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs')
        rw [hts] at hts'
        cases Result.ok_injective hts'
        exact hA)
    exact ⟨s', tr ++ [], .step h1 (.refl _), by simpa using h2, h3, h4, h5, h6, h7, h8⟩

end BeamcProofs.SsaSym.Ext
