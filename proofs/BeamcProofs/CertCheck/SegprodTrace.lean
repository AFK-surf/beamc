import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.CertCheck.SubstMemo

/-!
# E2 `SegSound`, layer 1: the producer only appends steps (P4)

The segment producer `mach_verify.segprod` builds a segment's steps in `Prod.steps`. Once a step
is pushed, the producer only ever rewrites its `next` (`link`) and, for a `Branch`, its arms
(`set_arm`, `jcc`'s cut arm); its kind up to the arms, its writes, `fails` and `exit` stay as
pushed. `Mono s s'` says exactly that of two snapshots of `steps`; every primitive that touches
`steps` keeps it, and so do the producer's loops (layer 2 builds the steps' origins on it).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)

abbrev SymStep := opt_verify.seg.SymStep
abbrev StepKind := opt_verify.seg.StepKind
abbrev XA := BeamcCore.Opt.ssa_sym.sym.Arena

/-- A step kind with a branch's arms erased (what the producer never rewrites). -/
def skel : StepKind → StepKind
  | .Branch c _ _ => .Branch c opt_verify.seg.NONE opt_verify.seg.NONE
  | k => k

/-- Two snapshots of one step agree on everything but `next` and a branch's arms. -/
def Same (a b : SymStep) : Prop :=
  skel a.kind = skel b.kind ∧ a.writes = b.writes ∧ a.fails = b.fails ∧ a.exit = b.exit

theorem Same.refl (a : SymStep) : Same a a := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : SymStep} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- **The producer only appends**: every step of `s` is still at its index in `s'`, the same up to
`next` and a branch's arms. -/
structure Mono (s s' : List SymStep) : Prop where
  get : ∀ (i : Nat) (a : SymStep), s[i]? = some a → ∃ b, s'[i]? = some b ∧ Same a b

theorem Mono.refl (s : List SymStep) : Mono s s := ⟨fun _ a h => ⟨a, h, Same.refl a⟩⟩

theorem Mono.trans {s1 s2 s3 : List SymStep} (h1 : Mono s1 s2) (h2 : Mono s2 s3) : Mono s1 s3 := by
  refine ⟨fun i a ha => ?_⟩
  obtain ⟨b, hb, sab⟩ := h1.get i a ha
  obtain ⟨c, hc, sbc⟩ := h2.get i b hb
  exact ⟨c, hc, sab.trans sbc⟩

theorem Mono.length {s s' : List SymStep} (h : Mono s s') : s.length ≤ s'.length := by
  by_contra hc
  have hi : s.length - 1 < s.length := by omega
  obtain ⟨b, hb, -⟩ := h.get _ _ (List.getElem?_eq_getElem hi)
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

theorem Mono.append (s t : List SymStep) : Mono s (s ++ t) := by
  refine ⟨fun i a ha => ⟨a, ?_, Same.refl a⟩⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
  exact ha

/-- Rewriting one step into a `Same` one. -/
theorem Mono.set {s : List SymStep} {k : Nat} {b : SymStep} (hk : ∀ a, s[k]? = some a → Same a b) :
    Mono s (s.set k b) := by
  refine ⟨fun i a ha => ?_⟩
  by_cases e : i = k
  · subst e
    refine ⟨b, ?_, hk a ha⟩
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1]
  · exact ⟨a, by rw [List.getElem?_set_ne (Ne.symm e)]; exact ha, Same.refl a⟩

/-! ## The primitives -/

/-- The step `push_step` appends. -/
def fresh (kind : StepKind) (writes : alloc.vec.Vec opt_verify.seg.Write) : SymStep :=
  { kind, writes, fails := opt_verify.seg.NONE, exit := opt_verify.seg.NONE,
    next := opt_verify.seg.NONE }

/-- The fields a call keeps apart from the steps. -/
structure Rest (p p' : mach_verify.segprod.Prod) : Prop where
  ri : p'.ri = p.ri
  labelPos : p'.label_pos = p.label_pos
  isCut : p'.cut_of = p.cut_of
  frame : p'.frame = p.frame

theorem Rest.refl (p : mach_verify.segprod.Prod) : Rest p p := ⟨rfl, rfl, rfl, rfl⟩

theorem ok_pair {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e

/-- The first component of an `ok` pair. -/
theorem ok_fst {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' := (ok_pair h).1

/-- The second component of an `ok` tuple of three or more. -/
theorem ok_snd {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ}
    (h : (ok (a, b, c) : Result (α × β × γ)) = ok (a', b', c')) : b = b' := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e.2.1

/-- **`push_step`** appends one fresh step at index `steps.length` (or fails, unchanged). -/
theorem push_step_ok {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) :
    (r = .Err mach_verify.segprod.ERR_SEGMENT_SIZE ∧ p' = p) ∨
    (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧
      p'.steps.val = p.steps.val ++ [fresh kind writes] ∧ Rest p p' ∧ p'.ends = p.ends) := by
  unfold mach_verify.segprod.push_step at h
  by_cases hlt : alloc.vec.Vec.len p.steps ≥ mach_verify.segprod.MAX_STEPS
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨e1, e2⟩ := ok_pair h
    exact .inl ⟨e1.symm, e2.symm⟩
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨v, hv, h1⟩ := (bind_eq_ok _ _ _).mp h
    have hval := vec_push_ok hv
    obtain ⟨i2, hi2, h2⟩ := (bind_eq_ok _ _ _).mp h1
    obtain ⟨i3, hi3, h3⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨er, ep⟩ := ok_pair h3
    have hmax : p.steps.val.length < 20000 := by
      have c : ¬ (alloc.vec.Vec.len p.steps ≥ mach_verify.segprod.MAX_STEPS) := hlt
      simp [mach_verify.segprod.MAX_STEPS] at c
      simpa using c
    have i2v : i2.val = p.steps.val.length := by
      have a := UScalar.sub_equiv (alloc.vec.Vec.len v) 1#usize
      rw [hi2] at a
      simp [hval] at a
      omega
    have i3v : i3.val = i2.val := by
      simp only [lift] at hi3
      rw [← Result.ok_injective hi3]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    subst er ep
    exact .inr ⟨i3, rfl, i3v.trans i2v, hval, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `index_mut` on a vector: the borrowed element is the vector's. -/
theorem index_mut_elem {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y := by
  obtain ⟨hlt, hset⟩ := vec_index_mut_ok h
  refine ⟨hlt, ?_, hset⟩
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have hy' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok y := by
    rw [alloc.vec.Vec.index_slice_index]; exact hy
  obtain ⟨_, hyv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hy'
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  rw [← this.1]; exact hyv

/-- **`link`** only rewrites `prev`'s `next`. -/
theorem link_ok {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) :
    (first' = if first = opt_verify.seg.NONE then i else first) ∧ Rest p p' ∧ p'.ends = p.ends ∧
    (prev = opt_verify.seg.NONE → p'.steps = p.steps) ∧
    (prev ≠ opt_verify.seg.NONE → ∃ hlt : prev.val < p.steps.val.length,
      p'.steps.val = p.steps.val.set prev.val { p.steps.val[prev.val] with next := i }) := by
  unfold mach_verify.segprod.link at h
  obtain ⟨f1, hf1, h1⟩ := (bind_eq_ok _ _ _).mp h
  have hf : f1 = if first = opt_verify.seg.NONE then i else first := by
    by_cases c : first = opt_verify.seg.NONE
    · simp only [c, ↓reduceIte] at hf1 ⊢; exact (Result.ok_injective hf1).symm
    · simp only [c, ↓reduceIte] at hf1 ⊢; exact (Result.ok_injective hf1).symm
  by_cases hp : prev = opt_verify.seg.NONE
  · have hb : (prev != opt_verify.seg.NONE) = false := by simp [hp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨e1, e2⟩ := ok_pair h1
    subst e1 e2
    exact ⟨hf, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl, fun c => absurd hp c⟩
  · have hb : (prev != opt_verify.seg.NONE) = true := by simp [hp]
    simp only [hb, ↓reduceIte] at h1
    obtain ⟨i1, hi1, h2⟩ := (bind_eq_ok _ _ _).mp h1
    have hi1v : i1.val = prev.val := by
      simp only [lift] at hi1
      rw [← Result.ok_injective hi1]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    obtain ⟨⟨ss, back⟩, hidx, h3⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
    obtain ⟨e1, e2⟩ := ok_pair h3
    subst e1 e2
    refine ⟨hf, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun c => absurd c hp, fun _ => ⟨hi1v ▸ hlt, ?_⟩⟩
    show (back { ss with next := i }).val = _
    rw [hset]
    subst hss
    simp only [hi1v]

/-- `link` keeps the old steps (it rewrites only a `next`) and the step count. -/
theorem link_mono {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) :
    Mono p.steps.val p'.steps.val ∧ p'.steps.val.length = p.steps.val.length ∧ Rest p p' ∧
      p'.ends = p.ends := by
  obtain ⟨-, hr, he, hn, hs⟩ := link_ok h
  by_cases hp : prev = opt_verify.seg.NONE
  · rw [hn hp]; exact ⟨Mono.refl _, rfl, hr, he⟩
  · obtain ⟨hlt, e⟩ := hs hp
    rw [e]
    refine ⟨Mono.set fun a ha => ?_, by simp, hr, he⟩
    rw [List.getElem?_eq_getElem hlt] at ha
    cases ha
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Cloning a step kind that yields a branch: it was that branch. -/
theorem kind_clone_branch {k : StepKind} {c t e : U32}
    (h : opt_verify.seg.StepKind.Insts.CoreCloneClone.clone k = ok (.Branch c t e)) :
    k = .Branch c t e := by
  cases k with
  | Branch c' t' e' =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      lift, bind_ok] at h
    have e := Result.ok_injective h
    simp only [opt_verify.seg.StepKind.Branch.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl
  | Barrier a b d f =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone] at h
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Result.ok_injective h
    simp at e
  | Gc a b d f =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone] at h
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Result.ok_injective h
    simp at e
  | Float | Stutter | Join | End =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone] at h
    have e := Result.ok_injective h
    simp at e

/-- **`set_arm`** rewrites at most a branch's arms. -/
theorem set_arm_mono {p p' : mach_verify.segprod.Prod} {b : U32} {thenArm : Bool} {tgt : U32}
    (h : mach_verify.segprod.set_arm p b thenArm tgt = ok p') :
    Mono p.steps.val p'.steps.val ∧ p'.steps.val.length = p.steps.val.length ∧ Rest p p' ∧
      p'.ends = p.ends := by
  unfold mach_verify.segprod.set_arm at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ss, hss, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨hlt, hssv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
  obtain ⟨k, hk, h3⟩ := (bind_eq_ok _ _ _).mp h2
  clear h h1 h2
  rcases k with _ | _ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨cond, th, el⟩ | _ | _
  case Branch =>
    have hkind := kind_clone_branch hk
    simp only at h3
    obtain ⟨⟨i1, i2⟩, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
    obtain ⟨i3, hi3, h5⟩ := (bind_eq_ok _ _ _).mp h4
    have hi3v : i3 = i := by
      simp only [lift] at hi hi3
      rw [← Result.ok_injective hi, ← Result.ok_injective hi3]
    subst hi3v
    obtain ⟨⟨ss1, back⟩, hidx, h6⟩ := (bind_eq_ok _ _ _).mp h5
    obtain ⟨hlt', hss1, hset⟩ := index_mut_elem hidx
    have e := Result.ok_injective h6
    subst e
    have hv := hset { ss1 with kind := .Branch cond i1 i2 }
    refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · show Mono p.steps.val (back _).val
      rw [hv]
      refine Mono.set fun a ha => ?_
      rw [List.getElem?_eq_getElem hlt'] at ha
      cases ha
      rw [← hss1]
      refine ⟨?_, rfl, rfl, rfl⟩
      rw [hss1, ← hssv, hkind]
      rfl
    · show (back _).val.length = _
      rw [hv]; simp
  all_goals
    simp only at h3
    have e := Result.ok_injective h3
    subst e
    exact ⟨Mono.refl _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `from_residual` of an error is an error. -/
theorem from_residual_err {T : Type} {e : U16} {r : core.result.Result T U16}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame U16) (.Err e) = ok r) : ∀ x, r ≠ .Ok x := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [← Result.ok_injective h]
  intro x hx
  cases hx

/-- **`push_end`** appends one `End` step and records the end (or fails, unchanged). -/
theorem push_end_ok {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) :
    ((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
    (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧
      p'.steps.val = p.steps.val ++ [fresh .End (alloc.vec.Vec.new _)] ∧ Rest p p' ∧
      p'.ends.val = p.ends.val ++ [(i, e)]) := by
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r1, p1⟩, hp, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  rcases push_step_ok hp with ⟨e1, e2⟩ | ⟨i, e1, hiv, hsteps, hrest, hends⟩
  · subst e1 e2
    obtain ⟨cf, hcf, h1a⟩ := (bind_eq_ok _ _ _).mp h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨r2, hr2, h2⟩ := (bind_eq_ok _ _ _).mp h1a
    obtain ⟨e3, e4⟩ := ok_pair h2
    subst e3 e4
    exact .inl ⟨from_residual_err hr2, rfl⟩
  · subst e1
    obtain ⟨cf, hcf, h1a⟩ := (bind_eq_ok _ _ _).mp h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨v, hv, h2⟩ := (bind_eq_ok _ _ _).mp h1a
    obtain ⟨e3, e4⟩ := ok_pair h2
    subst e3 e4
    refine .inr ⟨i, rfl, hiv, hsteps, ⟨hrest.ri, hrest.labelPos, hrest.isCut, hrest.frame⟩, ?_⟩
    show v.val = _
    rw [vec_push_ok hv, hends]

/-! ## `Ext`: what a producer call keeps -/

/-- **A producer call only appends ends**, at most one per step it pushes: the new ends' steps are
new steps, in strictly increasing order. (That such a step is an `End`, and that every `End` step has
an end, is true of the Rust and not stated here.) -/
def EndsExt (p p' : mach_verify.segprod.Prod) : Prop :=
  ∃ new, p'.ends.val = p.ends.val ++ new ∧
    (∀ x ∈ new, p.steps.val.length ≤ x.1.val ∧ x.1.val < p'.steps.val.length) ∧
    new.Pairwise (fun a b => a.1.val < b.1.val)

/-- No end added. -/
theorem EndsExt.same {p p' : mach_verify.segprod.Prod} (h : p'.ends = p.ends) : EndsExt p p' :=
  ⟨[], by simp [h], by simp, List.Pairwise.nil⟩

theorem EndsExt.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : EndsExt p1 p2) (h2 : EndsExt p2 p3)
    (l1 : p1.steps.val.length ≤ p2.steps.val.length) (l2 : p2.steps.val.length ≤ p3.steps.val.length) :
    EndsExt p1 p3 := by
  obtain ⟨n1, e1, b1, s1⟩ := h1
  obtain ⟨n2, e2, b2, s2⟩ := h2
  refine ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], fun x hx => ?_,
    List.pairwise_append.mpr ⟨s1, s2, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := b1 x hx; omega
    · have := b2 x hx; omega
  · have := b1 a ha
    have := b2 b hb
    show a.1.val < b.1.val
    omega

/-- **A producer call extends its state**: the old steps are kept (`Mono`), the register
conventions, label table, cut table and frame are untouched, and ends are only appended
(`EndsExt`). -/
structure Ext (p p' : mach_verify.segprod.Prod) : Prop where
  mono : Mono p.steps.val p'.steps.val
  rest : Rest p p'
  ends : EndsExt p p'

theorem Ext.refl (p : mach_verify.segprod.Prod) : Ext p p := ⟨Mono.refl _, Rest.refl p, .same rfl⟩

theorem Ext.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : Ext p1 p2) (h2 : Ext p2 p3) :
    Ext p1 p3 :=
  ⟨h1.mono.trans h2.mono, ⟨h2.rest.ri.trans h1.rest.ri, h2.rest.labelPos.trans h1.rest.labelPos,
    h2.rest.isCut.trans h1.rest.isCut, h2.rest.frame.trans h1.rest.frame⟩,
    h1.ends.trans h2.ends h1.mono.length h2.mono.length⟩

theorem push_step_ext {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) : Ext p p' := by
  rcases push_step_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, hr, he⟩
  · exact Ext.refl _
  · exact ⟨by rw [hs]; exact Mono.append _ _, hr, .same he⟩

theorem link_ext {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) : Ext p p' := by
  obtain ⟨m, -, r, e⟩ := link_mono h
  exact ⟨m, r, .same e⟩

theorem set_arm_ext {p p' : mach_verify.segprod.Prod} {b : U32} {thenArm : Bool} {tgt : U32}
    (h : mach_verify.segprod.set_arm p b thenArm tgt = ok p') : Ext p p' := by
  obtain ⟨m, -, r, e⟩ := set_arm_mono h
  exact ⟨m, r, .same e⟩

theorem push_end_ext {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : Ext p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, hi, hs, hr, he⟩
  · exact Ext.refl _
  · refine ⟨by rw [hs]; exact Mono.append _ _, hr, [(i, e)], he, fun x hx => ?_,
      List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx, hs]
    simp [hi]

/-- **`push_edge`** (the `Edge` end after `edge_offset`'s frame check) extends the producer. -/
theorem push_edge_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : Ext p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact Ext.refl _
  · exact push_end_ext h1

/-- Updating fields the producer's steps do not live in. -/
theorem Ext.resolved (p : mach_verify.segprod.Prod) (x : Option (U32 × U32 × U32)) :
    Ext p { p with resolved := x } := ⟨Mono.refl _, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩

theorem Ext.excBranches (p : mach_verify.segprod.Prod) (v : alloc.vec.Vec U32) :
    Ext p { p with exc_branches := v } := ⟨Mono.refl _, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩

/-- The packed-MFA resolver record (#1771's `CallFunc THUNK_APPLY_MFA_PACKED`). -/
theorem Ext.resolvedPos (p : mach_verify.segprod.Prod) (x : Option (U32 × U32 × U32)) (pos : Usize) :
    Ext p { p with resolved := x, resolver_pos := pos } := ⟨Mono.refl _, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩


/-- **`push_rt_clobbers`** appends one `Float` clobber step and links it. -/
theorem push_rt_clobbers_ext {p p' : mach_verify.segprod.Prod} {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) :
    Ext p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  have e1 : Ext p p1 := push_step_ext hp1
  rcases push_step_ok hp1 with ⟨er, -⟩ | ⟨i, er, -⟩
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨_, _, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨⟨p2, f2⟩, hp2, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1.trans (link_ext hp2)

/-- Aeneas' `uncurry` on any pair (a variable included). -/
theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (x : α × β) : uncurry f x = f x.1 x.2 := by
  cases x; rfl

set_option maxHeartbeats 2500000 in
/-- **`rt_row_call`** (#1771: `CallRt`'s runtime-row barrier) returns the producer unchanged. -/
theorem rt_row_call_p {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : x.2.1 = p := by
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; rfl
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; rfl
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; rfl
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; rfl
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; rfl
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; rfl
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (cases Result.ok_injective hx; rfl)
        | (simp at hx)
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx; rfl
  · rw [if_neg hsus] at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (cases Result.ok_injective hx; rfl)
      | (simp at hx)

theorem rt_row_call_ext {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : Ext p x.2.1 := by
  rw [rt_row_call_p hx]; exact Ext.refl _

set_option maxHeartbeats 1000000 in
/-- **`call_ind`** (#1771: `CallInd` through the resolver) only clears the resolver record. -/
theorem call_ind_ext {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} {reg : U8}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod}
    (hx : mach_verify.segprod.call_ind p mf pos reg = ok x) : Ext p x.2 := by
  unfold mach_verify.segprod.call_ind at hx
  repeat' (first
    | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
    | (split at hx))
  all_goals first
    | (cases Result.ok_injective hx; exact ⟨Mono.refl _, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩)
    | (simp at hx)

/-! ## `ext_auto`: peeling a producer call down to its results

Every `ok` result of a producer function returns, as its producer state, the input or one obtained
from it through `push_step` / `push_end` / `link` / `push_rt_clobbers` / `jcc` / a field update
outside the steps. `ext_auto` peels `h : f … = ok (r, p', …)` bind by bind (splitting `if` /
`match`), records an `Ext` fact for every producer call it passes, and at each result closes
`Ext p p'` by chaining them. -/

/-- Rewriting one step's kind to one with the same skeleton. -/
theorem Ext.setKind {p : mach_verify.segprod.Prod} {i : Usize} {ss : SymStep}
    {back : SymStep → alloc.vec.Vec SymStep} {sk : StepKind}
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SymStep) p.steps i =
      ok (ss, back))
    (hsk : skel ss.kind = skel sk) :
    Ext p { p with steps := back { ss with kind := sk } } := by
  obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩
  show Mono p.steps.val (back _).val
  rw [hset]
  refine Mono.set fun a ha => ?_
  rw [List.getElem?_eq_getElem hlt] at ha
  cases ha
  rw [← hss]
  exact ⟨hsk, rfl, rfl, rfl⟩

/-- `jcc`'s optional exception-branch record keeps the producer's steps. -/
theorem excb_ext {p p' : mach_verify.segprod.Prod} {exc : Bool} {val : U32}
    (h : (if exc = true then do
        let v ← alloc.vec.Vec.push p.exc_branches val
        ok { p with exc_branches := v }
      else ok p) = ok p') : Ext p p' := by
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨v, -, h⟩ := h
    cases Result.ok_injective h
    exact Ext.excBranches _ _
  · cases Result.ok_injective h
    exact Ext.refl _

set_option hygiene false in
/-- Advance the goal `Ext q p'` past a producer call `hx` on `q` (or on `q` with an updated field
outside the steps). -/
macro "ext_step" : tactic => `(tactic| (
  first
    | refine (push_step_ext hx).trans ?_
    | refine (push_end_ext hx).trans ?_
    | refine (push_edge_ext hx).trans ?_
    | refine (link_ext hx).trans ?_
    | refine (push_rt_clobbers_ext hx).trans ?_
    | refine (jcc_ext hx).trans ?_
    | refine (excb_ext hx).trans ?_
    | refine (Ext.resolved _ _).trans ((push_step_ext hx).trans ?_)
    | refine (Ext.resolvedPos _ _ _).trans ((push_step_ext hx).trans ?_)
    | refine (rt_row_call_ext hx).trans ?_
    | refine (apply_mfa_tail_ext hx).trans ?_
    | refine (apply_mfa_call_ext hx).trans ?_
    | refine (apply_handler_call_ext hx).trans ?_
    | refine (call_ind_ext hx).trans ?_
    | skip))

set_option hygiene false in
macro "ext_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (ext_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "ext_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact Ext.refl _
    | exact Ext.resolved _ _
    | exact Ext.resolvedPos _ _ _
    | exact Ext.excBranches _ _
    | exact Ext.setKind ‹_› (by simp_all [skel])))

set_option hygiene false in
macro "ext_auto" : tactic => `(tactic| (
  repeat' (first
    | ext_leaf
    | ext_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 3000000 in
/-- **`jcc`** extends the producer. -/
theorem jcc_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  cases o with
  | none =>
    simp only at h1
    obtain ⟨tp, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
    clear h1
    by_cases c : tp = mach_verify.segprod.NOPOS
    · simp only [c, ↓reduceIte] at h2
      have e := ok_snd h2
      subst e
      exact Ext.refl _
    · simp only [c, ↓reduceIte] at h2
      obtain ⟨x, hp1, h3⟩ := (bind_eq_ok _ _ _).mp h2
      clear h2
      have e1 : x.1 = p := by
        obtain ⟨p1, mf1, fold⟩ := x
        by_cases c1 : pos > 0#usize
        · rw [if_pos c1] at hp1
          obtain ⟨b, -, hp2⟩ := (bind_eq_ok _ _ _).mp hp1
          by_cases c2 : b = true
          · rw [if_pos c2] at hp2
            obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp2
            obtain ⟨mo, -, hp4⟩ := (bind_eq_ok _ _ _).mp hp3
            obtain ⟨⟨p2, b1⟩, hmo, hp5⟩ := (bind_eq_ok _ _ _).mp hp4
            have e := ok_fst hp5
            subst e
            cases mo <;> simp only at hmo <;>
              first
                | exact (ok_fst hmo).symm
                | (obtain ⟨_, -, hmo'⟩ := (bind_eq_ok _ _ _).mp hmo; exact (ok_fst hmo').symm)
          · rw [if_neg c2] at hp2
            exact (ok_fst hp2).symm
        · rw [if_neg c1] at hp1
          exact (ok_fst hp1).symm
      have ex : Ext p x.1 := e1 ▸ Ext.refl p
      refine ex.trans ?_
      simp only [uncurry_eq] at h3
      have h := h3
      clear h3
      split at h
      · -- folded arithmetic check: no steps added
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := ok_snd h
        subst e
        exact Ext.refl _
      · -- non-folded Jcc
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        obtain ⟨⟨r0, p2⟩, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        have e2 : Ext x.1 p2 := push_step_ext hp2
        refine e2.trans ?_
        obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨p3, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
          have e3 : Ext p2 p3 := by
            split at hp3
            · obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
              have e := Result.ok_injective hp3; subst e; exact Ext.excBranches _ _
            · have e := Result.ok_injective hp3; subst e; exact Ext.refl _
          refine e3.trans ?_
          obtain ⟨⟨p4, _⟩, hp4, h⟩ := (bind_eq_ok _ _ _).mp h
          simp only [uncurry_eq] at h
          have e4 : Ext p3 p4 := link_ext hp4
          refine e4.trans ?_
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · -- cut label: `then` is an edge
            obtain ⟨⟨r1, p5⟩, hp5, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [uncurry_eq] at h
            have e5 : Ext p4 p5 := push_edge_ext hp5
            refine e5.trans ?_
            obtain ⟨cf1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases cf1 with
            | Continue val1 =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨sk, hsk, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := Result.ok_injective h
              have epp : p' = { p5 with steps := back { ss with kind := sk } } :=
                (Prod.mk.inj (Prod.mk.inj ep).2).1.symm
              subst epp
              exact Ext.setKind hm (by
                cases hks : ss.kind <;> rw [hks] at hsk <;>
                  simp only [Result.ok.injEq] at hsk <;> subst hsk <;> rfl)
            | Break _ =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := Result.ok_injective h
              have epp : p' = p5 := (Prod.mk.inj (Prod.mk.inj ep).2).1.symm
              subst epp; exact Ext.refl _
          · -- non-cut label: pushes tasks only
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            have ep := Result.ok_injective h
            have epp : p' = p4 := (Prod.mk.inj (Prod.mk.inj ep).2).1.symm
            subst epp; exact Ext.refl _
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have ep := Result.ok_injective h
          have epp : p' = p2 := (Prod.mk.inj (Prod.mk.inj ep).2).1.symm
          subst epp; exact Ext.refl _
  | some stub =>
    simp only at h1
    have h := h1
    clear h1
    ext_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) extends the producer. -/
theorem apply_mfa_tail_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) : Ext p p' := by
  unfold mach_verify.segprod.apply_tail at h
  ext_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) extends the producer. -/
theorem apply_mfa_call_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) : Ext p p' := by
  unfold mach_verify.segprod.apply_call at h
  ext_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_handler_call`** (`CallRt ApplyMfa` inside a `try/catch` handler) extends the producer. -/
theorem apply_handler_call_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s op lead = ok (r, p', ar')) :
    Ext p p' := by
  unfold mach_verify.segprod.apply_handler_call at h
  ext_auto

/-- **`one_op` on `CallRt ApplyMfa`** is `apply_call` where the ops after it are a resolver's call
(`resolver_call_at`), `apply_handler_call` where they are a `try/catch` handler call
(`resolver_handler_call_at`), and `apply_tail` elsewhere; the frame offset, the labels gone over and the tasks stay. -/
theorem one_op_applyMfa {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ((mach_verify.segprod.resolver_call_at p mf pos = ok false ∧
        mach_verify.segprod.resolver_handler_call_at p mf pos = ok false ∧
        mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_APPLY 2#usize =
          ok (r, p', ar', first', prev')) ∨
      (mach_verify.segprod.resolver_call_at p mf pos = ok false ∧
        mach_verify.segprod.resolver_handler_call_at p mf pos = ok true ∧
        mach_verify.segprod.apply_handler_call p mf ar pos sp mach_verify.segprod.B_CALL_APPLY 2#usize =
          ok (r, p', ar') ∧ first' = first ∧ prev' = prev) ∨
      (mach_verify.segprod.resolver_call_at p mf pos = ok true ∧
        mach_verify.segprod.apply_call p mf ar pos sp mach_verify.segprod.B_CALL_APPLY 2#usize =
          ok (r, p', ar') ∧ first' = first ∧ prev' = prev)) ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨.inr (.inr ⟨hb, h1, rfl, rfl⟩), rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b2 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨.inr (.inl ⟨hb, hb2, h1, rfl, rfl⟩), rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨r1, p1, ar1, f1, v1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨.inl ⟨hb, hb2, h1⟩, rfl, rfl, rfl⟩

/-- **`one_op` on `CallRt ApplyFun`** is `apply_call` where the ops after it are a resolver's call
(`resolver_call_at`), `apply_tail` elsewhere; the frame offset, the labels gone over and the tasks stay. -/
theorem one_op_applyFun {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ((mach_verify.segprod.resolver_call_at p mf pos = ok false ∧
        mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_FUN 1#usize =
          ok (r, p', ar', first', prev')) ∨
      (mach_verify.segprod.resolver_call_at p mf pos = ok true ∧
        mach_verify.segprod.apply_call p mf ar pos sp mach_verify.segprod.B_CALL_FUN 1#usize =
          ok (r, p', ar') ∧ first' = first ∧ prev' = prev)) ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨.inr ⟨hb, h1, rfl, rfl⟩, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r1, p1, ar1, f1, v1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨.inl ⟨hb, h1⟩, rfl, rfl, rfl⟩

/-! ### `one_op`, op by op -/

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

/-! ### The folded check of an arithmetic call (`arith_check`, `past_check`) -/

theorem isCmp_inv {op : beamc_core.mach.MachOp} {r : U8} {k : U64}
    (h : mach_verify.segprod.is_cmp_value op r k = ok true) :
    ∃ imm : I32, op = .CmpRI r imm ∧
      ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k := by
  unfold mach_verify.segprod.is_cmp_value at h
  cases op
  case CmpRI a imm =>
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      have e1 : j = k := of_decide_eq_true (Result.ok_injective h)
      exact ⟨imm, by rw [e], i, hi, by rw [← e1]; exact hj⟩
    · cases Result.ok_injective h
  all_goals cases Result.ok_injective h

/-- **The ops from an arithmetic call at `k` to its folded check at `q`**: the result is in `cret` or moved to `r`,
the saved registers are reloaded, none of them `r`, and the check compares `r` with the non-value. -/
def ArithWindow (ops : List beamc_core.mach.MachOp) (cret : U8) (k q : Nat) (l : U32) : Prop :=
  ∃ (i0 : Nat) (r : U8) (imm : I32),
    ((i0 = k + 1 ∧ r = cret) ∨ (i0 = k + 2 ∧ ops[k + 1]? = some (.MovRR r cret))) ∧ i0 + 1 ≤ q ∧
    (∀ i, i0 ≤ i → i + 1 < q → ∃ d b o, ops[i]? = some (.Load d b o) ∧ d ≠ r) ∧
    ops[q - 1]? = some (.CmpRI r imm) ∧
    (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok abi.TERM_THE_NON_VALUE) ∧
    ops[q]? = some (.Jcc .Eq l)

/-- The reloads `restored_check` goes over. -/
theorem restored_check_loads {ops : Slice beamc_core.mach.MachOp} {r : U8} {i j : Usize}
    (h : mach_verify.segprod.restored_check_loop ops i r = ok j) :
    i.val ≤ j.val ∧ ∀ n, i.val ≤ n → n < j.val → ∃ d b o, ops.val[n]? = some (.Load d b o) ∧ d ≠ r := by
  unfold mach_verify.segprod.restored_check_loop at h
  refine BeamcProofs.Ssa.loop_ind _ (fun x : Usize => ops.val.length - x.val)
    (fun x => i.val ≤ x.val ∧ ∀ n, i.val ≤ n → n < x.val → ∃ d b o, ops.val[n]? = some (.Load d b o) ∧ d ≠ r)
    (fun y => i.val ≤ y.val ∧ ∀ n, i.val ≤ n → n < y.val → ∃ d b o, ops.val[n]? = some (.Load d b o) ∧ d ≠ r)
    ?_ i j ⟨Nat.le_refl _, fun n h1 h2 => by omega⟩ h
  intro x hx
  unfold mach_verify.segprod.restored_check_loop.body
  dsimp only
  split
  swap
  · refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · cases Result.ok_injective hy
      exact hx
    · cases Result.ok_injective hx'
  refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
  · obtain ⟨mo, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨b, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · cases Result.ok_injective hy
      exact hx
  · obtain ⟨mo, hmo, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    obtain ⟨b, hb, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    split at hx'
    swap
    · cases Result.ok_injective hx'
    rename_i hbt
    subst hbt
    obtain ⟨x2, hx2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    cases Result.ok_injective hx'
    have hv := BeamcProofs.Ssa.add1_ok _ _ hx2
    obtain ⟨hlt, eop⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
    refine ⟨⟨by omega, fun n h1 h2 => ?_⟩, by omega⟩
    rcases Nat.lt_or_ge n x.val with h3 | h3
    · exact hx.2 n h1 h3
    obtain rfl : n = x.val := by omega
    rw [List.getElem?_eq_getElem hlt, ← eop]
    unfold mach_verify.segprod.is_reload at hb
    cases mo with
    | Load d b o => exact ⟨d, b, o, rfl, by simpa using hb⟩
    | _ => cases Result.ok_injective hb

/-- **What `restored_check` finds after the call at `k`.** -/
theorem restored_check_window {ops : Slice beamc_core.mach.MachOp} {cret : U8} {k q : Usize}
    (h : mach_verify.segprod.restored_check ops cret k = ok q) (hne : q ≠ mach_verify.segprod.NOPOS) :
    ∃ l, ArithWindow ops.val cret k.val q.val l := by
  unfold mach_verify.segprod.restored_check at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := BeamcProofs.Ssa.add1_ok _ _ hi
  dsimp only at h
  obtain ⟨⟨i2, r⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  have start : (i2.val = k.val + 1 ∧ r = cret) ∨ (i2.val = k.val + 2 ∧ ops.val[k.val + 1]? = some (.MovRR r cret)) := by
    split at h2
    swap
    · cases Result.ok_injective h2
      exact .inl ⟨hiv, rfl⟩
    obtain ⟨mo, hmo, h2⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨d, hd, h2⟩ := (bind_eq_ok _ _ _).mp h2
    split at h2
    swap
    · cases Result.ok_injective h2
      exact .inl ⟨hiv, rfl⟩
    rename_i hdn
    obtain ⟨i3, hi3, h2⟩ := (bind_eq_ok _ _ _).mp h2
    cases Result.ok_injective h2
    have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
    refine .inr ⟨by omega, ?_⟩
    obtain ⟨hlt, eop⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
    rw [← hiv, List.getElem?_eq_getElem hlt, ← eop]
    have hdn : r ≠ core.num.U8.MAX := by simpa using hdn
    unfold mach_verify.segprod.move_of at hd
    cases mo with
    | MovRR dst src =>
      dsimp only at hd
      split at hd
      · rename_i e
        rw [e, Result.ok_injective hd]
      · exact absurd (Result.ok_injective hd).symm hdn
    | _ => exact absurd (Result.ok_injective hd).symm hdn
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨le, loads⟩ := restored_check_loads hi3
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi4v := BeamcProofs.Ssa.add1_ok _ _ hi4
  split at h
  · exact absurd (Result.ok_injective h).symm hne
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (Result.ok_injective h).symm hne
  rename_i hbt
  subst hbt
  obtain ⟨imm, hmo_eq, conv⟩ := isCmp_inv hb
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h).symm hne
  rename_i hn
  obtain rfl := Result.ok_injective h
  obtain ⟨hlt, eop⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
  obtain ⟨hlt1, eop1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo1
  have hj : ∃ l, mo1 = .Jcc .Eq l := by
    unfold mach_verify.segprod.eq_target at hi6
    cases mo1 with
    | Jcc cond l =>
      dsimp only at hi6
      obtain ⟨b1, hb1, hi6⟩ := (bind_eq_ok _ _ _).mp hi6
      cases b1 with
      | false => exact absurd (Result.ok_injective hi6).symm hn
      | true => rw [SegprodSound.cond_eq_true hb1]; exact ⟨l, rfl⟩
    | _ => exact absurd (Result.ok_injective hi6).symm hn
  obtain ⟨l, rfl⟩ := hj
  refine ⟨l, i2.val, r, imm, start, by omega, fun n h1 h2 => loads n h1 (by omega), ?_, conv, ?_⟩
  · rw [show i4.val - 1 = i3.val by omega, List.getElem?_eq_getElem hlt, ← eop, hmo_eq]
  · rw [List.getElem?_eq_getElem hlt1, ← eop1]

/-- **`arith_check` finds the call whose check it is**, and the window between them. -/
theorem arith_check_window {mf : BeamcCore.Mach.mach.PhysMachFunction} {cret : U8} {pos : Usize}
    (h : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) cret pos = ok true)
    (hlt : pos.val < mf.ops.val.length) :
    ∃ (k : Nat) (s : beamc_core.mach.RtSym) (n l : U32), mf.ops.val[k]? = some (.CallRt s n) ∧
      (s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul) ∧ ArithWindow mf.ops.val cret k pos.val l := by
  unfold mach_verify.segprod.arith_check at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · simp at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt1, eop⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hop
  have hat : mf.ops.val[i1.val]? = some op := by
    rw [eop, ← List.getElem?_eq_getElem hlt1]
    simp [alloc.vec.Vec.deref]
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl : q = pos := of_decide_eq_true (Result.ok_injective h)
    have hne : q ≠ mach_verify.segprod.NOPOS := by
      intro e
      have h1 : q.val = Usize.max := by rw [e]; unfold mach_verify.segprod.NOPOS; simp [core.num.Usize.MAX]
      have h2 : mf.ops.val.length ≤ Usize.max := mf.ops.property
      omega
    obtain ⟨l, w⟩ := restored_check_window hq hne
    have w : ArithWindow mf.ops.val cret i1.val q.val l := by simpa [alloc.vec.Vec.deref] using w
    unfold mach_verify.segprod.is_arith_call at hb
    cases op with
    | CallRt s n =>
      cases s <;> first
        | exact ⟨_, _, _, l, hat, .inl rfl, w⟩
        | exact ⟨_, _, _, l, hat, .inr (.inl rfl), w⟩
        | exact ⟨_, _, _, l, hat, .inr (.inr rfl), w⟩
        | simp at hb
    | _ => simp at hb

/-- **A folded check is a `Jcc Eq`.** -/
theorem arith_check_cond {mf : BeamcCore.Mach.mach.PhysMachFunction} {cret : U8} {pos : Usize}
    (h : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) cret pos = ok true) {cond : beamc_core.mach.Cond}
    {l : U32} (hat : mf.ops.val[pos.val]? = some (.Jcc cond l)) : cond = .Eq := by
  obtain ⟨_, _, _, l', -, -, _, _, _, -, -, -, -, -, h'⟩ := arith_check_window h (List.getElem?_eq_some_iff.mp hat).1
  rw [hat] at h'
  cases h'
  rfl

/-- **Past a folded check** the walk goes on at the next op; its label is the propagation block. -/
theorem past_check_cases {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    {l : U32} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.past_check p mf pos l = ok r) :
    (mach_verify.segprod.prop_block p mf l = ok true ∧ ∃ q : Usize, r = .Ok (.Goto q) ∧ q.val = pos.val + 1) ∨
      (mach_verify.segprod.prop_block p mf l = ok false ∧ r = .Err mach_verify.segprod.ERR_ARITH_CHECK) := by
  unfold mach_verify.segprod.past_check at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false => exact .inr ⟨hb, (Result.ok_injective h).symm⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    exact .inl ⟨hb, i, (Result.ok_injective h).symm, BeamcProofs.Ssa.add1_ok _ _ hi⟩

/-- It hands no step back. -/
theorem past_check_noStep {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    {l : U32} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.past_check p mf pos l = ok r) : ∀ k ws, r ≠ .Ok (.Step k ws) := by
  intro k ws e
  subst e
  rcases past_check_cases h with ⟨-, _, h, -⟩ | ⟨-, h⟩ <;> cases h

/-- **`one_op` on a `Jcc`**: the folded check of an arithmetic call, where the walk goes on and nothing is pushed, or
`jcc`. -/
theorem one_op_jcc_split {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    (p' = p ∧ ar' = ar ∧ sp' = sp ∧ onPath' = onPath ∧ first' = first ∧ prev' = prev ∧ sub' = sub ∧
      mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) p.ri.cret pos = ok true ∧
      mach_verify.segprod.past_check p mf pos l = ok r) ∨
    (p' = p ∧ ar' = ar ∧ sp' = sp ∧ onPath' = onPath ∧ first' = first ∧ prev' = prev ∧ sub' = sub ∧
      2 ≤ pos.val ∧ p.resolver_pos.val = pos.val - 2 ∧
      mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true ∧
      ∃ i1, pos + 1#usize = ok i1 ∧ r = .Ok (.Goto i1)) ∨
    (mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub = ok (r, p', ar', first', prev', sub') ∧
      sp' = sp ∧ onPath' = onPath) := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, hr⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    split at h
    · rename_i hge
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hrp
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1 with
        | true =>
          rw [if_pos rfl] at h
          obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          have hpos2 : 2 ≤ pos.val := by scalar_tac
          have hrpv : p.resolver_pos.val = pos.val - 2 := by
            have h1 : p.resolver_pos = i := hrp
            have a := UScalar.sub_equiv pos 2#usize
            rw [hi] at a; simp at a
            rw [h1]; omega
          exact .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpos2, hrpv,
            by rwa [hrp], i1, hi1, rfl⟩)
        | false =>
          rw [if_neg Bool.false_ne_true] at h
          obtain ⟨⟨r1, p1, ar1, f1, v1, s1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          exact .inr (.inr ⟨h1, rfl, rfl⟩)
      · obtain ⟨⟨r1, p1, ar1, f1, v1, s1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        exact .inr (.inr ⟨h1, rfl, rfl⟩)
    · obtain ⟨⟨r1, p1, ar1, f1, v1, s1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
      exact .inr (.inr ⟨h1, rfl, rfl⟩)

/-- **`one_op` on a `Jcc` that pushed a step is `jcc`**: a folded arithmetic check pushes none. -/
theorem one_op_jcc_pushed {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (lt : p.steps.val.length < p'.steps.val.length) :
    mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub = ok (r, p', ar', first', prev', sub') ∧
      sp' = sp ∧ onPath' = onPath := by
  rcases one_op_jcc_split h with ⟨hp, -⟩ | ⟨hp, -⟩ | h
  · rw [hp] at lt
    omega
  · rw [hp] at lt
    omega
  · exact h

/-- **`one_op` on a folded arithmetic check** changes nothing and goes on. -/
theorem one_op_jcc_arith {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (hc : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) p.ri.cret pos = ok true) :
    p' = p ∧ sp' = sp ∧ mach_verify.segprod.past_check p mf pos l = ok r := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  rw [hc] at h
  simp only [Std.bind_ok, ↓reduceIte] at h
  obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -, rfl, -⟩ := e
  exact ⟨rfl, rfl, hr⟩

set_option maxHeartbeats 800000 in
/-- **What `resolver_handler_call_at p mf rpos = ok true` guarantees** (cold-trampoline form):
`ops[rpos + 1]` is `CmpRI p.ri.cret 0`, `ops[rpos + 2]` is `Jcc Eq l_rerr` (`l_rerr ≠ NONE`) branching
to the cold trampoline `MovRI r0, TERM_THE_NON_VALUE; Jmp l_chk`, `ops[rpos + 3]` is `CallInd cret`,
`ops[rpos + 4]` is `Label l_chk`, `ops[rpos + 5]` is `CmpRI cret, TERM_THE_NON_VALUE`, and
`ops[rpos + 6]` is `Jcc Eq h1` where `h1 ≠ NONE`, `prop_block p mf h1 = ok false`, and
`stub_at p mf h1 = ok none`. -/
private theorem resolver_handler_call_spec_aux {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true) :
    mf.ops.val[rpos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      ∃ l_rerr l_chk h1,
        l_rerr ≠ opt_verify.seg.NONE ∧
        l_chk ≠ opt_verify.seg.NONE ∧
        h1 ≠ opt_verify.seg.NONE ∧
        mf.ops.val[rpos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
        (∃ sp, mf.ops.val[rpos.val + 3]? = some (.CallInd p.ri.cret sp)) ∧
        mf.ops.val[rpos.val + 4]? = some (.Label l_chk) ∧
        (∃ imm, mf.ops.val[rpos.val + 5]? = some (.CmpRI p.ri.cret imm) ∧
          IScalar.hcast .U64 (IScalar.cast .I64 imm) = abi.TERM_THE_NON_VALUE) ∧
        mf.ops.val[rpos.val + 6]? = some (.Jcc .Eq h1) ∧
        mach_verify.segprod.prop_block p mf h1 = ok false ∧
        mach_verify.segprod.stub_at p mf h1 = ok none ∧
        mach_verify.segprod.stub_at p mf l_rerr = ok none ∧
        mach_verify.segprod.cut_of p l_rerr = ok opt_verify.seg.NONE ∧
        mach_verify.segprod.cut_of p l_chk = ok opt_verify.seg.NONE := by
  unfold mach_verify.segprod.resolver_handler_call_at at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  · rename_i hlt
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo_get : mf.ops.val[rpos.val + 1]? = some mo := by
      rw [alloc.vec.Vec.index_slice_index] at hmo
      obtain ⟨hlt1, eop1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
      have a := UScalar.add_equiv rpos 1#usize
      rw [hi2] at a; simp at a
      rw [show rpos.val + 1 = i2.val by omega]
      change mf.ops.slice.val[i2.val]? = some mo
      rw [List.getElem?_eq_getElem hlt1, ← eop1]
    obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo1_get : mf.ops.val[rpos.val + 2]? = some mo1 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo1
      obtain ⟨hlt2, eop2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo1
      have a := UScalar.add_equiv rpos 2#usize
      rw [hi3] at a; simp at a
      rw [show rpos.val + 2 = i3.val by omega]
      change mf.ops.slice.val[i3.val]? = some mo1
      rw [List.getElem?_eq_getElem hlt2, ← eop2]
    obtain ⟨l_rerr, hl_rerr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo2_get : mf.ops.val[rpos.val + 3]? = some mo2 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo2
      obtain ⟨hlt3, eop3⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo2
      have a := UScalar.add_equiv rpos 3#usize
      rw [hi4] at a; simp at a
      rw [show rpos.val + 3 = i4.val by omega]
      change mf.ops.slice.val[i4.val]? = some mo2
      rw [List.getElem?_eq_getElem hlt3, ← eop3]
    obtain ⟨⟨p2, call_ok⟩, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo3_get : mf.ops.val[rpos.val + 4]? = some mo3 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo3
      obtain ⟨hlt4, eop4⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo3
      have a := UScalar.add_equiv rpos 4#usize
      rw [hi5] at a; simp at a
      rw [show rpos.val + 4 = i5.val by omega]
      change mf.ops.slice.val[i5.val]? = some mo3
      rw [List.getElem?_eq_getElem hlt4, ← eop4]
    obtain ⟨l_chk, hl_chk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo4_get : mf.ops.val[rpos.val + 5]? = some mo4 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo4
      obtain ⟨hlt5, eop5⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo4
      have a := UScalar.add_equiv rpos 5#usize
      rw [hi6] at a; simp at a
      rw [show rpos.val + 5 = i6.val by omega]
      change mf.ops.slice.val[i6.val]? = some mo4
      rw [List.getElem?_eq_getElem hlt5, ← eop5]
    obtain ⟨⟨p3, cmp1_ok⟩, hcmp1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo5, hmo5, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmo5_get : mf.ops.val[rpos.val + 6]? = some mo5 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo5
      obtain ⟨hlt6, eop6⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo5
      have a := UScalar.add_equiv rpos 6#usize
      rw [hi] at a; simp at a
      rw [show rpos.val + 6 = i.val by omega]
      change mf.ops.slice.val[i.val]? = some mo5
      rw [List.getElem?_eq_getElem hlt6, ← eop6]
    obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨p4, tramp_ok⟩, htramp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨not_stub, hns, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨rerr_not_stub, hrns, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h; swap; · cases Result.ok_injective h
    rename_i hcmp0t
    split at h; swap; · cases Result.ok_injective h
    rename_i hcallt
    split at h; swap; · cases Result.ok_injective h
    rename_i hcmp1t
    split at h; swap; · cases Result.ok_injective h
    rename_i htrampt
    split at h; swap; · cases Result.ok_injective h
    rename_i hne_none
    split at h; swap; · cases Result.ok_injective h
    rename_i hi7_none
    split at h; swap; · cases Result.ok_injective h
    rename_i hi8_none
    split at h; swap; · cases Result.ok_injective h
    rename_i hi9_none
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · cases Result.ok_injective h
    · rename_i hnb
      split at h; swap; · cases Result.ok_injective h
      rename_i hnst
      have hrnst : rerr_not_stub = true := Result.ok_injective h
      have hp1 : p1 = p := by
        cases mo <;> simp only at hcmp0 <;> first | (cases Result.ok_injective hcmp0; rfl) | (
          obtain ⟨_, _, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
          cases Result.ok_injective hcmp0; rfl)
      have hp2 : p2 = p1 := by
        cases mo2 <;> cases Result.ok_injective hcall <;> rfl
      have hp3 : p3 = p2 := by
        cases mo4 <;> simp only at hcmp1 <;> first | (cases Result.ok_injective hcmp1; rfl) | (
          obtain ⟨_, _, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
          cases Result.ok_injective hcmp1; rfl)
      have hp3p : p3 = p := hp3.trans (hp2.trans hp1)
      have htramp_eq : tramp_ok = true := by simpa using htrampt
      have hp4 : p4 = p := by
        have hp4_p3 : p4 = p3 := by
          rw [htramp_eq] at htramp
          split at htramp
          · split at htramp
            · obtain ⟨_, _, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
              obtain ⟨⟨r, b'⟩, hrb, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
              have hpe := Result.ok_injective htramp
              have hp4e : p4 = { p3 with ri := r } := (Prod.mk.inj hpe).1.symm
              have hr : r = p3.ri := by
                split at hrb
                · obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  split at hrb
                  · obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                    split at hrb
                    · obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      obtain ⟨mo6, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      obtain ⟨⟨r1, _⟩, hr1, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      obtain ⟨_, _, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                      have hre : r = r1 := (Prod.mk.inj (Result.ok_injective hrb)).1.symm
                      have hr1e : r1 = p3.ri := by
                        cases mo6 <;> simp only at hr1 <;> first
                          | (exact (Prod.mk.inj (Result.ok_injective hr1)).1.symm)
                          | (obtain ⟨_, _, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
                             obtain ⟨_, _, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
                             exact (Prod.mk.inj (Result.ok_injective hr1)).1.symm)
                      exact hre.trans hr1e
                    · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
                  · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
                · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
              rw [hp4e, hr]
            · cases Result.ok_injective htramp
          · cases Result.ok_injective htramp
        exact hp4_p3.trans hp3p
      have htramp_ne : l_rerr ≠ opt_verify.seg.NONE ∧ l_chk ≠ opt_verify.seg.NONE := by
        rw [htramp_eq] at htramp
        split at htramp
        · rename_i hlr
          split at htramp
          · rename_i hlc
            exact ⟨by simpa [bne_iff_ne] using hlr, by simpa [bne_iff_ne] using hlc⟩
          · have e := Result.ok_injective htramp; simp at e
        · have e := Result.ok_injective htramp; simp at e
      have hcmp0_eq : mo = .CmpRI p.ri.cret 0#i32 := by
        cases mo <;> simp only at hcmp0
        all_goals try (have := Result.ok_injective hcmp0; simp only [Prod.mk.injEq] at this; exact absurd this.2 (by simp [hcmp0t]))
        rename_i a imm
        obtain ⟨b0, hb0, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
        have heq := Result.ok_injective hcmp0
        simp only [Prod.mk.injEq] at heq
        have hb0t : b0 = true := heq.2.trans (by simpa using hcmp0t)
        rw [hb0t] at hb0
        split at hb0
        · rename_i ha
          have hi0 : imm = 0#i32 := by simpa using Result.ok_injective hb0
          rw [ha, hi0]
        · cases Result.ok_injective hb0
      have hcall_eq : ∃ sp, mo2 = .CallInd p.ri.cret sp := by
        cases mo2 with
        | CallInd reg sp =>
          simp only at hcall
          have e := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at e
          have hr : reg = p1.ri.cret := by simpa [hcallt] using e.2
          exact ⟨sp, by rw [hr, hp1]⟩
        | _ =>
          simp only at hcall
          have := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at this
          exact absurd this.2 (by simp [hcallt])
      have hlbl_eq : mo3 = .Label l_chk := by
        cases mo3 <;> simp only at hl_chk
        all_goals try (have e := Result.ok_injective hl_chk; exact absurd e.symm htramp_ne.2)
        exact congrArg _ (Result.ok_injective hl_chk)
      have hcmp1_eq : ∃ imm, mo4 = .CmpRI p.ri.cret imm ∧
          IScalar.hcast .U64 (IScalar.cast .I64 imm) = abi.TERM_THE_NON_VALUE := by
        cases mo4 <;> simp only at hcmp1
        all_goals try (have := Result.ok_injective hcmp1; simp only [Prod.mk.injEq] at this; exact absurd this.2 (by simp [hcmp1t]))
        rename_i a imm
        obtain ⟨b1, hb1, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
        have heq := Result.ok_injective hcmp1
        simp only [Prod.mk.injEq] at heq
        have hb1t : b1 = true := heq.2.trans (by simpa using hcmp1t)
        rw [hb1t] at hb1
        split at hb1
        · rename_i ha
          obtain ⟨c1, hc1, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
          obtain ⟨c2, hc2, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
          have hce : c2 = abi.TERM_THE_NON_VALUE := by simpa using Result.ok_injective hb1
          refine ⟨imm, by rw [ha, hp2, hp1], ?_⟩
          simp only [lift] at hc1 hc2
          have h1 : IScalar.cast .I64 imm = c1 := Result.ok_injective hc1
          have h2 : IScalar.hcast .U64 c1 = c2 := Result.ok_injective hc2
          rw [h1, h2, hce]
        · cases Result.ok_injective hb1
      have hne : h1 ≠ opt_verify.seg.NONE := by
        intro heq; subst heq; simp at hne_none
      have hjcc_rerr : mo1 = .Jcc .Eq l_rerr := by
        cases mo1 <;> simp only at hl_rerr
        all_goals try (have := Result.ok_injective hl_rerr; exact absurd this.symm htramp_ne.1)
        rename_i c lbl
        cases c <;> simp only at hl_rerr
        all_goals try (have := Result.ok_injective hl_rerr; exact absurd this.symm htramp_ne.1)
        have := Result.ok_injective hl_rerr
        subst this; rfl
      have hjcc_h1 : mo5 = .Jcc .Eq h1 := by
        cases mo5 <;> simp only at hh1
        all_goals try (have := Result.ok_injective hh1; exact absurd this.symm hne)
        rename_i c lbl
        cases c <;> simp only at hh1
        all_goals try (have := Result.ok_injective hh1; exact absurd this.symm hne)
        have := Result.ok_injective hh1
        subst this; rfl
      have hbf : b = false := by cases b; rfl; exact absurd rfl hnb
      have ho_none : o = none := by
        cases o with
        | none => rfl
        | some _ => simp only at hns; cases Result.ok_injective hns; cases hnst
      have ho1_none : o1 = none := by
        cases o1 with
        | none => rfl
        | some _ => simp only at hrns; cases Result.ok_injective hrns; cases hrnst
      rw [hcmp0_eq] at hmo_get
      rw [hjcc_rerr] at hmo1_get
      rw [hlbl_eq] at hmo3_get
      rw [hjcc_h1] at hmo5_get
      rw [hbf] at hb
      rw [hp4] at hb
      rw [ho_none] at ho
      rw [hp4] at ho
      rw [ho1_none] at ho1
      rw [hp4] at ho1
      rw [hp4, hi8_none] at hi8
      rw [hp4, hi9_none] at hi9
      exact ⟨hmo_get, l_rerr, l_chk, h1, htramp_ne.1, htramp_ne.2, hne, hmo1_get,
        by obtain ⟨sp, hsp⟩ := hcall_eq; rw [hsp] at hmo2_get; exact ⟨sp, hmo2_get⟩,
        hmo3_get,
        by obtain ⟨imm, himm, hnv⟩ := hcmp1_eq; rw [himm] at hmo4_get; exact ⟨imm, hmo4_get, hnv⟩,
        hmo5_get, hb, ho, ho1, hi8, hi9⟩

theorem resolver_handler_call_spec_tramp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true) :
    mf.ops.val[rpos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      ∃ l_rerr l_chk h1,
        l_rerr ≠ opt_verify.seg.NONE ∧
        l_chk ≠ opt_verify.seg.NONE ∧
        h1 ≠ opt_verify.seg.NONE ∧
        mf.ops.val[rpos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
        (∃ sp, mf.ops.val[rpos.val + 3]? = some (.CallInd p.ri.cret sp)) ∧
        mf.ops.val[rpos.val + 4]? = some (.Label l_chk) ∧
        (∃ imm, mf.ops.val[rpos.val + 5]? = some (.CmpRI p.ri.cret imm) ∧
          IScalar.hcast .U64 (IScalar.cast .I64 imm) = abi.TERM_THE_NON_VALUE) ∧
        mf.ops.val[rpos.val + 6]? = some (.Jcc .Eq h1) ∧
        mach_verify.segprod.prop_block p mf h1 = ok false ∧
        mach_verify.segprod.stub_at p mf h1 = ok none := by
  obtain ⟨hcmp0, l_rerr, l_chk, h1, hlr, hlc, hh1, hj1, hci, hlbl, hcmp1, hj2, hpb, hst, -, -, -⟩ :=
    resolver_handler_call_spec_aux h
  exact ⟨hcmp0, l_rerr, l_chk, h1, hlr, hlc, hh1, hj1, hci, hlbl, hcmp1, hj2, hpb, hst⟩

/-- `resolver_handler_call_at` guarantees neither cold-trampoline label `l_rerr` nor `l_chk` is a cut,
and `l_rerr` is not a cold stub. -/
theorem resolver_handler_call_not_cut_stub {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true) :
    ∃ l_rerr l_chk,
      mf.ops.val[rpos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
      mf.ops.val[rpos.val + 4]? = some (.Label l_chk) ∧
      mach_verify.segprod.stub_at p mf l_rerr = ok none ∧
      mach_verify.segprod.cut_of p l_rerr = ok opt_verify.seg.NONE ∧
      mach_verify.segprod.cut_of p l_chk = ok opt_verify.seg.NONE := by
  obtain ⟨-, l_rerr, l_chk, -, -, -, -, hj1, -, hlbl, -, -, -, -, hrns, hrc, hcc⟩ :=
    resolver_handler_call_spec_aux h
  exact ⟨l_rerr, l_chk, hj1, hlbl, hrns, hrc, hcc⟩

/-- **What `resolver_handler_call_at p mf rpos = ok true` guarantees**: `ops[rpos + 1]` is `CmpRI p.ri.cret 0`,
`ops[rpos + 2]` is `Jcc Eq l_rerr` where `l_rerr ≠ NONE`, and `ops[rpos + 6]` is `Jcc Eq h1` where `h1 ≠ NONE`,
`prop_block p mf h1 = ok false`, and `stub_at p mf h1 = ok none`. -/
theorem resolver_handler_call_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true) :
    mf.ops.val[rpos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      ∃ l_rerr h1, l_rerr ≠ opt_verify.seg.NONE ∧ h1 ≠ opt_verify.seg.NONE ∧
        mf.ops.val[rpos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
        mf.ops.val[rpos.val + 6]? = some (.Jcc .Eq h1) ∧
        mach_verify.segprod.prop_block p mf h1 = ok false ∧
        mach_verify.segprod.stub_at p mf h1 = ok none := by
  obtain ⟨hcmp0, l_rerr, _, h1, hlr, _, hh1, hj1, -, -, -, hj2, hpb, hst⟩ := resolver_handler_call_spec_tramp h
  exact ⟨hcmp0, l_rerr, h1, hlr, hh1, hj1, hj2, hpb, hst⟩

/-- **`one_op` on a `Jcc` that is neither a folded arithmetic check nor an absorbed handler-call check is `jcc`.** -/
theorem one_op_jcc_plain {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (hc : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) p.ri.cret pos ≠ ok true)
    (hnh : ¬(2 ≤ pos.val ∧ p.resolver_pos.val = pos.val - 2 ∧
      mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true)) :
    mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub = ok (r, p', ar', first', prev', sub') ∧
      sp' = sp ∧ onPath' = onPath := by
  rcases one_op_jcc_split h with ⟨-, -, -, -, -, -, -, h1, -⟩ | ⟨-, -, -, -, -, -, -, h2, hrp, hrh, -⟩ | h
  · exact absurd h1 hc
  · exact absurd ⟨h2, hrp, hrh⟩ hnh
  · exact h

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ | ⟨h1, rfl, rfl⟩
  · exact Ext.refl _
  · exact Ext.refl _
  · exact jcc_ext h1

set_option maxHeartbeats 1000000 in
theorem one_op_ext_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 3000000 in
/-- **`packed_export_call`** never modifies the producer. -/
theorem packed_export_call_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) : Ext p p' := by
  unfold mach_verify.segprod.packed_export_call at h
  ext_auto

set_option maxHeartbeats 3000000 in
theorem one_op_ext_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    ext_auto
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; ext_leaf
      | some k =>
        dsimp only at h
        rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨m, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i4, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨f, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i6, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨n, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
        cases b
        · rw [if_neg Bool.false_ne_true] at h
          ext_auto
          cases Result.ok_injective h
          exact (Ext.resolvedPos _ _ _).trans (packed_export_call_ext hx)
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            ext_leaf
          · rw [if_pos rfl] at h
            rw [bind_eq_ok] at h; obtain ⟨i9, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨r0, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨⟨ws, ar1⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨⟨roots, ar2⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
            cases b2
            · rw [if_neg Bool.false_ne_true] at h
              rw [bind_eq_ok] at h; obtain ⟨b3, -, h⟩ := h
              cases b3
              · rw [if_neg Bool.false_ne_true] at h
                ext_leaf
              · rw [if_pos rfl] at h
                ext_auto
            · rw [if_pos rfl] at h
              ext_auto
    · rw [if_neg h2] at h
      ext_auto

set_option maxHeartbeats 3000000 in
theorem one_op_ext_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  cases x0 with
  | ApplyMfa =>
    exact (one_op_applyMfa h).1.elim
      (fun h => apply_mfa_tail_ext h.2.2)
      (fun h => h.elim (fun h => apply_handler_call_ext h.2.2.1) fun h => apply_mfa_call_ext h.2.1)
  | ApplyFun =>
    exact (one_op_applyFun h).1.elim
      (fun h => apply_mfa_tail_ext h.2)
      (fun h => apply_mfa_call_ext h.2.1)
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ext_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ext_auto

/-- **`one_op`** extends the producer: whatever op it translates, the steps already pushed are
kept (up to `next` and a branch's arms), and so are the register conventions, label and cut
tables and the frame. -/
theorem one_op_ext {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Ext p p' := by
  cases op
  · exact one_op_ext_Label h
  · exact one_op_ext_MovRR h
  · exact one_op_ext_MovRI h
  · exact one_op_ext_Load h
  · exact one_op_ext_Store h
  · exact one_op_ext_Lea h
  · exact one_op_ext_AluRR h
  · exact one_op_ext_AluRI h
  · exact one_op_ext_MulOvf h
  · exact one_op_ext_Shift h
  · exact one_op_ext_CmpRR h
  · exact one_op_ext_CmpRI h
  · exact one_op_ext_SetCC h
  · exact one_op_ext_Jmp h
  · exact one_op_ext_Jcc h
  · exact one_op_ext_DivRem h
  · exact one_op_ext_CallFunc h
  · exact one_op_ext_CallRt h
  · exact one_op_ext_TailJmpFunc h
  · exact one_op_ext_GrowStack h
  · exact one_op_ext_FrameEnter h
  · exact one_op_ext_FrameExit h
  · exact one_op_ext_Ret h
  · exact one_op_ext_Trap h
  · exact one_op_ext_LeaSym h
  · exact one_op_ext_PrimDesc h
  · exact one_op_ext_CallInd h
  · exact one_op_ext_TailJmpInd h
  · exact one_op_ext_LoadIdx h
  · exact one_op_ext_Bswap h
  · exact one_op_ext_RorRI h
  · exact one_op_ext_FloatBin h
  · exact one_op_ext_FloatSqrt h
  · exact one_op_ext_FloatNeg h
  · exact one_op_ext_IntToFloat h
  · exact one_op_ext_FloatToInt h
  · exact one_op_ext_FloatCmp h

end BeamcProofs.CertCheck.SegprodTrace
