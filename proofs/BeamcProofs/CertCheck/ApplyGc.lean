import BeamcProofs.CertCheck.GcStable
import BeamcProofs.CertCheck.SubstState
import BeamcProofs.CertCheck.LiveStep

/-!
# What `gc_boundary` leaves in the registers (the checker side of a collection)

`gc_boundary`'s register loop (loop 2, `reg_keeps`): every register keeps its register id; its
node is either kept (`Keep`: an entry word `Csr(r)` still in `r` with no home slot, a root holding
a term value or an immediate, a `saved` location holding a GC-stable word) or a new `Fresh`.
The fact filter (`gc_filter_facts`) keeps only tags / terms / sizes of held nodes.
-/

namespace BeamcProofs.CertCheck.ApplyGc
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.GcStable (gc_stable_sound ubOf)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState
abbrev Loc := opt_verify.seg.Loc

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The unboxed lanes of a checker state (`gc_stable … st.unboxed`). -/
abbrev ubS (st : MState) : Nat → Bool := ubOf (alloc.vec.Vec.deref st.unboxed)

/-! ## Node facts -/

theorem isValue_of {ar : Arena} {x : U32} (h : certcheck_mach.is_value_node ar x = ok true) :
    ∃ w, (wArena ar)[x.val]? = some w ∧ isValueNode w = true := by
  unfold certcheck_mach.is_value_node at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n <;> (try simp at h) <;>
    exact ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, rfl⟩

/-- `is_term_value` accepts only value nodes. -/
theorem termValue_of {ar : Arena} {st : MState} {x : U32}
    (h : certcheck_mach.is_term_value ar st x = ok true) :
    ∃ w, (wArena ar)[x.val]? = some w ∧ isValueNode w = true := by
  unfold certcheck_mach.is_term_value at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n <;> (try simp at h) <;>
    exact ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, rfl⟩

/-- **The node of a term value**, as `is_term_value` reads it: the leaf of a value in the state's `terms`, a term
constant, or an operation whose result is a term. -/
def TermVal (ar : Arena) (terms : List U32) (x : U32) : Prop :=
  ∃ n, ar.nodes.val[x.val]? = some n ∧ match n with
    | .Val _ => x ∈ terms
    | .Int _ | .AtomC _ | .NilC | .FloatC _ | .LitC _ => True
    | .Op op _ _ => certcheck_mach.term_result_op op = ok true
    | _ => False

theorem TermVal.mono {ar ar' : Arena} {terms : List U32} {x : U32} (pre : ar.nodes.val <+: ar'.nodes.val)
    (h : TermVal ar terms x) : TermVal ar' terms x := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn, h⟩

theorem termVal_of {ar : Arena} {st : MState} {x : U32}
    (h : certcheck_mach.is_term_value ar st x = ok true) : TermVal ar st.terms.val x := by
  unfold certcheck_mach.is_term_value at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨n, BeamcProofs.CertCheck.ArenaFacts.get_ok hg, ?_⟩
  cases n
  case Val u =>
    show x ∈ st.terms.val
    rw [← BeamcProofs.Ssa.deref_val]
    exact BeamcProofs.CertCheck.Region.contains_mem h
  case Op op a b => exact h
  all_goals first | exact True.intro | (simp at h)

/-- A `csr_leaf` other than `NONE` is an entry-word leaf `Csr(k)`. -/
theorem csrLeaf_ne {ar : Arena} {v c : U32} (h : certcheck_mach.csr_leaf ar v = ok c)
    (hne : c ≠ ssa_sym.sym.NONE) :
    ∃ k, (wArena ar)[v.val]? = some (.Csr k) ∧ c = UScalar.cast .U32 k := by
  unfold certcheck_mach.csr_leaf at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n <;> (try (dsimp only at h)) <;>
    (try (have e := Result.ok_injective h; subst e; exact absurd rfl hne))
  rename_i k
  exact ⟨k, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, (Result.ok_injective h).symm⟩

theorem ne_reg_false {a c : U32}
    (h : core.cmp.PartialEq.ne.trait_default opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc
      (.Reg a) (.Reg c) = ok false) : a = c := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, read_discriminant,
    opt_verify.seg.Loc.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift] at h
  exact h

/-- A leaf without children that is neither a value node nor a read leaf nor an entry word is
stable. -/
theorem stable_leaf {A : WArena} {ep x : Nat} {w : WNode} (hw : A[x]? = some w) (hk : kidsW w = [])
    (hv : isValueNode w = false) (hr : isReadLeaf w = false)
    (he : epOK ep w = true := by first | rfl | decide)
    (hc : isCsr w = false := by first | rfl | decide) : Stable A ep ub x := by
  intro y hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w', hw', -, k, hk', -⟩, -⟩
  · exact ⟨w, hw, .inl hv, hr, he, hc⟩
  · rw [hw] at hw'; cases hw'; rw [hk] at hk'; cases hk'

theorem isImm_node {ar : Arena} {x : U32} (h : certcheck_mach.is_immediate_word ar x = ok true) :
    ∃ c, (wArena ar)[x.val]? = some (.Imm c) ∧ c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED := by
  unfold certcheck_mach.is_immediate_word at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n with
  | Imm c =>
    refine ⟨c, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, ?_⟩
    simp only [lift, bind_ok] at h
    have := Result.ok_injective h
    simpa using this
  | _ => simp at h

theorem isImm_stable {ar : Arena} {ep : Nat} {x : U32}
    (h : certcheck_mach.is_immediate_word ar x = ok true) : Stable (wArena ar) ep ub x.val := by
  obtain ⟨c, hc, -⟩ := isImm_node h
  exact stable_leaf hc rfl rfl rfl

/-- A node stable in a prefix is stable in the longer arena. -/
theorem Stable.up {A A' : WArena} (pre : A <+: A') {ep x : Nat} (h : Stable A ep ub x) :
    Stable A' ep ub x := by
  have reach : ∀ y, Reaches A' x y → Reaches A x y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail hr hk ih =>
      rename_i b c
      obtain ⟨w', hw', nv, k, hk, rfl⟩ := hk
      obtain ⟨w, hw, -, -, -, -⟩ := h b ih
      have e : w = w' := by
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw
        rw [this] at hw'; exact Option.some.inj hw'
      exact .tail ih ⟨w', e ▸ hw, nv, k, hk, rfl⟩
  intro y hy
  obtain ⟨w, hw, hv, hr, he, hc⟩ := h y (reach y hy)
  exact ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, hv, hr, he, hc⟩

/-- A node stable in a longer well-formed arena is stable in a prefix that holds it. -/
theorem Stable.down {A A' : WArena} (pre : A <+: A') (wf : BeamcProofs.SsaSym.W.Arena.WF A')
    {ep x : Nat} (hx : x < A.length) (h : Stable A' ep ub x) : Stable A ep ub x := by
  intro y hy
  have hy' := Reaches.of_prefix pre hy
  have hyl : y < A.length := lt_of_le_of_lt (BeamcProofs.CertCheck.LiveStep.Reaches.le wf hy') hx
  obtain ⟨w, hw, hv, hr, he, hc⟩ := h y hy'
  rw [BeamcProofs.CertCheck.Extend.old_at pre hyl] at hw
  exact ⟨w, hw, hv, hr, he, hc⟩

/-! ## A CSR's home slot -/

/-- `csr_home_slot` reads only `csr_homes`. -/
theorem csr_home_slot_congr {st st' : MState} (h : st.csr_homes = st'.csr_homes) (r : U32)
    (en : Bool) : certcheck_mach.csr_home_slot st r en = certcheck_mach.csr_home_slot st' r en := by
  unfold certcheck_mach.csr_home_slot certcheck_mach.csr_home_slot_loop
  simp only [certcheck_mach.csr_home_slot_loop.body, h]

/-- A home slot other than `NONE` is the second component of a `csr_homes` entry. -/
theorem csr_home_slot_mem {st : MState} {r : U32} {en : Bool} {a : U32}
    (h : certcheck_mach.csr_home_slot st r en = ok a) (hne : a ≠ ssa_sym.sym.NONE) :
    ∃ r', (r', a) ∈ st.csr_homes.val := by
  unfold certcheck_mach.csr_home_slot at h
  split at h
  · unfold certcheck_mach.csr_home_slot_loop at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (y : U32 × Usize) => certcheck_mach.csr_home_slot_loop.body st r y.1 y.2)
      (fun (y : U32 × Usize) => y.1 ≠ ssa_sym.sym.NONE → ∃ r', (r', y.1) ∈ st.csr_homes.val)
      (fun o => o ≠ ssa_sym.sym.NONE → ∃ r', (r', o) ∈ st.csr_homes.val) ?_ ?_ _ _
      (fun h => absurd rfl h) h hne
    · rintro ⟨o, i⟩ y' inv step
      unfold certcheck_mach.csr_home_slot_loop.body at step
      try dsimp only at step inv
      split at step
      · obtain ⟨⟨a1, a2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
        split at ho1
        · okc ho1
          intro _
          exact ⟨a1, by rw [he]; exact List.getElem_mem hl⟩
        · okc ho1; exact inv
      · okc step
    · rintro ⟨o, i⟩ y' inv step
      unfold certcheck_mach.csr_home_slot_loop.body at step
      try dsimp only at step inv
      split at step
      · obtain ⟨⟨a1, a2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact inv
  · okc h; exact absurd rfl hne

/-! ## The register loop -/

/-- `r`'s entry word has no home slot at this collection (`csr_home_slot … = NONE`). -/
def HomeNone (st : MState) (r : U32) (en : Bool) : Prop :=
  certcheck_mach.csr_home_slot st r en = ok ssa_sym.sym.NONE

/-- Why a register keeps its node (`reg_keeps`, #1754): an entry word `Csr(r)` still in `r` with
no home slot; a root holding a value node (`is_term_value`) or an immediate word; a `saved`
location (`kept` and the CSRs) that is no root, holding a GC-stable word. -/
def Keep (ar : Arena) (ep : Nat) (st : MState) (en : Bool) (roots saved : Slice Loc)
    (e : U32 × U32) : Prop :=
  (∃ k, (wArena ar)[e.2.val]? = some (.Csr k) ∧ e.1 = UScalar.cast .U32 k ∧ HomeNone st e.1 en ∧
    certcheck_mach.loc_in saved (.Reg e.1) = ok true) ∨
  (certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
    ∃ w, (wArena ar)[e.2.val]? = some w ∧ isValueNode w = true ∧ TermVal ar st.terms.val e.2) ∨
  (certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
    ∃ c, (wArena ar)[e.2.val]? = some (.Imm c) ∧ c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) ∨
  (certcheck_mach.loc_in saved (.Reg e.1) = ok true ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok false ∧
    Stable (wArena ar) ep (ubS st) e.2.val)

theorem Keep.mono {ar ar' : Arena} {ep : Nat} {st : MState} {en : Bool} {roots saved : Slice Loc}
    {e : U32 × U32} (pre : ar.nodes.val <+: ar'.nodes.val) (h : Keep ar ep st en roots saved e) :
    Keep ar' ep st en roots saved e := by
  have preW := BeamcProofs.CertCheck.Coh.wArena_prefix pre
  rcases h with ⟨k, hk, h1, h2⟩ | ⟨hl, w, hw, hv, ht⟩ | ⟨hl, c, hc, hi⟩ | ⟨hl, hn, hs⟩
  · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hk, h1, h2⟩
  · exact .inr (.inl ⟨hl, w, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, hv, ht.mono pre⟩)
  · exact .inr (.inr (.inl ⟨hl, c, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hc, hi⟩))
  · exact .inr (.inr (.inr ⟨hl, hn, Stable.up preW hs⟩))

/-- `Keep` reads only the state's `csr_homes`, `unboxed` and `terms`. -/
theorem Keep.congr {ar : Arena} {ep : Nat} {st st' : MState} {en : Bool} {roots saved : Slice Loc}
    {e : U32 × U32} (hh : st.csr_homes = st'.csr_homes) (hu : st.unboxed = st'.unboxed)
    (ht : st.terms = st'.terms) (h : Keep ar ep st en roots saved e) : Keep ar ep st' en roots saved e := by
  rcases h with ⟨k, hk, h1, h2, h3⟩ | h | h | ⟨hl, hn, hs⟩
  · refine .inl ⟨k, hk, h1, ?_, h3⟩
    unfold HomeNone at h2 ⊢
    rw [← csr_home_slot_congr hh]; exact h2
  · rw [ht] at h; exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨hl, hn, ?_⟩))
    unfold ubS; rw [← hu]; exact hs

/-- **`reg_keeps` keeps only `Keep` registers** (and only reads the arena). -/
theorem regKeeps_spec {ar ar1 : Arena} {st : MState} {roots saved : Slice Loc} {r v ep : U32}
    {en b : Bool}
    (h : certcheck_mach.reg_keeps ar st roots saved (.Reg r) v ep en = ok (b, ar1)) :
    ar1 = ar ∧ (b = true → Keep ar ep.val st en roots saved (r, v)) := by
  unfold certcheck_mach.reg_keeps at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hne
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨rfl, fun hb => ?_⟩
    subst hb
    have hne' : c ≠ ssa_sym.sym.NONE := by simpa using hne
    obtain ⟨k, hk, hck⟩ := csrLeaf_ne hc hne'
    unfold certcheck_mach.csr_leaf_kept at hb1
    obtain ⟨bn, hbn, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
    split at hb1
    · okc hb1
    · rename_i hbn'
      have hbf : bn = false := by simpa using hbn'
      subst hbf
      have hrc := ne_reg_false hbn
      obtain ⟨bs, hbs, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
      split at hb1
      · rename_i hbs'
        subst hbs'
        obtain ⟨i, hi, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
        have hiN : i = ssa_sym.sym.NONE := by
          have := Result.ok_injective hb1
          simpa using this.symm
        subst hiN
        subst hrc
        exact .inl ⟨k, hk, hck, hi, hbs⟩
      · okc hb1
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hbt
      subst hbt
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨rfl, fun hb => ?_⟩
      subst hb
      unfold certcheck_mach.root_word_kept at hb2
      obtain ⟨b3, hb3, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
      split at hb2
      · rename_i h3; subst h3
        obtain ⟨w, hw, hv⟩ := termValue_of hb3
        exact .inr (.inl ⟨hb1, w, hw, hv, termVal_of hb3⟩)
      · exact .inr (.inr (.inl ⟨hb1, isImm_node hb2⟩))
    · rename_i hbf
      have hbf' : b1 = false := by simpa using hbf
      subst hbf'
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hbt
        subst hbt
        obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, fun hb => by subst hb; exact .inr (.inr (.inr ⟨hb2, hb1, gc_stable_sound hb3⟩))⟩
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, fun hb => by cases hb⟩

/-- One register after the loop: same id; its old node kept (with `Keep`), or a new `Fresh`. -/
def RegOK (ar1 ar : Arena) (ep : Nat) (st : MState) (en : Bool) (roots saved : Slice Loc)
    (e0 e : U32 × U32) : Prop :=
  e.1 = e0.1 ∧ ((e.2 = e0.2 ∧ Keep ar ep st en roots saved e) ∨
    (ar.overflow = false → ar1.nodes.val.length ≤ e.2.val ∧
      ∃ k, ar.nodes.val[e.2.val]? = some (.Fresh k)))

theorem RegOK.mono {ar1 ar ar' : Arena} {ep : Nat} {st : MState} {en : Bool}
    {roots saved : Slice Loc} {e0 e : U32 × U32}
    (pre : ar.nodes.val <+: ar'.nodes.val) (ov : ar.overflow = true → ar'.overflow = true)
    (h : RegOK ar1 ar ep st en roots saved e0 e) : RegOK ar1 ar' ep st en roots saved e0 e := by
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨h1, .inl ⟨h2.1, h2.2.mono pre⟩⟩
  · refine ⟨h1, .inr fun hno => ?_⟩
    have hno' : ar.overflow = false := by
      cases hh : ar.overflow
      · rfl
      · rw [ov hh] at hno; cases hno
    obtain ⟨hle, k, hk⟩ := h2 hno'
    exact ⟨hle, k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩

/-- The arena grows by new `Fresh` nodes only. -/
def FreshGrow (ar1 ar : Arena) : Prop :=
  ar1.nodes.val <+: ar.nodes.val ∧ (ar1.overflow = true → ar.overflow = true) ∧
    (ar.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar.nodes.val[k]? = some nd →
      ∃ f, nd = .Fresh f)

/-- The register loop's body at the base state's fields. -/
abbrev body2 (st1 : MState) (roots saved : Slice Loc) (en : Bool) (ep : U32)
    (x : Arena × alloc.vec.Vec (U32 × U32) × Usize) :=
  certcheck_mach.gc_boundary_loop2.body st1.flags st1.mem st1.epoch st1.epoch_regs st1.stack_lo
    st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0 st1.room
    st1.csr_homes st1.mem_facts st1.moved st1.past st1.ctx_slots st1.ctx_rem_bounds roots saved en ep x.1 x.2.1 x.2.2

/-- The loop invariant. -/
def Inv2 (ar1 : Arena) (st1 : MState) (ep : Nat) (en : Bool) (roots saved : Slice Loc)
    (s : Arena × alloc.vec.Vec (U32 × U32) × Usize) : Prop :=
  FreshGrow ar1 s.1 ∧ s.2.1.val.length = st1.regs.val.length ∧
  ∀ j (hj : j < st1.regs.val.length) (hj' : j < s.2.1.val.length),
    (s.2.2.val ≤ j → s.2.1.val[j] = st1.regs.val[j]) ∧
    (j < s.2.2.val → RegOK ar1 s.1 ep st1 en roots saved st1.regs.val[j] s.2.1.val[j])

theorem vec_index_mut_ok' {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, ?_, fun y => ?_⟩
  · rw [← Result.ok_injective h]
  · rw [← Result.ok_injective h]; simp

set_option maxHeartbeats 3000000 in
theorem loop2_step {roots saved : Slice Loc} {ar1 : Arena} {st1 : MState} {en : Bool} {ep : U32}
    (s s' : Arena × alloc.vec.Vec (U32 × U32) × Usize)
    (inv : Inv2 ar1 st1 ep.val en roots saved s)
    (step : body2 st1 roots saved en ep s = ok (cont s')) : Inv2 ar1 st1 ep.val en roots saved s' := by
  obtain ⟨ar, v7, r⟩ := s
  obtain ⟨⟨pre, ov, nf⟩, hlen, hall⟩ := inv
  dsimp only at pre ov nf hlen hall
  unfold body2 certcheck_mach.gc_boundary_loop2.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  rename_i hlt0
  have hlt : r.val < v7.val.length := by simpa [alloc.vec.Vec.len] using hlt0
  obtain ⟨⟨i9, i10⟩, hix, step⟩ := (bind_eq_ok _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨hix', hixe⟩ := vidx_ok _ _ _ hix
  obtain ⟨⟨kp, arK⟩, hk, step⟩ := (bind_eq_ok (α := Bool × Arena) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨hKA, keep⟩ := regKeeps_spec hk
  try rw [hKA] at step
  try rw [hKA] at keep
  obtain ⟨⟨arN, v⟩, hv, step⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp step
  obtain ⟨r1, hr1, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
  okc step
  have hr1' := add1_ok _ _ hr1
  have hrl : r.val < st1.regs.val.length := hlen ▸ hlt
  have e0 : v7.val[r.val] = st1.regs.val[r.val] := (hall r.val hrl hlt).1 le_rfl
  split at hv
  · -- kept
    rename_i hkt
    okc hv
    refine ⟨⟨pre, ov, nf⟩, hlen, fun j hj hj' => ⟨fun hle => ?_, fun hjl => ?_⟩⟩
    · have hle' : r1.val ≤ j := hle
      exact (hall j hj hj').1 (by omega)
    · dsimp only
      have hjl' : j < r1.val := hjl
      rw [hr1'] at hjl'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjl' with hj2 | rfl
      · exact (hall j hj hj').2 hj2
      · have kk := Keep.congr (st' := st1) rfl rfl rfl (keep hkt)
        rw [hixe, e0] at kk
        rw [e0]
        exact ⟨rfl, .inl ⟨rfl, kk⟩⟩
  · -- a fresh node
    obtain ⟨⟨i3, arF⟩, hf, hv⟩ := (bind_eq_ok _ _ _).mp hv
    try simp only [bind_ok] at hv
    obtain ⟨⟨⟨i4, x4⟩, back⟩, hm, hv⟩ := (bind_eq_ok _ _ _).mp hv
    try simp only [bind_ok] at hv
    okc hv
    obtain ⟨hix2, hp1, hset⟩ := vec_index_mut_ok' hm
    dsimp only at hp1
    obtain ⟨fpre, fov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
    have hset' := hset (i4, i3)
    dsimp only at hset'
    have hvlen : (back (i4, i3)).val.length = v7.val.length := by rw [hset']; simp
    refine ⟨⟨pre.trans fpre, fun h => fov (ov h), fun hno k hk nd hnd => ?_⟩,
      by rw [hvlen, hlen], fun j hj hj' => ⟨fun hle => ?_, fun hjl => ?_⟩⟩
    · have hno' : ar.overflow = false := by
        cases hh : ar.overflow
        · rfl
        · rw [fov hh] at hno; cases hno
      obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
      rw [hnodes] at hnd
      rcases lt_or_ge k ar.nodes.val.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hnd
        exact nf hno' k hk nd hnd
      · have hkl := (List.getElem?_eq_some_iff.mp hnd).1
        simp only [List.length_append, List.length_singleton] at hkl
        have hk' : k = ar.nodes.val.length := by omega
        subst hk'
        simp at hnd
        exact ⟨_, hnd.symm⟩
    · have hle' : r1.val ≤ j := hle
      have hjr : j ≠ r.val := by omega
      have hj'' : j < v7.val.length := by rw [← hvlen]; exact hj'
      simp only [hset', List.getElem_set_ne (Ne.symm hjr)]
      exact (hall j hj hj'').1 (by omega)
    · have hj'' : j < v7.val.length := by rw [← hvlen]; exact hj'
      have hjl' : j < r1.val := hjl
      rw [hr1'] at hjl'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjl' with hj2 | rfl
      · have hjr : j ≠ r.val := by omega
        simp only [hset', List.getElem_set_ne (Ne.symm hjr)]
        exact (hall j hj hj'').2 hj2 |>.mono fpre fov
      · simp only [hset', List.getElem_set_self]
        refine ⟨by show i4 = _; rw [← e0, ← hp1], .inr fun hno => ?_⟩
        obtain ⟨hid, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
        dsimp only
        refine ⟨by rw [hid]; exact pre.length_le, ?_⟩
        rw [hnodes, hid]; simp

/-- **The register loop's result** (`gc_boundary`'s loop 2 at the base `st1` after loops 0 / 1). -/
theorem loop2_spec {roots saved : Slice Loc} {ar1 : Arena} {st1 : MState} {en : Bool} {ep : U32}
    {ar2 : Arena} {v : alloc.vec.Vec (U32 × U32)}
    (h : certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts st1.moved st1.past st1.ctx_slots st1.ctx_rem_bounds roots saved en ep 0#usize = ok (ar2, v)) :
    FreshGrow ar1 ar2 ∧ v.val.length = st1.regs.val.length ∧
    ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 ep.val st1 en roots saved st1.regs.val[j] v.val[j] := by
  unfold certcheck_mach.gc_boundary_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success (body2 st1 roots saved en ep)
    (Inv2 ar1 st1 ep.val en roots saved)
    (fun (y : Arena × alloc.vec.Vec (U32 × U32)) =>
      FreshGrow ar1 y.1 ∧ y.2.val.length = st1.regs.val.length ∧
      ∀ j (hj : j < st1.regs.val.length) (hj' : j < y.2.val.length),
        RegOK ar1 y.1 ep.val st1 en roots saved st1.regs.val[j] y.2.val[j])
    (fun s s' inv step => loop2_step s s' inv step) ?_ _ _ ?_ h
  · rintro ⟨ar, v7, r⟩ y ⟨fg, hlen, hall⟩ step
    dsimp only at fg hlen hall
    unfold body2 certcheck_mach.gc_boundary_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge0
      okc step
      have hge : v7.val.length ≤ r.val := by
        have : ¬ r.val < v7.val.length := by simpa [alloc.vec.Vec.len] using hge0
        omega
      exact ⟨fg, hlen, fun j hj hj' => (hall j hj hj').2 (by omega)⟩
  · refine ⟨⟨List.prefix_rfl, id, fun _ k hk nd hnd => ?_⟩, rfl, fun j hj hj' => ⟨fun _ => rfl, fun h => ?_⟩⟩
    · have := (List.getElem?_eq_some_iff.mp hnd).1
      dsimp only at this hk
      omega
    · simp at h

/-! ## A clobbered register's `Fresh` is its own -/

/-- The register loop's invariant for fresh nodes: every register's node is below `L1` (an old
node) or a node of the arena no other register holds. -/
def FreshInv (L1 : Nat) (ar : Arena) (regs : List (U32 × U32)) : Prop :=
  L1 ≤ ar.nodes.val.length ∧ (ar.overflow = false → ∀ (j : Nat) (e : U32 × U32), regs[j]? = some e →
    e.2.val < L1 ∨ (e.2.val < ar.nodes.val.length ∧
      ∀ (j' : Nat) (e' : U32 × U32), regs[j']? = some e' → e'.2 = e.2 → j' = j))

theorem freshInv_step {roots saved : Slice Loc} {st1 : MState} {en : Bool} {ep : U32} {L1 : Nat}
    (s s' : Arena × alloc.vec.Vec (U32 × U32) × Usize) (inv : FreshInv L1 s.1 s.2.1.val)
    (step : body2 st1 roots saved en ep s = ok (cont s')) : FreshInv L1 s'.1 s'.2.1.val := by
  obtain ⟨ar, v7, r⟩ := s
  obtain ⟨hL, hinv⟩ := inv
  dsimp only at hL hinv
  unfold body2 certcheck_mach.gc_boundary_loop2.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  obtain ⟨⟨i1, i2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨⟨kp, arK⟩, hk, step⟩ := (bind_eq_ok (α := Bool × Arena) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨hKA, -⟩ := regKeeps_spec hk
  rw [hKA] at step
  obtain ⟨⟨arN, v⟩, hv, step⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp step
  obtain ⟨r1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
  okc step
  split at hv
  · okc hv
    exact ⟨hL, hinv⟩
  · obtain ⟨⟨i3, arF⟩, hf, hv⟩ := (bind_eq_ok _ _ _).mp hv
    obtain ⟨⟨⟨i4, x4⟩, back⟩, hm, hv⟩ := (bind_eq_ok _ _ _).mp hv
    try simp only [bind_ok] at hv
    okc hv
    obtain ⟨hix2, -, hset⟩ := vec_index_mut_ok' hm
    obtain ⟨fpre, fov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
    have hset' := hset (i4, i3)
    dsimp only at hset' ⊢
    refine ⟨le_trans hL fpre.length_le, fun hno j e hj => ?_⟩
    have hno' : ar.overflow = false := by
      cases hh : ar.overflow
      · rfl
      · rw [fov hh] at hno; cases hno
    obtain ⟨hid, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
    have hlenN := congrArg List.length hnodes
    simp only [List.length_append, List.length_singleton] at hlenN
    have hall := hinv hno'
    have lowAll : ∀ (j : Nat) (e : U32 × U32), v7.val[j]? = some e →
        e.2.val < ar.nodes.val.length := by
      intro j e h
      rcases hall j e h with h' | ⟨h', -⟩
      · omega
      · exact h'
    rw [hset', List.getElem?_set] at hj
    by_cases hjr : r.val = j
    · subst hjr
      rw [if_pos rfl, if_pos hix2] at hj
      cases hj
      refine .inr ⟨by rw [hlenN, hid]; omega, fun j' e' hj' he' => ?_⟩
      rw [hset', List.getElem?_set] at hj'
      by_cases hj'r : r.val = j'
      · exact hj'r.symm
      · rw [if_neg hj'r] at hj'
        have := lowAll j' e' hj'
        rw [he'] at this
        dsimp only at this
        omega
    · rw [if_neg hjr] at hj
      rcases hall j e hj with h | ⟨h, hu⟩
      · exact .inl h
      · refine .inr ⟨by omega, fun j' e' hj' he' => ?_⟩
        rw [hset', List.getElem?_set] at hj'
        by_cases hj'r : r.val = j'
        · subst hj'r
          rw [if_pos rfl, if_pos hix2] at hj'
          cases hj'
          dsimp only at he'
          rw [← he', hid] at h
          omega
        · rw [if_neg hj'r] at hj'
          exact hu j' e' hj' he'

/-- **A clobbered register's `Fresh` is its own**: in the collected registers, a node at or past
the base arena's length is held by one entry only. -/
theorem loop2_fresh {roots saved : Slice Loc} {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {ep : U32} {v : alloc.vec.Vec (U32 × U32)}
    (below : ∀ e ∈ st1.regs.val, e.2.val < ar1.nodes.val.length)
    (h : certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts st1.moved st1.past st1.ctx_slots st1.ctx_rem_bounds roots saved en ep 0#usize = ok (ar2, v))
    (no : ar2.overflow = false) :
    ∀ e1 ∈ v.val, ∀ e2 ∈ v.val, ar1.nodes.val.length ≤ e1.2.val → e1.2 = e2.2 → e1.1 = e2.1 := by
  unfold certcheck_mach.gc_boundary_loop2 at h
  have post := BeamcProofs.Opt.Escape.loop_success (body2 st1 roots saved en ep)
    (fun x => FreshInv ar1.nodes.val.length x.1 x.2.1.val)
    (fun y => FreshInv ar1.nodes.val.length y.1 y.2.val)
    (fun s s' inv step => freshInv_step s s' inv step) ?_ _ _ ?_ h
  · intro e1 he1 e2 he2 hl heq
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.mp he1
    obtain ⟨j2, hj2⟩ := List.mem_iff_getElem?.mp he2
    rcases post.2 no j1 e1 hj1 with h1 | ⟨-, hu⟩
    · omega
    · have := hu j2 e2 hj2 heq.symm
      subst this
      rw [hj1] at hj2
      cases hj2
      rfl
  · intro x y inv step
    obtain ⟨ar, v7, r⟩ := x
    unfold body2 certcheck_mach.gc_boundary_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step
      exact inv
  · exact ⟨le_rfl, fun _ j e hj => .inl (below e (List.mem_of_getElem? hj))⟩

/-! ## Which facts survive (`gc_filter_facts`) -/

/-- A node the collection keeps: held by a register, by a carried word, or GC-stable. -/
def Held (ar : Arena) (ep : Nat) (ub : Nat → Bool) (regs : List (U32 × U32))
    (carry : List (U32 × U8 × U32)) (x : U32) : Prop :=
  (∃ e ∈ regs, e.2 = x) ∨ (∃ c ∈ carry, c.2.2 = x) ∨ Stable (wArena ar) ep ub x.val

theorem keeps_loop0 {st : MState} {x : U32} {held : Bool} {r : Usize} {out : alloc.vec.Vec Bool × Bool}
    (h : certcheck_mach.gc_keeps_node_loop0 st x held r = ok out)
    (hh : held = true → ∃ e ∈ st.regs.val, e.2 = x) :
    out.1 = st.unboxed ∧ (out.2 = true → ∃ e ∈ st.regs.val, e.2 = x) := by
  unfold certcheck_mach.gc_keeps_node_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.gc_keeps_node_loop0.body st x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true → ∃ e ∈ st.regs.val, e.2 = x)
    (fun r => r.1 = st.unboxed ∧ (r.2 = true → ∃ e ∈ st.regs.val, e.2 = x)) ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        exact ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx⟩
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨rfl, inv⟩

theorem keeps_loop1 {carry : Slice (U32 × U8 × U32)} {x : U32} {held : Bool} {r : Usize}
    {out : Bool} {P : Prop}
    (h : certcheck_mach.gc_keeps_node_loop1 carry x held r = ok out)
    (hh : held = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) :
    out = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x := by
  unfold certcheck_mach.gc_keeps_node_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.gc_keeps_node_loop1.body carry x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x)
    (fun r => r = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        exact .inr ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx⟩
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- **`gc_keeps_node` accepts only held nodes.** -/
theorem keeps_spec {ar : Arena} {st : MState} {carry : Slice (U32 × U8 × U32)} {x ep : U32}
    (h : certcheck_mach.gc_keeps_node ar st carry x ep = ok true) :
    Held ar ep.val (ubS st) st.regs.val carry.val x := by
  unfold certcheck_mach.gc_keeps_node at h
  obtain ⟨⟨v0, h0⟩, hh0, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [bind_ok] at h
  obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hv0, k0⟩ := keeps_loop0 hh0 (by simp)
  dsimp only at hv0 k0
  subst hv0
  have k1 := keeps_loop1 (P := ∃ e ∈ st.regs.val, e.2 = x) hh1 (fun ht => .inl (k0 ht))
  split at h
  · rename_i ht
    rcases k1 ht with a | b
    · exact .inl a
    · exact .inr (.inl b)
  · exact .inr (.inr (gc_stable_sound h))

/-- A term / size fact's base kept across a collection (`root_keeps_val`, #1802): a `Val` node
held by a root register or by a carried word. -/
def RootHeld (ar : Arena) (roots : Slice Loc) (regs : List (U32 × U32))
    (carry : List (U32 × U8 × U32)) (x : U32) : Prop :=
  (∃ u, (wArena ar)[x.val]? = some (.Val u)) ∧
    ((∃ e ∈ regs, e.2 = x ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true) ∨
      ∃ c ∈ carry, c.2.2 = x)

theorem rkv_loop0 {st : MState} {roots : Slice Loc} {x : U32} {held : Bool} {r : Usize} {out : Bool}
    (h : certcheck_mach.root_keeps_val_loop0 st roots x held r = ok out)
    (hh : held = true → ∃ e ∈ st.regs.val, e.2 = x ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true) :
    out = true → ∃ e ∈ st.regs.val, e.2 = x ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true := by
  unfold certcheck_mach.root_keeps_val_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.root_keeps_val_loop0.body st roots x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true →
      ∃ e ∈ st.regs.val, e.2 = x ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true)
    (fun r => r = true → ∃ e ∈ st.regs.val, e.2 = x ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true)
    ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.root_keeps_val_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok (α := Bool) _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        obtain ⟨b1, hb1, hh1⟩ := (bind_eq_ok _ _ _).mp hh1
        split at hh1
        · rename_i hbt
          subst hbt
          refine ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx, ?_⟩
          rw [← he]; exact hb1
        · okc hh1; exact inv ht
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.root_keeps_val_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok (α := Bool) _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      okc step
    · okc step; exact inv

theorem rkv_loop1 {carry : Slice (U32 × U8 × U32)} {x : U32} {held : Bool} {r : Usize}
    {out : Bool} {P : Prop}
    (h : certcheck_mach.root_keeps_val_loop1 carry x held r = ok out)
    (hh : held = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) :
    out = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x := by
  unfold certcheck_mach.root_keeps_val_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.root_keeps_val_loop1.body carry x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x)
    (fun r => r = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.root_keeps_val_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok (α := U32 × U8 × U32) _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok (α := Bool) _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        exact .inr ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx⟩
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.root_keeps_val_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok (α := U32 × U8 × U32) _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok (α := Bool) _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      okc step
    · okc step; exact inv

/-- **`root_keeps_val` keeps only root-held `Val` nodes.** -/
theorem rootKeeps_spec {ar : Arena} {st : MState} {roots : Slice Loc}
    {carry : Slice (U32 × U8 × U32)} {x : U32}
    (h : certcheck_mach.root_keeps_val ar st roots carry x = ok true) :
    RootHeld ar roots st.regs.val carry.val x := by
  unfold certcheck_mach.root_keeps_val at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  obtain ⟨b, hb, h⟩ := (bind_eq_ok (α := Bool) _ _ _).mp h
  split at h
  · rename_i hbt
    obtain ⟨h0, hh0, h⟩ := (bind_eq_ok (α := Bool) _ _ _).mp h
    have k0 := rkv_loop0 hh0 (by simp)
    have k1 := rkv_loop1 (P := ∃ e ∈ st.regs.val, e.2 = x ∧
      certcheck_mach.loc_in roots (.Reg e.1) = ok true) h (fun ht => .inl (k0 ht)) rfl
    refine ⟨?_, k1⟩
    cases n <;> (try (simp at hb; subst hb; cases hbt)) <;> (try (have e := Result.ok_injective hb; subst e; cases hbt))
    rename_i u
    exact ⟨u, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl⟩
  · okc h

section filter
variable {ar : Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {ep : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i1 i2 : I64} {v3 : alloc.vec.Vec U32} {v4 rv : alloc.vec.Vec Bool} {v5 : alloc.vec.Vec (U32 × U64)}
    {v6 : alloc.vec.Vec (U32 × I64)} {i3 i4 : U32} {i5 : I64} {v7 : alloc.vec.Vec (U32 × U32)}
    {i6 : Usize} {mvd : alloc.vec.Vec (U32 × U32 × U32)}
    {pst : alloc.vec.Vec certcheck_mach.Past} {crb : alloc.vec.Vec (U32 × U32 × U64)} {carry : Slice (U32 × U8 × U32)} {ep1 : U32} {roots : Slice Loc}

/-- The tag filter keeps only tags of held nodes, each one of the old tags. -/
theorem filter_tags {tags out : alloc.vec.Vec (U32 × U64)} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop0 ar v i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb carry
      ep1 tags k = ok out)
    (hi : ∀ e ∈ tags.val, e ∈ v5.val ∧
      Held ar ep1.val (ubOf (alloc.vec.Vec.deref v4)) v.val carry.val e.1) :
    ∀ e ∈ out.val, e ∈ v5.val ∧
      Held ar ep1.val (ubOf (alloc.vec.Vec.deref v4)) v.val carry.val e.1 := by
  unfold certcheck_mach.gc_filter_facts_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × U64) × Usize) => certcheck_mach.gc_filter_facts_loop0.body ar v
      i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb carry ep1 y.1 y.2)
    (fun (y : alloc.vec.Vec (U32 × U64) × Usize) => ∀ e ∈ y.1.val, e ∈ v5.val ∧
      Held ar ep1.val (ubOf (alloc.vec.Vec.deref v4)) v.val carry.val e.1)
    (fun r => ∀ e ∈ r.val, e ∈ v5.val ∧
      Held ar ep1.val (ubOf (alloc.vec.Vec.deref v4)) v.val carry.val e.1) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := keeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- The size filter keeps only sizes of held nodes, each one of the old sizes. -/
theorem filter_sizes {tags out : alloc.vec.Vec (U32 × I64)} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop2 ar v i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry tags k = ok out)
    (hi : ∀ e ∈ tags.val, e ∈ v6.val ∧
      RootHeld ar roots v.val carry.val e.1) :
    ∀ e ∈ out.val, e ∈ v6.val ∧
      RootHeld ar roots v.val carry.val e.1 := by
  unfold certcheck_mach.gc_filter_facts_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × I64) × Usize) => certcheck_mach.gc_filter_facts_loop2.body ar v
      i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry y.1 y.2)
    (fun (y : alloc.vec.Vec (U32 × I64) × Usize) => ∀ e ∈ y.1.val, e ∈ v6.val ∧
      RootHeld ar roots v.val carry.val e.1)
    (fun r => ∀ e ∈ r.val, e ∈ v6.val ∧
      RootHeld ar roots v.val carry.val e.1) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop2.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := rootKeeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop2.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- The term filter keeps only held nodes, each one of the old terms. -/
theorem filter_terms {terms out : alloc.vec.Vec U32} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop1 ar v i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry terms k = ok out)
    (hi : ∀ e ∈ terms.val, e ∈ v3.val ∧
      RootHeld ar roots v.val carry.val e) :
    ∀ e ∈ out.val, e ∈ v3.val ∧
      RootHeld ar roots v.val carry.val e := by
  unfold certcheck_mach.gc_filter_facts_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => certcheck_mach.gc_filter_facts_loop1.body ar v
      i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry y.1 y.2)
    (fun (y : alloc.vec.Vec U32 × Usize) => ∀ e ∈ y.1.val, e ∈ v3.val ∧
      RootHeld ar roots v.val carry.val e)
    (fun r => ∀ e ∈ r.val, e ∈ v3.val ∧
      RootHeld ar roots v.val carry.val e) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := rootKeeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- What `gc_filter_facts`'s ctx-slot loop keeps: every kept slot was in `ctx_slots` and is held
by a root or a carried word. -/
theorem filter_ctx_slots {ctx out : alloc.vec.Vec U32} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop3 ar v i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry ctx k = ok out)
    (hi : ∀ e ∈ ctx.val, e ∈ cs.val ∧
      RootHeld ar roots v.val carry.val e) :
    ∀ e ∈ out.val, e ∈ cs.val ∧
      RootHeld ar roots v.val carry.val e := by
  unfold certcheck_mach.gc_filter_facts_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => certcheck_mach.gc_filter_facts_loop3.body ar v
      i v1 ep v2 i1 i2 v3 v4 rv v5 v6 i3 i4 i5 v7 i6 mvd pst cs crb roots carry y.1 y.2)
    (fun (y : alloc.vec.Vec U32 × Usize) => ∀ e ∈ y.1.val, e ∈ cs.val ∧
      RootHeld ar roots v.val carry.val e)
    (fun r => ∀ e ∈ r.val, e ∈ cs.val ∧
      RootHeld ar roots v.val carry.val e) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop3.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := rootKeeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop3.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

end filter

end BeamcProofs.CertCheck.ApplyGc
