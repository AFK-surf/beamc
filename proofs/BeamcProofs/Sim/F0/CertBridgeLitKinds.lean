/-
# The Bridge: `lit_kinds` accepting gives `LitKindsCovered`

The trusted checker's `lit_kinds lits n` (`cert.rs`) walks the literal nodes reachable from `n`
over a work list with a read cursor, marking each queued node in `seen`; it returns `0` only when
no node it reaches is an exported fun, a native record or a map of more than 32 keys, and every
child index is in range. `LitKindsCovered` admits every map (#2062), so the map bound (reason 81,
an iteration-order matter of beamrt's, `docs/OTP29_CONFORMANCE.md`) is not needed here.
`litKindsCovered_of_ok`: then B3's `LitKindsCovered p n` (`Top/LitRepr.lean`) holds for a
program whose literal arena is `lits`.

**Invariant** (`Good`): `seen` has one flag per node, the work list has no duplicates, every
queued node is in range and marked, and every marked node is queued. **Closed**: every node at a
position below the cursor is of a covered kind and has its children queued. When the loop returns
`0` the cursor is at the end, so the queued nodes are closed under children and contain `n`, hence
contain every node `LitReach` reaches. Measure: `(L - |work|) + (L - cur)`.
-/
import BeamcProofs.Top.LitRepr
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.CertCheck.SubstMemo
import BeamcCore.MachVerify.Funs

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim.F0.LitKinds

open BeamcCore.MachVerify BeamcCore.Opt
open BeamcProofs.Top.LitValue (litChildren LitReach LitKindsCovered)
open BeamcProofs.Ssa (bind_eq_ok sidx_ok push_ok add1_ok cast_usize)

/-- The covered kinds (`lit_kind_refused` is `0`; a map of any size and an exported fun of arity
below 256 are covered). -/
def KindOk : ssa.LitNode → Prop
  | .ExternalFun _ _ a => a.val < 256
  | .NativeRecord .. => False
  | _ => True

/-- The work-list invariant over `L` nodes. -/
def Good (L : Nat) (seen : List Bool) (work : List Std.U32) : Prop :=
  seen.length = L ∧ (work.map (·.val)).Nodup ∧
  (∀ x ∈ work, x.val < L ∧ seen[x.val]? = some true) ∧
  (∀ c, seen[c]? = some true → c ∈ work.map (·.val))

theorem Good.len_le {L : Nat} {seen : List Bool} {work : List Std.U32} (g : Good L seen work) :
    work.length ≤ L := by
  obtain ⟨-, nd, inr, -⟩ := g
  have sub : work.map (·.val) ⊆ List.range L := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (inr x hx).1
  have := (nd.subperm sub).length_le
  simpa using this

theorem idx_some {α} {l : List α} {i : Nat} {h : i < l.length} {x : α} (e : x = l[i]) :
    l[i]? = some x := by rw [List.getElem?_eq_getElem h, e]

/-- `lit_push`. -/
theorem push_spec {L : Nat} {c : Std.U32} {seen : Slice Bool} {work : alloc.vec.Vec Std.U32}
    (g : Good L seen.val work.val) {r : Slice Bool × alloc.vec.Vec Std.U32}
    (h : mach_verify.cert.lit_push c seen work = ok r) :
    Good L r.1.val r.2.val ∧ (∃ ext, r.2.val = work.val ++ ext) ∧
      (c.val < L → c.val ∈ r.2.val.map (·.val)) := by
  obtain ⟨hlen, nd, inr, back⟩ := g
  unfold mach_verify.cert.lit_push at h
  dsimp only at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i hlt
    have hc : c.val < seen.val.length := by simpa [Slice.len, cast_usize] using hlt
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hbl, hb'⟩ := sidx_ok _ _ _ hb
    have hb'' := idx_some hb'
    rw [cast_usize] at hb''
    split at h
    · rename_i hbt
      obtain rfl := (Result.ok_injective h).symm
      refine ⟨⟨hlen, nd, inr, back⟩, ⟨[], by simp⟩, fun _ => back _ ?_⟩
      rw [hb'', hbt]
    · rename_i hbf
      obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨w1, hw1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := (Result.ok_injective h).symm
      have hw1' := push_ok _ _ _ hw1
      have hs1' : s1.val = seen.val.set c.val true := by
        unfold Slice.update at hs1
        split at hs1
        · simp at hs1
        · simp at hs1
          rw [← hs1]
          first | rfl | simp [cast_usize] | simp [Slice.from, cast_usize]
      have notIn : c.val ∉ work.val.map (·.val) := by
        intro hin
        obtain ⟨x, hx, hxc⟩ := List.mem_map.mp hin
        have := (inr x hx).2
        rw [hxc, hb''] at this
        simp at this; exact hbf this
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨[c], hw1'⟩, fun _ => by rw [hw1']; simp⟩
      · rw [hs1', List.length_set, hlen]
      · rw [hw1', List.map_append, List.nodup_append]
        refine ⟨nd, by simp, ?_⟩
        intro a ha b hb e
        simp at hb; subst hb; exact notIn (e ▸ ha)
      · intro x hx
        rw [hw1'] at hx
        rw [hs1']
        rcases List.mem_append.mp hx with hx | hx
        · refine ⟨(inr x hx).1, ?_⟩
          by_cases e : x.val = c.val
          · rw [e, List.getElem?_set_self hc]
          · rw [List.getElem?_set_ne (Ne.symm e)]; exact (inr x hx).2
        · simp at hx; subst hx
          exact ⟨hlen ▸ hc, List.getElem?_set_self hc⟩
      · intro d hd
        rw [hs1'] at hd
        rw [hw1', List.map_append]
        by_cases e : d = c.val
        · subst e; simp
        · rw [List.getElem?_set_ne (Ne.symm e)] at hd
          exact List.mem_append_left _ (back d hd)
  · rename_i hge
    obtain rfl := (Result.ok_injective h).symm
    refine ⟨⟨hlen, nd, inr, back⟩, ⟨[], by simp⟩, fun hc => ?_⟩
    have : c.val < seen.val.length := by rw [hlen]; exact hc
    exact absurd (by simpa [Slice.len, cast_usize] using this) hge

/-- `lit_push_all`'s loop: every id from `j` on that is in range is queued. -/
theorem push_all_loop_spec {L : Nat} {ids : Slice Std.U32} :
    ∀ n (j : Std.Usize) (seen : Slice Bool) (work : alloc.vec.Vec Std.U32)
      (r : Slice Bool × alloc.vec.Vec Std.U32), ids.val.length - j.val = n →
      Good L seen.val work.val →
      mach_verify.cert.lit_push_all_loop ids seen work j = ok r →
      Good L r.1.val r.2.val ∧ (∃ ext, r.2.val = work.val ++ ext) ∧
        ∀ i, j.val ≤ i → ∀ c : Std.U32, ids.val[i]? = some c → c.val < L →
          c.val ∈ r.2.val.map (·.val) := by
  intro n
  induction n with
  | zero =>
    intro j seen work r hn g h
    rw [mach_verify.cert.lit_push_all_loop.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj; have : j.val < ids.val.length := by simpa [Slice.len] using hj
      omega
    · obtain rfl := (Result.ok_injective h).symm
      refine ⟨g, ⟨[], by simp⟩, fun i hi c hc _ => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega
  | succ n ih =>
    intro j seen work r hn g h
    rw [mach_verify.cert.lit_push_all_loop.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj
      have hj' : j.val < ids.val.length := by simpa [Slice.len] using hj
      obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hc0l, hc0'⟩ := sidx_ok _ _ _ hc0
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨g1, ⟨e1, he1⟩, in1⟩ := push_spec g hr1
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1' := add1_ok _ _ hj1
      obtain ⟨g2, ⟨e2, he2⟩, in2⟩ := ih j1 r1.1 r1.2 r (by omega) g1 h
      refine ⟨g2, ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_⟩
      intro i hi c hc hcL
      by_cases e : i = j.val
      · subst e
        rw [idx_some hc0'] at hc
        obtain rfl := Option.some.inj hc
        have := in1 hcL
        rw [he2, List.map_append]; exact List.mem_append_left _ this
      · exact in2 i (by omega) c hc hcL
    · rename_i hj
      have hj' : ¬ j.val < ids.val.length := by simpa [Slice.len] using hj
      obtain rfl := (Result.ok_injective h).symm
      refine ⟨g, ⟨[], by simp⟩, fun i hi c hc _ => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega

theorem push_all_spec {L : Nat} {ids : Slice Std.U32} {seen : Slice Bool}
    {work : alloc.vec.Vec Std.U32} {r : Slice Bool × alloc.vec.Vec Std.U32}
    (g : Good L seen.val work.val) (h : mach_verify.cert.lit_push_all ids seen work = ok r) :
    Good L r.1.val r.2.val ∧ (∃ ext, r.2.val = work.val ++ ext) ∧
      ∀ c ∈ ids.val, c.val < L → c.val ∈ r.2.val.map (·.val) := by
  obtain ⟨g', ext, all⟩ := push_all_loop_spec _ 0#usize seen work r rfl g h
  refine ⟨g', ext, fun c hc hcL => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  exact all i (Nat.zero_le _) c hi hcL

/-- `lit_push_children`: every child of `node` that is in range is queued. -/
theorem push_children_spec {L : Nat} {node : ssa.LitNode} {seen : Slice Bool}
    {work : alloc.vec.Vec Std.U32} {r : Slice Bool × alloc.vec.Vec Std.U32}
    (g : Good L seen.val work.val)
    (h : mach_verify.cert.lit_push_children node seen work = ok r) :
    Good L r.1.val r.2.val ∧ (∃ ext, r.2.val = work.val ++ ext) ∧
      ∀ c ∈ litChildren node, c < L → c ∈ r.2.val.map (·.val) := by
  unfold mach_verify.cert.lit_push_children at h
  dsimp only at h
  cases node with
  | Tuple ids =>
    obtain ⟨g', ext, all⟩ := push_all_spec g h
    refine ⟨g', ext, fun c hc hcL => ?_⟩
    simp only [litChildren, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact all x (by simpa using hx) hcL
  | Cons hd tl =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, ⟨e1, he1⟩, in1⟩ := push_spec g hr1
    obtain ⟨g2, ⟨e2, he2⟩, in2⟩ := push_spec g1 h
    refine ⟨g2, ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, fun c hc hcL => ?_⟩
    simp only [litChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [he2, List.map_append]; exact List.mem_append_left _ (in1 hcL)
    · exact in2 hcL
  | Map ks vs =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, ⟨e1, he1⟩, in1⟩ := push_all_spec g hr1
    obtain ⟨g2, ⟨e2, he2⟩, in2⟩ := push_all_spec g1 h
    refine ⟨g2, ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, fun c hc hcL => ?_⟩
    simp only [litChildren, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [he2, List.map_append]; exact List.mem_append_left _ (in1 x (by simpa using hx) hcL)
    · exact in2 x (by simpa using hx) hcL
  | NativeRecord _ _ _ _ vs =>
    obtain ⟨g', ext, all⟩ := push_all_spec g h
    refine ⟨g', ext, fun c hc hcL => ?_⟩
    simp only [litChildren, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact all x (by simpa using hx) hcL
  | _ =>
    obtain rfl := (Result.ok_injective h).symm
    exact ⟨g, ⟨[], by simp⟩, fun c hc _ => by simp [litChildren] at hc⟩

/-- `lit_kind_refused` is `0` exactly on the covered kinds. -/
theorem kind_refused_spec {node : ssa.LitNode} {w : Std.U16}
    (h : mach_verify.cert.lit_kind_refused node = ok w) (hw : w = 0#u16) : KindOk node := by
  subst hw
  cases node with
  | ExternalFun _ _ a =>
    simp only [mach_verify.cert.lit_kind_refused, mach_verify.cert.lit_external_fun_refused] at h
    split at h
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; exact hlt
    · cases Result.ok_injective h
  | _ => simp [mach_verify.cert.lit_kind_refused, KindOk] at h ⊢

/-- `all_below`'s loop. -/
theorem all_below_loop_spec {ids : Slice Std.U32} {len : Std.Usize} :
    ∀ n (j : Std.Usize) (ok1 : Bool), ids.val.length - j.val = n →
      mach_verify.cert.all_below_loop ids len ok1 j = ok true →
      ok1 = true ∧ ∀ i, j.val ≤ i → ∀ c : Std.U32, ids.val[i]? = some c → c.val < len.val := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    rw [mach_verify.cert.all_below_loop.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj; have : j.val < ids.val.length := by simpa [Slice.len] using hj
      omega
    · refine ⟨(Result.ok_injective h), fun i hi c hc => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega
  | succ n ih =>
    intro j ok1 hn h
    rw [mach_verify.cert.all_below_loop.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj
      have hj' : j.val < ids.val.length := by simpa [Slice.len] using hj
      obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hc0l, hc0'⟩ := sidx_ok _ _ _ hc0
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only [lift] at hi2
      obtain rfl := (Result.ok_injective hi2).symm
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1' := add1_ok _ _ hj1
      obtain ⟨hok2t, rest⟩ := ih j1 ok2 (by omega) h
      split at hok2
      · obtain rfl := (Result.ok_injective hok2).symm; cases hok2t
      · rename_i hlt
        obtain rfl := (Result.ok_injective hok2).symm
        refine ⟨hok2t, fun i hi c hc => ?_⟩
        by_cases e : i = j.val
        · subst e
          rw [idx_some hc0'] at hc
          obtain rfl := Option.some.inj hc
          have : ¬ (UScalar.cast .Usize c0) ≥ len := hlt
          simp only [ge_iff_le, not_le] at this
          have := this
          rw [UScalar.lt_equiv, cast_usize] at this
          exact this
        · exact rest i (by omega) c hc
    · rename_i hj
      have hj' : ¬ j.val < ids.val.length := by simpa [Slice.len] using hj
      refine ⟨(Result.ok_injective h), fun i hi c hc => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega

theorem all_below_spec {ids : Slice Std.U32} {len : Std.Usize}
    (h : mach_verify.cert.all_below ids len = ok true) : ∀ c ∈ ids.val, c.val < len.val := by
  obtain ⟨-, all⟩ := all_below_loop_spec _ 0#usize true rfl h
  intro c hc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  exact all i (Nat.zero_le _) c hi

/-- `lit_children_in_range`. -/
theorem children_in_range_spec {node : ssa.LitNode} {len : Std.Usize}
    (h : mach_verify.cert.lit_children_in_range node len = ok true) :
    ∀ c ∈ litChildren node, c < len.val := by
  unfold mach_verify.cert.lit_children_in_range at h
  dsimp only at h
  cases node with
  | Tuple ids =>
    intro c hc
    simp only [litChildren, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact all_below_spec h x (by simpa using hx)
  | Cons hd tl =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i h1
      have e := Result.ok_injective h
      intro c hc
      simp only [litChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have := h1; rw [UScalar.lt_equiv, cast_usize] at this; exact this
      · have := e; simp only [decide_eq_true_eq] at this
        rw [UScalar.lt_equiv, cast_usize] at this; exact this
    · simp at h
  | Map ks vs =>
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hbt
      subst hbt
      intro c hc
      simp only [litChildren, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact all_below_spec hb x (by simpa using hx)
      · exact all_below_spec h x (by simpa using hx)
    · simp at h
  | NativeRecord _ _ _ _ vs =>
    intro c hc
    simp only [litChildren, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact all_below_spec h x (by simpa using hx)
  | _ => intro c hc; simp [litChildren] at hc

/-- **The walk.** From a good state whose positions below `cur` are closed, a walk that returns
`0` leaves a good, closed work list extending the current one. -/
theorem loop_spec {lits : Slice ssa.LitNode} :
    ∀ M (seen : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32) (cur : Std.Usize),
      (lits.val.length - work.val.length) + (lits.val.length - cur.val) = M →
      Good lits.val.length seen.val work.val → cur.val ≤ work.val.length →
      (∀ j < cur.val, ∀ x, work.val[j]? = some x → ∀ node, lits.val[x.val]? = some node →
        KindOk node ∧ ∀ c ∈ litChildren node, c ∈ work.val.map (·.val)) →
      mach_verify.cert.lit_kinds_loop lits seen work 0#u16 cur = ok 0#u16 →
      ∃ work' : List Std.U32, work.val.length ≤ work'.length ∧
        (∀ j < work.val.length, work'[j]? = work.val[j]?) ∧
        ∀ x ∈ work', ∀ node, lits.val[x.val]? = some node →
          KindOk node ∧ ∀ c ∈ litChildren node, c ∈ work'.map (·.val) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro seen work cur hM g hcur closed h
  rw [mach_verify.cert.lit_kinds_loop.eq_def] at h
  dsimp only at h
  split at h
  swap
  · rename_i hne; exact absurd rfl hne
  split at h
  · rename_i hlt
    have hc : cur.val < work.val.length := by simpa [alloc.vec.Vec.len] using hlt
    obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hxl0, hx'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only [lift] at hi2
    obtain rfl := (Result.ok_injective hi2).symm
    obtain ⟨node, hnode, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hxl, hnode'⟩ := sidx_ok _ _ _ hnode
    have hnode'' := idx_some hnode'
    rw [cast_usize] at hxl hnode''
    obtain ⟨why1, hwhy1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨why2, hwhy2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sw, hsw, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cur1, hcur1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hcur1' := add1_ok _ _ hcur1
    -- `why2` is `0`: otherwise the next call returns it.
    have why2z : why2 = 0#u16 := by
      by_contra hne
      rw [mach_verify.cert.lit_kinds_loop.eq_def] at h
      dsimp only at h
      split at h
      · rename_i e; exact hne e
      · exact hne (Result.ok_injective h)
    subst why2z
    -- `why1` is `0` and the children are in range.
    have why1z : why1 = 0#u16 := by
      split at hwhy2
      · rename_i e; exact e
      · rename_i ne; exact absurd (Result.ok_injective hwhy2) ne
    subst why1z
    have kind := kind_refused_spec hwhy1 rfl
    have inRange : ∀ c ∈ litChildren node, c < lits.val.length := by
      try simp only [if_pos rfl] at hwhy2
      obtain ⟨b, hb, hwhy2⟩ := (bind_eq_ok _ _ _).mp hwhy2
      split at hwhy2
      · rename_i hbt; subst hbt
        have := children_in_range_spec hb
        intro c hc; have := this c hc; simpa [Slice.len] using this
      · simp at hwhy2
    -- The pushes.
    try simp only [if_pos rfl] at hsw
    obtain ⟨sm, hsm, hsw⟩ := (bind_eq_ok _ _ _).mp hsw
    try simp only [lift] at hsm
    obtain rfl := (Result.ok_injective hsm).symm
    obtain ⟨r1, hr1, hsw⟩ := (bind_eq_ok _ _ _).mp hsw
    obtain rfl := (Result.ok_injective hsw).symm
    have g0 : Good lits.val.length (alloc.vec.Vec.deref_mut seen).1.val work.val := g
    obtain ⟨g1, ⟨ext, hext⟩, kids⟩ := push_children_spec g0 hr1
    have g1' : Good lits.val.length
        ((alloc.vec.Vec.deref_mut seen).2 r1.1).val r1.2.val := g1
    have lenLe := g1'.len_le
    have mono : work.val.length ≤ r1.2.val.length := by rw [hext]; simp
    obtain ⟨w', hlen', pre', closed'⟩ := ih _ (by
        rw [← hM, hcur1']; have := g.len_le; omega)
      ((alloc.vec.Vec.deref_mut seen).2 r1.1) r1.2 cur1 rfl g1' (by rw [hcur1', hext]; simp; omega)
      (by
        intro j hj y hy nd hnd
        rw [hcur1'] at hj
        by_cases e : j = cur.val
        · subst e
          rw [hext, List.getElem?_append_left hc, idx_some hx'] at hy
          obtain rfl := Option.some.inj hy
          rw [hnode''] at hnd
          obtain rfl := Option.some.inj hnd
          exact ⟨kind, fun c hc' => kids c hc' (inRange c hc')⟩
        · have hj' : j < cur.val := by omega
          have hjw : j < work.val.length := by omega
          rw [hext, List.getElem?_append_left hjw] at hy
          obtain ⟨k1, k2⟩ := closed j hj' y hy nd hnd
          refine ⟨k1, fun c hc' => ?_⟩
          rw [hext, List.map_append]; exact List.mem_append_left _ (k2 c hc'))
      h
    refine ⟨w', by omega, fun j hj => ?_, closed'⟩
    rw [pre' j (by omega), hext, List.getElem?_append_left hj]
  · -- The cursor is at the end: the work list is closed.
    rename_i hge
    have hc : ¬ cur.val < work.val.length := by simpa [alloc.vec.Vec.len] using hge
    refine ⟨work.val, le_refl _, fun _ _ => rfl, fun x hx node hnd => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact closed j (by omega) x hj node hnd

/-- `lit_kinds` admits only literals of the pool. -/
theorem lit_kinds_lt {lits : Slice ssa.LitNode} {n : Std.U32} (h : mach_verify.cert.lit_kinds lits n = ok 0#u16) :
    n.val < lits.val.length := by
  unfold mach_verify.cert.lit_kinds at h
  dsimp only at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  rename_i hlt
  simpa [Slice.len, cast_usize] using hlt

/-- **`lit_kinds` accepting** gives `LitKindsCovered` for a program whose literal arena is
`lits`. -/
theorem litKindsCovered_of_ok {p : ssa.SsaProgram} {n : Std.U32}
    (h : mach_verify.cert.lit_kinds (alloc.vec.Vec.deref p.literals) n = ok 0#u16) :
    LitKindsCovered p n.val := by
  unfold mach_verify.cert.lit_kinds at h
  dsimp only at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  rename_i hlt
  have hn : n.val < p.literals.val.length := by
    simpa [Slice.len, cast_usize] using hlt
  obtain ⟨seen, hseen, h⟩ := (bind_eq_ok _ _ _).mp h
  have hseenv : seen.val = List.replicate p.literals.val.length false := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      (Slice.len (alloc.vec.Vec.deref p.literals)) false rfl
    rw [hseen] at spec
    simpa [List.resize, Slice.len] using (WP.spec_ok seen).mp spec
  obtain ⟨pr, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨-, hset⟩ := BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hpr
  obtain ⟨work, hwork, h⟩ := (bind_eq_ok _ _ _).mp h
  have hworkv : work.val = [n] := by
    have := push_ok _ _ _ hwork; simpa using this
  have hs1 : (pr.2 true).val = (List.replicate p.literals.val.length false).set n.val true := by
    rw [hset, hseenv, cast_usize]
  have g : Good p.literals.val.length (pr.2 true).val work.val := by
    rw [hs1, hworkv]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro x hx
      simp at hx; subst hx
      exact ⟨hn, by simp [List.getElem?_set_self, hn]⟩
    · intro c hc
      by_cases e : c = n.val
      · subst e; simp
      · rw [List.getElem?_set_ne (Ne.symm e)] at hc
        simp [List.getElem?_replicate] at hc
  have lits : (alloc.vec.Vec.deref p.literals).val = p.literals.val := by simp
  obtain ⟨w', hlen', pre', closed'⟩ := loop_spec (lits := alloc.vec.Vec.deref p.literals) _
    (pr.2 true) work 0#usize rfl (by rw [lits]; exact g) (by simp)
    (fun j hj => absurd hj (by simp)) h
  rw [lits] at closed'
  have n0 : n.val ∈ w'.map (·.val) := by
    have := pre' 0 (by rw [hworkv]; simp)
    rw [hworkv] at this
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp this
    exact List.mem_map.mpr ⟨_, List.getElem_mem hl, by rw [e]⟩
  have reach : ∀ a b, LitReach p a b → a ∈ w'.map (·.val) → b ∈ w'.map (·.val) := by
    intro a b r
    induction r with
    | refl _ => exact id
    | child hnode hc _ ih =>
      intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact ih ((closed' x hx _ hnode).2 _ hc)
  intro k node r hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (reach _ _ r n0)
  have := (closed' x hx node hk).1
  cases node <;> simp_all [KindOk]

end BeamcProofs.Sim.F0.LitKinds
