/-
L1 gate: the scan the certified build runs before the checked split, `wide_fails_plain`, gives
`ChainsExt.NoHandlerFail`: no split site's failure edge leads into an exception landing.

`block_plain f t` finds the first row of block `t` past its leading runtime checks and requires it
not to be a landing (`GetException` / `CatchValue`), so `handlerAt f t = none` (`handlerAt` looks at
exactly that row, or, for a block of checks only, at the block it jumps to: `block_plain` rejects
that case). `wide_fails_plain` requires it of the failure edge of every `Prim` of a kind the checked
split accepts (`is_split_kind`), and every split site is such a `Prim` (`split_chunks_ok`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChainsExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideUnaliased

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Gate

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok loop_ind)

theorem is_runtime_check_eq (i : ssa.SsaInstr) : lower_rt.is_runtime_check i = ok (isRuntimeCheck i) := by
  cases i <;> rfl

theorem is_landing_false {i : ssa.SsaInstr} (h : lower_rt.is_landing i = ok false) :
    ∀ d a fl, i ≠ .Prim d .GetException a fl ∧ i ≠ .Prim d .CatchValue a fl := by
  intro d a fl
  constructor <;> rintro rfl <;> simp [lower_rt.is_landing] at h

/-- The scan past the leading runtime checks. -/
theorem block_plain_loop_spec {instrs : alloc.vec.Vec ssa.SsaInstr} {k : Std.Usize}
    (h : lower_rt.block_plain_loop instrs 0#usize = ok k) :
    k.val ≤ instrs.val.length ∧
      (∀ j (hj : j < instrs.val.length), j < k.val → isRuntimeCheck (instrs.val[j]'hj) = true) ∧
      ∀ hk : k.val < instrs.val.length, isRuntimeCheck (instrs.val[k.val]'hk) = false := by
  unfold lower_rt.block_plain_loop at h
  refine loop_ind _ (fun (z : Std.Usize) => instrs.val.length - z.val)
    (fun z => z.val ≤ instrs.val.length ∧
      ∀ j (hj : j < instrs.val.length), j < z.val → isRuntimeCheck (instrs.val[j]'hj) = true)
    (fun k => k.val ≤ instrs.val.length ∧
      (∀ j (hj : j < instrs.val.length), j < k.val → isRuntimeCheck (instrs.val[j]'hj) = true) ∧
      ∀ hk : k.val < instrs.val.length, isRuntimeCheck (instrs.val[k.val]'hk) = false) ?_ _ _
    ⟨by simp, fun j _ hj => by simp at hj⟩ h
  intro z ⟨hz, pre⟩
  constructor
  · intro y hy
    simp only [lower_rt.block_plain_loop.body] at hy
    split at hy
    · obtain ⟨si, hsi, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨b, hb, hy⟩ := (bind_eq_ok _ _ _).mp hy
      rw [is_runtime_check_eq] at hb
      have hb' := Result.ok_injective hb
      subst hb'
      split at hy
      · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy
      · rename_i notCheck
        simp at hy; subst hy
        exact ⟨hz, pre, fun _ => by simpa using notCheck⟩
    · rename_i hge
      simp at hy; subst hy
      refine ⟨hz, pre, fun hk => ?_⟩
      exfalso; apply hge; simpa [alloc.vec.Vec.len] using hk
  · intro z' hz'
    simp only [lower_rt.block_plain_loop.body] at hz'
    split at hz'
    · obtain ⟨si, hsi, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨b, hb, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      rw [is_runtime_check_eq] at hb
      have hb' := Result.ok_injective hb
      subst hb'
      split at hz'
      · rename_i isCheck
        obtain ⟨k1, hk1, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
        simp at hz'; subst hz'
        have := add1_ok _ _ hk1
        refine ⟨⟨by omega, fun j hj hjk => ?_⟩, by omega⟩
        by_cases e : j < z.val
        · exact pre j hj e
        · have : j = z.val := by omega
          subst this
          exact isCheck
      · simp at hz'
    · simp at hz'

theorem dropWhile_eq_drop {α : Type} {p : α → Bool} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), (∀ j (hj : j < l.length), j < k → p (l[j]'hj) = true) →
      p (l[k]'hk) = false → l.dropWhile p = l.drop k
  | [], _, hk, _, _ => by simp at hk
  | x :: xs, 0, _, _, post => by
    simp only [List.getElem_cons_zero] at post
    simp [post]
  | x :: xs, k + 1, hk, pre, post => by
    have x0 := pre 0 (by simp) (by omega)
    simp only [List.getElem_cons_zero] at x0
    rw [List.dropWhile_cons_of_pos x0, List.drop_succ_cons]
    exact dropWhile_eq_drop xs k (by simp at hk; omega)
      (fun j hj hjk => by
        have := pre (j + 1) (by simp; omega) (by omega)
        simpa only [List.getElem_cons_succ] using this)
      (by simpa using post)

/-- A row the scan checks is good: when the split would take its failure edge `t`, block `t` is
plain. -/
def RowPlain (f : ssa.SsaFunction) (i : ssa.SsaInstr) : Prop :=
  ∀ t, lower_rt.split_kind_fail i = ok (some t) → lower_rt.block_plain f t = ok true

theorem wide_fails_plain_inner {f : ssa.SsaFunction} {b : Std.Usize}
    (hb : b.val < f.blocks.val.length) {o0 r : Bool}
    (h : lower_rt.wide_fails_plain_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types o0 b 0#usize = ok r) :
    r = true → o0 = true ∧ ∀ k (hk : k < (f.blocks.val[b.val]'hb).instrs.val.length),
      RowPlain f ((f.blocks.val[b.val]'hb).instrs.val[k]'hk) := by
  unfold lower_rt.wide_fails_plain_loop0_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => (f.blocks.val[b.val]'hb).instrs.val.length - z.2.val)
    (fun z => z.2.val ≤ (f.blocks.val[b.val]'hb).instrs.val.length ∧ (z.1 = true → o0 = true ∧
      ∀ k (hk : k < (f.blocks.val[b.val]'hb).instrs.val.length), k < z.2.val →
        RowPlain f ((f.blocks.val[b.val]'hb).instrs.val[k]'hk)))
    (fun r => r = true → o0 = true ∧ ∀ k (hk : k < (f.blocks.val[b.val]'hb).instrs.val.length),
      RowPlain f ((f.blocks.val[b.val]'hb).instrs.val[k]'hk)) ?_ _ _
    ⟨by simp, fun e => ⟨e, fun k _ hk => by simp at hk⟩⟩ h
  rintro ⟨o, k⟩ ⟨hk, inv⟩
  dsimp only at hk inv
  constructor
  · intro y hy
    simp only [lower_rt.wide_fails_plain_loop0_loop0.body] at hy
    obtain ⟨sb, hsb, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsb
    try dsimp only at hy
    split at hy
    · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      simp at hy; subst hy
      intro e
      obtain ⟨e0, all⟩ := inv e
      refine ⟨e0, fun j hj => all j hj ?_⟩
      have : (f.blocks.val[b.val]'hb).instrs.val.length ≤ k.val := by
        simpa [alloc.vec.Vec.len] using hge
      omega
  · intro z' hz'
    simp only [lower_rt.wide_fails_plain_loop0_loop0.body] at hz'
    obtain ⟨sb, hsb, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsb
    try dsimp only at hz'
    split at hz'
    · rename_i hlt
      have hlt' : k.val < (f.blocks.val[b.val]'hb).instrs.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨si, hsi, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨o', ho', hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨o2, ho2, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨k1, hk1, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      simp at hz'; subst hz'
      have := add1_ok _ _ hk1
      dsimp only
      refine ⟨⟨by omega, fun e => ?_⟩, by omega⟩
      -- the new flag is true only if the old one was and this row is plain
      have step : o2 = true → o = true ∧ RowPlain f ((f.blocks.val[b.val]'hb).instrs.val[k.val]'hlt') := by
        intro e2
        cases o' with
        | none =>
          simp at ho2; subst ho2
          refine ⟨e2, fun t ht => ?_⟩
          rw [ho'] at ht; simp at ht
        | some t =>
          try dsimp only at ho2
          obtain ⟨b1, hb1, ho2⟩ := (bind_eq_ok _ _ _).mp ho2
          split at ho2
          · rename_i hb1t
            simp at ho2; subst ho2
            refine ⟨e2, fun t' ht' => ?_⟩
            rw [ho'] at ht'
            have := Result.ok_injective ht'
            simp at this; subst this
            rw [← hb1t]; exact hb1
          · simp at ho2; subst ho2; simp at e2
      obtain ⟨eo, row⟩ := step e
      obtain ⟨e0, all⟩ := inv eo
      refine ⟨e0, fun j hj hjk => ?_⟩
      by_cases jk : j < k.val
      · exact all j hj jk
      · have : j = k.val := by omega
        subst this; exact row
    · simp at hz'

/-- **`wide_fails_plain`**: every row whose failure edge the split would take leads to a plain
block. -/
theorem wide_fails_plain_spec {f : ssa.SsaFunction} (h : lower_rt.wide_fails_plain f = ok true) :
    ∀ b (hb : b < f.blocks.val.length) k (hk : k < (f.blocks.val[b]'hb).instrs.val.length),
      RowPlain f ((f.blocks.val[b]'hb).instrs.val[k]'hk) := by
  unfold lower_rt.wide_fails_plain lower_rt.wide_fails_plain_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => z.2.val ≤ f.blocks.val.length ∧ (z.1 = true →
      ∀ b (hb : b < f.blocks.val.length), b < z.2.val →
        ∀ k (hk : k < (f.blocks.val[b]'hb).instrs.val.length),
          RowPlain f ((f.blocks.val[b]'hb).instrs.val[k]'hk)))
    (fun r => r = true → ∀ b (hb : b < f.blocks.val.length)
        k (hk : k < (f.blocks.val[b]'hb).instrs.val.length),
          RowPlain f ((f.blocks.val[b]'hb).instrs.val[k]'hk)) ?_ _ _
    ⟨by simp, fun _ b _ hb => by simp at hb⟩ h rfl
  rintro ⟨o, c⟩ ⟨hc, inv⟩
  try dsimp only at hc inv
  constructor
  · intro y hy
    simp only [lower_rt.wide_fails_plain_loop0.body] at hy
    split at hy
    · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      simp at hy; subst hy
      intro e b hb k hk
      exact inv e b hb (by simp [alloc.vec.Vec.len] at hge; omega) k hk
  · intro z' hz'
    simp only [lower_rt.wide_fails_plain_loop0.body] at hz'
    split at hz'
    · rename_i hlt
      have hlt' : c.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨o2, ho2, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨c1, hc1, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      simp at hz'; subst hz'
      have := add1_ok _ _ hc1
      dsimp only
      refine ⟨⟨by omega, fun e b hb hbc k hk => ?_⟩, by omega⟩
      obtain ⟨eo, rows⟩ := wide_fails_plain_inner hlt' ho2 e
      by_cases bc : b < c.val
      · exact inv eo b hb bc k hk
      · have : b = c.val := by omega
        subst this; exact rows k hk
    · simp at hz'

/-- An export row fits its function: when its function id is in range, the function's parameter
count is the row's arity. -/
def ExportRowFits (prog : ssa.SsaProgram) (row : Std.U32 × Std.U32 × Std.U32 × ssa.FuncId) : Prop :=
  ∀ (h : row.2.2.2.val < prog.functions.val.length),
    (prog.functions.val[row.2.2.2.val]'h).param_types.val.length = row.2.2.1.val

/-- **`export_rows_arity`**: every export row fits its function. -/
theorem export_rows_arity_spec {prog : ssa.SsaProgram} (h : lower_rt.export_rows_arity prog = ok true) :
    ∀ i (hi : i < prog.exports.val.length), ExportRowFits prog (prog.exports.val[i]'hi) := by
  unfold lower_rt.export_rows_arity lower_rt.export_rows_arity_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => prog.exports.val.length - z.2.val)
    (fun z => z.2.val ≤ prog.exports.val.length ∧ (z.1 = true →
      ∀ i (hi : i < prog.exports.val.length), i < z.2.val → ExportRowFits prog (prog.exports.val[i]'hi)))
    (fun r => r = true → ∀ i (hi : i < prog.exports.val.length), ExportRowFits prog (prog.exports.val[i]'hi))
    ?_ _ _ ⟨by simp, fun _ i _ hi => by simp at hi⟩ h rfl
  rintro ⟨o, c⟩ ⟨hc, inv⟩
  try dsimp only at hc inv
  constructor
  · intro y hy
    simp only [lower_rt.export_rows_arity_loop.body] at hy
    split at hy
    · exfalso
      obtain ⟨⟨_, _, _, _⟩, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      simp at hy; subst hy
      intro e i hi
      exact inv e i hi (by simp [alloc.vec.Vec.len] at hge; omega)
  · intro z' hz'
    simp only [lower_rt.export_rows_arity_loop.body] at hz'
    split at hz'
    · rename_i hlt
      have hlt' : c.val < prog.exports.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨⟨m, n, a, fi⟩, hrow, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨_, hrow⟩ := vidx_ok _ _ _ hrow
      obtain ⟨id, hid, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨o2, ho2, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      obtain ⟨c1, hc1, hz'⟩ := (bind_eq_ok _ _ _).mp hz'
      simp at hz'; subst hz'
      have := add1_ok _ _ hc1
      have hidv : id.val = fi.val := by
        simp only [lift] at hid
        have := Result.ok_injective hid
        subst this; simp
      dsimp only
      refine ⟨⟨by omega, fun e i hi hic => ?_⟩, by omega⟩
      have step : o2 = true → o = true ∧ ExportRowFits prog (prog.exports.val[c.val]'hlt') := by
        intro e2
        rw [← hrow]
        split at ho2
        · rename_i idlt
          obtain ⟨sf, hsf, ho2⟩ := (bind_eq_ok _ _ _).mp ho2
          obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsf
          obtain ⟨a', ha', ho2⟩ := (bind_eq_ok _ _ _).mp ho2
          split at ho2
          · simp at ho2; subst ho2; simp at e2
          · rename_i eqa
            simp at ho2; subst ho2
            refine ⟨e2, fun hlen => ?_⟩
            simp only [lift] at ha'
            have := Result.ok_injective ha'
            subst this
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at eqa
            have ev := congrArg UScalar.val eqa
            simp only [alloc.vec.Vec.len] at ev
            dsimp only
            have : (prog.functions.val[fi.val]'hlen) = prog.functions.val[id.val]'(by omega) := by
              simp [hidv]
            rw [this]; simpa using ev
        · rename_i idge
          simp at ho2; subst ho2
          refine ⟨e2, fun hlen => ?_⟩
          exfalso; apply idge
          dsimp only at hlen
          first
            | (simp only [alloc.vec.Vec.len]; scalar_tac)
            | (simp [alloc.vec.Vec.len]; omega)
      obtain ⟨eo, row⟩ := step e
      by_cases ic : i < c.val
      · exact inv eo i hi ic
      · have : i = c.val := by omega
        subst this; exact row
    · simp at hz'

/-- **`block_plain`**: the block is no exception landing. -/
theorem block_plain_handler {f : ssa.SsaFunction} {t : Std.Usize} (h : lower_rt.block_plain f t = ok true)
    (e : ssa.BlockId) (he : e.val = t.val) : handlerAt f e = none := by
  unfold lower_rt.block_plain at h
  try dsimp only at h
  split at h
  · obtain ⟨sb, hsb, h1⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨htl, rfl⟩ := vidx_ok _ _ _ hsb
    obtain ⟨k, hk, h2⟩ := (bind_eq_ok _ _ _).mp h1
    obtain ⟨kle, pre, post⟩ := block_plain_loop_spec hk
    split at h2
    · rename_i klt
      have klt' : k.val < (f.blocks.val[t.val]'htl).instrs.val.length := by
        simpa [alloc.vec.Vec.len] using klt
      obtain ⟨si, hsi, h3⟩ := (bind_eq_ok _ _ _).mp h2
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨b, hb, h4⟩ := (bind_eq_ok _ _ _).mp h3
      cases b
      · have notLanding := is_landing_false hb
        have drop : afterReductionHeader (f.blocks.val[t.val]'htl).instrs.val =
            (f.blocks.val[t.val]'htl).instrs.val[k.val]'klt' ::
              (f.blocks.val[t.val]'htl).instrs.val.drop (k.val + 1) := by
          unfold afterReductionHeader
          rw [dropWhile_eq_drop _ k.val klt' pre (post klt'), List.drop_eq_getElem_cons klt']
        have row : f.blocks.val[e.val]? = some (f.blocks.val[t.val]'htl) := by
          rw [he]; exact List.getElem?_eq_getElem htl
        generalize hx : (f.blocks.val[t.val]'htl).instrs.val[k.val]'klt' = x at drop notLanding
        unfold handlerAt
        simp only [row, Option.bind_eq_bind, Option.bind_some, drop]
        split
        · rename_i d a heq
          cases heq
          exact absurd rfl ((notLanding _ _ _).2)
        · rename_i d a heq
          cases heq
          exact absurd rfl ((notLanding _ _ _).1)
        · rename_i heq
          cases heq
        · rfl
      · simp at h4
    · simp at h2
  · simp at h

open Handlers Outer Rows3 Check ProgramLevel ExtCongr in
/-- The rows before a split and after it have the same head kind. -/
theorem tri_headKind_old {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : headKind old = headKind new := by
  induction r with
  | nil => rfl
  | keep i _ ih =>
    rw [headKind_append, headKind_append, ih]
  | split i chunk types n0 _ _ _ _ ok ih =>
    rw [headKind_append, headKind_append, ih]
    obtain ⟨pi, r, rest, hc, pr⟩ := site_plain ok
    have hc' : chunk.val = r :: rest := by simpa using hc
    split
    · rw [headKind_plain pi [], hc', headKind_plain pr]
    · rfl

open Rows3 in
/-- A split site's wide row is a row of the old block, and its chunk passed `split_chunks_ok`. -/
theorem tri_site_mem {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    ∀ site ∈ sites, site.i ∈ old ∧ ∃ n0 types,
      lower_rt.split_chunks_ok site.i (alloc.vec.Vec.deref site.chunk) n0 types = ok true := by
  induction r with
  | nil => intro site h; simp at h
  | keep i _ ih =>
    intro site h
    obtain ⟨m, ok⟩ := ih site h
    exact ⟨List.mem_append_left _ m, ok⟩
  | split i chunk types n0 _ _ _ _ ok ih =>
    intro site h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨m, ok⟩ := ih site h
      exact ⟨List.mem_append_left _ m, ok⟩
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨List.mem_append_right _ (List.mem_singleton_self _), _, _, ok⟩

open Handlers Outer Rows3 Check ProgramLevel ExtCongr in
/-- **The function and its split have the same handler blocks.** -/
theorem handler_same_fg {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : HandlerSame f g := by
  apply handlerSame_of_rows
  intro b
  by_cases hb : b < f.blocks.val.length
  · have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
    have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
    rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hb]
    obtain ⟨⟨-, -, ht⟩, -, -⟩ := s.blocks b hb hg hu
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨(tri_headKind_old (s.tri hb hg hu)).symm, ht⟩
  · rw [List.getElem?_eq_none (by rw [s.glen]; omega), List.getElem?_eq_none (by omega)]

theorem is_split_kind_of_put {op : ssa.PrimOp} {kind : U8} (hk : lower_rt.map_put_kind op = ok kind)
    (nz : kind.val ≠ 0) : lower_rt.is_split_kind op = ok true := by
  have ne : kind ≠ 0#u8 := by intro e; subst e; simp at nz
  cases op <;> simp_all [lower_rt.is_split_kind]

open Check in
theorem split_kind_fail_site {i : ssa.SsaInstr} {chunk : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok i chunk n0 types = ok true) :
    ∀ t, rawFailure i = some t → lower_rt.split_kind_fail i = ok (some (UScalar.cast .Usize t)) := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := split_chunks_ok_cases h
  have sk : lower_rt.is_split_kind op = ok true := by
    rcases kinds with ⟨kind, hk, nz, _⟩ | ⟨size, idxs, inplace, rfl, _⟩ | ⟨rfl, _⟩
    · exact is_split_kind_of_put hk nz
    · rfl
    · rfl
  intro t ht
  simp only [rawFailure] at ht
  subst ht
  simp [lower_rt.split_kind_fail, sk, lift]

open ChainsExt ProgramLevel in
/-- **L1 gate**: a function that passed `wide_fails_plain` gives the split premise
`NoHandlerFail`. -/
theorem noHandlerFail {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) (plain : lower_rt.wide_fails_plain f = ok true) : NoHandlerFail s := by
  intro b site hs
  by_cases h : b < f.blocks.val.length ∧ b < g.blocks.val.length ∧ b < u.blocks.val.length
  · obtain ⟨mem, n0, types, ok⟩ := tri_site_mem (s.tri h.1 h.2.1 h.2.2) site hs
    obtain ⟨k, hk, ek⟩ := List.getElem_of_mem mem
    have row := wide_fails_plain_spec plain b h.1 k hk
    rw [ek] at row
    cases hf : rawFailure site.i with
    | none => rfl
    | some t =>
      have sk := split_kind_fail_site ok t hf
      have bp := row _ sk
      simp only [Option.bind_some]
      rw [handler_same_fg s t]
      exact block_plain_handler bp t (by simp)
  · unfold Setup.sitesAt at hs
    rw [dif_neg h] at hs
    simp at hs

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Gate
