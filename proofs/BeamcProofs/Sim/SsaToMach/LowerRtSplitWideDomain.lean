/-
L1 gate: **the checked split stays in the domain of `programExt`.** If `f` translates, so does its
checked split `g` (`functionExt_split_some`): every row of `g` is a row of `f` (translated by shape)
or a chunk row of a split site, a non-BIF `Prim` whose failure target is the site's, which the
`ChainOut` of the site translates (`chainOut_of`), and whose failure edge enters no exception
landing (`NoHandlerFail`). Waits stay last in their blocks (`Tri.waitLast`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideGate
import BeamcProofs.Sim.SsaToMach.LowerRtProgram

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Domain

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Chain Chains
open BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

/-! ## Waits stay last -/

theorem chunk_no_wait {i : ssa.SsaInstr} {chunk : alloc.vec.Vec ssa.SsaInstr} {n0 : Usize}
    {types : alloc.vec.Vec ssa.ValType}
    (ok : lower_rt.split_chunks_ok i (alloc.vec.Vec.deref chunk) n0 (alloc.vec.Vec.deref types) = ok true) :
    ∀ x ∈ chunk.val, isWait x = false := by
  obtain ⟨_, _, _, _, _, _, rows⟩ := split_chunks_shape ok
  intro x hx
  obtain ⟨rd, op, ra, rfl, _⟩ := rows x (by rw [deref_val]; exact hx)
  rfl

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.noWait {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    (∀ x ∈ old, isWait x = false) → ∀ x ∈ new, isWait x = false := by
  induction r with
  | nil => intro _ x hx; cases hx
  | keep i r ih =>
    intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ (by simp)
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · exact chunk_no_wait ok x hx

/-- **Waits stay last** in a split block. -/
theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.waitLast {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) (h : WaitLast old) : WaitLast new := by
  rw [waitLast_iff_dropLast] at h ⊢
  cases r with
  | nil => intro x hx; simp at hx
  | keep i r =>
    simp only [List.dropLast_concat] at h ⊢
    exact r.noWait h
  | split i chunk types n0 r e1 e2 e3 ok =>
    simp only [List.dropLast_concat] at h
    intro x hx
    have hx' := List.mem_of_mem_dropLast hx
    rcases List.mem_append.mp hx' with hx' | hx'
    · exact r.noWait h x hx'
    · exact chunk_no_wait ok x hx'

/-- Every row of a split block is a row of the old block or a chunk row of a site. -/
theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.row_cases {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) {j : Nat} {i : ssa.SsaInstr}
    (at_ : new[j]? = some i) :
    i ∈ old ∨ ∃ s ∈ sites, ∃ (q : Nat) (hq : q < s.len), j = s.k + q ∧ i = s.chunk.val[q]'hq := by
  have hj := (List.getElem?_eq_some_iff.mp at_).1
  rcases r.kept j hj with ⟨s, hs, lo, hi⟩ | ⟨i', hi', e, _⟩
  · right
    have sok := r.sites_ok s hs
    refine ⟨s, hs, j - s.k, by omega, by omega, ?_⟩
    have := sok.newAt (j - s.k) (by omega)
    rw [show s.k + (j - s.k) = j by omega, at_] at this
    exact Option.some.inj this
  · left
    rw [at_] at e
    obtain rfl := Option.some.inj e
    exact hi'


/-! ## The split's temporaries are terms -/

theorem split_chunks_ok_terms {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    ∀ i (hi : i < types.val.length), n0.val ≤ i → types.val[i] = .Term := by
  obtain ⟨dsts, op, args, fail, rfl, c⟩ := Check.split_chunks_ok_cases h
  rcases c with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · exact (Check.map_put_chain_ok_spec hk nz hc).2.2.2.2.2.2
  · exact (Check.update_record_chain_ok_spec hc).2.2.2.2.2.2
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, terms⟩ := Check.map_get_chunks_ok_spec hc
    exact terms

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.terms {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    ∀ i (hi : i < V.length), t0 ≤ i → i < t → V[i] = .Term := by
  induction r with
  | nil => intro i _ lo hi; omega
  | keep i r ih => exact ih
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    rename_i old0 new0 pad0 t1 sites0
    intro j hj lo hi
    by_cases early : j < t1
    · exact ih j hj lo early
    · have inT : j < types.val.length := hi
      have term := split_chunks_ok_terms ok j (by rw [deref_val]; exact inT) (by rw [e1]; omega)
      simp only [deref_val] at term
      obtain ⟨rest, hrest⟩ := e3
      have : V[j] = types.val[j] := by
        subst hrest; exact List.getElem_append_left inT
      rw [this]; exact term

/-- **The split adds only term-typed temporaries.** -/
theorem split_types {f g : ssa.SsaFunction} {all : U32}
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true)) :
    ∀ id : Nat, g.val_types.val[id]? = f.val_types.val[id]? ∨
      (f.val_types.val[id]? = none ∧ g.val_types.val[id]? = some .Term) := by
  obtain ⟨_, _, _, _, _, _, _, pre, glen, T, T0, Tn, each⟩ := split_checked_spec h
  intro id
  by_cases lt : id < f.val_types.val.length
  · left
    obtain ⟨rest, hrest⟩ := pre
    rw [← hrest, List.getElem?_append_left lt]
  by_cases lt' : id < g.val_types.val.length
  · right
    refine ⟨List.getElem?_eq_none (by omega), ?_⟩
    rw [List.getElem?_eq_getElem lt']
    congr 1
    -- the block whose rows added `id`
    have reach : ∀ n ≤ f.blocks.val.length, ∀ i (hi : i < g.val_types.val.length),
        T 0 ≤ i → i < T n → g.val_types.val[i] = .Term := by
      intro n
      induction n with
      | zero => intro _ i _ lo hi; omega
      | succ n ih =>
        intro hn i hi lo hup
        by_cases e : i < T n
        · exact ih (by omega) i hi lo e
        · have h1 : n < f.blocks.val.length := by omega
          have h2 : n < g.blocks.val.length := by rw [glen]; exact h1
          obtain ⟨_, rows⟩ := each n h1 h2
          obtain ⟨pad, sites, tri⟩ := rows.tri
          exact tri.terms i hi (by omega) hup
    exact reach f.blocks.val.length le_rfl id lt' (by rw [T0]; omega) (by rw [Tn]; exact lt')
  · left
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]


/-! ## The split function translates -/

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
theorem continuation_transfer {f g : ssa.SsaFunction}
    (params : ∀ j : Nat, (g.blocks.val[j]?).map (·.params.val.length) = (f.blocks.val[j]?).map (·.params.val.length))
    {base base' : Nat} {fl : Option ssa.BlockId} {x : Option Nat} (h : continuation f base fl = some x) :
    ∃ y, continuation g base' fl = some y := by
  cases fl with
  | none => exact ⟨none, rfl⟩
  | some t =>
    have pj := params t.val
    unfold continuation at h ⊢
    cases hf : f.blocks.val[t.val]? with
    | none => simp [hf] at h
    | some bf =>
      cases hg : g.blocks.val[t.val]? with
      | none => rw [hf, hg] at pj; cases pj
      | some bg =>
        rw [hf, hg] at pj
        simp only [Option.map_some, Option.some.injEq] at pj
        try simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
        have e : bg.params.val.isEmpty = bf.params.val.isEmpty := by
          cases h1 : bg.params.val with
          | nil =>
            cases h2 : bf.params.val with
            | nil => rfl
            | cons _ _ => rw [h1, h2] at pj; simp at pj
          | cons _ _ =>
            cases h2 : bf.params.val with
            | nil => rw [h1, h2] at pj; simp at pj
            | cons _ _ => rfl
        show ∃ y, (do let b ← g.blocks.val[t.val]?
                      if b.params.val.isEmpty = true then some (some (blockPc g base' t.val)) else none) = some y
        rw [hg]
        show ∃ y, (if bg.params.val.isEmpty = true then some (some (blockPc g base' t.val)) else none) = some y
        rw [e]
        split at h
        · rename_i heq
          rw [if_pos heq]; exact ⟨_, rfl⟩
        · cases h

section
variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.params (s : Setup p sl f g u) :
    ∀ j : Nat, (g.blocks.val[j]?).map (·.params.val.length) = (f.blocks.val[j]?).map (·.params.val.length) := by
  intro j
  by_cases hj : j < f.blocks.val.length
  · have hg : j < g.blocks.val.length := by rw [s.glen]; exact hj
    have hu : j < u.blocks.val.length := by rw [s.ulen]; exact hg
    obtain ⟨⟨_, pe, _⟩, _⟩ := s.blocks j hj hg hu
    rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hj]
    simp [pe]
  · rw [List.getElem?_eq_none (by rw [s.glen]; omega), List.getElem?_eq_none (by omega)]

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.sameShape (s : Setup p sl f g u) : SameShape f g := by
  obtain ⟨all, h⟩ := s.split
  exact ⟨split_types h, (split_checked_spec h).2.1, s.params⟩

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.handlers (s : Setup p sl f g u) : ∀ e, handlerAt g e = handlerAt f e := by
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  intro e
  rw [← Handlers.handler_same s e]
  exact handlers_of_layout .heap shape.2 e

/-- **The checked split translates** wherever the original does. -/
theorem functionExt_split_some (s : Setup p sl f g u) (ff : FFacts f) (nh : ChainsExt.NoHandlerFail s)
    (waits : WaitsLast f) {link next : Link} (cover : LinkCovers link next)
    {names : ExtCtx} {base base' : Nat} {code : Array Block}
    (lowered : functionExt names f base link = some code) {World : Type} (runtime : Runtime World) :
    ∃ code', functionExt names g base' next = some code' := by
  have same := s.sameShape
  have handlers := s.handlers
  cases hf : f.blocks.val.head? with
  | none => simp [functionExt, hf] at lowered
  | some ef =>
    have f0 : 0 < f.blocks.val.length := by
      cases hl : f.blocks.val with
      | nil => rw [hl] at hf; cases hf
      | cons _ _ => simp
    have g0 : 0 < g.blocks.val.length := by rw [s.glen]; exact f0
    have u0 : 0 < u.blocks.val.length := by rw [s.ulen]; exact g0
    obtain ⟨⟨_, pe0, _⟩, _⟩ := s.blocks 0 f0 g0 u0
    have hef : ef = f.blocks.val[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem f0] at hf; exact (Option.some.inj hf).symm
    have hg : g.blocks.val.head? = some (g.blocks.val[0]) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem g0]
    apply functionExt_of_rows hg
    · intro row rg k i atRow atK
      have hrg : row < g.blocks.val.length := (List.getElem?_eq_some_iff.mp atRow).1
      have hrf : row < f.blocks.val.length := by rw [← s.glen]; exact hrg
      have hru : row < u.blocks.val.length := by rw [s.ulen]; exact hrg
      have rgEq : rg = g.blocks.val[row] := (Option.some.inj ((List.getElem?_eq_getElem hrg).symm.trans atRow)).symm
      subst rgEq
      obtain ⟨⟨_, _, term⟩, _⟩ := s.blocks row hrf hrg hru
      have atF : f.blocks.val[row]? = some f.blocks.val[row] := List.getElem?_eq_getElem hrf
      obtain ⟨rowsF, builtF⟩ := functionExt_block hf lowered atF
      have tri := s.tri hrf hrg hru
      have entryEq : (g.blocks.val[0]).params.val = ef.params.val := by rw [hef, pe0]
      rw [entryEq]
      rcases tri.row_cases atK with member | ⟨site, hs, q, hq, rfl, rfl⟩
      · -- a row of `f`
        obtain ⟨k', atK'⟩ := List.getElem?_of_mem member
        obtain ⟨rowF, _, translated⟩ := (blockExt_rows builtF).2.1 k' i atK'
        refine same.instrExt_some handlers cover translated fun wait found => ?_
        have wl := tri.waitLast (waits row f.blocks.val[row] atF)
        have last := wl k i atK wait
        unfold resumeAt at found ⊢
        rw [if_pos last, term]
        split at found
        · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp found
          obtain ⟨e', he'⟩ := same.resumeEdge_some (base' := base') he
          rw [he']
          rfl
        · simp at found
      · -- a chunk row of a split site
        have sok := tri.sites_ok site hs
        obtain ⟨dsts, op, args, fail, hi, notBif, rowsShape⟩ := split_chunks_shape sok.ok
        obtain ⟨k', atK'⟩ := List.getElem?_of_mem sok.orig
        obtain ⟨rowF, _, translatedF⟩ := (blockExt_rows builtF).2.1 k' site.i atK'
        rw [hi] at translatedF
        obtain ⟨fb, hfb⟩ := ChainsExt.instrExt_cont_prim notBif translatedF
        have facts : OrigFacts site.i site.n0.val := by
          have f0' := ff.prim atF sok.orig sok.ok
          refine Chains.OrigFacts.mono f0' ?_
          have := s.T_mono row (Nat.le_of_lt hrf)
          have := sok.n0
          rw [s.T0] at *
          omega
        have co := Classical.choice (chainOut_of (f := g) (base := base') (entry := ef.params.val)
          (link := next) sok.ok facts (fun fl hfl => by
            rw [hi] at hfl; simp [instrFailBlock] at hfl; subst hfl
            exact continuation_transfer s.params hfb) runtime g.mod_atom.val)
        have il : q < site.chunk.val.length := hq
        obtain ⟨hj, hmap⟩ := mapM_get co.translated q (by rw [deref_val]; exact il)
        obtain ⟨rd, op', ra, hrow, notBif'⟩ := rowsShape (site.chunk.val[q]'il)
          (by rw [deref_val]; exact List.getElem_mem il)
        have e : (alloc.vec.Vec.deref site.chunk).val[q]'(by rw [deref_val]; exact il) =
            site.chunk.val[q]'il := by simp
        rw [e] at hmap
        have hpi : instr g base' ef.params.val (site.chunk.val[q]'il) next = some (.prim (co.prows[q]'(by simpa using hj))) := by
          rw [hmap]; simp
        have noH : (rawFailure (site.chunk.val[q]'il)).bind (exceptionTarget g base') = none := by
          rw [hrow]
          have n0 := nh row site hs
          rw [hi] at n0
          exact ChainsExt.exceptionTarget_none n0 base'
        have hce : callEdge (site.chunk.val[q]'il) = none := by
          rw [hrow]; exact ChainsExt.callEdge_prim notBif'
        exact ⟨_, RowsAtExt.instrExt_prim hce hpi noH⟩
    · intro row rg atRow
      have hrg : row < g.blocks.val.length := (List.getElem?_eq_some_iff.mp atRow).1
      have hrf : row < f.blocks.val.length := by rw [← s.glen]; exact hrg
      have hru : row < u.blocks.val.length := by rw [s.ulen]; exact hrg
      have rgEq : rg = g.blocks.val[row] := (Option.some.inj ((List.getElem?_eq_getElem hrg).symm.trans atRow)).symm
      subst rgEq
      obtain ⟨⟨_, _, term⟩, _⟩ := s.blocks row hrf hrg hru
      have atF : f.blocks.val[row]? = some f.blocks.val[row] := List.getElem?_eq_getElem hrf
      obtain ⟨rowsF, builtF⟩ := functionExt_block hf lowered atF
      simp only [blockExt, Option.bind_eq_bind, Option.bind_eq_some_iff] at builtF
      obtain ⟨body, _, last, hl, _⟩ := builtF
      have entryEq : (g.blocks.val[0]).params.val = ef.params.val := by rw [hef, pe0]
      rw [entryEq, term]
      exact same.termBlockExt_some cover hl

end


/-! ## Waits, closures and callee headers of the split and padded functions -/

theorem site_prim {i : ssa.SsaInstr} {chunk : alloc.vec.Vec ssa.SsaInstr} {n0 : Usize}
    {types : alloc.vec.Vec ssa.ValType}
    (ok : lower_rt.split_chunks_ok i (alloc.vec.Vec.deref chunk) n0 (alloc.vec.Vec.deref types) = ok true) :
    isWait i = false ∧ Opt.Extracted.TcoConcrete.instrMakeFun i = none := by
  obtain ⟨dsts, op, args, fail, rfl, _⟩ := split_chunks_shape ok
  exact ⟨rfl, rfl⟩

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.noWaitPad {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    (∀ x ∈ old, isWait x = false) → ∀ x ∈ pad, isWait x = false := by
  induction r with
  | nil => intro _ x hx; cases hx
  | keep i r ih =>
    intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ (by simp)
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · rfl
      · exact (site_prim ok).1
      · rfl

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.waitLastPad {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) (h : WaitLast old) : WaitLast pad := by
  rw [waitLast_iff_dropLast] at h ⊢
  cases r with
  | nil => intro x hx; simp at hx
  | keep i r =>
    simp only [List.dropLast_concat] at h ⊢
    exact r.noWaitPad h
  | split i chunk types n0 r e1 e2 e3 ok =>
    simp only [List.dropLast_concat] at h
    intro x hx
    have hx' := List.mem_of_mem_dropLast hx
    rcases List.mem_append.mp hx' with hx' | hx'
    · exact r.noWaitPad h x hx'
    · simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at hx'
      rcases hx' with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · rfl
      · exact (site_prim ok).1
      · rfl

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3.Tri.makeFuns {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    new.filterMap Opt.Extracted.TcoConcrete.instrMakeFun = old.filterMap Opt.Extracted.TcoConcrete.instrMakeFun := by
  induction r with
  | nil => rfl
  | keep i r ih => simp only [List.filterMap_append, ih]
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    rw [List.filterMap_append, List.filterMap_append, ih]
    congr 1
    have none : chunk.val.filterMap Opt.Extracted.TcoConcrete.instrMakeFun = [] := by
      obtain ⟨_, _, _, _, _, _, rows⟩ := split_chunks_shape ok
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      obtain ⟨rd, op, ra, rfl, _⟩ := rows x (by rw [deref_val]; exact hx)
      rfl
    rw [none]
    simp [(site_prim ok).2]

section
variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.makeFuns (s : Setup p sl f g u) :
    g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns =
      f.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns := by
  have maps : g.blocks.val.map Opt.Extracted.TcoConcrete.blockMakeFuns =
      f.blocks.val.map Opt.Extracted.TcoConcrete.blockMakeFuns := by
    apply List.ext_getElem (by simp [s.glen])
    intro j h1 h2
    simp only [List.length_map] at h1 h2
    have hu : j < u.blocks.val.length := by rw [s.ulen]; exact h1
    simp only [List.getElem_map, Opt.Extracted.TcoConcrete.blockMakeFuns]
    exact (s.tri h2 h1 hu).makeFuns
  simp only [List.flatMap_def, maps]

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.waitsG (s : Setup p sl f g u) (waits : WaitsLast f) : WaitsLast g := by
  intro j rg at_
  have hg : j < g.blocks.val.length := (List.getElem?_eq_some_iff.mp at_).1
  have hf : j < f.blocks.val.length := by rw [← s.glen]; exact hg
  have hu : j < u.blocks.val.length := by rw [s.ulen]; exact hg
  rw [List.getElem?_eq_getElem hg] at at_
  cases Option.some.inj at_
  exact (s.tri hf hg hu).waitLast (waits j _ (List.getElem?_eq_getElem hf))

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.waitsU (s : Setup p sl f g u) (waits : WaitsLast f) : WaitsLast u := by
  intro j ru at_
  have hu : j < u.blocks.val.length := (List.getElem?_eq_some_iff.mp at_).1
  have hg : j < g.blocks.val.length := by rw [← s.ulen]; exact hu
  have hf : j < f.blocks.val.length := by rw [← s.glen]; exact hg
  rw [List.getElem?_eq_getElem hu] at at_
  cases Option.some.inj at_
  exact (s.tri hf hg hu).waitLastPad (waits j _ (List.getElem?_eq_getElem hf))

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.callee (s : Setup p sl f g u) :
    SameCallee (f, 0) (g, 0) ∧ g.id = f.id := by
  obtain ⟨all, h⟩ := s.split
  obtain ⟨i, m, fa, _, c, pt, rt, _⟩ := split_checked_spec h
  exact ⟨⟨m, fa, c, pt, rt⟩, i⟩

/-- **One function replaced by its checked split, on `programExt`.** -/
theorem replace_split_lowers_ext (s : Setup p sl f g u) (ff : FFacts f) (nh : ChainsExt.NoHandlerFail s)
    {external : FullMachine.Exports} {source : FullSsa.Program}
    (lowered : programExt p external = some source) {World : Type} (runtime : Runtime World) :
    ∃ target, programExt (replaceFunction p sl g) external = some target := by
  have pAt := s.atSlot
  obtain ⟨callee, ident⟩ := s.callee
  have captures : ∀ idx, (captureCounts (replaced p sl g)).lookup idx = (captureCounts p).lookup idx := by
    intro idx; rw [captureCounts_replaced pAt s.makeFuns]
  have funs := replace_closure_signatures pAt callee ident captures
  have cover := replace_link_covers pAt callee ident funs
  change ∃ target, programExt (replaced p sl g) external = some target
  rw [programExt_eq_with] at lowered ⊢
  apply programWith_of_members
  intro m h b member
  have inProgram := layout_mem member
  simp only [replaced, alloc.vec.Vec.set_val_eq] at inProgram
  rcases List.mem_or_eq_of_mem_set inProgram with old | rfl
  · obtain ⟨base0, placed⟩ := exists_module_function_at old
    obtain ⟨rows0, code, _⟩ := programWith_function_at extMember_sized lowered old placed
    exact functionExtSome _ (SameShape.refl h) (rowsUpToChecks_refl h) (sameBlockRows_refl h) (functionExtWaits _ code)
      (fun _ => rfl) cover code b
  · have inP := List.mem_of_getElem? pAt
    obtain ⟨base0, placed⟩ := exists_module_function_at inP
    obtain ⟨rows0, code, _⟩ := programWith_function_at extMember_sized lowered inP placed
    exact functionExt_split_some s ff nh (functionExtWaits _ code) cover code runtime
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Domain
