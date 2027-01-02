import BeamcProofs.RouteB.Checker.AllocAt
import BeamcProofs.RouteB.Checker.ExitWords
import BeamcProofs.Spec.ValueAbi

/-! # W-ALLOC-SOUND: `alloc_word`'s word represents the node's value

`alloc_word` gives a fresh tuple / cons its allocation in the epoch's region: the object's words
are the header and the fields' words (`field_word`: `wexpand`, else `alloc_word` one level deeper),
`alloc_at` checked that the epoch's writes leave exactly them there (`AllocAt.alloc_at_reads`), and
the word is the object's address plus the boxed / list tag. This file proves, by induction on the
depth, that the word represents the node's value (`FullRepr`), given the exit memory and a view
reading it on the epoch's region (`AllocWordSoundThm`).
-/

namespace BeamcProofs.RouteB.Checker.AllocWord

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.SsaSym (denote listVals NONE)
open BeamcProofs.RouteB.Checker.AllocAt (vec_index_some get_prefix)
open BeamcProofs.CertCheck.AddSound (SumVal)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## The element list of a tuple (`list_items`) -/

/-- The values of an `OP_LIST` chain from `l` (`NONE`: the empty chain). -/
def chainVals (A : BeamcProofs.SsaSym.Arena) (V : BeamcProofs.SsaSym.Env) (l : Nat) :
    Option (List BeamcProofs.Spec.FullVal) :=
  if l = NONE then some [] else (denote A V l).bind listVals

theorem absArena_get {ar T : Arena} {x : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) (p : ar.nodes.val <+: T.nodes.val) :
    (BeamcProofs.SsaSym.Ext.absArena T)[x.val]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by
  have h1 := BeamcProofs.CertCheck.MemReadSem.get_ok h
  have h2 := BeamcProofs.CertCheck.AddSound.prefix_getElem? p h1
  simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, h2]

/-- One `OP_LIST` cell: the chain from it is its head's value before the chain from its tail. -/
theorem chain_cell {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {l h rest : Nat}
    (hl : A[l]? = some (.op 16 h rest)) (hne : l ≠ NONE) {suf : List BeamcProofs.Spec.FullVal}
    (hs : chainVals A V l = some suf) :
    ∃ vh suf', denote A V h = some vh ∧ chainVals A V rest = some suf' ∧ suf = vh :: suf' := by
  unfold chainVals at hs
  rw [if_neg hne] at hs
  obtain ⟨v, hv, hlv⟩ := Option.bind_eq_some_iff.mp hs
  rw [denote, hl] at hv
  dsimp only at hv
  split at hv
  · rename_i hhl
    split at hv
    · simp at hv
    · rename_i vh hvh
      split at hv
      · rename_i hrn
        rw [BeamcProofs.SsaSym.Ext.evalOpX_16_none] at hv
        cases hv
        simp [listVals] at hlv
        refine ⟨vh, [], hvh, by simp [chainVals, hrn], by rw [← hlv]⟩
      · rename_i hrn
        split at hv
        · split at hv
          · simp at hv
          · rename_i vr hvr
            rw [BeamcProofs.SsaSym.Ext.evalOpX_16_some] at hv
            cases hv
            simp only [listVals] at hlv
            obtain ⟨suf', hs', rfl⟩ := Option.map_eq_some_iff.mp hlv
            refine ⟨vh, suf', hvh, ?_, rfl⟩
            unfold chainVals; rw [if_neg hrn, hvr]; exact hs'
        · simp at hv
  · simp at hv

/-- **`list_items` reads the chain**: its items' values are the chain's. -/
theorem list_items_vals {ar T : Arena} {l : Std.U32} {items : alloc.vec.Vec Std.U32}
    (run : ssa_sym.ssa.list_items ar l (alloc.vec.Vec.new Std.U32) = ok (true, items))
    (p : ar.nodes.val <+: T.nodes.val) (V : BeamcProofs.SsaSym.Env)
    {full : List BeamcProofs.Spec.FullVal}
    (hfull : chainVals (BeamcProofs.SsaSym.Ext.absArena T) V l.val = some full) :
    items.val.mapM (fun u => denote (BeamcProofs.SsaSym.Ext.absArena T) V u.val) = some full := by
  unfold ssa_sym.ssa.list_items ssa_sym.ssa.list_items_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.U32 × alloc.vec.Vec Std.U32) => ∃ pre suf,
      x.2.val.mapM (fun u => denote (BeamcProofs.SsaSym.Ext.absArena T) V u.val) = some pre ∧
      chainVals (BeamcProofs.SsaSym.Ext.absArena T) V x.1.val = some suf ∧ full = pre ++ suf)
    (fun (y : Bool × alloc.vec.Vec Std.U32) => y.1 = true →
      y.2.val.mapM (fun u => denote (BeamcProofs.SsaSym.Ext.absArena T) V u.val) = some full)
    ?_ ?_ _ _ ⟨[], full, by simp [alloc.vec.Vec.new], hfull, by simp⟩ run rfl
  · rintro ⟨l', out⟩ ⟨l'', out'⟩ ⟨pre, suf, hpre, hsuf, hfs⟩ step
    dsimp only at hpre hsuf
    dsimp only at step
    unfold ssa_sym.ssa.list_items_loop.body at step
    split at step
    · rename_i hne
      have hne0 : l' ≠ ssa_sym.sym.NONE := by simpa using hne
      have hne' : l'.val ≠ NONE := fun e =>
        hne0 (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
      obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
      have hA := absArena_get hn p
      cases n <;> try (simp at step)
      case Op i h rest =>
        split at step
        · obtain ⟨out1, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hA' : (BeamcProofs.SsaSym.Ext.absArena T)[l'.val]? = some (.op 16 h.val rest.val) := by
            rw [hA]; rfl
          obtain ⟨vh, suf', hvh, hs', rfl⟩ := chain_cell hA' hne' hsuf
          refine ⟨pre ++ [vh], suf', ?_, hs', by simp [hfs]⟩
          rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
          simp [List.mapM_append, hpre, hvh]
        · simp at step
    · simp at step
  · rintro ⟨l', out⟩ y ⟨pre, suf, hpre, hsuf, hfs⟩ step
    dsimp only at hpre hsuf
    dsimp only at step
    unfold ssa_sym.ssa.list_items_loop.body at step
    split at step
    · obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases n <;> (try simp at step) <;> (try split at step) <;> first
        | (obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step; simp at step)
        | (have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
           subst e; intro h'; simp at h')
        | (subst step; intro h'; simp at h')
        | (intro h'; simp_all)
    · rename_i heq
      have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
      subst e
      intro _
      have hl : l'.val = NONE := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        rw [heq, BeamcProofs.SsaSym.Ext.none_val]
      simp only [chainVals, hl, if_true, Option.some.injEq] at hsuf
      subst hsuf
      simpa [hfs] using hpre

/-! ## The allocation search (`alloc_word_loop0`) -/

open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)

/-- What the search establishes for the address node `found` it returns, in the arena `arX`
it returns. -/
def Found (ps : certcheck_mach.path_check.P) (want : alloc.vec.Vec Std.U32) (size : Std.I64)
    (found : Std.U32) (arX : Arena) : Prop :=
  ∃ arP h off t0 tf, certcheck_mach.base_off arP found = ok (h, off) ∧
    certcheck_mach.base_off arP ps.heap0 = ok (h, t0) ∧
    certcheck_mach.base_off arP ps.heap = ok (h, tf) ∧
    0 ≤ (core.num.I64.wrapping_sub off t0).val ∧ (core.num.I64.wrapping_sub off t0).val % 8 = 0 ∧
    (core.num.I64.saturating_add (core.num.I64.wrapping_sub off t0) size).val ≤ ps.room.val ∧
    (core.num.I64.saturating_add (core.num.I64.wrapping_sub off t0) size).val ≤
      (core.num.I64.wrapping_sub tf t0).val ∧
    certcheck_mach.path_check.alloc_at arP ps h off (alloc.vec.Vec.deref want) = ok (true, arX)

theorem awl0_found_gen {ar ar3 : Arena} {v : alloc.vec.Vec Std.U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool × Std.U32)}
    {ve : alloc.vec.Vec (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Std.Usize} {i3 i4 : Std.U32}
    {v4 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)} {v5 : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {i5 i6 : Std.U32} {i7 : Std.I64}
    {v6 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)} {v7 : alloc.vec.Vec (Std.U32 × Bool)}
    {v8 v9 : alloc.vec.Vec Std.U32} {sLo sHi : Std.I64} {v10 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {v11 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)} {v12 : alloc.vec.Vec certcheck_mach.Past}
    {v13 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {v14 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {v15 : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {v16 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {work work2 : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 ve v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 v9 sLo sHi v10 v11 v12 v13 v14 v15 v16 work want size ssa_sym.sym.NONE 0#usize = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
      v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found ar3) := by
  unfold certcheck_mach.path_check.alloc_word_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => Fr ar x.1 ∧
      (x.2.2.1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size x.2.2.1 x.1))
    (fun (y : Arena × Std.U64 × Std.U32) => Fr ar y.1 ∧
      (y.2.2 ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size y.2.2 y.1))
    ?_ ?_ _ _ ⟨Fr.refl _, Or.inl rfl⟩ run
  · rintro ⟨arX, wk, fnd, c⟩ ⟨arY, wkY, fndY, cY⟩ ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop0.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨wk1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, w, val⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨h, off⟩, hbo, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar1, found1⟩, hsel, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨c1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        dsimp only
        -- the no-change outcome
        have same : (ar1, found1) = (arX, fnd) → Fr ar ar1 ∧
            (found1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
              v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found1 ar1) := by
          intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨f0, Or.inl hnone⟩
        split at hsel
        · obtain ⟨i9, -, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
          split at hsel
          · obtain ⟨⟨tb, t0⟩, htb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨⟨fb, tf⟩, hfb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨rel, hrl, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨en, hen, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            have erl : rel = core.num.I64.wrapping_sub off t0 := (Result.ok_injective hrl).symm
            have een : en = core.num.I64.saturating_add rel size := (Result.ok_injective hen).symm
            subst erl een
            split at hsel
            · rename_i hht
              split at hsel
              · rename_i hft
                split at hsel
                · rename_i hrel
                  obtain ⟨i10, hmod, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                  split at hsel
                  · rename_i hm0
                    split at hsel
                    · rename_i hroom
                      obtain ⟨i11, hi11, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                      have ei11 : i11 = core.num.I64.wrapping_sub tf t0 := (Result.ok_injective hi11).symm
                      subst ei11
                      split at hsel
                      · rename_i hend
                        obtain ⟨⟨b, ar2⟩, hat, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have fr2 := BeamcProofs.RouteB.Checker.ExitFrame.gt_alloc_at _ hat
                        obtain ⟨i12, hi12, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have e12 := Result.ok_injective hsel
                        simp only [Prod.mk.injEq] at e12
                        obtain ⟨rfl, rfl⟩ := e12
                        cases b with
                        | true =>
                          simp only [if_true, Result.ok.injEq] at hi12
                          subst hi12
                          rw [hht] at hbo hat; rw [hft] at hfb
                          have hrel' : 0 ≤ (core.num.I64.wrapping_sub off t0).val := by
                            have := hrel; simp only [GE.ge] at this
                            have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
                            have : (0#i64).val ≤ (core.num.I64.wrapping_sub off t0).val := this
                            omega
                          have hm8 : (core.num.I64.wrapping_sub off t0).val % 8 = 0 := by
                            have e1 := BeamcProofs.RouteB.Checker.AllocAt.i64_mod8 hmod hrel'
                            have : i10.val = 0 := by
                              first | (rw [hm0]; rfl) | (have := hm0; simp at this; rw [this]; try rfl)
                            omega
                          exact ⟨f0.trans fr2, Or.inr ⟨arX, tb, off, t0, tf, hbo, htb, hfb, hrel', hm8,
                            hroom, hend, hat⟩⟩
                        | false =>
                          simp only [Bool.false_eq_true, if_false, Result.ok.injEq] at hi12
                          subst hi12
                          exact ⟨f0.trans fr2, Or.inl hnone⟩
                      · exact same (Result.ok_injective hsel).symm
                    · exact same (Result.ok_injective hsel).symm
                  · exact same (Result.ok_injective hsel).symm
                · exact same (Result.ok_injective hsel).symm
              · exact same (Result.ok_injective hsel).symm
            · exact same (Result.ok_injective hsel).symm
          · exact same (Result.ok_injective hsel).symm
        · exact same (Result.ok_injective hsel).symm
      · rw [if_neg hnone] at step; simp at step
    · rw [if_neg hc] at step; simp at step
  · rintro ⟨arX, wk, fnd, c⟩ y ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop0.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rw [if_neg hnone] at step
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e; subst e
        refine ⟨f0, fun hne => ?_⟩
        rcases inv with h0 | h0
        · exact absurd h0 hne
        · exact h0
    · rw [if_neg hc] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e; subst e
      refine ⟨f0, fun hne => ?_⟩
      rcases inv with h0 | h0
      · exact absurd h0 hne
      · exact h0

theorem awl0_found {ar ar3 : Arena} {ps : certcheck_mach.path_check.P} {work work2 : Std.U64}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop0 ar ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work want size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ps want size found ar3) :=
  awl0_found_gen run

theorem awl1_found_gen {ar ar3 : Arena} {v : alloc.vec.Vec Std.U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool × Std.U32)}
    {ve : alloc.vec.Vec (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Std.Usize} {i3 i4 : Std.U32}
    {v4 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)} {v5 : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {i5 i6 : Std.U32} {i7 : Std.I64}
    {v6 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)} {v7 : alloc.vec.Vec (Std.U32 × Bool)}
    {v8 v9 : alloc.vec.Vec Std.U32} {sLo sHi : Std.I64} {v10 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {v11 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)} {v12 : alloc.vec.Vec certcheck_mach.Past}
    {v13 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {v14 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {v15 : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {v16 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {work work2 : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 ve v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 v9 sLo sHi v10 v11 v12 v13 v14 v15 v16 work want size ssa_sym.sym.NONE 0#usize = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
      v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found ar3) := by
  unfold certcheck_mach.path_check.alloc_word_loop1 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => Fr ar x.1 ∧
      (x.2.2.1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size x.2.2.1 x.1))
    (fun (y : Arena × Std.U64 × Std.U32) => Fr ar y.1 ∧
      (y.2.2 ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size y.2.2 y.1))
    ?_ ?_ _ _ ⟨Fr.refl _, Or.inl rfl⟩ run
  · rintro ⟨arX, wk, fnd, c⟩ ⟨arY, wkY, fndY, cY⟩ ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop1.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨wk1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, w, val⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨h, off⟩, hbo, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar1, found1⟩, hsel, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨c1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        dsimp only
        -- the no-change outcome
        have same : (ar1, found1) = (arX, fnd) → Fr ar ar1 ∧
            (found1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
              v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found1 ar1) := by
          intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨f0, Or.inl hnone⟩
        split at hsel
        · obtain ⟨i9, -, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
          split at hsel
          · obtain ⟨⟨tb, t0⟩, htb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨⟨fb, tf⟩, hfb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨rel, hrl, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨en, hen, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            have erl : rel = core.num.I64.wrapping_sub off t0 := (Result.ok_injective hrl).symm
            have een : en = core.num.I64.saturating_add rel size := (Result.ok_injective hen).symm
            subst erl een
            split at hsel
            · rename_i hht
              split at hsel
              · rename_i hft
                split at hsel
                · rename_i hrel
                  obtain ⟨i10, hmod, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                  split at hsel
                  · rename_i hm0
                    split at hsel
                    · rename_i hroom
                      obtain ⟨i11, hi11, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                      have ei11 : i11 = core.num.I64.wrapping_sub tf t0 := (Result.ok_injective hi11).symm
                      subst ei11
                      split at hsel
                      · rename_i hend
                        obtain ⟨⟨b, ar2⟩, hat, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have fr2 := BeamcProofs.RouteB.Checker.ExitFrame.gt_alloc_at _ hat
                        obtain ⟨i12, hi12, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have e12 := Result.ok_injective hsel
                        simp only [Prod.mk.injEq] at e12
                        obtain ⟨rfl, rfl⟩ := e12
                        cases b with
                        | true =>
                          simp only [if_true, Result.ok.injEq] at hi12
                          subst hi12
                          rw [hht] at hbo hat; rw [hft] at hfb
                          have hrel' : 0 ≤ (core.num.I64.wrapping_sub off t0).val := by
                            have := hrel; simp only [GE.ge] at this
                            have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
                            have : (0#i64).val ≤ (core.num.I64.wrapping_sub off t0).val := this
                            omega
                          have hm8 : (core.num.I64.wrapping_sub off t0).val % 8 = 0 := by
                            have e1 := BeamcProofs.RouteB.Checker.AllocAt.i64_mod8 hmod hrel'
                            have : i10.val = 0 := by
                              first | (rw [hm0]; rfl) | (have := hm0; simp at this; rw [this]; try rfl)
                            omega
                          exact ⟨f0.trans fr2, Or.inr ⟨arX, tb, off, t0, tf, hbo, htb, hfb, hrel', hm8,
                            hroom, hend, hat⟩⟩
                        | false =>
                          simp only [Bool.false_eq_true, if_false, Result.ok.injEq] at hi12
                          subst hi12
                          exact ⟨f0.trans fr2, Or.inl hnone⟩
                      · exact same (Result.ok_injective hsel).symm
                    · exact same (Result.ok_injective hsel).symm
                  · exact same (Result.ok_injective hsel).symm
                · exact same (Result.ok_injective hsel).symm
              · exact same (Result.ok_injective hsel).symm
            · exact same (Result.ok_injective hsel).symm
          · exact same (Result.ok_injective hsel).symm
        · exact same (Result.ok_injective hsel).symm
      · rw [if_neg hnone] at step; simp at step
    · rw [if_neg hc] at step; simp at step
  · rintro ⟨arX, wk, fnd, c⟩ y ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop1.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rw [if_neg hnone] at step
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e; subst e
        refine ⟨f0, fun hne => ?_⟩
        rcases inv with h0 | h0
        · exact absurd h0 hne
        · exact h0
    · rw [if_neg hc] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e; subst e
      refine ⟨f0, fun hne => ?_⟩
      rcases inv with h0 | h0
      · exact absurd h0 hne
      · exact h0

theorem awl1_found {ar ar3 : Arena} {ps : certcheck_mach.path_check.P} {work work2 : Std.U64}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop1 ar ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work want size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ps want size found ar3) :=
  awl1_found_gen run

theorem awl2_found_gen {ar ar3 : Arena} {v : alloc.vec.Vec Std.U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool × Std.U32)}
    {ve : alloc.vec.Vec (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Std.Usize} {i3 i4 : Std.U32}
    {v4 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)} {v5 : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {i5 i6 : Std.U32} {i7 : Std.I64}
    {v6 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)} {v7 : alloc.vec.Vec (Std.U32 × Bool)}
    {v8 v9 : alloc.vec.Vec Std.U32} {sLo sHi : Std.I64} {v10 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {v11 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)} {v12 : alloc.vec.Vec certcheck_mach.Past}
    {v13 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {v14 : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {v15 : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {v16 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {work work2 : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop2 ar v v1 l v2 ve v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 v9 sLo sHi v10 v11 v12 v13 v14 v15 v16 work want size ssa_sym.sym.NONE 0#usize = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
      v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found ar3) := by
  unfold certcheck_mach.path_check.alloc_word_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => Fr ar x.1 ∧
      (x.2.2.1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size x.2.2.1 x.1))
    (fun (y : Arena × Std.U64 × Std.U32) => Fr ar y.1 ∧
      (y.2.2 ≠ ssa_sym.sym.NONE → Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
        v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size y.2.2 y.1))
    ?_ ?_ _ _ ⟨Fr.refl _, Or.inl rfl⟩ run
  · rintro ⟨arX, wk, fnd, c⟩ ⟨arY, wkY, fndY, cY⟩ ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop2.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨wk1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, w, val⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨h, off⟩, hbo, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar1, found1⟩, hsel, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨c1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        dsimp only
        have same : (ar1, found1) = (arX, fnd) → Fr ar ar1 ∧
            (found1 = ssa_sym.sym.NONE ∨ Found ⟨v, v1, l, v2, ve, v3, i, i1, i2, i3, i4, v4, v5, i5, i6, i7,
              v6, v7, v8, v9, sLo, sHi, v10, v11, v12, v13, v14, v15, v16⟩ want size found1 ar1) := by
          intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨f0, Or.inl hnone⟩
        split at hsel
        · obtain ⟨i9, -, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
          split at hsel
          · obtain ⟨⟨tb, t0⟩, htb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨⟨fb, tf⟩, hfb, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨rel, hrl, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            obtain ⟨en, hen, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
            have erl : rel = core.num.I64.wrapping_sub off t0 := (Result.ok_injective hrl).symm
            have een : en = core.num.I64.saturating_add rel size := (Result.ok_injective hen).symm
            subst erl een
            split at hsel
            · rename_i hht
              split at hsel
              · rename_i hft
                split at hsel
                · rename_i hrel
                  obtain ⟨i10, hmod, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                  split at hsel
                  · rename_i hm0
                    split at hsel
                    · rename_i hroom
                      obtain ⟨i11, hi11, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                      have ei11 : i11 = core.num.I64.wrapping_sub tf t0 := (Result.ok_injective hi11).symm
                      subst ei11
                      split at hsel
                      · rename_i hend
                        obtain ⟨⟨b, ar2⟩, hat, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have fr2 := BeamcProofs.RouteB.Checker.ExitFrame.gt_alloc_at _ hat
                        obtain ⟨i12, hi12, hsel⟩ := (bind_eq_ok _ _ _).mp hsel
                        have e12 := Result.ok_injective hsel
                        simp only [Prod.mk.injEq] at e12
                        obtain ⟨rfl, rfl⟩ := e12
                        cases b with
                        | true =>
                          simp only [if_true, Result.ok.injEq] at hi12
                          subst hi12
                          rw [hht] at hbo hat; rw [hft] at hfb
                          have hrel' : 0 ≤ (core.num.I64.wrapping_sub off t0).val := by
                            have := hrel; simp only [GE.ge] at this
                            have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
                            have : (0#i64).val ≤ (core.num.I64.wrapping_sub off t0).val := this
                            omega
                          have hm8 : (core.num.I64.wrapping_sub off t0).val % 8 = 0 := by
                            have e1 := BeamcProofs.RouteB.Checker.AllocAt.i64_mod8 hmod hrel'
                            have : i10.val = 0 := by
                              first | (rw [hm0]; rfl) | (have := hm0; simp at this; rw [this]; try rfl)
                            omega
                          exact ⟨f0.trans fr2, Or.inr ⟨arX, tb, off, t0, tf, hbo, htb, hfb, hrel', hm8,
                            hroom, hend, hat⟩⟩
                        | false =>
                          simp only [Bool.false_eq_true, if_false, Result.ok.injEq] at hi12
                          subst hi12
                          exact ⟨f0.trans fr2, Or.inl hnone⟩
                      · exact same (Result.ok_injective hsel).symm
                    · exact same (Result.ok_injective hsel).symm
                  · exact same (Result.ok_injective hsel).symm
                · exact same (Result.ok_injective hsel).symm
              · exact same (Result.ok_injective hsel).symm
            · exact same (Result.ok_injective hsel).symm
          · exact same (Result.ok_injective hsel).symm
        · exact same (Result.ok_injective hsel).symm
      · rw [if_neg hnone] at step; simp at step
    · rw [if_neg hc] at step; simp at step
  · rintro ⟨arX, wk, fnd, c⟩ y ⟨f0, inv⟩ step
    dsimp only at f0 inv step
    unfold certcheck_mach.path_check.alloc_word_loop2.body at step
    by_cases hc : c < alloc.vec.Vec.len v5
    · rw [if_pos hc] at step
      by_cases hnone : fnd = ssa_sym.sym.NONE
      · rw [if_pos hnone] at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rw [if_neg hnone] at step
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e; subst e
        refine ⟨f0, fun hne => ?_⟩
        rcases inv with h0 | h0
        · exact absurd h0 hne
        · exact h0
    · rw [if_neg hc] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e; subst e
      refine ⟨f0, fun hne => ?_⟩
      rcases inv with h0 | h0
      · exact absurd h0 hne
      · exact h0

theorem awl2_found {ar ar3 : Arena} {ps : certcheck_mach.path_check.P} {work work2 : Std.U64}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (run : certcheck_mach.path_check.alloc_word_loop2 ar ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work want size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work2, found)) :
    Fr ar ar3 ∧ (found ≠ ssa_sym.sym.NONE → Found ps want size found ar3) :=
  awl2_found_gen run

/-! ## The object in the view -/

/-- The object's address arithmetic: from heap0 at `H0`, the object at offset `R` and the heap
top at offset `D ≥ R + S` (no wrap: `H0 ≤ Hp`). -/
theorem obj_arith (H0 Hp F relb Db : BitVec 64) (R S D : Nat) (hf : F = H0 + relb) (hh : Hp = H0 + Db)
    (hr : relb.toNat = R) (hd : Db.toNat = D) (hrs : R + S ≤ D) (hd63 : D < 2 ^ 63)
    (hle : H0.toNat ≤ Hp.toNat) :
    F.toNat = H0.toNat + R ∧ Hp.toNat = H0.toNat + D := by
  subst hf hh
  constructor <;> bv_omega

/-- **The object is in the view**: an object `Found` by the search has its words, read from the
exit memory, at consecutive aligned addresses below the heap top, in any view that reads the exit
memory on `[heap0, heap)`. -/
theorem obj_reads {ρ : Nat → BitVec 64} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {ar3 T : Arena}
    (hfd : Found ps want size found ar3) (hsz : size.val = 8 * want.val.length)
    (hwl : want.val.length < 2 ^ 59)
    (mem8 : ∀ x : BeamcProofs.RouteB.Checker.AllocAt.Write, x ∈ ps.mem.val → x.2.1 = 8#u8)
    (hv : SumVal ρ T) (hT : ar3.nodes.val <+: T.nodes.val) (ho : ar3.overflow = false)
    (hroom : ps.room.val < 2 ^ 63 - 1)
    (hle : (ρ ps.heap0.val).toNat ≤ (ρ ps.heap.val).toNat) (halign : (ρ ps.heap0.val).toNat % 8 = 0)
    (M : BeamcProofs.Sim.Memory) (hview : BeamcProofs.Sim.HeapView)
    (hreg : ∀ a, (ρ ps.heap0.val).toNat ≤ a → a + 8 ≤ (ρ ps.heap.val).toNat →
      hview.stable a = BeamcProofs.Sim.Memory.words
        (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M ps.mem.val) a)
    (hctx_ap : ∀ a w,
      (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
        certcheck_mach.path_check.alloc_apart_stack T a w ps.stack_lo ps.stack_hi = ok true) →
      ∀ (rel : Std.I64), ps.room > 0#i64 → rel >= 0#i64 →
        core.num.I64.saturating_add rel 8#i64 <= ps.room →
        BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (ρ ps.heap0.val + rel.bv) 8) :
    (ρ found.val).toNat % 8 = 0 ∧
      (ρ found.val).toNat + 8 * want.val.length ≤ (ρ ps.heap.val).toNat ∧
      ∀ k (hk : k < want.val.length), hview.stable ((ρ found.val).toNat + 8 * k) =
        some (UInt64.ofNat (ρ want.val[k].val).toNat) := by
  obtain ⟨arP, h, off, t0, tf, hbf, hb0, hbh, hrel, hm8, hroomE, hend, hat⟩ := hfd
  have hwl' : (alloc.vec.Vec.deref want).val.length < 2 ^ 59 := by simpa [alloc.vec.Vec.deref] using hwl
  obtain ⟨pP, -, reads⟩ := BeamcProofs.RouteB.Checker.AllocAt.alloc_at_reads (ρ := ρ) hat mem8 hwl'
  have hPT : arP.nodes.val <+: T.nodes.val := pP.trans hT
  have av := BeamcProofs.RouteB.Checker.AllocAt.addrVal_of_sumVal hv hPT
  have ef := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hbf
  have e0 := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hb0
  have eh := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hbh
  set rel := core.num.I64.wrapping_sub off t0 with hrelv
  set D := core.num.I64.wrapping_sub tf t0 with hDv
  -- no saturation
  have hE := BeamcProofs.RouteB.Checker.AllocAt.sat_add_val rel size
  have hnosat : rel.val + size.val = (core.num.I64.saturating_add rel size).val := by
    rw [hE]; omega
  have hRS : rel.val + size.val ≤ D.val := by rw [hnosat]; exact hend
  -- the words as naturals
  rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat rel with ⟨_, hr63, hrn⟩ | ⟨hneg, _, _⟩
  swap; · omega
  rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat D with ⟨_, hd63, hdn⟩ | ⟨hneg, _, _⟩
  swap; · omega
  have hfb : ρ found.val = ρ ps.heap0.val + rel.bv := by
    rw [ef, e0, hrelv, core.num.I64.wrapping_sub_bv_eq]; bv_omega
  have hhb : ρ ps.heap.val = ρ ps.heap0.val + D.bv := by
    rw [eh, e0, hDv, core.num.I64.wrapping_sub_bv_eq]; bv_omega
  obtain ⟨hp, hhp⟩ := obj_arith _ _ _ _ _ rel.val.toNat (8 * want.val.length) D.val.toNat hfb hhb
    (by omega) (by omega) (by omega) (by omega) hle
  have hctx_obj : ∀ a w,
      (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
        certcheck_mach.path_check.alloc_apart_stack T a w ps.stack_lo ps.stack_hi = ok true) →
      ∀ k, k < (alloc.vec.Vec.deref want).val.length →
        BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val
          (BeamcProofs.RouteB.Checker.AllocAt.wordAddr ρ h off k) 8 := by
    intro a w hca k hk
    have hk' : k < want.val.length := by simpa [alloc.vec.Vec.deref] using hk
    have hk_le : rel.val + 8 * k + 8 ≤ ps.room.val := by omega
    have hrelk_i64 : ∃ rk : Std.I64, rk.val = rel.val + 8 * k :=
      ⟨⟨BitVec.ofInt 64 (rel.val + 8 * k)⟩, by
        show (BitVec.ofInt 64 (rel.val + 8 * k)).toInt = rel.val + 8 * k
        rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega⟩
    obtain ⟨rk, hrk⟩ := hrelk_i64
    have hsatk : (core.num.I64.saturating_add rk 8#i64).val ≤ ps.room.val := by
      rw [BeamcProofs.RouteB.Checker.AllocAt.sat_add_val, hrk]
      have l8 : (8#i64).val = 8 := by rfl
      rw [l8]; omega
    have hap := hctx_ap a w hca rk (by change (0#i64).val < ps.room.val; have : (0#i64).val = 0 := rfl; omega)
      (by change (0#i64).val ≤ rk.val; have : (0#i64).val = 0 := rfl; omega) hsatk
    have hrkbv : rk.bv = rel.bv + BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat rk with ⟨_, _, hrkn⟩ | ⟨hn, _, _⟩
      · show rk.bv.toNat = (rel.bv + BitVec.ofNat 64 (8 * k)).toNat; bv_omega
      · omega
    have hwa_eq : BeamcProofs.RouteB.Checker.AllocAt.wordAddr ρ h off k = ρ ps.heap0.val + rk.bv := by
      unfold BeamcProofs.RouteB.Checker.AllocAt.wordAddr
      rw [hrkbv, ← ef, hfb]; bv_omega
    rw [hwa_eq]; exact hap
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  rw [hreg _ (by omega) (by omega)]
  unfold BeamcProofs.Sim.Memory.words
  rw [if_pos ⟨by omega, by omega⟩]
  have hk' : k < (alloc.vec.Vec.deref want).val.length := by simpa [alloc.vec.Vec.deref] using hk
  have hr := reads T hv hT ho hctx_obj M k hk'
  have haddr : BitVec.ofNat 64 ((ρ found.val).toNat + 8 * k) =
      BeamcProofs.RouteB.Checker.AllocAt.wordAddr ρ h off k := by
    unfold BeamcProofs.RouteB.Checker.AllocAt.wordAddr
    rw [← ef]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  rw [haddr, hr]
  simp [alloc.vec.Vec.deref]

/-! ## The items' cells (`list_items`) -/

open BeamcProofs.RouteB.Cut.Word (VKid LiveVals)

/-- **Every item heads an `OP_LIST` cell** reachable from the chain's start through value operands. -/
theorem list_items_heads {ar T : Arena} {l : Std.U32} {items : alloc.vec.Vec Std.U32}
    (run : ssa_sym.ssa.list_items ar l (alloc.vec.Vec.new Std.U32) = ok (true, items))
    (p : ar.nodes.val <+: T.nodes.val) :
    ∀ k (hk : k < items.val.length), ∃ (j rest : Std.U32),
      T.nodes.val[j.val]? = some (.Op 16#u16 items.val[k] rest) ∧
      Relation.ReflTransGen (VKid T) l.val j.val := by
  unfold ssa_sym.ssa.list_items ssa_sym.ssa.list_items_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.U32 × alloc.vec.Vec Std.U32) => Relation.ReflTransGen (VKid T) l.val x.1.val ∧
      ∀ k (hk : k < x.2.val.length), ∃ (j rest : Std.U32),
        T.nodes.val[j.val]? = some (.Op 16#u16 x.2.val[k] rest) ∧
        Relation.ReflTransGen (VKid T) l.val j.val)
    (fun (y : Bool × alloc.vec.Vec Std.U32) => y.1 = true →
      ∀ k (hk : k < y.2.val.length), ∃ (j rest : Std.U32),
        T.nodes.val[j.val]? = some (.Op 16#u16 y.2.val[k] rest) ∧
        Relation.ReflTransGen (VKid T) l.val j.val)
    ?_ ?_ _ _ ⟨Relation.ReflTransGen.refl, fun k hk => by simp [alloc.vec.Vec.new] at hk⟩ run rfl
  · rintro ⟨l', out⟩ ⟨l'', out'⟩ ⟨hreach, hall⟩ step
    dsimp only at hreach hall
    dsimp only at step
    unfold ssa_sym.ssa.list_items_loop.body at step
    split at step
    · obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
      have hT := BeamcProofs.CertCheck.AddSound.prefix_getElem? p (BeamcProofs.CertCheck.MemReadSem.get_ok hn)
      cases n <;> try (simp at step)
      case Op i h rest =>
        split at step
        · obtain ⟨out1, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hT' : T.nodes.val[l'.val]? = some (.Op 16#u16 h rest) := by
            first | exact hT | (rw [hT]) | (rename_i hi; rw [hT, hi])
          have hp := BeamcProofs.Ssa.push_ok _ _ _ hpush
          refine ⟨hreach.tail ⟨16#u16, h, rest, .inl hT', .inr rfl⟩, fun k hk => ?_⟩
          dsimp only at hk ⊢
          have hk2 : k < (out.val ++ [h]).length := by rw [← hp]; exact hk
          rw [List.getElem_of_eq hp hk]
          rcases Nat.lt_or_ge k out.val.length with hl | hg
          · rw [List.getElem_append_left hl]; exact hall k hl
          · have : k = out.val.length := by simp at hk2; omega
            subst this
            refine ⟨l', rest, ?_, hreach⟩
            rw [List.getElem_append_right (by omega)]; simpa using hT'
        · simp at step
    · simp at step
  · rintro ⟨l', out⟩ y ⟨hreach, hall⟩ step
    dsimp only at hreach hall
    dsimp only at step
    unfold ssa_sym.ssa.list_items_loop.body at step
    split at step
    · obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases n <;> (try simp at step) <;> (try split at step) <;> first
        | (obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step; simp at step)
        | (have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
           subst e; intro h'; simp at h')
        | (subst step; intro h'; simp at h')
        | (intro h'; simp_all)
    · have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
      subst e; intro _; exact hall

/-! ## The run's facts -/

open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word (ValSem)
open BeamcProofs.Sim (HeapView FullRepr LaneRepr)

/-- An accepted `wexpand_from` of the record's epoch, from its own seed, gives a word representing the node's value
in the epoch's view. -/
def FromSound (V : BeamcProofs.SsaSym.Env) (Ew : WEnv) (ρ : Nat → BitVec 64) (ar' : Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ alv, certcheck_mach.path_check.alive_at ps ps.epoch = ok alv → ∀ (ar arW : Arena) (u w : Std.U32)
    (work work1 : Std.U64), certcheck_word.wexpand_from ar ps.lits (alloc.vec.Vec.deref alv)
      (alloc.vec.Vec.deref ps.seed) u ps.epoch work = ok (w, arW, work1) → w ≠ ssa_sym.sym.NONE →
    arW.nodes.val <+: ar'.nodes.val → arW.overflow = false →
    ∀ x, denote (BeamcProofs.SsaSym.Ext.absArena ar') V u.val = some x →
      LaneRepr Ew.view (BeamcProofs.SsaSym.valLane x) (ρ w.val) x

/-- Everything `alloc_word`'s soundness uses about the run at the exit: the run's facts (as
`vword_sound`'s), the exit memory and the view reading it on `[heap0, heap)`. -/
structure Ctx (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (Ew : WEnv) (ρ : Nat → BitVec 64) (ar' : Arena) (ps : certcheck_mach.path_check.P)
    (hv : HeapView) (M : BeamcProofs.Sim.Memory) : Prop where
  nov : ar'.overflow = false
  bd : (BeamcProofs.SsaSym.Ext.absArena ar').length < NONE
  pv : PathVal (wArena ar') Ew ρ
  small : ar'.nodes.val.length ≤ 4294967295
  vsem : ValSem f V ar' Ew
  wfrom : FromSound V Ew ρ ar' ps
  vle : Ew.view.Le hv
  mem8 : ∀ x : BeamcProofs.RouteB.Checker.AllocAt.Write, x ∈ ps.mem.val → x.2.1 = 8#u8
  hroom : ps.room.val < 2 ^ 63 - 1
  hle : (ρ ps.heap0.val).toNat ≤ (ρ ps.heap.val).toNat
  halign : (ρ ps.heap0.val).toNat % 8 = 0
  hreg : ∀ a, (ρ ps.heap0.val).toNat ≤ a → a + 8 ≤ (ρ ps.heap.val).toNat →
    hv.stable a = BeamcProofs.Sim.Memory.words
      (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M ps.mem.val) a
  ctx_apart : ∀ a w,
    (certcheck_mach.path_check.alloc_apart_ctx ar' a w = ok true ∨
      certcheck_mach.path_check.alloc_apart_stack ar' a w ps.stack_lo ps.stack_hi = ok true) →
    ∀ (rel : Std.I64), ps.room > 0#i64 → rel >= 0#i64 →
      core.num.I64.saturating_add rel 8#i64 <= ps.room →
      BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (ρ ps.heap0.val + rel.bv) 8

variable {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
  {Ew : WEnv} {ρ : Nat → BitVec 64} {ar' : Arena} {ps : certcheck_mach.path_check.P}
  {hv : HeapView} {M : BeamcProofs.Sim.Memory}

/-- The arena of the run is a raw extension of every arena framed in it. -/
theorem Ctx.prefix (C : Ctx f V Ew ρ ar' ps hv M) {a : Arena} (fr : Fr a ar') :
    a.nodes.val <+: ar'.nodes.val ∧ a.overflow = false :=
  have h := BeamcProofs.RouteB.Checker.ExitFrame.fr_down fr C.nov C.bd
  ⟨BeamcProofs.SsaSym.Ext.ext_prefix h.2, h.1⟩

/-- `alloc_word` at depth `d` gives words representing the node's value. -/
def AWS (C : Ctx f V Ew ρ ar' ps hv M) (d : Std.U32) : Prop :=
  ∀ (ar a1 : Arena) (v w : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar ps v d work = ok (w, a1, work1) →
    w ≠ ssa_sym.sym.NONE → Fr a1 ar' →
    ∀ x, denote (BeamcProofs.SsaSym.Ext.absArena ar') V v.val = some x → FullRepr hv (ρ w.val) x

/-- **`field_word`** at depth `d`, given `alloc_word` one deeper: a word of a term-lane node
represents its value. -/
theorem fw_sound (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) {ar a1 : Arena} {u w : Std.U32} {work work1 : Std.U64}
    (run : certcheck_mach.path_check.field_word ar ps u d work = ok (w, a1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 ar')
    (lane : BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena ar') u.val = some .Term)
    (x : BeamcProofs.Spec.FullVal)
    (dx : denote (BeamcProofs.SsaSym.Ext.absArena ar') V u.val = some x) :
    FullRepr hv (ρ w.val) x := by
  unfold certcheck_mach.path_check.field_word at run
  obtain ⟨alive, halv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨w0, arW, workW⟩, hw, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if w0 != ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  split at run
  · rename_i hne
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨pW, oW⟩ := C.prefix fin
    have r := C.wfrom _ halv _ _ _ _ _ _ hw ne pW oW x dx
    have hl := C.vsem.denoteTyped u.val _ x lane dx
    rw [hl] at r
    exact FullRepr.mono C.vle r
  · rename_i hn
    obtain ⟨d', hd', run⟩ := (bind_eq_ok _ _ _).mp run
    rw [hd] at hd'
    have e := Result.ok_injective hd'
    subst e
    exact ih _ _ _ _ _ _ run ne fin x dx

theorem fw_f64_sound (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) {ar a1 : Arena} {u w : Std.U32} {work work1 : Std.U64} {bits : UInt64}
    (run : certcheck_mach.path_check.field_word ar ps u d work = ok (w, a1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 ar')
    (dx : denote (BeamcProofs.SsaSym.Ext.absArena ar') V u.val = some (.f64 bits)) :
    BeamcProofs.Sim.wordU (ρ w.val) = bits := by
  unfold certcheck_mach.path_check.field_word at run
  obtain ⟨alive, halv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨w0, arW, workW⟩, hw, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if w0 != ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  split at run
  · have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨pW, oW⟩ := C.prefix fin
    have r := C.wfrom _ halv _ _ _ _ _ _ hw ne pW oW (.f64 bits) dx
    exact (BeamcProofs.Spec.FullVal.f64.inj r).symm
  · exfalso
    obtain ⟨d', hd', run⟩ := (bind_eq_ok _ _ _).mp run
    rw [hd] at hd'
    have e := Result.ok_injective hd'
    subst e
    have r := ih _ _ _ _ _ _ run ne fin (.f64 bits) dx
    generalize ρ w.val = wv at r
    cases r with
    | legacy rl _ =>
      obtain ⟨old, -, heq⟩ := rl
      cases old <;> simp [BeamcProofs.Spec.FullVal.ofVal] at heq
    | entity _ _ e => cases e

/-- **`field_words`** at depth `d`: the words appended after `want` represent the items' values,
one per item from `i`. -/
theorem fws_sound (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) :
    ∀ (n : Nat) (ar a1 : Arena) (items : Slice Std.U32) (i : Std.Usize) (want out : alloc.vec.Vec Std.U32)
      (work work1 : Std.U64), items.val.length - i.val ≤ n →
      certcheck_mach.path_check.field_words ar ps items i d work want = ok (some out, a1, work1) →
      Fr a1 ar' →
      (∀ j (hj : j < items.val.length), i.val ≤ j →
        BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena ar') items.val[j].val = some .Term) →
      ∃ L : List Std.U32, out.val = want.val ++ L ∧ L.length = items.val.length - i.val ∧
        ∀ k (hk : k < L.length) (u : Std.U32), items.val[i.val + k]? = some u → ∀ x,
          denote (BeamcProofs.SsaSym.Ext.absArena ar') V u.val = some x →
          FullRepr hv (ρ L[k].val) x := by
  intro n
  induction n with
  | zero =>
    intro ar a1 items i want out work work1 hn run fin hitems
    unfold certcheck_mach.path_check.field_words at run
    have hc : i ≥ Slice.len items := by
      show (Slice.len items).val ≤ i.val
      have : (Slice.len items).val = items.val.length := by simp [Slice.len]
      omega
    rw [if_pos hc] at run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    exact ⟨[], by simp, by simp; omega, fun k hk => by simp at hk⟩
  | succ n ihn =>
    intro ar a1 items i want out work work1 hn run fin hitems
    unfold certcheck_mach.path_check.field_words at run
    by_cases hc : i ≥ Slice.len items
    · rw [if_pos hc] at run
      have e := Result.ok_injective run
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      have : items.val.length ≤ i.val := by
        have := hc; simp only [GE.ge, Slice.len] at this; scalar_tac
      exact ⟨[], by simp, by simp; omega, fun k hk => by simp at hk⟩
    · rw [if_neg hc] at run
      have hlt : i.val < items.val.length := by
        have := hc; simp only [GE.ge, Slice.len, not_le] at this; scalar_tac
      obtain ⟨i2, hi2, run⟩ := (bind_eq_ok _ _ _).mp run
      have hi2v : items.val[i.val] = i2 := by
        have := BeamcProofs.RouteB.Checker.AllocAt.slice_some hi2
        rw [List.getElem?_eq_some_iff] at this; exact this.2
      obtain ⟨⟨w, ar1, wk1⟩, hfw, run⟩ := (bind_eq_ok _ _ _).mp run
      replace run : (if w = ssa_sym.sym.NONE then _ else _) = ok (some out, a1, work1) := run
      split at run
      · simp at run
      · rename_i hwn
        obtain ⟨want1, hpush, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨i3, hi3, run⟩ := (bind_eq_ok _ _ _).mp run
        have hi3v : i3.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi3] at this; simpa using this.2.1
        have fr1 : Fr ar1 a1 :=
          (BeamcProofs.RouteB.Checker.ExitFrame.aw_all d).2.2 _ _ _ _ _ _ _ run
        obtain ⟨L', hout, hlen, hrep⟩ := ihn ar1 a1 items i3 want1 out wk1 work1 (by omega) run fin
          (fun j hj hij => hitems j hj (by omega))
        have hp := BeamcProofs.Ssa.push_ok _ _ _ hpush
        refine ⟨w :: L', by rw [hout, hp]; simp, by simp; omega, fun k hk u hu x hx => ?_⟩
        rcases k with _ | k
        · simp only [List.getElem_cons_zero]
          simp only [Nat.add_zero] at hu
          have hu' : items.val[i.val]? = some i2 := BeamcProofs.RouteB.Checker.AllocAt.slice_some hi2
          rw [hu'] at hu; cases hu
          have hln := hitems i.val hlt le_rfl
          rw [hi2v] at hln
          exact fw_sound C hd ih hfw hwn (fr1.trans fin) hln x hx
        · simp only [List.getElem_cons_succ]
          have hk' : k < L'.length := by simp at hk; omega
          have e : i.val + (k + 1) = i3.val + k := by omega
          rw [e] at hu
          exact hrep k hk' u hu x hx

/-! ## Values, lanes and cells of the allocated node -/

/-- An operand that fits the term lane is a term. -/
theorem lane_term {t : Option BeamcCore.Opt.ssa.ValType}
    (h : BeamcProofs.SsaSym.LaneFits (some .Term) t) : t = some .Term := by
  unfold BeamcProofs.SsaSym.LaneFits at h
  rcases t with _ | t
  · simp at h
  · cases t <;> simp [BeamcProofs.SsaSym.valTypeCode] at h ⊢

/-- The value of a tuple node `Op(OP_MAKE_TUPLE, l, n1)` with `n1` the arity `Int k`: a tuple of the
chain's values, as many as `k`. -/
theorem denote_tuple {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {v l n1 : Nat}
    {k : Int} (hv : A[v]? = some (.op 14 n1 l)) (hn : A[n1]? = some (.int k))
    {x : BeamcProofs.Spec.FullVal} (dx : denote A V v = some x) :
    ∃ xs, chainVals A V l = some xs ∧ x = .tuple xs ∧ (xs.length : Int) = k := by
  rw [denote, hv] at dx
  dsimp only at dx
  split at dx
  · rename_i hlt
    have dn : denote A V n1 = some (.int k) := by rw [denote, hn]
    rw [dn] at dx
    dsimp only at dx
    split at dx
    · rename_i hl
      rw [BeamcProofs.SsaSym.Ext.evalOpX_14_none] at dx
      split at dx
      · rename_i hk; cases dx; exact ⟨[], by simp [chainVals, hl], rfl, by simp [hk]⟩
      · simp at dx
    · rename_i hl
      split at dx
      · split at dx
        · simp at dx
        · rename_i vl hvl
          rw [BeamcProofs.SsaSym.Ext.evalOpX_14_some] at dx
          obtain ⟨xs, hxs, dx⟩ := Option.bind_eq_some_iff.mp dx
          split at dx
          · rename_i hlen; cases dx
            exact ⟨xs, by unfold chainVals; rw [if_neg hl, hvl]; exact hxs, rfl, hlen⟩
          · simp at dx
      · simp at dx
  · simp at dx

/-- The value of a float-box node `Op(OP_FLOAT_BOX, a, b)`. -/
theorem denote_float_box {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {v a b : Nat}
    (hv : A[v]? = some (.op 22 a b)) {x : BeamcProofs.Spec.FullVal} (dx : denote A V v = some x) :
    ∃ bits, denote A V a = some (.f64 bits) ∧ x = .floatBits bits := by
  rw [denote, hv] at dx
  dsimp only at dx
  split at dx
  · split at dx
    · simp at dx
    · rename_i xa hxa
      split at dx
      · simp only [BeamcProofs.SsaSym.evalOpX, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.extEval_22] at dx
        cases xa <;> simp [BeamcProofs.SsaSym.ext22] at dx
        exact ⟨_, hxa, dx.symm⟩
      · split at dx
        · split at dx
          · simp at dx
          · simp only [BeamcProofs.SsaSym.evalOpX, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.extEval_22] at dx
            cases xa <;> simp [BeamcProofs.SsaSym.ext22] at dx
        · simp at dx
  · simp at dx

/-- The value of a cons node `Op(OP_MAKE_CONS, a, b)`: the cons of the operands' values. -/
theorem denote_cons {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {v a b : Nat}
    (hv : A[v]? = some (.op 15 a b)) {x : BeamcProofs.Spec.FullVal} (dx : denote A V v = some x) :
    ∃ xa xb, denote A V a = some xa ∧ denote A V b = some xb ∧ x = .cons xa xb := by
  rw [denote, hv] at dx
  dsimp only at dx
  split at dx
  · split at dx
    · simp at dx
    · rename_i xa hxa
      split at dx
      · simp [BeamcProofs.SsaSym.evalOpX, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.extEval,
          BeamcProofs.SsaSym.ext15] at dx
      · split at dx
        · split at dx
          · simp at dx
          · rename_i xb hxb
            rw [BeamcProofs.SsaSym.Ext.evalOpX_15] at dx
            cases dx
            exact ⟨xa, xb, hxa, hxb, rfl⟩
        · simp at dx
  · simp at dx

/-- Words in consecutive views whose words represent the values: `FullReprElems`. -/
theorem elems_of {hview : HeapView} :
    ∀ (xs : List BeamcProofs.Spec.FullVal) (a : Nat) (W : Nat → BitVec 64),
      (∀ j (hj : j < xs.length), hview.stable (a + 8 * j) = some (UInt64.ofNat (W j).toNat) ∧
        FullRepr hview (W j) xs[j]) →
      BeamcProofs.Sim.FullReprElems hview a xs
  | [], _, _, _ => .nil
  | x :: xs, a, W, h => by
    obtain ⟨h0, r0⟩ := h 0 (by simp)
    refine .cons (by simpa using h0) ?_ (elems_of xs (a + 8) (fun j => W (j + 1)) (fun j hj => ?_))
    · simpa using r0
    · obtain ⟨h1, r1⟩ := h (j + 1) (by simp; omega)
      refine ⟨by rw [show a + 8 + 8 * j = a + 8 * (j + 1) by ring]; exact h1, by simpa using r1⟩

/-! ## The cons case -/

theorem Ctx.sumVal (C : Ctx f V Ew ρ ar' ps hv M) : SumVal ρ ar' :=
  BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal C.pv C.small

theorem Ctx.denote_none (C : Ctx f V Ew ρ ar' ps hv M) {x : BeamcProofs.Spec.FullVal}
    (h : denote (BeamcProofs.SsaSym.Ext.absArena ar') V NONE = some x) : False := by
  have hb := C.bd
  rw [denote, List.getElem?_eq_none (by omega)] at h
  simp at h

/-- **A float box**: the word of a fresh boxed float whose header is `HDR_FLOAT` (arity 1) and whose
payload word holds the operand's `F64` bit pattern. -/
theorem aw_float_box_core (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) {ar ar1 ar2 ar3 ar4 ar5 : Arena} {v l n1 a i2 found t i5 : Std.U32}
    {work work1 work2 : Std.U64} {want1 : alloc.vec.Vec Std.U32} {i0 i1 : Std.U64} {size : Std.I64}
    (hget : ssa_sym.sym.Arena.get ar v = ok (.Op 22#u16 l n1))
    (fa : certcheck_mach.path_check.field_word ar ps l d work = ok (a, ar1, work1))
    (hna : a ≠ ssa_sym.sym.NONE)
    (h0 : abi.HDR_FLOAT = ok i0) (h1 : abi.make_header i0 1#u64 = ok i1)
    (himm2 : ssa_sym.sym.Arena.imm ar1 i1 = ok (i2, ar2))
    (hwant : want1.val = [i2, a]) (hsz : size.val = 16)
    (hl2 : certcheck_mach.path_check.alloc_word_loop2 ar2 ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work1 want1 size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work2, found))
    (hfound : found ≠ ssa_sym.sym.NONE)
    (himm : ssa_sym.sym.Arena.imm ar3 abi.TAG_PRIMARY_BOXED = ok (t, ar4))
    (hadd : ssa_sym.sym.Arena.add ar4 found t false = ok (i5, ar5))
    (fin : Fr ar5 ar') (x : BeamcProofs.Spec.FullVal)
    (dx : denote (BeamcProofs.SsaSym.Ext.absArena ar') V v.val = some x) :
    FullRepr hv (ρ i5.val) x ∧ BeamcProofs.SsaSym.valLane x = .Term := by
  have frames := BeamcProofs.RouteB.Checker.ExitFrame.aw_all d
  have f01 : Fr ar ar1 := frames.2.1 _ _ _ _ _ fa
  have f12 : Fr ar1 ar2 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ himm2
  obtain ⟨f23, hF⟩ := awl2_found hl2
  have f34 : Fr ar3 ar4 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ himm
  have f45 : Fr ar4 ar5 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_add _ hadd
  have f3' : Fr ar3 ar' := f34.trans (f45.trans fin)
  have f2' : Fr ar2 ar' := f23.trans f3'
  have f1' : Fr ar1 ar' := f12.trans f2'
  have f0' : Fr ar ar' := f01.trans f1'
  obtain ⟨p0, -⟩ := C.prefix f0'
  obtain ⟨p2, o2⟩ := C.prefix f2'
  have hraw : ar'.nodes.val[v.val]? = some (.Op 22#u16 l n1) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? p0 (BeamcProofs.CertCheck.MemReadSem.get_ok hget)
  have hA : (BeamcProofs.SsaSym.Ext.absArena ar')[v.val]? = some (.op 22 l.val n1.val) := by
    simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hraw, BeamcProofs.SsaSym.Ext.absNode]
  obtain ⟨bits, dxa, rfl⟩ := denote_float_box hA dx
  refine ⟨?_, rfl⟩
  have hbits : BeamcProofs.Sim.wordU (ρ a.val) = bits := fw_f64_sound C hd ih fa hna f1' dxa
  obtain ⟨p3, o3⟩ := C.prefix f3'
  have hF' := hF hfound
  obtain ⟨hal, hlt, hw⟩ := obj_reads hF' (by rw [hsz, hwant]; rfl) (by rw [hwant]; simp) C.mem8
    C.sumVal p3 o3 C.hroom C.hle C.halign M hv C.hreg C.ctx_apart
  have hw0 := hw 0 (by rw [hwant]; simp)
  have hw1 := hw 1 (by rw [hwant]; simp)
  simp only [hwant, List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one] at hw0 hw1
  have hi2 := (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm2 p2 o2 C.sumVal).1
  have hhdr : abi.HDR_FLOAT = ok 24#u64 := by
    simp (disch := decide) only [abi.HDR_FLOAT, BeamcProofs.ushl_lit]
    congr 1
  rw [hhdr] at h0; cases Result.ok_injective h0
  obtain ⟨hh, hmk, hhv⟩ := BeamcProofs.Spec.makeHeader_eq_abi 6 (by decide) 1#u64 (by decide)
  have hbridge : abi.make_header 24#u64 1#u64 = beamc_core.abi.make_header 24#u64 1#u64 := by
    simp only [BeamcCore.CertCheck.abi.make_header, beamc_core.abi.make_header,
      BeamcCore.CertCheck.abi.HDR_ARITY_SHIFT, beamc_core.abi.HDR_ARITY_SHIFT,
      BeamcCore.CertCheck.abi.HDR_SUBTAG_MASK, beamc_core.abi.HDR_SUBTAG_MASK,
      BeamcCore.CertCheck.abi.TAG_PRIMARY_HEADER, beamc_core.abi.TAG_PRIMARY_HEADER]
  have hmk' : beamc_core.abi.make_header 24#u64 1#u64 = ok hh := hmk
  rw [hbridge, hmk'] at h1; cases Result.ok_injective h1
  have hhead : hv.stable (ρ found.val).toNat =
      some (BeamcProofs.Spec.makeHeader BeamcProofs.Spec.hdrFloat 1) := by
    rw [hw0, hi2]
    congr 1
    apply UInt64.toNat_inj.mp
    have e2 : (BeamcProofs.Spec.makeHeader BeamcProofs.Spec.hdrFloat 1).toNat = i1.val := by
      simpa [BeamcProofs.Spec.hdrFloat] using hhv
    show i1.bv.toNat % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt i1.bv.isLt, e2]; rfl
  have hpay : hv.stable ((ρ found.val).toNat + 8) = some bits := by
    rw [hw1, ← hbits]; rfl
  obtain ⟨p5, o5⟩ := C.prefix fin
  have ha := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd).2.2 ar' C.sumVal p5 o5
  obtain ⟨p4, o4⟩ := C.prefix (f45.trans fin)
  have ht := (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm p4 o4 C.sumVal).1
  have hword : ρ i5.val = BitVec.ofNat 64 ((ρ found.val).toNat + 2) := by
    rw [ha, ht]
    simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, if_false, abi.TAG_PRIMARY_BOXED]
    apply BitVec.eq_of_toNat_eq
    have hb := (ρ found.val).isLt
    simp [BitVec.toNat_add]
    try omega
  rw [hword]
  have heq_w : BeamcProofs.Sim.wordU (BitVec.ofNat 64 ((ρ found.val).toNat + 2)) =
      UInt64.ofNat ((ρ found.val).toNat + 2) :=
    UInt64.toNat_inj.mp (by simp [BeamcProofs.Sim.wordU])
  exact BeamcProofs.Sim.FullRepr.of_legacy
    ⟨.floatBits bits, heq_w ▸ BeamcProofs.Spec.RefinesVal.float hal (ρ found.val).isLt hhead hpay, rfl⟩

/-- **A cons**: the word of a fresh cons `[a | b]` whose fields' words represent the operands. -/
theorem aw_cons_core (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) {ar ar1 ar2 ar3 ar4 ar5 : Arena} {v l n1 a b found t i2 : Std.U32}
    {work work1 work2 work3 : Std.U64} {want1 : alloc.vec.Vec Std.U32} {size : Std.I64}
    (hget : ssa_sym.sym.Arena.get ar v = ok (.Op 15#u16 l n1))
    (fa : certcheck_mach.path_check.field_word ar ps l d work = ok (a, ar1, work1))
    (fb : certcheck_mach.path_check.field_word ar1 ps n1 d work1 = ok (b, ar2, work2))
    (hna : a ≠ ssa_sym.sym.NONE) (hnb : b ≠ ssa_sym.sym.NONE)
    (hwant : want1.val = [a, b]) (hsz : size.val = 16)
    (hl1 : certcheck_mach.path_check.alloc_word_loop1 ar2 ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work2 want1 size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work3, found))
    (hfound : found ≠ ssa_sym.sym.NONE)
    (himm : ssa_sym.sym.Arena.imm ar3 abi.TAG_PRIMARY_LIST = ok (t, ar4))
    (hadd : ssa_sym.sym.Arena.add ar4 found t false = ok (i2, ar5))
    (fin : Fr ar5 ar') (x : BeamcProofs.Spec.FullVal)
    (dx : denote (BeamcProofs.SsaSym.Ext.absArena ar') V v.val = some x) :
    FullRepr hv (ρ i2.val) x ∧ BeamcProofs.SsaSym.valLane x = .Term := by
  have frames := BeamcProofs.RouteB.Checker.ExitFrame.aw_all d
  have f01 : Fr ar ar1 := frames.2.1 _ _ _ _ _ fa
  have f12 : Fr ar1 ar2 := frames.2.1 _ _ _ _ _ fb
  obtain ⟨f23, hF⟩ := awl1_found hl1
  have f34 : Fr ar3 ar4 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ himm
  have f45 : Fr ar4 ar5 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_add _ hadd
  have f3' : Fr ar3 ar' := f34.trans (f45.trans fin)
  have f2' : Fr ar2 ar' := f23.trans f3'
  have f1' : Fr ar1 ar' := f12.trans f2'
  have f0' : Fr ar ar' := f01.trans f1'
  -- the node
  obtain ⟨p0, -⟩ := C.prefix f0'
  have hraw : ar'.nodes.val[v.val]? = some (.Op 15#u16 l n1) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? p0 (BeamcProofs.CertCheck.MemReadSem.get_ok hget)
  have hA : (BeamcProofs.SsaSym.Ext.absArena ar')[v.val]? = some (.op 15 l.val n1.val) := by
    simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hraw, BeamcProofs.SsaSym.Ext.absNode]
  obtain ⟨xa, xb, dxa, dxb, rfl⟩ := denote_cons hA dx
  refine ⟨?_, rfl⟩
  have hn1 : n1.val ≠ NONE := fun e => C.denote_none (e ▸ dxb)
  -- lanes of the fields
  obtain ⟨ins, out, hsig, hfits⟩ := C.vsem.typed v.val 15 l.val n1.val (.inl hA)
  simp only [BeamcProofs.SsaSym.opSig] at hsig
  cases hsig
  obtain ⟨hla, hlb⟩ := hfits
  have lanea := lane_term hla
  have laneb : BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena ar') n1.val = some .Term := by
    rcases hlb with h | h
    · exact absurd h hn1
    · exact lane_term h
  have ra := fw_sound C hd ih fa hna f1' lanea xa dxa
  have rb := fw_sound C hd ih fb hnb f2' laneb xb dxb
  -- the object
  obtain ⟨p3, o3⟩ := C.prefix f3'
  have hF' := hF hfound
  obtain ⟨hal, hlt, hw⟩ := obj_reads hF' (by rw [hsz, hwant]; rfl) (by rw [hwant]; simp) C.mem8
    C.sumVal p3 o3 C.hroom C.hle C.halign M hv C.hreg C.ctx_apart
  have hw0 := hw 0 (by rw [hwant]; simp)
  have hw1 := hw 1 (by rw [hwant]; simp)
  simp only [hwant, List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one] at hw0 hw1
  -- the word
  obtain ⟨p5, o5⟩ := C.prefix fin
  have ha := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd).2.2 ar' C.sumVal p5 o5
  obtain ⟨p4, o4⟩ := C.prefix (f45.trans fin)
  have ht := (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm p4 o4 C.sumVal).1
  have hword : ρ i2.val = BitVec.ofNat 64 ((ρ found.val).toNat + 1) := by
    rw [ha, ht]
    simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, if_false, abi.TAG_PRIMARY_LIST]
    apply BitVec.eq_of_toNat_eq
    have hb := (ρ found.val).isLt
    simp [BitVec.toNat_add]
    try omega
  rw [hword]
  have r := BeamcProofs.Sim.FullRepr.cons (h := hv) (p := (ρ found.val).toNat) hal
    (ρ found.val).isLt hw0 hw1 (by simpa using ra) (by simpa using rb)
  exact r

/-! ## The tuple case -/

theorem mapM_get {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM g = some ys →
      l.length = ys.length ∧ ∀ j (h1 : j < l.length) (h2 : j < ys.length), g l[j] = some ys[j]
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨hl, hall⟩ := mapM_get hbs
    refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
    rcases j with _ | j
    · simpa using hb
    · simpa using hall j (by simpa using h1) (by simpa using h2)

theorem hdr_tuple_abi : abi.HDR_TUPLE = ok ⟨BitVec.ofNat 64 (0 * 4)⟩ := by
  simp only [abi.HDR_TUPLE]; rfl

theorem i64_u64_val (k : Std.I64) (h0 : 0 ≤ k.val) : (IScalar.hcast .U64 k).val = k.val.toNat := by
  have hb : (IScalar.hcast .U64 k).bv = k.bv := (IScalar.hcast_bv_eq .U64 k).trans (by simp)
  show (IScalar.hcast .U64 k).bv.toNat = _
  rw [hb]
  rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat k with ⟨_, _, ht⟩ | ⟨hn, _, _⟩
  · omega
  · omega

theorem usize_i64_val (n : Usize) (h : n.val ≤ 2 ^ 63 - 1) : (UScalar.hcast .I64 n).val = (n.val : Int) := by
  rw [UScalar.hcast_val_eq]
  apply Int.bmod_eq_of_le <;> simp at * <;> omega

theorem usize_u64_val (n : Usize) (h : n.val < 2 ^ 64) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem imul_val {x y z : Std.I64} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := IScalar.mul_equiv x y
  have hm : x * y = IScalar.mul x y := rfl
  rw [← hm, h] at e
  exact e.2.2.1

/-- The checker's extraction of `abi::make_header` is the ABI crate's. -/
theorem make_header_bridge (s a : Std.U64) :
    BeamcCore.CertCheck.abi.make_header s a = beamc_core.abi.make_header s a := by
  simp only [BeamcCore.CertCheck.abi.make_header, beamc_core.abi.make_header,
    BeamcCore.CertCheck.abi.HDR_ARITY_SHIFT, beamc_core.abi.HDR_ARITY_SHIFT,
    BeamcCore.CertCheck.abi.HDR_SUBTAG_MASK, beamc_core.abi.HDR_SUBTAG_MASK,
    BeamcCore.CertCheck.abi.TAG_PRIMARY_HEADER, beamc_core.abi.TAG_PRIMARY_HEADER]

/-- **A tuple**: the word of a fresh tuple whose header and fields' words represent its arity and
elements. -/
theorem aw_tuple_core (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) {ar ar1 ar2 ar3 ar4 ar5 : Arena} {v l n1 i7 found t i10 : Std.U32} {k : Std.I64}
    {work work1 work2 : Std.U64} {items want ws : alloc.vec.Vec Std.U32} {i5 i6 : Std.U64} {size : Std.I64}
    (hget : ssa_sym.sym.Arena.get ar v = ok (.Op 14#u16 l n1))
    (hgn : ssa_sym.sym.Arena.get ar n1 = ok (.Int k)) (hk0 : 0 ≤ k.val)
    (hli : ssa_sym.ssa.list_items ar l (alloc.vec.Vec.new Std.U32) = ok (true, items))
    (hlen : items.val.length = (IScalar.hcast .U64 k).val) (hmax : items.val.length ≤ 256)
    (h5 : abi.HDR_TUPLE = ok i5) (h6 : abi.make_header i5 (IScalar.hcast .U64 k) = ok i6)
    (himm7 : ssa_sym.sym.Arena.imm ar i6 = ok (i7, ar1)) (hwant : want.val = [i7])
    (hfws : certcheck_mach.path_check.field_words ar1 ps (alloc.vec.Vec.deref items) 0#usize d work want
      = ok (some ws, ar2, work1))
    {i9 : Std.I64} (hi9 : UScalar.hcast .I64 (alloc.vec.Vec.len ws) = i9) (hmul : 8#i64 * i9 = ok size)
    (hl0 : certcheck_mach.path_check.alloc_word_loop0 ar2 ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
      ps.src_projs ps.src_proj_words work1 ws size ssa_sym.sym.NONE 0#usize
      = ok (ar3, work2, found))
    (hfound : found ≠ ssa_sym.sym.NONE)
    (himm : ssa_sym.sym.Arena.imm ar3 abi.TAG_PRIMARY_BOXED = ok (t, ar4))
    (hadd : ssa_sym.sym.Arena.add ar4 found t false = ok (i10, ar5))
    (fin : Fr ar5 ar') (x : BeamcProofs.Spec.FullVal)
    (dx : denote (BeamcProofs.SsaSym.Ext.absArena ar') V v.val = some x) :
    FullRepr hv (ρ i10.val) x ∧ BeamcProofs.SsaSym.valLane x = .Term := by
  have frames := BeamcProofs.RouteB.Checker.ExitFrame.aw_all d
  have f01 : Fr ar ar1 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ himm7
  have f12 : Fr ar1 ar2 := frames.2.2 _ _ _ _ _ _ _ hfws
  obtain ⟨f23, hF⟩ := awl0_found hl0
  have f34 : Fr ar3 ar4 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ himm
  have f45 : Fr ar4 ar5 := BeamcProofs.RouteB.Checker.ArenaFrame.gt_add _ hadd
  have f3' : Fr ar3 ar' := f34.trans (f45.trans fin)
  have f2' : Fr ar2 ar' := f23.trans f3'
  have f1' : Fr ar1 ar' := f12.trans f2'
  have f0' : Fr ar ar' := f01.trans f1'
  obtain ⟨p0, -⟩ := C.prefix f0'
  obtain ⟨p1, o1⟩ := C.prefix f1'
  -- the node and its value
  have hraw : ar'.nodes.val[v.val]? = some (.Op 14#u16 l n1) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? p0 (BeamcProofs.CertCheck.MemReadSem.get_ok hget)
  have hA : (BeamcProofs.SsaSym.Ext.absArena ar')[v.val]? = some (.op 14 n1.val l.val) := by
    simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hraw, BeamcProofs.SsaSym.Ext.absNode]
  have hAn : (BeamcProofs.SsaSym.Ext.absArena ar')[n1.val]? = some (.int k.val) := by
    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? p0 (BeamcProofs.CertCheck.MemReadSem.get_ok hgn)
    simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, this, BeamcProofs.SsaSym.Ext.absNode]
  obtain ⟨xs, hch, rfl, hxl⟩ := denote_tuple hA hAn dx
  refine ⟨?_, rfl⟩
  have hvals := list_items_vals hli p0 V hch
  obtain ⟨hil, hiv⟩ := mapM_get hvals
  have heads := list_items_heads hli p0
  -- the items' lanes
  have hitems : ∀ j (hj : j < (alloc.vec.Vec.deref items).val.length), 0 ≤ j →
      BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena ar')
        (alloc.vec.Vec.deref items).val[j].val = some .Term := by
    intro j hj _
    have hder : (alloc.vec.Vec.deref items).val = items.val := by simp [alloc.vec.Vec.deref]
    have hj' : j < items.val.length := by simpa [hder] using hj
    simp only [hder]
    obtain ⟨jc, rest, hc, -⟩ := heads j hj'
    have hAc : (BeamcProofs.SsaSym.Ext.absArena ar')[jc.val]? = some (.op 16 items.val[j].val rest.val) := by
      simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hc, BeamcProofs.SsaSym.Ext.absNode]
    obtain ⟨ins, out, hsig, hfits⟩ := C.vsem.typed jc.val 16 _ _ (.inl hAc)
    simp only [BeamcProofs.SsaSym.opSig] at hsig
    cases hsig
    exact lane_term hfits.1
  -- the field words
  obtain ⟨L, hws, hLl, hrep⟩ := fws_sound C hd ih _ ar1 ar2 (alloc.vec.Vec.deref items) 0#usize want ws work work1
    le_rfl hfws f2' hitems
  rw [hwant] at hws
  have hLlen : L.length = items.val.length := by simpa using hLl
  -- the object
  obtain ⟨p3, o3⟩ := C.prefix f3'
  have hwl : ws.val.length = items.val.length + 1 := by rw [hws]; simp [hLlen]; try omega
  have hsz : size.val = 8 * ws.val.length := by
    rw [imul_val hmul, ← hi9, usize_i64_val _ (by simp; omega)]; simp
  obtain ⟨hal, hlt, hw⟩ := obj_reads (hF hfound) hsz (by omega) C.mem8 C.sumVal p3 o3 C.hroom C.hle
    C.halign M hv C.hreg C.ctx_apart
  -- the header
  have hi7 := (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm7 p1 o1 C.sumVal).1
  rw [hdr_tuple_abi] at h5; cases Result.ok_injective h5
  have harity : (IScalar.hcast .U64 k).val < 2 ^ 58 := by omega
  obtain ⟨hh, hmk, hhv⟩ := BeamcProofs.Spec.makeHeader_eq_abi 0 (by decide) (IScalar.hcast .U64 k) harity
  rw [make_header_bridge, hmk] at h6; cases Result.ok_injective h6
  have hxsl : xs.length = (IScalar.hcast .U64 k).val := by
    rw [i64_u64_val k hk0]; omega
  have hw0 := hw 0 (by omega)
  simp only [hws, List.cons_append, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at hw0
  have hhead : hv.stable (ρ found.val).toNat =
      some (BeamcProofs.Spec.makeHeader BeamcProofs.Spec.hdrTuple xs.length) := by
    rw [hw0, hi7]
    congr 1
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat, BeamcProofs.Spec.hdrTuple]
    rw [hxsl]
    have e2 : (BeamcProofs.Spec.makeHeader 0 (IScalar.hcast .U64 k).val).toNat = i6.val := by
      simpa using hhv
    show i6.bv.toNat % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt i6.bv.isLt, e2]; rfl
  -- the elements
  have helems : BeamcProofs.Sim.FullReprElems hv ((ρ found.val).toNat + 8) xs := by
    refine elems_of xs _ (fun j => ρ (L.getD j 0#u32).val) (fun j hj => ?_)
    have hjL : j < L.length := by omega
    have hjI : j < items.val.length := by omega
    have hwj := hw (j + 1) (by omega)
    simp only [hws, List.cons_append, List.getElem_cons_succ] at hwj
    refine ⟨?_, ?_⟩
    · rw [show (ρ found.val).toNat + 8 + 8 * j = (ρ found.val).toNat + 8 * (j + 1) by ring, hwj]
      simp [List.getElem?_eq_getElem hjL]
    rw [List.getD_eq_getElem _ _ hjL]
    exact hrep j hjL items.val[j] (by simp [alloc.vec.Vec.deref, List.getElem?_eq_getElem hjI]) xs[j]
      (by have := hiv j hjI (by omega); simpa using this)
  -- the word
  obtain ⟨p5, o5⟩ := C.prefix fin
  have ha := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd).2.2 ar' C.sumVal p5 o5
  obtain ⟨p4, o4⟩ := C.prefix (f45.trans fin)
  have ht := (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm p4 o4 C.sumVal).1
  have hword : ρ i10.val = BitVec.ofNat 64 ((ρ found.val).toNat + 2) := by
    rw [ha, ht]
    simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, if_false, abi.TAG_PRIMARY_BOXED]
    apply BitVec.eq_of_toNat_eq
    have hb := (ρ found.val).isLt
    simp [BitVec.toNat_add]
    try omega
  rw [hword]
  exact BeamcProofs.Sim.FullRepr.tuple hal (ρ found.val).isLt (by omega) hhead helems

/-- `alloc_word` at depth `d` gives words representing the node's value, a term-lane value. -/
def AWS2 (C : Ctx f V Ew ρ ar' ps hv M) (d : Std.U32) : Prop :=
  ∀ (ar a1 : Arena) (v w : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar ps v d work = ok (w, a1, work1) →
    w ≠ ssa_sym.sym.NONE → Fr a1 ar' →
    ∀ x, denote (BeamcProofs.SsaSym.Ext.absArena ar') V v.val = some x →
      FullRepr hv (ρ w.val) x ∧ BeamcProofs.SsaSym.valLane x = .Term

set_option maxHeartbeats 3000000 in
/-- **One depth of `alloc_word`**: its tuple and cons blocks, given `alloc_word` one deeper. -/
theorem aw_step (C : Ctx f V Ew ρ ar' ps hv M) {d d1 : Std.U32} (hd : d + 1#u32 = ok d1)
    (ih : AWS C d1) : AWS2 C d := by
  intro ar a1 v w work work1 run ne fin x dx
  have none_of : ∀ {b : Arena} {c : Std.U64}, ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, work1) → False :=
    fun h => ne (by have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.1.symm)
  unfold certcheck_mach.path_check.alloc_word at run
  by_cases h1 : d > 64#u32
  · rw [if_pos h1] at run; exact (none_of run).elim
  rw [if_neg h1] at run
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos h2] at run; exact (none_of run).elim
  rw [if_neg h2] at run
  by_cases h3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos h3] at run; exact (none_of run).elim
  rw [if_neg h3] at run
  by_cases h4 : ps.room <= 0#i64
  · rw [if_pos h4] at run; exact (none_of run).elim
  rw [if_neg h4] at run
  obtain ⟨nd, hget, run⟩ := (bind_eq_ok _ _ _).mp run
  cases nd <;> try exact (none_of run).elim
  rename_i op l n1
  try dsimp only at run
  by_cases ht : op = ssa_sym.ssa.OP_MAKE_TUPLE
  · rw [if_pos ht] at run
    have hop : op = 14#u16 := by rw [ht]; simp only [ssa_sym.ssa.OP_MAKE_TUPLE]
    subst hop
    obtain ⟨nd2, hgn, run⟩ := (bind_eq_ok _ _ _).mp run
    cases nd2 <;> try exact (none_of run).elim
    rename_i k
    try dsimp only at run
    by_cases hk : k >= 0#i64
    swap
    · rw [if_neg hk] at run; exact (none_of run).elim
    rw [if_pos hk] at run
    have hk0 : 0 ≤ k.val := by scalar_tac
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
    by_cases hi1 : i < i1
    swap
    · rw [if_neg hi1] at run; exact (none_of run).elim
    rw [if_pos hi1] at run
    obtain ⟨arity, har, run⟩ := (bind_eq_ok _ _ _).mp run
    have har' : arity = IScalar.hcast .U64 k := (Result.ok_injective har).symm
    subst har'
    obtain ⟨⟨b, items⟩, hli, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if b then _ else _) = ok (w, a1, work1) := run
    cases b
    · rw [if_neg (by decide)] at run; exact (none_of run).elim
    rw [if_pos rfl] at run
    obtain ⟨i3, hi3, run⟩ := (bind_eq_ok _ _ _).mp run
    have hi3' : i3 = UScalar.cast .U64 (alloc.vec.Vec.len items) := (Result.ok_injective hi3).symm
    by_cases hne : (i3 != IScalar.hcast .U64 k) = true
    · rw [if_pos hne] at run; exact (none_of run).elim
    rw [if_neg hne] at run
    have heq : i3 = IScalar.hcast .U64 k := by
      simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hne
    by_cases hm : alloc.vec.Vec.len items > certcheck_mach.path_check.MAX_ALLOC_FIELDS
    · rw [if_pos hm] at run; exact (none_of run).elim
    rw [if_neg hm] at run
    have hmax : items.val.length ≤ 256 := by
      simp only [certcheck_mach.path_check.MAX_ALLOC_FIELDS] at hm
      have h' : ¬ ((256#usize : Usize).val < (alloc.vec.Vec.len items).val) := hm
      simp at h'; omega
    have hlen : items.val.length = (IScalar.hcast .U64 k).val := by
      rw [← heq, hi3', usize_u64_val _ (by simp; omega)]; simp
    obtain ⟨i5, h5, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i6, h6, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨i7, ar1⟩, himm7, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨want, hpush, run⟩ := (bind_eq_ok _ _ _).mp run
    have hwant : want.val = [i7] := by rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]; simp
    obtain ⟨⟨o, ar2, wk1⟩, hfws, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    cases o
    · exact (none_of run).elim
    rename_i ws
    try dsimp only at run
    obtain ⟨i9, hi9, run⟩ := (bind_eq_ok _ _ _).mp run
    have hi9' : UScalar.hcast .I64 (alloc.vec.Vec.len ws) = i9 := Result.ok_injective hi9
    obtain ⟨size, hmul, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨ar3, wk2, found⟩, hl0, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if found = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
    by_cases hf : found = ssa_sym.sym.NONE
    · rw [if_pos hf] at run; exact (none_of run).elim
    rw [if_neg hf] at run
    obtain ⟨⟨t, ar4⟩, himm, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨⟨i10, ar5⟩, hadd, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : ok (i10, ar5, wk2) = ok (w, a1, work1) := run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact aw_tuple_core C hd ih hget hgn hk0 hli hlen hmax h5 h6 himm7 hwant hfws hi9' hmul hl0 hf
      himm hadd fin x dx
  rw [if_neg ht] at run
  by_cases hc : op = ssa_sym.ssa.OP_MAKE_CONS
  swap
  · rw [if_neg hc] at run
    by_cases hfb : op = ssa_sym.ssa.OP_FLOAT_BOX
    swap
    · rw [if_neg hfb] at run; exact (none_of run).elim
    rw [if_pos hfb] at run
    have hop : op = 22#u16 := by rw [hfb]; simp only [ssa_sym.ssa.OP_FLOAT_BOX]
    subst hop
    obtain ⟨⟨a, ar1, wk1⟩, fa, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if a = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
    by_cases hna : a = ssa_sym.sym.NONE
    · rw [if_pos hna] at run; exact (none_of run).elim
    rw [if_neg hna] at run
    obtain ⟨i0, h0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, h1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨i2, ar2⟩, himm2, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨want, hp1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨want1, hp2, run⟩ := (bind_eq_ok _ _ _).mp run
    have hwant : want1.val = [i2, a] := by
      rw [BeamcProofs.Ssa.push_ok _ _ _ hp2, BeamcProofs.Ssa.push_ok _ _ _ hp1]; simp
    obtain ⟨i4, hi4, run⟩ := (bind_eq_ok _ _ _).mp run
    have hi4' : UScalar.hcast .I64 (alloc.vec.Vec.len want1) = i4 := Result.ok_injective hi4
    obtain ⟨size, hmul, run⟩ := (bind_eq_ok _ _ _).mp run
    have hsz : size.val = 16 := by
      rw [imul_val hmul, ← hi4', usize_i64_val _ (by simp [hwant])]; simp [hwant]
    obtain ⟨⟨ar3, wk2, found⟩, hl2, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if found = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
    by_cases hf : found = ssa_sym.sym.NONE
    · rw [if_pos hf] at run; exact (none_of run).elim
    rw [if_neg hf] at run
    obtain ⟨⟨t, ar4⟩, himm, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨⟨i5, ar5⟩, hadd, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : ok (i5, ar5, wk2) = ok (w, a1, work1) := run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact aw_float_box_core C hd ih hget fa hna h0 h1 himm2 hwant hsz hl2 hf himm hadd fin x dx
  rw [if_pos hc] at run
  have hop : op = 15#u16 := by rw [hc]; simp only [ssa_sym.ssa.OP_MAKE_CONS]
  subst hop
  obtain ⟨⟨a, ar1, wk1⟩, fa, run⟩ := (bind_eq_ok _ _ _).mp run
  try dsimp only at run
  obtain ⟨⟨b, ar2, wk2⟩, fb, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if a = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  by_cases hna : a = ssa_sym.sym.NONE
  · rw [if_pos hna] at run; exact (none_of run).elim
  rw [if_neg hna] at run
  by_cases hnb : b = ssa_sym.sym.NONE
  · rw [if_pos hnb] at run; exact (none_of run).elim
  rw [if_neg hnb] at run
  obtain ⟨want, hp1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨want1, hp2, run⟩ := (bind_eq_ok _ _ _).mp run
  have hwant : want1.val = [a, b] := by
    rw [BeamcProofs.Ssa.push_ok _ _ _ hp2, BeamcProofs.Ssa.push_ok _ _ _ hp1]; simp
  obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
  have hi1' : UScalar.hcast .I64 (alloc.vec.Vec.len want1) = i1 := Result.ok_injective hi1
  obtain ⟨size, hmul, run⟩ := (bind_eq_ok _ _ _).mp run
  have hsz : size.val = 16 := by
    rw [imul_val hmul, ← hi1', usize_i64_val _ (by simp [hwant])]; simp [hwant]
  obtain ⟨⟨ar3, wk3, found⟩, hl1, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if found = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  by_cases hf : found = ssa_sym.sym.NONE
  · rw [if_pos hf] at run; exact (none_of run).elim
  rw [if_neg hf] at run
  obtain ⟨⟨t, ar4⟩, himm, run⟩ := (bind_eq_ok _ _ _).mp run
  try dsimp only at run
  obtain ⟨⟨i2, ar5⟩, hadd, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : ok (i2, ar5, wk3) = ok (w, a1, work1) := run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact aw_cons_core C hd ih hget fa fb hna hnb hwant hsz hl1 hf himm hadd fin x dx

/-- Past depth 64 `alloc_word` gives no word. -/
theorem aws2_big (C : Ctx f V Ew ρ ar' ps hv M) {d : Std.U32} (hd : d > 64#u32) : AWS2 C d := by
  intro ar a1 v w work work1 run ne
  unfold certcheck_mach.path_check.alloc_word at run
  rw [if_pos hd] at run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq] at e
  exact absurd e.1.symm ne

theorem aws_of (C : Ctx f V Ew ρ ar' ps hv M) {d : Std.U32} (h : AWS2 C d) : AWS C d :=
  fun ar a1 v w work work1 run ne fin x dx => (h ar a1 v w work work1 run ne fin x dx).1

/-- Every depth, by induction on `65 - depth`. -/
theorem aws2_all (C : Ctx f V Ew ρ ar' ps hv M) (k : Nat) :
    ∀ (d : Std.U32), 65 - d.val ≤ k → AWS2 C d := by
  induction k with
  | zero =>
    intro d hd
    exact aws2_big C (by scalar_tac)
  | succ k ih =>
    intro d hd
    by_cases hb : d > 64#u32
    · exact aws2_big C hb
    have e := UScalar.add_equiv d 1#u32
    split at e
    · rename_i d1 hd1
      have hd1' : d + 1#u32 = ok d1 := Result.match.isOk.mp hd1
      have hv1 := BeamcProofs.RouteB.Checker.ExitFrame.add1_u32 hd1'
      exact aw_step C hd1' (aws_of C (ih d1 (by scalar_tac)))
    · exfalso; scalar_tac
    · exact e.elim

/-- **`W-ALLOC-SOUND`**: under the run's facts, the exit memory and `hv` reading it on the epoch's
region, an accepted `alloc_word` word represents the node's value. -/
theorem AllocWordSoundThm (C : Ctx f V Ew ρ ar' ps hv M) :
    BeamcProofs.RouteB.Checker.ExitWords.AllocWordSound V Ew ps ρ ar' hv := by
  intro ar a1 v w work work1 run ne fin x dx
  obtain ⟨r, hl⟩ := aws2_all C 65 0#u32 (by simp) ar a1 v w work work1 run ne fin x dx
  rw [hl]; exact r

end BeamcProofs.RouteB.Checker.AllocWord
