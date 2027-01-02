import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.SrcSteps
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.CertCheck.RaisedEntry

/-!
# No `Fresh` flag node in a non-`MapGetElements` barrier's paired results

`pair_results` allocates a `Node.Fresh` flag node only for a `.Prim _ .MapGetElements _ (some _)` row.
On any accepted path, a barrier whose opcode/immediates are not `MapGetElements` (`op = B_PRIM → imm[0]? ≠ some 11#u64`)
cannot have a `Fresh` node in its `bar_res` entry.

* `pair_results_loop_no_fresh`: `pair_results_loop` only pushes `.Val` leaves, preserving absence of `.Fresh`.
* `paired_results_no_fresh_or_map`: every entry of `paired_results` either has no `.Fresh` node or comes from a
  `MapGetElements` row with a failure edge.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.NoFresh

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows grows_refl)

private theorem grows_tr {a b c : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : Grows a b)
    (h2 : Grows b c) : Grows a c := ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

/-- Every element of `vs` is a `Val` leaf (or `ar` overflowed). -/
def AllVal (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (vs : List Std.U32) : Prop :=
  ar.overflow = true ∨ ∀ t ∈ vs, ∃ k, ar.nodes.val[t.val]? = some (.Val k)

theorem AllVal.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {vs : List Std.U32}
    (g : Grows ar ar') (h : AllVal ar vs) : AllVal ar' vs := by
  rcases h with ho | h
  · exact .inl (g.2 ho)
  · exact .inr fun t ht => by
      obtain ⟨k, hk⟩ := h t ht
      exact ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hk⟩

theorem pair_results_loop_allVal {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen : alloc.vec.Vec Std.U32} {vs : alloc.vec.Vec Std.U32}
    {dup : Bool} {d : Std.Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r)
    (h0 : AllVal ar vs.val) :
    Grows ar r.1 ∧ AllVal r.1 r.2.2.1.val := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      certcheck_mach.path_check.pair_results_loop.body defs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => Grows ar s.1 ∧ AllVal s.1 s.2.2.1.val)
    (fun s => Grows ar s.1 ∧ AllVal s.1 s.2.2.1.val) ?_ ?_ _ _ ⟨grows_refl ar, h0⟩ h
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp', i'⟩ ⟨ga, hv⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · split at step
      · simp at step
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := step
        split at hbr
        · simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          exact ⟨ga, hv⟩
        · obtain ⟨sn2, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨nd, a2⟩, hval, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨v2, hpush, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hval
          obtain ⟨-, hnode, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
          have hv' : AllVal a2 v2.val := by
            cases hov : a2.overflow with
            | true => exact .inl hov
            | false =>
              rcases hnode with ho | hval_nd
              · rw [hov] at ho; cases ho
              · have hvp := BeamcProofs.Ssa.push_ok _ _ _ hpush
                refine .inr fun t ht => ?_
                rw [hvp] at ht
                rcases List.mem_append.mp ht with ht | ht
                · exact (hv.mono g2).resolve_left (by simp [hov]) t ht
                · simp only [List.mem_singleton] at ht
                  subst ht
                  exact ⟨vi, hval_nd⟩
          exact ⟨grows_tr ga g2, hv'⟩
    · simp at step
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp'⟩ ⟨ga, hv⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := step
        exact ⟨ga, hv⟩
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
      exact ⟨ga, hv⟩

/-- A `pair_results` `Ok (some vs)` result is either all `Val` leaves (or overflow), or its row is a
`MapGetElements` with a failure edge. -/
theorem pair_results_allVal_or_map {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) :
    Grows ar r.2.1 ∧
      ∀ vs, r.1 = core.result.Result.Ok (some vs) →
        AllVal r.2.1 vs.val ∨
        ∃ (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
          (po : BeamcCore.Opt.ssa.PrimOp) (t : Std.U32),
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)) := by
  have hG : Grows ar r.2.1 := (BeamcProofs.CertCheck.PairedVal.pair_results_fresh (seen0 := []) h (by simp)).1
  refine ⟨hG, ?_⟩
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; intro _ hv; simp at hv
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb with hsb
    peel_bind h as row with hrow
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; intro _ hv; simp at hv
    · rw [ite_eq_iff] at h
      rcases h with ⟨hl, h⟩ | ⟨hl, h⟩
      · ok_inj h; subst h
        intro vs' hv; exact .inl (.inr fun t ht => by
          simp at hv; subst hv; simp [alloc.vec.Vec.new] at ht)
      · have hlF : left = false := by
          cases left with
          | true => exact absurd rfl hl
          | false => rfl
        subst hlF
        peel_bind h as o1
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · ok_inj h; subst h; intro _ hv; simp at hv
        rw [if_neg (by decide : ¬ (false = true))] at h
        peel_bind h as defs
        peel_bind h as b2 with hb2
        cases b2 with
        | false =>
          peel_bind h as ⟨ar0, vs0⟩ with hf
          simp only [Bool.false_eq_true, ↓reduceIte] at hf
          ok_inj hf
          obtain ⟨rfl, rfl⟩ := hf
          peel_bind h as ⟨ar1, seen1, vs1, dup⟩ with hlp
          obtain ⟨-, hv⟩ := pair_results_loop_allVal hlp (.inr fun t ht => by simp [alloc.vec.Vec.new] at ht)
          change (ite _ _ _) = _ at h
          rw [ite_eq_iff] at h
          rcases h with ⟨-, h⟩ | ⟨-, h⟩
          · ok_inj h; subst h; intro _ hv; simp at hv
          · ok_inj h; subst h
            intro vs' hv'; exact .inl (by simp at hv'; subst hv'; exact hv)
        | true =>
          have hmap : ∃ ds po pa t, row = .Prim ds po pa (some t) := by
            cases row with
            | Prim ds po pa o2 =>
              cases o2 with
              | none => cases (Result.ok_injective hb2)
              | some t => exact ⟨ds, po, pa, t, rfl⟩
            | _ => cases (Result.ok_injective hb2)
          obtain ⟨ds, po, pa, t, rfl⟩ := hmap
          obtain ⟨blt, hsb'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
          obtain ⟨klt, hrow'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
          intro _ _
          exact .inr ⟨b, k, sb, ds, pa, po, t, ho,
            by rw [List.getElem?_eq_getElem blt, ← hsb'],
            by rw [List.getElem?_eq_getElem klt, ← hrow']⟩

/-- Every entry of `paired_results` is either all `Val` leaves (or overflow), or comes from a
`MapGetElements` row with a failure edge. -/
theorem paired_results_allVal_or_map {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    Grows ar ar' ∧ ∀ e ∈ out.val,
      AllVal ar' e.2.val ∨
      ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (po : BeamcCore.Opt.ssa.PrimOp) (t : Std.U32),
        px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : Grows ar ar1 ∧ ∀ e ∈ out1.val,
      AllVal ar1 e.2.val ∨
      ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (po : BeamcCore.Opt.ssa.PrimOp) (t : Std.U32),
        px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => Grows ar s.1 ∧ ∀ e ∈ s.2.1.val,
        AllVal s.1 e.2.val ∨
        ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
          (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (po : BeamcCore.Opt.ssa.PrimOp) (t : Std.U32),
          px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)))
      (fun s => Grows ar s.1 ∧ ∀ e ∈ s.2.1.val,
        AllVal s.1 e.2.val ∨
        ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
          (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (po : BeamcCore.Opt.ssa.PrimOp) (t : Std.U32),
          px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)))
      ?_ ?_ _ _ ⟨grows_refl ar, fun e he => by simp [alloc.vec.Vec.new] at he⟩ hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' ⟨ga, hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          obtain ⟨g1, hv1⟩ := pair_results_allVal_or_map hp
          have ga1 := grows_tr ga g1
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact ⟨ga1, fun e he => (hou e he).imp_left (AllVal.mono g1)⟩
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              refine ⟨ga1, fun e he => ?_⟩
              rcases List.mem_append.mp he with he | he
              · exact (hou e he).imp_left (AllVal.mono g1)
              · simp only [List.mem_singleton] at he
                subst he
                rcases hv1 vs rfl with hv | ⟨b, k, sb, ds, pa, po, t, hsr, hsb, hrow⟩
                · exact .inl hv
                · exact .inr ⟨i.val, ts, ss, b, k, sb, ds, pa, po, t,
                    by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hsr, hsb, hrow⟩
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact ⟨ga1, fun e he => (hou e he).imp_left (AllVal.mono g1)⟩
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y ⟨ga, hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact ⟨ga, hou⟩
      · ok_inj step; subst step; exact ⟨ga, hou⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; obtain ⟨ho, rfl⟩ := h; obtain rfl := Option.some.inj ho; exact inv
  · ok_inj h; simp at h

private theorem bsStart_barrier_key_op {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .BsStartMatch pa (some t)) = ok (some key)) :
    key.1 = certcheck_mach.path_check.B_BS_START := by
  have ho_none : ∀ {o1}, certcheck_mach.path_check.prim_query_key .BsStartMatch = ok o1 → o1 = none := by
    intro o1 ho1
    unfold certcheck_mach.path_check.prim_query_key at ho1
    obtain ⟨⟨code, k⟩, hk, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
    obtain ⟨o2, ho2, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
    cases o2 with
    | none => exact (Result.ok_injective ho1).symm
    | some row =>
      have hpro := BeamcProofs.SsaSym.Ext.prim_row_ok ho2 row rfl
      unfold encode.prim_key at hk
      obtain ⟨⟨c2, p2⟩, hser, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      have ec : c2 = code := (Prod.mk.inj (Result.ok_injective hk)).1
      subst ec
      have hadm := BeamcProofs.SsaSym.Ext.serialize_prim_admitted hser
      rcases hpro.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
      · cases hadm.1 hc
      · cases hadm.2.1 hc
      · obtain ⟨_, _, _, h⟩ := hadm.2.2.1 hc; cases h
      · cases hadm.2.2.2.1 hc
      · cases hadm.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.2.2 hc
  unfold certcheck_mach.path_check.barrier_key at hkey
  simp only [bind_ok, ↓reduceIte, core.option.Option.is_some, core.option.Option.is_none] at hkey
  split at hkey
  · split at hkey
    · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
      have e := Option.some.inj (Result.ok_injective hkey); rw [← e]
    · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
      split at hkey
      · obtain ⟨o1, ho1, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have := ho_none ho1; subst this; simp at hkey
      · simp at hkey
  · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
    split at hkey
    · obtain ⟨o1, ho1, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
      have := ho_none ho1; subst this; simp at hkey
    · simp at hkey

/-- **A `MapGetElements` row's barrier key** has `op = B_PRIM` and `imm[0]? = some 11#u64`. -/
theorem mapGetElements_key {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some t)) = ok (some key)) :
    key.1 = certcheck_mach.path_check.B_PRIM ∧ key.2.1.val[0]? = some 11#u64 := by
  unfold certcheck_mach.path_check.barrier_key at h
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨o1, ho1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o1 with
    | none => exact absurd (Result.ok_injective h) (by simp)
    | some imm1 =>
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      rw [← e]
      refine ⟨rfl, ?_⟩
      unfold certcheck_mach.path_check.prim_query_key at ho1
      obtain ⟨⟨code, k1⟩, hk1, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
      obtain ⟨o2, -, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
      cases o2 with
      | none => simp at ho1
      | some _ =>
        have e3 := Option.some.inj (Result.ok_injective ho1)
        subst e3
        unfold encode.prim_key at hk1
        obtain ⟨⟨c1, p1⟩, hser, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        have hc1 : c1 = 11#u32 := by
          unfold encode.serialize_prim at hser
          simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok,
            BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS, Result.ok.injEq, Prod.mk.injEq] at hser
          exact hser.1.symm
        subst hc1
        obtain ⟨i1, hi1, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        obtain ⟨k0, hk0, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        obtain ⟨k2, hlp, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        obtain ⟨_, e2⟩ := Prod.mk.inj (Result.ok_injective hk1)
        subst e2
        have hi1' : i1 = 11#u64 := by
          have h' : UScalar.cast .U64 11#u32 = i1 := Result.ok_injective hi1
          rw [← h']
          apply UScalar.eq_of_val_eq
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
          rfl
        subst hi1'
        have hk0' : k0.val = [11#u64] := by
          simpa using BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
        have hpre : k0.val <+: k2.val := by
          unfold encode.prim_key_loop at hlp
          exact BeamcProofs.Opt.Escape.loop_success _ (fun s => k0.val <+: s.1.val)
            (fun r => k0.val <+: r.val)
            (fun ⟨a, idx⟩ ⟨a', idx'⟩ hp hb => by
              unfold encode.prim_key_loop.body at hb
              by_cases hlt : idx < p1.len
              · simp only [hlt, ite_true] at hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨a1, ha1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                cases Result.ok_injective hb
                have := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha1
                exact hp.trans (by rw [this]; exact List.prefix_append _ _)
              · simp only [hlt, ite_false] at hb
                cases Result.ok_injective hb)
            (fun ⟨a, idx⟩ r hp hb => by
              unfold encode.prim_key_loop.body at hb
              by_cases hlt : idx < p1.len
              · simp only [hlt, ite_true] at hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                cases Result.ok_injective hb
              · simp only [hlt, ite_false] at hb
                cases Result.ok_injective hb
                exact hp)
            (k0, 0#usize) k2 (List.prefix_refl _) hlp
        exact BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (by simp [hk0'])
  · exact absurd (Result.ok_injective h) (by simp)

/-- **The pairs consumed so far match `MapGetElements` rows only to `B_PRIM` / `11` barriers.** -/
def PairedKey (f : BeamcCore.Opt.ssa.SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (px : BeamcCore.Opt.certfmt.PathExt) (p : certcheck_mach.path_check.P) : Prop :=
  p.next_bar.val = p.next_pair.val ∧ ∀ i < p.next_pair.val, ∃ q bar,
    px.pairs.val[i]? = some q ∧ p.bars.val[i]? = some bar ∧ q.1 = bar.step ∧
    (∀ b k sb ds po pa t, certcheck_mach.path_check.src_row_at f pc q.2 = ok (some (b, k, false)) →
      f.blocks.val[b.val]? = some sb → sb.instrs.val[k.val]? = some (.Prim ds po pa (some t)) →
      (po = .MapGetElements ∧ bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∨
        (po = .BsStartMatch ∧ bar.op = certcheck_mach.path_check.B_BS_START))

theorem PairedKey.keep {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {p q : certcheck_mach.path_check.P} (h : PairedKey f pc px p)
    (hb : q.bars = p.bars) (h1 : q.next_pair = p.next_pair) (h2 : q.next_bar = p.next_bar) :
    PairedKey f pc px q := by
  unfold PairedKey at h ⊢
  rw [hb, h1, h2]
  exact h

/-- Helper: when `pair_barrier` succeeds on a `MapGetElements` row at `b, k`, the paired barrier has
`op = B_PRIM` and `imm[0]? = some 11#u64`. -/
private theorem pair_barrier_op_nf {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.op = key.1 ∧ bar.imm.val = key.2.1.val := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i opEq
  obtain ⟨bimm, himm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i immNe
  exact ⟨_, List.getElem?_eq_getElem blt, UScalar.eq_of_val_eq (by simpa using opEq),
    BeamcProofs.RouteB.Checker.Rule6Args.imm_eq_of_ne_false himm immNe⟩

private theorem prim_fail_eq_mapGet {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {po : BeamcCore.Opt.ssa.PrimOp} {t : Std.U32}
    {args : Slice Std.U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (_hsym : certcheck_mach.path_check.instr_sym ar f (.Prim ds po pa (some t)) args = ok (s3, ar'))
    (hkey : ∃ key, certcheck_mach.path_check.barrier_key (.Prim ds po pa (some t)) = ok (some key))
    (_hs3 : s3.kind = .Raising ∨ s3.kind = .Effect) :
    po = .MapGetElements ∨ po = .BsStartMatch := by
  obtain ⟨key, hk⟩ := hkey
  unfold certcheck_mach.path_check.barrier_key at hk
  dsimp only at hk
  obtain ⟨bs, hbs, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
  have tail_is_map : (do
      let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) po (alloc.vec.Vec.deref pa)
        (core.option.Option.is_some (some t))
      if b = true then do
        let o1 ← certcheck_mach.path_check.prim_query_key po
        match o1 with
        | none => ok none
        | some imm => do
          let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
          ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
      else ok none) = ok (some key) → po = .MapGetElements := by
    intro ht
    obtain ⟨b1, hb1, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
    cases b1
    · simp at ht
    · unfold certcheck_mach.path_check.prim_defs_ok at hb1
      obtain ⟨⟨code, key1⟩, hk1, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      obtain ⟨o, ho, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases o with
      | none => cases Result.ok_injective hb1
      | some ap =>
        have hcode := (BeamcProofs.SsaSym.Ext.prim_row_ok ho ap rfl).2.2
        simp only [core.option.Option.is_some, ↓reduceIte, Std.bind_ok] at hb1
        cases hbo : ap.branch_only
        · rw [hbo] at hb1; simp at hb1
        · have hc11 : code = 11#u32 := by
            rcases hcode with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
              first | exact h | (rw [hbo] at h; cases h)
          exact (BeamcProofs.SsaSym.Ext.prim_key_admitted hk1).2.2.2.1 hc11
  split at hk
  · rename_i hbs_true
    right; subst hbs_true
    cases po <;> first | rfl | exact absurd (Result.ok_injective hbs) (by decide)
  · left
    obtain ⟨b2, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
    split at hk
    · split at hk
      · split at hk
        · simp [core.option.Option.is_none] at hk
          exact tail_is_map hk
        · exact tail_is_map hk
      · exact tail_is_map hk
    · exact tail_is_map hk

private theorem pair_barrier_check_map {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P}
    {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    {b k : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hb : f.blocks.val[b.val]? = some sb) (hins : sb.instrs.val[k.val]? = some ins)
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hpb : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1))
    (hrow_at : ∀ b' k' sb' ds po pa t, certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds po pa (some t)) →
      b'.val = b.val ∧ k'.val = k.val)
    (hpo_ok : ∀ ds po pa t, ins = .Prim ds po pa (some t) → po = .MapGetElements ∨ po = .BsStartMatch)
    (hbars : ps1.bars = ps.bars)
    (hnp : ps1.next_pair.val = ps.next_pair.val + 1)
    (hnb : ps1.next_bar.val = ps.next_bar.val + 1)
    (hp : PairedKey f pc px ps) : PairedKey f pc px ps1 := by
  obtain ⟨bar, hb1, hq, _⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_pairs hpb
  obtain ⟨bar', hb1', hop', himm'⟩ := pair_barrier_op_nf hpb
  have ebar : bar' = bar := Option.some.inj (hb1'.symm.trans hb1)
  rw [ebar] at hop' himm'
  have e0 := hp.1
  refine ⟨by omega, fun i hi => ?_⟩
  rw [hbars]
  by_cases hin : i = ps.next_pair.val
  · subst hin
    refine ⟨_, bar, hq, by rw [← e0]; exact hb1, rfl, fun b' k' sb' ds po pa t hsr hsb' hins' => ?_⟩
    obtain ⟨eb, ek⟩ := hrow_at b' k' sb' ds po pa t hsr hsb' hins'
    rw [eb, hb] at hsb'
    obtain rfl := Option.some.inj hsb'
    rw [ek, hins] at hins'
    obtain rfl := Option.some.inj hins'
    rcases hpo_ok ds po pa t rfl with hpo | hpo
    · subst hpo
      obtain ⟨hkop, hkimm⟩ := mapGetElements_key hkey
      exact .inl ⟨rfl, hop'.trans hkop, by rw [himm']; exact hkimm⟩
    · subst hpo
      exact .inr ⟨rfl, hop'.trans (bsStart_barrier_key_op hkey)⟩
  · exact hp.2 i (by omega)

/-- A `Next` row keeps `PairedKey`. -/
theorem row_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {BI S : Nat} {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (cS : BeamcProofs.CertCheck.CutWalk.Cnt f pc BI S)
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize}
    {w w' : Std.U64} (hb : b.val = i.val) (hss : ps.step.val = S + k.val) (hk : k.val < sb.instrs.val.length)
    (runs : fr0 ≠ ssa_sym.sym.NONE → k.val ≤ fr0.val)
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hp : PairedKey f pc px ps) : PairedKey f pc px ps' := by
  obtain ⟨hh, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ := BeamcProofs.SsaSym.Ext.src_row_pair h
  · exact hp.keep (congrArg (·.1.1.1) hh) c1 c2
  obtain ⟨blk, ins, uses, argsv, ara, hbk, hins, -, -, -, -, hbr⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h (fun e => by rw [e] at c1; omega)
  have eblk : blk = sb := Option.some.inj (by rw [hb] at hbk; exact hbk.symm.trans h2)
  subst eblk
  have hrow_at : ∀ b' k' sb' ds po pa t, certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds po pa (some t)) →
      b'.val = b.val ∧ k'.val = k.val := by
    intro b' k' sb' ds po pa t hsr _ _
    obtain ⟨b'', k'', l'', e, eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.src_row_at_row cS h1 h2 h3 h4 hss hk runs hsr
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨eb.trans hb.symm, ek⟩
  have eb : ps'.bars = ps.bars := congrArg (·.1.1.1) hh
  have e0 := hp.1
  rcases hbr with ⟨-, s3, arb, hsym, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, -, -, -, hcall⟩
  · obtain ⟨key, psp, arp, rr, w1p, hs3k, hkey, hpb⟩ : ∃ key psp arp rr w1p,
        (s3.kind = .Raising ∨ s3.kind = .Effect) ∧
        certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
        certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some rr, arp, psp, w1p) := by
      rcases hbn with ⟨hk1, key, psp, arp, rr, w1p, _, _, hkey, hpb, -⟩ |
        ⟨hk1, key, psp, arp, rr, w1p, _, hkey, hpb, -⟩
      · exact ⟨key, psp, arp, rr, w1p, hk1, hkey, hpb⟩
      · exact ⟨key, psp, arp, rr, w1p, hk1, hkey, hpb⟩
    obtain ⟨bar, hb1, hq, _⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_pairs hpb
    obtain ⟨bar', hb1', hop', himm'⟩ := pair_barrier_op_nf hpb
    have ebar : bar' = bar := Option.some.inj (hb1'.symm.trans hb1)
    rw [ebar] at hop' himm'
    refine ⟨by omega, fun idx hidx => ?_⟩
    rw [eb]
    by_cases hin : idx = ps.next_pair.val
    · subst hin
      refine ⟨_, bar, hq, by rw [← e0]; exact hb1, rfl, fun b' k' sb' ds po pa t hsr hsb' hins' => ?_⟩
      obtain ⟨eb', ek'⟩ := hrow_at b' k' sb' ds po pa t hsr hsb' hins'
      rw [eb', hb] at hsb'
      rw [h2] at hsb'
      obtain rfl := Option.some.inj hsb'
      rw [ek', hins] at hins'
      obtain rfl := Option.some.inj hins'
      rcases prim_fail_eq_mapGet hsym ⟨key, hkey⟩ hs3k with hpo | hpo
      · subst hpo
        obtain ⟨hkop, hkimm⟩ := mapGetElements_key hkey
        exact .inl ⟨rfl, hop'.trans hkop, by rw [himm']; exact hkimm⟩
      · subst hpo
        exact .inr ⟨rfl, hop'.trans (bsStart_barrier_key_op hkey)⟩
    · exact hp.2 idx (by omega)
  · obtain ⟨ts, ss, bar, hq, hb1, hts, hss_eq, -, -⟩ :=
      BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcall
    refine ⟨by omega, fun idx hidx => ?_⟩
    rw [eb]
    by_cases hin : idx = ps.next_pair.val
    · subst hin
      refine ⟨(ts, ss), bar, hq, by rw [← e0]; exact hb1, hts, fun b' k' sb' ds po pa t hsr hsb' hins' => ?_⟩
      dsimp only at hsr
      rw [hss_eq] at hsr
      obtain ⟨eb', ek'⟩ := hrow_at b' k' sb' ds po pa t hsr hsb' hins'
      rw [eb', hb, h2] at hsb'
      obtain rfl := Option.some.inj hsb'
      rw [ek', hins, hins_eq] at hins'
      cases hins'
    · exact hp.2 idx (by omega)

/-- A taken row keeps `PairedKey`. -/
theorem taken_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {BI S : Nat} {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (cS : BeamcProofs.CertCheck.CutWalk.Cnt f pc BI S)
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize}
    {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (hb : b.val = i.val) (hss : ps.step.val = S + k.val) (hk : k.val < sb.instrs.val.length)
    (runs : fr0 ≠ ssa_sym.sym.NONE → k.val ≤ fr0.val)
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    (hp : PairedKey f pc px ps) : PairedKey f pc px ps' := by
  obtain ⟨blk, ins, uses, argsv, ara, hbk, hins, -, -, -, -, -, s3, arb, hsym, -, tk, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  have eblk : blk = sb := Option.some.inj (by rw [hb] at hbk; exact hbk.symm.trans h2)
  subst eblk
  have hrow_at : ∀ b' k' sb' ds po pa t', certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds po pa (some t')) →
      b'.val = b.val ∧ k'.val = k.val := by
    intro b' k' sb' ds po pa t' hsr _ _
    obtain ⟨b'', k'', l'', e, eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.src_row_at_row cS h1 h2 h3 h4 hss hk runs hsr
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨eb.trans hb.symm, ek⟩
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    exact hp.keep rfl rfl rfl
  · obtain ⟨hk1, -, key, r, ar3, ps1, w1, ps2, hkey, hpb, -, -, -, hex, hcl⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    obtain ⟨env, rd, rfl⟩ := hcl.1
    exact (pair_barrier_check_map (by rwa [hb]) hins hkey hpb hrow_at
      (fun ds po pa t he => by subst he; exact prim_fail_eq_mapGet hsym ⟨key, hkey⟩ hk1)
      (congrArg (·.1.1.1) hh) c1 c2 hp).keep rfl rfl rfl
  · obtain ⟨hk1, -, key, r, ar3, ps1, w1, hkey, hpb, -, hor⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    have ⟨hnp', hnb', hbars'⟩ : ps'.next_pair = ps1.next_pair ∧ ps'.next_bar = ps1.next_bar ∧ ps'.bars = ps1.bars := by
      rcases hor with ⟨-, hbo⟩ | ⟨-, hbo⟩
      · unfold certcheck_mach.path_check.prim_bo_row at hbo
        obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        split at hbo
        · exact absurd (Result.ok_injective hbo) (by simp)
        · obtain ⟨⟨zero, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨raised, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨nd, hps2⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
              obtain ⟨bc, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨just, ar4, w2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar4.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · simp only [↓reduceIte] at hbo
                    obtain ⟨s, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    obtain ⟨b1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    split at hbo
                    · obtain ⟨ps3, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                      have e := Result.ok_injective hbo
                      simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at e
                      obtain ⟨⟨-, -⟩, -, rfl, -⟩ := e
                      obtain ⟨⟨_, _, hclr⟩, -⟩ := BeamcProofs.SsaSym.Ext.clear_defs_ok hcl
                      rw [hclr, hps2]; exact ⟨rfl, rfl, rfl⟩
                    · exact absurd (Result.ok_injective hbo) (by simp)
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp)
      · unfold certcheck_mach.path_check.bs_start_bo_row at hbo
        dsimp only at hbo
        split at hbo
        · exact absurd (Result.ok_injective hbo) (by simp)
        · obtain ⟨i1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨atom_true, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨failed, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨nd, hps2⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
              obtain ⟨bc, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨just, ar4, w2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar4.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · obtain ⟨ps3, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    have e := Result.ok_injective hbo
                    simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at e
                    obtain ⟨⟨-, -⟩, -, rfl, -⟩ := e
                    obtain ⟨⟨_, _, hclr⟩, -⟩ := BeamcProofs.SsaSym.Ext.clear_defs_ok hcl
                    rw [hclr, hps2]; exact ⟨rfl, rfl, rfl⟩
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp)
    exact (pair_barrier_check_map (by rwa [hb]) hins hkey hpb hrow_at
      (fun ds po pa t he => by subst he; exact prim_fail_eq_mapGet hsym ⟨key, hkey⟩ hk1)
      (congrArg (·.1.1.1) hh) c1 c2 hp).keep hbars' hnp' hnb'

/-- Along a block's rows, `PairedKey` is preserved. -/
theorem rows_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {BI S : Nat} {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (cS : BeamcProofs.CertCheck.CutWalk.Cnt f pc BI S)
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    {bu n : Std.Usize} (hbu : bu.val = i.val) (hn : n.val = sb.instrs.val.length)
    {z z1 : BeamcProofs.CertCheck.CutWalk.BState}
    (ch : Relation.ReflTransGen
      (BeamcProofs.CertCheck.CutWalk.ContStep (BeamcProofs.CertCheck.CutWalk.blkBody f px bu fr0 n))
      z z1)
    (hss : z.2.1.step.val = S + z.2.2.2.1.val) (hz0 : z.2.2.2.1.val = 0)
    {hl0 : z.2.2.2.2 = none} (nb : ∀ e, z1.2.2.2.2 ≠ some (.Bad e))
    (hp : PairedKey f pc px z.2.1) :
    z1.2.1.step.val = S + z1.2.2.2.1.val ∧
      (z1.2.2.2.2 = none → ∀ j, z.2.2.2.1.val ≤ j → j < z1.2.2.2.1.val → ¬ (fr0 ≠ ssa_sym.sym.NONE ∧ fr0.val = j)) ∧
      PairedKey f pc px z1.2.1 := by
  induction ch with
  | refl => exact ⟨hss, fun _ _ h1 h2 => by omega, hp⟩
  | @tail u v _ hs ih =>
    obtain ⟨ar, ps, w, k, left⟩ := u
    obtain ⟨hklt, hl, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ :=
      BeamcProofs.CertCheck.CutWalk.blk_cont hs
    subst hl
    obtain ⟨ihs, ihn, ihp⟩ := ih (by intro e; simp)
    simp only at ihs ihn ihp nb ⊢
    have kv : k1.val = k.val + 1 := BeamcProofs.CertCheck.RegRoles.add1 hk1
    have sv : st1.val = ps1.step.val + 1 := BeamcProofs.CertCheck.CutWalk.succ32 hst
    have hklt' : k.val < sb.instrs.val.length := Nat.lt_of_lt_of_eq hklt hn
    have runs : fr0 ≠ ssa_sym.sym.NONE → k.val ≤ fr0.val := by
      intro hne
      by_contra hgt
      exact ihn trivial fr0.val (by omega) (by omega) ⟨hne, rfl⟩
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
      | false =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        have ks : ps1.step.val = ps.step.val :=
          congrArg (·.2.val) (BeamcProofs.SsaSym.Ext.src_row_pair hrow).1
        refine ⟨by omega, fun _ j h1 h2 hj => ?_, ?_⟩
        · by_cases hjk : j = k.val
          · have := htk.mpr ⟨hj.1, by rw [hj.2, hjk]⟩
            cases this
          · exact ihn trivial j h1 (by omega) hj
        · exact (row_pairedKey cS h1 h2 h3 h4 hbu ihs hklt' runs hrow ihp).keep rfl rfl rfl
    | Left t a =>
      cases takes with
      | false => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
      | true =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        have ks : ps1.step.val = ps.step.val := (BeamcProofs.CertCheck.CutWalk.taken_count hrow).1
        refine ⟨by omega, fun h => by simp at h, ?_⟩
        exact (taken_pairedKey cS h1 h2 h3 h4 hbu ihs hklt' runs hrow ihp).keep rfl rfl rfl
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      exact absurd rfl (nb e)

open BeamcProofs.CertCheck.CutWalk in
/-- **One block of the walk that goes on** keeps `PairedKey`. -/
theorem cnt_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x x1 : WSt}
    (hs : ContStep (walkBody f px pc) x x1) (nb : ∀ e, x1.2.2.2.1 ≠ .Bad e)
    (hg : x1.2.2.2.2.2 = true) (c : Cnt f pc x.2.2.2.2.1.val x.2.1.step.val)
    (hp : PairedKey f pc px x.2.1) :
    Cnt f pc x1.2.2.2.2.1.val x1.2.1.step.val ∧ PairedKey f pc px x1.2.1 := by
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
  simp only at hg nb c hp ⊢
  subst hg
  obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, -, chR, stop, tl⟩,
    after⟩ := src_block_spec hblk nb
  have e1 : ps1.step.val = ps2.step.val ∧ (PairedKey f pc px ps2 → PairedKey f pc px ps1) := by
    rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
    · have hh := BeamcProofs.SsaSym.Ext.bind_params_held hbp
      exact ⟨congrArg (·.2.val) hh, fun h =>
        h.keep (congrArg (·.1.1.1) hh) (bind_params_pair hbp) (bind_params_bar hbp)⟩
    · cases h
    · cases h
  have nbR : ∀ e, left ≠ some (.Bad e) := by
    intro e he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  obtain ⟨r1, r2, r3, -⟩ := rows_count chR rfl nbR
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  simp only [z0, Nat.add_zero] at r1 r2 r3
  obtain ⟨-, -, hpR⟩ := rows_pairedKey c (List.getElem?_eq_getElem hbi) (by rw [← hbu]; exact hsb) harm hfr
    hbu rfl chR (by simp) (by simp) (hl0 := rfl) nbR hp
  have cN : Cnt f pc (bi.val + 1) (ps.step.val + width sb fr) :=
    .next c (List.getElem?_eq_getElem hbi) (by rw [← hbu]; exact hsb) harm hfr
  have e2 : ps2.step.val = ps.step.val + width sb fr ∧ PairedKey f pc px ps2 := by
    rcases tl with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, ht⟩, hst, rfl⟩
    · obtain ⟨h1, h2⟩ := r3 (by rw [hl]; simp)
      have wv : width sb fr = fr.val + 1 := if_neg h1
      exact ⟨by omega, hpR⟩
    · have hk : k1.val = sb.instrs.val.length := by
        have a1 : k1.val ≤ sb.instrs.val.length := rows_k_le chR (Nat.zero_le _)
        have a2 : sb.instrs.val.length ≤ k1.val := by
          rcases stop with h | h
          · exact h
          · exact absurd hl h
        omega
      have hN := no_failure_row hfr (fun j hj => r2 hl j (by omega) (by omega))
      have wv : width sb fr = sb.instrs.val.length + 1 := if_pos hN
      have sv := succ32 hst
      rcases BeamcProofs.SsaSym.Ext.src_term_pair ht hsb nb with kp | ⟨-, -, -, ⟨ts, rfl⟩, -⟩
      · have ks : ps3.step.val = psR.step.val := congrArg (·.2.2.2.val) kp
        refine ⟨by simp only; omega, ?_⟩
        exact hpR.keep (congrArg (·.2.2.1.1.1) kp) (congrArg (·.1) kp) (congrArg (·.2.1) kp)
      · exfalso
        rcases after with ⟨t, a, h, -⟩ | ⟨-, h, -⟩
        · cases h
        · cases h
  rw [BeamcProofs.CertCheck.RegRoles.add1 hbi1, e1.1, e2.1]
  exact ⟨cN, e1.2 e2.2⟩

open BeamcProofs.CertCheck.CutWalk in
/-- **Along the src walk**, `PairedKey` is preserved. -/
theorem walk_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x y xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x y)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) (c : Cnt f pc x.2.2.2.2.1.val x.2.1.step.val)
    (hp : PairedKey f pc px x.2.1) :
    Relation.ReflTransGen (ContStep (walkBody f px pc)) y xe → y.2.2.2.2.2 = true →
      Cnt f pc y.2.2.2.2.1.val y.2.1.step.val ∧ PairedKey f pc px y.2.1 := by
  induction ch with
  | refl => exact fun _ _ => ⟨c, hp⟩
  | @tail u v _ hs ih =>
    intro rest hg
    have gu : u.2.2.2.2.2 = true := by
      obtain ⟨ar, ps, w, out, bi, going⟩ := u
      exact (walk_cont hs).1
    obtain ⟨c1, p1⟩ := ih (.head hs rest) gu
    exact cnt_pairedKey hs (step_nb hs rest nb) hg c1 p1

open BeamcProofs.CertCheck.CutWalk in
/-- **The walk's last block, left along an edge or exit**, keeps `PairedKey`. -/
theorem edge_pairedKey {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x x1 : WSt}
    (hs : ContStep (walkBody f px pc) x x1) (nb : ∀ e, x1.2.2.2.1 ≠ .Bad e)
    (c : Cnt f pc x.2.2.2.2.1.val x.2.1.step.val)
    (hp : PairedKey f pc px x.2.1) :
    PairedKey f pc px x1.2.1 := by
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at nb c hp ⊢
  obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, -, chR, stop, tl⟩,
    after⟩ := src_block_spec hblk nb
  have e1 : PairedKey f pc px ps2 → PairedKey f pc px ps1 := by
    rcases after with ⟨_, _, -, ⟨-, -, -, hbp⟩ | ⟨-, -, e⟩⟩ | ⟨-, -, rfl⟩
    · have hh := BeamcProofs.SsaSym.Ext.bind_params_held hbp
      exact fun h => h.keep (congrArg (·.1.1.1) hh) (bind_params_pair hbp) (bind_params_bar hbp)
    · rw [e]; exact id
    · exact id
  have nbR : ∀ e, left ≠ some (.Bad e) := by
    intro e he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  obtain ⟨r1, r2, -, -⟩ := rows_count chR rfl nbR
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  simp only [z0, Nat.add_zero] at r1 r2
  obtain ⟨-, -, hpR⟩ := rows_pairedKey c (List.getElem?_eq_getElem hbi) (by rw [← hbu]; exact hsb) harm hfr
    hbu rfl chR (by simp) (by simp) (hl0 := rfl) nbR hp
  refine e1 ?_
  rcases tl with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, ht⟩, hst, rfl⟩
  · exact hpR
  · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht hsb nb with kp | ⟨hp_inc, hb_inc, -, ⟨ts, rfl⟩, hleft_t⟩
    · exact hpR.keep (congrArg (·.2.2.1.1.1) kp) (congrArg (·.1) kp) (congrArg (·.2.1) kp)
    · have hk : k1.val = sb.instrs.val.length := by
        have a1 : k1.val ≤ sb.instrs.val.length := rows_k_le chR (Nat.zero_le _)
        have a2 : sb.instrs.val.length ≤ k1.val := by
          rcases stop with h | h
          · exact h
          · exact absurd hl h
        omega
      have hN := no_failure_row hfr (fun j hj => r2 hl j (by omega) (by omega))
      have sv := succ32 hst
      obtain ⟨ar1t, opt, immt, argst, rest, rt, hpb_t, -, -, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_left ht hsb hleft_t
      obtain ⟨bart, hbt, hpt, -⟩ := pair_barrier_pairs hpb_t
      obtain ⟨_, _, hps3_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb_t
      obtain ⟨_, hh_t⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb_t
      have hstep3 : ps3.step.val = psR.step.val := congrArg (·.2.val) hh_t
      refine ⟨by simp only; rw [hb_inc, hp_inc, hpR.1], fun idx hidx => ?_⟩
      simp only at hidx ⊢
      by_cases hlt_idx : idx < psR.next_pair.val
      · obtain ⟨q, b, hq, hb, hqb, hm⟩ := hpR.2 idx hlt_idx
        exact ⟨q, b, hq, by rw [hps3_eq]; exact hb, hqb, hm⟩
      · have hidx_eq : idx = psR.next_pair.val := by omega
        subst hidx_eq
        refine ⟨(bart.step, psR.step), bart, hpt, ?_, rfl, fun b' k' sb' ds po pa tf hsr _ _ => ?_⟩
        · rw [hps3_eq]; simpa [hpR.1] using hbt
        · subst hN
          have := src_row_at_term c (List.getElem?_eq_getElem hbi) (by rw [← hbu]; exact hsb) harm hfr
            (by show psR.step.val = ps.step.val + sb.instrs.val.length; omega)
            (by
              rw [show (bart.step, psR.step).2 = psR.step from rfl, ← hstep3]
              have := st3.hBounds
              change st3.val < 4294967296 at this
              omega) hsr
          cases this

open BeamcProofs.CertCheck.CutWalk BeamcProofs.CertCheck.BarStepOnce in
/-- **No `Fresh` flag node in a barrier's paired results** on an accepted path, when the barrier's
source row is not a `MapGetElements` with a failure edge. -/
theorem noFresh_of_accepted_notMapFail {World : Type} (R0 : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val])
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (notMapFail : op = certcheck_mach.path_check.B_PRIM → imm.val[0]? = some 11#u64 →
      ∀ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ds pa tf,
        X.f.blocks.val[b]? = some sb →
        sb.instrs.val[k]? = some (BeamcCore.Opt.ssa.SsaInstr.Prim ds .MapGetElements pa (some tf)) →
        (∃ px ss b' k', X.cert.paths.val[pi.val]? = some px ∧
          px.pairs.val[psT.bars.val.length]? = some (step, ss) ∧
          b'.val = b ∧ k'.val = k ∧
          certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b', k', false))) →
        False)
    (hnoBs : op ≠ certcheck_mach.path_check.B_BS_START := by decide) :
    ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j) := by
  intro e he hes t ht_in j hfresh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have gEv := tgt_event_grow (barGrows gcG) hte
  have fa : BeamcProofs.CertCheck.Walk.Facts ar :=
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
  obtain ⟨hpc', hpx, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, hall⟩ :=
    src_walk_of_accepted hA
  have nbE : ∀ e', fo ≠ .Bad e' := by
    intro e' he'
    have := hbad e' he'
    subst this
    exact src_walk_nv hwalk he'
  obtain ⟨-, hpairE⟩ := hall nbE
  -- extract paired_results call from TgtAt
  have ht_copy := ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
  obtain ⟨p4s, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have hbr : psT.bar_res = br := by
    simpa [startP, hps0] using BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  rw [hbr] at he
  obtain ⟨g34, hallOrMap⟩ := paired_results_allVal_or_map hpr
  have no4 : ar4.overflow = false := by
    cases h0 : ar4.overflow
    · rfl
    · exfalso
      obtain ⟨-, o4s, -, -⟩ := apply_src_projs_fields hasp
      have := (walkRun_grow R0 gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)).2 (o4s h0)
      rw [fa2.2.2.1] at this; cases this
  rcases hallOrMap e he with hAV | ⟨idx, ts, ss, b, k, sb, ds, pa, po, tf, hq, he1, hsr, hsb, hrow⟩
  · rcases hAV with ho4 | hvals
    · rw [ho4] at no4; cases no4
    · obtain ⟨kv, hkv⟩ := hvals t ht_in
      have pre4 : ar4.nodes.val <+: ar.nodes.val :=
        p4s.trans (walkRun_grow R0 gcG (barGrows gcG) (WalkRun.iter hw hi) (.inr fun _ h => by cases h)).1
      have hval : ar.nodes.val[t.val]? = some (.Val kv) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pre4 hkv
      rw [hval] at hfresh
      cases hfresh
  · -- PairedKey holds at psE
    obtain ⟨s0, np0, nb0⟩ := srcStart_zero hs
    have hidx_lt : idx < psE.next_pair.val := by
      rw [hpairE]
      exact (List.getElem?_eq_some_iff.mp hq).1
    by_cases hne : X.cert.cut.paths.val[pi.val].f_blocks.val = []
    · have := src_walk_empty_ps hwalk hne
      rw [this] at hidx_lt
      omega
    obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nbE hne
    have pkE : PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psE := by
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; exact Cnt.zero
      have pk0 : PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psS0 :=
        ⟨by omega, fun idx' hidx' => by omega⟩
      cases hg : gE with
      | true => exact (walk_pairedKey chE nbE c0 pk0 .refl hg).2
      | false =>
        subst hg
        have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
            (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
        rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
        · exact absurd hrefl.symm hne_end
        · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
          obtain ⟨cPrev, pkPrev⟩ := walk_pairedKey chPrev nbE c0 pk0 (.single stepLast) gu
          exact edge_pairedKey stepLast nbE cPrev pkPrev
    obtain ⟨q', bar', hq', hb', hqb, hmap⟩ := pkE.2 idx hidx_lt
    have eqq : q' = (ts, ss) := Option.some.inj (hq'.symm.trans hq)
    subst eqq
    have hbar_step : bar'.step = step := by rw [← hqb, ← he1, hes]
    have hbars_eq : psE.bars = psS0.bars :=
      congrArg (·.1) (walk_cursors chE nbE).log
    rw [hbars_eq] at hb'
    -- current barrier is at psS0.bars[psT.bars.len]
    obtain ⟨vals, ar1, res, terms, -, l1, hfin, hbars_app⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
    set bar : certcheck_mach.path_check.Bar :=
      { step, op, imm, args, results := res, epoch := st.epoch }
    have hb_cur : ps'.bars.val[psT.bars.val.length]? = some bar := by
      rw [hbars_app]
      simp [bar]
    obtain ⟨_, _, ⟨-, pre2⟩, -, -, -⟩ :=
      barrier_epochs R0 gcG ht_copy hy hs hpc hsg hi hte
    obtain ⟨_, _, hbarS, hbarP, -⟩ := tgt_bar_pend R0 gcG ht_copy hs hpc hsg sf ct hi hte fa2.2.2.1 pre2
    rw [hbarP] at hb_cur
    have ebar_def := Option.some.inj hb_cur
    rw [ebar_def] at hbarS
    -- bars are strictly increasing in step
    obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ := tgt_rest R0 ht_copy hy hs
    obtain ⟨nET, wET⟩ := BeamcProofs.CertCheck.CutWalk.walkRun_append_mstep runT hw
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
    have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
      rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]
      exact bars_pairwise_lt sf wET rfl cr0 (by simp [startP, hps0])
    have hidx_eq : idx = psT.bars.val.length := by
      have hpw := List.pairwise_iff_getElem.mp hpwS
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hb'
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hbarS
      rcases Nat.lt_trichotomy idx psT.bars.val.length with lt | eq | gt
      · have hlt_st := hpw idx psT.bars.val.length h1 h2 lt
        rw [e1, e2, hbar_step] at hlt_st
        simp only [bar] at hlt_st
        omega
      · exact eq
      · have hlt_st := hpw psT.bars.val.length idx h2 h1 gt
        rw [e1, e2, hbar_step] at hlt_st
        simp only [bar] at hlt_st
        omega
    subst hidx_eq
    have ebar : bar' = bar := Option.some.inj (hb'.symm.trans hbarS)
    subst ebar
    rcases hmap b k sb ds po pa tf hsr hsb hrow with ⟨hpo, hkop, hkimm⟩ | ⟨hpo, hkop⟩
    · subst hpo
      exact notMapFail hkop hkimm b k sb ds pa tf hsb hrow
        ⟨X.cert.paths.val[pi.val], ss, b, k, List.getElem?_eq_getElem hpx,
          by rwa [show ts = step from hqb.trans hbar_step] at hq, rfl, rfl, hsr⟩
    · exact absurd hkop hnoBs

open BeamcProofs.CertCheck.CutWalk BeamcProofs.CertCheck.BarStepOnce in
/-- **No `Fresh` flag node in a non-`MapGetElements` barrier's paired results** on an accepted path. -/
theorem noFresh_of_accepted_notMap {World : Type} (R0 : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val])
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64))
    (hnoBs : op ≠ certcheck_mach.path_check.B_BS_START := by decide) :
    ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j) :=
  noFresh_of_accepted_notMapFail R0 gcG ct hA ht hpc hsg sf hi hte fa2
    (fun h1 h2 _ _ _ _ _ _ _ _ _ => notMap ⟨h1, h2⟩) hnoBs

/-- `pair_results_loop` only appends elements to `vs` and grows `ar`. -/
theorem pair_results_loop_prefix {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen : alloc.vec.Vec Std.U32} {vs : alloc.vec.Vec Std.U32}
    {dup : Bool} {d : Std.Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r) :
    Grows ar r.1 ∧ vs.val <+: r.2.2.1.val ∧
      (r.1.overflow = false → r.2.2.2 = false →
        vs.val.length = d.val + 1 →
        (∀ j d0 x, defs.val[j]? = some d0 → j < d.val → vs.val[j + 1]? = some x →
          ar.nodes.val[x.val]? = some (.Val d0)) →
        ∀ j d0 x, defs.val[j]? = some d0 → r.2.2.1.val[j + 1]? = some x →
          r.1.nodes.val[x.val]? = some (.Val d0)) := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      certcheck_mach.path_check.pair_results_loop.body defs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => Grows ar s.1 ∧ vs.val <+: s.2.2.1.val ∧
      (s.1.overflow = false → s.2.2.2.1 = false →
        vs.val.length = d.val + 1 →
        (∀ j d0 x, defs.val[j]? = some d0 → j < d.val → vs.val[j + 1]? = some x →
          ar.nodes.val[x.val]? = some (.Val d0)) →
        s.2.2.1.val.length = s.2.2.2.2.val + 1 ∧
        ∀ j d0 x, defs.val[j]? = some d0 → j < s.2.2.2.2.val → s.2.2.1.val[j + 1]? = some x →
          s.1.nodes.val[x.val]? = some (.Val d0)))
    (fun s => Grows ar s.1 ∧ vs.val <+: s.2.2.1.val ∧
      (s.1.overflow = false → s.2.2.2 = false →
        vs.val.length = d.val + 1 →
        (∀ j d0 x, defs.val[j]? = some d0 → j < d.val → vs.val[j + 1]? = some x →
          ar.nodes.val[x.val]? = some (.Val d0)) →
        ∀ j d0 x, defs.val[j]? = some d0 → s.2.2.1.val[j + 1]? = some x →
          s.1.nodes.val[x.val]? = some (.Val d0)))
    ?_ ?_ _ _ ⟨grows_refl ar, List.prefix_refl _, fun _ _ hl hd => ⟨hl, hd⟩⟩ h
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp', i'⟩ ⟨ga, hp, hinv⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · split at step
      · simp at step
      · obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := step
        split at hbr
        · simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          exact ⟨ga, hp, fun _ hd _ _ => by cases hd⟩
        · obtain ⟨sn2, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨nd, a2⟩, hval, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨v2, hpush, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hval
          have hvp := BeamcProofs.Ssa.push_ok _ _ _ hpush
          refine ⟨grows_tr ga g2, hp.trans ⟨[nd], hvp.symm⟩, fun ho2 hdp hl0 hd0 => ?_⟩
          have ho1 : a.overflow = false := by
            cases h1 : a.overflow
            · rfl
            · have := g2.2 h1; rw [ho2] at this; cases this
          obtain ⟨hvlen, hprev⟩ := hinv ho1 hdp hl0 hd0
          have hi2v : i2.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize
            rw [hi2] at this; simp at this; exact this.2.1
          obtain ⟨-, hnode, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
          have hnd : a2.nodes.val[nd.val]? = some (.Val vi) := hnode.resolve_left (by simp [ho2])
          obtain ⟨hilt, hvi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
          refine ⟨by rw [hvp, List.length_append, List.length_singleton, hvlen, hi2v], fun j d0 x hdj hj hxj => ?_⟩
          rw [hi2v] at hj
          rw [hvp] at hxj
          dsimp only at hvlen hprev
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · have hlt : j + 1 < v.val.length := by rw [hvlen]; omega
            rw [List.getElem?_append_left hlt] at hxj
            exact BeamcProofs.CertCheck.AddSound.prefix_getElem? g2.1 (hprev j d0 x hdj hj hxj)
          · rw [List.getElem?_append_right (by rw [hvlen]), show i.val + 1 - v.val.length = 0 by rw [hvlen]; omega,
              List.getElem?_cons_zero, Option.some.injEq] at hxj
            subst hxj
            rw [List.getElem?_eq_getElem hilt] at hdj
            have : d0 = vi := (Option.some.inj hdj).symm.trans hvi_eq.symm
            subst this
            exact hnd
    · simp at step
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp'⟩ ⟨ga, hp, hinv⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · rename_i hlt_d
      split at step
      · rename_i hdp_t
        simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := step
        refine ⟨ga, hp, fun ho hdp _ _ => absurd hdp (by simp [hdp_t])⟩
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
    · rename_i hge_d
      simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
      refine ⟨ga, hp, fun ho hdp hl0 hd0 j d0 x hdj hxj => ?_⟩
      obtain ⟨-, hprev⟩ := hinv ho hdp hl0 hd0
      have hlt_i : j < i.val := by
        have hlen := (List.getElem?_eq_some_iff.mp hdj).1
        have : ¬ (i.val < defs.val.length) := by simpa [alloc.vec.Vec.len] using hge_d
        omega
      exact hprev j d0 x hdj hlt_i hxj

/-- For a `MapGetElements` row with a failure edge, `pair_results` puts a `.Fresh` node at index `0`
and `.Val ds[j]` at index `j + 1`. -/
theorem pair_results_mapGet_flag0 {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    {b k : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs))
    (nov : r.2.1.overflow = false) :
    (∃ flag kf, vs.val[0]? = some flag ∧ r.2.1.nodes.val[flag.val]? = some (.Fresh kf)) ∧
      (∀ j d x, ds.val[j]? = some d → vs.val[j + 1]? = some x →
        r.2.1.nodes.val[x.val]? = some (.Val d)) := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho'
  have e0 := Result.ok_injective (ho.symm.trans ho')
  subst e0
  change (Std.bind _ _) = _ at h
  peel_bind h as sb' with hsb'
  obtain ⟨blt, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
  have esb : sb' = sb := by
    rw [List.getElem?_eq_getElem blt] at hsb; exact hsb_eq.trans (Option.some.inj hsb)
  subst esb
  peel_bind h as row with hrow
  obtain ⟨klt, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
  have erow : row = .Prim ds .MapGetElements pa (some t) := by
    rw [List.getElem?_eq_getElem klt] at hins; exact hrow_eq.trans (Option.some.inj hins)
  subst erow
  peel_bind h as send
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; subst h; simp at hv
  · peel_bind h as defs with hdefs
    have hdefs_eq : defs.val = ds.val := by
      unfold ssa.verify.instr_defs at hdefs
      exact (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations_eq
        (instruction := .Prim ds .MapGetElements pa (some t)) (values := defs) hdefs).symm
    peel_bind h as b2 with hb2
    have hb2T : b2 = true := by
      simpa using (Result.ok_injective hb2).symm
    subst hb2T
    peel_bind h as ⟨ar0, vs0⟩ with hf
    simp only [↓reduceIte] at hf
    peel_bind hf as ⟨flag, ar2⟩ with hfr
    peel_bind hf as vs1 with hpush1
    ok_inj hf
    obtain ⟨rfl, rfl⟩ := hf
    peel_bind h as ⟨ar1, seen1, vs2, dup⟩ with hlp
    obtain ⟨glp, hpref, hdest⟩ := pair_results_loop_prefix hlp
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hndup, h⟩
    · ok_inj h; subst h; simp at hv
    · ok_inj h; subst h
      have hdupF : dup = false := by cases dup <;> simp at hndup ⊢
      have hvs_eq : vs2 = vs := by simpa using hv
      subst hvs_eq
      unfold ssa_sym.sym.Arena.impl.fresh at hfr
      peel_bind hfr as i1
      peel_bind hfr as i2 with hi2
      rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
      have hi2' := (Result.ok_injective hi2).symm
      subst hi2'
      try dsimp only at hfr
      split at hfr
      · simp only [Result.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨-, rfl⟩ := hfr
        have := glp.2 rfl
        dsimp only at this nov
        rw [this] at nov; cases nov
      · peel_bind hfr as id with hid
        peel_bind hfr as ns with hpush
        ok_inj hfr
        obtain ⟨rfl, rfl⟩ := hfr
        have hnp : ns.val = ar.nodes.val ++ [.Fresh i1] :=
          BeamcProofs.Ssa.push_ok _ _ _ hpush
        have hvp : vs1.val = [id] := by
          have := BeamcProofs.Ssa.push_ok _ _ _ hpush1
          simpa [alloc.vec.Vec.new] using this
        have eid : id.val = ar.nodes.val.length := by
          have e := Result.ok_injective hid
          rw [← e]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        refine ⟨⟨id, i1, ?_, ?_⟩, fun j d x hdj hxj => ?_⟩
        · have h0 : vs1.val[0]? = some id := by rw [hvp]; rfl
          exact BeamcProofs.CertCheck.AddSound.prefix_getElem? hpref h0
        · have h0 : ns.val[id.val]? = some (.Fresh i1) := by rw [hnp, eid]; simp
          exact BeamcProofs.CertCheck.AddSound.prefix_getElem? glp.1 h0
        · exact hdest nov hdupF (by rw [hvp]; rfl) (fun _ _ _ _ hj _ => by cases hj)
            j d x (by rw [hdefs_eq]; exact hdj) hxj

/-- For any entry of `paired_results` whose paired source row is `MapGetElements` with a failure edge,
its index `0` element is a `.Fresh` node and index `j + 1` is `.Val ds[j]`. -/
theorem paired_results_mapGet_flag0 {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    (nov : ar'.overflow = false)
    {e : Std.U32 × alloc.vec.Vec Std.U32} (he : e ∈ out.val)
    {ss : Std.U32} (hpair : (e.1, ss) ∈ px.pairs.val)
    (huniq : ∀ (i j : Nat) (x y : Std.U32),
      px.pairs.val[i]? = some (e.1, x) → px.pairs.val[j]? = some (e.1, y) → x = y)
    {b k : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t))) :
    (∃ flag kf, e.2.val[0]? = some flag ∧ ar'.nodes.val[flag.val]? = some (.Fresh kf)) ∧
      (∀ j d x, ds.val[j]? = some d → e.2.val[j + 1]? = some x →
        ar'.nodes.val[x.val]? = some (.Val d)) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : Grows ar ar1 ∧ (ar1.overflow = true ∨ ∀ e' ∈ out1.val, e'.1 = e.1 →
      (∃ flag kf, e'.2.val[0]? = some flag ∧ ar1.nodes.val[flag.val]? = some (.Fresh kf)) ∧
        (∀ j d x, ds.val[j]? = some d → e'.2.val[j + 1]? = some x →
          ar1.nodes.val[x.val]? = some (.Val d))) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => Grows ar s.1 ∧ (s.1.overflow = true ∨ ∀ e' ∈ s.2.1.val, e'.1 = e.1 →
        (∃ flag kf, e'.2.val[0]? = some flag ∧ s.1.nodes.val[flag.val]? = some (.Fresh kf)) ∧
          (∀ j d x, ds.val[j]? = some d → e'.2.val[j + 1]? = some x →
            s.1.nodes.val[x.val]? = some (.Val d))))
      (fun s => Grows ar s.1 ∧ (s.1.overflow = true ∨ ∀ e' ∈ s.2.1.val, e'.1 = e.1 →
        (∃ flag kf, e'.2.val[0]? = some flag ∧ s.1.nodes.val[flag.val]? = some (.Fresh kf)) ∧
          (∀ j d x, ds.val[j]? = some d → e'.2.val[j + 1]? = some x →
            s.1.nodes.val[x.val]? = some (.Val d))))
      ?_ ?_ _ _ ⟨grows_refl ar, .inr fun e' he' => by simp [alloc.vec.Vec.new] at he'⟩ hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' ⟨ga, hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss'⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have g1 : Grows a a1 := (BeamcProofs.CertCheck.PairedVal.pair_results_fresh (seen0 := []) hp (by simp)).1
          have ga1 := grows_tr ga g1
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact ⟨ga1, hou.imp (g1.2 ·) fun f e' he' hts => by
                obtain ⟨⟨fl, kf, hfl, hkf⟩, hdst⟩ := f e' he' hts
                exact ⟨⟨fl, kf, hfl, BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 hkf⟩,
                  fun j d x hdj hxj => BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 (hdst j d x hdj hxj)⟩⟩
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              refine ⟨ga1, ?_⟩
              cases h1 : a1.overflow with
              | true => exact .inl rfl
              | false =>
                refine .inr fun e' he' hts => ?_
                rcases List.mem_append.mp he' with he' | he'
                · rcases hou with ho1 | f
                  · have := g1.2 ho1; rw [h1] at this; cases this
                  · obtain ⟨⟨fl, kf, hfl, hkf⟩, hdst⟩ := f e' he' hts
                    exact ⟨⟨fl, kf, hfl, BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 hkf⟩,
                      fun j d x hdj hxj => BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 (hdst j d x hdj hxj)⟩
                · simp only [List.mem_singleton] at he'
                  subst he'
                  have hts' : ts = e.1 := hts
                  subst hts'
                  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hpair
                  have hss : ss' = ss := huniq i.val j ss' ss
                    (by rw [List.getElem?_eq_getElem hlt, ← eq]) hj
                  subst hss
                  exact pair_results_mapGet_flag0 hp ho hsb hins rfl h1
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact ⟨ga1, hou.imp (g1.2 ·) fun f e' he' hts => by
              obtain ⟨⟨fl, kf, hfl, hkf⟩, hdst⟩ := f e' he' hts
              exact ⟨⟨fl, kf, hfl, BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 hkf⟩,
                fun j d x hdj hxj => BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 (hdst j d x hdj hxj)⟩⟩
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y ⟨ga, hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          simp at step
        · ok_inj step; subst step; exact ⟨ga, hou⟩
      · ok_inj step; subst step; exact ⟨ga, hou⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    obtain ⟨h1, h2⟩ := h
    cases h1; subst h2
    exact (inv.2.resolve_left (by simp [nov])) e he rfl
  · simp at h

open BeamcProofs.CertCheck.CutWalk BeamcProofs.CertCheck.BarStepOnce in
/-- On an accepted path, a barrier whose paired source row is `MapGetElements` with a failure edge
has a `.Fresh` node at `e.2[0]` and `.Val ds[j]` at `e.2[j + 1]` in the target walk's arena `ar`. -/
theorem mapGet_shape_of_accepted {World : Type} (R0 : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val])
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    {e : Std.U32 × alloc.vec.Vec Std.U32} (he : e ∈ psT.bar_res.val) (hes : e.1 = step)
    {ss : Std.U32} {b k : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (hpair : ∀ px, X.cert.paths.val[pi.val]? = some px →
      px.pairs.val[psT.bars.val.length]? = some (step, ss))
    (ho : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b, k, false)))
    (hsb : X.f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t))) :
    (∃ flag kf, e.2.val[0]? = some flag ∧ ar.nodes.val[flag.val]? = some (.Fresh kf)) ∧
      (∀ j d x, ds.val[j]? = some d → e.2.val[j + 1]? = some x →
        ar.nodes.val[x.val]? = some (.Val d)) := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨hpc', hpx, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, hall⟩ :=
    src_walk_of_accepted hA
  have nbE : ∀ e', fo ≠ .Bad e' := fun e' he' => src_walk_nv hwalk (hbad e' he' ▸ he')
  obtain ⟨-, hpairE⟩ := hall nbE
  have ht_copy := ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
  obtain ⟨p4s, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have hbr : psT.bar_res = br := by
    simpa [startP, hps0] using BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  have no4 : ar4.overflow = false := by
    cases h0 : ar4.overflow
    · rfl
    · exfalso
      obtain ⟨-, o4s, -, -⟩ := apply_src_projs_fields hasp
      have := (walkRun_grow R0 gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)).2 (o4s h0)
      rw [fa2.2.2.1] at this; cases this
  have pre4 : ar4.nodes.val <+: ar.nodes.val :=
    p4s.trans (walkRun_grow R0 gcG (barGrows gcG) (WalkRun.iter hw hi) (.inr fun _ h => by cases h)).1
  -- bars in `psS0.bars` have strictly increasing `step`
  obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ := tgt_rest R0 ht_copy hy hs
  obtain ⟨nET, wET⟩ := BeamcProofs.CertCheck.CutWalk.walkRun_append_mstep runT hw
  obtain ⟨_, _, crun⟩ := ct
  have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]
    exact bars_pairwise_lt sf wET rfl cr0 (by simp [startP, hps0])
  -- `PairedKey` at `psE` gives `uniq` on `e.1` across `px.pairs`
  obtain ⟨s0, np0, nb0⟩ := srcStart_zero hs
  have hpk_uniq : ∀ (i1 i2 : Nat) (x1 x2 : Std.U32),
      X.cert.paths.val[pi.val].pairs.val[i1]? = some (e.1, x1) →
      X.cert.paths.val[pi.val].pairs.val[i2]? = some (e.1, x2) → x1 = x2 := by
    intro i1 i2 x1 x2 hq1 hq2
    by_cases hne : X.cert.cut.paths.val[pi.val].f_blocks.val = []
    · have heps := src_walk_empty_ps hwalk hne
      have hi1 := (List.getElem?_eq_some_iff.mp hq1).1
      have hpE : (X.cert.paths.val[pi.val]).pairs.val.length = psE.next_pair.val := by
        simpa [alloc.vec.Vec.len] using congrArg UScalar.val hpairE.symm
      rw [hpE, heps, np0] at hi1; omega
    obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nbE hne
    have pkE : PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psE := by
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; exact Cnt.zero
      have pk0 : PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psS0 :=
        ⟨by omega, fun idx' hidx' => by omega⟩
      cases hg : gE with
      | true => exact (walk_pairedKey chE nbE c0 pk0 .refl hg).2
      | false =>
        subst hg
        have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
            (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
        rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
        · exact absurd hrefl.symm hne_end
        · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
          obtain ⟨cPrev, pkPrev⟩ := walk_pairedKey chPrev nbE c0 pk0 (.single stepLast) gu
          exact edge_pairedKey stepLast nbE cPrev pkPrev
    have hi1 : i1 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp hq1).1
    have hi2 : i2 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp hq2).1
    obtain ⟨q1, b1, hb1q, hb1, hqb1, -⟩ := pkE.2 i1 hi1
    obtain ⟨q2, b2, hb2q, hb2, hqb2, -⟩ := pkE.2 i2 hi2
    have hbars_eq : psE.bars = psS0.bars := congrArg (·.1) (walk_cursors chE nbE).log
    rw [hbars_eq] at hb1 hb2
    have eq1 : q1 = (e.1, x1) := Option.some.inj (hb1q.symm.trans hq1)
    have eq2 : q2 = (e.1, x2) := Option.some.inj (hb2q.symm.trans hq2)
    subst eq1; subst eq2
    have hij : i1 = i2 := by
      have hpw := List.pairwise_iff_getElem.mp hpwS
      obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hb1
      obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp hb2
      dsimp only at hqb1 hqb2
      rcases Nat.lt_trichotomy i1 i2 with lt | eq | gt
      · have := hpw i1 i2 l1 l2 lt; simp only [e1, e2] at this; rw [← hqb1, ← hqb2] at this; exact absurd this (Nat.lt_irrefl _)
      · exact eq
      · have := hpw i2 i1 l2 l1 gt; simp only [e1, e2] at this; rw [← hqb1, ← hqb2] at this; exact absurd this (Nat.lt_irrefl _)
    subst hij
    exact congrArg Prod.snd (Option.some.inj (hq1.symm.trans hq2))
  have hpair_mem : (e.1, ss) ∈ X.cert.paths.val[pi.val].pairs.val := by
    rw [hes]
    exact List.mem_of_getElem? (hpair _ (List.getElem?_eq_getElem hpx))
  obtain ⟨⟨fl, kf, hfl, hkf⟩, hdst⟩ :=
    paired_results_mapGet_flag0 hpr no4 (by rw [← hbr]; exact he) hpair_mem hpk_uniq ho hsb hins
  exact ⟨⟨fl, kf, hfl, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre4 hkf⟩,
    fun j d x hdj hxj => BeamcProofs.CertCheck.AddSound.prefix_getElem? pre4 (hdst j d x hdj hxj)⟩

end BeamcProofs.CertCheck.NoFresh
