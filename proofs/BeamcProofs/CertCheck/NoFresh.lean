import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.SrcSteps
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.CertCheck.RaisedEntry
import BeamcProofs.CertCheck.CallVals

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
          (t : Std.U32),
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)) := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; exact ⟨grows_refl ar, fun _ hv => by simp at hv⟩
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb with hsb
    peel_bind h as row with hrow
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact ⟨grows_refl ar, fun _ hv => by simp at hv⟩
    · peel_bind h as o1
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; subst h; exact ⟨grows_refl ar, fun _ hv => by simp at hv⟩
      · rw [ite_eq_iff] at h
        rcases h with ⟨hl, h⟩ | ⟨hl, h⟩
        · ok_inj h; subst h
          exact ⟨grows_refl ar, fun vs' hv => .inl (.inr fun t ht => by
            simp at hv; subst hv; simp [alloc.vec.Vec.new] at ht)⟩
        · have hlF : left = false := by
            cases left with
            | true => exact absurd rfl hl
            | false => rfl
          subst hlF
          peel_bind h as o1'
          rw [ite_eq_iff] at h
          rcases h with ⟨-, h⟩ | ⟨-, h⟩
          · ok_inj h; subst h; exact ⟨grows_refl ar, fun _ hv => by simp at hv⟩
          rw [if_neg (by decide : ¬ (false = true))] at h
          peel_bind h as defs
          peel_bind h as b2 with hb2
          peel_bind h as ⟨ar0, vs0⟩ with hf
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hf
            ok_inj hf
            obtain ⟨rfl, rfl⟩ := hf
            peel_bind h as ⟨ar1, seen1, vs1, dup⟩ with hlp
            obtain ⟨g, hv⟩ := pair_results_loop_allVal hlp (.inr fun t ht => by simp [alloc.vec.Vec.new] at ht)
            change (ite _ _ _) = _ at h
            rw [ite_eq_iff] at h
            rcases h with ⟨-, h⟩ | ⟨-, h⟩
            · ok_inj h; subst h; exact ⟨g, fun _ hv => by simp at hv⟩
            · ok_inj h; subst h
              exact ⟨g, fun vs' hv' => .inl (by simp at hv'; subst hv'; exact hv)⟩
          | true =>
            have hmap : ∃ ds pa t, row = .Prim ds .MapGetElements pa (some t) := by
              cases row with
              | Prim ds po pa o2 =>
                cases po <;> (try cases (Result.ok_injective hb2))
                cases o2 with
                | none => cases (Result.ok_injective hb2)
                | some t => exact ⟨ds, pa, t, rfl⟩
              | _ => cases (Result.ok_injective hb2)
            obtain ⟨ds, pa, t, rfl⟩ := hmap
            obtain ⟨blt, hsb'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            obtain ⟨klt, hrow'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
            simp only [↓reduceIte] at hf
            have g0 : Grows ar ar0 := by
              peel_bind hf as ⟨i, ar2⟩ with hfr
              peel_bind hf as vs1
              ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
              obtain ⟨pre', ovf', -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hfr
              exact ⟨pre', ovf'⟩
            peel_bind h as ⟨ar1, seen1, vs1, dup⟩ with hlp
            have g1 : Grows ar0 ar1 :=
              (BeamcProofs.CertCheck.PairedVal.pair_results_loop_fresh
                (seen0 := []) (n0 := ar0.nodes.val.length) hlp (by simp) (by
                  intro t ht
                  peel_bind hf as ⟨i, ar2⟩ with hfr
                  peel_bind hf as vs1 with hpush1
                  ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
                  have hvp : vs1.val = [i] := by
                    rw [BeamcProofs.Ssa.push_ok _ _ _ hpush1]; simp [alloc.vec.Vec.new]
                  rw [hvp, List.mem_singleton] at ht; subst ht
                  cases hov : ar0.overflow with
                  | true => exact .inl hov
                  | false =>
                    obtain ⟨hid, hnd⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hfr hov
                    exact .inr (.inr ⟨_, by rw [hid, hnd]; simp, by rw [hid]; simp⟩))).1
            have g := grows_tr g0 g1
            change (ite _ _ _) = _ at h
            rw [ite_eq_iff] at h
            rcases h with ⟨-, h⟩ | ⟨-, h⟩
            · ok_inj h; subst h; exact ⟨g, fun _ hv => by simp at hv⟩
            · ok_inj h; subst h
              exact ⟨g, fun _ _ => .inr ⟨b, k, sb, ds, pa, t, ho,
                by rw [List.getElem?_eq_getElem blt, ← hsb'],
                by rw [List.getElem?_eq_getElem klt, ← hrow']⟩⟩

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
        (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : Std.U32),
        px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : Grows ar ar1 ∧ ∀ e ∈ out1.val,
      AllVal ar1 e.2.val ∨
      ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : Std.U32),
        px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => Grows ar s.1 ∧ ∀ e ∈ s.2.1.val,
        AllVal s.1 e.2.val ∨
        ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
          (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : Std.U32),
          px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
      (fun s => Grows ar s.1 ∧ ∀ e ∈ s.2.1.val,
        AllVal s.1 e.2.val ∨
        ∃ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
          (ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : Std.U32),
          px.pairs.val[i]? = some (ts, ss) ∧ e.1 = ts ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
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
                rcases hv1 vs rfl with hv | ⟨b, k, sb, ds, pa, t, hsr, hsb, hrow⟩
                · exact .inl hv
                · exact .inr ⟨i.val, ts, ss, b, k, sb, ds, pa, t,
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

/-- **A `MapGetElements` row's barrier key** has `op = B_PRIM` and `imm[0]? = some 11#u64`. -/
theorem mapGetElements_key {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some t)) = ok (some key)) :
    key.1 = certcheck_mach.path_check.B_PRIM ∧ key.2.1.val[0]? = some 11#u64 := by
  unfold certcheck_mach.path_check.barrier_key at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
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
            simp only [Result.ok.injEq, Prod.mk.injEq] at hser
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
  · exact absurd (Result.ok_injective h) (by simp)

/-- **The pairs consumed so far match `MapGetElements` rows only to `B_PRIM` / `11` barriers.** -/
def PairedKey (f : BeamcCore.Opt.ssa.SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (px : BeamcCore.Opt.certfmt.PathExt) (p : certcheck_mach.path_check.P) : Prop :=
  p.next_bar.val = p.next_pair.val ∧ ∀ i < p.next_pair.val, ∃ q bar,
    px.pairs.val[i]? = some q ∧ p.bars.val[i]? = some bar ∧ q.1 = bar.step ∧
    (∀ b k sb ds pa t, certcheck_mach.path_check.src_row_at f pc q.2 = ok (some (b, k, false)) →
      f.blocks.val[b.val]? = some sb → sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)) →
      bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64)

theorem PairedKey.keep {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {p q : certcheck_mach.path_check.P} (h : PairedKey f pc px p)
    (hb : q.bars = p.bars) (h1 : q.next_pair = p.next_pair) (h2 : q.next_bar = p.next_bar) :
    PairedKey f pc px q := by
  unfold PairedKey at h ⊢
  rw [hb, h1, h2]
  exact h

/-- Helper: when `pair_barrier` succeeds on a `MapGetElements` row at `b, k`, the paired barrier has
`op = B_PRIM` and `imm[0]? = some 11#u64`. -/
private theorem pair_barrier_check_map {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P}
    {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    {b k : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hb : f.blocks.val[b.val]? = some sb) (hins : sb.instrs.val[k.val]? = some ins)
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hpb : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1))
    (hrow_at : ∀ b' k' sb' ds pa t, certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds .MapGetElements pa (some t)) →
      b'.val = b.val ∧ k'.val = k.val)
    (hbars : ps1.bars = ps.bars)
    (hnp : ps1.next_pair.val = ps.next_pair.val + 1)
    (hnb : ps1.next_bar.val = ps.next_bar.val + 1)
    (hp : PairedKey f pc px ps) : PairedKey f pc px ps1 := by
  obtain ⟨bar, hb1, hq, _⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_pairs hpb
  obtain ⟨bar', hb1', hop', himm'⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
  have ebar : bar' = bar := Option.some.inj (hb1'.symm.trans hb1)
  rw [ebar] at hop' himm'
  have e0 := hp.1
  refine ⟨by omega, fun i hi => ?_⟩
  rw [hbars]
  by_cases hin : i = ps.next_pair.val
  · subst hin
    refine ⟨_, bar, hq, by rw [← e0]; exact hb1, rfl, fun b' k' sb' ds pa t hsr hsb' hins' => ?_⟩
    obtain ⟨eb, ek⟩ := hrow_at b' k' sb' ds pa t hsr hsb' hins'
    rw [eb, hb] at hsb'
    obtain rfl := Option.some.inj hsb'
    rw [ek, hins] at hins'
    obtain rfl := Option.some.inj hins'
    obtain ⟨hkop, hkimm⟩ := mapGetElements_key hkey
    exact ⟨hop'.trans hkop, by rw [himm']; exact hkimm⟩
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
  obtain ⟨blk, ins, uses, argsv, ara, hbk, hins, -, -, -, -, -, s3, arb, -, -, hbn⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier h (fun e => by rw [e] at c1; omega)
  have eblk : blk = sb := Option.some.inj (by rw [hb] at hbk; exact hbk.symm.trans h2)
  subst eblk
  obtain ⟨key, psp, arp, rr, w1p, hkey, hpb⟩ : ∃ key psp arp rr w1p,
      certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
      certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some rr, arp, psp, w1p) := by
    rcases hbn with ⟨-, key, psp, arp, rr, w1p, _, _, hkey, hpb, -⟩ |
      ⟨-, -, key, psp, arp, rr, w1p, _, _, _, hkey, hpb, -⟩
    · exact ⟨key, psp, arp, rr, w1p, hkey, hpb⟩
    · exact ⟨key, psp, arp, rr, w1p, hkey, hpb⟩
  have hrow_at : ∀ b' k' sb' ds pa t, certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds .MapGetElements pa (some t)) →
      b'.val = b.val ∧ k'.val = k.val := by
    intro b' k' sb' ds pa t hsr _ _
    obtain ⟨b'', k'', l'', e, eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.src_row_at_row cS h1 h2 h3 h4 hss hk runs hsr
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨eb.trans hb.symm, ek⟩
  obtain ⟨bar, hb1, hq, _⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_pairs hpb
  obtain ⟨bar', hb1', hop', himm'⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
  have ebar : bar' = bar := Option.some.inj (hb1'.symm.trans hb1)
  rw [ebar] at hop' himm'
  have eb : ps'.bars = ps.bars := congrArg (·.1.1.1) hh
  have e0 := hp.1
  refine ⟨by omega, fun idx hidx => ?_⟩
  rw [eb]
  by_cases hin : idx = ps.next_pair.val
  · subst hin
    refine ⟨_, bar, hq, by rw [← e0]; exact hb1, rfl, fun b' k' sb' ds pa t hsr hsb' hins' => ?_⟩
    obtain ⟨eb', ek'⟩ := hrow_at b' k' sb' ds pa t hsr hsb' hins'
    rw [eb', hb] at hsb'
    rw [h2] at hsb'
    obtain rfl := Option.some.inj hsb'
    rw [ek', hins] at hins'
    obtain rfl := Option.some.inj hins'
    obtain ⟨hkop, hkimm⟩ := mapGetElements_key hkey
    exact ⟨hop'.trans hkop, by rw [himm']; exact hkimm⟩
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
  obtain ⟨blk, ins, uses, argsv, ara, hbk, hins, -, -, -, -, -, s3, arb, -, -, tk, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  have eblk : blk = sb := Option.some.inj (by rw [hb] at hbk; exact hbk.symm.trans h2)
  subst eblk
  have hrow_at : ∀ b' k' sb' ds pa t', certcheck_mach.path_check.src_row_at f pc ps.step = ok (some (b', k', false)) →
      f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some (.Prim ds .MapGetElements pa (some t')) →
      b'.val = b.val ∧ k'.val = k.val := by
    intro b' k' sb' ds pa t' hsr _ _
    obtain ⟨b'', k'', l'', e, eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.src_row_at_row cS h1 h2 h3 h4 hss hk runs hsr
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨eb.trans hb.symm, ek⟩
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    exact hp.keep rfl rfl rfl
  · obtain ⟨-, -, -, key, r, ar3, ps1, w1, ps2, hkey, hpb, -, -, -, hex, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    exact (pair_barrier_check_map (by rwa [hb]) hins hkey hpb hrow_at
      (congrArg (·.1.1.1) hh) c1 c2 hp).keep rfl rfl rfl
  · obtain ⟨-, -, -, key, r, ar3, ps1, w1, ps2, hkey, hpb, -, ⟨flag, -, hpd⟩, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpd
    exact (pair_barrier_check_map (by rwa [hb]) hins hkey hpb hrow_at
      (congrArg (·.1.1.1) hh) c1 c2 hp).keep rfl rfl rfl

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

end BeamcProofs.CertCheck.NoFresh
