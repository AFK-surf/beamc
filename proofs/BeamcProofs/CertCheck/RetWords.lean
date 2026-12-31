import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.SegEnds
import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.SubstBound

/-!
# The words of a segment's end are the machine's (CUT-P-ENDS; LV)

The producer ends a segment at a `Ret` with the words of the return locations (`ret_words`) and at a `TailJmpFunc` with
those of the callee's argument locations (`arg_words`). `retWords_runs` / `argWords_runs` read off which location each
word is; `resolveEnd_return` / `resolveEnd_tail` that the walk resolves them one by one, none `NONE`; so in a coherent
state each resolved node of a register location holds the register's word (`locs_reg`), and it is a node of the arena
the walk resolved it in (`resolveAll_lt`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RetWords

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.AddSound (Grows grows_refl)
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.CertCheck.SegprodSound (WFC PinInv reg_writes)
open BeamcProofs.CertCheck.SubstBound (GoodB goodB_mono rebuild_goodB low_of_inArena inArena_sstep)
open BeamcProofs.CertCheck.SubstState (SStep sstep_refl sstep_trans substS)
open BeamcProofs.CertCheck.Walk (InArena)

/-- **Word `j` of a list of locations**: the producer's node of register `rs[j]`, or past them of a context x register;
`arF` is the arena the list was made in. -/
def LocRun (p : mach_verify.segprod.Prod) (rs : List Std.U8) (sp : Std.I64) (arF : Arena) (j : Nat) (x : Std.U32) :
    Prop :=
  (∃ (hr : j < rs.length) (a b : Arena), mach_verify.segprod.reg p a rs[j] sp = ok (x, b) ∧ Grows b arF) ∨
    rs.length ≤ j ∧ ∃ (i : Std.Usize) (a b : Arena), i.val = j - rs.length ∧
      mach_verify.segprod.xreg_word a i = ok (x, b) ∧ Grows b arF

theorem LocRun.mono {p : mach_verify.segprod.Prod} {rs : List Std.U8} {sp : Std.I64} {a b : Arena} {j : Nat}
    {x : Std.U32} (h : LocRun p rs sp a j x) (g : Grows a b) : LocRun p rs sp b j x := by
  rcases h with ⟨hr, a1, b1, h, g1⟩ | ⟨hr, i, a1, b1, hi, h, g1⟩
  · exact .inl ⟨hr, a1, b1, h, grows_trans g1 g⟩
  · exact .inr ⟨hr, i, a1, b1, hi, h, grows_trans g1 g⟩

set_option hygiene false in
/-- The two loops' proof: word by word, the arena grows and each word is its location's node. -/
local macro "loc_loop " body:ident rs:term:max : tactic =>
  `(tactic| (
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.1.val.length = x.2.2.val ∧ x.2.2.val ≤ n.val ∧
        ∀ j (hj : j < x.2.1.val.length), LocRun p ($rs).val sp x.1 j x.2.1.val[j])
      (fun y => y.2.val.length = n.val ∧ ∀ j (hj : j < y.2.val.length), LocRun p ($rs).val sp y.1 j y.2.val[j])
      ?_ ?_ _ _ ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hloop
    · rintro ⟨a, out, i⟩ ⟨a', out', i'⟩ ⟨l1, l2, g⟩ step
      unfold $body at step
      dsimp only at step l1 l2 g ⊢
      simp only [lift, bind_ok] at step
      split at step
      · rename_i hlt
        have hlt' : i.val < n.val := by
          have h1 : i.val < (UScalar.cast .Usize n).val := hlt
          rwa [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h1
        obtain ⟨⟨a1, out1⟩, hif, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k, hk, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have hk' : k.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hk] at this; simp at this; omega
        have key : ∃ x, out1.val = out.val ++ [x] ∧ Grows a a1 ∧ LocRun p ($rs).val sp a1 i.val x := by
          split at hif
          · rename_i hlr
            obtain ⟨r, hr, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨hrl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hr
            obtain ⟨⟨x, a2⟩, hx, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨o, ho, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
            exact ⟨x, BeamcProofs.CertCheck.SubstMemo.vec_push_ok ho, (reg_writes hx).1,
              .inl ⟨hrl, a, a2, hx, grows_refl _⟩⟩
          · rename_i hlr
            obtain ⟨k2, hk2, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨⟨x, a2⟩, hx, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨o, ho, hif⟩ := (bind_eq_ok _ _ _).mp hif
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
            have hge : List.length ($rs).val ≤ i.val := by
              have : ¬ (i.val < List.length ($rs).val) := hlr
              omega
            have hk2' : k2.val = i.val - List.length ($rs).val := by
              have h2 := UScalar.sub_equiv i (alloc.vec.Vec.len $rs)
              rw [hk2] at h2
              have h3 : i.val = k2.val + List.length ($rs).val := by simpa using h2.2.1
              omega
            exact ⟨x, BeamcProofs.CertCheck.SubstMemo.vec_push_ok ho,
              BeamcProofs.CertCheck.SegprodTrace.xreg_word_grows hx,
              .inr ⟨hge, k2, a, a2, hk2', hx, grows_refl _⟩⟩
        obtain ⟨x, ho, ga, lr⟩ := key
        refine ⟨by rw [ho]; simp; omega, by omega, fun j hj => ?_⟩
        simp only [ho] at hj ⊢
        by_cases hjl : j < out.val.length
        · rw [List.getElem_append_left hjl]
          exact (g j hjl).mono ga
        · have hji : j = i.val := by simp at hj; omega
          subst hji
          rw [List.getElem_append_right (by omega)]
          simpa using lr
      · exact absurd (Result.ok_injective step) (by simp)
    · rintro ⟨a, out, i⟩ ⟨a', out'⟩ ⟨l1, l2, g⟩ step
      unfold $body at step
      dsimp only at step l1 l2 g ⊢
      simp only [lift, bind_ok] at step
      split at step
      · obtain ⟨⟨a1, out1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k, -, step⟩ := (bind_eq_ok _ _ _).mp step
        exact absurd (Result.ok_injective step) (by simp)
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hge' : ¬ i.val < n.val := by
          have h1 : ¬ i.val < (UScalar.cast .Usize n).val := hge
          rwa [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h1
        exact ⟨by omega, g⟩))

/-- **`ret_words`**: one word per return value, each its location's. -/
theorem retWords_runs {p : mach_verify.segprod.Prod} {ar ar' : Arena} {n : Std.U32} {sp : Std.I64}
    {vals : alloc.vec.Vec Std.U32} (h : mach_verify.segprod.ret_words p ar n sp = ok (.Ok vals, ar')) :
    vals.val.length = n.val ∧ ∀ j (hj : j < vals.val.length), LocRun p p.ri.rets.val sp ar' j vals.val[j] := by
  unfold mach_verify.segprod.ret_words at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  obtain ⟨⟨a1, out⟩, hloop, he⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective he
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold mach_verify.segprod.ret_words_loop at hloop
  loc_loop mach_verify.segprod.ret_words_loop.body p.ri.rets

/-- **`arg_words`**: one word per argument, each its location's. -/
theorem argWords_runs {p : mach_verify.segprod.Prod} {ar ar' : Arena} {n : Std.U32} {sp : Std.I64}
    {vals : alloc.vec.Vec Std.U32} (h : mach_verify.segprod.arg_words p ar n sp = ok (.Ok vals, ar')) :
    vals.val.length = n.val ∧ ∀ j (hj : j < vals.val.length), LocRun p p.ri.args.val sp ar' j vals.val[j] := by
  unfold mach_verify.segprod.arg_words at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  obtain ⟨⟨a1, out⟩, hloop, he⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective he
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold mach_verify.segprod.arg_words_loop at hloop
  loc_loop mach_verify.segprod.arg_words_loop.body p.ri.args

/-! ## The walk's resolution -/

/-- **A resolved `Return`**: its words resolved one by one, none `NONE`. -/
theorem resolveEnd_return {ar ar' : Arena} {st st' : certcheck_mach.MState} {xs : alloc.vec.Vec Std.U32}
    {r : opt_verify.seg.SegEnd} (h : certcheck_mach.resolve_end ar st (.Return xs) = ok (some r, ar', st')) :
    ∃ vals, r = .Return vals ∧
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (vals, ar', st') ∧
      ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.resolve_end at h
  dsimp only at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i hbf
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain rfl : b = false := by simpa using hbf
  refine ⟨a, rfl, hr, fun j hj => ?_⟩
  have ev : ∀ v : alloc.vec.Vec Std.U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hn := SameArgs.anyNone_false hb j (by rw [ev]; exact hj)
  simpa only [ev] using hn

/-- **A resolved direct `TailCall`**: the same callee, its arguments resolved one by one, none `NONE`. -/
theorem resolveEnd_tail {ar ar' : Arena} {st st' : certcheck_mach.MState} {f : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {xs : alloc.vec.Vec Std.U32} {r : opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st (.TailCall (.Direct f) imm xs) = ok (some r, ar', st')) :
    ∃ imm' args, r = .TailCall (.Direct f) imm' args ∧
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st') ∧
      ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.resolve_end at h
  dsimp only at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, st2, c⟩, hcl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c1, hc1, hcl⟩ := (bind_eq_ok _ _ _).mp hcl
  simp only [opt_verify.seg.Callee.Insts.CoreCloneClone.clone, lift, bind_ok,
    core.clone.impls.CloneU32.clone] at hc1
  obtain rfl := Result.ok_injective hc1
  have e0 := Result.ok_injective hcl
  simp only [Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl, rfl⟩ := e0
  obtain ⟨cb, hcb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : false = cb := Result.ok_injective hcb
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i hbf
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain rfl : b = false := by simpa using hbf
  refine ⟨v, a, rfl, hr, fun j hj => ?_⟩
  have ev : ∀ v : alloc.vec.Vec Std.U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hn := SameArgs.anyNone_false hb j (by rw [ev]; exact hj)
  simpa only [ev] using hn

/-! ## At a coherent state -/

/-- **Each word `resolve_all` answers is a node** of its arena (`SubstBound.subst_lt`'s argument, over the list). -/
theorem resolveAll_lt (R : Reads) {ar ar' : Arena} {st st' : certcheck_mach.MState} {xs : Slice Std.U32}
    {out : alloc.vec.Vec Std.U32} (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st'))
    (ia : InArena (ar, st)) (no : ar'.overflow = false) (wf : WFC ar') :
    ∀ j (hj : j < out.val.length), out.val[j] ≠ ssa_sym.sym.NONE → out.val[j].val < ar'.nodes.val.length := by
  have key : SStep (ar, st) (ar', st') ∧ ∀ j (hj : j < out.val.length), out.val[j] ≠ ssa_sym.sym.NONE →
      ∃ x, GoodB ar' st' x out.val[j] := by
    unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (x : Arena × certcheck_mach.MState × alloc.vec.Vec Std.U32 × Std.Usize) =>
        certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => SStep (ar, st) (x.1, x.2.1) ∧ ∀ j (hj : j < x.2.2.1.val.length),
        x.2.2.1.val[j] ≠ ssa_sym.sym.NONE → ∃ n, GoodB x.1 x.2.1 n x.2.2.1.val[j])
      (fun y => SStep (ar, st) (y.2.1, y.2.2) ∧ ∀ j (hj : j < y.1.val.length),
        y.1.val[j] ≠ ssa_sym.sym.NONE → ∃ n, GoodB y.2.1 y.2.2 n y.1.val[j]) ?_ ?_ _ _
      ⟨sstep_refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
    · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ ⟨s0, g⟩ step
      unfold certcheck_mach.resolve_all_loop.body at step
      dsimp only at step s0 g ⊢
      split at step
      · obtain ⟨y, hy, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        have ho' := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ho
        have s1 := (substS R hs).1
        refine ⟨sstep_trans _ _ _ s0 s1, fun j hj hne => ?_⟩
        simp only [ho'] at hj hne ⊢
        by_cases hjl : j < out1.val.length
        · rw [List.getElem_append_left hjl] at hne ⊢
          obtain ⟨n, gn⟩ := g j hjl hne
          exact ⟨n, goodB_mono _ _ _ _ _ _ s1.1 gn⟩
        · have hji : j = out1.val.length := by simp at hj; omega
          subst hji
          rw [List.getElem_append_right (Nat.le_refl _)] at hne ⊢
          simp only [Nat.sub_self, List.getElem_singleton] at hne ⊢
          exact ⟨_, (BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans goodB_mono
            (rebuild_goodB R) hs).2 hne⟩
      · exact absurd (Result.ok_injective step) (by simp)
    · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ ⟨s0, g⟩ step
      unfold certcheck_mach.resolve_all_loop.body at step
      dsimp only at step s0 g ⊢
      split at step
      · obtain ⟨y, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r, ar3, st3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j, -, step⟩ := (bind_eq_ok _ _ _).mp step
        exact absurd (Result.ok_injective step) (by simp)
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨s0, g⟩
  intro j hj hne
  obtain ⟨x, g⟩ := key.2 j hj hne
  exact g ar' st' (step_refl _) no wf (low_of_inArena (inArena_sstep key.1 no ia))

/-- **A resolved word of a register location holds the register's word**, in any state `(T, stT)` the walk goes on to
(the src walk's start). -/
theorem locs_reg {p : mach_verify.segprod.Prod} {rs : List Std.U8} {sp : Std.I64} {arP : Arena}
    {xs vals : alloc.vec.Vec Std.U32} (runs : ∀ j (hj : j < xs.val.length), LocRun p rs sp arP j xs.val[j])
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' T : Arena} {st st' stT : certcheck_mach.MState}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (vals, ar', st'))
    (ne : ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE)
    (later : BeamcProofs.CertCheck.Coh.Step (ar', st') (T, stT)) (wf : WFC T)
    (pre : arP.nodes.val <+: T.nodes.val) (no : arP.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {m : BeamcProofs.Sim.MState}
    (hc : Coh Zn (Reads.ofState m) T stT E ρ φ) (pin : PinInv p E m sp) :
    vals.val.length = xs.val.length ∧ ∀ j (hj : j < vals.val.length) (hr : j < rs.length),
      ρ vals.val[j].val = m.regs rs[j].val := by
  have ev : ∀ v : alloc.vec.Vec Std.U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  obtain ⟨hl, hg⟩ := SameArgs.resolveAll_good (Reads.ofState m) h
  rw [ev] at hl
  refine ⟨hl, fun j hj hr => ?_⟩
  have hx : j < xs.val.length := hl ▸ hj
  rcases runs j hx with ⟨_, a, b, hreg, g⟩ | ⟨hge, -⟩
  swap
  · omega
  have wr := (reg_writes hreg).2 T wf (g.1.trans pre) (ovf_of_grows g no) sm E ρ m hc.pv pin
  have gd := good_mono (Reads.ofState m) _ _ _ _ _ _ later (hg j hj (by rw [ev]; exact hx) (ne j hj))
  simp only [ev] at gd
  rw [BeamcProofs.CertCheck.Rebuild.good_word gd wr.tree wr.not_flags hc]
  exact wr.eval hc.pv

end BeamcProofs.CertCheck.RetWords
