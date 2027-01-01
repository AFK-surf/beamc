import BeamcProofs.CertCheck.SegprodGoto
import BeamcProofs.RouteB.E2.Control

/-!
# The producer's resolver record along the walk (MACRO-FACTS, P2)

`one_op` reads two fields that `Rest` does not fix: `last_callind` (the T11 fold of a call's
exception check after a `CallInd`, `call_exc_value`) and `resolver_pos` (`call_ind`). Both are
determined by the function's ops and the walk's position:

* `CallIndAt mf pos p`: where the op before `pos` (or, before a `CmpRI`, the one before that) is a
  `CallInd`, `last_callind` is that op's position. It holds of every state at a `Label`, at op 0,
  past the end and after a `Jcc` (`Free`), and a call keeps it to the walk's next position
  (`Call.ci_succ`, `Call.ci_goto`).
* `ResolverAt mf p`: `resolver_pos` is `NOPOS` or the position of a resolver's call (`ResCall`). Every call keeps it
  (`Call.res`).

`SegprodLinkWalk` carries both to every call of a segment's table and to every absorbed call
(`CallOk`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)

/-! ## `Kr`: what a producer call does to the resolver record -/

/-- **A producer call at `pos` keeps `last_callind`**, and `resolver_pos` too unless `T` (the op is
a resolver's call), when it may become `pos`. -/
structure Kr (T : Prop) (pos : Usize) (p p' : mach_verify.segprod.Prod) : Prop where
  ci : p'.last_callind = p.last_callind
  rp : p'.resolver_pos = p.resolver_pos ∨ (T ∧ p'.resolver_pos = pos)

theorem Kr.refl {T : Prop} {pos : Usize} (p : mach_verify.segprod.Prod) : Kr T pos p p :=
  ⟨rfl, .inl rfl⟩

theorem Kr.trans {T : Prop} {pos : Usize} {p1 p2 p3 : mach_verify.segprod.Prod}
    (h1 : Kr T pos p1 p2) (h2 : Kr T pos p2 p3) : Kr T pos p1 p3 :=
  ⟨h2.ci.trans h1.ci, h2.rp.elim (fun e => h1.rp.imp e.trans (fun h => ⟨h.1, e.trans h.2⟩)) .inr⟩

theorem Kr.imp {T T' : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod} (h : Kr T pos p p')
    (f : T → T') : Kr T' pos p p' :=
  ⟨h.ci, h.rp.imp_right fun x => ⟨f x.1, x.2⟩⟩

/-- A call that is not the resolver's keeps `resolver_pos`. -/
theorem Kr.res {pos : Usize} {p p' : mach_verify.segprod.Prod} (h : Kr False pos p p') :
    p'.resolver_pos = p.resolver_pos := h.rp.resolve_right fun x => x.1

theorem Kr.resolved {T : Prop} {pos : Usize} (p : mach_verify.segprod.Prod)
    (x : Option (U32 × U32 × U32)) : Kr T pos p { p with resolved := x } := ⟨rfl, .inl rfl⟩

theorem Kr.resolvedPos {T : Prop} {pos : Usize} (p : mach_verify.segprod.Prod)
    (x : Option (U32 × U32 × U32)) (h : T) :
    Kr T pos p { p with resolved := x, resolver_pos := pos } := ⟨rfl, .inr ⟨h, rfl⟩⟩

theorem push_step_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) : Kr T pos p p' := by
  unfold mach_verify.segprod.push_step at h
  dsimp only at h
  split at h
  · cases (ok_pair h).2
    exact Kr.refl _
  · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases (ok_pair h).2
    exact ⟨rfl, .inl rfl⟩

theorem link_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) : Kr T pos p p' := by
  unfold mach_verify.segprod.link at h
  obtain ⟨f1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ss, back⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases (ok_pair h).1
    exact ⟨rfl, .inl rfl⟩
  · cases (ok_pair h).1
    exact Kr.refl _

theorem set_arm_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod} {b : U32}
    {thenArm : Bool} {tgt : U32}
    (h : mach_verify.segprod.set_arm p b thenArm tgt = ok p') : Kr T pos p p' := by
  unfold mach_verify.segprod.set_arm at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ss, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨k, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  clear h h1 h2
  rcases k with _ | _ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨cond, th, el⟩ | _ | _
  case Branch =>
    simp only at h3
    obtain ⟨⟨i1, i2⟩, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
    obtain ⟨i3, -, h5⟩ := (bind_eq_ok _ _ _).mp h4
    obtain ⟨⟨ss1, back⟩, -, h6⟩ := (bind_eq_ok _ _ _).mp h5
    have e := Result.ok_injective h6
    subst e
    exact ⟨rfl, .inl rfl⟩
  all_goals
    simp only at h3
    have e := Result.ok_injective h3
    subst e
    exact Kr.refl _

theorem push_end_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod}
    {e : opt_verify.seg.SegEnd} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : Kr T pos p p' := by
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r1, p1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (push_step_kr hp).trans ?_
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue v =>
    dsimp only at h
    obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases (ok_pair h).2
    exact ⟨rfl, .inl rfl⟩
  | Break v =>
    dsimp only at h
    obtain ⟨r2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases (ok_pair h).2
    exact Kr.refl _

theorem push_edge_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : Kr T pos p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact Kr.refl _
  · exact push_end_kr h1

theorem push_rt_clobbers_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod}
    {first prev first' prev' : U32} {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) :
    Kr T pos p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (push_step_kr hp1).trans ?_
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue v =>
    dsimp only at h
    obtain ⟨⟨p2, f2⟩, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [← ok_snd h]
    exact link_kr hp2
  | Break v =>
    dsimp only at h
    obtain ⟨r2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [← ok_snd h]
    exact Kr.refl _

theorem rt_row_call_kr {T : Prop} {pos0 : Usize} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : Kr T pos0 p x.2.1 := by
  rw [rt_row_call_p hx]; exact Kr.refl _

theorem packed_export_call_kr {T : Prop} {pos0 : Usize} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA} {pos : Usize} {s : I64}
    {atoms : Slice String} {m f n : U32}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok x) : Kr T pos0 p x.2.1 := by
  rw [(packed_export_call_res hx).1]; exact Kr.refl _

theorem excb_kr {T : Prop} {pos : Usize} {p p' : mach_verify.segprod.Prod} {exc : Bool} {val : U32}
    (h : (if exc = true then do
        let v ← alloc.vec.Vec.push p.exc_branches val
        ok { p with exc_branches := v }
      else ok p) = ok p') : Kr T pos p p' := by
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨v, -, h⟩ := h
    cases Result.ok_injective h
    exact ⟨rfl, .inl rfl⟩
  · cases Result.ok_injective h
    exact Kr.refl _

/-! ### `kr_auto`: `ext_auto` for `Kr` -/

set_option hygiene false in
/-- Advance the goal `Kr T pos q p'` past a producer call `hx` on `q`. -/
macro "kr_step" : tactic => `(tactic| (
  first
    | refine Kr.trans (push_step_kr hx) ?_
    | refine Kr.trans (push_end_kr hx) ?_
    | refine Kr.trans (push_edge_kr hx) ?_
    | refine Kr.trans (link_kr hx) ?_
    | refine Kr.trans (push_rt_clobbers_kr hx) ?_
    | refine Kr.trans (jcc_kr hx) ?_
    | refine Kr.trans (excb_kr hx) ?_
    | refine Kr.trans (Kr.resolved _ _) (Kr.trans (push_step_kr hx) ?_)
    | refine Kr.trans (Kr.resolvedPos _ _ (by assumption)) (Kr.trans (push_step_kr hx) ?_)
    | refine Kr.trans (rt_row_call_kr hx) ?_
    | refine Kr.trans (apply_mfa_tail_kr hx) ?_
    | skip))

set_option hygiene false in
macro "kr_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (kr_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "kr_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact Kr.refl _
    | exact Kr.resolved _ _
    | exact Kr.resolvedPos _ _ (by assumption)
    | exact ⟨rfl, .inl rfl⟩))

set_option hygiene false in
macro "kr_auto" : tactic => `(tactic| (
  repeat' (first
    | kr_leaf
    | kr_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 3000000 in
/-- **`jcc`** keeps the resolver record. -/
theorem jcc_kr {T : Prop} {pos0 : Usize} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : Kr T pos0 p p' := by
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
      exact Kr.refl _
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
      have ex : Kr T pos0 p x.1 := ⟨by rw [e1], .inl (by rw [e1])⟩
      refine ex.trans ?_
      simp only [uncurry_eq] at h3
      have h := h3
      clear h3
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := ok_snd h; subst e; exact Kr.refl _
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        obtain ⟨⟨_, p2⟩, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        refine (push_step_kr hp2).trans ?_
        obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨p3, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
          have e3 : Kr T pos0 p2 p3 := by
            split at hp3
            · obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
              have e := Result.ok_injective hp3; subst e; exact ⟨rfl, .inl rfl⟩
            · have e := Result.ok_injective hp3; subst e; exact Kr.refl _
          refine e3.trans ?_
          obtain ⟨⟨p4, _⟩, hp4, h⟩ := (bind_eq_ok _ _ _).mp h
          simp only [uncurry_eq] at h
          refine (link_kr hp4).trans ?_
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨⟨_, p5⟩, hp5, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [uncurry_eq] at h
            refine (push_edge_kr hp5).trans ?_
            obtain ⟨cf1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases cf1 with
            | Continue val1 =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
              subst ep; exact ⟨rfl, .inl rfl⟩
            | Break _ =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
              subst ep; exact Kr.refl _
          · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
            subst ep; exact Kr.refl _
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
          subst ep; exact Kr.refl _
  | some stub =>
    simp only at h1
    have h := h1
    clear h1
    kr_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) keeps the resolver record. -/
theorem apply_mfa_tail_kr {T : Prop} {pos0 : Usize} {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) :
    Kr T pos0 p p' := by
  unfold mach_verify.segprod.apply_tail at h
  kr_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_handler_call`** (`CallRt ApplyMfa` inside a `try/catch` handler) keeps `last_callind` and may record its own position. -/
theorem apply_handler_call_kr {T : Prop} (ht : T) {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s op lead = ok (r, p', ar')) :
    Kr T pos p p' := by
  unfold mach_verify.segprod.apply_handler_call at h
  kr_auto

/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) keeps `last_callind` and may record its own position. -/
theorem apply_mfa_call_kr {T : Prop} (ht : T) {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) : Kr T pos p p' := by
  rcases apply_mfa_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, -, rfl⟩
  · exact Kr.refl _
  · exact Kr.resolvedPos _ _ ht

/-! ### `one_op`, op by op -/

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Label {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_MovRR {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_MovRI {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Load {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Store {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Lea {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_AluRR {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_AluRI {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_MulOvf {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Shift {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_CmpRR {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_CmpRI {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_SetCC {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Jmp {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Jcc {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ | ⟨h1, rfl, rfl⟩
  · exact Kr.refl _
  · exact Kr.refl _
  · exact jcc_kr h1

set_option maxHeartbeats 1000000 in
theorem one_op_kr_DivRem {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 3000000 in
theorem one_op_kr_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Kr (mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok x0) pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto
  have e := ok_snd h
  subst e
  exact Kr.trans (Kr.resolvedPos _ _ (by assumption)) (packed_export_call_kr hx)

set_option maxHeartbeats 3000000 in
theorem one_op_kr_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr (x0 = .ApplyMfa ∨ x0 = .ApplyFun) pos p p' := by
  cases x0 with
  | ApplyMfa =>
    exact (one_op_applyMfa h).1.elim
      (fun h => apply_mfa_tail_kr h.2.2)
      (fun h => h.elim (fun h => apply_handler_call_kr (.inl rfl) h.2.2.1) fun h => apply_mfa_call_kr (.inl rfl) h.2.1)
  | ApplyFun => exact (one_op_applyFun h).1.elim (fun h => apply_mfa_tail_kr h.2) fun h => apply_mfa_call_kr (.inr rfl) h.2.1
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_TailJmpFunc {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_GrowStack {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FrameEnter {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FrameExit {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Ret {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Trap {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_LeaSym {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_PrimDesc {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_TailJmpInd {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_LoadIdx {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_Bswap {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_RorRI {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FloatBin {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FloatSqrt {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FloatNeg {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_IntToFloat {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FloatToInt {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

set_option maxHeartbeats 1000000 in
theorem one_op_kr_FloatCmp {T : Prop} {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Kr T pos p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  kr_auto

/-- A resolver's call: of the packed resolver's thunk, `CallRt ApplyMfa`, or `CallRt ApplyFun` (`E2.ResOp`). -/
def ResCall (op : beamc_core.mach.MachOp) : Prop :=
  (∃ func k, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func ∧ op = .CallFunc func k) ∨
    (∃ k, op = .CallRt .ApplyMfa k) ∨
    ∃ k, op = .CallRt .ApplyFun k

/-- **`one_op` keeps the resolver record** at every op but a `CallInd`; a resolver's call may set `resolver_pos` to its
own position. -/
theorem one_op_kr {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (hn : ∀ reg n, op ≠ .CallInd reg n) :
    Kr (ResCall op) pos p p' := by
  cases op
  · exact one_op_kr_Label h
  · exact one_op_kr_MovRR h
  · exact one_op_kr_MovRI h
  · exact one_op_kr_Load h
  · exact one_op_kr_Store h
  · exact one_op_kr_Lea h
  · exact one_op_kr_AluRR h
  · exact one_op_kr_AluRI h
  · exact one_op_kr_MulOvf h
  · exact one_op_kr_Shift h
  · exact one_op_kr_CmpRR h
  · exact one_op_kr_CmpRI h
  · exact one_op_kr_SetCC h
  · exact one_op_kr_Jmp h
  · exact one_op_kr_Jcc h
  · exact one_op_kr_DivRem h
  · exact (one_op_kr_CallFunc h).imp fun ht => .inl ⟨_, _, ht, rfl⟩
  · exact (one_op_kr_CallRt h).imp fun e =>
      e.elim (fun e => .inr (.inl ⟨_, congrArg (beamc_core.mach.MachOp.CallRt · _) e⟩))
        (fun e => .inr (.inr ⟨_, congrArg (beamc_core.mach.MachOp.CallRt · _) e⟩))
  · exact one_op_kr_TailJmpFunc h
  · exact one_op_kr_GrowStack h
  · exact one_op_kr_FrameEnter h
  · exact one_op_kr_FrameExit h
  · exact one_op_kr_Ret h
  · exact one_op_kr_Trap h
  · exact one_op_kr_LeaSym h
  · exact one_op_kr_PrimDesc h
  · exact absurd rfl (hn _ _)
  · exact one_op_kr_TailJmpInd h
  · exact one_op_kr_LoadIdx h
  · exact one_op_kr_Bswap h
  · exact one_op_kr_RorRI h
  · exact one_op_kr_FloatBin h
  · exact one_op_kr_FloatSqrt h
  · exact one_op_kr_FloatNeg h
  · exact one_op_kr_IntToFloat h
  · exact one_op_kr_FloatToInt h
  · exact one_op_kr_FloatCmp h

/-- **`one_op` on a `CallInd`**: refused with the producer unchanged, or `last_callind` is the op's
position and `resolver_pos` is cleared. -/
theorem one_op_callInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {reg : U8} {n : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd reg n) pos sp start onPath first prev
      sub = ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ((∃ e, r = .Err e) ∧ p' = p) ∨
      (p'.last_callind = pos ∧ p'.resolver_pos = mach_verify.segprod.NOPOS) := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  rcases call_ind_cases h1 with ⟨e, hx⟩ | ⟨i, hx⟩
  · cases hx
    exact .inl ⟨⟨_, rfl⟩, rfl⟩
  · cases hx
    exact .inr ⟨rfl, rfl⟩

/-! ## Where a `Goto` goes -/

/-- A state's label table meets the function: an entry is `NOPOS` or a `Label`'s position (from
`LP`, `SegprodLinkWalk`). -/
def LabOk (mf : BeamcCore.Mach.mach.PhysMachFunction) (p : mach_verify.segprod.Prod) : Prop :=
  ∀ l, labelAt p l = mach_verify.segprod.NOPOS.val ∨
    ∃ l', mf.ops.val[labelAt p l]? = some (.Label l')

theorem labelAt_congr {p p' : mach_verify.segprod.Prod} (h : p'.label_pos = p.label_pos) (l : U32) :
    labelAt p' l = labelAt p l := by
  unfold labelAt; rw [h]

set_option hygiene false in
/-- Peel a cold stub's `jcc`: a `Goto` leaf goes to the label position it read. -/
macro "sg_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, -⟩ := e
       intro q hq
       first
         | (cases hq; done)
         | exact absurd hq (from_residual_ne ‹_› _)
         | (cases hq
            apply Exists.intro
            · (apply label_at_val <;> assumption)))
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 3000000 in
/-- A cold stub's `Jcc` goes on at the position of the label its stub jumps back to. -/
theorem jcc_stub_goto {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) :
    ∀ q, r = .Ok (.Goto q) → ∃ l, q.val = labelAt p' l := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  sg_auto

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}

/-- **A `Goto` goes to the next op, or to a label's position.** -/
theorem Call.goto_next (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q)) :
    q.val = c.pos.val + 1 ∨ ∃ l, q.val = labelAt c.pB l := by
  have e := c.eq
  rcases goto_op c hr with ⟨l, hop⟩ | ⟨l, hop⟩ | ⟨cond, l, hop⟩ | ⟨reg, n, hop⟩ | ⟨reg, imm, hop⟩
  · rw [hr, hop] at e
    obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_label e
    rcases hc with ⟨hd, -⟩ | ⟨i, hi, hiv, -⟩
    · cases hd
    · cases hi
      exact .inl hiv
  · rw [hr, hop] at e
    obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
    rcases hc with ⟨hd, -⟩ | ⟨at_, hat, hla, hne, -, -⟩
    · cases hd
    · cases hat
      exact .inr ⟨l, label_at_val hla hne⟩
  · rw [hr, hop] at e
    rcases one_op_jcc_split e with ⟨-, -, -, -, -, -, -, -, hp⟩ | ⟨-, -, -, -, -, -, -, _, _, _, i1, hi1, hgo⟩ | ⟨h1, -, -⟩
    · rcases past_check_cases hp with ⟨-, g, h, hg⟩ | ⟨-, h⟩ <;> cases h
      exact .inl hg
    · cases hgo
      have a := UScalar.add_equiv c.pos 1#usize
      rw [hi1] at a; simp at a
      exact .inl (by omega)
    have h2 := h1
    unfold mach_verify.segprod.jcc at h2
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp h2
    cases o with
    | none => exact .inl (SegprodSound.jcc_goto h1 ho).1
    | some stub =>
      obtain ⟨l', hl'⟩ := jcc_stub_goto ho h1 q rfl
      exact .inr ⟨l', hl'.trans (labelAt_congr (jcc_ext h1).rest.labelPos l')⟩
  · exact .inl (callInd_goto c hr hop)
  · exact .inl (cmpRI_goto c hr hop)

/-! ## The two facts -/

section Readers

variable {p p' : mach_verify.segprod.Prod}

theorem cutOf_congr (h : p'.cut_of = p.cut_of) (l : U32) :
    mach_verify.segprod.cut_of p' l = mach_verify.segprod.cut_of p l := by
  unfold mach_verify.segprod.cut_of
  simp only [h]

theorem label_at_congr (h : p'.label_pos = p.label_pos) (l : U32) :
    mach_verify.segprod.label_at p' l = mach_verify.segprod.label_at p l := by
  unfold mach_verify.segprod.label_at
  simp only [h]

theorem is_arg_reg_loop_congr (h : p'.ri = p.ri) (r : U8) (f : Bool) (j : Usize) :
    mach_verify.segprod.is_arg_reg_loop p' r f j = mach_verify.segprod.is_arg_reg_loop p r f j := by
  have b : ∀ f1 j1, mach_verify.segprod.is_arg_reg_loop.body p' r f1 j1 =
      mach_verify.segprod.is_arg_reg_loop.body p r f1 j1 := by
    intro f1 j1
    unfold mach_verify.segprod.is_arg_reg_loop.body
    simp only [h]
  unfold mach_verify.segprod.is_arg_reg_loop
  simp only [b]

set_option maxHeartbeats 3000000 in
theorem stub_scan_op_congr (r : Rest p p') (frame : I64) (sc : mach_verify.segprod.StubScan) :
    mach_verify.segprod.stub_scan_op p' mf frame sc = mach_verify.segprod.stub_scan_op p mf frame sc := by
  unfold mach_verify.segprod.stub_scan_op
  simp only [mach_verify.segprod.is_arg_reg, cutOf_congr r.isCut, label_at_congr r.labelPos,
    is_arg_reg_loop_congr r.ri, r.ri]

/-- The stub scan does not read the steps, the ends or the resolver record. -/
theorem stub_loop_congr {ri : mach_verify.segprod.Regs} {lp : alloc.vec.Vec Usize}
    {co : alloc.vec.Vec U32} {st st' : alloc.vec.Vec opt_verify.seg.SymStep}
    {en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {re re' : Option (U32 × U32 × U32)}
    {rp rp' lc lc' : Usize} {eb eb' : alloc.vec.Vec U32} (fr : Option U32) (frame : I64)
    (sc : mach_verify.segprod.StubScan) :
    mach_verify.segprod.stub_at_loop0 ri lp co fr st' en' re' rp' lc' eb' mf frame sc =
      mach_verify.segprod.stub_at_loop0 ri lp co fr st en re rp lc eb mf frame sc := by
  have b : ∀ sc1, mach_verify.segprod.stub_at_loop0.body ri lp co fr st' en' re' rp' lc' eb' mf frame sc1 =
      mach_verify.segprod.stub_at_loop0.body ri lp co fr st en re rp lc eb mf frame sc1 := by
    intro sc1
    have e := stub_scan_op_congr (mf := mf) (p := ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩)
      (p' := ⟨ri, lp, co, fr, st', en', re', rp', lc', eb'⟩) ⟨rfl, rfl, rfl, rfl⟩ frame sc1
    unfold mach_verify.segprod.stub_at_loop0.body
    rw [e]
  unfold mach_verify.segprod.stub_at_loop0
  simp only [b]

set_option maxHeartbeats 3000000 in
theorem stub_at_mk (ri : mach_verify.segprod.Regs) (lp : alloc.vec.Vec Usize)
    (co : alloc.vec.Vec U32) (fr : Option U32) (st st' : alloc.vec.Vec opt_verify.seg.SymStep)
    (en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)) (re re' : Option (U32 × U32 × U32))
    (rp rp' lc lc' : Usize) (eb eb' : alloc.vec.Vec U32) (l : U32) :
    mach_verify.segprod.stub_at ⟨ri, lp, co, fr, st', en', re', rp', lc', eb'⟩ mf l =
      mach_verify.segprod.stub_at ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ mf l := by
  have e := fun (o : Option U32) (frame : I64) (sc : mach_verify.segprod.StubScan) =>
    stub_loop_congr (mf := mf) (ri := ri) (lp := lp) (co := co) (st := st) (st' := st') (en := en)
      (en' := en') (re := re) (re' := re') (rp := rp) (rp' := rp') (lc := lc) (lc' := lc') (eb := eb)
      (eb' := eb') o frame sc
  unfold mach_verify.segprod.stub_at
  simp only [e]

/-- `stub_at` reads `produce`'s tables only. -/
theorem stub_at_congr (r : Rest p p') (l : U32) :
    mach_verify.segprod.stub_at p' mf l = mach_verify.segprod.stub_at p mf l := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact stub_at_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l

set_option maxHeartbeats 3000000 in
theorem propBlock_mk (a0 a1 a2 a3 : alloc.vec.Vec U8) (a4 a5 a6 a7 a8 a9 a10 a11 a12 : U8)
    (lp : alloc.vec.Vec Usize) (co : alloc.vec.Vec U32) (fr : Option U32)
    (st st' : alloc.vec.Vec opt_verify.seg.SymStep)
    (en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)) (re re' : Option (U32 × U32 × U32))
    (rp rp' lc lc' : Usize) (eb eb' : alloc.vec.Vec U32) (l : U32) :
    mach_verify.segprod.prop_block
        ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st', en', re', rp', lc', eb'⟩
        mf l =
      mach_verify.segprod.prop_block
        ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st, en, re, rp, lc, eb⟩
        mf l := by
  have b : ∀ c1 s i hp, mach_verify.segprod.prop_from_loop.body a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      lp co fr st' en' re' rp' lc' eb' mf c1 s i hp =
      mach_verify.segprod.prop_from_loop.body a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
        lp co fr st en re rp lc eb mf c1 s i hp := by
    intro c1 s i hp
    have e := fun (x : U32) => cutOf_congr
      (p := ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st, en, re, rp, lc, eb⟩)
      (p' := ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st', en', re', rp',
        lc', eb'⟩) rfl x
    unfold mach_verify.segprod.prop_from_loop.body
    simp only [e]
  unfold mach_verify.segprod.prop_block mach_verify.segprod.prop_from mach_verify.segprod.prop_from_loop
  simp only [b]

/-- `prop_block` reads `produce`'s tables only. -/
theorem propBlock_congr (r : Rest p p') (l : U32) :
    mach_verify.segprod.prop_block p' mf l = mach_verify.segprod.prop_block p mf l := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact propBlock_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l

/-- `resolver_handler_call_at` reads the register roles and the producer's tables, which no call changes. -/
theorem resolver_handler_call_at_congr (r : Rest p p') {pos : Usize}
    (h : mach_verify.segprod.resolver_handler_call_at p' mf pos = ok true) :
    mach_verify.segprod.resolver_handler_call_at p mf pos = ok true := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  unfold mach_verify.segprod.resolver_handler_call_at at h ⊢
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi, bind_ok]
  by_cases hge : i >= alloc.vec.Vec.len mf.ops
  · rw [ite_eq_left hge] at h ⊢; exact h
  · rw [ite_eq_right hge] at h ⊢
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hi2, bind_ok]
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hmo, bind_ok]
    obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, h⟩ := (bind_eq_ok _ _ _).mp h
    have hp1 : p1 = ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := by
      cases mo with
      | CmpRI a imm =>
        dsimp only at hcmp0
        obtain ⟨b1, _, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
        exact (Prod.mk.inj (Result.ok_injective hcmp0)).1.symm
      | _ =>
        exact (Prod.mk.inj (Result.ok_injective hcmp0)).1.symm
    subst hp1
    refine (bind_eq_ok _ _ _).mpr
      ⟨(⟨ri', lp', co', fr', st, en, re, rp, lc, eb⟩, cmp0_ok), ?_, ?_⟩
    · cases mo with
      | CmpRI a imm =>
        dsimp only at hcmp0 ⊢
        obtain ⟨b1, hb1, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
        rw [hb1, bind_ok, (Prod.mk.inj (Result.ok_injective hcmp0)).2]
      | _ =>
        dsimp only at hcmp0 ⊢
        rw [(Prod.mk.inj (Result.ok_injective hcmp0)).2]
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [hi3, hmo1, hh1, hi4, hmo2, bind_ok]
    obtain ⟨⟨p2, call_ok⟩, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
    have hp2 : p2 = ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := by
      cases mo2 <;> exact (Prod.mk.inj (Result.ok_injective hcall)).1.symm
    subst hp2
    refine (bind_eq_ok _ _ _).mpr
      ⟨(⟨ri', lp', co', fr', st, en, re, rp, lc, eb⟩, call_ok), ?_, ?_⟩
    · cases mo2 <;>
        exact congrArg (fun b => ok (_, b)) (Prod.mk.inj (Result.ok_injective hcall)).2
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l_chk, hl_chk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [hi5, hmo3, hl_chk, hi6, hmo4, bind_ok]
    obtain ⟨⟨p3, cmp1_ok⟩, hcmp1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hp3 : p3 = ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := by
      cases mo4 with
      | CmpRI a imm =>
        dsimp only at hcmp1
        obtain ⟨b1, _, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
        exact (Prod.mk.inj (Result.ok_injective hcmp1)).1.symm
      | _ =>
        exact (Prod.mk.inj (Result.ok_injective hcmp1)).1.symm
    subst hp3
    refine (bind_eq_ok _ _ _).mpr
      ⟨(⟨ri', lp', co', fr', st, en, re, rp, lc, eb⟩, cmp1_ok), ?_, ?_⟩
    · cases mo4 with
      | CmpRI a imm =>
        dsimp only at hcmp1 ⊢
        obtain ⟨b1, hb1, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
        rw [hb1, bind_ok, (Prod.mk.inj (Result.ok_injective hcmp1)).2]
      | _ =>
        dsimp only at hcmp1 ⊢
        rw [(Prod.mk.inj (Result.ok_injective hcmp1)).2]
    obtain ⟨mo5, hmo5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨h2, hh2, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [hmo5, hh2, bind_ok]
    obtain ⟨⟨p4, tramp_ok⟩, htramp, h⟩ := (bind_eq_ok _ _ _).mp h
    have hp4 : p4 = ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := by
      split at htramp
      · split at htramp
        · obtain ⟨i7, -, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          obtain ⟨⟨r, b⟩, hrb, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          have hp4e : p4 = mach_verify.segprod.Prod.mk r lp' co' fr' st' en' re' rp' lc' eb' :=
            (Prod.mk.inj (Result.ok_injective htramp)).1.symm
          have hri_eq : r = ri' := by
            split at hrb
            · obtain ⟨i9, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
              obtain ⟨at0, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
              split at hrb
              · obtain ⟨i10, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                dsimp only at hrb
                split at hrb
                · obtain ⟨i12, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨mo6, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨⟨r1, _⟩, hr1, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨mo7, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨_, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  obtain ⟨_, -, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                  have hre := (Prod.mk.inj (Result.ok_injective hrb)).1.symm
                  have hr1e : r1 = ri' := by
                    cases mo6 with
                    | MovRI dst imm =>
                      dsimp only at hr1
                      obtain ⟨_, -, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
                      obtain ⟨_, -, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
                      exact (Prod.mk.inj (Result.ok_injective hr1)).1.symm
                    | _ => exact (Prod.mk.inj (Result.ok_injective hr1)).1.symm
                  exact hre.trans hr1e
                · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
              · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hrb)).1.symm
          rw [hp4e, hri_eq]
        · exact (Prod.mk.inj (Result.ok_injective htramp)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective htramp)).1.symm
    subst hp4
    let p_lhs : mach_verify.segprod.Prod :=
      mach_verify.segprod.Prod.mk ri' lp' co' fr' st en re rp lc eb
    have htramp_ok :
        (if h1 != opt_verify.seg.NONE then
          if l_chk != opt_verify.seg.NONE then
            do
            let i7 ← lift (UScalar.cast .Usize h1)
            let (r, b) ←
              if i7 < p_lhs.label_pos.len then
                do
                let i9 ← lift (UScalar.cast .Usize h1)
                let «at» ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) p_lhs.label_pos i9
                if «at» != mach_verify.segprod.NOPOS then
                  let i10 ← «at» + 2#usize
                  if i10 < mf.ops.len then
                    let i12 ← «at» + 1#usize
                    let mo6 ←
                      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i12
                    let (r1, mov_ok) ←
                      match mo6 with
                      | beamc_core.mach.MachOp.MovRI dst imm =>
                        do
                        let i13 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p_lhs.ri.rets 0#usize
                        let b1 ← if dst = i13 then ok (decide (imm = abi.TERM_THE_NON_VALUE)) else ok false
                        ok (p_lhs.ri, b1)
                      | _ => ok (p_lhs.ri, false)
                    let mo7 ←
                      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i10
                    let tramp_ok1 ←
                      match mo7 with
                      | beamc_core.mach.MachOp.Jmp label => ok (decide (label = l_chk))
                      | _ => ok false
                    let b1 ← if mov_ok = true then ok tramp_ok1 else ok false
                    ok (r1, b1)
                  else ok (p_lhs.ri, false)
                else ok (p_lhs.ri, false)
              else ok (p_lhs.ri, false)
            ok (p_lhs, b)
          else ok (p_lhs, false)
        else ok (p_lhs, false)) = ok (p_lhs, tramp_ok) := by
      by_cases h1n : (h1 != opt_verify.seg.NONE) = true
      · rw [if_pos h1n] at htramp ⊢
        by_cases hln : (l_chk != opt_verify.seg.NONE) = true
        · rw [if_pos hln] at htramp ⊢
          obtain ⟨i7, hi7, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          obtain ⟨⟨r, b⟩, hrb, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          have hbt : tramp_ok = b := (Prod.mk.inj (Result.ok_injective htramp)).2.symm
          rw [hi7, bind_ok]
          refine (bind_eq_ok _ _ _).mpr ⟨(r, b), ?_, by rw [hbt]⟩
          dsimp only [p_lhs]
          split
          · rename_i hlt; rw [if_pos hlt] at hrb
            obtain ⟨i9, hi9, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
            have hi9e : i9 = i7 := Result.ok_injective (hi9.symm.trans hi7)
            subst hi9e
            obtain ⟨at0, hat0, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
            rw [bind_ok, hat0, bind_ok]
            split
            · rename_i hnp; rw [if_pos hnp] at hrb
              obtain ⟨i10, hi10, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
              rw [hi10, bind_ok]
              dsimp only at hrb
              split
              · rename_i hlt10; rw [if_pos hlt10] at hrb
                obtain ⟨i12, hi12, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                obtain ⟨mo6, hmo6, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                obtain ⟨⟨r1, mov_ok⟩, hr1, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                rw [hi12, bind_ok, hmo6, bind_ok]
                have hr1' : (match mo6 with
                  | beamc_core.mach.MachOp.MovRI dst imm =>
                    do
                    let i13 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) ri'.rets 0#usize
                    let b1 ← if dst = i13 then ok (decide (imm = abi.TERM_THE_NON_VALUE)) else ok false
                    ok (ri', b1)
                  | _ => ok (ri', false)) = ok (r1, mov_ok) := by
                  cases mo6 <;> exact hr1
                rw [hr1', bind_ok]
                obtain ⟨mo7, hmo7, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                obtain ⟨tok1, htok1, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
                rw [hmo7, bind_ok]
                have htok1' : (match mo7 with
                  | beamc_core.mach.MachOp.Jmp label => ok (decide (label = l_chk))
                  | _ => ok false) = ok tok1 := by
                  cases mo7 <;> exact htok1
                rw [htok1', bind_ok]
                exact hrb
              · rename_i hlt10; rw [if_neg hlt10] at hrb; exact hrb
            · rename_i hnp; rw [if_neg hnp] at hrb; exact hrb
          · rename_i hlt; rw [if_neg hlt] at hrb; exact hrb
        · rw [if_neg hln] at htramp ⊢
          rw [(Prod.mk.inj (Result.ok_injective htramp)).2]
      · rw [if_neg h1n] at htramp ⊢
        rw [(Prod.mk.inj (Result.ok_injective htramp)).2]
    refine (bind_eq_ok _ _ _).mpr ⟨(p_lhs, tramp_ok), ?_, ?_⟩
    · refine (show _ = _ by
        dsimp only [p_lhs]
        by_cases h1n : (h1 != opt_verify.seg.NONE) = true
        · rw [if_pos h1n, if_pos h1n]
          by_cases hln : (l_chk != opt_verify.seg.NONE) = true
          · rw [if_pos hln, if_pos hln]
            apply congrArg (Std.bind (lift (UScalar.cast .Usize h1)))
            funext i7
            apply congrArg (fun x => Std.bind x (fun p => ok (p_lhs, p.2)))
            by_cases hlt : i7 < lp'.len
            · rw [if_pos hlt, if_pos hlt]
              apply congrArg (Std.bind (lift (UScalar.cast .Usize h1)))
              funext i9
              apply congrArg (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) lp' i9))
              funext at0
              by_cases hnp : (at0 != mach_verify.segprod.NOPOS) = true
              · rw [if_pos hnp, if_pos hnp]
                apply congrArg (Std.bind (at0 + 2#usize))
                funext i10
                by_cases hlt10 : i10 < mf.ops.len
                · rw [if_pos hlt10, if_pos hlt10]
                  apply congrArg (Std.bind (at0 + 1#usize))
                  funext i12
                  apply congrArg (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i12))
                  funext mo6
                  have hm6 : _ = _ := by cases mo6 <;> rfl
                  rw [hm6]
                  apply congrArg (Std.bind _)
                  funext ⟨r1, mov_ok⟩
                  apply congrArg (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i10))
                  funext mo7
                  have hm7 : _ = _ := by cases mo7 <;> rfl
                  rw [hm7]
                · rw [if_neg hlt10, if_neg hlt10]
              · rw [if_neg hnp, if_neg hnp]
            · rw [if_neg hlt, if_neg hlt]
          · rw [if_neg hln, if_neg hln]
        · rw [if_neg h1n, if_neg h1n]).trans htramp_ok
    have hr : Rest p_lhs
        ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := ⟨rfl, rfl, rfl, rfl⟩
    rw [stub_at_congr hr, propBlock_congr hr] at h
    simp only [mach_verify.segprod.cut_of] at h ⊢
    exact h

end Readers

/-- **`last_callind` at a position**: where the op before `pos` is a `CallInd` (and `pos` a
`CmpRI`), or the two before are a `CallInd` and a `CmpRI` (and `pos` a `Jcc`), `last_callind` is the
`CallInd`'s position: what `call_exc_value` reads at the check of a `CallInd`'s result. -/
def CallIndAt (mf : BeamcCore.Mach.mach.PhysMachFunction) (pos : Nat)
    (p : mach_verify.segprod.Prod) : Prop :=
  (∀ a v q r n, mf.ops.val[pos]? = some (.CmpRI a v) → pos = q + 1 →
    mf.ops.val[q]? = some (.CallInd r n) → p.last_callind.val = q) ∧
  (∀ cc l q r n a v, mf.ops.val[pos]? = some (.Jcc cc l) → pos = q + 2 →
    mf.ops.val[q]? = some (.CallInd r n) → mf.ops.val[q + 1]? = some (.CmpRI a v) →
    p.last_callind.val = q)

/-- **`resolver_pos` is `q` inside a `ResCall` `resolver_handler_call_at` window
(`q + 1` or `q + 2`).** -/
def HandlerResAt (mf : BeamcCore.Mach.mach.PhysMachFunction) (pos : Nat)
    (p : mach_verify.segprod.Prod) : Prop :=
  (∀ a v (q : Usize) op, mf.ops.val[pos]? = some (.CmpRI a v) → pos = q.val + 1 →
    ResCall op → mf.ops.val[q.val]? = some op →
    mach_verify.segprod.resolver_handler_call_at p mf q = ok true → p.resolver_pos.val = q.val) ∧
  (∀ l (q : Usize) a v op, mf.ops.val[pos]? = some (.Jcc .Eq l) → pos = q.val + 2 →
    mf.ops.val[q.val + 1]? = some (.CmpRI a v) →
    ResCall op → mf.ops.val[q.val]? = some op →
    mach_verify.segprod.resolver_handler_call_at p mf q = ok true → p.resolver_pos.val = q.val)

/-- **`resolver_pos` is `NOPOS` or a resolver's call.** -/
def ResolverAt (mf : BeamcCore.Mach.mach.PhysMachFunction) (p : mach_verify.segprod.Prod) : Prop :=
  p.resolver_pos ≠ mach_verify.segprod.NOPOS → ∃ op, ResCall op ∧ mf.ops.val[p.resolver_pos.val]? = some op

theorem CallIndAt.congr {pos : Nat} {p p' : mach_verify.segprod.Prod} (h : CallIndAt mf pos p)
    (e : p'.last_callind = p.last_callind) : CallIndAt mf pos p' := by
  unfold CallIndAt
  rw [e]
  exact h

theorem HandlerResAt.congr {pos : Nat} {p p' : mach_verify.segprod.Prod} (h : HandlerResAt mf pos p)
    (r : Rest p p') (e : p'.resolver_pos = p.resolver_pos) : HandlerResAt mf pos p' := by
  refine ⟨fun a v q rop hm hq hro ha hr => ?_, fun l q a v rop hj hq hm hro ha hr => ?_⟩
  · rw [e]
    exact h.1 a v q rop hm hq hro ha (resolver_handler_call_at_congr r hr)
  · rw [e]
    exact h.2 l q a v rop hj hq hm hro ha (resolver_handler_call_at_congr r hr)

theorem ResolverAt.congr {p p' : mach_verify.segprod.Prod} (h : ResolverAt mf p)
    (e : p'.resolver_pos = p.resolver_pos) : ResolverAt mf p' := by
  unfold ResolverAt
  rw [e]
  exact h

variable (mf) in
/-- A position where `CallIndAt` and `HandlerResAt` ask nothing of the state: where the walk may start. -/
def Free (pos : Nat) : Prop := ∀ p, CallIndAt mf pos p ∧ HandlerResAt mf pos p

theorem free_label {pos : Nat} {l : U32} (h : mf.ops.val[pos]? = some (.Label l)) : Free mf pos :=
  fun _ => ⟨⟨fun a v q r n h1 _ _ => by (rw [h] at h1; cases h1),
    fun cc l' q r n a v h1 _ _ _ => by (rw [h] at h1; cases h1)⟩,
    ⟨fun a v q k h1 _ _ _ => by (rw [h] at h1; cases h1),
     fun l' q a v k h1 _ _ _ _ => by (rw [h] at h1; cases h1)⟩⟩

theorem free_none {pos : Nat} (h : mf.ops.val[pos]? = none) : Free mf pos :=
  fun _ => ⟨⟨fun a v q r n h1 _ _ => by (rw [h] at h1; cases h1),
    fun cc l' q r n a v h1 _ _ _ => by (rw [h] at h1; cases h1)⟩,
    ⟨fun a v q k h1 _ _ _ => by (rw [h] at h1; cases h1),
     fun l' q a v k h1 _ _ _ _ => by (rw [h] at h1; cases h1)⟩⟩

variable (mf) in
theorem ops_nopos : mf.ops.val[mach_verify.segprod.NOPOS.val]? = none := by
  refine List.getElem?_eq_none_iff.mpr ?_
  have h := mf.ops.property
  have e : mach_verify.segprod.NOPOS.val = Usize.max := by
    unfold mach_verify.segprod.NOPOS
    first
      | (simp [core.num.Usize.MAX]; done)
      | (simp [core.num.Usize.MAX, UScalar.max_USize_eq]; done)
      | scalar_tac
  omega

variable (mf) in
theorem free_nopos : Free mf mach_verify.segprod.NOPOS.val := free_none (ops_nopos mf)

variable (mf) in
theorem free_zero : Free mf 0 :=
  fun _ => ⟨⟨fun a v q r n _ h1 _ => by omega, fun cc l q r n a v _ h1 _ _ => by omega⟩,
    ⟨fun a v q k _ h1 _ _ => by omega, fun l q a v k _ h1 _ _ _ => by omega⟩⟩

/-- After an op that is neither a `CallInd`, a `CmpRI`, nor a `ResCall`. -/
theorem free_succ {pos : Nat} {op : beamc_core.mach.MachOp} (h : mf.ops.val[pos]? = some op)
    (h1 : ∀ r n, op ≠ .CallInd r n) (h2 : ∀ a v, op ≠ .CmpRI a v)
    (h3 : ¬ ResCall op) : Free mf (pos + 1) := by
  refine fun _ => ⟨⟨fun a v q r n _ hq hc => ?_, fun cc l q r n a v _ hq _ hc => ?_⟩,
    ⟨fun a v q rop _ hq hro ha _ => ?_, fun l q a v rop _ hq hm hro ha _ => ?_⟩⟩
  · have hq' : q = pos := by omega
    subst hq'
    rw [h] at hc
    exact absurd (Option.some.inj hc) (h1 r n)
  · have hq' : q + 1 = pos := by omega
    rw [hq', h] at hc
    exact absurd (Option.some.inj hc) (h2 a v)
  · have hq' : q.val = pos := by omega
    rw [hq', h] at ha
    exact absurd (Option.some.inj ha ▸ hro) h3
  · have hq' : q.val + 1 = pos := by omega
    rw [hq', h] at hm
    exact absurd (Option.some.inj hm) (h2 a v)

theorem free_labelAt {p : mach_verify.segprod.Prod} (lab : LabOk mf p) (l : U32) :
    Free mf (labelAt p l) := by
  rcases lab l with h | ⟨l', h⟩
  · rw [h]; exact free_nopos mf
  · exact free_label h

/-- A call keeps `ResolverAt`. -/
theorem Call.res (c : Call mf sigs atoms) (h : ResolverAt mf c.pB) : ResolverAt mf c.pA := by
  by_cases hn : ∃ reg n, c.op = .CallInd reg n
  · obtain ⟨reg, n, hop⟩ := hn
    have e := c.eq
    rw [hop] at e
    rcases one_op_callInd e with ⟨-, hp⟩ | ⟨-, hr⟩
    · rw [hp]; exact h
    · exact fun hne => absurd hr hne
  · rcases (one_op_kr c.eq fun r n e => hn ⟨r, n, e⟩).rp with e | ⟨ho, e⟩
    · exact h.congr e
    · exact fun _ => ⟨c.op, ho, by rw [e]; exact c.atOp⟩

/-- `apply_call` returning `Ok` sets `resolver_pos := pos`. -/
theorem apply_call_rp {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {pos : Usize} {s : I64}
    {op : U32} {lead : Usize} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (.Ok o, p', ar')) :
    p'.resolver_pos = pos := by
  unfold mach_verify.segprod.apply_call at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o0 with
  | none => cases congrArg Prod.fst (Result.ok_injective h)
  | some k =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · cases congrArg Prod.fst (Result.ok_injective h)
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨r1, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
        cases cf with
        | Continue _ =>
          dsimp only at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := congrArg (fun t => t.2.1) (Result.ok_injective h)
          exact (congrArg mach_verify.segprod.Prod.resolver_pos e).symm
        | Break residual =>
          dsimp only at h
          obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
          have er := congrArg Prod.fst (Result.ok_injective h)
          cases r1 with
          | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          | Err ev =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf hr2
            have hres : residual = core.result.Result.Err ev := by
              have h' := Result.ok_injective hcf
              simpa using h'.symm
            rw [hres] at hr2
            dsimp only at hr2 er
            obtain ⟨_, -, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
            rw [← Result.ok_injective hr2] at er
            cases er
      · cases congrArg Prod.fst (Result.ok_injective h)

/-- `apply_handler_call` returning `Ok` sets `resolver_pos := pos`. -/
theorem apply_handler_call_rp {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {pos : Usize} {s : I64}
    {op : U32} {lead : Usize} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s op lead = ok (.Ok o, p', ar')) :
    p'.resolver_pos = pos := by
  unfold mach_verify.segprod.apply_handler_call at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o0 with
  | none => cases congrArg Prod.fst (Result.ok_injective h)
  | some k =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · cases congrArg Prod.fst (Result.ok_injective h)
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨r1, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
        cases cf with
        | Continue _ =>
          dsimp only at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := congrArg (fun t => t.2.1) (Result.ok_injective h)
          exact (congrArg mach_verify.segprod.Prod.resolver_pos e).symm
        | Break residual =>
          dsimp only at h
          obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
          have er := congrArg Prod.fst (Result.ok_injective h)
          cases r1 with
          | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          | Err ev =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf hr2
            have hres : residual = core.result.Result.Err ev := by
              have h' := Result.ok_injective hcf
              simpa using h'.symm
            rw [hres] at hr2
            dsimp only at hr2 er
            obtain ⟨_, -, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
            rw [← Result.ok_injective hr2] at er
            cases er
      · cases congrArg Prod.fst (Result.ok_injective h)

/-- A `CallRt .ApplyMfa` returning `Ok` when `resolver_handler_call_at` holds sets `resolver_pos := pos`. -/
theorem one_op_applyMfa_handler_rp {p p' : mach_verify.segprod.Prod} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (.Ok o, p', ar', sp', onPath', first', prev', sub'))
    (hrh : mach_verify.segprod.resolver_handler_call_at p mf pos = ok true) :
    p'.resolver_pos = pos := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    obtain ⟨⟨r1, p1, ar1⟩, hac, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact apply_call_rp hac
  | false =>
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hrh] at hb1
    cases Result.ok_injective hb1
    obtain ⟨⟨r1, p1, ar1⟩, hah, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact apply_handler_call_rp hah

/-- When `arith_check` is false and `resolver_handler_call_at` holds at `pos - 2 = p.resolver_pos`,
`one_op` on a `Jcc` returns `Ok (Goto (pos + 1))` without changing `p`. -/
theorem one_op_jcc_handler {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (ha : ¬ mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) p.ri.cret pos = ok true)
    (hnh : 2 ≤ pos.val ∧ p.resolver_pos.val = pos.val - 2 ∧
      mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true) :
    p' = p ∧ ar' = ar ∧ sp' = sp ∧ onPath' = onPath ∧ first' = first ∧ prev' = prev ∧ sub' = sub ∧
      ∃ i1, pos + 1#usize = ok i1 ∧ r = .Ok (.Goto i1) := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => exact absurd hb ha
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    have hge : pos ≥ 2#usize := by scalar_tac
    rw [if_pos hge] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hsub : i.val = pos.val - 2 := by
      have a := UScalar.sub_equiv pos 2#usize
      rw [hi] at a; simp at a; omega
    have hrp : p.resolver_pos = i := UScalar.eq_of_val_eq (by omega)
    rw [if_pos hrp] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [← hrp, hnh.2.2] at hb1
    cases Result.ok_injective hb1
    rw [if_pos rfl] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, i1, hi1, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `apply_tail` returning `Ok o` always returns `o = .Done`. -/
theorem apply_tail_done {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {pos : Usize} {s : I64}
    {first prev first' prev' : U32} {op : U32} {lead : Usize} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (.Ok o, p', ar', first', prev')) :
    o = .Done := by
  have br_false : ∀ {α : Type} {r : core.result.Result α U16} {residual : core.result.Result Never U16}
      {p0 : mach_verify.segprod.Prod} {ar0 : XA} {f0 pv0 : U32},
      core.result.Result.Insts.CoreOpsTry.branch r = ok (.Break residual) →
      (do
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame U16) residual
        ok (r', p0, ar0, f0, pv0)) = ok (.Ok o, p', ar', first', prev') → False := by
    intro α r residual p0 ar0 f0 pv0 _ hbr
    obtain ⟨r', hr', he⟩ := (bind_eq_ok _ _ _).mp hbr
    have hok : r' = .Ok o := (Prod.mk.inj (Result.ok_injective he)).1
    exact absurd hok (from_residual_ne hr' o)
  unfold mach_verify.segprod.apply_tail at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨oc, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases oc with
  | none => cases ok_fst h
  | some k =>
    dsimp only at h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · cases ok_fst h
    · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨r, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
          cases cf with
          | Break residual => exact (br_false hcf h).elim
          | Continue val =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨ws, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨roots, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨r1, p1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
            cases cf1 with
            | Break residual => exact (br_false hcf1 h).elim
            | Continue val1 =>
              dsimp only at h
              obtain ⟨⟨p2, first1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨ws1, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r2, p3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
              cases cf2 with
              | Break residual => exact (br_false hcf2 h).elim
              | Continue val2 =>
                dsimp only at h
                obtain ⟨⟨p4, first2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨v, ar5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r3, p5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
                cases cf3 with
                | Break residual => exact (br_false hcf3 h).elim
                | Continue val3 =>
                  dsimp only at h
                  obtain ⟨⟨p6, first3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  exact (core.result.Result.Ok.inj (ok_fst h)).symm
        · cases ok_fst h
      · cases ok_fst h

/-- A `CallRt .ApplyFun` returning `Ok o` with `o ≠ .Done` sets `resolver_pos := pos`. -/
theorem one_op_applyFun_rp {p p' : mach_verify.segprod.Prod} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun k) pos sp start onPath first prev sub =
      ok (.Ok o, p', ar', sp', onPath', first', prev', sub'))
    (hne : o ≠ .Done) : p'.resolver_pos = pos := by
  rcases (one_op_applyFun h).1 with ⟨-, ht⟩ | ⟨-, hac, -⟩
  · exact absurd (apply_tail_done ht) hne
  · exact apply_call_rp hac

set_option maxHeartbeats 3000000 in
/-- A `CallFunc` with `THUNK_APPLY_MFA_PACKED` returning `Ok o` sets `resolver_pos := pos`. -/
theorem one_op_callFunc_packed_rp {p p' : mach_verify.segprod.Prod} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} {func k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start onPath first prev sub =
      ok (.Ok o, p', ar', sp', onPath', first', prev', sub'))
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func) : p'.resolver_pos = pos := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  obtain ⟨ib, hib, h⟩ := (bind_eq_ok _ _ _).mp h
  have hne_bif : ¬ (func = ib) := by
    intro heq; subst heq
    unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at hib
    unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf
    have e1 := Result.ok_injective hib
    have e2 := Result.ok_injective hf
    rw [← e1] at e2
    cases e2
  rw [ite_eq_right hne_bif] at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at hi1
  have ei1 := Result.ok_injective hi1
  subst ei1
  rw [ite_eq_left rfl] at h
  -- After `const_before` returns `some k`, every branch starts with `resolver_pos := pos` and preserves it.
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨oc, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases oc with
  | none => cases ok_fst h
  | some val =>
    dsimp only at h
    obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨m, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨f, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have hres : Kr False pos { p with resolved := some (m, f, n), resolver_pos := pos } p' := by
      kr_auto
      have e := ok_snd h
      subst e
      exact packed_export_call_kr hx
    exact hres.rp.resolve_right fun x => x.1

/-- **A call keeps `HandlerResAt` to the next op.** -/
theorem Call.hr_succ (c : Call mf sigs atoms) (hri : HandlerResAt mf c.pos.val c.pB)
    {o : mach_verify.segprod.Op} (hr : c.r = .Ok o) (hne : o ≠ .Done) :
    HandlerResAt mf (c.pos.val + 1) c.pA := by
  have hat := c.atOp
  have hrest : Rest c.pB c.pA := (one_op_ext c.eq).rest
  refine ⟨fun a v q rop _ hq hro ha hrh => ?_, fun l q a v rop _ hq hm hro ha hrh => ?_⟩
  · have hq' : q = c.pos := UScalar.eq_of_val_eq (by omega)
    subst hq'
    rw [hat] at ha
    have hop := Option.some.inj ha
    have e := c.eq
    rw [hr, hop] at e
    rcases hro with ⟨f, k, hf, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact congrArg UScalar.val (one_op_callFunc_packed_rp e hf)
    · exact congrArg UScalar.val (one_op_applyMfa_handler_rp e
        (resolver_handler_call_at_congr hrest hrh))
    · exact congrArg UScalar.val (one_op_applyFun_rp e hne)
  · have hp : c.pos.val = q.val + 1 := by omega
    have hop : c.op = .CmpRI a v := by
      have h' := hat
      rw [hp, hm] at h'
      exact (Option.some.inj h').symm
    have hrhB := resolver_handler_call_at_congr hrest hrh
    have h1 := hri.1 a v q rop (by rw [hat, hop]) hp hro ha hrhB
    have kr := (one_op_kr c.eq fun r n e => by (rw [hop] at e; cases e)).rp
    rcases kr with erp | ⟨ho, -⟩
    · rw [erp]; exact h1
    · rcases ho with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> (rw [hop] at e; cases e)

/-- **A call keeps `HandlerResAt` to where its `Goto` goes.** -/
theorem Call.hr_goto (c : Call mf sigs atoms) (hri : HandlerResAt mf c.pos.val c.pB) (lab : LabOk mf c.pB)
    {q : Usize} (hr : c.r = .Ok (.Goto q)) : HandlerResAt mf q.val c.pA := by
  rcases c.goto_next hr with e | ⟨l, e⟩
  · rw [e]; exact c.hr_succ hri hr (by intro h; cases h)
  · rw [e]; exact (free_labelAt lab l _).2

/-- **A call keeps `CallIndAt` to the next op.** -/
theorem Call.ci_succ (c : Call mf sigs atoms) (ci : CallIndAt mf c.pos.val c.pB)
    {o : mach_verify.segprod.Op} (hr : c.r = .Ok o) : CallIndAt mf (c.pos.val + 1) c.pA := by
  have hat := c.atOp
  refine ⟨fun a v q r n _ hq hc => ?_, fun cc l q r n a v _ hq hc hm => ?_⟩
  · have hq' : q = c.pos.val := by omega
    subst hq'
    rw [hat] at hc
    have hop := Option.some.inj hc
    have e := c.eq
    rw [hop] at e
    rcases one_op_callInd e with ⟨⟨er, h⟩, -⟩ | ⟨hl, -⟩
    · rw [hr] at h; cases h
    · rw [hl]
  · have hp : c.pos.val = q + 1 := by omega
    have hop : c.op = .CmpRI a v := by
      have h' := hat
      rw [hp, hm] at h'
      exact (Option.some.inj h').symm
    have h1 := ci.1 a v q r n (by rw [hat, hop]) hp hc
    rw [(one_op_kr c.eq fun r n e => by (rw [hop] at e; cases e)).ci]
    exact h1

/-- **A call keeps `CallIndAt` to where its `Goto` goes.** -/
theorem Call.ci_goto (c : Call mf sigs atoms) (ci : CallIndAt mf c.pos.val c.pB) (lab : LabOk mf c.pB)
    {q : Usize} (hr : c.r = .Ok (.Goto q)) : CallIndAt mf q.val c.pA := by
  rcases c.goto_next hr with e | ⟨l, e⟩
  · rw [e]; exact c.ci_succ ci hr
  · rw [e]; exact (free_labelAt lab l _).1

end BeamcProofs.CertCheck.SegprodTrace
