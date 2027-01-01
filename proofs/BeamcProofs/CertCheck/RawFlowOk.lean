import BeamcCore.CertCheck.Funs
import BeamcProofs.CertCheck.RawFlowSound
import BeamcProofs.CertCheck.SubstMemo
import BeamcProofs.CertCheck.Tactics

/-!
# `raw_flow_ok` is sound (EXC-RAW)

`raw_vals f` marks every `GetException`'s third result and only values it reaches (`raw_vals_spec`), and
what `raw_flow_ok` accepts with that array is a `RawFlow` (`rawFlow_of_ok`).
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2000000

namespace BeamcProofs.CertCheck.RawFlowOk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok push_ok add1_ok deref_val)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok)
open BeamcProofs.SsaSym.Ext (RawId RawFlow EdgeArgs termReads symOperands)
open BeamcProofs.CertCheck.RawFlowSound
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierInstructionUses verifierTerminatorUses
  verifierInstructionUses_eq verifier_append_operands)

abbrev Fn := BeamcCore.Opt.ssa.SsaFunction
abbrev V := BeamcCore.Opt.ssa.ValId
abbrev Ins := BeamcCore.Opt.ssa.SsaInstr
abbrev Trm := BeamcCore.Opt.ssa.SsaTerm
abbrev Edge := Std.U32 × alloc.vec.Vec V

/-- The array marks `v`. -/
def Marked (xs : List Bool) (v : V) : Prop := xs[v.val]? = some true

theorem cast_val {u : U32} {i : Usize} (h : lift (UScalar.cast .Usize u) = ok i) : i.val = u.val := by
  rw [← Result.ok_injective h]
  exact BeamcProofs.Ssa.cast_usize u

theorem vec_ge {α : Type} {v : alloc.vec.Vec α} {i : Usize} (h : ¬ i < alloc.vec.Vec.len v) :
    v.val.length ≤ i.val := by
  have h : ¬ i.val < (alloc.vec.Vec.len v).val := h
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h
  omega

theorem slice_ge {α : Type} {v : Slice α} {i : Usize} (h : ¬ i < Slice.len v) : v.val.length ≤ i.val := by
  have h : ¬ i.val < (Slice.len v).val := h
  simp only [Slice.len_val, Slice.length] at h
  omega

/-! ## Reading the array -/

theorem is_raw_iff {raw : Slice Bool} {v : V} {b : Bool} (h : certcheck_mach.is_raw raw v = ok b) :
    b = true ↔ Marked raw.val v := by
  unfold certcheck_mach.is_raw at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei := cast_val hi
  try dsimp only at h
  unfold Marked
  rw [← ei]
  split at h
  · obtain ⟨hlt, e⟩ := sidx_ok _ _ _ h
    rw [List.getElem?_eq_getElem hlt, e, Option.some.injEq]
  · rename_i hge
    have e : false = b := Result.ok_injective h
    rw [List.getElem?_eq_none (slice_ge hge), ← e]
    exact iff_of_false (by decide) nofun

/-- A loop that ands one check per index: accepted, every index passed. -/
theorem all_loop {P : Nat → Prop} {n : Nat} {body : Bool × Usize → Result (ControlFlow (Bool × Usize) Bool)}
    (hc : ∀ a i b j, body (a, i) = ok (cont (b, j)) → j.val = i.val + 1 ∧ (b = true → a = true ∧ P i.val))
    (hd : ∀ a i r, body (a, i) = ok (done r) → r = true → a = true ∧ n ≤ i.val)
    {a : Bool} {i : Usize} (h : loop body (a, i) = ok true) :
    a = true ∧ ∀ k, i.val ≤ k → k < n → P k := by
  refine (loop_success body
    (fun y => y.1 = true → a = true ∧ ∀ k, i.val ≤ k → k < y.2.val → P k)
    (fun r => r = true → a = true ∧ ∀ k, i.val ≤ k → k < n → P k) ?_ ?_ _ _
    (fun h => ⟨h, fun k h1 h2 => absurd h2 (by simpa using h1)⟩) h) rfl
  · rintro ⟨x, i1⟩ ⟨y, i2⟩ inv step hy
    obtain ⟨e, hp⟩ := hc _ _ _ _ step
    obtain ⟨hx, p⟩ := hp hy
    obtain ⟨ha, all⟩ := inv hx
    refine ⟨ha, fun k h1 h2 => ?_⟩
    have h2 : k < i2.val := h2
    rcases Nat.lt_or_ge k i1.val with lt | ge
    · exact all k h1 lt
    · obtain rfl : k = i1.val := by omega
      exact p
  · rintro ⟨x, i1⟩ r inv step hr
    obtain ⟨hx, hn⟩ := hd _ _ _ step hr
    obtain ⟨ha, all⟩ := inv hx
    exact ⟨ha, fun k h1 h2 => all k h1 (Nat.lt_of_lt_of_le h2 hn)⟩

theorem none_raw_spec {vs : Slice V} {start : Usize} {raw : Slice Bool}
    (h : certcheck_mach.none_raw vs start raw = ok true) :
    ∀ (k : Nat) (v : V), start.val ≤ k → vs.val[k]? = some v → ¬ Marked raw.val v := by
  unfold certcheck_mach.none_raw certcheck_mach.none_raw_loop at h
  have all := (all_loop (P := fun k => ∀ v, vs.val[k]? = some v → ¬ Marked raw.val v) (n := vs.val.length)
    ?hc1 ?hd1 h).2
  case hc1 =>
    intro a i b j step
    dsimp only at step
    unfold certcheck_mach.none_raw_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as vi with hv
      peel_bind step as r with hr
      peel_bind step as ok2 with h2
      peel_bind step as i2 with hi
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      refine ⟨by rw [← e2]; exact add1_ok _ _ hi, fun hb => ?_⟩
      rw [← e1] at hb
      subst hb
      cases r with
      | true => exact absurd (Result.ok_injective (show ok false = ok true from h2)) (by decide)
      | false =>
        refine ⟨Result.ok_injective (show ok a = ok true from h2), fun v hv' m => ?_⟩
        obtain ⟨hlt, ev⟩ := sidx_ok _ _ _ hv
        rw [List.getElem?_eq_getElem hlt, ← ev] at hv'
        rw [← Option.some.inj hv'] at m
        exact absurd ((is_raw_iff hr).mpr m) (by decide)
    · ok_inj step
  case hd1 =>
    intro a i r step hr
    dsimp only at step
    unfold certcheck_mach.none_raw_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      exact ⟨step.trans hr, slice_ge hge⟩
  · intro k v hk hv
    exact all k hk (List.getElem?_eq_some_iff.mp hv).1 v hv

theorem none_raw_mem {vs : Slice V} {raw : Slice Bool} (h : certcheck_mach.none_raw vs 0#usize raw = ok true) :
    ∀ v ∈ vs.val, ¬ Marked raw.val v := by
  intro v hv
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hv
  exact none_raw_spec h k v (by simp) hk

/-! ## What the marking loops keep -/

/-- From `a` to `b` marks are only added, and only on ids a raw trace reaches. -/
structure Grow (f : Fn) (a b : List Bool) : Prop where
  len : b.length = a.length
  mono : ∀ v : V, Marked a v → Marked b v
  sound : (∀ v : V, Marked a v → RawId f v) → ∀ v : V, Marked b v → RawId f v

theorem Grow.refl (f : Fn) (a : List Bool) : Grow f a a := ⟨rfl, fun _ h => h, fun h => h⟩

theorem Grow.trans {f : Fn} {a b c : List Bool} (h : Grow f a b) (k : Grow f b c) : Grow f a c :=
  ⟨k.len.trans h.len, fun v m => k.mono v (h.mono v m), fun s => k.sound (h.sound s)⟩

theorem marked_set {a : List Bool} {v : V} (h : v.val < a.length) : Marked (a.set v.val true) v := by
  unfold Marked
  rw [List.getElem?_set_self h]

theorem Grow.set {f : Fn} {a : List Bool} {v : V} (h : v.val < a.length)
    (r : (∀ u : V, Marked a u → RawId f u) → RawId f v) : Grow f a (a.set v.val true) where
  len := by simp
  mono u hu := by
    by_cases e : v.val = u.val
    · obtain rfl : v = u := UScalar.eq_of_val_eq e
      exact marked_set h
    · unfold Marked
      rw [List.getElem?_set_ne e]
      exact hu
  sound s u hu := by
    by_cases e : v.val = u.val
    · obtain rfl : v = u := UScalar.eq_of_val_eq e
      exact r s
    · unfold Marked at hu
      rw [List.getElem?_set_ne e] at hu
      exact s u hu

/-- `ins`'s raw trace, if it defines one below `n`, is marked. -/
def Got (n : Nat) (ins : Ins) (xs : List Bool) : Prop :=
  ∀ ds ar x (v : V), ins = .Prim ds .GetException ar x → ds.val[2]? = some v → v.val < n → Marked xs v

theorem Got.mono {f : Fn} {n : Nat} {ins : Ins} {a b : List Bool} (h : Got n ins a) (g : Grow f a b) :
    Got n ins b := fun ds ar x v e hv hn => g.mono v (h ds ar x v e hv hn)

theorem raw_def_spec {f : Fn} {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : blk ∈ f.blocks.val) {ins : Ins}
    (hi : ins ∈ blk.instrs.val) {raw raw' : alloc.vec.Vec Bool}
    (h : certcheck_mach.raw_def ins raw = ok raw') :
    Grow f raw.val raw'.val ∧ Got raw.val.length ins raw'.val := by
  have other : ok raw = ok raw' → (∀ ds ar x, ins ≠ .Prim ds .GetException ar x) →
      Grow f raw.val raw'.val ∧ Got raw.val.length ins raw'.val := by
    intro e ne
    obtain rfl := Result.ok_injective e
    exact ⟨.refl f _, fun ds ar x _ e' => absurd e' (ne ds ar x)⟩
  unfold certcheck_mach.raw_def at h
  cases ins with
  | Prim ds op ar x =>
    cases op with
    | GetException =>
      try dsimp only at h
      split at h
      · peel_bind h as vi with hv
        peel_bind h as i1 with h1
        have gv : ds.val[2]? = some vi := by
          obtain ⟨h2, ev⟩ := vidx_ok _ _ _ hv
          have := List.getElem?_eq_getElem h2
          rw [← ev] at this
          simpa using this
        have thatVi : ∀ ds' ar' x' (v : V), (.Prim ds .GetException ar x : Ins) = .Prim ds' .GetException ar' x' →
            ds'.val[2]? = some v → v = vi := by
          intro ds' ar' x' v e hv'
          cases e
          exact Option.some.inj (hv'.symm.trans gv)
        split at h
        · peel_bind h as i3 with h3
          peel_bind h as ⟨_, back⟩ with hm
          obtain ⟨hlt, hset⟩ := vec_index_mut_ok hm
          have hset : (back true).val = raw.val.set i3.val true := hset true
          rw [cast_val h3] at hlt hset
          rw [← Result.ok_injective h, hset]
          refine ⟨.set hlt fun _ => .get hb hi gv, fun ds' ar' x' v e hv' _ => ?_⟩
          rw [thatVi ds' ar' x' v e hv']
          exact marked_set hlt
        · rename_i hge
          rw [← Result.ok_injective h]
          refine ⟨.refl f _, fun ds' ar' x' v e hv' hn => ?_⟩
          rw [thatVi ds' ar' x' v e hv', ← cast_val h1] at hn
          exact absurd hn (Nat.not_lt.mpr (vec_ge hge))
      · rename_i hge
        rw [← Result.ok_injective h]
        refine ⟨.refl f _, fun ds' ar' x' v e hv' _ => ?_⟩
        cases e
        have h2 := (List.getElem?_eq_some_iff.mp hv').1
        have hge : ¬ (2#usize : Usize).val < (alloc.vec.Vec.len ds).val := hge
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hge
        exact absurd h2 (by simpa using hge)
    | _ => exact other h (by intro _ _ _ e; cases e)
  | _ => exact other h (by intro _ _ _ e; cases e)

theorem raw_defs_spec {f : Fn} {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : blk ∈ f.blocks.val)
    {raw raw' : alloc.vec.Vec Bool} (h : certcheck_mach.raw_defs blk.instrs.deref raw = ok raw') :
    Grow f raw.val raw'.val ∧ ∀ ins ∈ blk.instrs.val, Got raw.val.length ins raw'.val := by
  unfold certcheck_mach.raw_defs certcheck_mach.raw_defs_loop at h
  have main := loop_success _
    (fun y : alloc.vec.Vec Bool × Usize => Grow f raw.val y.1.val ∧
      ∀ (k : Nat) ins, k < y.2.val → blk.instrs.val[k]? = some ins → Got raw.val.length ins y.1.val)
    (fun r : alloc.vec.Vec Bool => Grow f raw.val r.val ∧
      ∀ (k : Nat) ins, blk.instrs.val[k]? = some ins → Got raw.val.length ins r.val) ?hc2 ?hd2 _ _
    ⟨.refl f _, fun k _ hk => absurd hk (by simp)⟩ h
  case hc2 =>
    rintro ⟨r1, i⟩ ⟨r2, j⟩ ⟨g, all⟩ step
    dsimp only at step g all ⊢
    unfold certcheck_mach.raw_defs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as si with hs
      peel_bind step as r3 with h3
      peel_bind step as i2 with hi
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      rw [← e1, ← e2, add1_ok _ _ hi]
      obtain ⟨hlt, es⟩ := sidx_ok _ _ _ hs
      simp only [deref_val] at hlt es
      have hsi : si ∈ blk.instrs.val := by rw [es]; exact List.getElem_mem hlt
      obtain ⟨g2, got⟩ := raw_def_spec hb hsi h3
      refine ⟨g.trans g2, fun k ins hk hins => ?_⟩
      rcases Nat.lt_or_ge k i.val with lt | ge
      · exact (all k ins lt hins).mono g2
      · obtain rfl : k = i.val := by omega
        rw [List.getElem?_eq_getElem hlt, ← es] at hins
        obtain rfl := Option.some.inj hins
        rw [← g.len]
        exact got
    · ok_inj step
  case hd2 =>
    rintro ⟨r1, i⟩ r ⟨g, all⟩ step
    dsimp only at step g all
    unfold certcheck_mach.raw_defs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      rw [← step]
      have hge := slice_ge hge
      rw [deref_val] at hge
      exact ⟨g, fun k ins hk => all k ins (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 hge) hk⟩
  · refine ⟨main.1, fun ins hi => ?_⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    exact main.2 k ins hk

theorem defs_blocks_spec {f : Fn} {raw raw' : alloc.vec.Vec Bool}
    (h : certcheck_mach.raw_vals_loop0 f.blocks raw 0#usize = ok raw') :
    Grow f raw.val raw'.val ∧
      ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, Got raw.val.length ins raw'.val := by
  unfold certcheck_mach.raw_vals_loop0 at h
  have main := loop_success _
    (fun y : alloc.vec.Vec Bool × Usize => Grow f raw.val y.1.val ∧
      ∀ (k : Nat) blk, k < y.2.val → f.blocks.val[k]? = some blk →
        ∀ ins ∈ blk.instrs.val, Got raw.val.length ins y.1.val)
    (fun r : alloc.vec.Vec Bool => Grow f raw.val r.val ∧
      ∀ (k : Nat) blk, f.blocks.val[k]? = some blk → ∀ ins ∈ blk.instrs.val, Got raw.val.length ins r.val)
    ?hc3 ?hd3 _ _ ⟨.refl f _, fun k _ hk => absurd hk (by simp)⟩ h
  case hc3 =>
    rintro ⟨r1, i⟩ ⟨r2, j⟩ ⟨g, all⟩ step
    dsimp only at step g all ⊢
    unfold certcheck_mach.raw_vals_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as sb with hs
      peel_bind step as r3 with h3
      peel_bind step as i2 with hi
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      rw [← e1, ← e2, add1_ok _ _ hi]
      obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
      have hsb : sb ∈ f.blocks.val := by rw [es]; exact List.getElem_mem hlt
      obtain ⟨g2, got⟩ := raw_defs_spec hsb h3
      refine ⟨g.trans g2, fun k blk hk hblk ins hins => ?_⟩
      rcases Nat.lt_or_ge k i.val with lt | ge
      · exact (all k blk lt hblk ins hins).mono g2
      · obtain rfl : k = i.val := by omega
        rw [List.getElem?_eq_getElem hlt, ← es] at hblk
        obtain rfl := Option.some.inj hblk
        rw [← g.len]
        exact got ins hins
    · ok_inj step
  case hd3 =>
    rintro ⟨r1, i⟩ r ⟨g, all⟩ step
    dsimp only at step g all
    unfold certcheck_mach.raw_vals_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      rw [← step]
      exact ⟨g, fun k blk hk => all k blk (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 (vec_ge hge)) hk⟩
  · refine ⟨main.1, fun blk hb => ?_⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
    exact main.2 k blk hk

/-! ## The edges -/

/-- The edges `term_edges` pushes. -/
def termEdges : Trm → List Edge
  | .Jump t a => [(t, a)]
  | .Branch _ t1 a1 t2 a2 => [(t1, a1), (t2, a2)]
  | .Switch _ _ cases d a => (cases.val.map fun c => (c.target, c.args)) ++ [(d, a)]
  | _ => []

theorem termEdges_iff {t : Trm} {tb : BeamcCore.Opt.ssa.BlockId} {us : List V} :
    EdgeArgs t tb us ↔ ∃ e ∈ termEdges t, e.1 = tb ∧ e.2.val = us := by
  cases t with
  | Jump d a => simp [EdgeArgs, termEdges, eq_comm]
  | Branch c t1 a1 t2 a2 => simp [EdgeArgs, termEdges, eq_comm]
  | Switch v k cases d a =>
    simp only [EdgeArgs, termEdges, List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro (⟨e1, e2⟩ | ⟨c, hc, e1, e2⟩)
      · exact ⟨(d, a), .inr rfl, e1, e2.symm⟩
      · exact ⟨(c.target, c.args), .inl ⟨c, hc, rfl⟩, e1, e2.symm⟩
    · rintro ⟨e, ⟨c, hc, rfl⟩ | rfl, e1, e2⟩
      · exact .inr ⟨c, hc, e1, e2.symm⟩
      · exact .inl ⟨e1, e2.symm⟩
  | _ => simp [EdgeArgs, termEdges]

theorem clone_valid (v : alloc.vec.Vec V) :
    alloc.vec.CloneVec.clone BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone.clone)
      (fun _ _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone.clone v.slice) _ = _
  rw [copied, Std.bind_ok]

theorem case_edges_eq {cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase} {out out' : alloc.vec.Vec Edge}
    (h : certcheck_mach.term_edges_loop cases out 0#usize = ok out') :
    out'.val = out.val ++ cases.val.map fun c => (c.target, c.args) := by
  unfold certcheck_mach.term_edges_loop at h
  refine loop_success _
    (fun y : alloc.vec.Vec Edge × Usize => y.2.val ≤ cases.val.length ∧
      y.1.val = out.val ++ (cases.val.take y.2.val).map fun c => (c.target, c.args))
    (fun r : alloc.vec.Vec Edge => r.val = out.val ++ cases.val.map fun c => (c.target, c.args)) ?_ ?_ _ _
    ⟨by simp, by simp⟩ h
  · rintro ⟨o1, k⟩ ⟨o2, j⟩ ⟨_, eo⟩ step
    dsimp only at step eo ⊢
    unfold certcheck_mach.term_edges_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as sc with hs
      peel_bind step as v with hv
      peel_bind step as o3 with h3
      peel_bind step as k1 with hk
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
      obtain rfl := Result.ok_injective ((clone_valid _).symm.trans hv)
      rw [← e1, ← e2, add1_ok _ _ hk, push_ok _ _ _ h3, eo, List.take_succ_eq_append_getElem hlt, ← es]
      exact ⟨hlt, by simp⟩
    · ok_inj step
  · rintro ⟨o1, k⟩ r ⟨_, eo⟩ step
    dsimp only at step eo
    unfold certcheck_mach.term_edges_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      rw [← step, eo, List.take_of_length_le (vec_ge hge)]

theorem term_edges_eq {t : Trm} {out out' : alloc.vec.Vec Edge}
    (h : certcheck_mach.term_edges t out = ok out') : out'.val = out.val ++ termEdges t := by
  have none_ : ok out = ok out' → out'.val = out.val ++ [] := by
    intro e
    rw [Result.ok_injective e, List.append_nil]
  unfold certcheck_mach.term_edges at h
  cases t with
  | Jump d a =>
    try dsimp only at h
    peel_bind h as v with hv
    obtain rfl := Result.ok_injective ((clone_valid _).symm.trans hv)
    exact push_ok _ _ _ h
  | Branch c t1 a1 t2 a2 =>
    try dsimp only at h
    peel_bind h as v with hv
    peel_bind h as o1 with h1
    peel_bind h as v1 with hv1
    obtain rfl := Result.ok_injective ((clone_valid _).symm.trans hv)
    obtain rfl := Result.ok_injective ((clone_valid _).symm.trans hv1)
    rw [push_ok _ _ _ h, push_ok _ _ _ h1, List.append_assoc]
    rfl
  | Switch v k cases d a =>
    try dsimp only at h
    peel_bind h as o1 with h1
    peel_bind h as v1 with hv1
    obtain rfl := Result.ok_injective ((clone_valid _).symm.trans hv1)
    rw [push_ok _ _ _ h, case_edges_eq h1, List.append_assoc]
    rfl
  | _ => exact none_ h

theorem arg_edges_eq {f : Fn} {edges : alloc.vec.Vec Edge} (h : certcheck_mach.arg_edges f = ok edges) :
    edges.val = f.blocks.val.flatMap fun b => termEdges b.term := by
  unfold certcheck_mach.arg_edges certcheck_mach.arg_edges_loop at h
  refine loop_success _
    (fun y : alloc.vec.Vec Edge × Usize => y.2.val ≤ f.blocks.val.length ∧
      y.1.val = (f.blocks.val.take y.2.val).flatMap fun b => termEdges b.term)
    (fun r : alloc.vec.Vec Edge => r.val = f.blocks.val.flatMap fun b => termEdges b.term) ?_ ?_ _ _
    ⟨by simp, by simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from]⟩ h
  · rintro ⟨o1, k⟩ ⟨o2, j⟩ ⟨_, eo⟩ step
    dsimp only at step eo ⊢
    unfold certcheck_mach.arg_edges_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as sb with hs
      peel_bind step as o3 with h3
      peel_bind step as k1 with hk
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
      rw [← e1, ← e2, add1_ok _ _ hk, term_edges_eq h3, eo, List.take_succ_eq_append_getElem hlt, ← es]
      exact ⟨hlt, by simp⟩
    · ok_inj step
  · rintro ⟨o1, k⟩ r ⟨_, eo⟩ step
    dsimp only at step eo
    unfold certcheck_mach.arg_edges_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      rw [← step, eo, List.take_of_length_le (vec_ge hge)]

/-- `e` is an edge of `f`. -/
def IsEdge (f : Fn) (e : Edge) : Prop := ∃ blk ∈ f.blocks.val, EdgeArgs blk.term e.1 e.2.val

theorem arg_edges_sound {f : Fn} {edges : alloc.vec.Vec Edge} (h : certcheck_mach.arg_edges f = ok edges) :
    ∀ e ∈ edges.val, IsEdge f e := by
  intro e he
  rw [arg_edges_eq h] at he
  obtain ⟨blk, hb, he⟩ := List.mem_flatMap.mp he
  exact ⟨blk, hb, termEdges_iff.mpr ⟨e, he, rfl, rfl⟩⟩

theorem arg_edges_full {f : Fn} {edges : alloc.vec.Vec Edge} (h : certcheck_mach.arg_edges f = ok edges)
    {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : blk ∈ f.blocks.val) {tb : BeamcCore.Opt.ssa.BlockId} {us : List V}
    (he : EdgeArgs blk.term tb us) : ∃ e ∈ edges.val, e.1 = tb ∧ e.2.val = us := by
  obtain ⟨e, he, h1, h2⟩ := termEdges_iff.mp he
  exact ⟨e, by rw [arg_edges_eq h]; exact List.mem_flatMap.mpr ⟨blk, hb, he⟩, h1, h2⟩

/-! ## The closure along edges -/

theorem raw_pass_grow {f : Fn} {e : Edge} (he : IsEdge f e) {raw raw' : alloc.vec.Vec Bool} {b : Bool}
    (h : certcheck_mach.raw_pass f e raw = ok (b, raw')) : Grow f raw.val raw'.val := by
  obtain ⟨blk, hb, he⟩ := he
  obtain ⟨t, us⟩ := e
  unfold certcheck_mach.raw_pass at h
  try dsimp only at h he
  peel_bind h as i1 with h1
  split at h
  · peel_bind h as i3 with h3
    peel_bind h as tblk with ht
    have gt : f.blocks.val[t.val]? = some tblk := by
      obtain ⟨hlt, et⟩ := vidx_ok _ _ _ ht
      rw [← cast_val h3, List.getElem?_eq_getElem hlt, ← et]
    unfold certcheck_mach.raw_pass_loop at h
    refine loop_success _ (fun y : alloc.vec.Vec Bool × Bool × Usize => Grow f raw.val y.1.val)
      (fun r : Bool × alloc.vec.Vec Bool => Grow f raw.val r.2.val) ?_ ?_ _ _ (.refl f _) h
    · rintro ⟨r1, g1, i⟩ ⟨r2, g2, j⟩ inv step
      dsimp only at step inv ⊢
      unfold certcheck_mach.raw_pass_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · peel_bind step as vp with hvp
          peel_bind step as p with hp
          peel_bind step as vu with hvu
          peel_bind step as m with hm
          peel_bind step as ⟨r3, g3⟩ with h3
          peel_bind step as i2 with hi
          ok_inj step
          rw [← step.1]
          refine inv.trans ?_
          split at h3
          · rename_i hm1
            try dsimp only at h3
            split at h3
            · peel_bind h3 as b1 with hb1
              split at h3
              · ok_inj h3
                rw [← h3.1]
                exact .refl f _
              · peel_bind h3 as ⟨_, back⟩ with hback
                change ok (back true, true) = ok (r3, g3) at h3
                ok_inj h3
                obtain ⟨hlt, hset⟩ := vec_index_mut_ok hback
                have hset : (back true).val = r1.val.set p.val true := hset true
                rw [← h3.1, hset, cast_val hp]
                rw [cast_val hp] at hlt
                refine .set hlt fun s => ?_
                have mu := (is_raw_iff hm).mp hm1
                rw [deref_val] at mu
                obtain ⟨lp, ep⟩ := vidx_ok _ _ _ hvp
                obtain ⟨lu, eu⟩ := vidx_ok _ _ _ hvu
                exact .param hb he gt (q := i.val) (by rw [List.getElem?_eq_getElem lu, ← eu])
                  (by rw [List.getElem?_eq_getElem lp, ← ep]) (s _ mu)
            · ok_inj h3
              rw [← h3.1]
              exact .refl f _
          · ok_inj h3
            rw [← h3.1]
            exact .refl f _
        · ok_inj step
      · ok_inj step
    · rintro ⟨r1, g1, i⟩ ⟨g, r⟩ inv step
      dsimp only at step inv ⊢
      unfold certcheck_mach.raw_pass_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · peel_bind step
          peel_bind step
          peel_bind step
          peel_bind step
          peel_bind step as ⟨_, _⟩
          peel_bind step
          ok_inj step
        · ok_inj step
          rw [← step.2]
          exact inv
      · ok_inj step
        rw [← step.2]
        exact inv
  · ok_inj h
    rw [← h.2]
    exact .refl f _

theorem pass_all_grow {f : Fn} {edges : alloc.vec.Vec Edge} (he : ∀ e ∈ edges.val, IsEdge f e)
    {raw raw' : alloc.vec.Vec Bool} {g g' : Bool} {i : Usize}
    (h : certcheck_mach.raw_vals_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types raw edges g i = ok (raw', g')) : Grow f raw.val raw'.val := by
  unfold certcheck_mach.raw_vals_loop1_loop0 at h
  refine loop_success _ (fun y : alloc.vec.Vec Bool × Bool × Usize => Grow f raw.val y.1.val)
    (fun r : alloc.vec.Vec Bool × Bool => Grow f raw.val r.1.val) ?_ ?_ _ _ (.refl f _) h
  · rintro ⟨r1, g1, i⟩ ⟨r2, g2, j⟩ inv step
    dsimp only at step inv ⊢
    unfold certcheck_mach.raw_vals_loop1_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as p with hp
      peel_bind step as ⟨b, r3⟩ with h3
      peel_bind step
      peel_bind step
      ok_inj step
      rw [← step.1]
      obtain ⟨hlt, ep⟩ := vidx_ok _ _ _ hp
      exact inv.trans (raw_pass_grow (he p (by rw [ep]; exact List.getElem_mem hlt)) h3)
    · ok_inj step
  · rintro ⟨r1, g1, i⟩ ⟨r, g⟩ inv step
    dsimp only at step inv ⊢
    unfold certcheck_mach.raw_vals_loop1_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step as ⟨_, _⟩
      peel_bind step
      peel_bind step
      ok_inj step
    · ok_inj step
      rw [← step.1]
      exact inv

theorem close_grow {f : Fn} {edges : alloc.vec.Vec Edge} (he : ∀ e ∈ edges.val, IsEdge f e)
    {raw raw' : alloc.vec.Vec Bool} {g : Bool}
    (h : certcheck_mach.raw_vals_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types raw edges g = ok raw') : Grow f raw.val raw'.val := by
  unfold certcheck_mach.raw_vals_loop1 at h
  refine loop_success _ (fun y : alloc.vec.Vec Bool × Bool => Grow f raw.val y.1.val)
    (fun r : alloc.vec.Vec Bool => Grow f raw.val r.val) ?_ ?_ _ _ (.refl f _) h
  · rintro ⟨r1, g1⟩ ⟨r2, g2⟩ inv step
    dsimp only at step inv ⊢
    unfold certcheck_mach.raw_vals_loop1.body at step
    try dsimp only at step
    split at step
    · peel_bind step as ⟨r3, g3⟩ with h3
      change ok (cont (r3, g3)) = ok (cont (r2, g2)) at step
      ok_inj step
      rw [← step.1]
      exact inv.trans (pass_all_grow he h3)
    · ok_inj step
  · rintro ⟨r1, g1⟩ r inv step
    dsimp only at step inv
    unfold certcheck_mach.raw_vals_loop1.body at step
    try dsimp only at step
    split at step
    · peel_bind step as ⟨r3, g3⟩
      change ok (cont (r3, g3)) = ok (done r) at step
      ok_inj step
    · ok_inj step
      rw [← step]
      exact inv

theorem resize_new_false {n : Usize} {v : alloc.vec.Vec Bool}
    (ran : alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n false = ok v) :
    v.val = List.replicate n.val false := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) n false rfl
  rw [ran] at spec
  simpa [List.resize] using (WP.spec_ok v).mp spec

/-- **`raw_vals`**: every `GetException`'s third result is marked, and only ids a raw trace reaches are. -/
theorem raw_vals_spec {f : Fn} {raw : alloc.vec.Vec Bool} (h : certcheck_mach.raw_vals f = ok raw) :
    (∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, Got f.val_types.val.length ins raw.val) ∧
      ∀ v : V, Marked raw.val v → RawId f v := by
  unfold certcheck_mach.raw_vals at h
  try dsimp only at h
  peel_bind h as r0 with h0
  peel_bind h as r1 with h1
  peel_bind h as b with hb
  have e0 := resize_new_false h0
  have len0 : r0.val.length = f.val_types.val.length := by
    rw [e0, List.length_replicate]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  have none0 : ∀ v : V, Marked r0.val v → RawId f v := by
    intro v m
    unfold Marked at m
    rw [e0, List.getElem?_replicate] at m
    split at m
    · exact absurd (Option.some.inj m) (by decide)
    · cases m
  obtain ⟨g1, got⟩ := defs_blocks_spec h1
  rw [len0] at got
  split at h
  · peel_bind h as edges with he
    have g2 := close_grow (arg_edges_sound he) h
    exact ⟨fun blk hb ins hi => (got blk hb ins hi).mono g2, (g1.trans g2).sound none0⟩
  · rw [← Result.ok_injective h]
    exact ⟨got, g1.sound none0⟩

/-! ## The checks -/

theorem raw_edge_ok_spec {f : Fn} {e : Edge} {raw : Slice Bool} (h : certcheck_mach.raw_edge_ok f e raw = ok true)
    {tblk : BeamcCore.Opt.ssa.SsaBlock} (ht : f.blocks.val[e.1.val]? = some tblk) :
    ∀ (q : Nat) (u p : V), e.2.val[q]? = some u → tblk.params.val[q]? = some p →
      (Marked raw.val u ↔ Marked raw.val p) := by
  obtain ⟨t, us⟩ := e
  unfold certcheck_mach.raw_edge_ok at h
  try dsimp only at h ht ⊢
  peel_bind h as i1 with h1
  split at h
  · peel_bind h as i3 with h3
    peel_bind h as sb with hs
    obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
    rw [← cast_val h3, List.getElem?_eq_getElem hlt, ← es] at ht
    obtain rfl := Option.some.inj ht
    unfold certcheck_mach.raw_edge_ok_loop at h
    have all := (all_loop (P := fun k => ∀ (u p : V), us.val[k]? = some u → sb.params.val[k]? = some p →
      (Marked raw.val u ↔ Marked raw.val p)) (n := sb.params.val.length) ?hc4 ?hd4 h).2
    case hc4 =>
      intro a i b j step
      dsimp only at step
      unfold certcheck_mach.raw_edge_ok_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · rename_i ha
          peel_bind step as vp with hvp
          peel_bind step as bp with hbp
          peel_bind step as vu with hvu
          peel_bind step as bu with hbu
          peel_bind step as i2 with hi
          ok_inj step
          obtain ⟨e1, e2⟩ := step
          refine ⟨by rw [← e2]; exact add1_ok _ _ hi, fun hb => ⟨ha, fun u p hu hp => ?_⟩⟩
          rw [← e1] at hb
          have same : bp = bu := of_decide_eq_true hb
          obtain ⟨lp, ep⟩ := vidx_ok _ _ _ hvp
          obtain ⟨lu, eu⟩ := vidx_ok _ _ _ hvu
          rw [List.getElem?_eq_getElem lp, ← ep] at hp
          rw [List.getElem?_eq_getElem lu, ← eu] at hu
          obtain rfl := Option.some.inj hp
          obtain rfl := Option.some.inj hu
          rw [← is_raw_iff hbu, ← is_raw_iff hbp, same]
        · ok_inj step
      · ok_inj step
    case hd4 =>
      intro a i r step hr
      dsimp only at step
      unfold certcheck_mach.raw_edge_ok_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · peel_bind step
          peel_bind step
          peel_bind step
          peel_bind step
          peel_bind step
          ok_inj step
        · rename_i ha
          ok_inj step
          exact absurd (step.trans hr) ha
      · rename_i hge
        ok_inj step
        exact ⟨step.trans hr, vec_ge hge⟩
    · intro q u p hu hp
      exact all q (by simp) (List.getElem?_eq_some_iff.mp hp).1 u p hu hp
  · exact absurd (Result.ok_injective h) (by decide)

theorem raw_instr_ok_spec {f : Fn} {ins : Ins} {raw : Slice Bool} (h : certcheck_mach.raw_instr_ok f ins raw = ok true)
    (ne : ∀ d a x, ins ≠ .Prim d .ReRaise a x) : ∀ u ∈ symOperands ins, ¬ Marked raw.val u := by
  have key : (do
      let us ← BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new V)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw) = ok true → ∀ u ∈ symOperands ins, ¬ Marked raw.val u := by
    intro h
    peel_bind h as us with hus
    intro u hu
    refine none_raw_mem h u ?_
    rw [deref_val, verifierInstructionUses_eq (instruction := ins) hus, ← symOperands_uses]
    exact hu
  unfold certcheck_mach.raw_instr_ok at h
  cases ins with
  | Prim d op a x =>
    cases op with
    | ReRaise => exact absurd rfl (ne d a x)
    | UpdateRecord size idxs _ =>
      dsimp only at h
      peel_bind h as i2 with hi2
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      peel_bind h as b with hb
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      peel_bind h as b1 with hb1
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      intro u hu
      refine none_raw_mem h u ?_
      rw [deref_val]
      simpa [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu
    | BsCreateBin _ _ =>
      dsimp only at h
      peel_bind h as b0 with hb0
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      peel_bind h as b1 with hb1
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      intro u hu
      refine none_raw_mem h u ?_
      rw [deref_val]
      simpa [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu
    | Raise cls =>
      dsimp only at h
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      rename_i hlen
      peel_bind h as r with hr
      peel_bind h as b with hb
      split at h
      swap
      · exact absurd (Result.ok_injective h) (by decide)
      have l1 : a.val.length = 1 := by
        have e := congrArg UScalar.val hlen
        simpa using e
      obtain ⟨r', e⟩ := List.length_eq_one_iff.mp l1
      intro u hu
      have hu' : u = r' := by
        simp only [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, e, List.mem_singleton] at hu
        exact hu
      subst hu'
      refine none_raw_spec h 0 u (by simp) ?_
      rw [deref_val, e]; rfl
    | _ => exact key h
  | _ => exact key h

theorem is_term_spec {f : Fn} {v : V} (h : certcheck_mach.is_term f v = ok true) :
    BeamcProofs.SsaSym.TyIs f v .Term := by
  unfold certcheck_mach.is_term at h
  peel_bind h as i with hi
  have ei := cast_val hi
  try dsimp only at h
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  peel_bind h as vt with hv
  obtain ⟨hlt, ev⟩ := vidx_ok _ _ _ hv
  have e : vt = .Term := by
    cases vt with
    | Term => rfl
    | _ => exact absurd (Result.ok_injective h) (by decide)
  show f.val_types.val[v.val]? = some .Term
  rw [← ei, List.getElem?_eq_getElem hlt, ← ev, e]

theorem raise_terms_spec {f : Fn} {args : Slice V} (h : certcheck_mach.raise_terms f args = ok true)
    {t r : V} (e : args.val = [t, r]) :
    BeamcProofs.SsaSym.TyIs f t .Term ∧ BeamcProofs.SsaSym.TyIs f r .Term := by
  unfold certcheck_mach.raise_terms at h
  peel_bind h as t' with ht
  peel_bind h as b with hb
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt
  peel_bind h as r' with hr
  obtain ⟨_, et⟩ := sidx_ok _ _ _ ht
  obtain ⟨_, er⟩ := sidx_ok _ _ _ hr
  have e0 : t' = t := by simpa [e] using et
  have e1 : r' = r := by simpa [e] using er
  rw [hbt, e0] at hb
  rw [e1] at h
  exact ⟨is_term_spec hb, is_term_spec h⟩

/-- **What `ReRaise` may read**: a marked value, then one that is not, both terms. -/
theorem raw_reraise_spec {f : Fn} {d a : alloc.vec.Vec V} {x : Option BeamcCore.Opt.ssa.BlockId} {raw : Slice Bool}
    (h : certcheck_mach.raw_instr_ok f (.Prim d .ReRaise a x) raw = ok true) :
    ∃ t r, a.val = [t, r] ∧ Marked raw.val t ∧ ¬ Marked raw.val r ∧
      BeamcProofs.SsaSym.TyIs f t .Term ∧ BeamcProofs.SsaSym.TyIs f r .Term := by
  unfold certcheck_mach.raw_instr_ok at h
  dsimp only at h
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hlen
  peel_bind h as t with ht
  peel_bind h as b with hb
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt
  peel_bind h as b1 with hb1
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt1
  rw [hbt1] at hb1
  have l2 : a.val.length = 2 := by
    have e := congrArg UScalar.val hlen
    simpa using e
  obtain ⟨hlt, et⟩ := vidx_ok _ _ _ ht
  obtain ⟨t', r, e⟩ := List.length_eq_two.mp l2
  have e0 : t = t' := by simpa [e] using et
  subst e0
  refine ⟨t, r, e, (is_raw_iff hb).mp hbt, none_raw_spec h 1 r (by simp) ?_,
    raise_terms_spec hb1 (by rw [deref_val, e])⟩
  rw [deref_val, e]
  rfl

theorem all_terms_spec {f : Fn} {args : Slice V} (h : certcheck_mach.all_terms f args = ok true) :
    BeamcProofs.SsaSym.AllTy f args.val .Term := by
  unfold certcheck_mach.all_terms certcheck_mach.all_terms_loop at h
  have main := loop_success (fun i => certcheck_mach.all_terms_loop.body f args i)
    (fun i => ∀ k, k < i.val → ∀ v, args.val[k]? = some v → BeamcProofs.SsaSym.TyIs f v .Term)
    (fun r => r = true → ∀ k, k < args.val.length → ∀ v, args.val[k]? = some v → BeamcProofs.SsaSym.TyIs f v .Term)
    ?_ ?_ 0#usize true (fun k hk => absurd hk (by simp)) h rfl
  · intro u hu
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hu
    exact main k (List.getElem?_eq_some_iff.mp hk).1 u hk
  · intro i j inv step
    unfold certcheck_mach.all_terms_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as vi with hvi
      peel_bind step as b with hb
      split at step
      · rename_i hbt
        peel_bind step as i2 with hi2
        ok_inj step
        subst step
        intro k hk v hv
        have ei2 : i2.val = i.val + 1 := add1_ok _ _ hi2
        rcases Nat.lt_or_ge k i.val with lt | ge
        · exact inv k lt v hv
        · obtain rfl : k = i.val := by omega
          obtain ⟨hlt, ev⟩ := sidx_ok _ _ _ hvi
          rw [List.getElem?_eq_getElem hlt, ← ev] at hv
          rw [← Option.some.inj hv]
          rw [hbt] at hb
          exact is_term_spec hb
      · ok_inj step
    · ok_inj step
  · intro i r inv step hr
    unfold certcheck_mach.all_terms_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      split at step
      · peel_bind step
        ok_inj step
      · ok_inj step
        exact absurd (step.trans hr) (by decide)
    · rename_i hge
      ok_inj step
      exact fun k hk v hv => inv k (Nat.lt_of_lt_of_le hk (slice_ge hge)) v hv

theorem idxs_below_spec {idxs : Slice U32} {size : U32} (h : certcheck_mach.idxs_below idxs size = ok true) :
    ∀ idx ∈ idxs.val, idx.val < size.val := by
  unfold certcheck_mach.idxs_below certcheck_mach.idxs_below_loop at h
  have main := loop_success (fun i => certcheck_mach.idxs_below_loop.body idxs size i)
    (fun i => ∀ k, k < i.val → ∀ idx, idxs.val[k]? = some idx → idx.val < size.val)
    (fun r => r = true → ∀ k, k < idxs.val.length → ∀ idx, idxs.val[k]? = some idx → idx.val < size.val)
    ?_ ?_ 0#usize true (fun k hk => absurd hk (by simp)) h rfl
  · intro idx hidx
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hidx
    exact main k (List.getElem?_eq_some_iff.mp hk).1 idx hk
  · intro i j inv step
    unfold certcheck_mach.idxs_below_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as v with hv
      split at step
      · ok_inj step
      · rename_i hlt
        peel_bind step as i2 with hi2
        ok_inj step
        subst step
        intro k hk idx hidx
        have ei2 : i2.val = i.val + 1 := add1_ok _ _ hi2
        rcases Nat.lt_or_ge k i.val with lt | ge
        · exact inv k lt idx hidx
        · obtain rfl : k = i.val := by omega
          obtain ⟨hlt', ev⟩ := sidx_ok _ _ _ hv
          rw [List.getElem?_eq_getElem hlt', ← ev] at hidx
          rw [← Option.some.inj hidx]
          have : ¬ size.val ≤ v.val := hlt
          omega
    · ok_inj step
  · intro i r inv step hr
    unfold certcheck_mach.idxs_below_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      split at step
      · ok_inj step
        exact absurd (step.trans hr) (by decide)
      · peel_bind step
        ok_inj step
    · rename_i hge
      ok_inj step
      exact fun k hk idx hidx => inv k (Nat.lt_of_lt_of_le hk (slice_ge hge)) idx hidx

/-- **What `UpdateRecord` may read**: `1 + idxs.length` terms, with every index `< sz`. -/
theorem raw_updateRecord_spec {f : Fn} {d a : alloc.vec.Vec V} {sz : U32} {idxs : alloc.vec.Vec U32} {ip : Bool}
    {x : Option BeamcCore.Opt.ssa.BlockId} {raw : Slice Bool}
    (h : certcheck_mach.raw_instr_ok f (.Prim d (.UpdateRecord sz idxs ip) a x) raw = ok true) :
    a.val.length = 1 + idxs.val.length ∧ (∀ idx ∈ idxs.val, idx.val < sz.val) ∧
      BeamcProofs.SsaSym.AllTy f a.val .Term := by
  unfold certcheck_mach.raw_instr_ok at h
  dsimp only at h
  peel_bind h as i2 with hi2
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hlen
  peel_bind h as b with hb
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt
  peel_bind h as b1 with hb1
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt1
  rw [hbt] at hb
  rw [hbt1] at hb1
  have ei2 : i2.val = 1 + idxs.val.length := by
    have := UScalar.add_equiv 1#usize (alloc.vec.Vec.len idxs)
    rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len_val, alloc.vec.Vec.length] using this.2.1
  have la : a.val.length = 1 + idxs.val.length := by
    have e := congrArg UScalar.val hlen
    change a.val.length = i2.val at e
    omega
  refine ⟨la, ?_, ?_⟩
  · have := idxs_below_spec hb
    rwa [deref_val] at this
  · have := all_terms_spec hb1
    rwa [deref_val] at this

/-- **Loop invariant for `bs_create_bin_args_ok_loop`.** -/
private theorem bs_create_bin_args_ok_loop_spec (segments : Slice BeamcCore.Opt.ssa.BsSegment) :
    ∀ (k : Nat) (rem i : Std.Usize), segments.val.length - i.val = k → i.val ≤ segments.val.length →
      certcheck_mach.bs_create_bin_args_ok_loop segments rem i = ok true →
      rem.val = BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity (segments.val.drop i.val) := by
  intro k
  induction k with
  | zero =>
    intro rem i hk hle h
    unfold certcheck_mach.bs_create_bin_args_ok_loop at h
    rw [loop.eq_def] at h
    unfold certcheck_mach.bs_create_bin_args_ok_loop.body at h
    have hnot : ¬ i < Slice.len segments := by
      intro hlt
      have : i.val < segments.val.length := by simpa [Slice.length] using hlt
      omega
    simp only [hnot, ↓reduceIte, bind_ok] at h
    have hrem : rem = 0#usize := of_decide_eq_true (Result.ok_injective h)
    have hdrop : segments.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hrem, hdrop]
    rfl
  | succ k ih =>
    intro rem i hk hle h
    unfold certcheck_mach.bs_create_bin_args_ok_loop at h
    rw [loop.eq_def] at h
    obtain ⟨cf, hbody, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    unfold certcheck_mach.bs_create_bin_args_ok_loop.body at hbody
    have hlt : i < Slice.len segments := by
      show i.val < (Slice.len segments).val
      simpa [Slice.length] using (show i.val < segments.val.length by omega)
    simp only [hlt, ↓reduceIte] at hbody
    obtain ⟨bs, hbs, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
    have hbs_eq : bs = segments.val[i.val]'(by omega) := by
      unfold Slice.index_usize at hbs
      rw [show segments[i]? = segments.val[i.val]? from rfl, List.getElem?_eq_getElem (by omega)] at hbs
      exact (Result.ok_injective hbs).symm
    have hdrop : segments.val.drop i.val =
        segments.val[i.val]'(by omega) :: segments.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop, ← hbs_eq]
    cases hsk : bs.kind <;> try rw [hsk] at hbody
    case String =>
      obtain ⟨i2, hi2, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
      cases Result.ok_injective hbody
      dsimp only at hcf
      have hi2_val : i2.val = i.val + 1 := by
        obtain ⟨j, hj, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
          (Usize.add_spec (x := i) (y := 1#usize) (by have := (Slice.len segments).hBounds; scalar_tac))
        cases Result.ok_injective (hi2.symm.trans hj)
        exact hv
      have hrec := ih rem i2 (by omega) (by omega) (by simpa [certcheck_mach.bs_create_bin_args_ok_loop] using hcf)
      rw [← hi2_val]
      simpa [BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity, hsk] using hrec
    all_goals
      by_cases hlt2 : rem < 2#usize
      · simp only [hlt2, ↓reduceIte] at hbody
        cases Result.ok_injective hbody
        dsimp only at hcf
        exact absurd (Result.ok_injective hcf) (by decide)
      · simp only [hlt2, ↓reduceIte] at hbody
        obtain ⟨rem1, hrem1, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨i2, hi2, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        cases Result.ok_injective hbody
        dsimp only at hcf
        have hrem_ge : 2 ≤ rem.val := by
          have : ¬ rem.val < 2 := hlt2; omega
        have hrem1_val : rem1.val = rem.val - 2 := by
          obtain ⟨j, hj, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
            (Usize.sub_spec (x := rem) (y := 2#usize) (by scalar_tac))
          cases Result.ok_injective (hrem1.symm.trans hj)
          exact hv.1
        have hi2_val : i2.val = i.val + 1 := by
          obtain ⟨j, hj, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
            (Usize.add_spec (x := i) (y := 1#usize) (by have := (Slice.len segments).hBounds; scalar_tac))
          cases Result.ok_injective (hi2.symm.trans hj)
          exact hv
        have hrec := ih rem1 i2 (by omega) (by omega) (by simpa [certcheck_mach.bs_create_bin_args_ok_loop] using hcf)
        rw [← hi2_val]
        simp [BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity, hsk]
        omega

/-- **What `BsCreateBin` may read**: `2 * count(non-string)` terms. -/
theorem raw_bsCreateBin_spec {f : Fn} {d a : alloc.vec.Vec V} {u : U32}
    {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {x : Option BeamcCore.Opt.ssa.BlockId} {raw : Slice Bool}
    (h : certcheck_mach.raw_instr_ok f (.Prim d (.BsCreateBin u segs) a x) raw = ok true) :
    a.val.length = BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity segs.val ∧
      BeamcProofs.SsaSym.AllTy f a.val .Term := by
  unfold certcheck_mach.raw_instr_ok at h
  dsimp only at h
  peel_bind h as b0 with hb0
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt0
  rw [hbt0] at hb0
  peel_bind h as b1 with hb1
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt1
  rw [hbt1] at hb1
  refine ⟨?_, ?_⟩
  · have hlen := bs_create_bin_args_ok_loop_spec (alloc.vec.Vec.deref segs)
      (alloc.vec.Vec.deref segs).val.length (alloc.vec.Vec.len a) 0#usize (by simp) (by simp)
      (by simpa [certcheck_mach.bs_create_bin_args_ok] using hb0)
    simpa [deref_val, alloc.vec.Vec.len] using hlen
  · have := all_terms_spec hb1
    rwa [deref_val] at this
/-- **What `Raise` may read**: one unmarked term. -/
theorem raw_raise_spec {f : Fn} {d a : alloc.vec.Vec V} {cls : Std.U64}
    {x : Option BeamcCore.Opt.ssa.BlockId} {raw : Slice Bool}
    (h : certcheck_mach.raw_instr_ok f (.Prim d (.Raise cls) a x) raw = ok true) :
    ∃ r, a.val = [r] ∧ ¬ Marked raw.val r ∧ BeamcProofs.SsaSym.TyIs f r .Term := by
  unfold certcheck_mach.raw_instr_ok at h
  dsimp only at h
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hlen
  peel_bind h as r with hr
  peel_bind h as b with hb
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hbt
  rw [hbt] at hb
  have l1 : a.val.length = 1 := by
    have e := congrArg UScalar.val hlen
    simpa using e
  obtain ⟨hlt, er⟩ := vidx_ok _ _ _ hr
  obtain ⟨r', e⟩ := List.length_eq_one_iff.mp l1
  have e0 : r = r' := by simpa [e] using er
  subst e0
  refine ⟨r, e, none_raw_spec h 0 r (by simp) ?_, is_term_spec hb⟩
  rw [deref_val, e]
  rfl

theorem termUses_eq {t : Trm} {values : alloc.vec.Vec V}
    (hj : ∀ b a, t ≠ .Jump b a) (hb : ∀ c b1 a1 b2 a2, t ≠ .Branch c b1 a1 b2 a2)
    (hs : ∀ v k c d a, t ≠ .Switch v k c d a)
    (computed : BeamcCore.Opt.ssa.verify.term_uses t (alloc.vec.Vec.new V) = ok values) :
    values.val = verifierTerminatorUses t := by
  cases t
  case Jump => exact absurd rfl (hj _ _)
  case Branch => exact absurd rfl (hb _ _ _ _ _)
  case Switch => exact absurd rfl (hs _ _ _ _ _)
  all_goals clear hj hb hs
  all_goals simp only [verifierTerminatorUses, BeamcCore.Opt.ssa.verify.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        replace more := push_ok _ _ _ more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | replace computed := verifier_append_operands computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append]

theorem raw_term_ok_spec {t : Trm} {raw : Slice Bool} (h : certcheck_mach.raw_term_ok t raw = ok true) :
    ∀ u ∈ termReads t, ¬ Marked raw.val u := by
  have key : (do
      let us ← BeamcCore.CertCheck.ssa.verify.term_uses t (alloc.vec.Vec.new V)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw) = ok true →
      (∀ b a, t ≠ .Jump b a) → (∀ c b1 a1 b2 a2, t ≠ .Branch c b1 a1 b2 a2) →
      (∀ v k c d a, t ≠ .Switch v k c d a) → ∀ u ∈ termReads t, ¬ Marked raw.val u := by
    intro h hj hb hs
    peel_bind h as us with hus
    intro u hu
    refine none_raw_mem h u ?_
    rw [deref_val, termUses_eq hj hb hs hus, ← termReads_uses hj hb hs]
    exact hu
  have one : ∀ c : V, (do
      let b ← certcheck_mach.is_raw raw c
      ok (decide (¬ b = true))) = ok true → ∀ u ∈ [c], ¬ Marked raw.val u := by
    intro c h
    peel_bind h as b with hb
    have nb : ¬ b = true := of_decide_eq_true (Result.ok_injective h)
    intro u hu m
    rw [List.mem_singleton.mp hu] at m
    exact nb ((is_raw_iff hb).mpr m)
  unfold certcheck_mach.raw_term_ok at h
  cases t with
  | Jump b a => exact fun _ hu => absurd hu List.not_mem_nil
  | Branch c b1 a1 b2 a2 => exact one c h
  | Switch v k c d a => exact one v h
  | _ => exact key h nofun nofun nofun

theorem raw_block_ok_spec {f : Fn} {b : BeamcCore.Opt.ssa.SsaBlock} {raw : Slice Bool}
    (h : certcheck_mach.raw_block_ok f b raw = ok true) :
    (∀ u ∈ termReads b.term, ¬ Marked raw.val u) ∧
      ∀ ins ∈ b.instrs.val, certcheck_mach.raw_instr_ok f ins raw = ok true := by
  unfold certcheck_mach.raw_block_ok at h
  peel_bind h as ok1 with h1
  unfold certcheck_mach.raw_block_ok_loop at h
  have over_all := all_loop (P := fun k => ∀ ins, b.instrs.val[k]? = some ins →
    certcheck_mach.raw_instr_ok f ins raw = ok true) (n := b.instrs.val.length) ?hc5 ?hd5 h
  case hc5 =>
    intro a i r j step
    dsimp only at step
    unfold certcheck_mach.raw_block_ok_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as si with hs
      peel_bind step as r1 with hr1
      peel_bind step as ok2 with h2
      peel_bind step as i2 with hi
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      refine ⟨by rw [← e2]; exact add1_ok _ _ hi, fun hr => ?_⟩
      rw [← e1] at hr
      subst hr
      split at h2
      · rename_i ht
        peel_bind h2 as r2
        split at h2
        · refine ⟨Result.ok_injective h2, fun ins hins => ?_⟩
          obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
          rw [List.getElem?_eq_getElem hlt, ← es] at hins
          obtain rfl := Option.some.inj hins
          rw [hr1, ht]
        · exact absurd (Result.ok_injective h2) (by decide)
      · exact absurd (Result.ok_injective h2) (by decide)
    · ok_inj step
  case hd5 =>
    intro a i r step hr
    dsimp only at step
    unfold certcheck_mach.raw_block_ok_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      exact ⟨step.trans hr, vec_ge hge⟩
  · obtain ⟨rfl, all⟩ := over_all
    refine ⟨raw_term_ok_spec h1, fun ins hi => ?_⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    exact all k (by simp) (List.getElem?_eq_some_iff.mp hk).1 ins hk

/-- What `raw_flow_ok` checked. -/
theorem raw_flow_ok_spec {f : Fn} {raw : Slice Bool} (h : certcheck_mach.raw_flow_ok f raw = ok true) :
    (∀ blk0, f.blocks.val[0]? = some blk0 → ∀ p ∈ blk0.params.val, ¬ Marked raw.val p) ∧
      certcheck_mach.path_check.handler_at f 0#usize = ok false ∧
      (∀ blk ∈ f.blocks.val, certcheck_mach.raw_block_ok f blk raw = ok true) ∧
      ∃ edges, certcheck_mach.arg_edges f = ok edges ∧
        ∀ e ∈ edges.val, certcheck_mach.raw_edge_ok f e raw = ok true := by
  unfold certcheck_mach.raw_flow_ok at h
  peel_bind h as em with hem
  peel_bind h as ok1 with h1
  peel_bind h as b1 with hb1
  peel_bind h as ok2 with h2
  peel_bind h as ok3 with h3
  peel_bind h as edges with he
  unfold certcheck_mach.raw_flow_ok_loop1 at h
  have over_onEdges := all_loop (P := fun k => ∀ e, edges.val[k]? = some e →
    certcheck_mach.raw_edge_ok f e raw = ok true) (n := edges.val.length) ?hc6 ?hd6 h
  case hc6 =>
    intro a i r j step
    dsimp only at step
    unfold certcheck_mach.raw_flow_ok_loop1.body at step
    dsimp only at step
    split at step
    · peel_bind step as p with hs
      peel_bind step as r1 with hr1
      peel_bind step as ok4 with h4
      peel_bind step as i2 with hi
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      refine ⟨by rw [← e2]; exact add1_ok _ _ hi, fun hr => ?_⟩
      rw [← e1] at hr
      subst hr
      split at h4
      · rename_i ht
        refine ⟨Result.ok_injective h4, fun e hin => ?_⟩
        obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
        rw [List.getElem?_eq_getElem hlt, ← es] at hin
        obtain rfl := Option.some.inj hin
        rw [← ht]
        exact hr1
      · exact absurd (Result.ok_injective h4) (by decide)
    · ok_inj step
  case hd6 =>
    intro a i r step hr
    dsimp only at step
    unfold certcheck_mach.raw_flow_ok_loop1.body at step
    dsimp only at step
    split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      ok_inj step
    · rename_i hge
      ok_inj step
      exact ⟨step.trans hr, vec_ge hge⟩
  · obtain ⟨rfl, onEdges⟩ := over_onEdges
    unfold certcheck_mach.raw_flow_ok_loop0 at h3
    have over_onBlocks := all_loop (P := fun k => ∀ blk, f.blocks.val[k]? = some blk →
      certcheck_mach.raw_block_ok f blk raw = ok true) (n := f.blocks.val.length) ?hc7 ?hd7 h3
    case hc7 =>
      intro a i r j step
      dsimp only at step
      unfold certcheck_mach.raw_flow_ok_loop0.body at step
      dsimp only at step
      split at step
      · peel_bind step as sb with hs
        peel_bind step as r1 with hr1
        peel_bind step as ok4 with h4
        peel_bind step as i2 with hi
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        refine ⟨by rw [← e2]; exact add1_ok _ _ hi, fun hr => ?_⟩
        rw [← e1] at hr
        subst hr
        split at h4
        · rename_i ht
          refine ⟨Result.ok_injective h4, fun blk hblk => ?_⟩
          obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
          rw [List.getElem?_eq_getElem hlt, ← es] at hblk
          obtain rfl := Option.some.inj hblk
          rw [← ht]
          exact hr1
        · exact absurd (Result.ok_injective h4) (by decide)
      · ok_inj step
    case hd7 =>
      intro a i r step hr
      dsimp only at step
      unfold certcheck_mach.raw_flow_ok_loop0.body at step
      dsimp only at step
      split at step
      · peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        ok_inj step
      · rename_i hge
        ok_inj step
        exact ⟨step.trans hr, vec_ge hge⟩
    · obtain ⟨rfl, onBlocks⟩ := over_onBlocks
      have hb : b1 = false := by
        cases b1 with
        | false => rfl
        | true => exact absurd (Result.ok_injective (show ok false = ok true from h2)) (by decide)
      subst hb
      obtain rfl : ok1 = true := Result.ok_injective (show ok ok1 = ok true from h2)
      refine ⟨fun blk0 h0 => ?_, hb1, fun blk hb => ?_, edges, he, fun e hin => ?_⟩
      · split at h1
        · rename_i hemp
          exfalso
          rw [hemp] at hem
          have := (List.getElem?_eq_some_iff.mp h0).1
          have none_ : f.blocks.val = [] := by simpa [alloc.vec.Vec.is_empty] using hem
          rw [none_] at this
          exact absurd this (by simp)
        · peel_bind h1 as sb with hs
          obtain ⟨hlt, es⟩ := vidx_ok _ _ _ hs
          have g0 : f.blocks.val[0]? = some sb := by
            have := List.getElem?_eq_getElem hlt
            rw [← es] at this
            simpa using this
          obtain rfl := Option.some.inj (g0.symm.trans h0)
          have := none_raw_mem h1
          rwa [deref_val] at this
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
        exact onBlocks k (by simp) (List.getElem?_eq_some_iff.mp hk).1 blk hk
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hin
        exact onEdges k (by simp) (List.getElem?_eq_some_iff.mp hk).1 e hk

/-- **`raw_flow_ok` accepts only a `RawFlow`** (EXC-RAW). `uniq` and `bound` are `verify_code`'s. -/
theorem rawFlow_of_ok {f : Fn} {raw : alloc.vec.Vec Bool} (hv : certcheck_mach.raw_vals f = ok raw)
    (h : certcheck_mach.raw_flow_ok f raw.deref = ok true) (uniq : UniqueDefs f)
    (bound : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ v ∈ verifierDestinations ins,
      v.val < f.val_types.val.length) : RawFlow f := by
  obtain ⟨got, sound⟩ := raw_vals_spec hv
  obtain ⟨entry, -, blocks, edges, he, onEdges⟩ := raw_flow_ok_spec h
  rw [deref_val] at entry
  refine RawChecked.flow (R := Marked raw.val) ⟨?_, sound, ?_, ?_, ?_, entry, ?_, ?_, ?_, ?_⟩ uniq
  · intro blk hb ds ar x hi v hv
    exact got blk hb _ hi ds ar x v rfl hv (bound blk hb _ hi v (List.mem_of_getElem? hv))
  · intro blk hb tb us tblk hed ht q u p hu hp
    obtain ⟨e, hin, rfl, rfl⟩ := arg_edges_full he hb hed
    have := raw_edge_ok_spec (onEdges e hin) ht q u p hu hp
    rwa [deref_val] at this
  · intro blk hb ins hi ne
    have := raw_instr_ok_spec ((raw_block_ok_spec (blocks blk hb)).2 ins hi) ne
    rwa [deref_val] at this
  · intro blk hb
    have := (raw_block_ok_spec (blocks blk hb)).1
    rwa [deref_val] at this
  · intro blk hb d a x hi
    have := raw_reraise_spec ((raw_block_ok_spec (blocks blk hb)).2 _ hi)
    rwa [deref_val] at this
  · intro blk hb d sz idxs ip a x hi
    exact raw_updateRecord_spec ((raw_block_ok_spec (blocks blk hb)).2 _ hi)
  · intro blk hb d u segs a x hi
    exact raw_bsCreateBin_spec ((raw_block_ok_spec (blocks blk hb)).2 _ hi)
  · intro blk hb d cls a x hi
    have := raw_raise_spec ((raw_block_ok_spec (blocks blk hb)).2 _ hi)
    rwa [deref_val] at this

end BeamcProofs.CertCheck.RawFlowOk
