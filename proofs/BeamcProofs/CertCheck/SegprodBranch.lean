import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.CertCheck.SegprodSound

/-!
# The producer's branches, and the arm the machine takes (V2, for LV's `ArmTaken`)

Two facts of a produced segment that the cut walk's branch direction needs:

* `step_fails_none`: no step carries a failure condition (`fails = NONE`: the only push is
  `push_step`), so the walk never makes a `Fails` choice on the target side;
* `step_branch`: a `Branch` step was pushed by a `Jcc cond l` call, and its condition node is
  `SetCC(cond, InFlags, InFlags)`. So `branch_evalC`: at any machine state `m` its word is the
  condition `cond` of `m`'s flags, whatever the environment and the valuation.

`branch_arm` puts the second against the machine's own `Jcc` step: the condition is defined, its
word is `boolWord b`, and the machine goes to `l` when `b`, to the next op otherwise.

`branch_evalC` is stated with `optWord`: on flags that do not define `cond` the word is `0`, the word
of the `else` arm, though the machine has no step there. A user of the word alone has to know that
the condition is defined: from the machine's step (`branch_arm`), or, at an empty step of the cut
walk (the branch and the cut edge one `Jcc` call pushes), from what the boundary's count says.

The producer half is `New Q`: a call keeps the old steps (`Ext`), and every step it adds has
`fails = NONE` and a kind satisfying `Q`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.SegprodSound (ovf_of_grows w_node flags_w cond_code_ok)

/-! ## New steps -/

/-- **A producer call's new steps**: the old ones are kept, and each added one has no failure
condition and a kind (arms aside) satisfying `Q`. -/
structure New (Q : StepKind → Prop) (p p' : mach_verify.segprod.Prod) : Prop where
  ext : Ext p p'
  new : ∀ j b, p.steps.val.length ≤ j → p'.steps.val[j]? = some b →
    b.fails = opt_verify.seg.NONE ∧ Q (skel b.kind)

/-- The third component of an `ok` tuple of four or more. -/
theorem ok_third {α β γ δ : Type} {a a' : α} {b b' : β} {c c' : γ} {d d' : δ}
    (h : (ok (a, b, c, d) : Result (α × β × γ × δ)) = ok (a', b', c', d')) : c = c' := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e.2.2.1

/-- Not a branch. -/
def NotBr : StepKind → Prop
  | .Branch _ _ _ => False
  | _ => True

theorem New.trans {Q : StepKind → Prop} {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : New Q p1 p2)
    (h2 : New Q p2 p3) : New Q p1 p3 := by
  refine ⟨h1.ext.trans h2.ext, fun j b hj hb => ?_⟩
  by_cases h : p2.steps.val.length ≤ j
  · exact h2.new j b h hb
  · obtain ⟨b2, hb2⟩ : ∃ b2, p2.steps.val[j]? = some b2 :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b', hb', s⟩ := h2.ext.mono.get j b2 hb2
    rw [hb] at hb'
    cases hb'
    obtain ⟨hf, hq⟩ := h1.new j b2 hj hb2
    exact ⟨s.2.2.1 ▸ hf, s.1 ▸ hq⟩

theorem New.mono {Q Q' : StepKind → Prop} {p p' : mach_verify.segprod.Prod} (h : New Q p p')
    (hq : ∀ k, Q k → Q' k) : New Q' p p' :=
  ⟨h.ext, fun j b hj hb => ⟨(h.new j b hj hb).1, hq _ (h.new j b hj hb).2⟩⟩

/-- A call that adds no step. -/
theorem New.of_len {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod} (h : Ext p p')
    (hl : p'.steps.val.length = p.steps.val.length) : New Q p p' := by
  refine ⟨h, fun j b hj hb => ?_⟩
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

theorem New.refl {Q : StepKind → Prop} (p : mach_verify.segprod.Prod) : New Q p p :=
  .of_len (Ext.refl p) rfl

/-- One appended step. -/
theorem New.of_append {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod} (h : Ext p p')
    {x : SymStep} (hs : p'.steps.val = p.steps.val ++ [x]) (hf : x.fails = opt_verify.seg.NONE)
    (hq : Q (skel x.kind)) : New Q p p' := by
  refine ⟨h, fun j b hj hb => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  rw [hs] at hb hlt
  simp only [List.length_append, List.length_singleton] at hlt
  obtain rfl : j = p.steps.val.length := by omega
  rw [List.getElem?_append_right (le_refl _)] at hb
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
  subst hb
  exact ⟨hf, hq⟩

theorem push_step_new {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) (hq : Q (skel kind)) :
    New Q p p' := by
  rcases push_step_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · exact .refl _
  · exact .of_append (push_step_ext h) hs rfl hq

theorem link_new {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) : New Q p p' :=
  .of_len (link_ext h) (link_mono h).2.1

theorem push_end_new {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : New NotBr p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · exact .refl _
  · exact .of_append (push_end_ext h) hs rfl trivial

theorem push_edge_new {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : New NotBr p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact .refl _
  · exact push_end_new h1

theorem push_rt_clobbers_new {p p' : mach_verify.segprod.Prod} {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) :
    New NotBr p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  have e1 : New NotBr p p1 := push_step_new hp1 trivial
  rcases push_step_ok hp1 with ⟨er, -⟩ | ⟨i, er, -⟩
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨_, _, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨⟨p2, f2⟩, hp2, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1.trans (link_new hp2)

theorem call_ind_new {Q : StepKind → Prop} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} {reg : U8}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod}
    (hx : mach_verify.segprod.call_ind p mf pos reg = ok x) : New Q p x.2 := by
  refine .of_len (call_ind_ext hx) ?_
  rcases call_ind_cases hx with ⟨e, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem rt_row_call_new {Q : StepKind → Prop} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : New Q p x.2.1 := by
  rw [rt_row_call_p hx]; exact .refl _

theorem New.setKind {Q : StepKind → Prop} {p : mach_verify.segprod.Prod} {i : Usize} {ss : SymStep}
    {back : SymStep → alloc.vec.Vec SymStep} {sk : StepKind}
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SymStep) p.steps i =
      ok (ss, back))
    (hsk : skel ss.kind = skel sk) :
    New Q p { p with steps := back { ss with kind := sk } } := by
  refine .of_len (Ext.setKind hidx hsk) ?_
  show (back _).val.length = _
  rw [(index_mut_elem hidx).2.2]
  simp

theorem excb_new {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod} {exc : Bool} {val : U32}
    (h : (if exc = true then do
        let v ← alloc.vec.Vec.push p.exc_branches val
        ok { p with exc_branches := v }
      else ok p) = ok p') : New Q p p' := by
  refine .of_len (excb_ext h) ?_
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨v, -, h⟩ := h
    cases Result.ok_injective h
    rfl
  · cases Result.ok_injective h
    rfl

/-! ## `new_auto`: `ext_auto` for `New` -/

set_option hygiene false in
macro "new_step" : tactic => `(tactic| (
  first
    | refine (push_step_new hx trivial).trans ?_
    | refine (push_end_new hx).trans ?_
    | refine (push_edge_new hx).trans ?_
    | refine (link_new hx).trans ?_
    | refine (push_rt_clobbers_new hx).trans ?_
    | refine (excb_new hx).trans ?_
    | refine (New.of_len (Ext.resolved _ _) rfl).trans ((push_step_new hx trivial).trans ?_)
    | refine (New.of_len (Ext.resolvedPos _ _ _) rfl).trans ((push_step_new hx trivial).trans ?_)
    | refine (rt_row_call_new hx).trans ?_
    | refine (apply_mfa_tail_new hx).trans ?_
    | refine (apply_mfa_call_new hx).trans ?_
    | refine (apply_handler_call_new hx).trans ?_
    | refine (call_ind_new hx).trans ?_
    | skip))

set_option hygiene false in
macro "new_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (new_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "new_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact New.refl _
    | exact New.of_len (Ext.resolved _ _) rfl
    | exact New.of_len (Ext.resolvedPos _ _ _) rfl
    | exact New.of_len (Ext.excBranches _ _) rfl
    | exact New.setKind ‹_› (by simp_all [skel])))

set_option hygiene false in
macro "new_auto" : tactic => `(tactic| (
  repeat' (first
    | new_leaf
    | new_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## The step a call hands back is no branch -/

/-- The step a call hands back to the walk (`Step kind ws`) is no branch. -/
abbrev StepNB (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r = .Ok (.Step k ws) → NotBr k

set_option hygiene false in
macro "nb_step" : tactic => `(tactic| (
  first
    | (have hso := float_un_nb hx)
    | (have hso := call_bif_direct_nb hx)
    | (have hso := prim_query_call_nb hx)
    | (have hso := rt_row_call_nb hx)
    | (have hso := apply_mfa_tail_nb hx)
    | (have hso := apply_mfa_call_nb hx)
    | (rcases call_ind_cases hx with ⟨e0, rfl⟩ | ⟨i0, rfl⟩)
    | skip))

set_option hygiene false in
macro "nb_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro k ws hk
  first
    | (cases hk; done)
    | exact absurd hk (from_residual_ne ‹_› _)
    | exact (‹StepNB _›) k ws hk
    | (cases hk; trivial)))

set_option hygiene false in
macro "nb_auto" : tactic => `(tactic| (
  repeat' (first
    | nb_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       nb_step <;>
         (try simp only [uncurry_eq] at h2
          try simp only at h2
          have h := h2
          clear h2))
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro "nb_base" : tactic => `(tactic| (
  repeat' (first
    | nb_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem float_un_nb {p : Prod'} {ar : XA} {code : U32} {dst src : U8} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.float_un p ar code dst src s = ok x) : StepNB x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.float_un at h
  nb_base

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_nb {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar : XA} {pos : Usize} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok x) : StepNB x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.call_bif_direct at h
  nb_base

set_option maxHeartbeats 1000000 in
theorem prim_query_call_nb {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec U64}
    {n : U32} {bo : Bool} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : StepNB x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  nb_base

set_option maxHeartbeats 1000000 in
theorem arith_call_nb {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : StepNB x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arith_call at h
  nb_base

set_option maxHeartbeats 2000000 in
theorem rt_row_call_nb {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × Prod' × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : StepNB x.1 := by
  have nb_err : ∀ e : U16, StepNB (core.result.Result.Err e) := fun _ _ _ h => by cases h
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; exact nb_err _
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; exact nb_err _
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; exact nb_err _
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; exact nb_err _
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; exact nb_err _
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; exact nb_err _
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           dsimp only
           first | exact prim_query_call_nb ‹_› | exact arith_call_nb ‹_›)
        | (cases Result.ok_injective hx
           dsimp only
           exact fun k ws hk => (by first
             | exact absurd hk (from_residual_ne ‹_› _)
             | (cases hk <;> trivial)))
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, har, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      exact arith_call_nb har
  · rw [if_neg hsus] at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (simp at hx; done)
      | (cases Result.ok_injective hx
         dsimp only
         first | exact prim_query_call_nb ‹_› | exact arith_call_nb ‹_›)
      | (cases Result.ok_injective hx
         dsimp only
         exact fun k ws hk => (by first
           | exact absurd hk (from_residual_ne ‹_› _)
           | (cases hk <;> trivial)))

/-- **`apply_call`** (`CallRt ApplyMfa` / `ApplyFun` before a `CallInd`) pushes no step. -/
theorem apply_mfa_call_new {Q : StepKind → Prop} {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) : New Q p p' := by
  rcases apply_mfa_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, -, rfl⟩
  · exact New.refl _
  · exact New.of_len (Ext.resolvedPos _ _ _) rfl

/-- **`apply_call`** hands no branch back. -/
theorem apply_mfa_call_nb {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.apply_call p mf ar pos s op lead = ok x) : StepNB x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  rcases apply_mfa_call_cases hx with ⟨⟨e, rfl⟩, -⟩ | ⟨_, _, _, rfl, -⟩
  · exact nofun
  · exact fun k ws hk => by cases hk; exact trivial

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa` / `ApplyFun` before a tail jump) pushes no branch. -/
theorem apply_mfa_tail_new {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) :
    New NotBr p p' := by
  unfold mach_verify.segprod.apply_tail at h
  new_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_handler_call`** (`CallRt ApplyMfa` inside a `try/catch` handler) pushes no branch. -/
theorem apply_handler_call_new {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s op lead = ok (r, p', ar')) :
    New NotBr p p' := by
  unfold mach_verify.segprod.apply_handler_call at h
  new_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa` / `ApplyFun` before a tail jump) hands no step back. -/
theorem apply_mfa_tail_nb {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {first prev : U32} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × U32 × U32}
    (hx : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok x) : StepNB x.1 := by
  obtain ⟨r, p', ar', first', prev'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_tail at h
  nb_auto

/-! ## `jcc` -/

/-- **The branch a `Jcc cond` call pushes**: its condition is `SetCC(cond, InFlags, InFlags)`,
interned from `ar` to `ar'`. -/
def JccQ (ar : XA) (cond : beamc_core.mach.Cond) (ar' : XA) : StepKind → Prop
  | .Branch cd _ _ => ∃ f ar1 code,
      ssa_sym.sym.Arena.intern ar BeamcProofs.CertCheck.Rebuild.flagsNode = ok (f, ar1) ∧
      ssa_sym.sym.cond_code cond = ok code ∧
      ssa_sym.sym.Arena.intern ar1 (.SetCC code f f) = ok (cd, ar')
  | _ => True

theorem JccQ.of_notBr {ar ar' : XA} {cond : beamc_core.mach.Cond} (k : StepKind) (h : NotBr k) :
    JccQ ar cond ar' k := by
  cases k <;> first | trivial | exact h.elim

set_option maxHeartbeats 3000000 in
theorem jcc_nb {p p' : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : StepNB r := by
  unfold mach_verify.segprod.jcc at h
  nb_auto

set_option maxHeartbeats 3000000 in
theorem jcc_new {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : New (JccQ ar cond ar') p p' := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  cases o with
  | some stub =>
    simp only at h1
    have h := h1
    clear h1
    refine New.mono (Q := NotBr) ?_ JccQ.of_notBr
    new_auto
  | none =>
    simp only at h1
    obtain ⟨tp, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
    clear h1
    by_cases c : tp = mach_verify.segprod.NOPOS
    · rw [if_pos c] at h2
      cases ok_snd h2
      exact .refl _
    · rw [if_neg c] at h2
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
      obtain ⟨p1, mf1, fold⟩ := x
      simp only at e1
      subst e1
      clear hp1
      simp only [uncurry_eq] at h3
      by_cases hf : fold = true
      · rw [if_pos hf] at h3
        obtain ⟨_, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
        rw [← ok_snd h4]
        exact .refl _
      · rw [if_neg hf] at h3
        obtain ⟨exc, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
        obtain ⟨n, hn, h5⟩ := (bind_eq_ok _ _ _).mp h4
        obtain ⟨⟨f, ar1⟩, hfl, h6⟩ := (bind_eq_ok _ _ _).mp h5
        simp only [uncurry_eq] at h6
        obtain ⟨code, hcode, h7⟩ := (bind_eq_ok _ _ _).mp h6
        obtain ⟨⟨cn, ar2⟩, hcn, h8⟩ := (bind_eq_ok _ _ _).mp h7
        simp only [uncurry_eq] at h8
        obtain ⟨⟨r0, p2⟩, hp2, h9⟩ := (bind_eq_ok _ _ _).mp h8
        simp only [uncurry_eq] at h9
        clear h3 h4 h5 h6 h7 h8
        rw [BeamcProofs.CertCheck.Rebuild.in_flags_eq] at hn
        cases Result.ok_injective hn
        -- the arena `jcc` returns is the one the condition was interned to
        have har : ar' = ar2 := by
          clear hp2 hcn hcode hfl
          have h := h9
          clear h9
          repeat' (first
            | (exact (ok_third h).symm)
            | (rw [bind_eq_ok] at h
               obtain ⟨_, -, h⟩ := h
               try simp only [uncurry_eq] at h
               try simp only [uncurry_apply_pair] at h)
            | (split at h <;> try subst_vars)
            | (simp only at h)
            | (dsimp only at h))
        subst har
        refine (push_step_new (Q := JccQ ar cond ar') hp2 ⟨f, ar1, code, hfl, hcode, hcn⟩).trans ?_
        refine New.mono (Q := NotBr) ?_ JccQ.of_notBr
        have h := h9
        clear h9
        obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨p3, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
          have e3 : New NotBr p2 p3 := by
            split at hp3
            · obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
              have e := Result.ok_injective hp3; subst e
              exact ⟨Ext.excBranches _ _, fun j b hj hb => by
                have hlt := (List.getElem?_eq_some_iff.mp hb).1
                dsimp only at hlt
                omega⟩
            · have e := Result.ok_injective hp3; subst e; exact .refl _
          refine e3.trans ?_
          obtain ⟨⟨p4, _⟩, hp4, h⟩ := (bind_eq_ok _ _ _).mp h
          simp only [uncurry_eq] at h
          refine (link_new hp4).trans ?_
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨⟨_, p5⟩, hp5, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [uncurry_eq] at h
            refine (push_edge_new hp5).trans ?_
            obtain ⟨cf1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases cf1 with
            | Continue val1 =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨sk, hsk, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
              subst ep
              obtain ⟨hlt, -, hset⟩ := index_mut_elem hm
              have hsk' : skel sk = skel ss.kind := by
                cases hks : ss.kind <;> rw [hks] at hsk <;>
                  simp only [Result.ok.injEq] at hsk <;> subst hsk <;> rfl
              refine ⟨Ext.setKind hm hsk'.symm, fun j b hj hb => by
                have := (List.getElem?_eq_some_iff.mp hb).1
                rw [hset, List.length_set] at this; omega⟩
            | Break _ =>
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
              subst ep; exact .refl _
          · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
            subst ep; exact .refl _
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have ep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
          subst ep; exact .refl _

/-! ## `one_op`, op by op -/

/-- What a call of op `op` adds: a `Jcc` its branch (`JccQ`), any other op no branch. -/
def OpQ (ar : XA) (ar' : XA) : beamc_core.mach.MachOp → StepKind → Prop
  | .Jcc cond _ => JccQ ar cond ar'
  | _ => NotBr

set_option maxHeartbeats 1000000 in
theorem one_op_new_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Label x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.MovRR x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.MovRI x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Load x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Store x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Lea x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.AluRR x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.AluRI x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.MulOvf x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Shift x0 x1 x2)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.CmpRR x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.CmpRI x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.SetCC x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Jmp x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Jcc x0 x1)) p p' ∧ StepNB r := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, hr⟩ | ⟨h1, rfl, rfl⟩
  · exact ⟨New.refl _, fun k ws hk => absurd hk (past_check_noStep hr k ws)⟩
  · exact ⟨New.refl _, fun k ws hk => by rw [hr] at hk; cases hk⟩
  · exact ⟨jcc_new h1, jcc_nb h1⟩

set_option maxHeartbeats 1000000 in
theorem one_op_new_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.DivRem x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

/-- **`packed_export_call`** leaves `p` unchanged and hands no branch back. -/
private theorem packed_export_call_p_nb {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    p' = p ∧ StepNB r := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg h2] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_pos hb1] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨rfl, fun k ws hk => by cases hk; exact trivial⟩
  | Break residual =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨rfl, fun k ws hk => absurd hk (from_residual_ne hr1 _)⟩

private theorem tail_ret_new_nb {p2 p' : mach_verify.segprod.Prod}
    {ar3 ar' : XA} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first1 first' val1 prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {r0 : U32}
    (h : (do
      let n1 ← certcheck_mach.in_reg r0
      let (v1, ar4) ← ssa_sym.sym.Arena.intern ar3 n1
      let v2 ← mach_verify.segprod.one v1
      let (r2, p3) ← mach_verify.segprod.push_end p2 (opt_verify.seg.SegEnd.Return v2)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (p4, first2) ← mach_verify.segprod.link p3 first1 val1 val2
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p4, ar4, sp, onPath, first2, val1, sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame U16) residual
        ok (r3, p3, ar4, sp, onPath, first1, val1, sub)) =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotBr p2 p' ∧ StepNB r := by
  rw [bind_eq_ok] at h; obtain ⟨n1, -, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨v1, ar4⟩, -, h⟩ := h
  simp only [uncurry_eq] at h
  rw [bind_eq_ok] at h; obtain ⟨v2, -, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨r2, p3⟩, hp3, h⟩ := h
  simp only [uncurry_eq] at h
  rw [bind_eq_ok] at h; obtain ⟨cf2, -, h⟩ := h
  cases cf2 with
  | Continue val2 =>
    rw [bind_eq_ok] at h; obtain ⟨⟨p4, first2⟩, hp4, h⟩ := h
    simp only [uncurry_eq] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨(push_end_new hp3).trans (link_new hp4), fun _ _ hk => by cases hk⟩
  | Break res =>
    rw [bind_eq_ok] at h; obtain ⟨r3, hr3, h⟩ := h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨push_end_new hp3, fun _ _ hk => absurd hk (from_residual_ne hr3 _)⟩

set_option maxHeartbeats 3000000 in
theorem one_op_new_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.CallFunc x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    exact ⟨by show New NotBr p p'; new_auto, by nb_auto⟩
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none =>
        dsimp only at h
        exact ⟨by show New NotBr p p'; new_auto, by nb_auto⟩
      | some k =>
        dsimp only at h
        rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨m, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i4, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨f, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i6, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨n, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
        cases b
        · rw [if_neg Bool.false_ne_true] at h
          constructor
          · show New NotBr p p'; new_auto
            · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
              have hp := (packed_export_call_p_nb (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx).1
              rw [e.2.1.symm.trans hp]
              exact New.of_len (Ext.resolvedPos _ _ _) rfl
          · nb_auto
            · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
              rw [← e.1]
              exact (packed_export_call_p_nb (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx).2
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            exact ⟨by show New NotBr p p'; new_auto, by nb_auto⟩
          · rw [if_pos rfl] at h
            rw [bind_eq_ok] at h; obtain ⟨i9, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨r0, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨⟨ws, ar1⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨⟨roots, ar2⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
            cases b2
            · rw [if_neg Bool.false_ne_true] at h
              rw [bind_eq_ok] at h; obtain ⟨b3, -, h⟩ := h
              cases b3
              · rw [if_neg Bool.false_ne_true] at h
                exact ⟨by show New NotBr p p'; new_auto, by nb_auto⟩
              · rw [if_pos rfl] at h
                rw [bind_eq_ok] at h; obtain ⟨⟨r_x, ar3⟩, -, h⟩ := h
                simp only [uncurry_eq] at h
                rw [bind_eq_ok] at h; obtain ⟨cf, -, h⟩ := h
                cases cf with
                | Break res =>
                  rw [bind_eq_ok] at h; obtain ⟨r1, hr1, h⟩ := h
                  have e := Result.ok_injective h
                  simp only [Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, -⟩ := e
                  exact ⟨New.of_len (Ext.resolvedPos _ _ _) rfl,
                    fun _ _ hk => absurd hk (from_residual_ne hr1 _)⟩
                | Continue val =>
                  rw [bind_eq_ok] at h; obtain ⟨i10, -, h⟩ := h
                  rw [bind_eq_ok] at h; obtain ⟨i11, -, h⟩ := h
                  rw [bind_eq_ok] at h; obtain ⟨v, -, h⟩ := h
                  rw [bind_eq_ok] at h; obtain ⟨⟨r1, p1⟩, hp1, h⟩ := h
                  simp only [uncurry_eq] at h
                  have hnp1 : New NotBr p p1 :=
                    (New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial)
                  rw [bind_eq_ok] at h; obtain ⟨cf1, -, h⟩ := h
                  cases cf1 with
                  | Break res =>
                    rw [bind_eq_ok] at h; obtain ⟨r2, hr2, h⟩ := h
                    have e := Result.ok_injective h
                    simp only [Prod.mk.injEq] at e
                    obtain ⟨rfl, rfl, -⟩ := e
                    exact ⟨hnp1, fun _ _ hk => absurd hk (from_residual_ne hr2 _)⟩
                  | Continue val1 =>
                    rw [bind_eq_ok] at h; obtain ⟨⟨p2, first1⟩, hp2, h⟩ := h
                    simp only [uncurry_eq] at h
                    have hnp2 : New NotBr p p2 := hnp1.trans (link_new hp2)
                    rw [bind_eq_ok] at h; obtain ⟨mo, -, h⟩ := h
                    cases mo <;> dsimp only at h
                    case FrameExit frame =>
                      rw [bind_eq_ok] at h; obtain ⟨i12, -, h⟩ := h
                      rw [bind_eq_ok] at h; obtain ⟨⟨ws1, ar4⟩, -, h⟩ := h
                      simp only [uncurry_eq] at h
                      rw [bind_eq_ok] at h; obtain ⟨⟨r2, p3⟩, hp3, h⟩ := h
                      simp only [uncurry_eq] at h
                      rw [bind_eq_ok] at h; obtain ⟨cf2, -, h⟩ := h
                      cases cf2 with
                      | Continue val2 =>
                        rw [bind_eq_ok] at h; obtain ⟨⟨p4, first2⟩, hp4, h⟩ := h
                        simp only [uncurry_eq] at h
                        obtain ⟨hn, hb⟩ := tail_ret_new_nb h
                        exact ⟨hnp2.trans ((push_step_new hp3 trivial).trans ((link_new hp4).trans hn)), hb⟩
                      | Break res2 =>
                        rw [bind_eq_ok] at h; obtain ⟨r3, hr3, h⟩ := h
                        have e := Result.ok_injective h
                        simp only [Prod.mk.injEq] at e
                        obtain ⟨rfl, rfl, -⟩ := e
                        exact ⟨hnp2.trans (push_step_new hp3 trivial),
                          fun _ _ hk => absurd hk (from_residual_ne hr3 _)⟩
                    all_goals
                      obtain ⟨hn, hb⟩ := tail_ret_new_nb h
                      exact ⟨hnp2.trans hn, hb⟩
            · rw [if_pos rfl] at h
              rw [bind_eq_ok] at h; obtain ⟨⟨r_x, ar3⟩, -, h⟩ := h
              simp only [uncurry_eq] at h
              rw [bind_eq_ok] at h; obtain ⟨cf, -, h⟩ := h
              cases cf with
              | Break res =>
                rw [bind_eq_ok] at h; obtain ⟨r1, hr1, h⟩ := h
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, -⟩ := e
                exact ⟨New.of_len (Ext.resolvedPos _ _ _) rfl,
                  fun _ _ hk => absurd hk (from_residual_ne hr1 _)⟩
              | Continue val =>
                rw [bind_eq_ok] at h; obtain ⟨i10, -, h⟩ := h
                rw [bind_eq_ok] at h; obtain ⟨i11, -, h⟩ := h
                rw [bind_eq_ok] at h; obtain ⟨v, -, h⟩ := h
                rw [bind_eq_ok] at h; obtain ⟨⟨r1, p1⟩, hp1, h⟩ := h
                simp only [uncurry_eq] at h
                have hnp1 : New NotBr p p1 :=
                  (New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial)
                rw [bind_eq_ok] at h; obtain ⟨cf1, -, h⟩ := h
                cases cf1 with
                | Break res =>
                  rw [bind_eq_ok] at h; obtain ⟨r2, hr2, h⟩ := h
                  have e := Result.ok_injective h
                  simp only [Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, -⟩ := e
                  exact ⟨hnp1, fun _ _ hk => absurd hk (from_residual_ne hr2 _)⟩
                | Continue val1 =>
                  rw [bind_eq_ok] at h; obtain ⟨⟨p2, first1⟩, hp2, h⟩ := h
                  simp only [uncurry_eq] at h
                  have hnp2 : New NotBr p p2 := hnp1.trans (link_new hp2)
                  rw [bind_eq_ok] at h; obtain ⟨mo, -, h⟩ := h
                  cases mo <;> dsimp only at h
                  case FrameExit frame =>
                    rw [bind_eq_ok] at h; obtain ⟨i12, -, h⟩ := h
                    rw [bind_eq_ok] at h; obtain ⟨⟨ws1, ar4⟩, -, h⟩ := h
                    simp only [uncurry_eq] at h
                    rw [bind_eq_ok] at h; obtain ⟨⟨r2, p3⟩, hp3, h⟩ := h
                    simp only [uncurry_eq] at h
                    rw [bind_eq_ok] at h; obtain ⟨cf2, -, h⟩ := h
                    cases cf2 with
                    | Continue val2 =>
                      rw [bind_eq_ok] at h; obtain ⟨⟨p4, first2⟩, hp4, h⟩ := h
                      simp only [uncurry_eq] at h
                      obtain ⟨hn, hb⟩ := tail_ret_new_nb h
                      exact ⟨hnp2.trans ((push_step_new hp3 trivial).trans ((link_new hp4).trans hn)), hb⟩
                    | Break res2 =>
                      rw [bind_eq_ok] at h; obtain ⟨r3, hr3, h⟩ := h
                      have e := Result.ok_injective h
                      simp only [Prod.mk.injEq] at e
                      obtain ⟨rfl, rfl, -⟩ := e
                      exact ⟨hnp2.trans (push_step_new hp3 trivial),
                        fun _ _ hk => absurd hk (from_residual_ne hr3 _)⟩
                  all_goals
                    obtain ⟨hn, hb⟩ := tail_ret_new_nb h
                    exact ⟨hnp2.trans hn, hb⟩
    · rw [if_neg h2] at h
      exact ⟨by show New NotBr p p'; new_auto, by nb_auto⟩

private theorem bs_call_body_nb {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : (do
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
      let (ms, ar1) ← mach_verify.segprod.reg p ar i s
      let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) ms
      let (ar2, args1) ←
        if collects then do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
          let (i2, ar3) ← mach_verify.segprod.reg p ar1 i1 s
          let args2 ← alloc.vec.Vec.push args i2
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
          let (i4, ar4) ← mach_verify.segprod.reg p ar3 i3 s
          let args3 ← alloc.vec.Vec.push args2 i4
          let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
          let (i6, ar5) ← mach_verify.segprod.reg p ar4 i5 s
          let args4 ← alloc.vec.Vec.push args3 i6
          ok (ar5, args4)
        else do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
          let (i2, ar3) ← mach_verify.segprod.reg p ar1 i1 s
          let args2 ← alloc.vec.Vec.push args i2
          ok (ar3, args2)
      let cret ← lift (UScalar.cast .U32 p.ri.cret)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
      let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
      let (ar4, roots) ←
        if collects then do
          let (roots1, ar5) ← mach_verify.segprod.call_roots p mf ar3 pos s
          ok (ar5, roots1)
        else ok (ar3, alloc.vec.Vec.new opt_verify.seg.Loc)
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
        (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1 roots) ws1), ar4)) = ok (r, ar')) :
    StepNB r := by
  intro k ws hr
  obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  have e := Result.ok_injective hx
  simp only [Prod.mk.injEq] at e
  have er := e.1.trans hr
  cases er
  trivial

private theorem bs_call_nb {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar')) :
    StepNB r := by
  unfold mach_verify.segprod.bs_call at hx
  split at hx
  · split at hx
    · intro k ws hr
      have e := Result.ok_injective hx
      simp only [Prod.mk.injEq] at e
      have er := e.1.trans hr
      cases er
    · exact bs_call_body_nb hx
  · exact bs_call_body_nb hx

set_option maxHeartbeats 3000000 in
theorem one_op_new_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.CallRt x0 x1)) p p' ∧ StepNB r := by
  cases x0 with
  | BsStartMatch | BsMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨⟨Ext.refl _, fun j b hj hb => by
      have : j < p.steps.val.length := (List.getElem?_eq_some_iff.mp hb).1
      omega⟩, bs_call_nb h1⟩
  | ApplyMfa =>
    obtain ⟨⟨-, -, h1⟩ | ⟨-, -, h1, -, -⟩ | ⟨-, h1, -, -⟩, -⟩ := one_op_applyMfa h
    · exact ⟨apply_mfa_tail_new h1, apply_mfa_tail_nb h1⟩
    · refine ⟨apply_handler_call_new h1, ?_⟩
      rcases apply_handler_call_cases h1 with ⟨⟨_, rfl⟩, -⟩ | ⟨_, _, _, _, rfl, -⟩
      · intro _ _ hk; cases hk
      · intro _ _ hk; cases hk; trivial
    · exact ⟨apply_mfa_call_new h1, apply_mfa_call_nb h1⟩
  | ApplyFun =>
    obtain ⟨⟨-, h1⟩ | ⟨-, h1, -, -⟩, -⟩ := one_op_applyFun h
    · exact ⟨apply_mfa_tail_new h1, apply_mfa_tail_nb h1⟩
    · exact ⟨apply_mfa_call_new h1, apply_mfa_call_nb h1⟩
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    constructor
    · show New NotBr p p'
      new_auto
    · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.TailJmpFunc x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.GrowStack x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FrameEnter x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FrameExit x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' .Ret) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' .Trap) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.LeaSym x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.PrimDesc x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.CallInd x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.TailJmpInd x0)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.LoadIdx x0 x1 x2 x3)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.Bswap x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.RorRI x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FloatBin x0 x1 x2 x3)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FloatSqrt x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FloatNeg x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.IntToFloat x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FloatToInt x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_new_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' (.FloatCmp x0 x1)) p p' ∧ StepNB r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · show New NotBr p p'
    new_auto
  · nb_auto

/-- **`one_op`'s new steps**: no failure condition, a branch only from a `Jcc`, with its condition
node; and the step handed back is no branch. -/
theorem one_op_new {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New (OpQ ar ar' op) p p' ∧ StepNB r := by
  cases op
  · exact one_op_new_Label h
  · exact one_op_new_MovRR h
  · exact one_op_new_MovRI h
  · exact one_op_new_Load h
  · exact one_op_new_Store h
  · exact one_op_new_Lea h
  · exact one_op_new_AluRR h
  · exact one_op_new_AluRI h
  · exact one_op_new_MulOvf h
  · exact one_op_new_Shift h
  · exact one_op_new_CmpRR h
  · exact one_op_new_CmpRI h
  · exact one_op_new_SetCC h
  · exact one_op_new_Jmp h
  · exact one_op_new_Jcc h
  · exact one_op_new_DivRem h
  · exact one_op_new_CallFunc h
  · exact one_op_new_CallRt h
  · exact one_op_new_TailJmpFunc h
  · exact one_op_new_GrowStack h
  · exact one_op_new_FrameEnter h
  · exact one_op_new_FrameExit h
  · exact one_op_new_Ret h
  · exact one_op_new_Trap h
  · exact one_op_new_LeaSym h
  · exact one_op_new_PrimDesc h
  · exact one_op_new_CallInd h
  · exact one_op_new_TailJmpInd h
  · exact one_op_new_LoadIdx h
  · exact one_op_new_Bswap h
  · exact one_op_new_RorRI h
  · exact one_op_new_FloatBin h
  · exact one_op_new_FloatSqrt h
  · exact one_op_new_FloatNeg h
  · exact one_op_new_IntToFloat h
  · exact one_op_new_FloatToInt h
  · exact one_op_new_FloatCmp h

/-! ## The produced segment's steps -/

section Steps

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA}
  {C : Nat → Option (Call mf sigs atoms)}

/-- **No produced step has a failure condition**: the walk makes no `Fails` choice on the target
side. -/
theorem step_fails_none (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep}
    (ha : steps[j]? = some a) : a.fails = opt_verify.seg.NONE := by
  obtain ⟨c, -, o, -⟩ := I.get j a ha
  cases o with
  | stepped hr hj same pre => exact same.2.2.1.symm
  | inCall lo hb same pre =>
    exact same.2.2.1.symm.trans ((one_op_new c.eq).1.new j _ lo hb).1

theorem skel_branch {k : StepKind} {cd t e : U32} (h : skel k = .Branch cd t e) :
    ∃ t' e', k = .Branch cd t' e' := by
  cases k <;> simp only [skel] at h <;> first
    | (cases h; done)
    | (cases h; exact ⟨_, _, rfl⟩)

/-- **A produced branch is a `Jcc`'s**: its call's op is `Jcc cond l`, and its condition node is
`SetCC(cond, InFlags, InFlags)` in the segment's arena. -/
theorem step_branch (I : Inv mf sigs atoms p0 steps ar C) (no : ar.overflow = false) {j : Nat}
    {a : SymStep} (ha : steps[j]? = some a) {cd th el : U32} (hk : a.kind = .Branch cd th el) :
    ∃ c cond l code f, C j = some c ∧ c.op = .Jcc cond l ∧ ssa_sym.sym.cond_code cond = ok code ∧
      ar.nodes.val[f.val]? = some BeamcProofs.CertCheck.Rebuild.flagsNode ∧
      ar.nodes.val[cd.val]? = some (.SetCC code f f) := by
  obtain ⟨c, hc, o, -⟩ := I.get j a ha
  cases o with
  | @stepped kind ws hr hj same pre =>
    obtain ⟨t', e', hk'⟩ := skel_branch (k := kind) (by
      have := same.1
      rw [hk] at this
      exact this)
    subst hk'
    exact ((one_op_new c.eq).2 _ ws hr).elim
  | @inCall lo b hb same pre =>
    obtain ⟨-, hq⟩ := (one_op_new c.eq).1.new j b lo hb
    rw [show skel b.kind = .Branch cd opt_verify.seg.NONE opt_verify.seg.NONE by
      rw [same.1, hk]; rfl] at hq
    cases hop : c.op with
    | Jcc cond l =>
      rw [hop] at hq
      obtain ⟨f, ar1, code, hf, hcode, hcn⟩ := hq
      have no' : c.arA.overflow = false := ovf_of_grows pre no
      have hn := BeamcProofs.CertCheck.AddSound.intern_node hcn pre.1 no'
      have hfn := BeamcProofs.CertCheck.AddSound.intern_node hf
        ((BeamcProofs.CertCheck.AddSound.intern_grows hcn).1.trans pre.1) hn.2.2
      exact ⟨c, cond, l, code, f, hc, hop, hcode, hfn.1, hn.1⟩
    | _ => rw [hop] at hq; exact hq.elim

/-- The word of a `SetCC` node on the flags leaf: the condition of the flags read. -/
theorem evalC_setCC_flags {A : WArena} {x : Nat} {code : U8} {f : U32}
    {cond : beamc_core.mach.Cond} (hx : A[x]? = some (.SetCC code f f))
    (hf : A[u f]? = some .InFlags) (hc : condOfCode code.val = some cond) (E : WEnv)
    (ρ : Nat → BitVec 64) (R : Reads) : evalC A E ρ R x = optWord (R.condition cond) := by
  unfold evalC evalW
  rw [hx]
  simp only [evalNode, hc, hf, isFlagsLeaf, and_self, ↓reduceIte]

/-- **A produced branch's condition word** (`T`: any arena the segment's grows to, the walk's):
at a machine state `m` it is the condition of `m`'s flags that the branch's `Jcc` tests. It is `0`,
the `else` arm's word, when the flags do not define the condition. -/
theorem branch_evalC (I : Inv mf sigs atoms p0 steps ar C) (no : ar.overflow = false) {j : Nat}
    {a : SymStep} (ha : steps[j]? = some a) {cd th el : U32} (hk : a.kind = .Branch cd th el)
    {T : XA} (pre : ar.nodes.val <+: T.nodes.val) :
    ∃ c cond l, C j = some c ∧ c.op = .Jcc cond l ∧
      ∀ (E : WEnv) (ρ : Nat → BitVec 64) (m : BeamcProofs.Sim.MState),
        evalC (wArena T) E ρ (Reads.ofState m) cd.val = optWord (m.condition cond) := by
  obtain ⟨c, cond, l, code, f, hc, hop, hcode, hf, hn⟩ := step_branch I no ha hk
  refine ⟨c, cond, l, hc, hop, fun E ρ m => ?_⟩
  have hn' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn
  have hf' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hf
  have hw : (wArena T)[cd.val]? = some (.SetCC code f f) := by
    simpa [ofExtracted] using w_node hn' (by simp [decodeLeaf])
  rw [evalC_setCC_flags hw (flags_w hf') (cond_code_ok hcode).1,
    BeamcProofs.RouteB.Checker.MachStepEffect.ofState_condition]

/-- **The arm the machine takes**: at a machine step from the branch's `Jcc`, the condition is
defined (`b`), the condition node's word is `boolWord b`, and the machine goes to the `Jcc`'s label
when `b` (the `then` arm, choice `0`) and to the next op otherwise (`else`, choice `1`). -/
theorem branch_arm (I : Inv mf sigs atoms p0 steps ar C) (no : ar.overflow = false) {j : Nat}
    {a : SymStep} (ha : steps[j]? = some a) {cd th el : U32} (hk : a.kind = .Branch cd th el)
    {T : XA} (pre : ar.nodes.val <+: T.nodes.val) :
    ∃ c cond l, C j = some c ∧ c.op = .Jcc cond l ∧
      ∀ (m m' : BeamcProofs.Sim.MState), m.pc = c.pos.val →
        BeamcProofs.Sim.MachStep mf.ops.val m m' →
        ∃ b, m.condition cond = some b ∧
          (∀ (E : WEnv) (ρ : Nat → BitVec 64),
            evalC (wArena T) E ρ (Reads.ofState m) cd.val = BeamcProofs.Sim.boolWord b) ∧
          (b = true → BeamcProofs.Sim.LabelAt mf.ops.val l m'.pc) ∧
          (b = false → m'.pc = m.pc + 1) := by
  obtain ⟨c, cond, l, hc, hop, hw⟩ := branch_evalC I no ha hk pre
  refine ⟨c, cond, l, hc, hop, fun m m' hpc st => ?_⟩
  have hat : mf.ops.val[m.pc]? = some (.Jcc cond l) := by rw [hpc, c.atOp, hop]
  rcases BeamcProofs.RouteB.Checker.MachStepEffect.jcc_post hat st with
    ⟨hb, k, hl, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨true, hb, fun E ρ => by rw [hw, hb]; rfl, fun _ => hl, fun h => absurd h (by decide)⟩
  · exact ⟨false, hb, fun E ρ => by rw [hw, hb]; rfl, fun h => absurd h (by decide), fun _ => rfl⟩

end Steps

end BeamcProofs.CertCheck.SegprodTrace
