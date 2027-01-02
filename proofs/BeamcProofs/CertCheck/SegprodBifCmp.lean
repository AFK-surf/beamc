import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.BarNcKeepRun
import BeamcProofs.CertCheck.RowKeep
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.RtRow
import BeamcProofs.RouteB.E2.ApplyMfaProd
import BeamcProofs.SsaSym.Extracted

/-!
# The register frame of the producer's `B_BIFCMP` step (P4, for BIFCMP-WALK)

`B_BIFCMP` is the only barrier that does not collect (`certcheck_mach::barrier_collects`:
`op != B_BIFCMP`); `next_event` resolves it in place (`Ev::Gc`, BIFCMP-WALK's `cohAtP_bifcmp`). Its
register frame there, the registers the step does not write keep their word across the call, comes
from the producer and the call's row:

* **Only `CallRt BifCmp` makes a `B_BIFCMP` step** (`origin_bifcmp`), among the ops the machine runs
  as a runtime call (`MachEv.AbiTable.calleeAt`: `CallRt`, `GrowStack`, `CallFunc`): no such op
  pushes one inside its call (`ExtB`: the steps a call pushes before the walk's own are not
  `B_BIFCMP` ones), and the step an op returns is `B_BIFCMP` only for `CallRt BifCmp`
  (`step_bifcmp_op`: `Send` is `B_SEND`, `CallFunc` `B_CALL_DIRECT` / `B_CALL_BIF`, a table row
  `RT_ENTRIES`' `Fresh` barrier, none 16; an admitted primitive's is 7; the rest are `Gc` / `Done`).
* Its writes are `call_clobbers_pinned_kept [cret]`'s locations (`one_op_bifCmp`), so a role
  register the step does not write is a CSR, SP, `ctx`, `heap` or `reds` (`BarNcKeep`):
  `keepRoles_bifcmp` (every role register; P1's `regs1`) and `keepW_bifcmp` (the registers the walk
  state holds, `RegsIn`).
* The machine half, `keep` (the call keeps those five), is the BifCmp row's register frame
  (`keep_of_rowSat`, `RowKeep.rowSat_keeps`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodBifCmp

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.MachInv

/-! ## Steps that are not a `B_BIFCMP` barrier -/

/-- A step that is not a `B_BIFCMP` barrier. -/
def NotBif (a : SymStep) : Prop :=
  ∀ op imm args roots, a.kind = .Barrier op imm args roots → op ≠ mach_verify.segprod.B_BIFCMP

theorem NotBif.same {a b : SymStep} (h : NotBif a) (s : Same a b) : NotBif b := by
  intro op imm args roots hk
  have hs := s.1
  rw [hk] at hs
  cases ha : a.kind with
  | Barrier o i ar r =>
    rw [ha] at hs
    simp only [skel, opt_verify.seg.StepKind.Barrier.injEq] at hs
    obtain ⟨rfl, -, -, -⟩ := hs
    exact h _ _ _ _ ha
  | Branch c t e => rw [ha] at hs; simp [skel] at hs
  | _ => rw [ha] at hs; simp [skel] at hs

/-- **A producer call that pushes no `B_BIFCMP` barrier**: `Ext`, and every step at or past the
old length is `NotBif`. -/
structure ExtB (p p' : mach_verify.segprod.Prod) : Prop where
  ext : Ext p p'
  new : ∀ j b, p.steps.val.length ≤ j → p'.steps.val[j]? = some b → NotBif b

theorem ExtB.refl (p : mach_verify.segprod.Prod) : ExtB p p :=
  ⟨Ext.refl p, fun j b hj hb => by
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega⟩

theorem ExtB.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : ExtB p1 p2) (h2 : ExtB p2 p3) :
    ExtB p1 p3 := by
  refine ⟨h1.ext.trans h2.ext, fun j b hj hb => ?_⟩
  by_cases hl : j < p2.steps.val.length
  · obtain ⟨b2, hb2, s⟩ := h2.ext.mono.get j _ (List.getElem?_eq_getElem hl)
    rw [hb] at hb2
    cases hb2
    exact (h1.new j _ hj (List.getElem?_eq_getElem hl)).same s
  · exact h2.new j b (by omega) hb

/-- A call that keeps the step count. -/
theorem ExtB.of_len {p p' : mach_verify.segprod.Prod} (e : Ext p p')
    (hl : p'.steps.val.length = p.steps.val.length) : ExtB p p' :=
  ⟨e, fun j b hj hb => by
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega⟩

theorem push_step_extB {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p'))
    (nb : ∀ op imm args roots, kind = .Barrier op imm args roots →
      op ≠ mach_verify.segprod.B_BIFCMP) : ExtB p p' := by
  refine ⟨push_step_ext h, fun j b hj hb => ?_⟩
  rcases push_step_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  · rw [hs] at hb
    have hl := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_append, List.length_singleton] at hl
    have ej : j = p.steps.val.length := by omega
    subst ej
    rw [List.getElem?_append_right (le_refl _)] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact nb

theorem push_end_extB {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : ExtB p p' := by
  refine ⟨push_end_ext h, fun j b hj hb => ?_⟩
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  · rw [hs] at hb
    have hl := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_append, List.length_singleton] at hl
    have ej : j = p.steps.val.length := by omega
    subst ej
    rw [List.getElem?_append_right (le_refl _)] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    intro op imm args roots hk
    cases hk

theorem link_extB {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) : ExtB p p' :=
  ExtB.of_len (link_ext h) (link_mono h).2.1

theorem push_edge_extB {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : ExtB p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact ExtB.refl _
  · exact push_end_extB h1

theorem push_rt_clobbers_extB {p p' : mach_verify.segprod.Prod} {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) :
    ExtB p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  have e1 : ExtB p p1 := push_step_extB hp1 (fun _ _ _ _ hk => by cases hk)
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
    exact e1.trans (link_extB hp2)

theorem excb_extB {p p' : mach_verify.segprod.Prod} {exc : Bool} {val : U32}
    (h : (if exc = true then do
        let v ← alloc.vec.Vec.push p.exc_branches val
        ok { p with exc_branches := v }
      else ok p) = ok p') : ExtB p p' := by
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨v, -, h⟩ := h
    cases Result.ok_injective h
    exact ExtB.of_len (Ext.excBranches _ _) rfl
  · cases Result.ok_injective h
    exact ExtB.refl _

theorem rt_row_call_extB {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : ExtB p x.2.1 := by
  rw [rt_row_call_p hx]; exact ExtB.refl _

theorem call_ind_extB {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} {reg : U8}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod}
    (hx : mach_verify.segprod.call_ind p mf pos reg = ok x) : ExtB p x.2 := by
  refine ⟨call_ind_ext hx, fun j b hj hb => ?_⟩
  unfold mach_verify.segprod.call_ind at hx
  repeat' (first
    | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
    | (split at hx))
  all_goals first
    | (cases Result.ok_injective hx
       have := (List.getElem?_eq_some_iff.mp hb).1
       simp at this
       omega)

theorem ExtB.setKind {p : mach_verify.segprod.Prod} {i : Usize} {ss : SymStep}
    {back : SymStep → alloc.vec.Vec SymStep} {sk : StepKind}
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SymStep) p.steps i =
      ok (ss, back))
    (hsk : skel ss.kind = skel sk) :
    ExtB p { p with steps := back { ss with kind := sk } } := by
  obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
  refine ExtB.of_len (Ext.setKind hidx hsk) ?_
  show (back _).val.length = _
  rw [hset]; simp

/-- The barrier number of two equal barrier steps. -/
theorem bar_op_eq {b b' : U32} {i i' : alloc.vec.Vec U64} {a a' : alloc.vec.Vec U32}
    {r r' : alloc.vec.Vec opt_verify.seg.Loc} {w w' : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.Op.Step (.Barrier b i a r) w =
      mach_verify.segprod.Op.Step (.Barrier b' i' a' r') w') : b = b' := by
  cases h; rfl

/-- The barrier numbers other producer patterns use are not `B_BIFCMP`. -/
theorem b_call_bif_ne : mach_verify.segprod.B_CALL_BIF ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_BIFCMP; decide
theorem b_call_direct_ne : mach_verify.segprod.B_CALL_DIRECT ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_CALL_DIRECT mach_verify.segprod.B_BIFCMP; decide
theorem b_send_ne : mach_verify.segprod.B_SEND ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_SEND mach_verify.segprod.B_BIFCMP; decide

theorem b_call_apply_ne : mach_verify.segprod.B_TAIL_APPLY ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_BIFCMP; decide

theorem b_call_apply_ne' : mach_verify.segprod.B_CALL_APPLY ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_BIFCMP; decide

theorem b_tail_fun_ne : mach_verify.segprod.B_TAIL_FUN ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_TAIL_FUN mach_verify.segprod.B_BIFCMP; decide

theorem b_call_fun_ne : mach_verify.segprod.B_CALL_FUN ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_CALL_FUN mach_verify.segprod.B_BIFCMP; decide

set_option hygiene false in
macro "nb_tac" : tactic => `(tactic| (
  intro _ _ _ _ hk
  cases hk
  all_goals
    first
      | exact b_call_bif_ne
      | exact b_call_direct_ne
      | exact b_send_ne
      | exact b_call_apply_ne
      | exact b_tail_fun_ne
      | exact hop))

set_option hygiene false in
macro "extb_step" : tactic => `(tactic| (
  first
    | refine (push_step_extB hx (by nb_tac)).trans ?_
    | refine (push_end_extB hx).trans ?_
    | refine (push_edge_extB hx).trans ?_
    | refine (link_extB hx).trans ?_
    | refine (push_rt_clobbers_extB hx).trans ?_
    | refine (excb_extB hx).trans ?_
    | refine (ExtB.of_len (Ext.resolved _ _) rfl).trans ((push_step_extB hx (by nb_tac)).trans ?_)
    | refine (ExtB.of_len (Ext.resolvedPos _ _ _) rfl).trans ((push_step_extB hx (by nb_tac)).trans ?_)
    | refine (rt_row_call_extB hx).trans ?_
    | refine (apply_mfa_tail_extB hx (by first | exact b_call_apply_ne | exact b_tail_fun_ne)).trans ?_
    | refine (apply_mfa_call_extB hx).trans ?_
    | refine (call_ind_extB hx).trans ?_
    | skip))

set_option hygiene false in
macro "extb_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (extb_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "extb_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact ExtB.refl _
    | exact ExtB.of_len (Ext.resolved _ _) rfl
    | exact ExtB.of_len (Ext.resolvedPos _ _ _) rfl
    | exact ExtB.of_len (Ext.excBranches _ _) rfl
    | exact ExtB.setKind ‹_› (by simp_all [skel])))

set_option hygiene false in
macro "extb_auto" : tactic => `(tactic| (
  repeat' (first
    | extb_leaf
    | extb_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-- **`packed_export_call`** leaves `p` unchanged. -/
private theorem packed_export_call_p {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) : p' = p := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h; exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h; exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  rw [if_neg h2] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h; exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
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
  · rw [if_pos harg] at h; exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h; exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  rw [if_pos hb1] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  | Break residual =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm

set_option maxHeartbeats 3000000 in
theorem one_op_extB_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ExtB p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    extb_auto
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; extb_leaf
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
          extb_auto
          · have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            have hp := packed_export_call_p (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx
            rw [e.2.1.symm.trans hp]
            exact ExtB.of_len (Ext.resolvedPos _ _ _) rfl
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            extb_leaf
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
                extb_leaf
              · rw [if_pos rfl] at h
                extb_auto
            · rw [if_pos rfl] at h
              extb_auto
    · rw [if_neg h2] at h
      extb_auto

/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) pushes no step. -/
theorem apply_mfa_call_extB {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) : ExtB p p' := by
  rcases apply_mfa_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, -, rfl⟩
  · exact ExtB.refl _
  · exact ExtB.of_len (Ext.resolvedPos _ _ _) rfl

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) pushes no `B_BIFCMP` barrier. -/
theorem apply_mfa_tail_extB {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev'))
    (hop : op ≠ mach_verify.segprod.B_BIFCMP) : ExtB p p' := by
  unfold mach_verify.segprod.apply_tail at h
  extb_auto

set_option maxHeartbeats 3000000 in
theorem one_op_extB_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ExtB p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  extb_auto

set_option maxHeartbeats 1000000 in
theorem one_op_extB_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ExtB p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  extb_auto

/-- The ops the machine runs as a runtime call (`MachEv.AbiTable.calleeAt`). -/
def RtOp : beamc_core.mach.MachOp → Prop
  | .CallRt .. | .GrowStack .. | .CallFunc .. => True
  | _ => False

theorem rtOp_of_callee {W : Type} {tbl : BeamcProofs.Sim.MachEv.AbiTable W}
    {prog : BeamcProofs.Sim.MachEv.Prog} {f pc : Nat} {c : BeamcProofs.Sim.MachEv.Callee}
    {op : beamc_core.mach.MachOp}
    (hc : tbl.calleeAt prog f pc = some c) (hop : prog.opAt f pc = some op) : RtOp op := by
  unfold BeamcProofs.Sim.MachEv.AbiTable.calleeAt at hc
  rw [hop] at hc
  cases op <;> simp_all [RtOp]

theorem one_op_extB {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {op : beamc_core.mach.MachOp}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} (hop : RtOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ExtB p p' := by
  cases op <;> simp only [RtOp] at hop
  · exact one_op_extB_CallFunc h
  · exact one_op_extB_CallRt h
  · exact one_op_extB_GrowStack h

/-! ## The step an op returns -/

set_option maxHeartbeats 2000000 in
/-- `RT_ENTRIES`' rows that `rt_row_call` turns into a barrier (`Fresh`: `MakeFun`; `Arith`) are not `B_BIFCMP`. -/
theorem rt_entry_step_ne {i : Usize} {e : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_entry_at i = ok e)
    (hf : e.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      e.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) : e.barrier ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.linear.table.rt_entry_at at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold Array.index_usize at h
  split at h
  · simp at h
  rename_i x hx
  cases Result.ok_injective h
  have hm : e ∈ a.val := List.mem_of_getElem? hx
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  iterate 4 (obtain ⟨_, _, ha⟩ := (bind_eq_ok _ _ _).mp ha)
  have ea := Result.ok_injective ha
  subst ea
  unfold mach_verify.segprod.B_BIFCMP
  simp [Array.make] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
      mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY, mach_verify.linear.table.BAR_ADD,
      mach_verify.linear.table.BAR_SUB, mach_verify.linear.table.BAR_MUL]

theorem rt_row_step_ne {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hf : r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) : r.barrier ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.linear.table.rt_row mach_verify.linear.table.rt_row_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun o => ∀ r, o = some r → (r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) → r.barrier ≠ mach_verify.segprod.B_BIFCMP)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h r rfl hf
  intro i y _ step
  unfold mach_verify.linear.table.rt_row_loop.body at step
  obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
  dsimp only at step
  split at step
  · have e := Result.ok_injective step
    simp only [ControlFlow.done.injEq] at e
    subst e
    intro r hr; cases hr
  · obtain ⟨e, he, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · have e' := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      intro r hr hf
      cases hr
      exact rt_entry_step_ne he hf
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step

/-- The symbols whose `CallRt` is `rt_row_call` (T14's `RowSym` and `GrowStack`). -/
def RowSym' : beamc_core.mach.RtSym → Prop
  | .GrowStack => True
  | s => BeamcProofs.RouteB.E2.RowSym s

theorem one_op_callRt_row' {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {sym : beamc_core.mach.RtSym} {k : U32} (hs : RowSym' sym)
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start on_path
      first prev sub = ok (r, p', ar', sp', on', first', prev', sub')) :
    mach_verify.segprod.rt_row_call p mf sigs ar pos sp sym = ok (r, p', ar') := by
  unfold mach_verify.segprod.one_op at h
  cases sym <;> simp only [RowSym', BeamcProofs.RouteB.E2.RowSym] at hs <;>
  · dsimp only at h
    obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    exact h1

/-- **A `B_BIFCMP` step is `CallRt BifCmp`'s**, among the runtime-call ops. -/
theorem step_bifcmp_op {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {op : beamc_core.mach.MachOp}
    {pos start : Usize} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hop : RtOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args roots) ws), p', ar', sp', on',
        first', prev', sub')) :
    ∃ k, op = .CallRt .BifCmp k := by
  cases op <;> simp only [RtOp] at hop
  case GrowStack x =>
    obtain ⟨_, _, _, _, _, hk, -⟩ := SegprodGcInline.one_op_growStack h
    cases hk
  case CallFunc func k =>
    -- the direct-BIF thunk, the packed resolver, a native thunk (refused), a compiled function
    by_cases hb : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok func
    · obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect hb h
      obtain ⟨_a1, _k, -, -, _m, _f, _n, -, -, _args, _ar1, -, -, _ws, _ar2, _roots, _imm, -, -, -,
        ho⟩ := BeamcProofs.RouteB.E2.call_bif_direct_ok hc
      exact absurd (bar_op_eq ho).symm b_call_bif_ne
    by_cases hm : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ :=
        BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hm h
      rcases hbr with ⟨hb', -⟩ | ⟨hb', -⟩
      · exact absurd hb'.symm b_call_bif_ne
      · exact absurd hb'.symm b_call_apply_ne'
    by_cases hd : func.val < 4294967040
    · obtain ⟨-, -, _np, _nr, -, _args, _ar1, -, _rets, -, _ws, _ar2, _roots, _imm, -, -, -, ho⟩ :=
        BeamcProofs.RouteB.E2.one_op_callFunc hd h
      exact absurd (bar_op_eq ho).symm b_call_direct_ne
    · exfalso
      unfold mach_verify.segprod.one_op at h
      obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases e1 : func = t1
      · subst e1; exact hb ht1
      rw [if_neg e1] at h
      obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases e2 : func = t2
      · subst e2; exact hm ht2
      rw [if_neg e2] at h
      by_cases hge : func >= 4294967040#u32
      · rw [if_pos hge] at h
        have e := Result.ok_injective h; simp at e
      · exfalso; apply hge
        simp only [ge_iff_le, not_lt] at hd ⊢
        scalar_tac
  case CallRt sym k =>
    by_cases hr : RowSym' sym
    · have hrc := one_op_callRt_row' hr h
      obtain ⟨_nt, r, -, hrow, -, -, -, -, hres⟩ :=
        BeamcProofs.RouteB.E2.rt_row_call_ok hrc
      rcases hres with ⟨_, _, -, -, ⟨hf, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
        ⟨-, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨hf, -, ha⟩
      · exact absurd (bar_op_eq ho).symm (rt_row_step_ne hrow (.inl hf))
      · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hp hq
        exact absurd (bar_op_eq ho) (by unfold mach_verify.segprod.B_BIFCMP; decide)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
          BeamcProofs.RouteB.E2.arith_call_ok ha
        exact absurd (bar_op_eq ho).symm (rt_row_step_ne hrow (.inr hf))
    cases sym <;> simp [RowSym', BeamcProofs.RouteB.E2.RowSym] at hr
    case Yield =>
      obtain ⟨_, _, -, -, -, hk, -⟩ :=
        SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial h
      cases hk
    case GcAlloc =>
      obtain ⟨_, _, -, -, -, hk, -⟩ :=
        SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial h
      cases hk
    case Raise =>
      obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise h
      cases ho
    case ApplyMfa =>
      obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyMfa_step h
      exact absurd (bar_op_eq ho).symm b_call_apply_ne'
    case ApplyFun =>
      obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyFun_step h
      exact absurd (bar_op_eq ho).symm b_call_fun_ne
    case BifCmp => exact ⟨k, rfl⟩
    case Send =>
      obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
        BeamcProofs.RouteB.E2.one_op_send h
      exact absurd (bar_op_eq ho).symm b_send_ne
    case BsStartMatch | BsMatch =>
      unfold mach_verify.segprod.one_op at h
      obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      have step : ∀ {mf : BeamcCore.Mach.mach.PhysMachFunction} {p : mach_verify.segprod.Prod}
          {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
          {r : core.result.Result mach_verify.segprod.Op U16} {k ws},
          mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar') →
          r = .Ok (.Step k ws) →
          ∃ imm args roots, k = .Barrier op imm args roots := by
        intro mf p ar ar' pos s op collects r k ws hx hr
        have body : ∀ {r}, (do
          let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
          let (ms, ar1) ← mach_verify.segprod.reg p ar i s
          if collects then do
            let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
            let o ← mach_verify.segprod.const_before mf pos i1
            match o with
            | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
            | some c1 => do
              let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
              let o1 ← mach_verify.segprod.const_before mf pos i2
              match o1 with
              | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
              | some f => do
                let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c1
                let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
                let o2 ← mach_verify.segprod.const_before mf pos i3
                let (ar2, imm1, args) ←
                  match o2 with
                  | none => do
                    let (i4, ar3) ← mach_verify.segprod.reg p ar1 i3 s
                    let args1 ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i4
                    ok (ar3, imm, args1)
                  | some bits => do
                    let imm2 ← alloc.vec.Vec.push imm bits
                    ok (ar1, imm2, alloc.vec.Vec.new U32)
                let imm2 ← alloc.vec.Vec.push imm1 f
                let args1 ← alloc.vec.Vec.push args ms
                let cret ← lift (UScalar.cast .U32 p.ri.cret)
                let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
                let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
                if collects then do
                  let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
                  ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                    (opt_verify.seg.StepKind.Barrier op imm2 args1 roots) ws1), ar4)
                else
                  ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                    (opt_verify.seg.StepKind.Barrier op imm2 args1
                      (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)
          else do
            let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
            let (i2, ar2) ← mach_verify.segprod.reg p ar1 i1 s
            let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i2
            let args1 ← alloc.vec.Vec.push args ms
            let cret ← lift (UScalar.cast .U32 p.ri.cret)
            let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
            let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
            if collects then do
              let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1 roots) ws1), ar4)
            else
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1
                  (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar') →
            r = .Ok (.Step k ws) → ∃ imm args roots, k = .Barrier op imm args roots := by
          intro r hb hst
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases collects
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
            cases (e'.1.trans hst); exact ⟨_, _, _, rfl⟩
          · simp only [↓reduceIte] at hb
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨o, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            cases o with
            | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
            | some c1 =>
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨o1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              cases o1 with
              | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
              | some f =>
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
                cases (e'.1.trans hst); exact ⟨_, _, _, rfl⟩
        unfold mach_verify.segprod.bs_call at hx
        split at hx
        · split at hx
          · have e' := Result.ok_injective hx; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hr)
          · exact body hx hr
        · exact body hx hr
      obtain ⟨_, _, _, hbar⟩ := step h1 rfl
      have heq := (opt_verify.seg.StepKind.Barrier.inj hbar).1
      first
        | exact absurd heq (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_BIFCMP; decide)
        | exact absurd heq (by unfold mach_verify.segprod.B_BS_MATCH mach_verify.segprod.B_BIFCMP; decide)

/-! ## The origin of a `B_BIFCMP` step -/

/-- **A `B_BIFCMP` step of the producer is `CallRt BifCmp`'s barrier**, its writes the locations of
`call_clobbers_pinned_kept [cret]` on the call's producer state (the first one's value replaced). -/
theorem origin_bifcmp {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {c : Call mf sigs atoms} {arF : XA} {j : Nat} {a : SymStep}
    (o : OriginAt c arF j a) (hop : RtOp c.op)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots) :
    ∃ ar3 ws ar4, mach_verify.segprod.call_clobbers_pinned_kept c.pB ar3
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (ws, ar4) ∧
      ∀ w ∈ ws.val, ∃ w' ∈ a.writes.val, w'.loc = w.loc := by
  cases o with
  | inCall lo hb same pre =>
    exfalso
    have eb := one_op_extB hop c.eq
    exact eb.new _ _ lo hb |>.same same _ _ _ _ hk rfl
  | @stepped kind ws hr hj same pre =>
    have hkind : kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots := by
      have s1 := same.1
      simp only [fresh] at s1
      rw [hk] at s1
      cases kind <;> simp_all [skel]
    subst hkind
    have heq := c.eq
    rw [hr] at heq
    obtain ⟨k, hk'⟩ := step_bifcmp_op hop heq
    have heq' := heq
    rw [hk'] at heq'
    obtain ⟨-, -, _a3, _ex, _x, _y, _z, _a1, _a2, _ar1, _ar2, ar3, ws0, ar4, _n, i4, _ar5, _q, ws1,
      _args, _v, -, -, -, -, -, -, -, hcc, _e, -, -, -, -, h0, hws1, -, -, ho⟩ :=
      BeamcProofs.RouteB.E2.one_op_bifCmp heq'
    refine ⟨ar3, ws0, ar4, hcc, fun w hw => ?_⟩
    have hwr : a.writes = ws := same.2.1.symm
    have hws : ws = ws1 := by
      simp only [mach_verify.segprod.Op.Step.injEq] at ho
      exact ho.2
    rw [hwr, hws, hws1]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨(ws0.val.set 0 { ws0.val[0] with val := i4 })[i]'(by simpa using hi),
      List.getElem_mem .., ?_⟩
    rw [List.getElem_set]
    split
    · rename_i e0
      subst e0
      rfl
    · rfl

/-! ## `keepW` at the walk's `B_BIFCMP` barrier -/

/-- `regs_of`'s `heap` / `reds`. -/
theorem regs_of_heap_reds {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of ri = ok r) : r.heap = ri.heap ∧ r.reds = ri.reds := by
  unfold mach_verify.segprod.regs_of at h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- **The BifCmp row's register frame** (`RowKeep.rowSat_keeps`): a non-collecting row that
resumes at the next op and keeps `heap` / `reds` keeps x86-64's CSRs, SP, `ctx`, `heap` and `reds`,
the producer's registers of `X86_REGS`. -/
theorem keep_of_rowSat {W : Type} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : BeamcProofs.Sim.MachEv.AbiRow} {s s' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace}
    (h : BeamcProofs.Sim.MachEv.RowSat BeamcProofs.Sim.MachEv.Arch.x86 abi prog runtime signals row
      s tr s')
    (hres : row.resumes = .next) (hc : row.collects = false)
    (hk : BeamcProofs.Sim.MachEv.Arch.x86.heapReg ∈ row.regsKept ∧
      BeamcProofs.Sim.MachEv.Arch.x86.redsReg ∈ row.regsKept)
    {pr : mach_verify.segprod.Regs} (hpr : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok pr) :
    ∀ q : U32, SegprodClobbers.CsrX86 q ∨ q = UScalar.cast .U32 pr.sp ∨ q = UScalar.cast .U32 pr.ctx ∨
      q = UScalar.cast .U32 pr.heap ∨ q = UScalar.cast .U32 pr.reds →
      s'.m.regs q.val = s.m.regs q.val := by
  obtain ⟨-, hs, hcx⟩ := SegprodGcSite.regs_of_fields hpr
  obtain ⟨hh, hr⟩ := regs_of_heap_reds hpr
  intro q hq
  refine RowKeep.rowSat_keeps h hres hc q.val ?_
  have cv : ∀ x : U8, (UScalar.cast .U32 x : U32).val = x.val := fun x =>
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨-, xs, xc⟩ := SegprodGcSite.x86_regs_arch
  have xh : beamc_core.mach.X86_REGS.heap.val = BeamcProofs.Sim.MachEv.Arch.x86.heapReg := by
    unfold beamc_core.mach.X86_REGS; rfl
  have xr : beamc_core.mach.X86_REGS.reds.val = BeamcProofs.Sim.MachEv.Arch.x86.redsReg := by
    unfold beamc_core.mach.X86_REGS; rfl
  rcases hq with hq | rfl | rfl | rfl | rfl
  · exact .inl (RowKeep.csr_x86 hq)
  · right; right; left
    rw [cv, hs]; exact xs
  · right; left
    rw [cv, hcx]; exact xc
  · right; right; right
    rw [cv, hh, xh]; exact hk.1
  · right; right; right
    rw [cv, hr, xr]; exact hk.2

/-- **The registers the walk state holds keep their word across a `B_BIFCMP` step** (the form of
`BarNcRegs.regsOld_nc`'s `keepW`): the walk state `st` (of an accepted `check_mach` with `cut_abi`'s roles: `hin`) holds a
node in register `r`, and the barrier step `stp` at `step` (a `B_BIFCMP` step, pushed by the call
`c` the producer's table assigns it, `I`, which the machine runs as a runtime call, `hop`) does not
write `r`: the call keeps `r`'s word, given that it keeps the CSRs, SP, `ctx`, `heap` and `reds`
(`keep`, `keep_of_rowSat`). -/
theorem keepW_bifcmp {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {s : opt_verify.seg.Segment} {arF : XA}
    {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 s.steps.val arF C)
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hp0 : mach_verify.segprod.regs_of ri = ok p0.ri)
    {abi : certcheck_mach.path_check.Abi}
    (hroles : mach_verify.segprod.reg_roles target = ok abi.reg_roles)
    {st : certcheck_mach.MState} (hin : BeamcProofs.CertCheck.RegsIn.RegsIn
      (BarNcKeepRun.InRoles abi) st)
    {step : U32} {stp : SymStep} (hstp : s.steps.val[step.val]? = some stp)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots)
    (hop : ∀ c, C step.val = some c → RtOp c.op)
    {regA regB : Nat → BitVec 64}
    (keep : ∀ q : U32, SegprodClobbers.CsrX86 q ∨ q = UScalar.cast .U32 p0.ri.sp ∨
      q = UScalar.cast .U32 p0.ri.ctx ∨ q = UScalar.cast .U32 p0.ri.heap ∨
      q = UScalar.cast .U32 p0.ri.reds → regB q.val = regA q.val) :
    ∀ r y, RegHolds st r y →
      (∀ stp', s.steps.val[step.val]? = some stp' → ∀ j (hj : j < stp'.writes.val.length),
        ∀ r' : U32, stp'.writes.val[j].loc = .Reg r' → r'.val ≠ r) → regB r = regA r := by
  obtain ⟨c, hc, o, -⟩ := I.get _ _ hstp
  have hri0 : c.pB.ri = p0.ri := (I.lp _ _ hc).2.ri
  obtain ⟨ar3, ws, ar4, hcc, hloc⟩ := origin_bifcmp o (hop c hc) hk
  have hrg : mach_verify.segprod.regs_of ri = ok c.pB.ri := by rw [hri0]; exact hp0
  intro r y hr hw
  refine BarNcKeepRun.keepW_checkMachPK hin hri hroles hrg hcc (writes := stp.writes.val) hloc
    (fun q hq => keep q (by rw [hri0] at hq; exact hq)) r y hr ?_
  intro j hj r' hl
  exact hw stp hstp j hj r' hl

/-- **The role registers a `B_BIFCMP` step does not write keep their word across the call**
(BIFCMP-WALK's register frame, P1's `regs1` for `cohAtP_bifcmp`): as `keepW_bifcmp`, for every
register of `cut_abi`'s roles, not only those the walk state holds before the step (`reg_get`
registers new ones while the arguments are resolved; the state after the writes holds role
registers only, `RegsIn`). -/
theorem keepRoles_bifcmp {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {s : opt_verify.seg.Segment} {arF : XA}
    {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 s.steps.val arF C)
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hp0 : mach_verify.segprod.regs_of ri = ok p0.ri)
    {abi : certcheck_mach.path_check.Abi}
    (hroles : mach_verify.segprod.reg_roles target = ok abi.reg_roles)
    {step : U32} {stp : SymStep} (hstp : s.steps.val[step.val]? = some stp)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots)
    (hop : ∀ c, C step.val = some c → RtOp c.op)
    {regA regB : Nat → BitVec 64}
    (keep : ∀ q : U32, SegprodClobbers.CsrX86 q ∨ q = UScalar.cast .U32 p0.ri.sp ∨
      q = UScalar.cast .U32 p0.ri.ctx ∨ q = UScalar.cast .U32 p0.ri.heap ∨
      q = UScalar.cast .U32 p0.ri.reds → regB q.val = regA q.val) :
    ∀ r, BarNcKeepRun.InRoles abi r →
      (∀ j (hj : j < stp.writes.val.length) (r' : U32), stp.writes.val[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r := by
  obtain ⟨c, hc, o, -⟩ := I.get _ _ hstp
  have hri0 : c.pB.ri = p0.ri := (I.lp _ _ hc).2.ri
  obtain ⟨ar3, ws, ar4, hcc, hloc⟩ := origin_bifcmp o (hop c hc) hk
  have hrg : mach_verify.segprod.regs_of ri = ok c.pB.ri := by rw [hri0]; exact hp0
  intro r hr hw
  exact BarNcKeep.keepW_callClobbersPK (Holds := fun r _ => BarNcKeepRun.InRoles abi r)
    (roles := alloc.vec.Vec.deref abi.reg_roles) hri hrg hroles
    (by simp [BeamcProofs.Ssa.deref_val]) (fun r _ h => h) hcc (writes := stp.writes.val) hloc
    (fun q hq => keep q (by rw [hri0] at hq; exact hq)) r 0 hr hw

end BeamcProofs.CertCheck.SegprodBifCmp
