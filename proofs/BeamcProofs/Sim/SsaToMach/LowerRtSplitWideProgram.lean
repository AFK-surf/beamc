/-
L1 (stage 101, Route B): the program with the split function and the program with the padded
function, side by side.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSites

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr

open private captureCounts from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- The split of `f` in slot `slot` of `p`: the split function `g` and the padded `u`. -/
structure Setup (p : ssa.SsaProgram) (slot : Usize) (f g u : ssa.SsaFunction) where
  atSlot : p.functions.val[slot.val]? = some f
  split : ∃ all, lower_rt.split_wide_ops_checked f all = ok (g, true)
  uShape : u = { f with blocks := u.blocks }
  ulen : u.blocks.val.length = g.blocks.val.length
  glen : g.blocks.val.length = f.blocks.val.length
  T : Nat → Nat
  T0 : T 0 = f.val_types.val.length
  blocks : ∀ b (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length) (h3 : b < u.blocks.val.length),
    SameShell f.blocks.val[b] g.blocks.val[b] ∧ SameShell g.blocks.val[b] u.blocks.val[b] ∧
    ∃ sites, Tri g.val_types.val (T b) f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val
      u.blocks.val[b].instrs.val (T (b + 1)) sites

theorem setup_exists {p : ssa.SsaProgram} {slot : Usize} {f g : ssa.SsaFunction} {all : U32}
    (atSlot : p.functions.val[slot.val]? = some f)
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true)) : ∃ u, Nonempty (Setup p slot f g u) := by
  obtain ⟨u, hu, ulen, glen, T, T0, each⟩ := exists_padded3 h
  exact ⟨u, ⟨⟨atSlot, ⟨all, h⟩, hu, ulen, glen, T, T0, each⟩⟩⟩

theorem Setup.g_header {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) :
    g.id = f.id ∧ g.mod_atom = f.mod_atom ∧ g.fun_atom = f.fun_atom ∧ g.conv = f.conv ∧
      g.param_types = f.param_types ∧ g.ret_types = f.ret_types ∧ f.val_types.val <+: g.val_types.val := by
  obtain ⟨all, h⟩ := s.split
  obtain ⟨i, m, fa, -, c, pt, rt, pre, -⟩ := split_checked_spec h
  exact ⟨i, m, fa, c, pt, rt, pre⟩

/-- `g` and `u` have the same layout. -/
theorem Setup.sameLayout {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : SameLayout g u where
  len := s.ulen
  params := by
    intro k h1 h2
    obtain ⟨-, ⟨-, hp, -⟩, -⟩ := s.blocks k (by rw [← s.glen]; exact h1) h1 h2
    exact hp
  rows := by
    intro k h1 h2
    obtain ⟨-, -, sites, r⟩ := s.blocks k (by rw [← s.glen]; exact h1) h1 h2
    exact r.length
  mod := (show u.mod_atom = f.mod_atom by rw [s.uShape]).trans s.g_header.2.1.symm

theorem Setup.twinFns {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : TwinFns g u := by
  obtain ⟨i, m, fa, c, pt, rt, -⟩ := s.g_header
  have hu := s.uShape
  have ui : u.id = f.id := by rw [hu]
  have um : u.mod_atom = f.mod_atom := by rw [hu]
  have uf : u.fun_atom = f.fun_atom := by rw [hu]
  have uc : u.conv = f.conv := by rw [hu]
  have up : u.param_types = f.param_types := by rw [hu]
  have ur : u.ret_types = f.ret_types := by rw [hu]
  exact ⟨s.sameLayout, ui.trans i.symm, um.trans m.symm, uf.trans fa.symm, uc.trans c.symm,
    up.trans pt.symm, ur.trans rt.symm⟩

/-- The closures a function creates. -/
def fnMakeFuns (h : ssa.SsaFunction) : List (Nat × Nat) :=
  h.blocks.val.flatMap fun b => makeFuns b.instrs.val

theorem Setup.makeFuns_eq {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : fnMakeFuns u = fnMakeFuns g := by
  unfold fnMakeFuns
  have lens : u.blocks.val.length = g.blocks.val.length := s.ulen
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [lens])
  intro k h1 h2
  simp only [List.getElem_map]
  have hk : k < g.blocks.val.length := by simpa using h2
  obtain ⟨-, -, sites, r⟩ := s.blocks k (by rw [← s.glen]; exact hk) hk (by rw [lens]; exact hk)
  rw [(Sites.Tri.makeFuns_eq r).1, (Sites.Tri.makeFuns_eq r).2]

theorem captureCounts_eq_flatMap (q : ssa.SsaProgram) :
    captureCounts q = q.functions.val.flatMap fnMakeFuns := by
  unfold captureCounts fnMakeFuns makeFuns
  rfl

/-- **The two programs are twins.** -/
theorem Setup.twinProgs {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : TwinProgs g u (replaceFunction p slot g) (replaceFunction p slot u) where
  fns := s.twinFns
  list := ⟨p.functions.val, slot.val, by simp [replaceFunction], by simp [replaceFunction]⟩
  exports := rfl
  literals := rfl
  records := rfl
  captures := by
    rw [captureCounts_eq_flatMap, captureCounts_eq_flatMap]
    simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_set]
    split
    · exact s.makeFuns_eq
    · rfl

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel
