import BeamcProofs.CertCheck.SrcAdvance
import BeamcProofs.SsaSym.SrcEdgePair
import BeamcProofs.RouteB.Checker.SwitchSrc
import BeamcProofs.RouteB.Checker.JustifiesSound

/-!
# The src side between two barriers (EVENT-STEP; LV)

Between two paired barriers the src walk of a path runs `Next` rows that pair nothing, taken failure
rows and the edges of `Jump` / `Branch` / `Switch` terminators, from block to block. `Sil` is such a
run of the walk; `sil_quiet`: the src machine follows it with steps that emit nothing, each from a
`Quiet` state (so `sil_det`: two runs from one state stop at the same barrier state), and the walk's
position holds of the state it ends in (`SrcAtPos`: the registers denoted by the walk's environment,
the decision invariant `Ok`). `SilEdge` is the walk's step from a block to the next: the machine takes at least one
step for it (`silEdge_quiet`, `ResPlus`). `sil_quiet` composes rule 8's lemmas: `src_rows_sound`, `src_taken_sound`,
`src_edge_sound` and `src_switch_sound` with their `Ok` halves (`OkStepSrc`).

Every arena of the run is asked to be in bounds (`ArOK`): all of them are prefixes of the path's last
src arena.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs)
open BeamcProofs.RouteB.Checker.JustifiesFrame (GTW FrW wordGrow_justifies gtw_derive_decision gtw_bool_val_justified)
open BeamcProofs.CertCheck.CutWalk (ContStep loop_trace)

variable {World : Type}

/-! ## The walk's step counter -/

/-- Two loops whose bodies agree up to a relation give related results. -/
theorem loop_sim {α β α' β' : Type} (body : α → Result (ControlFlow α β))
    (body' : α' → Result (ControlFlow α' β')) (R : α → α' → Prop) (S : β → β' → Prop)
    (hc : ∀ a a' b, R a a' → body a = ok (cont b) → ∃ b', body' a' = ok (cont b') ∧ R b b')
    (hd : ∀ a a' y, R a a' → body a = ok (done y) → ∃ y', body' a' = ok (done y') ∧ S y y')
    {x : α} {x' : α'} {y : β} (r : R x x') (h : loop body x = ok y) :
    ∃ y', loop body' x' = ok y' ∧ S y y' := by
  obtain ⟨xn, chain, last⟩ := loop_trace body x y h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on generalizing x' with
  | refl =>
    obtain ⟨y', hy, s⟩ := hd _ _ _ r last
    refine ⟨y', ?_, s⟩
    rw [loop, hy]
    simp
  | head hstep _ ih =>
    obtain ⟨b', hb, rb⟩ := hc _ _ _ r hstep
    obtain ⟨y', hy, s⟩ := ih rb
    refine ⟨y', ?_, s⟩
    rw [loop, hb]
    simpa using hy

/-- `bind_params` does not read the walk's step counter. -/
theorem bind_params_step {f : BeamcCore.Opt.ssa.SsaFunction} {p q : certcheck_mach.path_check.P}
    {n : Std.U32} {t : Std.U32} {a : Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f { p with step := n } t a = ok (true, q)) :
    ∃ q', certcheck_mach.path_check.bind_params f p t a = ok (true, q') ∧ q = { q' with step := n } := by
  unfold certcheck_mach.path_check.bind_params at h ⊢
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [hi]
  simp only [Std.bind_ok]
  rw [hsb]
  simp only [Std.bind_ok]
  dsimp only at h
  by_cases hc : (alloc.vec.Vec.len sb.params != Slice.len a) = true
  · rw [if_pos hc] at h
    simp at h
  · rw [if_neg hc] at h ⊢
    obtain ⟨q1, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    unfold certcheck_mach.path_check.bind_params_loop at hl
    have hc : ∀ (u u' : certcheck_mach.path_check.P × Std.Usize) (v : certcheck_mach.path_check.P × Std.Usize),
        (u.1 = { u'.1 with step := n } ∧ u.2 = u'.2) →
        certcheck_mach.path_check.bind_params_loop.body a sb.params u.1 u.2 = ok (cont v) →
        ∃ v', certcheck_mach.path_check.bind_params_loop.body a sb.params u'.1 u'.2 = ok (cont v') ∧
          (v.1 = { v'.1 with step := n } ∧ v.2 = v'.2) := by
      rintro ⟨x, j⟩ ⟨x', j'⟩ b ⟨ex, ej⟩ hb
      dsimp only at ex ej
      subst ex ej
      dsimp only at hb ⊢
      unfold certcheck_mach.path_check.bind_params_loop.body at hb ⊢
      dsimp only at hb ⊢
      split at hb
      · rename_i hlt
        rw [if_pos hlt]
        obtain ⟨i1, h1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨vi, h2, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, h3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨z, back⟩, h4, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨q1, h5, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hb
        subst hb
        refine ⟨({ x' with env := back i1 }, q1), ?_, rfl, rfl⟩
        rw [h1]; simp only [Std.bind_ok]
        rw [h2]; simp only [Std.bind_ok]
        rw [h3]; simp only [Std.bind_ok]
        rw [h4]; simp only [Std.bind_ok, uncurry_apply_pair]
        rw [h5]; simp only [Std.bind_ok]
      · simp at hb
    have hd : ∀ (u u' : certcheck_mach.path_check.P × Std.Usize) (v : certcheck_mach.path_check.P),
        (u.1 = { u'.1 with step := n } ∧ u.2 = u'.2) →
        certcheck_mach.path_check.bind_params_loop.body a sb.params u.1 u.2 = ok (done v) →
        ∃ v', certcheck_mach.path_check.bind_params_loop.body a sb.params u'.1 u'.2 = ok (done v') ∧
          v = { v' with step := n } := by
      rintro ⟨x, j⟩ ⟨x', j'⟩ y ⟨ex, ej⟩ hb
      dsimp only at ex ej
      subst ex ej
      dsimp only at hb ⊢
      unfold certcheck_mach.path_check.bind_params_loop.body at hb ⊢
      dsimp only at hb ⊢
      split at hb
      · obtain ⟨i1, h1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨vi, h2, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, h3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨z, back⟩, h4, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨q1, h5, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        simp at hb
      · rename_i hlt
        rw [if_neg hlt]
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
        exact ⟨x', rfl, hb.symm⟩
    obtain ⟨y', hy, s⟩ := loop_sim
      (fun (x : certcheck_mach.path_check.P × Std.Usize) =>
        certcheck_mach.path_check.bind_params_loop.body a sb.params x.1 x.2)
      (fun (x : certcheck_mach.path_check.P × Std.Usize) =>
        certcheck_mach.path_check.bind_params_loop.body a sb.params x.1 x.2)
      (fun x x' => x.1 = { x'.1 with step := n } ∧ x.2 = x'.2)
      (fun y y' => y = { y' with step := n }) hc hd (x := ({ p with step := n }, 0#usize))
      (x' := (p, 0#usize)) ⟨rfl, rfl⟩ hl
    refine ⟨y', ?_, s⟩
    have : certcheck_mach.path_check.bind_params_loop p a sb.params 0#usize = ok y' := by
      unfold certcheck_mach.path_check.bind_params_loop
      exact hy
    rw [this]
    first | done | rfl | simp

/-! ## The static facts and the walk's position -/

/-- What rule 8 needs of the src function, the lowered program and the src valuation. `Ls`: the
linked literals (`EnvSide`). -/
structure SrcStatics (Ls : Nat → Prop) (runtime : Runtime World) (code : Program) (names : ExtCtx)
    (f : BeamcCore.Opt.ssa.SsaFunction) (base m : Nat) (entry : List BeamcCore.Opt.ssa.ValId)
    (link : Link) (E : Env) : Prop where
  rows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b
  uniq : UniqueDefs f
  pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f
  pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f
  struct : BeamcProofs.Ssa.StructOK f
  dsafe : DstSafe f
  /-- The raw stack trace reaches `ReRaise` alone (EXC-RAW, `raw_flow_ok`). -/
  raw : RawFlow f
  envT : EnvTyped f E
  literals : E.literal = link.literal
  hnames : E.names = names.names
  /-- `Fresh` nodes have no src value (`CutCtx.SrcNames`). -/
  fresh : BeamcProofs.RouteB.Cut.Wexpand.SrcFreshNone E

/-- **Rule 9**: an accepted decision is the src condition's value (DECIDE-SOUND). -/
theorem SrcStatics.just {Ls : Nat → Prop} {runtime : Runtime World} {code : Program} {names : ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {E : Env} (S : SrcStatics Ls runtime code names f base m entry link E) :
    JustifiesFails E (Ok Ls f E) := justifiesFails_ok S.fresh

/-- The arena did not overflow, has room, and it and its prefixes are well formed, with linked literals only. -/
def ArOK (Ls : Nat → Prop) (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  a.overflow = false ∧ (absArena a).length + 4 < NONE ∧ FinUnder Ls a

/-- **The src machine is at the walk's position** `(b, k)` with walk state `(ar, ps)`. -/
structure SrcAtPos (Ls : Nat → Prop) (runtime : Runtime World) (code : Program)
    (f : BeamcCore.Opt.ssa.SsaFunction) (base m : Nat) (entry : List BeamcCore.Opt.ssa.ValId)
    (E : Env) (b k : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (s : State World) : Prop where
  md : s.currentModule = m
  pc : s.frame.point.pc = blockPc f base b + k
  env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b, k)
  reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, k)
  ok : Ok Ls f E ar ps
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s

abbrev SSt := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64

/-- A terminator whose edges stay in the function without a call. -/
def EdgeTerm (t : BeamcCore.Opt.ssa.SsaTerm) : Prop :=
  ((∃ d a, t = .Jump d a) ∨ ∃ c t1 a1 t2 a2, t = .Branch c t1 a1 t2 a2) ∨
    ∃ val kind cases dflt dargs, t = .Switch val kind cases dflt dargs

/-- **A run of the src walk that pairs no barrier**, from row `k` of block `b` to row `k'` of block
`b'` (a row index past the last row is the terminator). -/
inductive Sil (Ls : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) :
    Nat → Nat → SSt → Nat → Nat → SSt → Prop
  | refl (b k : Nat) (st : SSt) : Sil Ls f px b k st b k st
  | row {b' k' : Nat} {st' : SSt} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {ps ps1 : certcheck_mach.path_check.P} {w w1 : Std.U64} (bu kk : Std.Usize) (n : Std.U32)
      (lt : bu.val < f.blocks.val.length)
      (h : certcheck_mach.path_check.src_row ar f px ps bu kk false w = ok (.Next, ar1, ps1, w1))
      (np : ps1.next_pair = ps.next_pair) (fin : ArOK Ls ar1)
      (rest : Sil Ls f px bu.val (kk.val + 1) (ar1, { ps1 with step := n }, w1) b' k' st') :
      Sil Ls f px bu.val kk.val (ar, ps, w) b' k' st'
  | taken {b' k' : Nat} {st' : SSt} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {ps ps1 q : certcheck_mach.path_check.P} {w w1 : Std.U64} (bu kk : Std.Usize) (n : Std.U32)
      {t : Std.U32} {a : alloc.vec.Vec Std.U32} (lt : bu.val < f.blocks.val.length)
      (h : certcheck_mach.path_check.src_row ar f px ps bu kk true w = ok (.Left t a, ar1, ps1, w1))
      (np : ps1.next_pair = ps.next_pair)
      (bind : certcheck_mach.path_check.bind_params f { ps1 with step := n } t a.deref = ok (true, q))
      (fin : ArOK Ls ar1) (rest : Sil Ls f px t.val 0 (ar1, q, w1) b' k' st') :
      Sil Ls f px bu.val kk.val (ar, ps, w) b' k' st'
  | term {b' k' : Nat} {st' : SSt} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {ps ps1 q : certcheck_mach.path_check.P} {w w1 : Std.U64} (bu : Std.Usize) (n arm : Std.U32)
      {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
      (hb : f.blocks.val[bu.val]? = some blk) (ht : EdgeTerm blk.term)
      (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1))
      (bind : certcheck_mach.path_check.bind_params f { ps1 with step := n } t a.deref = ok (true, q))
      (fin : ArOK Ls ar1) (rest : Sil Ls f px t.val 0 (ar1, q, w1) b' k' st') :
      Sil Ls f px bu.val blk.instrs.val.length (ar, ps, w) b' k' st'

theorem Sil.trans {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b k b1 k1 b2 k2 : Nat} {st st1 st2 : SSt} (h : Sil Ls f px b k st b1 k1 st1)
    (h' : Sil Ls f px b1 k1 st1 b2 k2 st2) : Sil Ls f px b k st b2 k2 st2 := by
  induction h with
  | refl => exact h'
  | row bu kk n lt h np fin _ ih => exact .row bu kk n lt h np fin (ih h')
  | taken bu kk n lt h np bind fin _ ih => exact .taken bu kk n lt h np bind fin (ih h')
  | term bu n arm hb ht h bind fin _ ih => exact .term bu n arm hb ht h bind fin (ih h')

/-- **A step of the walk from a block to the next**: the last step of `Sil`'s `taken` and `term`. -/
inductive SilEdge (Ls : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) :
    Nat → Nat → SSt → Nat → SSt → Prop
  | taken {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {ps ps1 q : certcheck_mach.path_check.P} {w w1 : Std.U64} (bu kk : Std.Usize) (n : Std.U32)
      {t : Std.U32} {a : alloc.vec.Vec Std.U32} (lt : bu.val < f.blocks.val.length)
      (h : certcheck_mach.path_check.src_row ar f px ps bu kk true w = ok (.Left t a, ar1, ps1, w1))
      (np : ps1.next_pair = ps.next_pair)
      (bind : certcheck_mach.path_check.bind_params f { ps1 with step := n } t a.deref = ok (true, q))
      (fin : ArOK Ls ar1) : SilEdge Ls f px bu.val kk.val (ar, ps, w) t.val (ar1, q, w1)
  | term {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {ps ps1 q : certcheck_mach.path_check.P} {w w1 : Std.U64} (bu : Std.Usize) (n arm : Std.U32)
      {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
      (hb : f.blocks.val[bu.val]? = some blk) (ht : EdgeTerm blk.term)
      (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1))
      (bind : certcheck_mach.path_check.bind_params f { ps1 with step := n } t a.deref = ok (true, q))
      (fin : ArOK Ls ar1) : SilEdge Ls f px bu.val blk.instrs.val.length (ar, ps, w) t.val (ar1, q, w1)

theorem SilEdge.sil {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b k t b' k' : Nat} {st st1 st' : SSt} (h : SilEdge Ls f px b k st t st1) (rest : Sil Ls f px t 0 st1 b' k' st') :
    Sil Ls f px b k st b' k' st' := by
  cases h with
  | taken bu kk n lt h np bind fin => exact .taken bu kk n lt h np bind fin rest
  | term bu n arm hb ht h bind fin => exact .term bu n arm hb ht h bind fin rest

/-- **A run that is not empty**: its first step, then the rest. -/
def ResPlus (P : State World → Prop) (runtime : Runtime World) (code : Program) (s : State World) (tr : Trace)
    (s' : State World) : Prop :=
  ∃ e s1 es, P s ∧ BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s1 ∧
    ResVia P runtime code s1 es s' ∧ tr = e ++ es

theorem ResPlus.via {P : State World → Prop} {runtime : Runtime World} {code : Program} {s s' : State World}
    {tr : Trace} (h : ResPlus P runtime code s tr s') : ResVia P runtime code s tr s' := by
  obtain ⟨_, _, _, q, h1, r, rfl⟩ := h
  exact .step q h1 r

theorem ResPlus.after {P : State World → Prop} {runtime : Runtime World} {code : Program}
    {s s1 s2 : State World} {tr tr' : Trace} (h' : ResPlus P runtime code s1 tr' s2)
    (h : ResVia P runtime code s tr s1) : ResPlus P runtime code s (tr ++ tr') s2 := by
  cases h with
  | refl s => exact h'
  | step q h1 r => exact ⟨_, _, _, q, h1, r.trans h'.via, List.append_assoc _ _ _⟩

/-! ## One step of the run -/

theorem ResSteps.trans {runtime : Runtime World} {code : Program} {s s1 s2 : State World}
    {tr tr' : Trace} (h : ResSteps runtime code s tr s1) (h' : ResSteps runtime code s1 tr' s2) :
    ResSteps runtime code s (tr ++ tr') s2 := by
  induction h with
  | refl => simpa using h'
  | step h1 _ ih => rw [List.append_assoc]; exact .step h1 (ih h')

/-- `justifies`' frame, whatever it answers. -/
theorem jframe_any :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) := by
  intro ar ps px d node holds b w ar' w' h _ _
  have fr : FrW ar ar' := wordGrow_justifies gtw_derive_decision h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2⟩
  exact ⟨g.absPre, absWF_wordGrow g⟩

theorem justOk_any {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn Ls ar' → Ok Ls f V ar ps → Ok Ls f V ar' ps :=
  fun _ _ _ _ _ _ _ _ _ _ h fin o => justOk_of h fin.1 fin.2.1 fin.2.2 o

/-- `bool_val_justified`'s frame, whatever it answers. -/
theorem bvjFrame_any {f : BeamcCore.Opt.ssa.SsaFunction} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) := by
  intro ar ps d node holds b w ar' w' h _ _
  have fr : FrW ar ar' := gtw_bool_val_justified _ h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2⟩
  exact ⟨g.absPre, absWF_wordGrow g⟩

theorem bvjOk_any {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn Ls ar' → Ok Ls f V ar ps → Ok Ls f V ar' ps := by
  intro ar ps d node holds b w ar' w' h fin o
  have fr : FrW ar ar' := gtw_bool_val_justified _ h
  exact Ok.growWords ⟨fr.1.1, fr.2⟩ fin.1 fin.2.1 fin.2.2 o

/-- **The src machine takes the walk's step from a block to the next**, with at least one step of its own, emitting
nothing. -/
theorem silEdge_quiet {runtime : Runtime World} {code : Program} {names : ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {E : Env} {Ls : Nat → Prop} (S : SrcStatics Ls runtime code names f base m entry link E)
    {px : BeamcCore.Opt.certfmt.PathExt} {b k t : Nat} {st st' : SSt} (run : SilEdge Ls f px b k st t st') :
    ∀ s : State World, SrcAtPos Ls runtime code f base m entry E b k st.1 st.2.1 s →
      ∃ s' tr, ResPlus (Quiet f base m) runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
        SrcAtPos Ls runtime code f base m entry E t 0 st'.1 st'.2.1 s' ∧ ProcKeep s s' := by
  cases run with
  | @taken ar ar1 ps ps1 q w w1 bu kk n t a lt h np bind fin =>
    intro s hs
    obtain ⟨nov, bd, fu⟩ := fin
    have wf : (absArena ar).WF := hs.ok.2.1.1
    obtain ⟨q', bind', rfl⟩ := bind_params_step bind
    obtain ⟨okT, ok1, -⟩ := ok_src_taken h wf nov bd
      (fun v i hv ne => ⟨(hs.env.1 v i hv ne).1, hs.env.2.2.2.1 v i hv ne⟩) S.envT S.dsafe
      jframe_forall justOk_forall fu hs.ok (fun _ _ _ _ _ _ tk => (takenExc_pairs tk np).elim)
      (fun _ _ _ _ _ _ tk => by
        obtain ⟨-, -, _, _, _, _, _, -, hp, -, -, hbo⟩ := tk
        have h1 := BeamcProofs.SsaSym.Ext.prim_bo_row_next_pair hbo
        have h2 := BeamcProofs.SsaSym.Ext.pair_barrier_next hp
        have h1v := congrArg (·.val) h1
        have hnp := congrArg (·.val) np
        omega)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcb => by
        obtain ⟨-, -, -, -, _, _, -, -, -, -, -, -, -, -, hnp1, -⟩ :=
          BeamcProofs.SsaSym.Ext.call_bif_apply_row_left_meta hcb
        have hnp := congrArg (·.val) np
        omega)
    obtain ⟨nd, s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1, pk1⟩ := src_taken_sound runtime code names
      (S.rows _ lt) h np bind' ⟨hs.md, hs.pc⟩ hs.env wf nov bd S.literals S.hnames
      S.uniq S.pscope hs.reach S.just (fun a q q' h1 h2 h3 => Ok.lits h1 h2 h3) okT hs.safe S.raw
    obtain ⟨tblk, -, -, -, bl, bq, -⟩ := bind_params_spec bind'
    replace ok1 := ok1 (nd.congr rfl (Prod.mk.inj bq).1.symm)
    obtain ⟨blk, ins, hb, hi, nk⟩ := src_taken_quiet h np S.just (by omega)
    exact ⟨s1, tr1, ⟨_, _, [], ⟨hs.md, _, blk, hb, .inl ⟨_, ins, hi, hs.pc, nk⟩⟩, st1, .refl _,
      (List.append_nil _).symm⟩, er1, ⟨md1, by simpa using pc1, env1, rc1, Ok.lits (q := ps1) bl bq ok1,
      safeFrom_next hs.safe st1⟩, pk1⟩
  | @term ar ar1 ps ps1 q w w1 bu n arm t a blk hb ht h bind fin =>
    intro s hs
    obtain ⟨nov, bd, fu⟩ := fin
    have wf : (absArena ar).WF := hs.ok.2.1.1
    have lt : bu.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨q', bind', rfl⟩ := bind_params_step bind
    obtain ⟨tblk, -, -, -, bl, bq, -⟩ := bind_params_spec bind'
    rcases ht with hj | ⟨val, kind, cs, dflt, dargs, hsw⟩
    · obtain ⟨okT, ok1, -⟩ := ok_src_goto hb hj h wf nov bd S.envT jframe_forall justOk_forall S.dsafe
        (fun v i hv ne => ⟨(hs.env.1 v i hv ne).1, hs.env.2.2.2.1 v i hv ne⟩) jframe_any justOk_any
        bvjFrame_any bvjOk_any fu hs.ok
      obtain ⟨nd, s1, e1, s0, es1, q1, st1, run1, er1, md1, pc1, env1, wf1, rc1, pk1⟩ := src_edge_sound runtime code names
        (S.rows _ lt) hb hj h bind' ⟨hs.md, hs.pc⟩ hs.env wf nov bd S.uniq S.pterm hs.reach S.just
        (fun a q q' h1 h2 h3 => Ok.lits h1 h2 h3) okT hs.safe
        S.struct S.dsafe S.literals S.hnames S.pscope S.rows jframe_any
        (bool_val_justified_ok S.fresh) bvjFrame_any S.raw
      replace ok1 := ok1 (nd.congr rfl (Prod.mk.inj bq).1.symm)
      exact ⟨s1, e1 ++ es1, ⟨_, _, _, q1, st1, run1, rfl⟩, er1, ⟨md1, by simpa using pc1, env1, rc1,
        Ok.lits (q := ps1) bl bq ok1, safeFrom_resSteps (ResVia.step q1 st1 run1).steps hs.safe⟩, pk1⟩
    · obtain ⟨s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1, ok1, pk1⟩ := src_switch_sound runtime code names
        (S.rows _ lt) hb hsw h bind' ⟨hs.md, hs.pc⟩ hs.env nov bd S.uniq S.pterm hs.reach
        S.envT S.dsafe S.struct jframe_forall' jframe_forall_false' justOk_forall' justOk_forall_false' S.just (swRangeOk_ok S.fresh) fu hs.ok hs.safe S.raw
      have nb : ¬ BeamcProofs.SsaSym.Ext.LeftTerm blk.term := by
        rw [hsw]; rintro (⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩) <;> cases e
      exact ⟨s1, tr1, ⟨_, _, [], quiet_term hb ⟨hs.md, hs.pc⟩ nb, st1, .refl _, (List.append_nil _).symm⟩, er1,
        ⟨md1, by simpa using pc1, env1, rc1, Ok.lits rfl rfl ok1, safeFrom_next hs.safe st1⟩, pk1⟩

/-- **A silent src run, step by step**: every state the src machine leaves is `Quiet` (a row with no
barrier key, or a terminator that is no `LeftTerm`), and the run keeps the outside world, the
mailbox and the pid (`ProcKeep`, CUT-WORLD-AHEAD). -/
theorem sil_quiet {runtime : Runtime World} {code : Program} {names : ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {E : Env} {Ls : Nat → Prop} (S : SrcStatics Ls runtime code names f base m entry link E)
    {px : BeamcCore.Opt.certfmt.PathExt} {b k b' k' : Nat} {st st' : SSt} (run : Sil Ls f px b k st b' k' st') :
    ∀ s : State World, SrcAtPos Ls runtime code f base m entry E b k st.1 st.2.1 s →
      ∃ s' tr, ResVia (Quiet f base m) runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
        SrcAtPos Ls runtime code f base m entry E b' k' st'.1 st'.2.1 s' ∧ ProcKeep s s' := by
  induction run with
  | refl b k st => exact fun s h => ⟨s, [], .refl s, rfl, h, .refl s⟩
  | @row b' k' st' ar ar1 ps ps1 w w1 bu kk n lt h np fin _ ih =>
    intro s hs
    obtain ⟨nov, bd, fu⟩ := fin
    have wf : (absArena ar).WF := hs.ok.2.1.1
    have okS : OkStep E (Ok Ls f E) (fun a => KidsIn a ∧ ArenaWF a ∧ LitsIn Ls a) f px bu :=
      okStep_src S.envT S.dsafe jframe_forall justOk_forall
    obtain ⟨ok1, s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1, pk1⟩ := src_rows_sound runtime code names
      (S.rows _ lt)
      (RowsNext.step (ps'' := { ps1 with step := n }) kk rfl h ⟨rfl, rfl, rfl, rfl⟩ np (.refl _ _))
      ⟨hs.md, hs.pc⟩ hs.env wf nov bd S.literals S.hnames S.uniq S.pscope
      hs.reach S.just fu (fun a q q' h1 h2 h3 => Ok.lits h1 h2 h3) okS hs.ok hs.safe S.dsafe S.raw
    obtain ⟨s2, tr2, st2, er2, at2, pk2⟩ := ih s1 ⟨md1, pc1, env1, rc1, ok1,
      safeFrom_resSteps st1.steps hs.safe⟩
    exact ⟨s2, tr1 ++ tr2, st1.trans st2, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, at2, pk1.trans pk2⟩
  | taken bu kk n lt h np bind fin _ ih =>
    intro s hs
    obtain ⟨s1, tr1, st1, er1, at1, pk1⟩ := silEdge_quiet S (.taken bu kk n lt h np bind fin) s hs
    obtain ⟨s2, tr2, st2, er2, at2, pk2⟩ := ih s1 at1
    exact ⟨s2, tr1 ++ tr2, st1.via.trans st2, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, at2, pk1.trans pk2⟩
  | term bu n arm hb ht h bind fin _ ih =>
    intro s hs
    obtain ⟨s1, tr1, st1, er1, at1, pk1⟩ := silEdge_quiet S (.term bu n arm hb ht h bind fin) s hs
    obtain ⟨s2, tr2, st2, er2, at2, pk2⟩ := ih s1 at1
    exact ⟨s2, tr1 ++ tr2, st1.via.trans st2, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, at2, pk1.trans pk2⟩

/-- `sil_quiet` without the states in between. -/
theorem sil_sound {runtime : Runtime World} {code : Program} {names : ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {E : Env} {Ls : Nat → Prop} (S : SrcStatics Ls runtime code names f base m entry link E)
    {px : BeamcCore.Opt.certfmt.PathExt} {b k b' k' : Nat} {st st' : SSt} (run : Sil Ls f px b k st b' k' st') :
    ∀ s : State World, SrcAtPos Ls runtime code f base m entry E b k st.1 st.2.1 s →
      ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
        SrcAtPos Ls runtime code f base m entry E b' k' st'.1 st'.2.1 s' := by
  intro s hs
  obtain ⟨s', tr, h, er, at', -⟩ := sil_quiet S run s hs
  exact ⟨s', tr, h.steps, er, at'⟩

/-! ## The end of a silent run is unique -/

/-- The walk is at a row with a barrier key that is no `Add` / `Sub`: so is the src machine. -/
theorem SrcAtPos.atRow {runtime : Runtime World} {code : Program}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {E : Env} {Ls : Nat → Prop} {b k : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {s : State World}
    (h : SrcAtPos Ls runtime code f base m entry E b k ar ps s) {blk : BeamcCore.Opt.ssa.SsaBlock}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {key} (hb : f.blocks.val[b]? = some blk)
    (hi : blk.instrs.val[k]? = some ins)
    (hkey : certcheck_mach.path_check.barrier_key ins = Result.ok (some key)) (na : addSub ins = false)
    (nf : funArityPrim ins = false) :
    AtBarrier f base s :=
  ⟨b, blk, hb, .inl ⟨k, ins, key, hi, h.pc, hkey, na, nf⟩⟩

/-- The walk is at a `LeftTerm`: so is the src machine. -/
theorem SrcAtPos.atBif {runtime : Runtime World} {code : Program}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {E : Env} {Ls : Nat → Prop} {b k : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {s : State World}
    (h : SrcAtPos Ls runtime code f base m entry E b k ar ps s) {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[b]? = some blk) (hk : k = blk.instrs.val.length)
    (ht : BeamcProofs.SsaSym.Ext.LeftTerm blk.term) : AtBarrier f base s :=
  ⟨b, blk, hb, .inr ⟨by rw [h.pc, hk], ht⟩⟩

/-- **`sil_det`**: two silent runs of the src machine from one state that both stop at a barrier row
or a `LeftTerm` end in the same state, with the same events, whatever paths they follow. -/
theorem sil_det {runtime : Runtime World} {code : Program} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base m : Nat} {s s1 s2 : State World} {tr1 tr2 : Trace}
    (h1 : ResVia (Quiet f base m) runtime code s tr1 s1)
    (h2 : ResVia (Quiet f base m) runtime code s tr2 s2)
    (e1 : AtBarrier f base s1) (e2 : AtBarrier f base s2) : s1 = s2 ∧ tr1 = tr2 :=
  h1.det h2 e1.not_quiet e2.not_quiet

end BeamcProofs.RouteB.Cut.Word
