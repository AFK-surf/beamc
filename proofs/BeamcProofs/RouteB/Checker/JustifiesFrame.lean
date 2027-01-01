import BeamcProofs.RouteB.Checker.ArenaFrame
import BeamcProofs.CertCheck.ArenaOk

/-!
# `JUSTIFIES-GROW`: the decision check only extends the arena (B3)

`justifies` threads the arena through `word_rule` (`FromTgtWord`) and `derive_decision` (`Derive`);
every other decision returns it unchanged. For every result, accepted or not, the output arena frames
the input (`Fr`: sticky overflow, and an accepted output extends the input). Built on LV's frame
crawler (`ArenaFrame`, the prefix of LV's `U1Frame`). The `Derive` case is a hypothesis here (`derive_decision`'s frame).
-/

namespace BeamcProofs.RouteB.Checker.JustifiesFrame

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Wexpand (no_ovf_grows no_ovf_mul_grows is_small_grows eq_lit_grows shift_grows)

theorem gt_no_ovf {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} {neg : Bool} :
    GT ar (certcheck_word.no_ovf ar lits a b neg) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (no_ovf_grows h)

theorem gt_no_ovf_mul {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} :
    GT ar (certcheck_word.no_ovf_mul ar lits a b) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (no_ovf_mul_grows h)

theorem gt_is_small {ar : Arena} {lits : certcheck_word.Lits} {x : U32} :
    GT ar (certcheck_word.is_small ar lits x) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (is_small_grows h)

theorem gt_eq_lit {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} :
    GT ar (certcheck_word.eq_lit ar lits a b) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (eq_lit_grows h)

theorem gt_shift {ar : Arena} {op : beamc_core.mach.ShiftOp} {a : U32} {amt : U8} :
    GT ar (ssa_sym.sym.Arena.shift ar op a amt) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (shift_grows h)

theorem gt_ite {α : Type} {ar : Arena} {c : Prop} [Decidable c] {t e : Result α} {g : α → Arena}
    (ht : c → GT ar t g) (he : ¬ c → GT ar e g) : GT ar (if c then t else e) g := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h


/-! ## Frames that add only machine-word nodes (`FrW`, for `JUSTIFIES-OK`'s `WordGrow`) -/

open BeamcProofs.RouteB.Checker.MachInv (ofExtractedLeaf decodeLeaf) in
/-- Every node `b` has past `a` is a machine-word (non-value) node. -/
def NewWords (a b : Arena) : Prop :=
  ∀ j x, a.nodes.val.length ≤ j → b.nodes.val[j]? = some x →
    BeamcProofs.SsaSym.W.isValueNode (ofExtractedLeaf x) = false

/-- `b` extends `a` (sticky overflow) by machine-word nodes only, preserving `MAX_NODES = 2^20`. -/
def FrW (a b : Arena) : Prop :=
  BeamcProofs.RouteB.Cut.Wexpand.Grows a b ∧ NewWords a b ∧
    (a.nodes.val.length ≤ 2 ^ 20 → b.nodes.val.length ≤ 2 ^ 20)

theorem FrW.refl (a : Arena) : FrW a a :=
  ⟨BeamcProofs.RouteB.Cut.Wexpand.Grows.refl a,
    fun j x hj hx => absurd (List.getElem?_eq_some_iff.mp hx).1 (by omega), id⟩

theorem FrW.trans {a b c : Arena} (h1 : FrW a b) (h2 : FrW b c) : FrW a c := by
  refine ⟨h1.1.trans h2.1, fun j x hj hx => ?_, fun ha => h2.2.2 (h1.2.2 ha)⟩
  by_cases hb : j < b.nodes.val.length
  · obtain ⟨t, ht⟩ := h2.1.1
    rw [← ht, List.getElem?_append_left hb] at hx
    exact h1.2.1 j x hj hx
  · exact h2.2.1 j x (by omega) hx

theorem FrW.fr {a b : Arena} (h : FrW a b) : Fr a b := Fr.of_grows h.1

/-- Every result `x` of `m` extends `ar` to `g x` by word nodes only. -/
def GTW {α : Type} (ar : Arena) (m : Result α) (g : α → Arena) : Prop :=
  ∀ x, m = ok x → FrW ar (g x)

theorem GTW.gt {α : Type} {ar : Arena} {m : Result α} {g : α → Arena} (h : GTW ar m g) : GT ar m g :=
  fun x hx => (h x hx).fr

theorem gtw_ok {α : Type} {ar : Arena} {a : α} {g : α → Arena} (h : FrW ar (g a)) :
    GTW ar (ok a) g := by
  intro x hx; cases Result.ok_injective hx; exact h

theorem gtw_bind {α β : Type} {ar : Arena} {m : Result α} {k : α → Result β} {g1 : α → Arena}
    {g2 : β → Arena} (hm : GTW ar m g1) (hk : ∀ x, m = ok x → GTW (g1 x) (k x) g2) :
    GTW ar (Std.bind m k) g2 := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
  exact (hm x hx).trans (hk x hx y hy)

theorem gtw_bind_pure {α β : Type} {ar : Arena} {m : Result α} {k : α → Result β}
    {g2 : β → Arena} (hk : ∀ x, m = ok x → GTW ar (k x) g2) : GTW ar (Std.bind m k) g2 :=
  gtw_bind (g1 := fun _ => ar) (fun _ _ => FrW.refl ar) hk

theorem gtw_bind_fst {γ β : Type} {ar : Arena} {m : Result (Arena × γ)} {k : Arena × γ → Result β}
    {g2 : β → Arena} (hm : GTW ar m (fun x => x.1)) (hk : ∀ x, m = ok x → GTW x.1 (k x) g2) :
    GTW ar (Std.bind m k) g2 := gtw_bind hm hk

theorem gtw_bind_snd {γ β : Type} {ar : Arena} {m : Result (γ × Arena)} {k : γ × Arena → Result β}
    {g2 : β → Arena} (hm : GTW ar m (fun x => x.2)) (hk : ∀ x, m = ok x → GTW x.2 (k x) g2) :
    GTW ar (Std.bind m k) g2 := gtw_bind hm hk

theorem gtw_bind_snd1 {γ δ β : Type} {ar : Arena} {m : Result (γ × Arena × δ)}
    {k : γ × Arena × δ → Result β} {g2 : β → Arena} (hm : GTW ar m (fun x => x.2.1))
    (hk : ∀ x, m = ok x → GTW x.2.1 (k x) g2) : GTW ar (Std.bind m k) g2 := gtw_bind hm hk

theorem gtw_loop {α β : Type} (body : α → Result (ControlFlow α β)) (ga : α → Arena)
    (gb : β → Arena)
    (hb : ∀ x, GTW (ga x) (body x) (fun r => match r with | ControlFlow.cont x' => ga x' | ControlFlow.done y => gb y))
    (x : α) : GTW (ga x) (loop body x) gb := by
  have := BeamcProofs.Opt.Escape.loop_success body (fun x' => FrW (ga x) (ga x'))
    (fun y => FrW (ga x) (gb y)) (fun x1 x2 i s => i.trans (hb x1 _ s))
    (fun x1 y i s => i.trans (hb x1 _ s))
  exact fun y hy => this x y (FrW.refl _) hy

theorem gtw_ite {α : Type} {ar : Arena} {c : Prop} [Decidable c] {t e : Result α} {g : α → Arena}
    (ht : c → GTW ar t g) (he : ¬ c → GTW ar e g) : GTW ar (if c then t else e) g := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

open BeamcProofs.RouteB.Checker.MachInv (ofExtractedLeaf) in
/-- Interning a machine-word node adds only it. -/
theorem gtw_intern {ar : Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : BeamcProofs.SsaSym.W.isValueNode (ofExtractedLeaf n) = false) :
    GTW ar (ssa_sym.sym.Arena.intern ar n) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h
  refine ⟨BeamcProofs.RouteB.Cut.Wexpand.intern_grows h, fun j x hj hx => ?_,
    fun ha => BeamcProofs.CertCheck.ArenaOk.intern_small h ha⟩
  rcases (BeamcProofs.CertCheck.ArenaFacts.intern_nodes h).1 with e | e
  · rw [e] at hx; exact absurd (List.getElem?_eq_some_iff.mp hx).1 (by omega)
  · rw [e] at hx
    rcases (by omega : j = ar.nodes.val.length ∨ ar.nodes.val.length < j) with rfl | hlt
    · rw [List.getElem?_append_right (le_refl _)] at hx
      simp at hx; subst hx; exact hn
    · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx

open Lean Meta Elab Tactic in
/-- The head constant of the computation `m` of a goal `GT ar m g`. -/
def gtHeadOf (e : Expr) : MetaM (Option Name) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOf ``GT || e.isAppOf ``GTW then
    let args := e.getAppArgs
    if h : 2 < args.size then
      let m ← whnfR (args[2]).headBeta.consumeMData
      return m.consumeMData.getAppFn.constName?
  return none

open Lean Meta Elab Tactic in
/-- **`jknown`**: apply the frame lemma (an arena primitive, or a hook `j…` in context) whose
computation has the goal's head constant; fail at once when none does (no unification is tried
against a lemma with another head, so a failing step does not unfold the code). -/
elab "jknown" : tactic => withMainContext do
  let goal ← getMainGoal
  let some hd ← gtHeadOf (← goal.getType) | throwError "jknown: not a frame goal"
  let mut cands : Array Expr := #[]
  for n in [``gt_imm, ``gt_intern, ``gt_add, ``gt_wexpand, ``gt_no_ovf, ``gt_no_ovf_mul, ``gt_is_small,
      ``gt_eq_lit, ``gt_shift] do
    cands := cands.push (← mkConstWithFreshMVarLevels n)
  for ld in ← getLCtx do
    if !ld.isImplementationDetail && ld.userName.toString.startsWith "j" then
      cands := cands.push ld.toExpr
  cands := cands.push (← mkConstWithFreshMVarLevels ``gtw_intern)
  for c in cands do
    let hc ← forallTelescope (← instantiateMVars (← inferType c)) fun _ b => gtHeadOf b
    if hc == some hd then
      try
        replaceMainGoal (← goal.apply c)
        return
      catch _ => pure ()
  throwError "jknown: no frame lemma for {hd}"

open Lean Meta Elab Tactic in
/-- Succeeds when the goal's computation has head `n`. -/
elab "jhead " n:ident : tactic => withMainContext do
  let some hd ← gtHeadOf (← getMainTarget) | throwError "jhead: not a frame goal"
  let want ← realizeGlobalConstNoOverloadWithInfo n
  unless hd == want do throwError "jhead: {hd}"

open Lean Meta Elab Tactic in
/-- Succeeds when the goal's computation is literally a monadic bind (no unfolding: a call is not a
bind even if its body is one). -/
elab "jbind" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT || e.isAppOf ``GTW do throwError "jbind: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "jbind"
  let m := args[2]!.headBeta.consumeMData
  unless m.isAppOf ``Bind.bind || m.isAppOf ``Aeneas.Std.bind do throwError "jbind: not a bind"

open Lean Meta Elab Tactic in
/-- A `match` (a `let (x, y) := p`) on a pair variable: case on the variable, so the match reduces. -/
elab "jcasesdiscr" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT || e.isAppOf ``GTW do throwError "jcasesdiscr: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "jcasesdiscr"
  let m := args[2]!.headBeta.consumeMData
  let some app ← matchMatcherApp? m | throwError "jcasesdiscr: not a match"
  let rec pairVar (x : Expr) (fuel : Nat) : MetaM (Option FVarId) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let x := x.consumeMData
      if x.isFVar then
        if (← whnf (← inferType x)).isAppOf ``Prod then return some x.fvarId!
        return none
      if x.isAppOfArity ``Prod.mk 4 then
        if let some v ← pairVar x.appFn!.appArg! fuel then return some v
        return ← pairVar x.appArg! fuel
      return none
  for d in app.discrs do
    if let some v ← pairVar d 8 then
      let gs ← (← getMainGoal).cases v
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "jcasesdiscr: no pair variable"

open Lean Meta Elab Tactic in
/-- A pair variable the goal's computation mentions: case on it (a `let (x, y) := p` the matcher
detection above misses). -/
elab "jcasespair" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT || e.isAppOf ``GTW do throwError "jcasespair: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "jcasespair"
  let m := args[2]!
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if !(m.containsFVar ld.fvarId) then continue
    if (← whnf ld.type).isAppOf ``Prod then
      let gs ← (← getMainGoal).cases ld.fvarId
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "jcasespair: none"

syntax "jcrawl" : tactic

set_option hygiene false in
/-- `gcrawl` with the word layer's arena calls: a known call in tail or bind position frames the
arena, compound binds are walked recursively, other binds keep it, `if` is split with its condition
substituted (a decided condition prunes the other branch), `match` / `let` are split. -/
macro_rules
  | `(tactic| jcrawl) => `(tactic| repeat' (first
    | (jhead Result.ok; exact gt_ok (Fr.refl _))
    | (jhead ite; apply gt_ite <;> intro hc <;> (try subst hc) <;> (try contradiction) <;> (try (exfalso; revert hc; decide)))
    | gsplitxx
    | jcasesdiscr
    | jcasespair
    | jknown
    | (jbind; refine gt_bind ?hm (fun xx _ => ?_); case hm => jknown)
    | (jbind; refine gt_bind_fst ?hm (fun xx _ => ?_); case hm => (jcrawl; done))
    | (jbind; refine gt_bind_snd ?hm (fun xx _ => ?_); case hm => (jcrawl; done))
    | (jbind; refine gt_bind_snd1 ?hm (fun xx _ => ?_); case hm => (jcrawl; done))
    | (jbind; refine gt_bind_pure (fun xx _ => ?_))
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))


open Lean Meta Elab Tactic in
/-- Succeeds when the goal is an `intern` side condition `isValueNode _ = false`. -/
elab "jisnv" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, l, _) := t.eq? | throwError "jisnv"
  unless l.isAppOf ``BeamcProofs.SsaSym.W.isValueNode do throwError "jisnv"

syntax "wcrawl" : tactic

set_option hygiene false in
/-- `jcrawl` for `GTW`; an `intern`'s side condition (a machine-word node) is closed by
evaluation. -/
macro_rules
  | `(tactic| wcrawl) => `(tactic| repeat' (first
    | (jhead Result.ok; exact gtw_ok (FrW.refl _))
    | (jhead ite; apply gtw_ite <;> intro hc <;> (try subst hc) <;> (try contradiction) <;> (try (exfalso; revert hc; decide)))
    | (jisnv; first | rfl | (simp only [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf]; split_ifs <;> rfl))
    | gsplitxx
    | jcasesdiscr
    | jcasespair
    | jknown
    | (jbind; refine gtw_bind ?hm (fun xx _ => ?_); case hm => jknown)
    | (jbind; refine gtw_bind_fst ?hm (fun xx _ => ?_); case hm => (wcrawl; done))
    | (jbind; refine gtw_bind_snd ?hm (fun xx _ => ?_); case hm => (wcrawl; done))
    | (jbind; refine gtw_bind_snd1 ?hm (fun xx _ => ?_); case hm => (wcrawl; done))
    | (jbind; refine gtw_bind_pure (fun xx _ => ?_))
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

theorem gt_alu {ar : Arena} {op : beamc_core.mach.AluOp} {a b : U32} :
    GT ar (ssa_sym.sym.Arena.alu ar op a b) (fun x => x.2) := by
  unfold ssa_sym.sym.Arena.alu
  jcrawl

theorem gt_lit_says {ar : Arena} {lit : U32} {pol : Bool} {i : U8} {wa wb : U32} {holds : Bool} :
    GT ar (certcheck_mach.path_check.lit_says ar lit pol i wa wb holds) (fun x => x.2) := by
  have j0 := @gt_alu
  unfold certcheck_mach.path_check.lit_says
  jcrawl

theorem gt_exact_eq_imm_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} :
    GT ar (certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  unfold certcheck_mach.path_check.exact_eq_imm_rule
  jcrawl

theorem gt_term_order_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa wb lit : U32}
    {pol holds : Bool} :
    GT ar (certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  unfold certcheck_mach.path_check.term_order_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_term_cmp_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} {floor ep : U32} :
    GT ar (certcheck_mach.path_check.term_cmp_rule ar op wa wb lit pol holds floor ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  unfold certcheck_mach.path_check.term_cmp_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_term_eq_fast_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16}
    {wa wb lit : U32} {pol holds : Bool} :
    GT ar (certcheck_mach.path_check.term_eq_fast_rule ar pre op wa wb lit pol holds) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  unfold certcheck_mach.path_check.term_eq_fast_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_header_subtag_of {ar : Arena} {lit w ep : U32} :
    GT ar (certcheck_mach.path_check.header_subtag_of ar lit w ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  unfold certcheck_mach.path_check.header_subtag_of
  jcrawl

theorem gt_header_operands {ar : Arena} {l : certcheck_word.Lits} {w ep : U32} :
    GT ar (certcheck_mach.path_check.header_operands ar l w ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  unfold certcheck_mach.path_check.header_operands certcheck_mach.path_check.header_operands_loop
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec U32 × Usize) => x.1)
    (gb := fun (y : alloc.vec.Vec U32 × Arena) => y.2) _ ?_ (ar, _, _)
  rintro ⟨ar1, h1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.header_operands_loop.body
  jcrawl

theorem gt_hdr_says {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {sub : U64} {eq : Bool} :
    GT ar (certcheck_mach.path_check.hdr_says ar l hdrs sub eq) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  unfold certcheck_mach.path_check.hdr_says
  jcrawl

theorem gt_hnl00 {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64}
    {h : Usize} {all_ne : Bool} {t : Usize} :
    GT ar (certcheck_mach.path_check.hdr_none_of_loop0_loop0 ar l hdrs subs h all_ne t) (fun x => x.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, all_ne, t)
  rintro ⟨ar1, b1, t1⟩
  dsimp only
  unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0.body
  jcrawl

theorem gt_hnl0 {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64}
    {found : Bool} {h : Usize} :
    GT ar (certcheck_mach.path_check.hdr_none_of_loop0 ar l hdrs subs found h) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  unfold certcheck_mach.path_check.hdr_none_of_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena) => y.2) _ ?_ (ar, found, h)
  rintro ⟨ar1, b1, h1⟩
  dsimp only
  unfold certcheck_mach.path_check.hdr_none_of_loop0.body
  jcrawl

theorem gt_hdr_none_of {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64} :
    GT ar (certcheck_mach.path_check.hdr_none_of ar l hdrs subs) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  unfold certcheck_mach.path_check.hdr_none_of
  jcrawl

theorem gt_masked_word_says {ar : Arena} {l : certcheck_word.Lits} {w : U32} {off : I64} {shr : U8}
    {mask : U64} {ep : U32} {zero : Bool} :
    GT ar (certcheck_mach.path_check.masked_word_says ar l w off shr mask ep zero) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  unfold certcheck_mach.path_check.masked_word_says
  jcrawl

theorem gt_tsl0 {ar : Arena} {l : certcheck_word.Lits} {w : U32} {imms : Slice (U64 × U64)}
    {a b : Bool} {j : Usize} :
    GT ar (certcheck_mach.path_check.type_set_rule_loop0 ar l w imms a b j) (fun x => x.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  unfold certcheck_mach.path_check.type_set_rule_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, a, b, j)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop0.body
  jcrawl

theorem gt_tsl1l0 {ar : Arena} {l : certcheck_word.Lits} {subs : Slice U64} {hdrs : alloc.vec.Vec U32}
    {st : Bool} {h : Usize} {an : Bool} {t : Usize} :
    GT ar (certcheck_mach.path_check.type_set_rule_loop1_loop0 ar l subs hdrs st h an t) (fun x => x.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  unfold certcheck_mach.path_check.type_set_rule_loop1_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, st, an, t)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop1_loop0.body
  jcrawl

theorem gt_tsl1 {ar : Arena} {l : certcheck_word.Lits} {subs : Slice U64} {hdrs : alloc.vec.Vec U32}
    {st sf : Bool} {h : Usize} :
    GT ar (certcheck_mach.path_check.type_set_rule_loop1 ar l subs hdrs st sf h) (fun x => x.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  unfold certcheck_mach.path_check.type_set_rule_loop1
  refine gt_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, st, sf, h)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop1.body
  jcrawl

theorem gt_pre_header_is {ar : Arena} {pre : certcheck_word.Lits} {w : U32} {hdr : U64} {ep : U32} :
    GT ar (certcheck_mach.path_check.pre_header_is ar pre w hdr ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  unfold certcheck_mach.path_check.pre_header_is
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_binary_rule {ar : Arena} {l : certcheck_word.Lits} {bytes : Bool} {w : U32} {holds : Bool}
    {ep : U32} :
    GT ar (certcheck_mach.path_check.binary_rule ar l bytes w holds ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  unfold certcheck_mach.path_check.binary_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_hdr_arity_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa b : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GT ar (certcheck_mach.path_check.hdr_arity_rule ar pre op wa b holds lit pol ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  unfold certcheck_mach.path_check.hdr_arity_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_type_set_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa : U32}
    {holds : Bool} {ep : U32} :
    GT ar (certcheck_mach.path_check.type_set_rule ar pre op wa holds ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  unfold certcheck_mach.path_check.type_set_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_term_cmp_carried {ar : Arena} {ps : certcheck_mach.path_check.P} {op : U16} {a b lit : U32}
    {pol holds : Bool} {ep : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.term_cmp_carried ar ps op a b lit pol holds ep work) (fun x => x.2.1) := by
  have j1 := @gt_term_cmp_rule
  unfold certcheck_mach.path_check.term_cmp_carried
  jcrawl

set_option maxHeartbeats 2000000 in
theorem gt_elems_match_imm {ar : Arena} {all : certcheck_word.Lits} {elems : Slice U64}
    {w ep : U32} {want_eq : Bool} :
    GT ar (certcheck_mach.path_check.elems_match_imm ar all elems w ep want_eq) (fun x => x.2) := by
  unfold certcheck_mach.path_check.elems_match_imm certcheck_mach.path_check.elems_match_imm_loop
  refine gt_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena) => y.2) _ ?_ (ar, want_eq, 0#usize)
  rintro ⟨ar1, ok1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.elems_match_imm_loop.body
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_exact_eq_lit_tuple_rule {ar : Arena} {ps : certcheck_mach.path_check.P}
    {pre : certcheck_word.Lits} {op : U16} {a b lit : U32} {pol holds : Bool} {ep : U32}
    {work : U64} :
    GT ar (certcheck_mach.path_check.exact_eq_lit_tuple_rule ar ps pre op a b lit pol holds ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_pre_header_is
  have j3 := @gt_elems_match_imm
  unfold certcheck_mach.path_check.exact_eq_lit_tuple_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_prim_bool_rule {ar : Arena} {ps : certcheck_mach.path_check.P} {cond : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GT ar (certcheck_mach.path_check.prim_bool_rule ar ps cond holds lit pol ep) (fun x => x.2) := by
  have j1 := @gt_lit_says
  unfold certcheck_mach.path_check.prim_bool_rule
  jcrawl

theorem gt_fun_arity_closure1 {c : certcheck_mach.path_check.fun_arity_rule.closure_1}
    {ar : Arena} {x : U32} :
    GT ar (certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
      c (ar, x)) (fun r => r.2) := by
  have j0 := @gt_alu
  unfold certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
  jcrawl

theorem gt_fun_arity_rule_loop {ar : Arena} {pre : certcheck_word.Lits} {w_fun ep hdr_fun : U32}
    {fun_pre : Bool} {i : Usize} :
    GT ar (certcheck_mach.path_check.fun_arity_rule_loop ar pre w_fun ep hdr_fun fun_pre i)
      (fun r => r.1) := by
  have j0 := @gt_header_subtag_of
  have j1 := @gt_lit_says
  unfold certcheck_mach.path_check.fun_arity_rule_loop
  refine gt_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × (alloc.vec.Vec (Std.U32 × Bool)) × Bool) => y.1) _ ?_ (ar, fun_pre, i)
  rintro ⟨ar1, fp1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.fun_arity_rule_loop.body
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_fun_arity_rule {ar : Arena} {pre : certcheck_word.Lits} {w_fun w_arity : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GT ar (certcheck_mach.path_check.fun_arity_rule ar pre w_fun w_arity holds lit pol ep)
      (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_fun_arity_rule_loop
  have j3 := @gt_fun_arity_closure1
  unfold certcheck_mach.path_check.fun_arity_rule
  jcrawl

set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_I64_CMP {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_I64_CMP) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_TERM_ORDER {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_ORDER) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_TERM_CMP {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_CMP) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_EXACT_EQ_IMM {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_EXACT_EQ_IMM) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_TERM_ADD {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_ADD) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_HDR_ARITY {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_HDR_ARITY) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_TYPE_SET {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TYPE_SET) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_UNBOX {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_UNBOX) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_W_I64_ARITH {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_I64_ARITH) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_other {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h1 : ¬ rule = certcheck_word.W_I64_CMP) (h2 : ¬ rule = certcheck_word.W_TERM_ORDER) (h3 : ¬ rule = certcheck_word.W_TERM_CMP) (h4 : ¬ rule = certcheck_word.W_EXACT_EQ_IMM) (h5 : ¬ rule = certcheck_word.W_TERM_ADD) (h6 : ¬ rule = certcheck_word.W_HDR_ARITY) (h7 : ¬ rule = certcheck_word.W_TYPE_SET) (h8 : ¬ rule = certcheck_word.W_UNBOX) (h9 : ¬ rule = certcheck_word.W_I64_ARITH) :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  have j4 := @gt_term_cmp_rule
  have j5 := @gt_term_eq_fast_rule
  have j6 := @gt_header_subtag_of
  have j7 := @gt_header_operands
  have j8 := @gt_hdr_says
  have j9 := @gt_hnl00
  have j10 := @gt_hnl0
  have j11 := @gt_hdr_none_of
  have j12 := @gt_masked_word_says
  have j13 := @gt_tsl0
  have j14 := @gt_tsl1l0
  have j15 := @gt_tsl1
  have j16 := @gt_pre_header_is
  have j17 := @gt_binary_rule
  have j18 := @gt_hdr_arity_rule
  have j19 := @gt_type_set_rule
  have j20 := @gt_term_cmp_carried
  have j21 := @gt_exact_eq_lit_tuple_rule
  have j22 := @gt_prim_bool_rule
  have j23 := @gt_fun_arity_rule
  unfold certcheck_mach.path_check.word_rule
  jcrawl

/-- **`word_rule`'s frame** (every result), one rule code at a time. -/
theorem gt_word_rule {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  by_cases h1 : rule = certcheck_word.W_I64_CMP
  · exact gt_word_rule_W_I64_CMP h1
  by_cases h2 : rule = certcheck_word.W_TERM_ORDER
  · exact gt_word_rule_W_TERM_ORDER h2
  by_cases h3 : rule = certcheck_word.W_TERM_CMP
  · exact gt_word_rule_W_TERM_CMP h3
  by_cases h4 : rule = certcheck_word.W_EXACT_EQ_IMM
  · exact gt_word_rule_W_EXACT_EQ_IMM h4
  by_cases h5 : rule = certcheck_word.W_TERM_ADD
  · exact gt_word_rule_W_TERM_ADD h5
  by_cases h6 : rule = certcheck_word.W_HDR_ARITY
  · exact gt_word_rule_W_HDR_ARITY h6
  by_cases h7 : rule = certcheck_word.W_TYPE_SET
  · exact gt_word_rule_W_TYPE_SET h7
  by_cases h8 : rule = certcheck_word.W_UNBOX
  · exact gt_word_rule_W_UNBOX h8
  by_cases h9 : rule = certcheck_word.W_I64_ARITH
  · exact gt_word_rule_W_I64_ARITH h9
  exact gt_word_rule_other h1 h2 h3 h4 h5 h6 h7 h8 h9

set_option maxHeartbeats 3000000 in
/-- **`justifies`' frame** (every result), given `derive_decision`'s. -/
theorem gt_justifies {ar : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {d : BeamcCore.Opt.certfmt.Decision} {cond : U32} {holds : Bool} {work : U64}
    (hD : ∀ step first count, GT ar (certcheck_mach.path_check.derive_decision ar ps px step first count
      cond holds work) (fun x => x.2.1)) :
    GT ar (certcheck_mach.path_check.justifies ar ps px d cond holds work) (fun x => x.2.1) := by
  have j20 := @gt_word_rule
  have j21 := hD
  unfold certcheck_mach.path_check.justifies
  jcrawl

/-- **`JUSTIFIES-GROW` outside `Derive`**: `JustifiesGrow` from `derive_decision`'s frame. -/
theorem justifiesGrow_of
    (hD : ∀ ar ps px step first count cond holds work,
      GT ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1)) :
    ∀ (b : Bool) (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
      absArena ar <+: absArena ar' := by
  intro b ar ps px d node holds w ar' w' h nov bd
  exact (gt_justifies (fun s f c => hD ar ps px s f c node holds w) _ h).2 nov bd


/-! ## The word-only frames (`GTW`) -/

theorem gtw_imm {ar : Arena} {c : U64} : GTW ar (ssa_sym.sym.Arena.imm ar c) (fun x => x.2) := by
  unfold ssa_sym.sym.Arena.imm
  wcrawl

theorem gtw_rl2 {self : Arena} {live : alloc.vec.Vec (U32 × Bool)} {acc : U32} {i : Usize} :
    GTW self (ssa_sym.sym.Arena.rebuild_loop2 self live acc i) (fun x => x.1) := by
  unfold ssa_sym.sym.Arena.rebuild_loop2
  refine gtw_loop (ga := fun (x : Arena × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U32) => y.1) _ ?_ (self, acc, i)
  rintro ⟨a1, c1, i1⟩
  dsimp only
  unfold ssa_sym.sym.Arena.rebuild_loop2.body
  wcrawl

theorem gtw_rl3 {self : Arena} {live : alloc.vec.Vec (U32 × Bool)} {acc : U32} {i : Usize} :
    GTW self (ssa_sym.sym.Arena.rebuild_loop3 self live acc i) (fun x => x.1) := by
  have jw0 := @gtw_imm
  unfold ssa_sym.sym.Arena.rebuild_loop3
  refine gtw_loop (ga := fun (x : Arena × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U32) => y.1) _ ?_ (self, acc, i)
  rintro ⟨a1, c1, i1⟩
  dsimp only
  unfold ssa_sym.sym.Arena.rebuild_loop3.body
  wcrawl

theorem gtw_rebuild {self : Arena} {terms : alloc.vec.Vec (U32 × Bool)} {k : U64} :
    GTW self (ssa_sym.sym.Arena.rebuild self terms k) (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  unfold ssa_sym.sym.Arena.rebuild
  wcrawl

theorem gtw_add {ar : Arena} {a b : U32} {neg : Bool} :
    GTW ar (ssa_sym.sym.Arena.add ar a b neg) (fun x => x.2) := by
  have jw3 := @gtw_rebuild
  unfold ssa_sym.sym.Arena.add
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;> wcrawl

theorem gtw_shift {ar : Arena} {op : beamc_core.mach.ShiftOp} {a : U32} {amt : U8} :
    GTW ar (ssa_sym.sym.Arena.shift ar op a amt) (fun x => x.2) := by
  have jw0 := @gtw_imm
  unfold ssa_sym.sym.Arena.shift
  wcrawl

theorem gtw_alu {ar : Arena} {op : beamc_core.mach.AluOp} {a b : U32} :
    GTW ar (ssa_sym.sym.Arena.alu ar op a b) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_add
  unfold ssa_sym.sym.Arena.alu
  wcrawl

theorem gtw_is_small {ar : Arena} {lits : certcheck_word.Lits} {x : U32} :
    GTW ar (certcheck_word.is_small ar lits x) (fun x => x.2) := by
  have jw0 := @gtw_imm
  unfold certcheck_word.is_small
  wcrawl

theorem gtw_eq_lit {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} :
    GTW ar (certcheck_word.eq_lit ar lits a b) (fun x => x.2) := by
  unfold certcheck_word.eq_lit
  wcrawl

theorem gtw_nol {ar : Arena} {lits : certcheck_word.Lits} {kn ko : U32} {ok1 : Bool}
    {sums : Array U32 2#usize} {i : Usize} :
    GTW ar (certcheck_word.no_ovf_loop ar lits kn ko ok1 sums i) (fun x => x.2) := by
  unfold certcheck_word.no_ovf_loop
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena) => y.2) _ ?_ (ar, ok1, i)
  rintro ⟨a1, o1, i1⟩
  dsimp only
  unfold certcheck_word.no_ovf_loop.body
  wcrawl

theorem gtw_no_ovf {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} {neg : Bool} :
    GTW ar (certcheck_word.no_ovf ar lits a b neg) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_nol
  unfold certcheck_word.no_ovf
  wcrawl

theorem gtw_no_ovf_mul {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} :
    GTW ar (certcheck_word.no_ovf_mul ar lits a b) (fun x => x.2) := by
  have jw0 := @gtw_imm
  unfold certcheck_word.no_ovf_mul
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {memo : Slice (U32 × U32)} {n epoch : U32} :
    GTW ar (certcheck_word.row ar lits alive memo n epoch) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_add
  have jw2 := @gtw_is_small
  have jw3 := @gtw_no_ovf
  have jw3m := @gtw_no_ovf_mul
  have jw4 := @gtw_shift
  have jw5 := @gtw_alu
  have jw6 := @gtw_eq_lit
  unfold certcheck_word.row
  wcrawl

theorem gtw_wl0 {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32}
    {work : U64} {memo : alloc.vec.Vec (U32 × U32)} {stack : alloc.vec.Vec U32} {len : Usize}
    {bad : Bool} {visits : Usize} :
    GTW ar (certcheck_word.wexpand_from_loop0 ar lits alive epoch work memo stack len bad visits)
      (fun x => x.1) := by
  have jw0 := @gtw_row
  unfold certcheck_word.wexpand_from_loop0
  refine gtw_loop
    (ga := fun (x : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize) => x.1)
    (gb := fun (y : Arena × U64 × alloc.vec.Vec (U32 × U32) × Bool) => y.1) _ ?_
    (ar, work, memo, stack, len, bad, visits)
  rintro ⟨a1, w1, m1, s1, l1, b1, v1⟩
  dsimp only
  unfold certcheck_word.wexpand_from_loop0.body
  wcrawl

theorem gtw_wexpand_from {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {seed : Slice (U32 × U32)} {n ep : U32} {work : U64} :
    GTW ar (certcheck_word.wexpand_from ar lits alive seed n ep work) (fun x => x.2.1) := by
  have jw0 := @gtw_wl0
  unfold certcheck_word.wexpand_from
  wcrawl

theorem gtw_wexpand {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {n ep : U32}
    {work : U64} :
    GTW ar (certcheck_word.wexpand ar lits alive n ep work) (fun x => x.2.1) := by
  have jw0 := @gtw_wexpand_from
  unfold certcheck_word.wexpand
  wcrawl

theorem gtw_lit_says {ar : Arena} {lit : U32} {pol : Bool} {i : U8} {wa wb : U32} {holds : Bool} :
    GTW ar (certcheck_mach.path_check.lit_says ar lit pol i wa wb holds) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  unfold certcheck_mach.path_check.lit_says
  wcrawl

theorem gtw_exact_eq_imm_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} :
    GTW ar (certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  unfold certcheck_mach.path_check.exact_eq_imm_rule
  wcrawl

theorem gtw_term_order_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa wb lit : U32}
    {pol holds : Bool} :
    GTW ar (certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  unfold certcheck_mach.path_check.term_order_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_term_cmp_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} {floor ep : U32} :
    GTW ar (certcheck_mach.path_check.term_cmp_rule ar op wa wb lit pol holds floor ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  unfold certcheck_mach.path_check.term_cmp_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_term_eq_fast_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16}
    {wa wb lit : U32} {pol holds : Bool} :
    GTW ar (certcheck_mach.path_check.term_eq_fast_rule ar pre op wa wb lit pol holds) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  unfold certcheck_mach.path_check.term_eq_fast_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_header_subtag_of {ar : Arena} {lit w ep : U32} :
    GTW ar (certcheck_mach.path_check.header_subtag_of ar lit w ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  unfold certcheck_mach.path_check.header_subtag_of
  wcrawl

theorem gtw_header_operands {ar : Arena} {l : certcheck_word.Lits} {w ep : U32} :
    GTW ar (certcheck_mach.path_check.header_operands ar l w ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  unfold certcheck_mach.path_check.header_operands certcheck_mach.path_check.header_operands_loop
  refine gtw_loop (ga := fun (x : Arena × alloc.vec.Vec U32 × Usize) => x.1)
    (gb := fun (y : alloc.vec.Vec U32 × Arena) => y.2) _ ?_ (ar, _, _)
  rintro ⟨ar1, h1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.header_operands_loop.body
  wcrawl

theorem gtw_hdr_says {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {sub : U64} {eq : Bool} :
    GTW ar (certcheck_mach.path_check.hdr_says ar l hdrs sub eq) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  unfold certcheck_mach.path_check.hdr_says
  wcrawl

theorem gtw_hnl00 {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64}
    {h : Usize} {all_ne : Bool} {t : Usize} :
    GTW ar (certcheck_mach.path_check.hdr_none_of_loop0_loop0 ar l hdrs subs h all_ne t) (fun x => x.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, all_ne, t)
  rintro ⟨ar1, b1, t1⟩
  dsimp only
  unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0.body
  wcrawl

theorem gtw_hnl0 {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64}
    {found : Bool} {h : Usize} :
    GTW ar (certcheck_mach.path_check.hdr_none_of_loop0 ar l hdrs subs found h) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  unfold certcheck_mach.path_check.hdr_none_of_loop0
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena) => y.2) _ ?_ (ar, found, h)
  rintro ⟨ar1, b1, h1⟩
  dsimp only
  unfold certcheck_mach.path_check.hdr_none_of_loop0.body
  wcrawl

theorem gtw_hdr_none_of {ar : Arena} {l : certcheck_word.Lits} {hdrs : Slice U32} {subs : Slice U64} :
    GTW ar (certcheck_mach.path_check.hdr_none_of ar l hdrs subs) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  unfold certcheck_mach.path_check.hdr_none_of
  wcrawl

theorem gtw_masked_word_says {ar : Arena} {l : certcheck_word.Lits} {w : U32} {off : I64} {shr : U8}
    {mask : U64} {ep : U32} {zero : Bool} :
    GTW ar (certcheck_mach.path_check.masked_word_says ar l w off shr mask ep zero) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  unfold certcheck_mach.path_check.masked_word_says
  wcrawl

theorem gtw_tsl0 {ar : Arena} {l : certcheck_word.Lits} {w : U32} {imms : Slice (U64 × U64)}
    {a b : Bool} {j : Usize} :
    GTW ar (certcheck_mach.path_check.type_set_rule_loop0 ar l w imms a b j) (fun x => x.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  unfold certcheck_mach.path_check.type_set_rule_loop0
  refine gtw_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, a, b, j)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop0.body
  wcrawl

theorem gtw_tsl1l0 {ar : Arena} {l : certcheck_word.Lits} {subs : Slice U64} {hdrs : alloc.vec.Vec U32}
    {st : Bool} {h : Usize} {an : Bool} {t : Usize} :
    GTW ar (certcheck_mach.path_check.type_set_rule_loop1_loop0 ar l subs hdrs st h an t) (fun x => x.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  unfold certcheck_mach.path_check.type_set_rule_loop1_loop0
  refine gtw_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, st, an, t)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop1_loop0.body
  wcrawl

theorem gtw_tsl1 {ar : Arena} {l : certcheck_word.Lits} {subs : Slice U64} {hdrs : alloc.vec.Vec U32}
    {st sf : Bool} {h : Usize} :
    GTW ar (certcheck_mach.path_check.type_set_rule_loop1 ar l subs hdrs st sf h) (fun x => x.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  unfold certcheck_mach.path_check.type_set_rule_loop1
  refine gtw_loop (ga := fun (x : Arena × Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool × Bool) => y.1) _ ?_ (ar, st, sf, h)
  rintro ⟨ar1, a1, b1, j1⟩
  dsimp only
  unfold certcheck_mach.path_check.type_set_rule_loop1.body
  wcrawl

theorem gtw_pre_header_is {ar : Arena} {pre : certcheck_word.Lits} {w : U32} {hdr : U64} {ep : U32} :
    GTW ar (certcheck_mach.path_check.pre_header_is ar pre w hdr ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  unfold certcheck_mach.path_check.pre_header_is
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_binary_rule {ar : Arena} {l : certcheck_word.Lits} {bytes : Bool} {w : U32} {holds : Bool}
    {ep : U32} :
    GTW ar (certcheck_mach.path_check.binary_rule ar l bytes w holds ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  unfold certcheck_mach.path_check.binary_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_hdr_arity_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa b : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GTW ar (certcheck_mach.path_check.hdr_arity_rule ar pre op wa b holds lit pol ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  unfold certcheck_mach.path_check.hdr_arity_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_type_set_rule {ar : Arena} {pre : certcheck_word.Lits} {op : U16} {wa : U32}
    {holds : Bool} {ep : U32} :
    GTW ar (certcheck_mach.path_check.type_set_rule ar pre op wa holds ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  unfold certcheck_mach.path_check.type_set_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_term_cmp_carried {ar : Arena} {ps : certcheck_mach.path_check.P} {op : U16} {a b lit : U32}
    {pol holds : Bool} {ep : U32} {work : U64} :
    GTW ar (certcheck_mach.path_check.term_cmp_carried ar ps op a b lit pol holds ep work) (fun x => x.2.1) := by
  have jw1 := @gtw_wexpand
  have jw2 := @gtw_term_cmp_rule
  unfold certcheck_mach.path_check.term_cmp_carried
  wcrawl

set_option maxHeartbeats 2000000 in
theorem gtw_elems_match_imm {ar : Arena} {all : certcheck_word.Lits} {elems : Slice U64}
    {w ep : U32} {want_eq : Bool} :
    GTW ar (certcheck_mach.path_check.elems_match_imm ar all elems w ep want_eq) (fun x => x.2) := by
  have jw0 := @gtw_imm
  unfold certcheck_mach.path_check.elems_match_imm certcheck_mach.path_check.elems_match_imm_loop
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena) => y.2) _ ?_ (ar, want_eq, 0#usize)
  rintro ⟨ar1, ok1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.elems_match_imm_loop.body
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_exact_eq_lit_tuple_rule {ar : Arena} {ps : certcheck_mach.path_check.P}
    {pre : certcheck_word.Lits} {op : U16} {a b lit : U32} {pol holds : Bool} {ep : U32}
    {work : U64} :
    GTW ar (certcheck_mach.path_check.exact_eq_lit_tuple_rule ar ps pre op a b lit pol holds ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw29 := @gtw_pre_header_is
  have jw34 := @gtw_elems_match_imm
  unfold certcheck_mach.path_check.exact_eq_lit_tuple_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_prim_bool_rule {ar : Arena} {ps : certcheck_mach.path_check.P} {cond : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GTW ar (certcheck_mach.path_check.prim_bool_rule ar ps cond holds lit pol ep) (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_lit_says
  unfold certcheck_mach.path_check.prim_bool_rule
  wcrawl

theorem gtw_fun_arity_closure1 {c : certcheck_mach.path_check.fun_arity_rule.closure_1}
    {ar : Arena} {x : U32} :
    GTW ar (certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
      c (ar, x)) (fun r => r.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_alu
  unfold certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
  wcrawl

theorem gtw_fun_arity_rule_loop {ar : Arena} {pre : certcheck_word.Lits} {w_fun ep hdr_fun : U32}
    {fun_pre : Bool} {i : Usize} :
    GTW ar (certcheck_mach.path_check.fun_arity_rule_loop ar pre w_fun ep hdr_fun fun_pre i)
      (fun r => r.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_header_subtag_of
  have jw2 := @gtw_lit_says
  unfold certcheck_mach.path_check.fun_arity_rule_loop
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × (alloc.vec.Vec (Std.U32 × Bool)) × Bool) => y.1) _ ?_ (ar, fun_pre, i)
  rintro ⟨ar1, fp1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.fun_arity_rule_loop.body
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_fun_arity_rule {ar : Arena} {pre : certcheck_word.Lits} {w_fun w_arity : U32}
    {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} :
    GTW ar (certcheck_mach.path_check.fun_arity_rule ar pre w_fun w_arity holds lit pol ep)
      (fun x => x.2) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_alu
  have jw2 := @gtw_lit_says
  have jw3 := @gtw_fun_arity_rule_loop
  have jw4 := @gtw_fun_arity_closure1
  unfold certcheck_mach.path_check.fun_arity_rule
  wcrawl

set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_I64_CMP {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_I64_CMP) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_TERM_ORDER {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_ORDER) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_TERM_CMP {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_CMP) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_EXACT_EQ_IMM {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_EXACT_EQ_IMM) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_TERM_ADD {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TERM_ADD) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_HDR_ARITY {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_HDR_ARITY) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_TYPE_SET {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_TYPE_SET) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_UNBOX {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_UNBOX) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_W_I64_ARITH {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_I64_ARITH) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  subst h
  unfold certcheck_mach.path_check.word_rule
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_word_rule_other {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h1 : ¬ rule = certcheck_word.W_I64_CMP) (h2 : ¬ rule = certcheck_word.W_TERM_ORDER) (h3 : ¬ rule = certcheck_word.W_TERM_CMP) (h4 : ¬ rule = certcheck_word.W_EXACT_EQ_IMM) (h5 : ¬ rule = certcheck_word.W_TERM_ADD) (h6 : ¬ rule = certcheck_word.W_HDR_ARITY) (h7 : ¬ rule = certcheck_word.W_TYPE_SET) (h8 : ¬ rule = certcheck_word.W_UNBOX) (h9 : ¬ rule = certcheck_word.W_I64_ARITH) :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  have jw0 := @gtw_imm
  have jw1 := @gtw_rl2
  have jw2 := @gtw_rl3
  have jw3 := @gtw_rebuild
  have jw4 := @gtw_add
  have jw5 := @gtw_shift
  have jw6 := @gtw_is_small
  have jw7 := @gtw_eq_lit
  have jw8 := @gtw_nol
  have jw9 := @gtw_no_ovf
  have jw9m := @gtw_no_ovf_mul
  have jw10 := @gtw_row
  have jw11 := @gtw_wl0
  have jw12 := @gtw_wexpand
  have jw13 := @gtw_alu
  have jw14 := @gtw_lit_says
  have jw15 := @gtw_exact_eq_imm_rule
  have jw16 := @gtw_term_order_rule
  have jw17 := @gtw_term_cmp_rule
  have jw18 := @gtw_term_eq_fast_rule
  have jw19 := @gtw_header_subtag_of
  have jw20 := @gtw_header_operands
  have jw21 := @gtw_hdr_says
  have jw22 := @gtw_hnl00
  have jw23 := @gtw_hnl0
  have jw24 := @gtw_hdr_none_of
  have jw25 := @gtw_masked_word_says
  have jw26 := @gtw_tsl0
  have jw27 := @gtw_tsl1l0
  have jw28 := @gtw_tsl1
  have jw29 := @gtw_pre_header_is
  have jw30 := @gtw_binary_rule
  have jw31 := @gtw_hdr_arity_rule
  have jw32 := @gtw_type_set_rule
  have jw33 := @gtw_term_cmp_carried
  have jw34 := @gtw_exact_eq_lit_tuple_rule
  have jw35 := @gtw_prim_bool_rule
  have jw36 := @gtw_fun_arity_rule
  unfold certcheck_mach.path_check.word_rule
  wcrawl

/-- **`word_rule`'s frame** (every result), one rule code at a time. -/
theorem gtw_word_rule {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64} :
    GTW ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  by_cases h1 : rule = certcheck_word.W_I64_CMP
  · exact gtw_word_rule_W_I64_CMP h1
  by_cases h2 : rule = certcheck_word.W_TERM_ORDER
  · exact gtw_word_rule_W_TERM_ORDER h2
  by_cases h3 : rule = certcheck_word.W_TERM_CMP
  · exact gtw_word_rule_W_TERM_CMP h3
  by_cases h4 : rule = certcheck_word.W_EXACT_EQ_IMM
  · exact gtw_word_rule_W_EXACT_EQ_IMM h4
  by_cases h5 : rule = certcheck_word.W_TERM_ADD
  · exact gtw_word_rule_W_TERM_ADD h5
  by_cases h6 : rule = certcheck_word.W_HDR_ARITY
  · exact gtw_word_rule_W_HDR_ARITY h6
  by_cases h7 : rule = certcheck_word.W_TYPE_SET
  · exact gtw_word_rule_W_TYPE_SET h7
  by_cases h8 : rule = certcheck_word.W_UNBOX
  · exact gtw_word_rule_W_UNBOX h8
  by_cases h9 : rule = certcheck_word.W_I64_ARITH
  · exact gtw_word_rule_W_I64_ARITH h9
  exact gtw_word_rule_other h1 h2 h3 h4 h5 h6 h7 h8 h9

set_option maxHeartbeats 3000000 in
/-- **`justifies`' word-only frame** (every result), given `derive_decision`'s. -/
theorem gtw_justifies {ar : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {d : BeamcCore.Opt.certfmt.Decision} {cond : U32} {holds : Bool} {work : U64}
    (hD : ∀ step first count, GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count
      cond holds work) (fun x => x.2.1)) :
    GTW ar (certcheck_mach.path_check.justifies ar ps px d cond holds work) (fun x => x.2.1) := by
  have jw40 := @gtw_word_rule
  have j21 := hD
  unfold certcheck_mach.path_check.justifies
  wcrawl


/-- **The word-only frame of `justifies`** (`JUSTIFIES-OK`'s `WordGrow`): every result extends the
arena by machine-word nodes only, given `derive_decision`'s. -/
theorem wordGrow_justifies
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {ar ar' : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt} {d : BeamcCore.Opt.certfmt.Decision}
    {node : U32} {holds b : Bool} {w w' : U64}
    (h : certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w')) :
    FrW ar ar' :=
  gtw_justifies (fun s f c => hD ar ps px s f c node holds w) _ h


/-- **`bool_val_justified`'s word-only frame** (every result). -/
theorem gtw_bool_val_justified {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision}
    {cond : U32} {holds : Bool} {work : U64} :
    GTW ar (certcheck_mach.path_check.bool_val_justified ar f ps d cond holds work) (fun x => x.2.1) := by
  have j0 := @gtw_wexpand
  have j1 := @gtw_lit_says
  have j2 := @gtw_imm
  unfold certcheck_mach.path_check.bool_val_justified
  wcrawl

end BeamcProofs.RouteB.Checker.JustifiesFrame
