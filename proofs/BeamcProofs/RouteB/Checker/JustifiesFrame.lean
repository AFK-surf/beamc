import BeamcProofs.RouteB.Checker.U1Frame
import BeamcProofs.SsaSym.AssumeStep

/-!
# `JUSTIFIES-GROW`: the decision check only extends the arena (B3)

`justifies` threads the arena through `word_rule` (`FromTgtWord`) and `derive_decision` (`Derive`);
every other decision returns it unchanged. For every result, accepted or not, the output arena frames
the input (`Fr`: sticky overflow, and an accepted output extends the input). Built on LV's frame
crawler (`U1Frame`). The `Derive` case is a hypothesis here (`derive_decision`'s frame).
-/

namespace BeamcProofs.RouteB.Checker.JustifiesFrame

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.U1Frame
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Wexpand (no_ovf_grows is_small_grows eq_lit_grows shift_grows)

theorem gt_no_ovf {ar : Arena} {lits : certcheck_word.Lits} {a b : U32} {neg : Bool} :
    GT ar (certcheck_word.no_ovf ar lits a b neg) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (no_ovf_grows h)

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

open Lean Meta Elab Tactic in
/-- The head constant of the computation `m` of a goal `GT ar m g`. -/
def gtHeadOf (e : Expr) : MetaM (Option Name) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOf ``GT then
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
  for n in [``gt_imm, ``gt_intern, ``gt_add, ``gt_wexpand, ``gt_no_ovf, ``gt_is_small, ``gt_eq_lit,
      ``gt_shift] do
    cands := cands.push (← mkConstWithFreshMVarLevels n)
  for ld in ← getLCtx do
    if !ld.isImplementationDetail && ld.userName.toString.startsWith "j" then
      cands := cands.push ld.toExpr
  for c in cands do
    let hc ← forallTelescope (← instantiateMVars (← inferType c)) fun _ b => gtHeadOf b
    if hc == some hd then
      replaceMainGoal (← goal.apply c)
      return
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
  unless e.isAppOf ``GT do throwError "jbind: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "jbind"
  let m := args[2]!.headBeta.consumeMData
  unless m.isAppOf ``Bind.bind || m.isAppOf ``Aeneas.Std.bind do throwError "jbind: not a bind"

open Lean Meta Elab Tactic in
/-- A `match` (a `let (x, y) := p`) on a pair variable: case on the variable, so the match reduces. -/
elab "jcasesdiscr" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT do throwError "jcasesdiscr: not a frame goal"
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
  unless e.isAppOf ``GT do throwError "jcasespair: not a frame goal"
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
theorem gt_term_cmp_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} {ep : U32} :
    GT ar (certcheck_mach.path_check.term_cmp_rule ar op wa wb lit pol holds ep) (fun x => x.2) := by
  have j0 := @gt_alu
  have j1 := @gt_lit_says
  have j2 := @gt_exact_eq_imm_rule
  have j3 := @gt_term_order_rule
  unfold certcheck_mach.path_check.term_cmp_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_term_eq_fast_rule {ar : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool} :
    GT ar (certcheck_mach.path_check.term_eq_fast_rule ar op wa wb lit pol holds) (fun x => x.2) := by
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
theorem gt_word_rule_W_LIT_SAME {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h : rule = certcheck_word.W_LIT_SAME) :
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
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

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
  subst h
  unfold certcheck_mach.path_check.word_rule
  jcrawl

set_option maxHeartbeats 3000000 in
theorem gt_word_rule_other {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64}
    (h0 : ¬ rule = certcheck_word.W_LIT_SAME) (h1 : ¬ rule = certcheck_word.W_I64_CMP) (h2 : ¬ rule = certcheck_word.W_TERM_ORDER) (h3 : ¬ rule = certcheck_word.W_TERM_CMP) (h4 : ¬ rule = certcheck_word.W_EXACT_EQ_IMM) (h5 : ¬ rule = certcheck_word.W_TERM_ADD) (h6 : ¬ rule = certcheck_word.W_HDR_ARITY) (h7 : ¬ rule = certcheck_word.W_TYPE_SET) (h8 : ¬ rule = certcheck_word.W_UNBOX) (h9 : ¬ rule = certcheck_word.W_I64_ARITH) :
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
  unfold certcheck_mach.path_check.word_rule
  jcrawl

/-- **`word_rule`'s frame** (every result), one rule code at a time. -/
theorem gt_word_rule {ar : Arena} {ps : certcheck_mach.path_check.P} {pre : certcheck_word.Lits}
    {rule : U16} {cond : U32} {holds : Bool} {lit : U32} {pol : Bool} {ep : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.word_rule ar ps pre rule cond holds lit pol ep work)
      (fun x => x.2.1) := by
  by_cases h0 : rule = certcheck_word.W_LIT_SAME
  · exact gt_word_rule_W_LIT_SAME h0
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
  exact gt_word_rule_other h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

set_option maxHeartbeats 3000000 in
/-- **`justifies`' frame** (every result), given `derive_decision`'s. -/
theorem gt_justifies {ar : Arena} {ps : certcheck_mach.path_check.P} {px : certfmt.PathExt}
    {d : certfmt.Decision} {cond : U32} {holds : Bool} {work : U64}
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
    BeamcProofs.SsaSym.Ext.JustifiesGrow := by
  intro ar ps px d node holds w ar' w' h nov bd
  exact (gt_justifies (fun s f c => hD ar ps px s f c node holds w) _ h).2 nov bd

end BeamcProofs.RouteB.Checker.JustifiesFrame
