import BeamcProofs.RouteB.Checker.SrcFrame

/-!
# The search for a new allocation's word only grows the arena (EVENT-STEP, SRC-FIN; P2)

`gt_alloc_word`: `path_check.alloc_word`, whatever it answers, extends the arena (`ArenaFrame.Fr`).
`alloc_word`, `field_words` and `field_word` are one mutual `partial_fixpoint`, so the three frames are
proved together by its induction principle: each body frames the arena if the functions it calls do.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.AllocFrame

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.RouteB.Checker.SrcFrame

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## `alloc_at` -/

theorem gt_alloc_at_loop1_loop0 {ar : Arena} {h : Std.U32} {o : Std.I64} {n : Std.Usize} {ok1 : Bool}
    {a : Std.U32} {w : Std.U8} {k : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1_loop0 ar h o n ok1 a w k) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, ok1, k)
  rintro ⟨ar1, b1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_alloc_at_loop1 {ar : Arena} {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {h : Std.U32}
    {o : Std.I64} {want : Slice Std.U32} {n : Std.Usize} {size : Std.I64} {first : Std.Usize}
    {seen : alloc.vec.Vec Bool} {ok1 : Bool} {i : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1 ar v h o want n size first seen ok1 i)
      (fun x => x.1) := by
  have j0 := @gt_alloc_at_loop1_loop0
  unfold certcheck_mach.path_check.alloc_at_loop1
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec Bool × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec Bool × Bool) => y.1) _ ?_ (ar, seen, ok1, i)
  rintro ⟨ar1, s1, b1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1.body
  kcrawl

theorem gt_alloc_at {ar : Arena} {ps : certcheck_mach.path_check.P} {h : Std.U32} {o : Std.I64}
    {want : Slice Std.U32} :
    GT ar (certcheck_mach.path_check.alloc_at ar ps h o want) (fun x => x.2) := by
  have j0 := @gt_alloc_at_loop1
  unfold certcheck_mach.path_check.alloc_at
  kcrawl

/-! ## `alloc_word`'s loops -/

set_option maxHeartbeats 2000000 in
theorem gt_alloc_word_loop0 {ar : Arena} {v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 v11}
    {work : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {c : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7
      v7 v8 v9 v10 v11 work want size found c) (fun x => x.1) := by
  have j0 := @gt_alloc_at
  unfold certcheck_mach.path_check.alloc_word_loop0
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Std.U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, w1, f1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop0.body
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_alloc_word_loop1 {ar : Arena} {v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 v11}
    {work : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {c : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7
      v7 v8 v9 v10 v11 work want size found c) (fun x => x.1) := by
  have j0 := @gt_alloc_at
  unfold certcheck_mach.path_check.alloc_word_loop1
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Std.U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, w1, f1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop1.body
  kcrawl

/-! ## The mutual group -/

unseal Result in
/-- A fact about a computation's results holds of the limit of a chain of computations. -/
theorem adm_results {α : Type} (Q : α → Prop) :
    Lean.Order.admissible (fun r : Result α => ∀ x, r = ok x → Q x) := by
  apply Lean.Order.admissible_pi
  intro x chain hchain hyp run
  exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl

open Lean Meta Elab Tactic in
/-- Succeeds when the goal's computation is a call of a local function (one of the induction's). -/
elab "acall" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT do throwError "acall: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "acall"
  unless args[2]!.headBeta.consumeMData.getAppFn.isFVar do throwError "acall: not a local call"

open Lean Meta Elab Tactic in
/-- Succeeds when the goal's computation is a bind whose first part calls a local function. -/
elab "abindcall" : tactic => withMainContext do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless e.isAppOf ``GT do throwError "abindcall: not a frame goal"
  let args := e.getAppArgs
  unless 2 < args.size do throwError "abindcall"
  let m := args[2]!.headBeta.consumeMData
  unless m.isAppOf ``Bind.bind || m.isAppOf ``Aeneas.Std.bind do throwError "abindcall: not a bind"
  let bargs := m.getAppArgs
  unless 2 ≤ bargs.size do throwError "abindcall"
  unless bargs[bargs.size - 2]!.headBeta.consumeMData.getAppFn.isFVar do
    throwError "abindcall: not a local call"

syntax "acrawl" : tactic

set_option hygiene false in
/-- `kcrawl` with the induction hypotheses `g1`, `g2` for the calls of the group. -/
macro_rules
  | `(tactic| acrawl) => `(tactic| repeat' (first
    | (jhead Result.ok; exact gt_ok (Fr.refl _))
    | (jhead ite; apply gt_ite <;> intro hc <;> (try subst hc) <;> (try contradiction))
    | gsplitxx
    | jcasesdiscr
    | jcasespair
    | (acall; first | apply g1 | apply g2)
    | (abindcall; refine gt_bind_snd1 ?hm (fun xx _ => ?_); case hm => first | apply g1 | apply g2)
    | jknown
    | (jbind; refine gt_bind ?hm (fun xx _ => ?_); case hm => jknown)
    | (jbind; refine gt_bind_fst ?hm (fun xx _ => ?_); case hm => (acrawl; done))
    | (jbind; refine gt_bind_snd ?hm (fun xx _ => ?_); case hm => (acrawl; done))
    | (jbind; refine gt_bind_snd1 ?hm (fun xx _ => ?_); case hm => (acrawl; done))
    | (jbind; refine gt_bind_pure (fun xx _ => ?_))
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

/-- What a call answers: a value, the arena, the work so far. -/
abbrev Out (α : Type) := α × Arena × Std.U64

/-- `alloc_word`'s and `field_word`'s frame (node, depth, work). -/
def FrameW (f : Arena → Std.U32 → Std.U32 → Std.U64 → Result (Out Std.U32)) : Prop :=
  ∀ ar v d w, GT ar (f ar v d w) (fun x => x.2.1)

/-- `field_words`' frame (items, index, depth, work, words so far). -/
def FrameWs (f : Arena → Slice Std.U32 → Std.Usize → Std.U32 → Std.U64 → alloc.vec.Vec Std.U32 →
    Result (Out (Option (alloc.vec.Vec Std.U32)))) : Prop :=
  ∀ ar its i d w want, GT ar (f ar its i d w want) (fun x => x.2.1)

theorem adm_frameW : Lean.Order.admissible FrameW :=
  Lean.Order.admissible_pi_apply
    (fun ar (f : Std.U32 → Std.U32 → Std.U64 → Result (Out Std.U32)) =>
      ∀ v d w, GT ar (f v d w) (fun x => x.2.1)) fun ar =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : Std.U32 → Std.U64 → Result (Out Std.U32)) => ∀ d w, GT ar (f d w) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : Std.U64 → Result (Out Std.U32)) => ∀ w, GT ar (f w) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (r : Result (Out Std.U32)) => GT ar r (fun x => x.2.1)) fun _ =>
  adm_results fun x => Fr ar x.2.1

theorem adm_frameWs : Lean.Order.admissible FrameWs :=
  Lean.Order.admissible_pi_apply
    (fun ar (f : Slice Std.U32 → Std.Usize → Std.U32 → Std.U64 → alloc.vec.Vec Std.U32 →
      Result (Out (Option (alloc.vec.Vec Std.U32)))) =>
      ∀ its i d w want, GT ar (f its i d w want) (fun x => x.2.1)) fun ar =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : Std.Usize → Std.U32 → Std.U64 → alloc.vec.Vec Std.U32 →
      Result (Out (Option (alloc.vec.Vec Std.U32)))) =>
      ∀ i d w want, GT ar (f i d w want) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : Std.U32 → Std.U64 → alloc.vec.Vec Std.U32 →
      Result (Out (Option (alloc.vec.Vec Std.U32)))) =>
      ∀ d w want, GT ar (f d w want) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : Std.U64 → alloc.vec.Vec Std.U32 → Result (Out (Option (alloc.vec.Vec Std.U32)))) =>
      ∀ w want, GT ar (f w want) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (f : alloc.vec.Vec Std.U32 → Result (Out (Option (alloc.vec.Vec Std.U32)))) =>
      ∀ want, GT ar (f want) (fun x => x.2.1)) fun _ =>
  Lean.Order.admissible_pi_apply
    (fun _ (r : Result (Out (Option (alloc.vec.Vec Std.U32)))) => GT ar r (fun x => x.2.1)) fun _ =>
  adm_results fun x => Fr ar x.2.1

set_option maxHeartbeats 3000000 in
/-- **The group only grows the arena.** -/
theorem gt_alloc_group (ps : certcheck_mach.path_check.P) :
    FrameW (fun ar => certcheck_mach.path_check.alloc_word ar ps) ∧
      FrameW (fun ar => certcheck_mach.path_check.field_word ar ps) ∧
      FrameWs (fun ar => certcheck_mach.path_check.field_words ar ps) := by
  have j0 := @gt_alloc_word_loop0
  have j1 := @gt_alloc_word_loop1
  refine certcheck_mach.path_check.alloc_word.mutual_fixpoint_induct ps FrameW FrameW FrameWs
    adm_frameW adm_frameW adm_frameWs ?word ?field ?fields
  case word =>
    intro f1 f2 g1 g2 ar v depth work
    beta_reduce
    apply gt_ite <;> intro _
    · exact gt_ok (Fr.refl _)
    apply gt_ite <;> intro _
    · exact gt_ok (Fr.refl _)
    apply gt_ite <;> intro _
    · exact gt_ok (Fr.refl _)
    apply gt_ite <;> intro _
    · exact gt_ok (Fr.refl _)
    refine gt_bind_pure (fun n _ => ?_)
    cases n
    case Op op l n1 =>
      dsimp only
      apply gt_ite <;> intro _
      · -- a tuple: its size, its fields' words, the search
        refine gt_bind_pure (fun n2 _ => ?_)
        cases n2
        case Int k => acrawl
        all_goals exact gt_ok (Fr.refl _)
      · acrawl
    all_goals exact gt_ok (Fr.refl _)
  case field =>
    intro f1 g1 ar x depth work
    beta_reduce
    acrawl
  case fields =>
    intro f1 f2 g1 g2 ar its i depth work want
    beta_reduce
    acrawl

/-- **`alloc_word` only grows the arena.** -/
theorem gt_alloc_word {ar : Arena} {ps : certcheck_mach.path_check.P} {v depth : Std.U32}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1) :=
  (gt_alloc_group ps).1 ar v depth work

theorem gt_field_word {ar : Arena} {ps : certcheck_mach.path_check.P} {x depth : Std.U32}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.field_word ar ps x depth work) (fun x => x.2.1) :=
  (gt_alloc_group ps).2.1 ar x depth work

theorem gt_field_words {ar : Arena} {ps : certcheck_mach.path_check.P} {items : Slice Std.U32}
    {i : Std.Usize} {depth : Std.U32} {work : Std.U64} {want : alloc.vec.Vec Std.U32} :
    GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) :=
  (gt_alloc_group ps).2.2 ar items i depth work want

end BeamcProofs.RouteB.Checker.AllocFrame
