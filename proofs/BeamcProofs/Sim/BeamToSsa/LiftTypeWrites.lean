import BeamcProofs.Sim.BeamToSsa.LiftTypeSolution
import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-! # The effect row covers what an instruction writes and where it branches

`effectTable` gives, for each opcode, the operand positions its row must list as written registers, the X
registers it writes without an operand, and the positions of its failure labels. `effect_covers` proves that the
lifter's `effect_of` lists them. The registers named inside a list operand are in `nil_dests` and `pair_dests`; the
labels of a `select` are in `LiftSelectEdges`.

The proof walks each arm of `effect_of` with one rule per operation (`Walk`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftTypeWrites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftTypeFlow (vec_read vec_push slice_read loop_relates usize_sub_val)
open scoped LiftSelectEdges

set_option maxHeartbeats 2000000

/-! ## What the helpers do to a row -/

/-- The written registers and the edges are kept. -/
def Same (e e' : GuardEffect) : Prop := e'.defs = e.defs ∧ e'.edges = e.edges

theorem Same.trans {a b c : GuardEffect} (first : Same a b) (second : Same b c) : Same a c :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

theorem Same.vals {e e' : GuardEffect} (same : Same e e') {defs edges : List U32} (defsIs : e.defs.val = defs)
    (edgesIs : e.edges.val = edges) : e'.defs.val = defs ∧ e'.edges.val = edges := by
  rw [same.1, same.2]
  exact ⟨defsIs, edgesIs⟩

theorem use_same {s : FnLift} {e e' : GuardEffect} {a : beam.BeamArg} (run : FnLift.use_arg s e a = ok e') :
    Same e e' := by
  unfold FnLift.use_arg at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain rfl := Result.ok_injective run
    exact ⟨rfl, rfl⟩
  | some r =>
    obtain ⟨v, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ⟨rfl, rfl⟩

theorem def_adds {s : FnLift} {e e' : GuardEffect} {a : beam.BeamArg} (run : FnLift.def_arg s e a = ok e') :
    e'.edges = e.edges ∧ (∀ r ∈ e.defs.val, r ∈ e'.defs.val) ∧
      ∀ r, FnLift.rid s a = ok (some r) → r ∈ e'.defs.val := by
  unfold FnLift.def_arg at run
  obtain ⟨o, named, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain rfl := Result.ok_injective run
    refine ⟨rfl, fun _ member => member, fun r named' => ?_⟩
    rw [named] at named'
    cases Result.ok_injective named'
  | some r =>
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have written := vec_push pushed
    refine ⟨rfl, fun x member => ?_, fun x named' => ?_⟩
    · show x ∈ v.val
      rw [written]
      exact List.mem_append_left _ member
    · rw [named] at named'
      obtain rfl := Option.some.inj (Result.ok_injective named')
      show r ∈ v.val
      rw [written]
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem fail_adds {s : FnLift} {e e' : GuardEffect} {a : beam.BeamArg} (run : FnLift.fail_arg s e a = ok e') :
    e'.defs = e.defs ∧ (∀ l ∈ e.edges.val, l ∈ e'.edges.val) ∧
      ∀ l, a = .Label l → l ≠ 0#u32 → l ∈ e'.edges.val := by
  unfold FnLift.fail_arg at run
  cases a with
  | Label label =>
    dsimp only at run
    split at run
    · obtain rfl := Result.ok_injective run
      refine ⟨rfl, fun _ member => member, fun l same nonzero => ?_⟩
      cases same
      exact absurd rfl nonzero
    · obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      have written := vec_push pushed
      refine ⟨rfl, fun l member => ?_, fun l same _ => ?_⟩
      · show l ∈ v.val
        rw [written]
        exact List.mem_append_left _ member
      · cases same
        show label ∈ v.val
        rw [written]
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | _ =>
    obtain rfl := Result.ok_injective run
    exact ⟨rfl, fun _ member => member, fun _ same => by cases same⟩

/-! ## The loops that only read -/

theorem keeps_loop {α : Type} {body : GuardEffect × α → Result (ControlFlow (GuardEffect × α) GuardEffect)}
    (step : ∀ c c', body c = ok (cont c') → Same c.1 c'.1) (last : ∀ c out, body c = ok (done out) → Same c.1 out)
    {c : GuardEffect × α} {out : GuardEffect} (run : loop body c = ok out) : Same c.1 out :=
  loop_relates body (fun c out => Same c.1 out) (fun c c' _ now later => (step c c' now).trans later) last run

theorem range_keeps {n i : U32} {e out : GuardEffect} (run : FnLift.uses_x_range_loop e n i = ok out) :
    Same e out := by
  unfold FnLift.uses_x_range_loop at run
  refine keeps_loop (c := (e, i)) ?_ ?_ run
  · rintro ⟨e, i⟩ ⟨e', i'⟩ step
    simp only [FnLift.uses_x_range_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact ⟨rfl, rfl⟩
    · cases Result.ok_injective step
  · rintro ⟨e, i⟩ out step
    simp only [FnLift.uses_x_range_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- The arguments of a BIF call. -/
theorem call_loop {s : FnLift} {l : alloc.vec.Vec beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : loop (fun (e1, k1) => FnLift.effect_of_loop0.body s l e1 k1) (e, k) = ok out) : Same e out := by
  refine keeps_loop (c := (e, k)) ?_ ?_ run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ step
    simp only [FnLift.effect_of_loop0.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact use_same used1
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop0.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- The operands of a test. -/
theorem arg_loop {s : FnLift} {l : alloc.vec.Vec beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : loop (fun (e1, k1) => FnLift.effect_of_loop15.body s l e1 k1) (e, k) = ok out) : Same e out := by
  refine keeps_loop (c := (e, k)) ?_ ?_ run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ step
    simp only [FnLift.effect_of_loop15.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact use_same used1
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop15.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- The elements of a list operand. -/
theorem list_loop {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : loop (fun (e1, k1) => FnLift.effect_of_loop46.body s l e1 k1) (e, k) = ok out) : Same e out := by
  refine keeps_loop (c := (e, k)) ?_ ?_ run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ step
    simp only [FnLift.effect_of_loop46.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact use_same used1
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop46.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- The values and sizes of a `bs_create_bin`. -/
theorem segment_loop {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : loop (fun (e1, k1) => FnLift.effect_of_loop52.body s l e1 k1) (e, k) = ok out) : Same e out := by
  refine keeps_loop (c := (e, k)) ?_ ?_ run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ step
    simp only [FnLift.effect_of_loop52.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact (use_same used1).trans (use_same used2)
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop52.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- The values of a list of pairs. -/
theorem value_loop {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : loop (fun (e1, k1) => FnLift.effect_of_loop57.body s l e1 k1) (e, k) = ok out) : Same e out := by
  refine keeps_loop (c := (e, k)) ?_ ?_ run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ step
    simp only [FnLift.effect_of_loop57.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact use_same used1
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop57.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨rfl, rfl⟩

/-- Closes the `Same` of a loop that only reads. -/
macro "reads_only" : tactic => `(tactic| (
  intro _ run
  first
    | exact (range_keeps run).vals rfl rfl
    | (unfold FnLift.effect_of_loop0 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop1 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop2 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop3 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop4 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop5 at run; exact (call_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop15 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop16 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop17 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop18 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop19 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop20 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop21 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop22 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop23 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop24 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop25 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop26 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop27 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop28 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop29 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop30 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop31 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop32 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop33 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop34 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop35 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop36 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop37 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop38 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop39 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop40 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop41 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop42 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop43 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop44 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop45 at run; exact (arg_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop46 at run; exact (list_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop49 at run; exact (list_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop50 at run; exact (list_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop53 at run; exact (list_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop54 at run; exact (list_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop52 at run; exact (segment_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop57 at run; exact (value_loop run).vals rfl rfl)
    | (unfold FnLift.effect_of_loop58 at run; exact (value_loop run).vals rfl rfl)))

/-! ## Walking an arm -/

/-- The operands at positions `D` are listed as written, so are the X registers `X`, and the nonzero labels at
positions `E` are edges. -/
structure Knows (s : FnLift) (args : List beam.BeamArg) (defs edges : List U32) (D X E : List Nat) : Prop where
  dests : ∀ i ∈ D, ∀ a r, args[i]? = some a → FnLift.rid s a = ok (some r) → r ∈ defs
  low : ∀ n ∈ X, ∃ r ∈ defs, r.val = n
  labels : ∀ i ∈ E, ∀ l, args[i]? = some (.Label l) → l ≠ 0#u32 → l ∈ edges

theorem Knows.nil (s : FnLift) (args : List beam.BeamArg) (defs edges : List U32) :
    Knows s args defs edges [] [] [] := ⟨by simp, by simp, by simp⟩

/-- Running `act` from a row that knows `D X E` ends in a row that knows `D' X' E'`. -/
def Walk (s : FnLift) (args : List beam.BeamArg) (act : Result (core.result.Result GuardEffect CompileError))
    (defs edges : List U32) (D X E D' X' E' : List Nat) : Prop :=
  Knows s args defs edges D X E → ∀ out, act = ok (.Ok out) → Knows s args out.defs.val out.edges.val D' X' E'

section
variable {s : FnLift} {args : List beam.BeamArg} {D X E D' X' E' : List Nat}

theorem Walk.run {act : Result (core.result.Result GuardEffect CompileError)} {defs edges : List U32}
    (walk : Walk s args act defs edges [] [] [] D' X' E') {out : GuardEffect} (run : act = ok (.Ok out)) :
    Knows s args out.defs.val out.edges.val D' X' E' :=
  walk (Knows.nil s args defs edges) out run

theorem walk_done {out : GuardEffect}
    (sub : (∀ i ∈ D', i ∈ D) ∧ (∀ i ∈ X', i ∈ X) ∧ ∀ i ∈ E', i ∈ E) :
    Walk s args (ok (.Ok out)) out.defs.val out.edges.val D X E D' X' E' := by
  intro known final run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  exact ⟨fun i member => known.dests i (sub.1 i member), fun n member => known.low n (sub.2.1 n member),
    fun i member => known.labels i (sub.2.2 i member)⟩

/-- A step that does not touch the row. -/
theorem walk_skip {α : Type} {act : Result α} {k : α → Result (core.result.Result GuardEffect CompileError)}
    {defs edges : List U32} (next : ∀ x, act = ok x → Walk s args (k x) defs edges D X E D' X' E') :
    Walk s args (act >>= k) defs edges D X E D' X' E' := by
  intro known out run
  obtain ⟨x, ran, run⟩ := (bind_eq_ok _ _ _).mp run
  exact next x ran known out run

theorem walk_index {v : alloc.vec.Vec beam.BeamArg} {j : Usize}
    {k : beam.BeamArg → Result (core.result.Result GuardEffect CompileError)} {defs edges : List U32} (n : Nat)
    (same : j.val = n)
    (next : ∀ a, v.val[n]? = some a → Walk s v.val (k a) defs edges D X E D' X' E') :
    Walk s v.val (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) v j >>= k)
      defs edges D X E D' X' E' := by
  intro known out run
  obtain ⟨a, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := vec_read read
  rw [same] at found
  exact next a found known out run

/-- A step that keeps the written registers and the edges. -/
theorem walk_keep {act : Result GuardEffect} {defs edges : List U32}
    {k : GuardEffect → Result (core.result.Result GuardEffect CompileError)}
    (keeps : ∀ e' : GuardEffect, act = ok e' → e'.defs.val = defs ∧ e'.edges.val = edges)
    (next : ∀ e' : GuardEffect, Walk s args (k e') e'.defs.val e'.edges.val D X E D' X' E') :
    Walk s args (act >>= k) defs edges D X E D' X' E' := by
  intro known out run
  obtain ⟨e', ran, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := keeps e' ran
  exact next e' (by rw [same.1, same.2]; exact known) out run

theorem walk_use {e : GuardEffect} {a : beam.BeamArg}
    {k : GuardEffect → Result (core.result.Result GuardEffect CompileError)}
    (next : ∀ e' : GuardEffect, Walk s args (k e') e'.defs.val e'.edges.val D X E D' X' E') :
    Walk s args (FnLift.use_arg s e a >>= k) e.defs.val e.edges.val D X E D' X' E' :=
  walk_keep (fun _ ran => (use_same ran).vals rfl rfl) next

theorem walk_def {e : GuardEffect} {a : beam.BeamArg}
    {k : GuardEffect → Result (core.result.Result GuardEffect CompileError)} {i : Nat} (at' : args[i]? = some a)
    (next : ∀ e' : GuardEffect, Walk s args (k e') e'.defs.val e'.edges.val (i :: D) X E D' X' E') :
    Walk s args (FnLift.def_arg s e a >>= k) e.defs.val e.edges.val D X E D' X' E' := by
  intro known out run
  obtain ⟨e', ran, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edges, old, new⟩ := def_adds ran
  refine next e' ⟨fun j member b r found named => ?_, fun n member => ?_, ?_⟩ out run
  · rcases List.mem_cons.mp member with rfl | before
    · rw [at'] at found
      obtain rfl := Option.some.inj found
      exact new r named
    · exact old r (known.dests j before b r found named)
  · obtain ⟨r, inside, same⟩ := known.low n member
    exact ⟨r, old r inside, same⟩
  · rw [edges]
    exact known.labels

theorem walk_fail {e : GuardEffect} {a : beam.BeamArg}
    {k : GuardEffect → Result (core.result.Result GuardEffect CompileError)} {i : Nat} (at' : args[i]? = some a)
    (next : ∀ e' : GuardEffect, Walk s args (k e') e'.defs.val e'.edges.val D X (i :: E) D' X' E') :
    Walk s args (FnLift.fail_arg s e a >>= k) e.defs.val e.edges.val D X E D' X' E' := by
  intro known out run
  obtain ⟨e', ran, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, old, new⟩ := fail_adds ran
  refine next e' ⟨?_, ?_, fun j member l found nonzero => ?_⟩ out run
  · rw [defs]
    exact known.dests
  · rw [defs]
    exact known.low
  · rcases List.mem_cons.mp member with rfl | before
    · rw [at'] at found
      exact new l (Option.some.inj found) nonzero
    · exact old l (known.labels j before l found nonzero)

/-- A failure label read by `label_of` and pushed. -/
theorem walk_label {a : beam.BeamArg} {defs : List U32} {ev : alloc.vec.Vec U32}
    {k : alloc.vec.Vec U32 → Result (core.result.Result GuardEffect CompileError)} {i : Nat}
    (at' : args[i]? = some a)
    (next : ∀ v : alloc.vec.Vec U32, Walk s args (k v) defs v.val D X (i :: E) D' X' E') :
    Walk s args (ssa.lift.label_of a >>= fun l => alloc.vec.Vec.push ev l >>= k) defs ev.val D X E D' X' E' := by
  intro known out run
  obtain ⟨label, named, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  have written := vec_push pushed
  refine next v ⟨known.dests, known.low, fun j member l found nonzero => ?_⟩ out run
  rw [written]
  rcases List.mem_cons.mp member with rfl | before
  · rw [at'] at found
    obtain rfl := Option.some.inj found
    obtain rfl := Result.ok_injective named
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_left _ (known.labels j before l found nonzero)

/-- An X register written without an operand. -/
theorem walk_low {dv : alloc.vec.Vec U32} {edges : List U32} {x : U32}
    {k : alloc.vec.Vec U32 → Result (core.result.Result GuardEffect CompileError)} (n : Nat) (same : x.val = n)
    (next : ∀ v : alloc.vec.Vec U32, Walk s args (k v) v.val edges D (n :: X) E D' X' E') :
    Walk s args (alloc.vec.Vec.push dv x >>= k) dv.val edges D X E D' X' E' := by
  intro known out run
  obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  have written := vec_push pushed
  refine next v ⟨fun j member b r found named => ?_, fun m member => ?_, known.labels⟩ out run
  · rw [written]
    exact List.mem_append_left _ (known.dests j member b r found named)
  · rw [written]
    rcases List.mem_cons.mp member with rfl | before
    · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), same⟩
    · obtain ⟨r, inside, same'⟩ := known.low m before
      exact ⟨r, List.mem_append_left _ inside, same'⟩

end

theorem last_val {v : alloc.vec.Vec beam.BeamArg} {j : Usize} (run : alloc.vec.Vec.len v - 1#usize = ok j) :
    j.val = v.val.length - 1 := by
  have value := usize_sub_val run
  have one : (1#usize).val = 1 := rfl
  have len : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  omega

theorem opcode_is {ins : beam.BeamInstr} {op : U16} (same : ins.opcode.val = op.val) : ins.opcode = op :=
  UScalar.eq_of_val_eq same

section
variable {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}

/-- Calls whose result is x0. -/
theorem covers_call (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 4#u16 ∨ ins.opcode = 7#u16 ∨ ins.opcode = 112#u16 ∨ ins.opcode = 75#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_skip fun _ _ => ?_
    refine walk_keep ?_ fun _ => ?_
    · reads_only
    refine walk_low 0 rfl fun _ => ?_
    exact walk_done (by simp)

/-- `call_fun2`. -/
theorem covers_call_fun2 (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 178#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_skip fun _ _ => ?_
  refine walk_use fun _ => ?_
  refine walk_low 0 rfl fun _ => ?_
  exact walk_done (by simp)

/-- `bif0`. -/
theorem covers_bif0 (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 9#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_def at1 fun _ => ?_
  exact walk_done (by simp)

/-- `init`. -/
theorem covers_init (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 17#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [0] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_def at0 fun _ => ?_
  exact walk_done (by simp)

/-- `send`. -/
theorem covers_send (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 20#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_low 0 rfl fun _ => ?_
  exact walk_done (by simp)

/-- `loop_rec`. -/
theorem covers_loop_rec (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 23#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_label at0 fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_def at1 fun _ => ?_
  exact walk_done (by simp)

/-- A branch without a register. -/
theorem covers_jump (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 24#u16 ∨ ins.opcode = 25#u16 ∨ ins.opcode = 61#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_label at0 fun _ => ?_
    exact walk_done (by simp)

/-- `wait_timeout`. -/
theorem covers_wait_timeout (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 26#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_label at0 fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  exact walk_done (by simp)

/-- The tests of the operands after the label. -/
theorem covers_test (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 39#u16 ∨ ins.opcode = 40#u16 ∨ ins.opcode = 41#u16 ∨ ins.opcode = 42#u16 ∨
      ins.opcode = 43#u16 ∨ ins.opcode = 44#u16 ∨ ins.opcode = 45#u16 ∨ ins.opcode = 46#u16 ∨ ins.opcode = 47#u16 ∨
      ins.opcode = 48#u16 ∨ ins.opcode = 49#u16 ∨ ins.opcode = 50#u16 ∨ ins.opcode = 51#u16 ∨ ins.opcode = 52#u16 ∨
      ins.opcode = 53#u16 ∨ ins.opcode = 55#u16 ∨ ins.opcode = 56#u16 ∨ ins.opcode = 57#u16 ∨ ins.opcode = 58#u16 ∨
      ins.opcode = 77#u16 ∨ ins.opcode = 114#u16 ∨ ins.opcode = 115#u16 ∨ ins.opcode = 129#u16 ∨
      ins.opcode = 156#u16 ∨ ins.opcode = 159#u16 ∨ ins.opcode = 186#u16 ∨ ins.opcode = 187#u16 ∨
      ins.opcode = 190#u16 ∨ ins.opcode = 121#u16 ∨ ins.opcode = 131#u16 ∨ ins.opcode = 132#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op |
    op | op | op | op | op | op | op | op | op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_label at0 fun _ => ?_
    refine walk_keep ?_ fun _ => ?_
    · reads_only
    exact walk_done (by simp)

/-- `has_map_fields`. -/
theorem covers_has_map_fields (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 157#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_label at0 fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  exact walk_done (by simp)

/-- `try_case`. -/
theorem covers_try_case (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 106#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0, 1, 2] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · intro _ killed
    split at killed
    · obtain rfl := Result.ok_injective killed
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, killed⟩ := (bind_eq_ok _ _ _).mp killed
      obtain rfl := Result.ok_injective killed
      exact ⟨rfl, rfl⟩
  refine walk_skip fun _ _ => ?_
  refine walk_low 0 rfl fun _ => ?_
  refine walk_low 1 rfl fun _ => ?_
  refine walk_low 2 rfl fun _ => ?_
  exact walk_done (by simp)

/-- One source, then one destination. -/
theorem covers_copy (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 64#u16 ∨ ins.opcode = 162#u16 ∨ ins.opcode = 163#u16 ∨ ins.opcode = 96#u16 ∨
      ins.opcode = 97#u16 ∨ ins.opcode = 167#u16 ∨ ins.opcode = 165#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_def at1 fun _ => ?_
    exact walk_done (by simp)

/-- `get_list`. -/
theorem covers_get_list (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 65#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1, 2] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_def at1 fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_def at2 fun _ => ?_
  exact walk_done (by simp)

/-- `get_tuple_element`. -/
theorem covers_get_element (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 66#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [2] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_def at2 fun _ => ?_
  exact walk_done (by simp)

/-- `set_tuple_element`. -/
theorem covers_set_element (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 67#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_def at1 fun _ => ?_
  exact walk_done (by simp)

/-- `put_list`. -/
theorem covers_put_list (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 69#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [2] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_def at2 fun _ => ?_
  exact walk_done (by simp)

/-- `put_tuple2`. -/
theorem covers_put_tuple (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 164#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [0] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_def at0 fun _ => ?_
  exact walk_done (by simp)

/-- `make_fun3`. -/
theorem covers_make_fun (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 171#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [1] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_def at1 fun _ => ?_
  exact walk_done (by simp)

/-- Float arithmetic. -/
theorem covers_float_arith (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 98#u16 ∨ ins.opcode = 99#u16 ∨ ins.opcode = 100#u16 ∨ ins.opcode = 101#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [3] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 2 rfl fun _ at2 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 3 rfl fun _ at3 => ?_
    refine walk_def at3 fun _ => ?_
    exact walk_done (by simp)

/-- `fnegate`. -/
theorem covers_float_negate (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 102#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [2] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_def at2 fun _ => ?_
  exact walk_done (by simp)

/-- `raw_raise`. -/
theorem covers_raw_raise (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 161#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_low 0 rfl fun _ => ?_
  exact walk_done (by simp)

/-- `build_stacktrace` and `bs_init_writable`. -/
theorem covers_x0 (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 160#u16 ∨ ins.opcode = 133#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [0] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_skip fun _ _ => ?_
    refine walk_low 0 rfl fun _ => ?_
    exact walk_done (by simp)

/-- `swap`. -/
theorem covers_swap (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 169#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [0, 1] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_def at0 fun _ => ?_
  refine walk_def at1 fun _ => ?_
  exact walk_done (by simp)

/-- `bs_start_match3`. -/
theorem covers_start_match3 (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 166#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [3] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_fail at0 fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 3 rfl fun _ at3 => ?_
  refine walk_def at3 fun _ => ?_
  exact walk_done (by simp)

/-- `bs_start_match4`. -/
theorem covers_start_match4 (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 170#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [3] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_fail at0 fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 3 rfl fun _ at3 => ?_
  refine walk_def at3 fun _ => ?_
  exact walk_done (by simp)

/-- The sized `bs_get_*2`. -/
theorem covers_bs_get (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 117#u16 ∨ ins.opcode = 118#u16 ∨ ins.opcode = 119#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [6] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_fail at0 fun _ => ?_
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 3 rfl fun _ at3 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 6 rfl fun _ at6 => ?_
    refine walk_def at6 fun _ => ?_
    exact walk_done (by simp)

/-- `bs_skip_bits2`. -/
theorem covers_bs_skip (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 120#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_fail at0 fun _ => ?_
  refine walk_index 1 rfl fun _ at1 => ?_
  refine walk_use fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_use fun _ => ?_
  exact walk_done (by simp)

/-- `bs_get_utf*`, and `get_record_field`. -/
theorem covers_get_utf (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 138#u16 ∨ ins.opcode = 140#u16 ∨ ins.opcode = 142#u16 ∨ ins.opcode = 191#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [4] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_fail at0 fun _ => ?_
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_use fun _ => ?_
    refine walk_index 4 rfl fun _ at4 => ?_
    refine walk_def at4 fun _ => ?_
    exact walk_done (by simp)

/-- `bs_skip_utf*`. -/
theorem covers_skip_utf (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 139#u16 ∨ ins.opcode = 141#u16 ∨ ins.opcode = 143#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_fail at0 fun _ => ?_
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_use fun _ => ?_
    exact walk_done (by simp)

/-- `bs_create_bin`. -/
theorem covers_create_bin (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 177#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [4] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_fail at0 fun _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_index 4 rfl fun _ at4 => ?_
  refine walk_def at4 fun _ => ?_
  exact walk_done (by simp)

/-- `put_map_*`. -/
theorem covers_put_map (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 154#u16 ∨ ins.opcode = 155#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [2] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_fail at0 fun _ => ?_
    refine walk_index 1 rfl fun _ at1 => ?_
    refine walk_use fun _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_keep ?_ fun _ => ?_
    · reads_only
    refine walk_index 2 rfl fun _ at2 => ?_
    refine walk_def at2 fun _ => ?_
    exact walk_done (by simp)

/-- `put_record`. -/
theorem covers_put_record (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 189#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [3] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_fail at0 fun _ => ?_
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_use fun _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_index 3 rfl fun _ at3 => ?_
  refine walk_def at3 fun _ => ?_
  exact walk_done (by simp)

/-- `update_record`. -/
theorem covers_update_record (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 181#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [3] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 2 rfl fun _ at2 => ?_
  refine walk_use fun _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_skip fun _ _ => ?_
  refine walk_keep ?_ fun _ => ?_
  · reads_only
  refine walk_index 3 rfl fun _ at3 => ?_
  refine walk_def at3 fun _ => ?_
  exact walk_done (by simp)

/-- `recv_marker_reserve`. -/
theorem covers_marker_reserve (atIndex : input.m.code.val[j.val]? = some ins) (op : ins.opcode = 175#u16)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [0] [] [] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  rw [if_pos (by unfold beam.opcodes.OP_RECV_MARKER_RESERVE; rfl)] at run
  refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
  refine walk_index 0 rfl fun _ at0 => ?_
  refine walk_def at0 fun _ => ?_
  exact walk_done (by simp)

/-- The BIF calls with arguments: the destination is the last operand. -/
theorem covers_bif (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode = 10#u16 ∨ ins.opcode = 11#u16 ∨ ins.opcode = 185#u16 ∨ ins.opcode = 124#u16 ∨
      ins.opcode = 125#u16 ∨ ins.opcode = 152#u16) (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val [ins.args.val.length - 1] [] [0] := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op | op | op | op | op
  all_goals
    rw [op] at run
    reduce_at run
    refine Walk.run (defs := e0.defs.val) (edges := e0.edges.val) ?_ run
    refine walk_index 0 rfl fun _ at0 => ?_
    refine walk_fail at0 fun _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_skip fun _ _ => ?_
    refine walk_keep ?_ fun _ => ?_
    · reads_only
    refine walk_skip fun _ last => ?_
    refine walk_index (ins.args.val.length - 1) (last_val last) fun _ atLast => ?_
    refine walk_def atLast fun _ => ?_
    exact walk_done (by simp)

end

/-! ## The table -/

/-- For an opcode with `len` operands: the positions of the registers it writes, the X registers it writes without
an operand, and the positions of its failure labels. Opcodes not listed owe nothing here. -/
def effectTable (op len : Nat) : List Nat × List Nat × List Nat :=
  match op with
  | 4 | 7 | 20 | 75 | 112 | 133 | 160 | 161 | 178 => ([], [0], [])
  | 9 | 64 | 67 | 96 | 97 | 162 | 163 | 165 | 167 | 171 => ([1], [], [])
  | 17 | 164 | 175 => ([0], [], [])
  | 23 => ([1], [], [0])
  | 24 | 25 | 26 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 55
  | 56 | 57 | 58 | 61 | 77 | 114 | 115 | 120 | 121 | 129 | 131 | 132 | 139 | 141 | 143 | 156
  | 157 | 159 | 186 | 187 | 190 => ([], [], [0])
  | 65 => ([1, 2], [], [])
  | 66 | 69 | 102 => ([2], [], [])
  | 98 | 99 | 100 | 101 | 181 => ([3], [], [])
  | 106 => ([], [0, 1, 2], [])
  | 117 | 118 | 119 => ([6], [], [0])
  | 138 | 140 | 142 | 177 | 191 => ([4], [], [0])
  | 154 | 155 => ([2], [], [0])
  | 166 | 170 | 189 => ([3], [], [0])
  | 169 => ([0, 1], [], [])
  | 10 | 11 | 124 | 125 | 152 | 185 => ([len - 1], [], [0])
  | _ => ([], [], [])

/-- **The row of an instruction covers its table.** -/
theorem effect_covers {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    (atIndex : input.m.code.val[j.val]? = some ins) (run : FnLift.effect_of s input j = ok (.Ok e)) :
    Knows s ins.args.val e.defs.val e.edges.val (effectTable ins.opcode.val ins.args.val.length).1
      (effectTable ins.opcode.val ins.args.val.length).2.1 (effectTable ins.opcode.val ins.args.val.length).2.2 := by
  generalize table : effectTable ins.opcode.val ins.args.val.length = t
  generalize same : ins.opcode.val = op at table
  unfold effectTable at table
  split at table <;> subst table
  · exact covers_call atIndex (.inl (opcode_is (op := 4#u16) same)) run
  · exact covers_call atIndex (.inr (.inl (opcode_is (op := 7#u16) same))) run
  · exact covers_send atIndex (opcode_is (op := 20#u16) same) run
  · exact covers_call atIndex (.inr (.inr (.inr (opcode_is (op := 75#u16) same)))) run
  · exact covers_call atIndex (.inr (.inr (.inl (opcode_is (op := 112#u16) same)))) run
  · exact covers_x0 atIndex (.inr (opcode_is (op := 133#u16) same)) run
  · exact covers_x0 atIndex (.inl (opcode_is (op := 160#u16) same)) run
  · exact covers_raw_raise atIndex (opcode_is (op := 161#u16) same) run
  · exact covers_call_fun2 atIndex (opcode_is (op := 178#u16) same) run
  · exact covers_bif0 atIndex (opcode_is (op := 9#u16) same) run
  · exact covers_copy atIndex (.inl (opcode_is (op := 64#u16) same)) run
  · exact covers_set_element atIndex (opcode_is (op := 67#u16) same) run
  · exact covers_copy atIndex (.inr (.inr (.inr (.inl (opcode_is (op := 96#u16) same))))) run
  · exact covers_copy atIndex (.inr (.inr (.inr (.inr (.inl (opcode_is (op := 97#u16) same)))))) run
  · exact covers_copy atIndex (.inr (.inl (opcode_is (op := 162#u16) same))) run
  · exact covers_copy atIndex (.inr (.inr (.inl (opcode_is (op := 163#u16) same)))) run
  · exact covers_copy atIndex (.inr (.inr (.inr (.inr (.inr (.inr (opcode_is (op := 165#u16) same))))))) run
  · exact covers_copy atIndex (.inr (.inr (.inr (.inr (.inr (.inl (opcode_is (op := 167#u16) same))))))) run
  · exact covers_make_fun atIndex (opcode_is (op := 171#u16) same) run
  · exact covers_init atIndex (opcode_is (op := 17#u16) same) run
  · exact covers_put_tuple atIndex (opcode_is (op := 164#u16) same) run
  · exact covers_marker_reserve atIndex (opcode_is (op := 175#u16) same) run
  · exact covers_loop_rec atIndex (opcode_is (op := 23#u16) same) run
  · exact covers_jump atIndex (.inl (opcode_is (op := 24#u16) same)) run
  · exact covers_jump atIndex (.inr (.inl (opcode_is (op := 25#u16) same))) run
  · exact covers_wait_timeout atIndex (opcode_is (op := 26#u16) same) run
  · exact covers_test atIndex (by rw [opcode_is (op := 39#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 40#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 41#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 42#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 43#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 44#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 45#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 46#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 47#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 48#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 49#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 50#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 51#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 52#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 53#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 55#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 56#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 57#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 58#u16) same]; decide) run
  · exact covers_jump atIndex (.inr (.inr (opcode_is (op := 61#u16) same))) run
  · exact covers_test atIndex (by rw [opcode_is (op := 77#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 114#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 115#u16) same]; decide) run
  · exact covers_bs_skip atIndex (opcode_is (op := 120#u16) same) run
  · exact covers_test atIndex (by rw [opcode_is (op := 121#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 129#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 131#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 132#u16) same]; decide) run
  · exact covers_skip_utf atIndex (.inl (opcode_is (op := 139#u16) same)) run
  · exact covers_skip_utf atIndex (.inr (.inl (opcode_is (op := 141#u16) same))) run
  · exact covers_skip_utf atIndex (.inr (.inr (opcode_is (op := 143#u16) same))) run
  · exact covers_test atIndex (by rw [opcode_is (op := 156#u16) same]; decide) run
  · exact covers_has_map_fields atIndex (opcode_is (op := 157#u16) same) run
  · exact covers_test atIndex (by rw [opcode_is (op := 159#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 186#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 187#u16) same]; decide) run
  · exact covers_test atIndex (by rw [opcode_is (op := 190#u16) same]; decide) run
  · exact covers_get_list atIndex (opcode_is (op := 65#u16) same) run
  · exact covers_get_element atIndex (opcode_is (op := 66#u16) same) run
  · exact covers_put_list atIndex (opcode_is (op := 69#u16) same) run
  · exact covers_float_negate atIndex (opcode_is (op := 102#u16) same) run
  · exact covers_float_arith atIndex (.inl (opcode_is (op := 98#u16) same)) run
  · exact covers_float_arith atIndex (.inr (.inl (opcode_is (op := 99#u16) same))) run
  · exact covers_float_arith atIndex (.inr (.inr (.inl (opcode_is (op := 100#u16) same)))) run
  · exact covers_float_arith atIndex (.inr (.inr (.inr (opcode_is (op := 101#u16) same)))) run
  · exact covers_update_record atIndex (opcode_is (op := 181#u16) same) run
  · exact covers_try_case atIndex (opcode_is (op := 106#u16) same) run
  · exact covers_bs_get atIndex (.inl (opcode_is (op := 117#u16) same)) run
  · exact covers_bs_get atIndex (.inr (.inl (opcode_is (op := 118#u16) same))) run
  · exact covers_bs_get atIndex (.inr (.inr (opcode_is (op := 119#u16) same))) run
  · exact covers_get_utf atIndex (.inl (opcode_is (op := 138#u16) same)) run
  · exact covers_get_utf atIndex (.inr (.inl (opcode_is (op := 140#u16) same))) run
  · exact covers_get_utf atIndex (.inr (.inr (.inl (opcode_is (op := 142#u16) same)))) run
  · exact covers_create_bin atIndex (opcode_is (op := 177#u16) same) run
  · exact covers_get_utf atIndex (.inr (.inr (.inr (opcode_is (op := 191#u16) same)))) run
  · exact covers_put_map atIndex (.inl (opcode_is (op := 154#u16) same)) run
  · exact covers_put_map atIndex (.inr (opcode_is (op := 155#u16) same)) run
  · exact covers_start_match3 atIndex (opcode_is (op := 166#u16) same) run
  · exact covers_start_match4 atIndex (opcode_is (op := 170#u16) same) run
  · exact covers_put_record atIndex (opcode_is (op := 189#u16) same) run
  · exact covers_swap atIndex (opcode_is (op := 169#u16) same) run
  · exact covers_bif atIndex (.inl (opcode_is (op := 10#u16) same)) run
  · exact covers_bif atIndex (.inr (.inl (opcode_is (op := 11#u16) same))) run
  · exact covers_bif atIndex (.inr (.inr (.inr (.inl (opcode_is (op := 124#u16) same))))) run
  · exact covers_bif atIndex (.inr (.inr (.inr (.inr (.inl (opcode_is (op := 125#u16) same)))))) run
  · exact covers_bif atIndex (.inr (.inr (.inr (.inr (.inr (opcode_is (op := 152#u16) same)))))) run
  · exact covers_bif atIndex (.inr (.inr (.inl (opcode_is (op := 185#u16) same)))) run
  · exact Knows.nil _ _ _ _

/-! ## Registers named in a list operand -/

/-- What a loop over a list of destinations leaves: the listed registers at the positions `P` from `k` on. -/
def Lists (s : FnLift) (l : Slice beam.BeamArg) (P : Nat → Prop) (c : GuardEffect × Usize) (out : GuardEffect) :
    Prop :=
  (∀ r ∈ c.1.defs.val, r ∈ out.defs.val) ∧ c.1.edges = out.edges ∧
    ∀ (m : Nat) (a : beam.BeamArg) (r : U32), c.2.val ≤ m → P (m - c.2.val) → l.val[m]? = some a →
      FnLift.rid s a = ok (some r) → r ∈ out.defs.val

theorem init_loop {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : FnLift.effect_of_loop14 s e l k = ok out) : Lists s l (fun _ => True) (e, k) out := by
  unfold FnLift.effect_of_loop14 at run
  refine loop_relates _ (Lists s l fun _ => True) ?_ ?_ (x := (e, k)) run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ out step ⟨grown, edges, listed⟩
    simp only [FnLift.effect_of_loop14.body] at step
    split at step
    · obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have next := LiftF0Rows.usize_add_val succ
      have one : (1#usize).val = 1 := rfl
      obtain ⟨sameEdges, old, new⟩ := def_adds added
      dsimp only at grown edges listed
      refine ⟨fun r member => grown r (old r member), sameEdges.symm.trans edges, fun m b r low _ found named => ?_⟩
      have low : k.val ≤ m := low
      by_cases here : m = k.val
      · subst here
        rw [slice_read read] at found
        obtain rfl := Option.some.inj found
        exact grown r (new r named)
      · exact listed m b r (by omega) trivial found named
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop14.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      refine ⟨fun _ member => member, rfl, fun m b r low _ found _ => ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have past' : ¬ k.val < l.val.length := by simpa [Slice.len] using past
      have low : k.val ≤ m := low
      omega

theorem pair_loop55 {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : FnLift.effect_of_loop55 s e l k = ok out) : Lists s l (fun m => m % 2 = 1) (e, k) out := by
  unfold FnLift.effect_of_loop55 at run
  refine loop_relates _ (Lists s l fun m => m % 2 = 1) ?_ ?_ (x := (e, k)) run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ out step ⟨grown, edges, listed⟩
    simp only [FnLift.effect_of_loop55.body] at step
    obtain ⟨i, second, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, used, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have next := LiftF0Rows.usize_add_val succ
      have secondVal := LiftF0Rows.usize_add_val second
      have one : (1#usize).val = 1 := rfl
      have two : (2#usize).val = 2 := rfl
      obtain ⟨sameEdges, old, new⟩ := def_adds added
      dsimp only at grown edges listed
      refine ⟨fun r member => grown r (old r (by rw [(use_same used).1]; exact member)),
        (use_same used).2.symm.trans (sameEdges.symm.trans edges), fun m b r low odd found named => ?_⟩
      have low : k.val ≤ m := low
      have odd : (m - k.val) % 2 = 1 := odd
      by_cases here : m = i.val
      · subst here
        rw [slice_read read] at found
        obtain rfl := Option.some.inj found
        exact grown r (new r named)
      · exact listed m b r (by omega) (by show (m - _) % 2 = 1; omega) found named
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop55.body] at step
    obtain ⟨i, second, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      refine ⟨fun _ member => member, rfl, fun m b r low odd found _ => ?_⟩
      have secondVal := LiftF0Rows.usize_add_val second
      have one : (1#usize).val = 1 := rfl
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have past' : ¬ i.val < l.val.length := by simpa [Slice.len] using past
      have low : k.val ≤ m := low
      have odd : (m - k.val) % 2 = 1 := odd
      omega

theorem pair_loop56 {s : FnLift} {l : Slice beam.BeamArg} {e out : GuardEffect} {k : Usize}
    (run : FnLift.effect_of_loop56 s e l k = ok out) : Lists s l (fun m => m % 2 = 1) (e, k) out := by
  unfold FnLift.effect_of_loop56 at run
  refine loop_relates _ (Lists s l fun m => m % 2 = 1) ?_ ?_ (x := (e, k)) run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ out step ⟨grown, edges, listed⟩
    simp only [FnLift.effect_of_loop56.body] at step
    obtain ⟨i, second, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have next := LiftF0Rows.usize_add_val succ
      have secondVal := LiftF0Rows.usize_add_val second
      have one : (1#usize).val = 1 := rfl
      have two : (2#usize).val = 2 := rfl
      obtain ⟨sameEdges, old, new⟩ := def_adds added
      dsimp only at grown edges listed
      refine ⟨fun r member => grown r (old r member),
        sameEdges.symm.trans edges, fun m b r low odd found named => ?_⟩
      have low : k.val ≤ m := low
      have odd : (m - k.val) % 2 = 1 := odd
      by_cases here : m = i.val
      · subst here
        rw [slice_read read] at found
        obtain rfl := Option.some.inj found
        exact grown r (new r named)
      · exact listed m b r (by omega) (by show (m - _) % 2 = 1; omega) found named
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step
    simp only [FnLift.effect_of_loop56.body] at step
    obtain ⟨i, second, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      refine ⟨fun _ member => member, rfl, fun m b r low odd found _ => ?_⟩
      have secondVal := LiftF0Rows.usize_add_val second
      have one : (1#usize).val = 1 := rfl
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have past' : ¬ i.val < l.val.length := by simpa [Slice.len] using past
      have low : k.val ≤ m := low
      have odd : (m - k.val) % 2 = 1 := odd
      omega

section
variable {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}

/-- `init_yregs` lists every register of its list. -/
theorem nil_dests (atIndex : input.m.code.val[j.val]? = some ins) (op : ins.opcode.val = 172)
    (run : FnLift.effect_of s input j = ok (.Ok e)) {a : beam.BeamArg} {l : Slice beam.BeamArg}
    (listArg : ins.args.val[0]? = some a) (listOf : ssa.lift.list_of a = ok l) {b : beam.BeamArg} {r : U32}
    (member : b ∈ l.val) (named : FnLift.rid s b = ok (some r)) : r ∈ e.defs.val := by
  have op := opcode_is (op := 172#u16) op
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [op] at run
  reduce_at run
  obtain ⟨a', read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l', listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  obtain rfl := Option.some.inj (listArg.symm.trans (vec_read read))
  obtain rfl := Result.ok_injective (listOf.symm.trans listed)
  obtain ⟨m, inside, rfl⟩ := List.getElem_of_mem member
  exact (init_loop loops).2.2 m _ r (Nat.zero_le _) trivial (List.getElem?_eq_getElem inside) named

/-- `get_map_elements` and `get_record_elements` list their failure label and every register of their pairs. -/
theorem pair_dests (atIndex : input.m.code.val[j.val]? = some ins)
    (op : ins.opcode.val = 158 ∨ ins.opcode.val = 188) (run : FnLift.effect_of s input j = ok (.Ok e)) :
    (∀ l, ins.args.val[0]? = some (.Label l) → l ∈ e.edges.val) ∧
    ∀ (a : beam.BeamArg) (l : Slice beam.BeamArg) (m : Nat) (b : beam.BeamArg) (r : U32),
      ins.args.val[2]? = some a → ssa.lift.list_of a = ok l → m % 2 = 1 → l.val[m]? = some b →
        FnLift.rid s b = ok (some r) → r ∈ e.defs.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases op with op | op
  · have op := opcode_is (op := 158#u16) op
    rw [op] at run
    reduce_at run
    obtain ⟨a0, read0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelOf, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a', read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l', listed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, loops, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    obtain ⟨-, edges, dests⟩ := pair_loop55 loops
    refine ⟨fun l failArg => ?_, fun a l m b r listArg listOf odd found named => ?_⟩
    · obtain rfl := Option.some.inj (failArg.symm.trans (vec_read read0))
      obtain rfl := Result.ok_injective labelOf
      have listed0 : l ∈ v.val := by
        rw [vec_push pushed]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have usedEdges : e1.edges = v := (use_same used).2
      have edges : e1.edges = _ := edges
      rw [← edges, usedEdges]
      exact listed0
    · obtain rfl := Option.some.inj (listArg.symm.trans (vec_read read))
      obtain rfl := Result.ok_injective (listOf.symm.trans listed)
      exact dests m b r (Nat.zero_le _) odd found named
  · have op := opcode_is (op := 188#u16) op
    rw [op] at run
    reduce_at run
    obtain ⟨a0, read0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelOf, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a', read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l', listed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, loops, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    obtain ⟨-, edges, dests⟩ := pair_loop56 loops
    refine ⟨fun l failArg => ?_, fun a l m b r listArg listOf odd found named => ?_⟩
    · obtain rfl := Option.some.inj (failArg.symm.trans (vec_read read0))
      obtain rfl := Result.ok_injective labelOf
      have listed0 : l ∈ v.val := by
        rw [vec_push pushed]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have usedEdges : e1.edges = v := (use_same used).2
      have edges : e1.edges = _ := edges
      rw [← edges, usedEdges]
      exact listed0
    · obtain rfl := Option.some.inj (listArg.symm.trans (vec_read read))
      obtain rfl := Result.ok_injective (listOf.symm.trans listed)
      exact dests m b r (Nat.zero_le _) odd found named

end

end BeamcProofs.Sim.BeamToSsa.LiftTypeWrites
