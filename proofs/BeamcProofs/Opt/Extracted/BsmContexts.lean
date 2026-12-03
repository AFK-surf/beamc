import BeamcProofs.Opt.Extracted.BsmContextEdges
import BeamcProofs.Opt.FullPassSound.Dce.IncomingEdges

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row)

def ClosedContexts (f : ssa.SsaFunction) (marks : Contexts) (edges : Predecessors) : Prop :=
  ∀ (b : Usize) row, 0 < b.val → f.blocks.val[b.val]? = some row →
    CheckedBlock f marks edges b row.params

private theorem sweep {f : ssa.SsaFunction} {input output : Contexts} {edges : Predecessors}
    {last : Usize} {changed : Bool}
    (run : opt.bsm.ctx_values_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types input 1#usize edges false = ok (output, last, changed)) :
    Subset output input ∧ (changed = false → output = input ∧ ClosedContexts f output edges) := by
  let checked (k : Usize) := ∀ (b : Usize) row, 0 < b.val → b < k →
    f.blocks.val[b.val]? = some row → CheckedBlock f input edges b row.params
  unfold opt.bsm.ctx_values_loop1_loop0 at run
  refine loop_partial _ (fun (marks, b, flag) => Subset marks input ∧
      (flag = false → marks = input ∧ checked b))
    (fun (marks, _, flag) => Subset marks input ∧ (flag = false → marks = input ∧ ClosedContexts f marks edges))
    ?_ _ ⟨fun _ a => a, fun _ => ⟨rfl, ?_⟩⟩ _ run
  · rintro ⟨marks, b, flag⟩ prior
    constructor
    · rintro ⟨out, _, stable⟩ stop
      simp only [opt.bsm.ctx_values_loop1_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i outside
        cases Result.ok_injective stop
        refine ⟨prior.1, fun unchanged => ?_⟩
        obtain ⟨rfl, previous⟩ := prior.2 unchanged
        refine ⟨rfl, fun k row positive read => previous k row positive ?_ read⟩
        have finish : f.blocks.val.length ≤ b.val := by simpa using outside
        change k.val < b.val
        exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).1 finish
    · rintro ⟨out, next, touched⟩ step
      simp only [opt.bsm.ctx_values_loop1_loop0.body] at step
      split at step
      · obtain ⟨row, atRow, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, scan, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨subset, stable⟩ := scan_parameters scan
        refine ⟨fun i marked => prior.1 i (subset i marked), fun unchanged => ?_⟩
        obtain ⟨rfl, oldFlag, current⟩ := stable unchanged
        obtain ⟨rfl, checkedBefore⟩ := prior.2 oldFlag
        refine ⟨rfl, fun k other positive within read => ?_⟩
        by_cases earlier : k < b
        · exact checkedBefore k other positive earlier read
        · have bounds : ¬ k.val < b.val ∧ k.val < next.val := ⟨earlier, within⟩
          have same : k = b := UScalar.eq_of_val_eq (by have := add1_ok _ _ inc; omega)
          subst k
          cases Option.some.inj ((read_row atRow).symm.trans read)
          exact current
      · cases Result.ok_injective step
  · intro b _ positive early _
    have small : b.val < 1 := early
    omega

private theorem prune {f : ssa.SsaFunction} {seeded final : Contexts} {edges : Predecessors}
    {cursor : Usize}
    (run : opt.bsm.ctx_values_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types seeded cursor edges true = ok final) :
    Subset final seeded ∧ ClosedContexts f final edges := by
  unfold opt.bsm.ctx_values_loop1 at run
  refine loop_partial _ (fun (marks, _, changed) => Subset marks seeded ∧
      (changed = false → ClosedContexts f marks edges))
    (fun marks => Subset marks seeded ∧ ClosedContexts f marks edges) ?_ _
    ⟨fun _ a => a, fun h => by cases h⟩ _ run
  rintro ⟨marks, b, changed⟩ prior
  constructor
  · intro out stop
    simp only [opt.bsm.ctx_values_loop1.body] at stop
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at stop
    · cases Result.ok_injective stop
      exact ⟨prior.1, prior.2 rfl⟩
    · simp [bind_eq_ok] at stop
  · rintro ⟨out, next, flag⟩ step
    simp only [opt.bsm.ctx_values_loop1.body] at step
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
    · cases Result.ok_injective step
    · obtain ⟨⟨_, _, _⟩, scan, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨subset, stable⟩ := sweep scan
      exact ⟨fun k marked => prior.1 k (subset k marked), fun unchanged => (stable unchanged).2⟩

/-- A successful production computation only retains start destinations
and optimistic non-entry Term parameters. Its final sweep validates
every retained parameter against the actual incoming-edge table. -/
theorem ctx_values_sound {f : ssa.SsaFunction} {marks : Contexts}
    (run : opt.bsm.ctx_values f = ok marks) :
    Tracks marks.val (SeedOrigin f) ∧
      ∃ edges, opt.rewrite.in_edges f = ok edges ∧ ClosedContexts f marks edges := by
  unfold opt.bsm.ctx_values at run
  obtain ⟨zero, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨seeded, _⟩, seeds, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  have empty : Tracks zero.val (SeedOrigin f) := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      f.val_types.len false rfl
    rw [resize] at spec
    have vals := (WP.spec_ok zero).mp spec
    intro i marked
    have member := List.mem_of_getElem? marked
    simp [vals, List.resize] at member
  have origins := seed_origins seeds empty
  obtain ⟨subset, stable⟩ := prune run
  exact ⟨fun i marked => origins i (subset i marked), ⟨edges, incoming, stable⟩⟩

/-- On the reference normal-edge fragment, closure also applies to each
predecessor described by the CFG rather than just the stored table. -/
theorem context_phi_predecessors {f : ssa.SsaFunction} {marks : Contexts} {b p : Usize}
    {row : ssa.SsaBlock} {value : ssa.ValId}
    (run : opt.bsm.ctx_values f = ok marks)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, FullPassSound.Dce.noSwitch block.term)
    (nonentry : 0 < b.val) (block : f.blocks.val[b.val]? = some row)
    (parameter : row.params.val[p.val]? = some value) (marked : IsContext marks value) :
    ∀ pred arm, FullPassSound.Dce.IncomingOrigin f.blocks.val f.blocks.val.length b.val (pred, arm) →
      ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v := by
  obtain ⟨_, edges, enumerated, closed⟩ := ctx_values_sound run
  obtain ⟨length, _, exactEdges⟩ := FullPassSound.Dce.production_incoming_edges fit supported enumerated
  have valid : b.val < edges.val.length := length.symm ▸ (List.getElem?_eq_some_iff.mp block).1
  let group := edges.val[b.val]
  have found : edges.val[b.val]? = some group := List.getElem?_eq_getElem valid
  have position : p < row.params.len := (List.getElem?_eq_some_iff.mp parameter).1
  have verified := closed b row nonentry block p position value group parameter marked found
  intro pred arm edge
  have listed := (exactEdges b.val (pred, arm)).mpr edge
  have member : (pred, arm) ∈ group.val := by
    simpa only [FullPassSound.Dce.incomingAt, found, Option.map_some, Option.getD_some] using listed
  obtain ⟨i, atEdge⟩ := List.mem_iff_getElem?.mp member
  exact verified.2 i pred arm atEdge

end BeamcProofs.Opt.Extracted.Bsm
