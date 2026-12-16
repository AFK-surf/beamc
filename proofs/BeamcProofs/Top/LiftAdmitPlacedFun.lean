import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftB0Funs
import BeamcProofs.Top.LiftHopF0Decodes

/-! **The `placed` field for `make_fun3` (171).** A placed `make_fun3` is `LiftB0Funs.make_fun3_site`:
its source image is the closure of the FunT entry's own index (the canonical closure names keep FunT
indices), or a missing closure, which never runs; its linked `MakeFun` row is the input
`PlacedInputs.makeFuns` (`MAKE-FUN-LINK`), and its operand immediates `PlacedInputs.immediates`
(`READ-IMM-LINK`). A closure creation never stops. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

/-- `make_fun3` lowers to one `makeFun` of the FunT entry's own index. -/
theorem lowered_make_fun_parts {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 171)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ (i : U64) (dst : beam.BeamArg) (items : alloc.vec.Vec beam.BeamArg) (f : beam.FunEntry)
      (srcs : List FullBeam.Src) (d : Nat),
      ins.args.val = [.Unsigned i, dst, .List items] ∧ ctx.module.funs.val[i.val]? = some f ∧
      items.val.length = f.num_free.val ∧ items.val.mapM ctx.src = some srcs ∧
      Frontend.register dst = some d ∧
      is = [.exec (.makeFun (.local ctx.modAtom f.index.val (f.arity.val - f.num_free.val))) srcs [d]] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize hargs : ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref
  · rename_i index dst captured
    cases hf : ctx.module.funs.val[index.val]? with
    | none => simp [hf] at ref
    | some f =>
      by_cases len : captured.length = f.num_free.val
      · cases hs : captured.val.mapM ctx.src with
        | none => simp [hf, len, hs] at ref
        | some srcs =>
          cases hr : Frontend.register dst with
          | none => simp [hf, len, hs, hr] at ref
          | some d =>
            simp [hf, len, hs, hr] at ref
            exact ⟨index, dst, captured, f, srcs, d, by first | exact hargs | rfl, hf, len, hs, hr, ref.symm⟩
      · simp [hf, len] at ref
  · simp at ref

/-- A name list whose pairs are diagonal looks a key up to itself. -/
theorem lookup_diag {l : List (Nat × Nat)} (diag : ∀ p ∈ l, p.2 = p.1) {k v : Nat}
    (found : l.lookup k = some v) : v = k := by
  induction l with
  | nil => simp at found
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at found
    split at found
    · rename_i same
      have ab := diag (a, b) List.mem_cons_self
      obtain rfl := Option.some.inj found
      simp only at ab
      simp only [beq_iff_eq] at same
      omega
    · exact ih (fun p mem => diag p (List.mem_cons_of_mem _ mem)) found

theorem closureNames_diag (m : beamc_core.beam.BeamModule) (mc : ssa.program.ModCtx) :
    ∀ p ∈ LiftIndirect.closureNames m mc, p.2 = p.1 := by
  intro p mem
  unfold LiftIndirect.closureNames at mem
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp mem
  cases hr' : mc.label_func.val[r.label.val]? with
  | none => simp [hr'] at hr
  | some id' =>
    by_cases hn' : id' = BeamcCore.Lift.ssa.program.NONE
    · simp [hr', hn'] at hr
    · simp [hr', hn'] at hr
      rw [← hr]

/-- An item of an operand list inside the layout is in range for `read`. -/
theorem argInRange_of_itemBelow {state : BeamcCore.Lift.ssa.lift.FnLift} {arg : beam.BeamArg}
    (below : RegisterItemBelow state.lay arg) : LiftReadPrefix.ArgInRange state arg := by
  cases arg <;> first | exact below | trivial

set_option maxHeartbeats 1600000 in
/-- **`make_fun3` (171)**: the closure creation site; it never stops. -/
theorem placed_makeFun : PlacedOk LiftAdmit.specMakeFun := by
  placed_start LiftAdmit.mem_makeFun
  obtain ⟨i, dst, items, f, srcs, d, argsEq, fAt, lenEq, srcsEq, dstEq, rfl⟩ := lowered_make_fun_parts op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain ⟨i', r, l, argsEq', _⟩ := shape
  rw [argsEq] at argsEq'
  simp only [List.cons.injEq, beam.BeamArg.Unsigned.injEq, beam.BeamArg.List.injEq, and_true] at argsEq'
  obtain ⟨rfl, rfl, rfl⟩ := argsEq'
  have hreg : r.val < 1024 ∧ d = r.val := by
    simp only [Frontend.register] at dstEq
    split at dstEq
    · exact ⟨by assumption, (Option.some.inj dstEq).symm⟩
    · exact absurd dstEq (by simp)
  obtain ⟨dstSmall, dEq⟩ := hreg
  subst dEq
  -- the source image: the closure of the entry's own index, or a missing closure
  have namesAt := placement_module_names setting allowed site
  have imageCases : instruction = .reference (.exec (.makeFun (.local site.context.modAtom f.index.val
      (f.arity.val - f.num_free.val))) srcs [r.val]) ∨ instruction = .missingClosure := by
    rw [image]
    simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive]
    cases hl : (real.names site.context.modAtom).lookup f.index.val with
    | none => right; simp [hl, LiftIndirect.foldInstruction]
    | some id =>
      left
      have idEq : id = f.index.val := by
        rw [namesAt] at hl
        exact lookup_diag (closureNames_diag _ _) hl
      subst idEq
      simp [hl, LiftIndirect.foldInstruction]
  rcases imageCases with isMake | isMissing
  swap
  · -- a missing closure never runs
    subst isMissing
    exact (notStuck (LiftGuard.source_fetch_missingClosure runtime folded s fetched)).elim
  subst isMake
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · have opcode16 : ins.opcode = 171#u16 := UScalar.eq_of_val_eq (by simpa using op)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have listBelow : RegisterBelow site.state.lay (.List items) := regs _ (by simp [argsEq])
    have dstBelow : RegisterBelow site.state.lay (.XReg r) := regs _ (by simp [argsEq])
    have immediates := pi.immediates runtime core real lifted folded s t setting tailBif site
    have linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
      ⟨immediates.1, immediates.2, site.lifted.pushed⟩
    have sameModule := site.sameModule
    refine ⟨none, .placed site ?_⟩
    exact LiftB0Funs.make_fun3_site (dst := .x r) site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) agree moves found op
      argsEq srcsEq fetched
      (fun a member => argInRange_of_itemBelow (listBelow a member)) linked dstBelow dstSmall
      (fun _ h => by cases h) stopAt within offset
      (fun fe callee d' vs feList calleeRun vsLen => by
        have castEq : (UScalar.cast .Usize i).val = i.val := by
          have bound := (List.getElem?_eq_some_iff.mp fAt).1
          have big : site.context.module.funs.val.length ≤ Usize.max := site.context.module.funs.property
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have := Usize.max_def; scalar_tac)
        rw [castEq, ← sameModule, fAt] at feList
        obtain rfl := Option.some.inj feList
        exact pi.makeFuns runtime core real lifted folded s.frame t.frame setting allowed tailBif site ins i (.XReg r) items
          f callee d' vs found op argsEq (by rw [castEq, ← sameModule]; exact fAt) calleeRun vsLen)
  · -- a closure creation continues or is stuck
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]

end BeamcProofs.Top.LiftF0Sites
