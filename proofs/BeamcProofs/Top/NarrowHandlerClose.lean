import BeamcProofs.Top.NarrowTryTop
import BeamcProofs.Top.LiftHopF0Entry
import BeamcProofs.Top.LiftHopF0FallthroughSite
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding

/-!
# Closing `HandlerEdgesOk` for every function in a certified run (`NarrowHandlerClose`)

Combines:
1. `split_label_starts`: every `LabelBlock` written by `FnLift.split_blocks` points to an
   `OP_LABEL lab` at `bstart[b] = some p`, with `bend[b] = some q`, `p < q`, `q ≤ fi.end`, and
   either `q = fi.end` or `m.code[q]` is `OP_LABEL`.
2. `function_emission_block_head`: when a scheduled block `b` (`ssa_of[b] = some dst ≠ NONE`,
   blank at schedule start, distinct from other scheduled blocks) starts with `OP_LABEL` at `p`
   followed by `OP_TRY_CASE` (`106`) at `p + 1 < q`, its emitted row `emitted.blocks[dst]` starts
   with `.Prim d .GetException (Vec.new ValId) none`.
3. `handlerEdgesOk_of_linked` / `handlerEdgesOk_of_run`: combines
   `NarrowTryTop.emitted_pending_of_lift_all`, `NarrowTryLabelRow.label_try_case_immediate_of_narrow`,
   `LiftHopF0FallthroughSite.term_cap_of`, `NarrowTryEdgesOk.rawTryEdgeOk_of_pending`, and
   `NarrowTryEdgesOk.handlerEdgesOk_of_raw` to prove `NarrowHandlerEdge.HandlerEdgesOk f`.
-/

namespace BeamcProofs.Top.NarrowHandlerClose

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowTryTop (emitted_pending_of_lift_all)
open BeamcProofs.Top.NarrowTryEdgesOk (rawTryEdgeOk_of_pending handlerEdgesOk_of_raw)
open BeamcProofs.Top.NarrowTryLabelRow (label_try_case_immediate_of_narrow)

/-- Every `LabelBlock` recorded by `FnLift.split_blocks` names a block starting at `OP_LABEL lab`
whose end `q` satisfies `p < q ≤ fi.end` and is either `fi.end` or another `OP_LABEL`. -/
theorem split_label_starts {self after : FnLift} {input : LiftInput}
    (empty : self.bstart.val = [] ∧ self.bend.val = [])
    (order : self.fi.start.val ≤ self.fi.end.val)
    (hcodeFits : self.fi.end.val < 2 ^ 32)
    (labelsNone : ∀ (i : Nat) (x : U32), self.label_block.val[i]? = some x →
      x = BeamcCore.Lift.ssa.program.NONE)
    (labUnsigned : ∀ (k : Nat) (ins : beam.BeamInstr),
      input.m.code.val[k]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
      ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < 2 ^ 32)
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    ∀ (lab : U32) (b : Usize), LiftHandlerAnalysis.LabelBlock after lab b →
      ∃ (p q : Usize) (labIns : beam.BeamInstr),
        after.bstart.val[b.val]? = some p ∧
        after.bend.val[b.val]? = some q ∧
        p.val < q.val ∧
        q.val ≤ self.fi.end.val ∧
        input.m.code.val[p.val]? = some labIns ∧
        labIns.opcode = beam.opcodes.OP_LABEL ∧
        labIns.args.val[0]? = some (.Unsigned (UScalar.cast .U64 lab)) ∧
        (q.val = self.fi.end.val ∨ ∃ nextIns, input.m.code.val[q.val]? = some nextIns ∧
          nextIns.opcode = beam.opcodes.OP_LABEL) := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨res, starts, ends, labels⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases res with
  | Err _ => simp at run
  | Ok u =>
    cases u
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold FnLift.split_blocks_loop at loopRun
    let Inv (st : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
      st.1.val.length = st.2.1.val.length ∧
      st.1.val.length ≤ st.2.2.2.val ∧
      st.2.2.2.val ≤ self.fi.end.val ∧
      (∀ (k : Nat) (p q : Usize), st.1.val[k]? = some p → st.2.1.val[k]? = some q →
        p.val < q.val ∧
        p.val < st.2.2.2.val ∧
        q.val ≤ self.fi.end.val ∧
        (k + 1 = st.1.val.length → q.val = self.fi.end.val) ∧
        (k + 1 < st.1.val.length → q.val ≤ st.2.2.2.val ∧
          ∃ nextIns, input.m.code.val[q.val]? = some nextIns ∧
            nextIns.opcode = beam.opcodes.OP_LABEL)) ∧
      (∀ (lab : U32) (num : U32),
        st.2.2.1.val[lab.val]? = some num →
        num ≠ BeamcCore.Lift.ssa.program.NONE →
        ∃ (p : Usize) (labIns : beam.BeamInstr),
          st.1.val[num.val]? = some p ∧
          p.val < st.2.2.2.val ∧
          input.m.code.val[p.val]? = some labIns ∧
          labIns.opcode = beam.opcodes.OP_LABEL ∧
          labIns.args.val[0]? = some (.Unsigned (UScalar.cast .U64 lab)))
    let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
        alloc.vec.Vec U32) : Prop :=
      o.1 = .Ok () →
      ∀ (lab : U32) (b : Usize),
        (∃ num : U32, o.2.2.2.val[lab.val]? = some num ∧
          num ≠ BeamcCore.Lift.ssa.program.NONE ∧ num.val = b.val) →
        ∃ (p q : Usize) (labIns : beam.BeamInstr),
          o.2.1.val[b.val]? = some p ∧
          o.2.2.1.val[b.val]? = some q ∧
          p.val < q.val ∧
          q.val ≤ self.fi.end.val ∧
          input.m.code.val[p.val]? = some labIns ∧
          labIns.opcode = beam.opcodes.OP_LABEL ∧
          labIns.args.val[0]? = some (.Unsigned (UScalar.cast .U64 lab)) ∧
          (q.val = self.fi.end.val ∨ ∃ nextIns, input.m.code.val[q.val]? = some nextIns ∧
            nextIns.opcode = beam.opcodes.OP_LABEL)
    have hgoal := BeamcProofs.Opt.Escape.loop_success _ Inv Goal
      (by
        rintro ⟨cur, ends', labels', i⟩ ⟨cur1, ends1, labels1, i1⟩
          ⟨hSame, hCurLe, hiLe, hBounds, hLab⟩ step
        dsimp only at hSame hCurLe hiLe hBounds hLab
        simp only [FnLift.split_blocks_loop.body] at step
        split at step
        · rename_i inside
          have insideVal : i.val < self.fi.end.val := by scalar_tac
          obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
          split at step
          · rename_i isLabel
            obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨lab', labRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨labInside, _, rfl⟩ := vidx_mut_ok _ _ _ _ backRun
            obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨ends'', labels''⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨starts', pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨ends''', pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
            have hcont := (ControlFlow.cont.inj (Result.ok_injective step)).symm
            rcases Prod.mk.inj hcont with ⟨h1, hcont⟩
            rcases Prod.mk.inj hcont with ⟨h2, hcont⟩
            rcases Prod.mk.inj hcont with ⟨h3, h4⟩
            rw [h1, h2, h3, h4]
            simp only [lift] at labRun numberRun
            obtain rfl := Result.ok_injective labRun
            obtain rfl := Result.ok_injective numberRun
            simp only [alloc.vec.Vec.is_empty] at emptyRun
            obtain rfl := Result.ok_injective emptyRun
            have nextIndex : i'.val = i.val + 1 := add1_ok _ _ advance
            have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
            have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
            have hbiAt : input.m.code.val[i.val]? = some bi := by
              rw [biEq]; exact List.getElem?_eq_getElem biInside
            have hbaAt : bi.args.val[0]? = some ba := by
              obtain ⟨baIn, baEq⟩ := vidx_ok _ _ _ baAt
              rw [baEq]; exact List.getElem?_eq_getElem baIn
            have hbaUnsigned : ba = .Unsigned v ∧ v.val < 2 ^ 32 := by
              obtain ⟨w, hw, hwLt⟩ := labUnsigned i.val bi hbiAt isLabel
              have hbw : ba = .Unsigned w := Option.some.inj (hbaAt.symm.trans hw)
              subst hbw
              change ok w = ok v at vRun
              have hveq : w = v := Result.ok_injective vRun
              exact ⟨congrArg beam.BeamArg.Unsigned hveq, hveq ▸ hwLt⟩
            have hpair : ends''.val.length = ends'.val.length ∧
                labels'' = labels'.set (UScalar.cast .Usize v)
                  (UScalar.cast .U32 (alloc.vec.Vec.len cur)) ∧
                (∀ k, k + 1 < ends'.val.length → ends''.val[k]? = ends'.val[k]?) ∧
                (∀ k, k + 1 = ends'.val.length → ends''.val[k]? = some i) := by
              split at pairRun
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
                refine ⟨rfl, rfl, fun k _ => rfl, fun k hk => ?_⟩
                rename_i he
                have hz : ends'.val.length = 0 := by
                  have h := congrArg (fun b => b = true) (by rfl : decide (ends'.val.length = 0) = decide (ends'.val.length = 0))
                  simp_all [alloc.vec.Vec.length]
                omega
              · obtain ⟨last, subRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
                obtain ⟨⟨_, backE⟩, idxE, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
                obtain ⟨inE, _, rfl⟩ := vidx_mut_ok _ _ _ _ idxE
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
                have hlast : last.val + 1 = ends'.val.length := by
                  have hsub := (UScalar.sub_equiv (alloc.vec.Vec.len ends') 1#usize)
                  rw [subRun] at hsub
                  have hsub' := hsub.2.1
                  change ends'.val.length = last.val + 1 at hsub'; omega
                refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set], rfl, ?_, ?_⟩
                · intro k hk
                  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
                · intro k hk
                  have hkl : k = last.val := by omega
                  rw [alloc.vec.Vec.set_val_eq, hkl, List.getElem?_set_self inE]
            have hnewLen : starts'.val.length = cur.val.length + 1 := by
              rw [startsEq, List.length_append, List.length_singleton]
            have hcurFits : cur.val.length < 2 ^ 32 := by omega
            dsimp only [Inv]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hnewLen, endsEq, List.length_append, List.length_singleton, hpair.1, hSame]
            · rw [hnewLen]; omega
            · omega
            · intro k p q hp hq
              rw [startsEq] at hp; rw [endsEq] at hq
              by_cases hlast : k = cur.val.length
              · subst hlast
                rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hp
                rw [List.getElem?_append_right (by omega), show cur.val.length - ends''.val.length = 0 by omega,
                  List.getElem?_cons_zero] at hq
                obtain rfl := Option.some.inj hp
                obtain rfl := Option.some.inj hq
                exact ⟨by omega, by omega, le_refl _, fun _ => rfl, fun h => by omega⟩
              · have hkLt : k < cur.val.length := by
                  have := (List.getElem?_eq_some_iff.mp hp).1
                  rw [List.length_append, List.length_singleton] at this; omega
                rw [List.getElem?_append_left hkLt] at hp
                rw [List.getElem?_append_left (by omega)] at hq
                by_cases hprev : k + 1 = cur.val.length
                · have := hpair.2.2.2 k (by omega)
                  rw [this] at hq; obtain rfl := Option.some.inj hq
                  have hqOld := List.getElem?_eq_getElem (l := ends'.val) (i := k) (by omega)
                  have hb := hBounds k p (ends'.val[k]'(by omega)) hp hqOld
                  exact ⟨hb.2.1, by omega, by omega, fun h => by omega,
                    fun _ => ⟨by omega, bi, hbiAt, isLabel⟩⟩
                · have := hpair.2.2.1 k (by omega)
                  rw [this] at hq
                  have hb := hBounds k p q hp hq
                  have hrest := hb.2.2.2.2 (by omega)
                  exact ⟨hb.1, by omega, hb.2.2.1, fun h => by omega, fun _ => ⟨by omega, hrest.2⟩⟩
            · intro lab0 num0 hnum hne
              rw [hpair.2.1, alloc.vec.Vec.set_val_eq] at hnum
              by_cases hlv : lab0.val = (UScalar.cast .Usize v).val
              · rw [hlv, List.getElem?_set_self labInside] at hnum
                obtain rfl := Option.some.inj hnum
                have hnumVal : (UScalar.cast .U32 (alloc.vec.Vec.len cur)).val = cur.val.length := by
                  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcurFits
                refine ⟨i, bi, ?_, by omega, hbiAt, isLabel, ?_⟩
                · rw [startsEq, hnumVal, List.getElem?_append_right (le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero]
                · rw [hbaAt, hbaUnsigned.1]
                  congr 2; apply UScalar.eq_of_val_eq
                  have hvLt32 : v.val < 2 ^ 32 := hbaUnsigned.2
                  have hvCast : (UScalar.cast .Usize v).val = v.val :=
                    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize v (by scalar_tac)
                  rw [← hlv] at hvCast
                  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 lab0 (by scalar_tac), hvCast]
              · rw [List.getElem?_set_ne (Ne.symm hlv)] at hnum
                obtain ⟨p, labIns, hp, hplt, hlabAt, hlabOp, hlabArg⟩ := hLab lab0 num0 hnum hne
                have hlt : num0.val < cur.val.length := (List.getElem?_eq_some_iff.mp hp).1
                refine ⟨p, labIns, ?_, by omega, hlabAt, hlabOp, hlabArg⟩
                rw [startsEq, List.getElem?_append_left hlt, hp]
          · rename_i notLabel
            obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
            simp only [alloc.vec.Vec.is_empty] at emptyRun
            obtain rfl := Result.ok_injective emptyRun
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
              have hcont := (ControlFlow.cont.inj (Result.ok_injective step)).symm
              rcases Prod.mk.inj hcont with ⟨h1, hcont⟩
              rcases Prod.mk.inj hcont with ⟨h2, hcont⟩
              rcases Prod.mk.inj hcont with ⟨h3, h4⟩
              rw [h1, h2, h3, h4]
              have nextIndex : i'.val = i.val + 1 := add1_ok _ _ advance
              dsimp only [Inv]
              refine ⟨hSame, by omega, by omega, ?_, ?_⟩
              · intro k p q hp hq
                have hb := hBounds k p q hp hq
                exact ⟨hb.1, by omega, hb.2.2.1, hb.2.2.2.1,
                  fun hlt => let ⟨hqL, hr⟩ := hb.2.2.2.2 hlt; ⟨by omega, hr⟩⟩
              · intro lab0 num0 hnum hne
                obtain ⟨p, labIns, hp, hplt, hlabAt, hlabOp, hlabArg⟩ := hLab lab0 num0 hnum hne
                exact ⟨p, labIns, hp, by omega, hlabAt, hlabOp, hlabArg⟩
        · cases Result.ok_injective step)
      (by
        rintro ⟨cur, ends', labels', i⟩ out ⟨hSame, hCurLe, hiLe, hBounds, hLab⟩ step
        simp only [FnLift.split_blocks_loop.body] at step
        split at step
        · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
              intro h; cases h
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
        · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
          intro _ lab b ⟨num, hnum, hne, hval⟩
          obtain ⟨p, labIns, hp, hplt, hlabAt, hlabOp, hlabArg⟩ := hLab lab num hnum hne
          rw [hval] at hp
          have hlt : b.val < ends'.val.length := by
            rw [← hSame]; exact (List.getElem?_eq_some_iff.mp hp).1
          let q := ends'.val[b.val]'hlt
          have hq : ends'.val[b.val]? = some q := List.getElem?_eq_getElem hlt
          have hb := hBounds b.val p q hp hq
          have hiEq : i.val = self.fi.end.val := by scalar_tac
          refine ⟨p, q, labIns, hp, hq, hb.1, hb.2.2.1, hlabAt, hlabOp, hlabArg, ?_⟩
          by_cases hlast : b.val + 1 = cur.val.length
          · exact Or.inl (hb.2.2.2.1 hlast)
          · have hbLt : b.val < cur.val.length := (List.getElem?_eq_some_iff.mp hp).1
            exact Or.inr (hb.2.2.2.2 (Nat.lt_of_le_of_ne hbLt hlast)).2)
      (self.bstart, self.bend, self.label_block, self.fi.start)
      (core.result.Result.Ok (), starts, ends, labels)
      ⟨by rw [empty.1, empty.2], by rw [empty.1]; simp, order,
       (by intro k p q hp; rw [empty.1] at hp; cases hp),
       (by intro lab num hnum hne; exact absurd (labelsNone lab.val num hnum) hne)⟩
      loopRun
    intro lab b hlb
    obtain ⟨num, hnum, hne, hval⟩ := hlb
    exact hgoal rfl lab b ⟨num, hnum, hne, hval.symm⟩

/-- Helper: the cursor index after `BlockStarts` is `bstart[b] + 1`. -/
private theorem block_start_index {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) {p : Usize}
    (hp : state.bstart.val[block.val]? = some p) :
    start.2.val = p.val + 1 := by
  obtain ⟨_, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨label, hlabel, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨index, hadd, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective setup)
  obtain ⟨inside, hlabEq⟩ := vidx_ok _ _ _ hlabel
  have hpEq : label = p :=
    Option.some.inj ((by rw [hlabEq]; exact List.getElem?_eq_getElem inside :
      state.bstart.val[block.val]? = some label).symm.trans hp)
  subst hpEq
  exact add1_ok _ _ hadd

/-- `BlockStarts` preserves `bend`. -/
private theorem block_start_bend {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    start.1.bend = state.bend :=
  congrArg (fun t => t.2.1) (LiftBoundsFields.block_start_bounds started)

/-- `function_emission_frame` also preserves `bend`. -/
private theorem function_emission_bend {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.bend = start.1.bend :=
  congrArg (fun t => t.2.1) (LiftBoundsFields.function_bounds steps)

/-- Across `FunctionEmissionSteps input (start, 0) (st, limit)`, a row `dst = ssa_of[b]` with
`limit.val ≤ b.val` is never written. -/
private theorem freeze_before {input : LiftInput} {start st : FnLift} {limit b : Usize}
    {dst : ssa.BlockId}
    (path : LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (st, limit))
    (dist : BeamcProofs.Top.NarrowTryFinal.DistinctSsaOf start)
    (hCurNone : start.cur = none)
    (hDst : start.ssa_of.val[b.val]? = some dst)
    (hNe : dst ≠ BeamcCore.Lift.ssa.program.NONE)
    (hInside : dst.val < start.blocks.val.length)
    (hFits : st.blocks.val.length < 2 ^ 32)
    (hLt : limit.val ≤ b.val) :
    st.cur ≠ some dst ∧ st.blocks.val[dst.val]? = start.blocks.val[dst.val]? := by
  have aux : ∀ (cur : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) cur →
      cur.1.blocks.val.length < 2 ^ 32 →
      cur.2.val ≤ b.val →
      cur.1.cur ≠ some dst ∧ cur.1.blocks.val[dst.val]? = start.blocks.val[dst.val]? := by
    intro cur path'
    induction path' with
    | refl => exact fun _ _ => ⟨by rw [hCurNone]; simp, rfl⟩
    | skip _ _ advance ih =>
      exact fun hF hL => by dsimp only at hF hL; exact ih hF (by dsimp only; rw [advance] at hL; omega)
    | @emit s1 s2 idx0 nextIdx prev numbered run advance ih =>
      intro hF hL
      have hgrowE := (LiftEmissionGrowth.function_steps_grow prev).2.2
      have hframeP := LiftEmissionEffects.function_emission_frame prev
      obtain ⟨blockIn, blockOut, setup, walked, lastRun⟩ := LiftLiteral.block_start_emission run
      have hgrowB := (LiftEmissionGrowth.emission_steps_grow walked).trans
        (LiftEmissionGrowth.block_finish_grows lastRun)
      obtain ⟨num0, hnum0, hcur0, hblocks0⟩ := LiftClosedRows.block_start_cursor setup
      have hblLe : s1.blocks.val.length ≤ s2.blocks.val.length := by
        have := hgrowB.rows.length_le; rwa [hblocks0] at this
      have hfits1 : s1.blocks.val.length < 2 ^ 32 := Nat.lt_of_le_of_lt hblLe hF
      have hLtIdx : idx0.val < b.val := by rw [advance] at hL; omega
      obtain ⟨_, kept1⟩ := ih hfits1 (Nat.le_of_lt hLtIdx)
      obtain ⟨id0, hid0, hne0⟩ := numbered
      have sameId : id0 = num0 := Option.some.inj (hid0.symm.trans hnum0)
      subst sameId
      rw [hframeP.numbers] at hid0
      have hneDst : id0 ≠ dst := fun heq =>
        dist idx0.val b.val id0 dst (Nat.ne_of_lt hLtIdx) hid0 hDst hne0 hNe heq
      have hstillIn : dst.val < blockIn.1.blocks.val.length := by
        rw [hblocks0]; exact Nat.lt_of_lt_of_le hInside hgrowE.length_le
      rcases hgrowB.frozen with full | frozen
      · exact absurd full (Nat.not_le.mpr hF)
      · obtain ⟨moved, rowEq⟩ := frozen dst hstillIn (by rw [hcur0]; intro e; exact hneDst (Option.some.inj e))
        exact ⟨moved, rowEq.trans (by rw [hblocks0, kept1])⟩
  exact aux (st, limit) path hFits hLt

/-- When a scheduled block `b` starts with `OP_LABEL` at `p` followed by `OP_TRY_CASE` (`106`) at
`p + 1 < q`, and its row `start.blocks[dst]` is blank at schedule start, its emitted row
`emitted.blocks[dst]` begins with `.Prim d .GetException (Vec.new ValId) none`. -/
theorem function_emission_block_head {input : LiftInput} {start emitted : FnLift} {stop : Usize}
    (walk : LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, stop))
    (dist : BeamcProofs.Top.NarrowTryFinal.DistinctSsaOf start)
    (finFits : emitted.blocks.val.length < 2 ^ 32)
    {b : Usize} {dst : ssa.BlockId} {p q : Usize} {tc : beam.BeamInstr}
    (hBIn : b.val < stop.val)
    (hStartAt : start.bstart.val[b.val]? = some p)
    (hEndAt : start.bend.val[b.val]? = some q)
    (hLt : p.val + 1 < q.val)
    (hTcAt : input.m.code.val[p.val + 1]? = some tc)
    (hTcOp : tc.opcode = beam.opcodes.OP_TRY_CASE)
    (hDst : start.ssa_of.val[b.val]? = some dst)
    (hNe : dst ≠ BeamcCore.Lift.ssa.program.NONE)
    (hBlank : ∃ blk, start.blocks.val[dst.val]? = some blk ∧ blk.instrs.val = [])
    (hCurNone : start.cur = none) :
    ∃ (land : ssa.SsaBlock) (d : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr),
      emitted.blocks.val[dst.val]? = some land ∧
      land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest := by
  have head_preserved : ∀ {s t : FnLift} {d : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
      {row : ssa.SsaBlock},
      LiftEmissionGrowth.Grows s t →
      s.blocks.val[dst.val]? = some row →
      row.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest →
      ∃ row' rest', t.blocks.val[dst.val]? = some row' ∧
        row'.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest' := by
    intro s t d rest row hg hrow hinstrs
    obtain ⟨row', hrow', _, hpre⟩ := hg.rows.1 dst.val row hrow
    rw [hinstrs] at hpre
    obtain ⟨rest', heq⟩ := List.cons_prefix_iff.mp hpre
    exact ⟨row', rest', hrow', heq.1⟩
  -- Induction on the left-snoc `FunctionEmissionSteps input (start, 0) cur`.
  have aux : ∀ (cur : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) cur →
      b.val < cur.2.val →
      cur.1.blocks.val.length < 2 ^ 32 →
      ∃ land d rest, cur.1.blocks.val[dst.val]? = some land ∧
        land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest := by
    intro cur steps
    induction steps with
    | refl => intro h; exact absurd h (by change ¬ b.val < 0; omega)
    | @skip st idx nextIdx path skipped advance ih =>
      intro hhi hfits
      have hne : idx.val ≠ b.val := by
        intro heq
        have hssP := (LiftEmissionEffects.function_emission_frame path).numbers
        have : start.ssa_of.val[b.val]? = some BeamcCore.Lift.ssa.program.NONE := by
          rw [← hssP, ← heq]; exact skipped
        rw [hDst] at this; exact hNe (Option.some.inj this)
      exact ih (by
        have hne' : b.val ≠ idx.val := Ne.symm hne
        rw [advance] at hhi; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hhi) hne') hfits
    | @emit st1 st2 idx0 nextIdx path numbered run advance ih =>
      intro hhi hfits
      have hframeP := LiftEmissionEffects.function_emission_frame path
      have hgrowP := LiftEmissionGrowth.function_steps_grow path
      obtain ⟨blockIn, blockOut, setup, walked, lastRun⟩ := LiftLiteral.block_start_emission run
      have hgrowB := LiftEmissionGrowth.emission_steps_grow walked
      have hgrowF := LiftEmissionGrowth.block_finish_grows lastRun
      have hgrowE : LiftEmissionGrowth.Grows blockIn.1 st2 := hgrowB.trans hgrowF
      obtain ⟨num0, hnum0, hcur0, hblocks0⟩ := LiftClosedRows.block_start_cursor setup
      have hidxLe : st1.blocks.val.length ≤ st2.blocks.val.length := by
        have := hgrowE.rows.length_le; rwa [hblocks0] at this
      by_cases heq : idx0 = b
      · subst heq
        obtain ⟨row0, hrow0, hrow0Empty⟩ := hBlank
        have dstLt : dst.val < start.blocks.val.length := (List.getElem?_eq_some_iff.mp hrow0).1
        have hfits1 : st1.blocks.val.length < 2 ^ 32 := Nat.lt_of_le_of_lt hidxLe hfits
        have freezePath := freeze_before path dist hCurNone hDst hNe dstLt hfits1 (le_refl _)
        rw [hframeP.numbers, hDst] at hnum0
        obtain rfl := Option.some.inj hnum0
        have hbiIdx : blockIn.2.val = p.val + 1 :=
          block_start_index setup (by rw [hframeP.starts]; exact hStartAt)
        have hrowIn : blockIn.1.blocks.val[dst.val]? = some row0 := by
          rw [hblocks0, freezePath.2, hrow0]
        rcases walked.first with hEq | ⟨nextC, skip, _, instrRun, _, tail⟩
        · exfalso
          rw [hEq] at lastRun
          have hEndIn : blockIn.1.bend.val[idx0.val]? = some q := by
            rw [block_start_bend setup, function_emission_bend path, hEndAt]
          simp only [FnLift.lift_block_loop2.body, hcur0] at lastRun
          obtain ⟨q', hq'Run, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
          obtain ⟨qIn, hq'Eq⟩ := vidx_ok _ _ _ hq'Run
          have hqEq : q' = q :=
            Option.some.inj ((by rw [hq'Eq]; exact List.getElem?_eq_getElem qIn :
              blockIn.1.bend.val[idx0.val]? = some q').symm.trans hEndIn)
          subst hqEq
          split at lastRun
          · rename_i hltQ
            simp only [core.option.Option.is_some] at lastRun
            obtain ⟨⟨r, afterI⟩, instrRun, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
            cases r with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at lastRun
              obtain ⟨cf, hcf, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
              have hcfEq : cf = .Break (.Err e) := (Result.ok_injective hcf).symm
              subst hcfEq
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at lastRun
              obtain ⟨r1, hr1, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
              obtain ⟨v1, _, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
              have hrEq : r1 = .Err v1 := (Result.ok_injective hr1).symm
              subst hrEq
              have := (ControlFlow.done.inj (Result.ok_injective lastRun)).symm
              cases congrArg Prod.fst this
            | Ok skip =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at lastRun
              obtain ⟨cf, hcf, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
              have hcfEq : cf = .Continue skip := (Result.ok_injective hcf).symm
              subst hcfEq
              obtain ⟨_, _, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
              obtain ⟨_, _, lastRun⟩ := (bind_eq_ok _ _ _).mp lastRun
              cases Result.ok_injective lastRun
          · rename_i hge
            exact absurd (by rw [hbiIdx]; exact hLt : blockIn.2.val < q'.val) hge
        · have hTcOp106 : tc.opcode = 106#u16 := by
            rw [hTcOp]; with_unfolding_all rfl
          obtain ⟨mid, dsts, hmid, _, hmidInstrs⟩ :=
            LiftExcEdge.try_case_row (by rw [hbiIdx]; exact hTcAt) hTcOp106 instrRun hcur0 hrowIn
          have htailG : LiftEmissionGrowth.Grows nextC.1 st2 :=
            (LiftEmissionGrowth.emission_steps_grow tail).trans hgrowF
          obtain ⟨land, rest', hland, hlandInstrs⟩ :=
            head_preserved htailG hmid (by rw [hrow0Empty] at hmidInstrs; exact hmidInstrs)
          exact ⟨land, dsts, rest', hland, hlandInstrs⟩
      · have hne : idx0.val ≠ b.val := fun h => heq (UScalar.eq_of_val_eq h)
        have hltB : b.val < idx0.val := by rw [advance] at hhi; omega
        have hfits1 : st1.blocks.val.length < 2 ^ 32 := Nat.lt_of_le_of_lt hidxLe hfits
        obtain ⟨land, d, rest, hland, hlandInstrs⟩ := ih hltB hfits1
        have ⟨land', rest', hland', hlandInstrs'⟩ :=
          head_preserved hgrowE (by rwa [hblocks0]) hlandInstrs
        exact ⟨land', d, rest', hland', hlandInstrs'⟩
  exact aux (emitted, stop) walk hBIn finFits

/-- **`HandlerEdgesOk` for a `LinkedLift` of a decoded, narrow-certified module.** -/
theorem handlerEdgesOk_of_linked
    {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core]
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    (decoded : ∀ m ∈ prog.modules.val, ∃ bytes d, beam.decode_module bytes = ok (.Ok d) ∧
      m.code = d.code ∧ m.label_count = d.label_count)
    {src : LiftMixed.ProgSource} (srcProg : LiftMixed.ProgOf.prog core = some src)
    (srcBeam : src.beam = prog)
    {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (code : ∀ ins ∈ lifted.input.m.code.val, LiftAdmit.Certified ins)
    (readyHstEmpty : lifted.ready.hstack.val = [])
    (hStartBstart : lifted.start.bstart = lifted.ready.bstart)
    (hStartBend : lifted.start.bend = lifted.ready.bend)
    (hStartLabel : lifted.start.label_block = lifted.ready.label_block)
    (hOrder : lifted.ready.fi.start.val ≤ lifted.ready.fi.end.val)
    (hcodeFits : lifted.ready.fi.end.val < 2 ^ 32)
    (hLabelsNZ : ∀ lab, LiftHandlerOrigin.Pushed lifted.input.m lab false → lab ≠ 0#u32)
    (hEndNotTryCase : ∀ tc, lifted.input.m.code.val[lifted.ready.fi.end.val]? = some tc →
      tc.opcode ≠ beam.opcodes.OP_TRY_CASE) :
    NarrowHandlerEdge.HandlerEdgesOk f := by
  obtain ⟨info, prep⟩ := lifted.prepared
  obtain ⟨labels, split, labelsRun, splitRun, blocksEmpty, ssaEmpty, bstartEq, bendEq, lbEq, fiEq, _⟩ :=
    LiftF0Split.prepared_frame prep
  have labelsNone : ∀ (i : Nat) (x : U32),
      (LiftFunction.initialState lifted.input info labels).label_block.val[i]? = some x →
      x = BeamcCore.Lift.ssa.program.NONE := by
    intro i x hx
    obtain ⟨labels', hrun', hspec⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec Aeneas.Std.core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize lifted.input.m.label_count) BeamcCore.Lift.ssa.program.NONE rfl)
    have hres : labels = labels' := Result.ok_injective (labelsRun.symm.trans hrun')
    change labels.val[i]? = some x at hx
    rw [hres, hspec] at hx
    simp [List.resize, alloc.vec.Vec.new] at hx
    exact List.eq_of_mem_replicate (List.mem_of_getElem? hx)
  have mMem : lifted.input.m ∈ prog.modules.val := by
    obtain ⟨plan, info', -, -, hm', -, -⟩ := lifted.origin src srcProg
    rw [← srcBeam]; exact List.mem_of_getElem? hm'
  have finFits : lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := lifted.rows
    have hnone : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
      rw [BeamcProofs.Ssa.none_val]; simp [U32.max, U32.numBits]
    omega
  have startFits : lifted.start.blocks.val.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (LiftEmissionGrowth.function_steps_grow lifted.schedule).2.2.length_le finFits
  have hcurNone : lifted.start.cur = none := lifted.startFresh.1
  have hframeAll := LiftEmissionEffects.function_emission_frame lifted.schedule
  have heffs : BeamcProofs.Top.NarrowTryAll.EffsPushed lifted.input.m lifted.ready := by
    have hp := LiftHandlerOrigin.LinkedLift.pushOk lifted lifted.startEffects.symm
    exact fun idx e p read hpush => hp idx e read p hpush
  have hrec : LiftHandlerOrigin.RecOk (LiftHandlerOrigin.PushedRow lifted.input.m) lifted.ready := by
    intro k st hk
    have := LiftHandlerOrigin.LinkedLift.entries_pushed lifted k st
    exact this (by
      unfold LiftHandlerAnalysis.Recorded at hk ⊢
      have hent : lifted.start.entry_state = lifted.ready.entry_state :=
        congrArg (fun t => t.2.2.2.2.2.1) lifted.startTables
      rw [hent]; exact hk)
  have hpending := emitted_pending_of_lift_all blocksEmpty
    (fun b id hid => by rw [ssaEmpty] at hid; cases hid)
    readyHstEmpty code heffs hrec finFits lifted.liftAll
  have hstartDist : BeamcProofs.Top.NarrowTryFinal.DistinctSsaOf lifted.start := by
    intro b1 b2 id1 id2 hb h1 h2 hn1 _
    have hnums := lifted.startNumbers startFits
    have hb1 : b1 < lifted.start.ssa_of.val.length := (List.getElem?_eq_some_iff.mp h1).1
    have hb2 : b2 < lifted.start.ssa_of.val.length := (List.getElem?_eq_some_iff.mp h2).1
    intro eq
    exact hb (hnums.2 b1 hb1 b2 hb2 (by rw [h1, h2, eq]) (by rw [h1]; exact fun h => hn1 (Option.some.inj h)))
  have hraw : BeamcProofs.Top.NarrowHandlerEdgesOk.RawTryEdgeOk lifted.emitted.blocks := by
    refine rawTryEdgeOk_of_pending hpending ?_ ?_
    · intro lab b dst hp hlb hdst hne
      have hEmLb : lifted.emitted.label_block = lifted.start.label_block :=
        congrArg (fun t => t.2.2.1) (LiftBoundsFields.function_bounds lifted.schedule)
      have hlbSplit : LiftHandlerAnalysis.LabelBlock split lab b := by
        obtain ⟨num, hnum, hneN, hvalN⟩ := hlb
        rw [hEmLb, hStartLabel, lbEq] at hnum
        exact ⟨num, hnum, hneN, hvalN⟩
      have hlabUnsigned : ∀ (k : Nat) (ins : beam.BeamInstr),
          lifted.input.m.code.val[k]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
          ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < 2 ^ 32 := by
        intro k ins hAt hOp
        obtain ⟨bytes, d, hdec, hcode, hlcEq⟩ := decoded _ mMem
        obtain ⟨dv, hlabelsOk, _⟩ := Frontend.decode_module_operands hdec
        obtain ⟨w, hw, hwLt⟩ := (Frontend.check_labels_defs hlabelsOk).1 k ins (by rw [← hcode]; exact hAt) hOp
        have hlc := lifted.input.m.label_count.hBounds
        simp at hlc
        exact ⟨w, hw, Nat.lt_trans (by rwa [hlcEq]) hlc⟩
      obtain ⟨p, q, labIns, hpAt, hqAt, hpq, hqLe, hlabAt, hlabOp, hlabArg, hqShape⟩ :=
        split_label_starts ⟨rfl, rfl⟩ (by rw [← fiEq]; exact hOrder)
          (by rw [← fiEq]; exact hcodeFits) labelsNone hlabUnsigned splitRun lab b hlbSplit
      obtain ⟨tc, htcAt, htcOp⟩ :=
        label_try_case_immediate_of_narrow narrow mMem (decoded _ mMem) (hLabelsNZ lab hp) hp hlabAt hlabOp hlabArg
      have hlt1 : p.val + 1 < q.val := by
        by_contra hnot
        have hpeq : q.val = p.val + 1 := by omega
        rcases hqShape with hqEnd | ⟨ni, hniAt, hniOp⟩
        · have hEndIdx : p.val + 1 = lifted.ready.fi.end.val := by
            rw [fiEq]
            have : (LiftFunction.initialState lifted.input info labels).fi = info := rfl
            rw [this] at hqEnd
            omega
          rw [hEndIdx] at htcAt
          exact absurd htcOp (hEndNotTryCase tc htcAt)
        · rw [hpeq, htcAt] at hniAt
          obtain rfl := Option.some.inj hniAt
          rw [htcOp] at hniOp
          revert hniOp; with_unfolding_all decide
      have hDstStart : lifted.start.ssa_of.val[b.val]? = some dst := by
        rw [← hframeAll.numbers]; exact hdst
      have hBlank : ∃ blk, lifted.start.blocks.val[dst.val]? = some blk ∧ blk.instrs.val = [] := by
        have hlo : 1 ≤ dst.val := by
          have hall := List.all_eq_true.mp lifted.startFresh.2.1 dst (List.mem_of_getElem? hDstStart)
          simp [hne] at hall; exact hall
        have hnums := lifted.startNumbers startFits
        have hhi : dst.val < lifted.start.blocks.val.length :=
          hnums.1 dst (List.mem_of_getElem? hDstStart) hne
        have hdrop := List.all_eq_true.mp lifted.startFresh.2.2 (lifted.start.blocks.val[dst.val]'hhi)
          (by
            have : lifted.start.blocks.val[dst.val]'hhi ∈ lifted.start.blocks.val.drop 1 := by
              rw [List.mem_iff_getElem]
              exact ⟨dst.val - 1, by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩
            exact this)
        exact ⟨lifted.start.blocks.val[dst.val]'hhi, List.getElem?_eq_getElem hhi,
          List.isEmpty_iff.mp hdrop⟩
      have hBIn : b.val < lifted.stop.val := by
        have : b.val < lifted.ready.bstart.val.length := by
          rw [bstartEq]; exact (List.getElem?_eq_some_iff.mp hpAt).1
        rw [lifted.stopAll]; exact this
      have hStartAt : lifted.start.bstart.val[b.val]? = some p := by
        rw [hStartBstart, bstartEq]; exact hpAt
      have hEndAt : lifted.start.bend.val[b.val]? = some q := by
        rw [hStartBend, bendEq]; exact hqAt
      exact function_emission_block_head lifted.schedule hstartDist finFits hBIn hStartAt hEndAt hlt1
        htcAt htcOp hDstStart hne hBlank hcurNone
    · intro k blk atK hreach
      exact LiftMixed.term_cap_of atK hreach
  exact handlerEdgesOk_of_raw lifted.rows lifted.compaction hraw

end BeamcProofs.Top.NarrowHandlerClose
