import BeamcProofs.Opt.FullPassSound.Fold.Replay
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution
import BeamcProofs.Opt.FullPassSound.Licm.BlockIntervals
import BeamcProofs.Opt.Extracted.ForwardArmAlias

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand slot)
open Gvn (ReferenceFunctionCode ReferenceRun ReachableReferenceRun ReferenceTransfer
  CfgSuccessor BlockSuccessor production_cfg_arrays production_block_successors
  instructionCount vector_index_fits)
open Licm (BlockDominates production_block_dominates_paths)
open Extracted.ForwardAlias (ArmTo unique_arm_predecessor)
open Extracted.MergeBlocksPreds (pred_counts_hits blockTargets armTargets sideExit)

/-- If `prune_term` produces a `Branch` terminator (via `pruned.getD oldTerm`),
then `prune_term` returned `none` and `oldTerm` was already that exact `Branch`. -/
theorem prune_term_branch_unchanged {staged : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {oldTerm : ssa.SsaTerm} {pruned : Option ssa.SsaTerm}
    {cond : ssa.ValId} {tb eb : ssa.BlockId} {ta ea : alloc.vec.Vec ssa.ValId}
    (run : opt.fold.prune_term staged defs vals oldTerm = ok pruned)
    (eq : pruned.getD oldTerm = .Branch cond tb ta eb ea) :
    pruned = none ∧ oldTerm = .Branch cond tb ta eb ea := by
  cases oldTerm with
  | Branch c tb' ta' eb' ea' =>
    cases prune_branch run with
    | unchanged =>
      simp only [Option.getD_none] at eq
      exact ⟨rfl, eq⟩
    | zero _ _ _ _ =>
      simp only [Option.getD_some] at eq
      cases eq
    | one selected _ _ _ _ =>
      cases selected <;> simp only [Option.getD_some, ite_true, Bool.false_eq_true, ite_false] at eq <;>
        cases eq
  | Jump target args =>
    have hnone : pruned = none := by
      simp only [opt.fold.prune_term, opt.ir.term_arms] at run
      rw [BeamcProofs.Ssa.bind_eq_ok] at run
      obtain ⟨arms, push, run⟩ := run
      have contents := BeamcProofs.Ssa.push_ok _ _ _ push
      have size : arms.len = 1#usize := by
        apply UScalar.eq_of_val_eq
        change arms.val.length = 1
        rw [contents]; rfl
      simp only [size, ite_eq_left (show (1#usize : Usize) < 2#usize by decide)] at run
      exact (Result.ok_injective run).symm
    subst hnone
    simp only [Option.getD_none] at eq
    cases eq
  | Switch _ _ _ _ _ =>
    simp only [opt.fold.prune_term] at run
    cases pruned with
    | none => simp only [Option.getD_none] at eq; cases eq
    | some repl =>
      simp only [Option.getD_some] at eq
      rw [BeamcProofs.Ssa.bind_eq_ok] at run
      obtain ⟨arms, _, run⟩ := run
      split at run
      · cases Result.ok_injective run
      · rw [BeamcProofs.Ssa.bind_eq_ok] at run
        obtain ⟨⟨feas1, keep⟩, _, run⟩ := run
        change (if keep = arms.len then _ else _) = _ at run
        split at run
        · cases Result.ok_injective run
        · split at run
          · cases Option.some.inj (Result.ok_injective run); cases eq
          · split at run
            · rw [BeamcProofs.Ssa.bind_eq_ok] at run
              obtain ⟨_, _, run⟩ := run
              rw [BeamcProofs.Ssa.bind_eq_ok] at run
              obtain ⟨⟨arm, target⟩, _, run⟩ := run
              change Std.bind _ _ = _ at run
              rw [BeamcProofs.Ssa.bind_eq_ok] at run
              obtain ⟨_, _, run⟩ := run
              cases Option.some.inj (Result.ok_injective run); cases eq
            · rw [BeamcProofs.Ssa.bind_eq_ok] at run
              obtain ⟨_, _, run⟩ := run
              rw [BeamcProofs.Ssa.bind_eq_ok] at run
              obtain ⟨_, _, run⟩ := run
              cases Option.some.inj (Result.ok_injective run); cases eq
  | _ =>
    simp only [opt.fold.prune_term, opt.ir.term_arms, bind_ok] at run
    have hnone : pruned = none := by
      have hlen : (alloc.vec.Vec.new (U32 × ssa.BlockId)).len < 2#usize := by decide
      simp only [ite_eq_left hlen] at run
      exact (Result.ok_injective run).symm
    subst hnone
    simp only [Option.getD_none] at eq
    cases eq

/-- A PC lies inside block `row` of `f` (at either an instruction or the terminator). -/
def PcInRow (f : ssa.SsaFunction) (base pc row : Nat) : Prop :=
  ∃ blk, f.blocks.val[row]? = some blk ∧
    blockPc f base row ≤ pc ∧ pc ≤ blockPc f base row + blk.instrs.val.length

theorem pc_in_row_of_coord {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    (code : ReferenceFunctionCode program f base) (inside : code.cfg.contains pc) :
    ∃ row, PcInRow f base pc row := by
  obtain ⟨_, _, coord⟩ := code.instruction_location inside
  cases coord with
  | instruction row col blk _ _ atRow atIns pcEq _ =>
    have hlt := (List.getElem?_eq_some_iff.mp atIns).1
    exact ⟨row, blk, atRow, by omega, by omega⟩
  | terminator row blk _ atRow pcEq _ =>
    exact ⟨row, blk, atRow, by omega, by omega⟩

theorem pc_in_row_unique {f : ssa.SsaFunction} {base pc r1 r2 : Nat}
    (h1 : PcInRow f base pc r1) (h2 : PcInRow f base pc r2) : r1 = r2 := by
  obtain ⟨b1, at1, lo1, hi1⟩ := h1
  obtain ⟨b2, at2, lo2, hi2⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1Lt := (List.getElem?_eq_some_iff.mp at1).1
    have h2Lt := (List.getElem?_eq_some_iff.mp at2).1
    have hgap := Extracted.MergeBlocksEntry.blockPc_gap f base hlt (Nat.le_of_lt h2Lt) h1Lt
    have hb1 : f.blocks.val[r1]'h1Lt = b1 := Option.some.inj ((List.getElem?_eq_getElem h1Lt).symm.trans at1)
    rw [hb1] at hgap
    omega
  · have h1Lt := (List.getElem?_eq_some_iff.mp at1).1
    have h2Lt := (List.getElem?_eq_some_iff.mp at2).1
    have hgap := Extracted.MergeBlocksEntry.blockPc_gap f base hgt (Nat.le_of_lt h1Lt) h2Lt
    have hb2 : f.blocks.val[r2]'h2Lt = b2 := Option.some.inj ((List.getElem?_eq_getElem h2Lt).symm.trans at2)
    rw [hb2] at hgap
    omega

theorem block_pc_inj {f : ssa.SsaFunction} {base r1 r2 : Nat}
    (in1 : r1 < f.blocks.val.length) (in2 : r2 < f.blocks.val.length)
    (eq : blockPc f base r1 = blockPc f base r2) : r1 = r2 := by
  have h1 : PcInRow f base (blockPc f base r1) r1 :=
    ⟨f.blocks.val[r1]'in1, List.getElem?_eq_getElem in1, le_refl _, Nat.le_add_right _ _⟩
  have h2 : PcInRow f base (blockPc f base r1) r2 :=
    ⟨f.blocks.val[r2]'in2, List.getElem?_eq_getElem in2, by omega, by omega⟩
  exact pc_in_row_unique h1 h2

private theorem entry_pc_in_row0 {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) :
    PcInRow f base base 0 := by
  have h0 : f.blocks.val[0]? = some code.entry := by
    rw [← List.head?_eq_getElem?]
    exact code.entryRead
  exact ⟨code.entry, h0, by simp [blockPc], by simp [blockPc]⟩

/-- A suffix of a `ReachableReferenceRun` that never lands on `excludedPc`. -/
inductive PcAvoidingSuffix {World : Type} (cfg : FunctionCfg) (runtime : Runtime World)
    (program : Program) (process : Process World) (args : List FullVal)
    (callers : List Continuation) (excludedPc : Nat) : State World → State World → Prop where
  | refl {s : State World} : PcAvoidingSuffix cfg runtime program process args callers excludedPc s s
  | tail {s1 s2 s3 : State World} {writes : List Nat} :
      PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2 →
      ReachableReferenceRun cfg runtime program process args callers s2 →
      ProgramReachable runtime program s2 →
      ReferenceTransfer runtime program s2 s3 writes →
      cfg.edge s2.frame.point.pc s3.frame.point.pc writes →
      s3.frame.point.pc ≠ excludedPc →
      PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s3

/-- Either `run` has a last transition landing on `targetPc` (followed by a suffix
avoiding `targetPc`), or `run` never lands on `targetPc`. -/
private theorem last_entry_or_avoids {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReachableReferenceRun cfg runtime program process args callers state)
    (targetPc : Nat) :
    (∃ before entered writes,
      ReachableReferenceRun cfg runtime program process args callers before ∧
      ProgramReachable runtime program before ∧
      ReferenceTransfer runtime program before entered writes ∧
      cfg.edge before.frame.point.pc entered.frame.point.pc writes ∧
      entered.frame.point.pc = targetPc ∧
      PcAvoidingSuffix cfg runtime program process args callers targetPc entered state) ∨
    PcAvoidingSuffix cfg runtime program process args callers targetPc
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers } state := by
  classical
  induction run with
  | entry => exact .inr .refl
  | @take before after writes prev reach transfer _ edge ih =>
    by_cases atTarget : after.frame.point.pc = targetPc
    · exact .inl ⟨before, after, writes, prev, reach, transfer, edge, atTarget, .refl⟩
    · rcases ih with ⟨b0, e0, w0, r0, pr0, tr0, ed0, at0, suf0⟩ | avoid0
      · exact .inl ⟨b0, e0, w0, r0, pr0, tr0, ed0, at0,
          suf0.tail prev reach transfer edge atTarget⟩
      · exact .inr (avoid0.tail prev reach transfer edge atTarget)

/-- Either `run` never lands on `targetPc`, or it has a FIRST transition landing
on `targetPc` whose prefix from entry avoids `targetPc`. -/
private theorem first_entry_or_avoids {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReachableReferenceRun cfg runtime program process args callers state)
    (targetPc : Nat) :
    (∃ before entered writes,
      ReachableReferenceRun cfg runtime program process args callers before ∧
      ProgramReachable runtime program before ∧
      ReferenceTransfer runtime program before entered writes ∧
      cfg.edge before.frame.point.pc entered.frame.point.pc writes ∧
      entered.frame.point.pc = targetPc ∧
      PcAvoidingSuffix cfg runtime program process args callers targetPc
        { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers } before) ∨
    PcAvoidingSuffix cfg runtime program process args callers targetPc
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers } state := by
  classical
  induction run with
  | entry => exact .inr .refl
  | @take before after writes prev reach transfer _ edge ih =>
    rcases ih with ⟨b0, e0, w0, r0, pr0, tr0, ed0, at0, pre0⟩ | avoid0
    · exact .inl ⟨b0, e0, w0, r0, pr0, tr0, ed0, at0, pre0⟩
    · by_cases atTarget : after.frame.point.pc = targetPc
      · exact .inl ⟨before, after, writes, prev, reach, transfer, edge, atTarget, avoid0⟩
      · exact .inr (avoid0.tail prev reach transfer edge atTarget)

/-- A `PcAvoidingSuffix` yields a PC path avoiding `excludedPc` in `cfg`. -/
private theorem pc_avoiding_to_pc_path {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {excludedPc : Nat}
    {s1 s2 : State World}
    (suf : PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2) :
    Relation.ReflTransGen
      (fun a b => (∃ writes, cfg.edge a b writes) ∧ b ≠ excludedPc)
      s1.frame.point.pc s2.frame.point.pc := by
  induction suf with
  | refl => exact .refl
  | tail _ _ _ _ edge hne ih => exact ih.tail ⟨⟨_, edge⟩, hne⟩

/-- Any intermediate PC on a `PcAvoidingSuffix` can be split into prefix and suffix. -/
private theorem pc_avoiding_visit_split {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {excludedPc : Nat}
    {s1 s2 : State World}
    (suf : PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2)
    (targetPc : Nat) :
    (∃ mid, mid.frame.point.pc = targetPc ∧
      PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 mid ∧
      PcAvoidingSuffix cfg runtime program process args callers excludedPc mid s2) ∨
    (s1.frame.point.pc ≠ targetPc ∧
      Relation.ReflTransGen
        (fun a b => (∃ writes, cfg.edge a b writes) ∧ b ≠ targetPc)
        s1.frame.point.pc s2.frame.point.pc) := by
  classical
  induction suf with
  | refl =>
    by_cases h : s1.frame.point.pc = targetPc
    · exact .inl ⟨s1, h, .refl, .refl⟩
    · exact .inr ⟨h, .refl⟩
  | @tail s2 s3 writes prev r2 pr2 tr2 edge hne ih =>
    rcases ih with ⟨mid, atMid, pre, post⟩ | ⟨ne1, avoids⟩
    · exact .inl ⟨mid, atMid, pre, post.tail r2 pr2 tr2 edge hne⟩
    · by_cases h : s3.frame.point.pc = targetPc
      · exact .inl ⟨s3, h, prev.tail r2 pr2 tr2 edge hne, .refl⟩
      · exact .inr ⟨ne1, avoids.tail ⟨⟨writes, edge⟩, h⟩⟩

/-- Project a `PcAvoidingSuffix` (avoiding `blockPc f base karm`) to a
`BlockSuccessor` path in `g` avoiding `karmU32`. -/
private theorem pc_avoiding_to_block_path {World : Type} {program : Program}
    {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {g : opt.cfg.Cfg} {karm : Nat} {karmU32 : U32}
    (karmVal : karmU32.val = karm) (karmBound : karm < f.blocks.val.length)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (stepInMid : ∀ {sBefore sAfter : State World} {writes : List Nat} {r1 r2 : Nat},
      ReachableReferenceRun code.cfg runtime program process args callers sBefore →
      ProgramReachable runtime program sBefore →
      ReferenceTransfer runtime program sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      PcInRow f base sBefore.frame.point.pc r1 →
      PcInRow f base sAfter.frame.point.pc r2 →
      r1 = r2 ∨
        (sAfter.frame.point.pc = blockPc f base r2 ∧
          ∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2))
    {s1 s2 : State World} {r1 r2 : Nat} {u1 u2 : U32}
    (in1 : PcInRow f base s1.frame.point.pc r1) (u1Val : u1.val = r1)
    (in2 : PcInRow f base s2.frame.point.pc r2) (u2Val : u2.val = r2)
    (suf : PcAvoidingSuffix code.cfg runtime program process args callers (blockPc f base karm) s1 s2) :
    Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32)
      u1 u2 := by
  induction suf generalizing r2 u2 with
  | refl =>
    have heq : r1 = r2 := pc_in_row_unique in1 in2
    have hu : u1 = u2 := UScalar.eq_of_val_eq (by omega)
    subst hu
    exact .refl
  | @tail sm sn writes prev rM prM trM edge hne ih =>
    have inM := pc_in_row_of_coord code (rM.run.functionRun.inFunction code.closed)
    obtain ⟨rMid, atMid⟩ := inM
    have rMidBound : rMid < f.blocks.val.length := by
      obtain ⟨_, h, _, _⟩ := atMid
      exact (List.getElem?_eq_some_iff.mp h).1
    let uMid : U32 := UScalar.ofNatCore rMid (by simpa only [UScalarTy.U32_numBits_eq] using rMidBound.trans rowsFit)
    have uMidVal : uMid.val = rMid := UScalar.ofNatCore_val_eq ..
    have pathPre := ih atMid uMidVal
    rcases stepInMid rM prM trM edge atMid in2 with rfl | ⟨atEntry, v1, v2, hv1, hv2, hsucc⟩
    · have hu : uMid = u2 := UScalar.eq_of_val_eq (by omega)
      rwa [← hu]
    · have hv1Eq : v1 = uMid := UScalar.eq_of_val_eq (by omega)
      have hv2Eq : v2 = u2 := UScalar.eq_of_val_eq (by omega)
      subst v1; subst v2
      have u2Ne : u2 ≠ karmU32 := by
        intro eq
        apply hne
        have hr2 : r2 = karm := by
          have := congrArg UScalar.val eq
          omega
        rw [atEntry, hr2]
      exact pathPre.tail ⟨hsucc, u2Ne⟩

/-- On a `PcAvoidingSuffix`, if no step writes `targetSlot`, then `targetSlot` is unchanged. -/
private theorem pc_avoiding_preserves_slot {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {excludedPc targetSlot : Nat}
    {s1 s2 : State World}
    (suf : PcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2)
    (noWrite : ∀ {sa sb : State World} {writes : List Nat},
      ReachableReferenceRun cfg runtime program process args callers sa →
      ProgramReachable runtime program sa →
      ReferenceTransfer runtime program sa sb writes →
      cfg.edge sa.frame.point.pc sb.frame.point.pc writes →
      sb.frame.point.pc ≠ excludedPc →
      PcAvoidingSuffix cfg runtime program process args callers excludedPc sb s2 →
      targetSlot ∉ writes) :
    s2.frame.regs targetSlot = s1.frame.regs targetSlot := by
  induction suf with
  | refl => rfl
  | @tail sa sb writes prev rA prA trA edge hne ih =>
    have hstep := trA.registers.registers.unchanged targetSlot (noWrite rA prA trA edge hne .refl)
    have hprev := ih fun rX prX trX edX neX post =>
      noWrite rX prX trX edX neX (post.tail rA prA trA edge hne)
    exact hstep.trans hprev

/-- When `fold_dom_branches` folds a `Branch` at `row` using a dominating
single-predecessor arm `(cond, kp, karm, truth)` in `run.mid`, the condition
`cond` necessarily evaluates to `some (.bool truth)` in `state.frame.regs`. -/
theorem dom_branch_condition_holds {World : Type}
    {input output : ssa.SsaProgram} {fi : Usize}
    {initial final : opt.facts.Facts} {useExec : Bool}
    {run : FoldExecution input output fi initial final useExec}
    {source target : Program}
    (lowered : LinkedFold run source target) (runtime : Runtime World)
    {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {old : ssa.SsaBlock} {g : opt.cfg.Cfg} {preds : alloc.vec.Vec U32}
    {cond : ssa.ValId} {kp karm : Usize} {truth : Bool}
    (verified : ssa.verify.verify_code lowered.edit.original = ok 0#u8)
    (codeFit : instructionCount lowered.edit.original.blocks.val < 2 ^ 32)
    (rowsStrictFit : lowered.edit.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ sg, ssa.verify.build_segments lowered.edit.original = ok sg → sg.slist.val.length < 2 ^ 32)
    (walk : ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state)
    (rowAt : lowered.edit.original.blocks.val[row.val]? = some old)
    (pcAt : state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length)
    (builtG : opt.cfg.build run.mid = ok g)
    (countedPreds : opt.rewrite.pred_counts run.mid = ok preds)
    (known : DomBranchKnown run.mid preds (cond, kp, karm, truth))
    (domOk : opt.cfg.Cfg.dominates g karm row = ok true)
    (stepInMid : ∀ {sBefore sAfter : State World} {writes : List Nat} {r1 r2 : Nat},
      ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      lowered.code.original.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      PcInRow lowered.edit.original lowered.edit.referenceBase sBefore.frame.point.pc r1 →
      PcInRow lowered.edit.original lowered.edit.referenceBase sAfter.frame.point.pc r2 →
      (r1 = r2 ∧ sAfter.frame.point.pc = sBefore.frame.point.pc + 1) ∨
        (sAfter.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase r2 ∧
          (∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2) ∧
          (∃ mBlk, run.mid.blocks.val[r1]? = some mBlk ∧ r2 ∈ blockTargets mBlk ∧
            (∀ col ins, sBefore.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase r1 + col →
              mBlk.instrs.val[col]? = some ins → (sideExit ins).map (·.val) = some r2)))) :
    (operand lowered.code.original.entry.params.val cond).read state.frame.regs =
      some (.bool truth) := by
  let f := lowered.edit.original
  let base := lowered.edit.referenceBase
  let code := lowered.code.original
  obtain ⟨pBlk, pThen, pElse, pTargs, pEargs, kpAtMid, pTermMid, pTargetsNe, karmValEq, karmNe0, karmLtMid, predsKarm⟩ := known
  -- Relate `run.mid.blocks.val.length = f.blocks.val.length`
  have midLen : run.mid.blocks.val.length = f.blocks.val.length := by
    obtain ⟨midFn, arena, midShape⟩ := run.rows.function_frame run.sourceAt
    have midAt : run.swept.val[fi.val]? = some midFn := by
      rw [arena]
      exact vector_get_set (List.getElem?_eq_some_iff.mp run.sourceAt).1
    have midEq : run.mid = midFn := Option.some.inj (run.midAt.symm.trans midAt)
    rw [midEq, midShape.width]; dsimp only [f]; rw [lowered.original]
  have karmLtF : karm.val < f.blocks.val.length := midLen ▸ karmLtMid
  have rowLtF : row.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have kpLtMid : kp.val < run.mid.blocks.val.length := (List.getElem?_eq_some_iff.mp kpAtMid).1
  have kpLtF : kp.val < f.blocks.val.length := midLen ▸ kpLtMid
  have succsLen : g.succs.val.length = run.mid.blocks.val.length :=
    (production_block_successors (production_cfg_arrays builtG).1).1
  have gNonempty : 0 < g.succs.val.length := by omega
  have gFits : g.succs.val.length ≤ opt.cfg.NONE.val := by
    have hnone : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
    have hstrict : f.blocks.val.length < 2 ^ 32 := rowsStrictFit
    omega
  -- Construct U32 indices for `karm` and `row`
  let karmU32 : U32 := UScalar.ofNatCore karm.val (by simpa only [UScalarTy.U32_numBits_eq] using karmLtF.trans rowsStrictFit)
  let rowU32 : U32 := UScalar.ofNatCore row.val (by simpa only [UScalarTy.U32_numBits_eq] using rowLtF.trans rowsStrictFit)
  have karmU32Val : karmU32.val = karm.val := UScalar.ofNatCore_val_eq ..
  have rowU32Val : rowU32.val = row.val := UScalar.ofNatCore_val_eq ..
  have castKarm : UScalar.cast .Usize karmU32 = karm := by
    apply UScalar.eq_of_val_eq
    rw [BeamcProofs.Ssa.cast_usize, karmU32Val]
  have castRow : UScalar.cast .Usize rowU32 = row := by
    apply UScalar.eq_of_val_eq
    rw [BeamcProofs.Ssa.cast_usize, rowU32Val]
  rw [← castKarm, ← castRow] at domOk
  have hDom : BlockDominates g karmU32 rowU32 :=
    production_block_dominates_paths builtG gNonempty gFits domOk
  have karmU32Ne0 : karmU32 ≠ 0#u32 := by
    intro eq
    apply karmNe0
    have := congrArg UScalar.val eq
    simpa [karmU32Val] using this
  have noAvoidPath : ¬ Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) 0#u32 rowU32 := by
    rcases hDom with h0 | hno
    · exact absurd h0 karmU32Ne0
    · exact hno
  -- Helper: stepInMid projected to just BlockSuccessor
  have stepBlock : ∀ {sBefore sAfter : State World} {writes : List Nat} {r1 r2 : Nat},
      ReachableReferenceRun code.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      PcInRow f base sBefore.frame.point.pc r1 →
      PcInRow f base sAfter.frame.point.pc r2 →
      r1 = r2 ∨
        (sAfter.frame.point.pc = blockPc f base r2 ∧
          ∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2) := by
    intro sBefore sAfter writes r1 r2 h1 h2 h3 h4 h5 h6
    rcases stepInMid h1 h2 h3 h4 h5 h6 with ⟨eq, _⟩ | ⟨hpc, hsucc, _⟩
    · exact .inl eq
    · exact .inr ⟨hpc, hsucc⟩
  -- Helper: `kp`'s original block also has `.Branch cond pThen pTargs pElse pEargs`
  have kpOrigTerm : ∃ origKpBlk, f.blocks.val[kp.val]? = some origKpBlk ∧
      origKpBlk.term = .Branch cond pThen pTargs pElse pEargs ∧
      pBlk.instrs.val.length = origKpBlk.instrs.val.length := by
    have kpOrigAt : f.blocks.val[kp.val]? = some (f.blocks.val[kp.val]'kpLtF) :=
      List.getElem?_eq_getElem kpLtF
    have kpRunAt : run.original.blocks.val[kp.val]? = some (f.blocks.val[kp.val]'kpLtF) := by
      simpa [f, lowered.original] using kpOrigAt
    obtain ⟨mBlk, atMidArena, foldedKp⟩ := run.rows.row_at run.sourceAt kpRunAt
    have insideKp : kp.val < run.original.blocks.len.val := by
      simpa [f, lowered.original] using kpLtF
    rw [ite_eq_left insideKp] at foldedKp
    unfold arenaRow at atMidArena
    rw [run.midAt] at atMidArena
    have sameMid : mBlk = pBlk := Option.some.inj (atMidArena.symm.trans kpAtMid)
    subst sameMid
    cases foldedKp with
    | inactive _ _ =>
      simp only [ssa.SsaBlock.term] at pTermMid
      cases pTermMid
    | @active staged values instructions pruned _ _ _ prunes keeps _ _ =>
      obtain ⟨_, origEq⟩ := prune_term_branch_unchanged prunes pTermMid
      exact ⟨f.blocks.val[kp.val]'kpLtF, kpOrigAt, origEq, keeps⟩
  obtain ⟨origKpBlk, kpAtF, origKpTerm, kpInstrsLen⟩ := kpOrigTerm
  -- Helper: any transition in `walk` landing on `blockPc f base karm.val` MUST come from `kp`'s terminator!
  have armToKarm : karm.val ∈ armTargets pBlk.term := by
    rw [pTermMid]
    cases truth
    · have harm : ArmTo (.Branch cond pThen pTargs pElse pEargs) pElse.val pEargs := .no
      simpa [karmValEq] using harm.member
    · have harm : ArmTo (.Branch cond pThen pTargs pElse pEargs) pThen.val pTargs := .yes
      simpa [karmValEq] using harm.member
  have predsKarmBound : karm.val < preds.val.length := (List.getElem?_eq_some_iff.mp predsKarm).1
  have predsKarmOne : (preds.val[karm.val]'predsKarmBound).val = 1 := by
    have h := (List.getElem?_eq_some_iff.mp predsKarm).2
    simpa [h]
  have entryFromKp : ∀ {sBefore sAfter : State World} {writes : List Nat},
      ReachableReferenceRun code.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      sAfter.frame.point.pc = blockPc f base karm.val →
      sBefore.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length := by
    intro sBefore sAfter writes rB prB trB edgeB atKarm
    have inB := pc_in_row_of_coord code (rB.run.functionRun.inFunction code.closed)
    obtain ⟨r1, atR1⟩ := inB
    have inKarm : PcInRow f base sAfter.frame.point.pc karm.val :=
      ⟨f.blocks.val[karm.val]'karmLtF, List.getElem?_eq_getElem karmLtF, by omega, by omega⟩
    rcases stepInMid rB prB trB edgeB atR1 inKarm with ⟨r1Eq, hsucc⟩ | ⟨_, _, mBlk, mAt, memTargets, exitAt⟩
    · subst r1Eq
      obtain ⟨_, _, loK, _⟩ := atR1
      dsimp only [f, base] at loK atKarm hsucc
      omega
    · obtain ⟨r1EqKp, mBlkEq, noExit⟩ :=
        unique_arm_predecessor countedPreds predsKarmBound predsKarmOne kpAtMid armToKarm r1 mBlk mAt memTargets
      subst r1EqKp
      subst mBlk
      obtain ⟨blk1, at1, lo1, hi1⟩ := atR1
      have sameBlk1 : blk1 = origKpBlk := Option.some.inj (at1.symm.trans kpAtF)
      subst blk1
      by_cases atTerm : sBefore.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length
      · exact atTerm
      · exfalso
        let col := sBefore.frame.point.pc - blockPc f base kp.val
        have colLt : col < pBlk.instrs.val.length := by
          dsimp only [col, f, base] at *
          omega
        have insAt : pBlk.instrs.val[col]? = some (pBlk.instrs.val[col]'colLt) :=
          List.getElem?_eq_getElem colLt
        have hpc : sBefore.frame.point.pc = blockPc f base kp.val + col := by
          dsimp only [col, f, base] at *
          omega
        have hexit := exitAt col _ hpc insAt
        simp only [List.all_eq_true, decide_eq_true_eq] at noExit
        exact noExit _ (List.getElem_mem colLt) hexit
  -- Step 1: `walk` MUST land on `karmPc = blockPc f base karm.val`
  let karmPc := blockPc f base karm.val
  have rowIn : PcInRow f base state.frame.point.pc row.val :=
    ⟨old, rowAt, by dsimp only [f, base]; omega, by dsimp only [f, base]; omega⟩
  have entryIn : PcInRow f base
      ({ State.initial ⟨code.cfg.modAtom, code.cfg.entry⟩ initialProcess args with stack := state.stack }).frame.point.pc 0 :=
    entry_pc_in_row0 code
  rcases last_entry_or_avoids walk karmPc with
    ⟨sPred, sArm, wArm, rPred, prPred, trArm, edgeArm, atArmPc, sufAfterArm⟩ | avoidAll
  swap
  · exfalso
    exact noAvoidPath (pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl rowIn rowU32Val avoidAll)
  -- Step 2: `sPred` is at `kp`'s terminator, and `sPred -> sArm` took the `truth` arm of `.Branch cond ...`!
  have sPredAtTerm : sPred.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length :=
    entryFromKp rPred prPred trArm edgeArm atArmPc
  have condAtPred : (operand code.entry.params.val cond).read sPred.frame.regs = some (.bool truth) := by
    obtain ⟨actualTerm, termAtPc, loweredTerm⟩ := code.terminator_at kpAtF
    rw [origKpTerm] at loweredTerm
    obtain ⟨yesEdge, noEdge, yesCode, noCode, termShape⟩ := lower_reference_branch loweredTerm
    -- Extract the target PCs of `yesEdge` and `noEdge`
    have yesInfo : pThen.val < f.blocks.val.length ∧ yesEdge.target = blockPc f base pThen.val := by
      simp only [CoreToFullSsa.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at yesCode
      obtain ⟨_, hblk, yesCode⟩ := yesCode
      split at yesCode
      · simp only [Option.pure_def, Option.some.injEq] at yesCode
        subst yesCode
        exact ⟨(List.getElem?_eq_some_iff.mp hblk).1, rfl⟩
      · cases yesCode
    have noInfo : pElse.val < f.blocks.val.length ∧ noEdge.target = blockPc f base pElse.val := by
      simp only [CoreToFullSsa.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at noCode
      obtain ⟨_, hblk, noCode⟩ := noCode
      split at noCode
      · simp only [Option.pure_def, Option.some.injEq] at noCode
        subst noCode
        exact ⟨(List.getElem?_eq_some_iff.mp hblk).1, rfl⟩
      · cases noCode
    obtain ⟨pThenLt, yesTarget⟩ := yesInfo
    obtain ⟨pElseLt, noTarget⟩ := noInfo
    have targetsDiff : yesEdge.target ≠ noEdge.target := by
      rw [yesTarget, noTarget]
      intro eq
      apply pTargetsNe
      exact UScalar.eq_of_val_eq (block_pc_inj pThenLt pElseLt eq)
    -- `trArm` executed `actualTerm = .condBr (operand entry cond) yesEdge noEdge`
    rw [termShape] at termAtPc
    obtain ⟨_, _, hlocal⟩ := trArm.localStepAt
      (by rw [rPred.run.functionRun.inModule, sPredAtTerm]; exact termAtPc) rfl
    have hfull := (scopedStep_next.mp hlocal).1
    unfold step at hfull
    rw [rPred.run.functionRun.inModule, sPredAtTerm] at hfull
    change (match (source.blocks f.mod_atom.val)[blockPc f base kp.val + origKpBlk.instrs.val.length]? with
      | none => TracedStep.stuck
      | some block => exec runtime source sPred block) = _ at hfull
    rw [termAtPc] at hfull
    simp only [exec, execTerm] at hfull
    cases hread : (operand code.entry.params.val cond).read sPred.frame.regs with
    | none => simp [hread] at hfull
    | some v =>
      cases v with
      | bool b =>
        simp only [hread] at hfull
        have edgeTarget : ∀ {tr : Trace} (e : Edge), execEdge runtime sPred e = .next tr sArm → sArm.frame.point.pc = e.target := by
          intro tr e he
          simp only [execEdge] at he
          generalize (List.mapM (m := Option) _ e.arguments : Option (List (Nat × FullVal))) = got at he
          cases got with
          | none => cases he
          | some _ =>
            simp only [FullMachine.jump] at he
            split at he <;> (injection he with _ landed; subst landed; rfl)
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hfull
          have hpc : sArm.frame.point.pc = noEdge.target := edgeTarget noEdge hfull
          rw [atArmPc, noTarget] at hpc
          have hEq : karm.val = pElse.val := block_pc_inj karmLtF pElseLt hpc
          cases truth
          · rfl
          · exfalso
            simp only [ite_true] at karmValEq
            apply pTargetsNe
            exact UScalar.eq_of_val_eq (karmValEq.symm.trans hEq)
        · simp only [ite_true] at hfull
          have hpc : sArm.frame.point.pc = yesEdge.target := edgeTarget yesEdge hfull
          rw [atArmPc, yesTarget] at hpc
          have hEq : karm.val = pThen.val := block_pc_inj karmLtF pThenLt hpc
          cases truth
          · exfalso
            simp only [Bool.false_eq_true, ite_false] at karmValEq
            apply pTargetsNe
            exact UScalar.eq_of_val_eq (hEq.symm.trans karmValEq)
          · rfl
      | _ => simp [hread] at hfull
  -- Step 3: `cond` has a unique `ReferenceWriteSite` dominating `kp`'s terminator,
  -- and on the FIRST entry into `karmPc`, `writer` is visited BEFORE `karmPc`!
  have condScope : Gvn.ReferenceValueInScope code cond (blockPc f base kp.val + origKpBlk.instrs.val.length) := by
    obtain ⟨actualTerm, _, loweredTerm⟩ := code.terminator_at kpAtF
    obtain ⟨yesEdge, noEdge, _, _, termShape⟩ := lower_reference_branch (origKpTerm ▸ loweredTerm)
    apply code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
      codeFit edgesFit kpAtF loweredTerm
    rw [termShape]
    exact List.mem_cons_self
  obtain ⟨writer, writerSite, writerDom⟩ := condScope
  -- Take the FIRST entry into `karmPc` along `walk`:
  rcases first_entry_or_avoids walk karmPc with
    ⟨sPred0, sArm0, wArm0, rPred0, prPred0, trArm0, edgeArm0, atArmPc0, preAvoid0⟩ | avoidAll0
  swap
  · exfalso
    exact noAvoidPath (pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl rowIn rowU32Val avoidAll0)
  have sPred0AtTerm : sPred0.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length :=
    entryFromKp rPred0 prPred0 trArm0 edgeArm0 atArmPc0
  -- `writer` MUST lie on `preAvoid0` (so `writer ≠ karmPc`, and `writer`'s row is reachable from `0` avoiding `karm`!)
  have writerOnPre : ∃ midW, midW.frame.point.pc = writer ∧
      PcAvoidingSuffix code.cfg runtime source initialProcess args state.stack karmPc
        { State.initial ⟨code.cfg.modAtom, code.cfg.entry⟩ initialProcess args with stack := state.stack } midW := by
    rcases pc_avoiding_visit_split preAvoid0 writer with ⟨midW, atW, preW, _⟩ | ⟨neBase, avoidsW⟩
    · exact ⟨midW, atW, preW⟩
    · exfalso
      rcases writerDom with rfl | noAvoidW
      · exact neBase rfl
      · rw [sPred0AtTerm] at avoidsW
        exact noAvoidW avoidsW
  obtain ⟨midW, midWAt, preToW⟩ := writerOnPre
  have writerNeKarm : writer ≠ karmPc := by
    cases preToW with
    | refl =>
      -- `writer = base = blockPc f base 0 ≠ blockPc f base karm.val`
      have h0 : (0 : Nat) < f.blocks.val.length := by omega
      intro eq
      exact karmNe0 (block_pc_inj h0 karmLtF (midWAt.trans eq)).symm
    | tail _ _ _ _ _ hne =>
      exact midWAt ▸ hne
  -- Row of `writer` is reachable from `0` avoiding `karmU32`
  have midWInRow : ∃ wRow, PcInRow f base writer wRow := by
    cases preToW with
    | refl => exact ⟨0, midWAt ▸ entry_pc_in_row0 code⟩
    | tail _ rPrev _ _ edgePrev _ =>
      have inPrev := rPrev.run.functionRun.inFunction code.closed
      exact midWAt ▸ pc_in_row_of_coord code (code.closed.successor inPrev edgePrev)
  obtain ⟨wRow, wInRow⟩ := midWInRow
  have wRowBound : wRow < f.blocks.val.length := by
    obtain ⟨_, h, _, _⟩ := wInRow
    exact (List.getElem?_eq_some_iff.mp h).1
  let wU32 : U32 := UScalar.ofNatCore wRow (by simpa only [UScalarTy.U32_numBits_eq] using wRowBound.trans rowsStrictFit)
  have wU32Val : wU32.val = wRow := UScalar.ofNatCore_val_eq ..
  have pathToW : Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) 0#u32 wU32 :=
    pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl (midWAt ▸ wInRow) wU32Val preToW
  -- Step 4: Neither `sPred -> sArm` nor any step in `sufAfterArm` writes `slot cond`!
  have armNoWrite : slot code.entry.params.val cond ∉ wArm := by
    intro hmem
    have atW := code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
      codeFit writerSite (rPred.run.functionRun.inFunction code.closed) edgeArm hmem
    exact writerNeKarm (atW.symm.trans atArmPc)
  have regAtArm : sArm.frame.regs (slot code.entry.params.val cond) =
      sPred.frame.regs (slot code.entry.params.val cond) :=
    trArm.registers.registers.unchanged _ armNoWrite
  have regAtState : state.frame.regs (slot code.entry.params.val cond) =
      sArm.frame.regs (slot code.entry.params.val cond) := by
    refine pc_avoiding_preserves_slot sufAfterArm ?_
    intro sa sb wStep rA prA trA edgeA neKarm postSuf hmem
    have atW := code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
      codeFit writerSite (rA.run.functionRun.inFunction code.closed) edgeA hmem
    have pathFromW : Relation.ReflTransGen
        (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) wU32 rowU32 :=
      pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
        (atW ▸ wInRow) wU32Val rowIn rowU32Val postSuf
    exact noAvoidPath (pathToW.trans pathFromW)
  -- Conclude `(operand entry cond).read state.frame.regs = some (.bool truth)`!
  have sameRead : (operand code.entry.params.val cond).read state.frame.regs =
      (operand code.entry.params.val cond).read sPred.frame.regs := by
    simp only [operand, Operand.read, regAtState, regAtArm]
  exact sameRead.trans condAtPred

end BeamcProofs.Opt.FullPassSound.Fold
