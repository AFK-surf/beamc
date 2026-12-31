import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates
import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory
import BeamcProofs.Opt.FullPassSound.Licm.BlockIntervals
import BeamcProofs.Opt.Extracted.ForwardArmAlias
import BeamcProofs.Opt.Extracted.MergeBlocksEntry

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand slot)
open Licm (BlockDominates production_block_dominates_paths)
open Extracted.ForwardAlias (ArmTo unique_arm_predecessor)
open Extracted.MergeBlocksPreds (pred_counts_hits blockTargets armTargets sideExit)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem gvn_reference_code_at {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {writes : List Nat} (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    ∃ actual : Block, code.compiled[pc - base]? = some actual ∧
      (next, writes) ∈ referenceSuccessors pc actual := by
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have offset : pc - base < code.compiled.size := by omega
  have index : base + (pc - base) = pc := by omega
  have lookup := code.codeRead (pc - base) offset
  rw [index, Array.getElem?_eq_getElem offset] at lookup
  refine ⟨code.compiled[pc - base], Array.getElem?_eq_getElem offset, ?_⟩
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term
    | some (.ext body) => extSuccessors pc [] body) at edge
  rw [lookup] at edge
  cases hblk : code.compiled[pc - base] <;> simp only [hblk, referenceSuccessors] at edge ⊢ <;> exact edge

private theorem armTargets_eq_termTargets (t : ssa.SsaTerm) :
    armTargets t = (BeamcProofs.Ssa.termTargets t).map (·.val) := by
  cases t <;> simp [armTargets, BeamcProofs.Ssa.termTargets]

private theorem edgeOf_eq_sideExit (i : ssa.SsaInstr) :
    BeamcProofs.Ssa.edgeOf i = sideExit i := by
  cases i <;> rfl

/-- A PC lies inside block `row` of `f` (at either an instruction or the terminator). -/
private def GvnPcInRow (f : ssa.SsaFunction) (base pc row : Nat) : Prop :=
  ∃ blk, f.blocks.val[row]? = some blk ∧
    blockPc f base row ≤ pc ∧ pc ≤ blockPc f base row + blk.instrs.val.length

private theorem gvn_pc_in_row_of_coord {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    (code : ReferenceFunctionCode program f base) (inside : code.cfg.contains pc) :
    ∃ row, GvnPcInRow f base pc row := by
  obtain ⟨_, _, coord⟩ := code.instruction_location inside
  cases coord with
  | instruction row col blk _ _ atRow atIns pcEq _ =>
    have hlt := (List.getElem?_eq_some_iff.mp atIns).1
    exact ⟨row, blk, atRow, by omega, by omega⟩
  | terminator row blk _ atRow pcEq _ =>
    exact ⟨row, blk, atRow, by omega, by omega⟩

private theorem gvn_pc_in_row_unique {f : ssa.SsaFunction} {base pc r1 r2 : Nat}
    (h1 : GvnPcInRow f base pc r1) (h2 : GvnPcInRow f base pc r2) : r1 = r2 := by
  obtain ⟨b1, at1, lo1, hi1⟩ := h1
  obtain ⟨b2, at2, lo2, hi2⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc := Extracted.CoreToFullSsa.blockPc_succ (f := f) (base := base) at1
    have hmono := Extracted.CoreToFullSsa.blockPc_mono (f := f) (base := base) (show r1 + 1 ≤ r2 by omega)
    omega
  · have hsucc := Extracted.CoreToFullSsa.blockPc_succ (f := f) (base := base) at2
    have hmono := Extracted.CoreToFullSsa.blockPc_mono (f := f) (base := base) (show r2 + 1 ≤ r1 by omega)
    omega

private theorem gvn_block_pc_inj {f : ssa.SsaFunction} {base r1 r2 : Nat}
    (in1 : r1 < f.blocks.val.length) (in2 : r2 < f.blocks.val.length)
    (eq : blockPc f base r1 = blockPc f base r2) : r1 = r2 := by
  have h1 : GvnPcInRow f base (blockPc f base r1) r1 :=
    ⟨f.blocks.val[r1]'in1, List.getElem?_eq_getElem in1, le_refl _, Nat.le_add_right _ _⟩
  have h2 : GvnPcInRow f base (blockPc f base r1) r2 :=
    ⟨f.blocks.val[r2]'in2, List.getElem?_eq_getElem in2, by omega, by omega⟩
  exact gvn_pc_in_row_unique h1 h2

private theorem gvn_entry_pc_in_row0 {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) :
    GvnPcInRow f base base 0 := by
  have h0 : f.blocks.val[0]? = some code.entry := by
    rw [← List.head?_eq_getElem?]
    exact code.entryRead
  exact ⟨code.entry, h0, by simp [blockPc], by simp [blockPc]⟩

/-- A suffix of a `ReachableReferenceRun` that never lands on `excludedPc`. -/
private inductive GvnPcAvoidingSuffix {World : Type} (cfg : FunctionCfg) (runtime : Runtime World)
    (program : Program) (process : Process World) (args : List FullVal)
    (callers : List Continuation) (excludedPc : Nat) : State World → State World → Prop where
  | refl {s : State World} : GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s s
  | tail {s1 s2 s3 : State World} {writes : List Nat} :
      GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2 →
      ReachableReferenceRun cfg runtime program process args callers s2 →
      ProgramReachable runtime program s2 →
      ReferenceTransfer runtime program s2 s3 writes →
      cfg.edge s2.frame.point.pc s3.frame.point.pc writes →
      s3.frame.point.pc ≠ excludedPc →
      GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s3

private theorem gvn_last_entry_or_avoids {World : Type} {cfg : FunctionCfg}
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
      GvnPcAvoidingSuffix cfg runtime program process args callers targetPc entered state) ∨
    GvnPcAvoidingSuffix cfg runtime program process args callers targetPc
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

private theorem gvn_first_entry_or_avoids {World : Type} {cfg : FunctionCfg}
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
      GvnPcAvoidingSuffix cfg runtime program process args callers targetPc
        { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers } before) ∨
    GvnPcAvoidingSuffix cfg runtime program process args callers targetPc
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

private theorem gvn_pc_avoiding_visit_split {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {excludedPc : Nat}
    {s1 s2 : State World}
    (suf : GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2)
    (targetPc : Nat) :
    (∃ mid, mid.frame.point.pc = targetPc ∧
      GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s1 mid ∧
      GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc mid s2) ∨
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

private theorem gvn_pc_avoiding_to_block_path {World : Type} {program : Program}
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
      GvnPcInRow f base sBefore.frame.point.pc r1 →
      GvnPcInRow f base sAfter.frame.point.pc r2 →
      r1 = r2 ∨
        (sAfter.frame.point.pc = blockPc f base r2 ∧
          ∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2))
    {s1 s2 : State World} {r1 r2 : Nat} {u1 u2 : U32}
    (in1 : GvnPcInRow f base s1.frame.point.pc r1) (u1Val : u1.val = r1)
    (in2 : GvnPcInRow f base s2.frame.point.pc r2) (u2Val : u2.val = r2)
    (suf : GvnPcAvoidingSuffix code.cfg runtime program process args callers (blockPc f base karm) s1 s2) :
    Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32)
      u1 u2 := by
  induction suf generalizing r2 u2 with
  | refl =>
    have heq : r1 = r2 := gvn_pc_in_row_unique in1 in2
    have hu : u1 = u2 := UScalar.eq_of_val_eq (by omega)
    subst hu
    exact .refl
  | @tail sm sn writes prev rM prM trM edge hne ih =>
    have inM := gvn_pc_in_row_of_coord code (rM.run.functionRun.inFunction code.closed)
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

private theorem gvn_pc_avoiding_preserves_slot {World : Type} {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {excludedPc targetSlot : Nat}
    {s1 s2 : State World}
    (suf : GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc s1 s2)
    (noWrite : ∀ {sa sb : State World} {w : List Nat},
      ReachableReferenceRun cfg runtime program process args callers sa →
      ProgramReachable runtime program sa →
      ReferenceTransfer runtime program sa sb w →
      cfg.edge sa.frame.point.pc sb.frame.point.pc w →
      sb.frame.point.pc ≠ excludedPc →
      GvnPcAvoidingSuffix cfg runtime program process args callers excludedPc sb s2 →
      targetSlot ∉ w) :
    s2.frame.regs targetSlot = s1.frame.regs targetSlot := by
  induction suf with
  | refl => rfl
  | @tail sA sB w prev rA prA trA edge hne ih =>
    have hnot : targetSlot ∉ w := noWrite rA prA trA edge hne .refl
    have hstep : sB.frame.regs targetSlot = sA.frame.regs targetSlot := trA.registers.registers.unchanged _ hnot
    have hprev := ih fun rX prX trX edX neX post =>
      noWrite rX prX trX edX neX (post.tail rA prA trA edge hne)
    exact hstep.trans hprev

private theorem instr_subst_sideExit {old new : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    (h : opt.ir.instr_subst_uses old aliases = ok new) :
    sideExit new = sideExit old := by
  cases old <;>
    simp only [opt.ir.instr_subst_uses, Aeneas.Std.lift, alloc.vec.Vec.deref_mut,
      bind_ok, BeamcProofs.Ssa.bind_eq_ok] at h
  case RecvWait t o =>
    cases t <;> simp only [BeamcProofs.Ssa.bind_eq_ok] at h
    · cases Result.ok_injective h; rfl
    · obtain ⟨_, _, h⟩ := h; cases Result.ok_injective h; rfl
  all_goals
    repeat' first
      | (obtain ⟨_, _, h⟩ := h)
      | (change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
         rw [BeamcProofs.Ssa.bind_eq_ok] at h)
    cases Result.ok_injective h; rfl

private theorem term_subst_cases_targets {aliases : Slice ssa.ValId}
    {cases output : alloc.vec.Vec ssa.SwitchCase} {start : Std.Usize}
    (run : opt.ir.term_subst_uses_loop aliases cases start = ok output) :
    output.val.map (fun c => c.target.val) = cases.val.map (fun c => c.target.val) := by
  unfold opt.ir.term_subst_uses_loop at run
  refine Extracted.loop_partial _
    (fun (cur, _) => cur.val.map (fun c => c.target.val) = cases.val.map (fun c => c.target.val))
    (fun res => res.val.map (fun c => c.target.val) = cases.val.map (fun c => c.target.val))
    ?_ _ rfl _ run
  rintro ⟨cur, cursor⟩ inv
  constructor
  · intro out done
    simp only [opt.ir.term_subst_uses_loop.body] at done
    split at done
    · rw [BeamcProofs.Ssa.bind_eq_ok] at done
      obtain ⟨⟨arm, _⟩, _, done⟩ := done
      simp only [Aeneas.Std.lift, bind_ok, alloc.vec.Vec.deref_mut] at done
      change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at done
      simp [BeamcProofs.Ssa.bind_eq_ok] at done
    · cases Result.ok_injective done; exact inv
  · rintro ⟨next, _⟩ more
    simp only [opt.ir.term_subst_uses_loop.body] at more
    split at more
    · rw [BeamcProofs.Ssa.bind_eq_ok] at more
      obtain ⟨⟨arm, restore⟩, read, more⟩ := more
      obtain ⟨inside, atCur, rfl⟩ := vidx_mut_ok _ _ _ _ read
      simp only [Aeneas.Std.lift, bind_ok, alloc.vec.Vec.deref_mut] at more
      change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at more
      rw [BeamcProofs.Ssa.bind_eq_ok] at more
      obtain ⟨args', _, more⟩ := more
      change Std.bind (cursor + 1#usize) _ = _ at more
      rw [BeamcProofs.Ssa.bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      cases Result.ok_injective more
      dsimp only at inv ⊢
      rw [← inv, alloc.vec.Vec.set_val_eq, List.map_set]
      dsimp only
      have h1 : (List.map (fun c : ssa.SwitchCase => c.target.val) cur.val)[cursor.val]'(by simpa using inside) = arm.target.val := by
        rw [List.getElem_map, ← atCur]
      rw [← h1]
      exact List.set_getElem_self (by simpa using inside)
    · cases Result.ok_injective more

private theorem term_subst_armTargets {old new : ssa.SsaTerm} {aliases : Slice ssa.ValId}
    (h : opt.ir.term_subst_uses old aliases = ok new) :
    armTargets new = armTargets old := by
  cases old <;>
    simp only [opt.ir.term_subst_uses, Aeneas.Std.lift, alloc.vec.Vec.deref_mut,
      bind_ok, BeamcProofs.Ssa.bind_eq_ok] at h
  case Switch v k cs d da =>
    obtain ⟨_, _, cs1, hcs1, h⟩ := h
    change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h
    obtain ⟨_, _, hok⟩ := h
    cases Result.ok_injective hok
    simp [armTargets, BeamcProofs.Ssa.termTargets, List.map_map, Function.comp_def, term_subst_cases_targets hcs1]
  all_goals
    repeat' first
      | (obtain ⟨_, _, h⟩ := h)
      | (change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
         rw [BeamcProofs.Ssa.bind_eq_ok] at h)
    cases Result.ok_injective h; rfl

private theorem term_subst_branch_preimage {old : ssa.SsaTerm} {aliases : Slice ssa.ValId}
    {cond : ssa.ValId} {tb eb : ssa.BlockId} {ta ea : alloc.vec.Vec ssa.ValId}
    (h : opt.ir.term_subst_uses old aliases = ok (.Branch cond tb ta eb ea)) :
    ∃ origCond origTa origEa, old = .Branch origCond tb origTa eb origEa ∧
      opt.ir.r origCond aliases = ok cond := by
  cases old <;>
    simp only [opt.ir.term_subst_uses, Aeneas.Std.lift, alloc.vec.Vec.deref_mut,
      bind_ok, BeamcProofs.Ssa.bind_eq_ok] at h
  case Branch c tb' ta' eb' ea' =>
    obtain ⟨c1, hc1, h⟩ := h
    change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h
    obtain ⟨_, _, hok⟩ := h
    cases Result.ok_injective hok
    exact ⟨c, ta', ea', rfl, hc1⟩
  all_goals
    repeat' first
      | (obtain ⟨_, _, h⟩ := h)
      | (change Std.bind (opt.ir.r_all _ aliases) _ = _ at h
         rw [BeamcProofs.Ssa.bind_eq_ok] at h)
    cases Result.ok_injective h

/-- When `fold_dom_branches` (at the end of GVN) folds a `Branch` at `row`
using a dominating single-predecessor arm `(cond, kp, karm, truth)` in
`run.afterSubst`, the original branch condition `origCond` necessarily
evaluates to `some (.bool truth)` in `state.frame.regs`. -/
theorem gvn_dom_branch_condition_holds {World : Type}
    {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    {run : GvnExecution input optimized fi removed}
    {source : Program} (code : ReferenceFunctionCode source run.original run.referenceBase)
    (runtime : Runtime World)
    {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {old : ssa.SsaBlock} {g : opt.cfg.Cfg} {preds : alloc.vec.Vec U32}
    {origCond cond : ssa.ValId} {thenBb elseBb : ssa.BlockId}
    {origThenArgs origElseArgs : alloc.vec.Vec ssa.ValId}
    {kp karm : Usize} {truth : Bool}
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ sg, ssa.verify.build_segments run.original = ok sg → sg.slist.val.length < 2 ^ 32)
    (resolvedSound : ScopedAliases code runtime run.resolved)
    (marksSound : CachedDeletionMarks code runtime run.marks)
    (walk : ReachableReferenceRun code.cfg runtime source initialProcess args state.stack state)
    (rowAt : run.original.blocks.val[row.val]? = some old)
    (pcAt : state.frame.point.pc = blockPc run.original run.referenceBase row.val + old.instrs.val.length)
    (oldTerm : old.term = .Branch origCond thenBb origThenArgs elseBb origElseArgs)
    (hCondR : opt.ir.r origCond run.resolved = ok cond)
    (builtG : opt.cfg.build run.afterSubst = ok g)
    (countedPreds : opt.rewrite.pred_counts run.afterSubst = ok preds)
    (known : Fold.DomBranchKnown run.afterSubst preds (cond, kp, karm, truth))
    (domOk : opt.cfg.Cfg.dominates g karm row = ok true) :
    (operand code.entry.params.val origCond).read state.frame.regs = some (.bool truth) := by
  let f := run.original
  let base := run.referenceBase
  have rowsStrictFit : f.blocks.val.length < 2 ^ 32 := checked.blocks
  obtain ⟨pBlk, pThen, pElse, pTargs, pEargs, kpAtMid, pTermMid, pTargetsNe, karmValEq, karmNe0, karmLtMid, predsKarm⟩ := known
  have midLen : run.afterSubst.blocks.val.length = f.blocks.val.length := by
    have h1 := run.block_count
    have h2 := (Fold.fold_dom_branches_spec run.domBranches).2.1
    dsimp only [f]; omega
  have karmLtF : karm.val < f.blocks.val.length := midLen ▸ karmLtMid
  have rowLtF : row.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have kpLtMid : kp.val < run.afterSubst.blocks.val.length := (List.getElem?_eq_some_iff.mp kpAtMid).1
  have kpLtF : kp.val < f.blocks.val.length := midLen ▸ kpLtMid
  have succsSpec := production_block_successors (production_cfg_arrays builtG).1
  have gNonempty : 0 < g.succs.val.length := by rw [succsSpec.1, midLen]; exact Nat.zero_lt_of_lt rowLtF
  have gFits : g.succs.val.length ≤ opt.cfg.NONE.val := by
    have hnone : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
    rw [succsSpec.1, midLen, hnone]
    exact Nat.le_sub_one_of_lt rowsStrictFit
  let karmU32 : U32 := UScalar.ofNatCore karm.val (by simpa only [UScalarTy.U32_numBits_eq] using karmLtF.trans rowsStrictFit)
  let rowU32 : U32 := UScalar.ofNatCore row.val (by simpa only [UScalarTy.U32_numBits_eq] using rowLtF.trans rowsStrictFit)
  have karmU32Val : karmU32.val = karm.val := UScalar.ofNatCore_val_eq ..
  have rowU32Val : rowU32.val = row.val := UScalar.ofNatCore_val_eq ..
  have castKarm : UScalar.cast .Usize karmU32 = karm := by
    apply UScalar.eq_of_val_eq; rw [BeamcProofs.Ssa.cast_usize, karmU32Val]
  have castRow : UScalar.cast .Usize rowU32 = row := by
    apply UScalar.eq_of_val_eq; rw [BeamcProofs.Ssa.cast_usize, rowU32Val]
  rw [← castKarm, ← castRow] at domOk
  have hDom : BlockDominates g karmU32 rowU32 :=
    production_block_dominates_paths builtG gNonempty gFits domOk
  have karmU32Ne0 : karmU32 ≠ 0#u32 := by
    intro eq; apply karmNe0; have := congrArg UScalar.val eq; simpa [karmU32Val] using this
  have noAvoidPath : ¬ Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) 0#u32 rowU32 := by
    rcases hDom with h0 | hno
    · exact absurd h0 karmU32Ne0
    · exact hno
  -- Step relation: every step along `walk` either stays in the same block (pc+1)
  -- or crosses a block boundary via an edge present in `run.afterSubst` and `g`.
  have stepInMid : ∀ {sBefore sAfter : State World} {writes : List Nat} {r1 r2 : Nat},
      ReachableReferenceRun code.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      GvnPcInRow f base sBefore.frame.point.pc r1 →
      GvnPcInRow f base sAfter.frame.point.pc r2 →
      (r1 = r2 ∧ sAfter.frame.point.pc = sBefore.frame.point.pc + 1) ∨
        (sAfter.frame.point.pc = blockPc f base r2 ∧
          (∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2) ∧
          (∃ mBlk, run.afterSubst.blocks.val[r1]? = some mBlk ∧ r2 ∈ blockTargets mBlk ∧
            (∀ blk1, f.blocks.val[r1]? = some blk1 →
              sBefore.frame.point.pc < blockPc f base r1 + blk1.instrs.val.length →
              ∃ mIns ∈ mBlk.instrs.val, (sideExit mIns).map (·.val) = some r2))) := by
    intro sBefore sAfter writes r1 r2 rB prB trB edgeB atR1 atR2
    obtain ⟨blk1, r1At, lo1, hi1⟩ := atR1
    obtain ⟨blk2, r2At, lo2, hi2⟩ := atR2
    by_cases hstep : sBefore.frame.point.pc < blockPc f base r1 + blk1.instrs.val.length ∧
        sAfter.frame.point.pc = sBefore.frame.point.pc + 1
    · have inSame : GvnPcInRow f base sAfter.frame.point.pc r1 :=
        ⟨blk1, r1At, by omega, by omega⟩
      exact .inl ⟨gvn_pc_in_row_unique inSame ⟨blk2, r2At, lo2, hi2⟩, hstep.2⟩
    · have r1Lt : r1 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp r1At).1
      have r2Lt : r2 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp r2At).1
      obtain ⟨mid1, _, mid1At, _, termSub1, _⟩ := run.final_terminator_dom r1At
      let u1 : U32 := UScalar.ofNatCore r1 (by have h := r1Lt.trans rowsStrictFit; simpa only [UScalarTy.U32_numBits_eq] using h)
      let u2 : U32 := UScalar.ofNatCore r2 (by have h := r2Lt.trans rowsStrictFit; simpa only [UScalarTy.U32_numBits_eq] using h)
      have u1Val : u1.val = r1 := UScalar.ofNatCore_val_eq ..
      have u2Val : u2.val = r2 := UScalar.ofNatCore_val_eq ..
      have u1LtSuccs : u1.val < g.succs.val.length := by rw [succsSpec.1, midLen, u1Val]; exact r1Lt
      obtain ⟨mid1', mid1At', succIff⟩ := succsSpec.2 u1.val _ (List.getElem?_eq_getElem u1LtSuccs)
      have mid1At'' : run.afterSubst.blocks.val[r1]? = some mid1' := by rwa [u1Val] at mid1At'
      have mid1Eq : mid1' = mid1 := Option.some.inj (mid1At''.symm.trans mid1At)
      subst mid1'
      have u2LtMid : u2 < UScalar.cast .U32 run.afterSubst.blocks.len := by
        change u2.val < (UScalar.cast .U32 run.afterSubst.blocks.len).val
        rw [u2Val]
        have hcast : (UScalar.cast .U32 run.afterSubst.blocks.len).val = run.afterSubst.blocks.val.length := by
          have hlt : run.afterSubst.blocks.val.length < 2 ^ 32 := midLen ▸ rowsStrictFit
          rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
          exact Nat.mod_eq_of_lt (by simpa only [UScalarTy.U32_numBits_eq] using hlt)
        rw [hcast, midLen]; exact r2Lt
      obtain ⟨codeBlk, readCode, coord⟩ := code.instruction_location
        (rB.run.functionRun.inFunction code.closed)
      cases coord with
      | instruction rowI colI blkI oldIns _ atRowI atInsI pcIEq compI =>
        have r1EqI : r1 = rowI := gvn_pc_in_row_unique ⟨blk1, r1At, lo1, hi1⟩
          ⟨blkI, atRowI, by dsimp only [f, base]; omega, by have := (List.getElem?_eq_some_iff.mp atInsI).1; dsimp only [f, base]; omega⟩
        subst r1EqI
        have blkEqI : blk1 = blkI := Option.some.inj (r1At.symm.trans atRowI)
        subst blkEqI
        have neSucc : sAfter.frame.point.pc ≠ sBefore.frame.point.pc + 1 := by
          intro eq; apply hstep; exact ⟨by have := (List.getElem?_eq_some_iff.mp atInsI).1; dsimp only [f, base]; omega, eq⟩
        by_cases hkept : retainedAt run.marks.val[r1]? colI = true
        · -- Kept instruction took its side-exit; its substituted copy is in `mid1`
          have sideExitStep : sAfter.frame.point.pc = blockPc f base r2 ∧
              (sideExit oldIns).map (·.val) = some r2 := by
            obtain ⟨act, readAct, takes⟩ :=
              gvn_reference_code_at code (rB.run.functionRun.inFunction code.closed) edgeB
            have readCode' : code.compiled[sBefore.frame.point.pc - base]? = some codeBlk := by
              have hin := rB.run.functionRun.inFunction code.closed
              change run.referenceBase ≤ sBefore.frame.point.pc ∧
                sBefore.frame.point.pc < run.referenceBase + code.compiled.size at hin
              have hle : run.referenceBase ≤ sBefore.frame.point.pc := hin.1
              have hlt : sBefore.frame.point.pc - run.referenceBase < code.compiled.size := by omega
              have hcr := code.codeRead (sBefore.frame.point.pc - run.referenceBase) hlt
              rw [Nat.add_sub_cancel' hle, readCode] at hcr
              exact hcr.symm
            rw [readCode'] at readAct
            cases Option.some.inj readAct
            rcases lowered_instruction_successor compI takes with hnext | ⟨exitBb, hExit, exitLt, hTarget⟩
            · exact absurd hnext neSucc
            · have inExit : GvnPcInRow f base sAfter.frame.point.pc exitBb.val :=
                ⟨f.blocks.val[exitBb.val]'exitLt, List.getElem?_eq_getElem exitLt,
                  by rw [hTarget], by rw [hTarget]; exact Nat.le_add_right _ _⟩
              have r2Eq : exitBb.val = r2 := gvn_pc_in_row_unique inExit ⟨blk2, r2At, lo2, hi2⟩
              refine ⟨by rw [hTarget, r2Eq], ?_⟩
              rw [← r2Eq, ← edgeOf_eq_sideExit, hExit]; rfl
          obtain ⟨atR2Entry, oldSideExit⟩ := sideExitStep
          obtain ⟨scanned, patched, scannedAt, patchedAt, sameExit, _, _⟩ :=
            scanShape_instruction run.scan_and_compaction.1.symm r1At atInsI
          obtain ⟨finalBlk, rewrittenIns, finalAt, rewrittenAt, finalRewrite⟩ :=
            run.final_retained_instruction scannedAt patchedAt hkept
          obtain ⟨_, _, midBlk', finalBlk', _, _, _, _, midAt', _, finalAt', _, _, finstrs', _⟩ :=
            run.final_block r1At
          cases Option.some.inj (midAt'.symm.trans mid1At)
          cases Option.some.inj (finalAt'.symm.trans finalAt)
          rw [finstrs'] at rewrittenAt
          have mInsMem : rewrittenIns ∈ mid1.instrs.val := List.mem_of_getElem? rewrittenAt
          have patchedSideExit : sideExit patched = sideExit oldIns := by
            rw [← edgeOf_eq_sideExit, ← edgeOf_eq_sideExit]
            have h1 : opt.ir.instr_side_exit patched = ok (BeamcProofs.Ssa.edgeOf patched) := by cases patched <;> rfl
            have h2 : opt.ir.instr_side_exit oldIns = ok (BeamcProofs.Ssa.edgeOf oldIns) := by cases oldIns <;> rfl
            exact Result.ok_injective (h1.symm.trans (sameExit.trans h2))
          have mSideExit : (sideExit rewrittenIns).map (·.val) = some r2 := by
            rw [instr_subst_sideExit finalRewrite, patchedSideExit, oldSideExit]
          have hExitU2 : blockSideExit mid1 u2 := by
            refine ⟨rewrittenIns, mInsMem, ?_⟩
            rw [edgeOf_eq_sideExit]
            cases hs : sideExit rewrittenIns with
            | none => simp [hs] at mSideExit
            | some t =>
              simp [hs] at mSideExit
              exact congrArg some (UScalar.eq_of_val_eq (mSideExit.trans u2Val.symm))
          have hSucc : BlockSuccessor g.succs.deref u1 u2 := by
            refine ⟨g.succs.val[u1.val]'u1LtSuccs, by
              rw [BeamcProofs.Ssa.deref_val]; exact List.getElem?_eq_getElem u1LtSuccs, ?_⟩
            exact (succIff u2).mpr ⟨u2LtMid, .inl hExitU2⟩
          have hMemTargets : r2 ∈ blockTargets mid1 :=
            List.mem_append_left _ (List.mem_filterMap.mpr ⟨rewrittenIns, mInsMem, mSideExit⟩)
          exact .inr ⟨atR2Entry, ⟨u1, u2, u1Val, u2Val, hSucc⟩,
            ⟨mid1, mid1At, hMemTargets, fun _ _ _ => ⟨rewrittenIns, mInsMem, mSideExit⟩⟩⟩
        · -- Deleted instruction CANNOT fail: `selected_duplicate_step` proves it advances to `pc + 1`!
          exfalso
          have hmarked : Marked run.marks r1 colI :=
            retainedAt_false_iff.mp (Bool.eq_false_iff.mpr hkept)
          obtain ⟨afterDup, _, dupLocal, dupPc, _, _, _, _⟩ :=
            selected_duplicate_step hmarked marksSound rB.run pcIEq
          have isPrim : ssaLocalBlock codeBlk = true := by
            obtain ⟨_, _, _, _, _, _, _, shapes, _, rfl, rfl, atB', atI', numbered, _⟩ :=
              run.mark_origin hmarked
            obtain ⟨b', ins', rowAt', insAt', _, _, opcode⟩ :=
              scanShape_instruction shapes atB' atI'
            cases Option.some.inj (rowAt'.symm.trans atRowI)
            cases Option.some.inj (insAt'.symm.trans atInsI)
            have keyTag := opcode.trans (congrArg (Option.map Prod.fst) (production_key_components numbered).1)
            obtain ⟨_, _, rfl, _⟩ := lowered_keyed_result keyTag compI
            rfl
          obtain ⟨_, _, trLocal⟩ := trB.localStepAt
            (by rw [rB.run.functionRun.inModule]; exact readCode) isPrim
          rw [dupLocal] at trLocal
          have sEq : sAfter = afterDup := (TracedStep.next.inj trLocal).2.symm
          exact neSucc (sEq ▸ dupPc)
      | terminator rowT blkT termT atRowT pcTEq compT =>
        have r1EqT : r1 = rowT := gvn_pc_in_row_unique ⟨blk1, r1At, lo1, hi1⟩
          ⟨blkT, atRowT, by dsimp only [f, base]; omega, by dsimp only [f, base]; omega⟩
        subst r1EqT
        have blkEqT : blk1 = blkT := Option.some.inj (r1At.symm.trans atRowT)
        subst blkEqT
        have termStep : sAfter.frame.point.pc = blockPc f base r2 ∧ r2 ∈ armTargets blk1.term := by
          obtain ⟨act, readAct, takes⟩ :=
            gvn_reference_code_at code (rB.run.functionRun.inFunction code.closed) edgeB
          have readCode' : code.compiled[sBefore.frame.point.pc - base]? = some (.control termT) := by
            have hin := rB.run.functionRun.inFunction code.closed
            change run.referenceBase ≤ sBefore.frame.point.pc ∧
              sBefore.frame.point.pc < run.referenceBase + code.compiled.size at hin
            have hle : run.referenceBase ≤ sBefore.frame.point.pc := hin.1
            have hlt : sBefore.frame.point.pc - run.referenceBase < code.compiled.size := by omega
            have hcr := code.codeRead (sBefore.frame.point.pc - run.referenceBase) hlt
            rw [Nat.add_sub_cancel' hle, readCode] at hcr
            exact hcr.symm
          rw [readCode'] at readAct
          cases Option.some.inj readAct
          obtain ⟨exitBb, hMem, exitLt, hTarget⟩ :=
            lowered_terminator_successor compT takes
          have inExit : GvnPcInRow f base sAfter.frame.point.pc exitBb.val :=
            ⟨f.blocks.val[exitBb.val]'exitLt, List.getElem?_eq_getElem exitLt,
              by rw [hTarget], by rw [hTarget]; exact Nat.le_add_right _ _⟩
          have r2Eq : exitBb.val = r2 := gvn_pc_in_row_unique inExit ⟨blk2, r2At, lo2, hi2⟩
          refine ⟨by rw [hTarget, r2Eq], ?_⟩
          rw [← r2Eq, armTargets_eq_termTargets]
          exact List.mem_map.mpr ⟨exitBb, hMem, rfl⟩
        obtain ⟨atR2Entry, r2Arm⟩ := termStep
        have r2MidArm : r2 ∈ armTargets mid1.term := by
          rw [term_subst_armTargets termSub1]; exact r2Arm
        have r2MidTarget : u2 ∈ BeamcProofs.Ssa.termTargets mid1.term := by
          have h1 := armTargets_eq_termTargets mid1.term
          rw [h1] at r2MidArm
          obtain ⟨t, ht, htv⟩ := List.mem_map.mp r2MidArm
          have : t = u2 := UScalar.eq_of_val_eq (htv.trans u2Val.symm)
          exact this ▸ ht
        have hSucc : BlockSuccessor g.succs.deref u1 u2 := by
          refine ⟨g.succs.val[u1.val]'u1LtSuccs, by
            rw [BeamcProofs.Ssa.deref_val]; exact List.getElem?_eq_getElem u1LtSuccs, ?_⟩
          exact (succIff u2).mpr ⟨u2LtMid, .inr r2MidTarget⟩
        have hMemTargets : r2 ∈ blockTargets mid1 := List.mem_append_right _ r2MidArm
        refine .inr ⟨atR2Entry, ⟨u1, u2, u1Val, u2Val, hSucc⟩,
          ⟨mid1, mid1At, hMemTargets, fun blk1' h1' hlt => ?_⟩⟩
        exfalso
        have hblk : blk1' = blk1 := Option.some.inj (h1'.symm.trans r1At)
        subst hblk
        dsimp only [f, base] at hlt
        omega
  have stepBlock : ∀ {sBefore sAfter : State World} {writes : List Nat} {r1 r2 : Nat},
      ReachableReferenceRun code.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      GvnPcInRow f base sBefore.frame.point.pc r1 →
      GvnPcInRow f base sAfter.frame.point.pc r2 →
      r1 = r2 ∨
        (sAfter.frame.point.pc = blockPc f base r2 ∧
          ∃ (u1 u2 : U32), u1.val = r1 ∧ u2.val = r2 ∧ BlockSuccessor g.succs.deref u1 u2) := by
    intro sBefore sAfter writes r1 r2 h1 h2 h3 h4 h5 h6
    rcases stepInMid h1 h2 h3 h4 h5 h6 with ⟨eq, _⟩ | ⟨hpc, hsucc, _⟩
    · exact .inl eq
    · exact .inr ⟨hpc, hsucc⟩
  -- `kp`'s original block has `.Branch origKpCond pThen origPTargs pElse origPEargs`
  -- with `opt.ir.r origKpCond run.resolved = ok cond`.
  have kpOrigAt : f.blocks.val[kp.val]? = some (f.blocks.val[kp.val]'kpLtF) :=
    List.getElem?_eq_getElem kpLtF
  obtain ⟨pBlk', _, kpAtMid', _, kpTermSub, _⟩ := run.final_terminator_dom kpOrigAt
  have samePBlk : pBlk' = pBlk := Option.some.inj (kpAtMid'.symm.trans kpAtMid)
  subst pBlk'
  rw [pTermMid] at kpTermSub
  obtain ⟨origKpCond, origPTargs, origPEargs, origKpTerm, hKpCondR⟩ :=
    term_subst_branch_preimage kpTermSub
  let origKpBlk := f.blocks.val[kp.val]'kpLtF
  have armToKarm : karm.val ∈ armTargets pBlk.term := by
    rw [pTermMid]
    cases truth
    · have harm : ArmTo (.Branch cond pThen pTargs pElse pEargs) pElse.val pEargs := .no
      simpa [karmValEq] using harm.member
    · have harm : ArmTo (.Branch cond pThen pTargs pElse pEargs) pThen.val pTargs := .yes
      simpa [karmValEq] using harm.member
  have predsKarmBound : karm.val < preds.val.length := (List.getElem?_eq_some_iff.mp predsKarm).1
  have predsKarmOne : (preds.val[karm.val]'predsKarmBound).val = 1 := by
    have h := (List.getElem?_eq_some_iff.mp predsKarm).2; simp [h]
  have entryFromKp : ∀ {sBefore sAfter : State World} {writes : List Nat},
      ReachableReferenceRun code.cfg runtime source initialProcess args state.stack sBefore →
      ProgramReachable runtime source sBefore →
      ReferenceTransfer runtime source sBefore sAfter writes →
      code.cfg.edge sBefore.frame.point.pc sAfter.frame.point.pc writes →
      sAfter.frame.point.pc = blockPc f base karm.val →
      sBefore.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length := by
    intro sBefore sAfter writes rB prB trB edgeB atKarm
    obtain ⟨r1, atR1⟩ := gvn_pc_in_row_of_coord code (rB.run.functionRun.inFunction code.closed)
    have inKarm : GvnPcInRow f base sAfter.frame.point.pc karm.val :=
      ⟨f.blocks.val[karm.val]'karmLtF, List.getElem?_eq_getElem karmLtF,
        by rw [atKarm], by rw [atKarm]; exact Nat.le_add_right _ _⟩
    rcases stepInMid rB prB trB edgeB atR1 inKarm with ⟨r1Eq, hsucc⟩ | ⟨_, _, mBlk, mAt, memTargets, exitAt⟩
    · subst r1Eq; obtain ⟨_, _, loK, _⟩ := atR1; dsimp only [f, base] at atKarm loK; rw [atKarm] at hsucc; omega
    · obtain ⟨r1EqKp, mBlkEq, noExit⟩ :=
        unique_arm_predecessor countedPreds predsKarmBound predsKarmOne kpAtMid armToKarm r1 mBlk mAt memTargets
      subst r1EqKp; subst mBlkEq
      obtain ⟨blk1, at1, lo1, hi1⟩ := atR1
      have sameBlk1 : blk1 = origKpBlk := Option.some.inj (at1.symm.trans kpOrigAt)
      subst sameBlk1
      by_cases atTerm : sBefore.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length
      · exact atTerm
      · exfalso
        have hlt : sBefore.frame.point.pc < blockPc f base kp.val + origKpBlk.instrs.val.length := by
          dsimp only [f, base] at lo1 hi1 atTerm ⊢; omega
        obtain ⟨mIns, mInsMem, mSide⟩ := exitAt origKpBlk kpOrigAt hlt
        simp only [List.all_eq_true, decide_eq_true_eq] at noExit
        exact noExit mIns mInsMem mSide
  -- Step 1: `walk` MUST land on `karmPc = blockPc f base karm.val`
  let karmPc := blockPc f base karm.val
  have rowIn : GvnPcInRow f base state.frame.point.pc row.val :=
    ⟨old, rowAt, by dsimp only [f, base]; omega, by dsimp only [f, base]; omega⟩
  have entryIn : GvnPcInRow f base
      ({ State.initial ⟨code.cfg.modAtom, code.cfg.entry⟩ initialProcess args with stack := state.stack }).frame.point.pc 0 :=
    gvn_entry_pc_in_row0 code
  rcases gvn_last_entry_or_avoids walk karmPc with
    ⟨sPred, sArm, wArm, rPred, prPred, trArm, edgeArm, atArmPc, sufAfterArm⟩ | avoidAll
  swap
  · exfalso
    exact noAvoidPath (gvn_pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl rowIn rowU32Val avoidAll)
  -- Step 2: `sPred` is at `kp`'s terminator, and `sPred -> sArm` took the `truth` arm of `origKpCond`!
  have sPredAtTerm : sPred.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length :=
    entryFromKp rPred prPred trArm edgeArm atArmPc
  have origKpCondAtPred : (operand code.entry.params.val origKpCond).read sPred.frame.regs = some (.bool truth) := by
    obtain ⟨actualTerm, termAtPc, loweredTerm⟩ := code.terminator_at kpOrigAt
    rw [origKpTerm] at loweredTerm
    simp only [CoreToFullSsa.term] at loweredTerm
    cases hy : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val pThen origPTargs.val with
    | none => simp [hy] at loweredTerm
    | some yesEdge =>
      cases hn : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val pElse origPEargs.val with
      | none => simp [hy, hn] at loweredTerm
      | some noEdge =>
        simp only [hy, hn, Option.bind_some] at loweredTerm
        have termShape : actualTerm = .condBr (operand code.entry.params.val origKpCond) yesEdge noEdge :=
          (Option.some.inj loweredTerm).symm
        have yesTarget : yesEdge.target = blockPc f base pThen.val := by
          unfold CoreToFullSsa.edge at hy
          cases hblk : run.original.blocks.val[pThen.val]? with
          | none => simp [hblk] at hy
          | some b =>
            simp only [hblk, Bind.bind, Option.bind] at hy
            split at hy
            · cases Option.some.inj hy; rfl
            · cases hy
        have noTarget : noEdge.target = blockPc f base pElse.val := by
          unfold CoreToFullSsa.edge at hn
          cases hblk : run.original.blocks.val[pElse.val]? with
          | none => simp [hblk] at hn
          | some b =>
            simp only [hblk, Bind.bind, Option.bind] at hn
            split at hn
            · cases Option.some.inj hn; rfl
            · cases hn
        have pThenLt : pThen.val < f.blocks.val.length := by
          unfold CoreToFullSsa.edge at hy
          cases hblk : run.original.blocks.val[pThen.val]? with
          | none => simp [hblk] at hy
          | some b => exact (List.getElem?_eq_some_iff.mp hblk).1
        have pElseLt : pElse.val < f.blocks.val.length := by
          unfold CoreToFullSsa.edge at hn
          cases hblk : run.original.blocks.val[pElse.val]? with
          | none => simp [hblk] at hn
          | some b => exact (List.getElem?_eq_some_iff.mp hblk).1
        rw [termShape] at termAtPc
        obtain ⟨_, _, hlocal⟩ := trArm.localStepAt
          (by rw [rPred.run.functionRun.inModule, sPredAtTerm]; exact termAtPc) rfl
        unfold ssaLocalStep scopedStep ssaLocalPoint FullSsa.step at hlocal
        rw [rPred.run.functionRun.inModule, sPredAtTerm] at hlocal
        dsimp only [f, base, origKpBlk] at hlocal
        rw [show code.cfg.modAtom = run.original.mod_atom.val from rfl, termAtPc] at hlocal
        simp only [exec, execTerm] at hlocal
        cases hread : (operand code.entry.params.val origKpCond).read sPred.frame.regs with
        | none => simp [hread] at hlocal
        | some v =>
          cases v with
          | bool b =>
            simp only [hread] at hlocal
            cases b
            · simp only [Bool.false_eq_true, ite_false] at hlocal
              have hpc : sArm.frame.point.pc = noEdge.target := by
                unfold execEdge jump at hlocal
                cases hargs : noEdge.arguments.mapM (fun (dst, operand) => (operand.read sPred.frame.regs).map (dst, ·)) with
                | none => simp [hargs] at hlocal
                | some edgeArgs =>
                  simp only [hargs] at hlocal
                  by_cases hback : noEdge.target ≤ (sPred.withRegs (edgeArgs.foldl (fun regs (dst, value) => regs.write dst value) sPred.frame.regs)).frame.point.pc
                  · simp only [hback, ite_true] at hlocal
                    split at hlocal
                    · cases hlocal; rfl
                    · cases hlocal
                  · simp only [hback, ite_false] at hlocal
                    split at hlocal
                    · cases hlocal; rfl
                    · cases hlocal
              rw [atArmPc, noTarget] at hpc
              have hEq : karm.val = pElse.val := gvn_block_pc_inj karmLtF pElseLt hpc
              cases truth
              · rfl
              · exfalso
                simp only [ite_true] at karmValEq
                apply pTargetsNe
                exact UScalar.eq_of_val_eq (karmValEq.symm.trans hEq)
            · simp only [ite_true] at hlocal
              have hpc : sArm.frame.point.pc = yesEdge.target := by
                unfold execEdge jump at hlocal
                cases hargs : yesEdge.arguments.mapM (fun (dst, operand) => (operand.read sPred.frame.regs).map (dst, ·)) with
                | none => simp [hargs] at hlocal
                | some edgeArgs =>
                  simp only [hargs] at hlocal
                  by_cases hback : yesEdge.target ≤ (sPred.withRegs (edgeArgs.foldl (fun regs (dst, value) => regs.write dst value) sPred.frame.regs)).frame.point.pc
                  · simp only [hback, ite_true] at hlocal
                    split at hlocal
                    · cases hlocal; rfl
                    · cases hlocal
                  · simp only [hback, ite_false] at hlocal
                    split at hlocal
                    · cases hlocal; rfl
                    · cases hlocal
              rw [atArmPc, yesTarget] at hpc
              have hEq : karm.val = pThen.val := gvn_block_pc_inj karmLtF pThenLt hpc
              cases truth
              · exfalso
                simp only [Bool.false_eq_true, ite_false] at karmValEq
                apply pTargetsNe
                exact UScalar.eq_of_val_eq (hEq.symm.trans karmValEq)
              · rfl
          | _ => simp [hread] at hlocal
  -- Transfer from `origKpCond` to canonical `cond` via `resolvedSound`
  have origKpScope : ReferenceValueInScope code origKpCond (blockPc f base kp.val + origKpBlk.instrs.val.length) := by
    obtain ⟨actualTerm, _, loweredTerm⟩ := code.terminator_at kpOrigAt
    have loweredCopy := loweredTerm
    rw [origKpTerm] at loweredCopy
    simp only [CoreToFullSsa.term] at loweredCopy
    cases hy : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val pThen origPTargs.val with
    | none => simp [hy] at loweredCopy
    | some yesEdge =>
      cases hn : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val pElse origPEargs.val with
      | none => simp [hy, hn] at loweredCopy
      | some noEdge =>
        simp only [hy, hn, Option.bind_some] at loweredCopy
        have termShape : actualTerm = .condBr (operand code.entry.params.val origKpCond) yesEdge noEdge :=
          (Option.some.inj loweredCopy).symm
        exact code.terminator_reads_scope checked codeFit edgesFit kpOrigAt loweredTerm
          (by rw [termShape]; exact List.mem_cons_self)
  have origKpAlias := (resolvedSound.rewrite_operand hKpCondR).2
  have condScope : ReferenceValueInScope code cond (blockPc f base kp.val + origKpBlk.instrs.val.length) :=
    origKpAlias.inScope _ origKpScope
  have condAtPred : (operand code.entry.params.val cond).read sPred.frame.regs = some (.bool truth) := by
    have hreg := origKpAlias.sameValue rPred.run (sPredAtTerm ▸ origKpScope)
    simpa only [operand, Operand.read, ← hreg] using origKpCondAtPred
  -- Step 3: `cond` has a unique `ReferenceWriteSite` dominating `kp`'s terminator,
  -- so `slot cond` is NOT written along `sPred -> sArm -> ... -> state`!
  obtain ⟨writer, writerSite, writerDom⟩ := condScope
  rcases gvn_first_entry_or_avoids walk karmPc with
    ⟨sPred0, sArm0, wArm0, rPred0, prPred0, trArm0, edgeArm0, atArmPc0, preAvoid0⟩ | avoidAll0
  swap
  · exfalso
    exact noAvoidPath (gvn_pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl rowIn rowU32Val avoidAll0)
  have sPred0AtTerm : sPred0.frame.point.pc = blockPc f base kp.val + origKpBlk.instrs.val.length :=
    entryFromKp rPred0 prPred0 trArm0 edgeArm0 atArmPc0
  have writerOnPre : ∃ midW, midW.frame.point.pc = writer ∧
      GvnPcAvoidingSuffix code.cfg runtime source initialProcess args state.stack karmPc
        { State.initial ⟨code.cfg.modAtom, code.cfg.entry⟩ initialProcess args with stack := state.stack } midW := by
    rcases gvn_pc_avoiding_visit_split preAvoid0 writer with ⟨midW, atW, preW, _⟩ | ⟨neBase, avoidsW⟩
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
      have h0 : (0 : Nat) < f.blocks.val.length := by omega
      intro eq
      exact karmNe0 (gvn_block_pc_inj h0 karmLtF (midWAt.trans eq)).symm
    | tail _ _ _ _ _ hne => exact midWAt ▸ hne
  have midWInRow : ∃ wRow, GvnPcInRow f base writer wRow := by
    cases preToW with
    | refl => exact ⟨0, midWAt ▸ gvn_entry_pc_in_row0 code⟩
    | tail _ rPrev _ _ edgePrev _ =>
      have inPrev := rPrev.run.functionRun.inFunction code.closed
      exact midWAt ▸ gvn_pc_in_row_of_coord code (code.closed.successor inPrev edgePrev)
  obtain ⟨wRow, wInRow⟩ := midWInRow
  have wRowBound : wRow < f.blocks.val.length := by
    obtain ⟨_, h, _, _⟩ := wInRow; exact (List.getElem?_eq_some_iff.mp h).1
  let wU32 : U32 := UScalar.ofNatCore wRow (by simpa only [UScalarTy.U32_numBits_eq] using wRowBound.trans rowsStrictFit)
  have wU32Val : wU32.val = wRow := UScalar.ofNatCore_val_eq ..
  have pathToW : Relation.ReflTransGen
      (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) 0#u32 wU32 :=
    gvn_pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
      entryIn rfl (midWAt ▸ wInRow) wU32Val preToW
  have armNoWrite : slot code.entry.params.val cond ∉ wArm := by
    intro hmem
    have atW := code.write_only_at checked codeFit writerSite
      (rPred.run.functionRun.inFunction code.closed) edgeArm hmem
    exact writerNeKarm (atW.symm.trans atArmPc)
  have regAtArm : sArm.frame.regs (slot code.entry.params.val cond) =
      sPred.frame.regs (slot code.entry.params.val cond) :=
    trArm.registers.registers.unchanged _ armNoWrite
  have regAtState : state.frame.regs (slot code.entry.params.val cond) =
      sArm.frame.regs (slot code.entry.params.val cond) := by
    refine gvn_pc_avoiding_preserves_slot sufAfterArm ?_
    intro sa sb wStep rA prA trA edgeA neKarm postSuf hmem
    have atW := code.write_only_at checked codeFit writerSite
      (rA.run.functionRun.inFunction code.closed) edgeA hmem
    have pathFromW : Relation.ReflTransGen
        (fun a b => BlockSuccessor g.succs.deref a b ∧ b ≠ karmU32) wU32 rowU32 :=
      gvn_pc_avoiding_to_block_path code karmU32Val karmLtF rowsStrictFit stepBlock
        (atW ▸ wInRow) wU32Val rowIn rowU32Val postSuf
    exact noAvoidPath (pathToW.trans pathFromW)
  -- Transfer from canonical `cond` back to `origCond` at `state` via `resolvedSound`
  have origScope : ReferenceValueInScope code origCond (blockPc f base row.val + old.instrs.val.length) := by
    obtain ⟨actualTerm, _, loweredTerm⟩ := code.terminator_at rowAt
    have loweredCopy := loweredTerm
    rw [oldTerm] at loweredCopy
    simp only [CoreToFullSsa.term] at loweredCopy
    cases hy : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val thenBb origThenArgs.val with
    | none => simp [hy] at loweredCopy
    | some yesEdge =>
      cases hn : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val elseBb origElseArgs.val with
      | none => simp [hy, hn] at loweredCopy
      | some noEdge =>
        simp only [hy, hn, Option.bind_some] at loweredCopy
        have termShape : actualTerm = .condBr (operand code.entry.params.val origCond) yesEdge noEdge :=
          (Option.some.inj loweredCopy).symm
        exact code.terminator_reads_scope checked codeFit edgesFit rowAt loweredTerm
          (by rw [termShape]; exact List.mem_cons_self)
  have origAlias := (resolvedSound.rewrite_operand hCondR).2
  have regOrigAtState : state.frame.regs (slot code.entry.params.val origCond) =
      state.frame.regs (slot code.entry.params.val cond) :=
    origAlias.sameValue walk.run (pcAt ▸ origScope)
  have sameRead : (operand code.entry.params.val origCond).read state.frame.regs =
      (operand code.entry.params.val cond).read sPred.frame.regs := by
    simp only [operand, Operand.read, regOrigAtState, regAtState, regAtArm]
  exact sameRead.trans condAtPred

end BeamcProofs.Opt.FullPassSound.Gvn
