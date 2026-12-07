/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3b (`TcoTailSteps.lean`):
  - `tco_charge_step`: target-only inserted `.RedsCheck 1#u32` (`rank 1 → 0`).
  - `tco_tail_step`: 1-to-1 lockstep for rewritten self-tail call `.TailCallDirect` → `.Jump header`.
-/
import BeamcProofs.Opt.Extracted.TcoStepCore

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted (TailRewrite)
open ProgramSimulation (SameProcess)
open InstDceFull (readArguments writeArguments)

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program p external = some source}
  {htgt : CoreToFullSsa.program q external = some target}

/-- Target-only step for the inserted `.RedsCheck 1#u32` before a rewritten self-tail jump
when `edit.charges = false` (`tcoRank` drops `1 → 0`). -/
theorem tco_charge_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {b : Nat} {origBlk relBlk rewBlk : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    (hb : edit.original.blocks.val[b]? = some origBlk)
    (hrelB : edit.relocated.blocks.val[env.targetBlock b]? = some relBlk)
    (hrewB : edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk)
    (htm : origBlk.term = .TailCallDirect edit.original.id args)
    (hch : edit.charges = false)
    (hsPt : s.frame.point = ⟨env.modAtom, env.srcPc b origBlk.instrs.val.length⟩)
    (htPt : t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) origBlk.instrs.val.length⟩)
    (hregs : env.BodyRegs b origBlk.instrs.val.length s.frame.regs t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  obtain ⟨relB', hrelB', _, hrelILen, _, hrelT⟩ := edit.blockRel b origBlk hb
  cases Option.some.inj (hrelB.symm.trans hrelB')
  obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite _ relBlk hrelB
  cases Option.some.inj (hrewB.symm.trans hrewB')
  have hrelTm : relBlk.term = .TailCallDirect edit.original.id args := by
    rw [htm] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT; exact hrelT.symm
  unfold TailRewrite at htr
  simp only [hrelTm, ↓reduceIte, hch, Bool.false_eq_true] at htr
  have hinsAt : rewBlk.instrs.val[origBlk.instrs.val.length]? = some (.RedsCheck 1#u32) := by
    rw [htr.2.2.2.2, List.getElem?_append_right (by omega), hrelILen, Nat.sub_self]; rfl
  obtain ⟨bcT, hoffT, hbcT, harrT, hbaseLe⟩ :=
    function_block_instr_at env.info.funcT env.rewEntry_head hrewB hinsAt
  simp only [CoreToFullSsa.instr, Option.some.injEq] at hbcT
  have hplacedT := env.info.placedT _ hoffT
  rw [harrT, ← hbcT] at hplacedT
  have hpcEq : env.base + (CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b) - env.base +
      origBlk.instrs.val.length) = env.tgtPc (env.targetBlock b) origBlk.instrs.val.length := by
    unfold tgtPc base at *; omega
  rw [hpcEq] at hplacedT
  have hcodeT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (.control (.checkReductions 1)) := by
    simp only [State.currentModule, htPt, hplacedT]; rfl
  have hstepT : FullSsa.step runtime target t =
      .next (Spec.charge runtime.sliceReds t.process.reds 1).1 (t.charge runtime 1).2.advance := by
    unfold FullSsa.step; rw [hcodeT]; simp [exec, execTerm, State.charge]
  have hrelNext : env.TcoRel s (t.charge runtime 1).2.advance := by
    refine ⟨.bodyAfterCharge b origBlk relBlk rewBlk args hb hrelB hrewB htm hch hsPt ?_ hregs hhS hhT hcS hcT,
      hstack, sameProcess_charge runtime hproc 0 1⟩
    simp only [State.charge, State.advance, State.atPc, htPt, tgtPc, Nat.add_assoc]
  have hrankDrop : env.tcoRank (t.charge runtime 1).2.advance s < env.tcoRank t s := by
    have hne1 := env.body_after_charge_pc_ne_base hb
    have hneBaseT : env.tgtPc (env.targetBlock b) origBlk.instrs.val.length ≠ env.base := by
      have hlt0 : 0 < env.targetBlock b := by
        unfold targetBlock; split
        · exact (List.getElem?_eq_some_iff.mp edit.origEntryAt).1
        · omega
      have hbound : env.targetBlock b ≤ edit.rewritten.blocks.val.length := by
        have := (List.getElem?_eq_some_iff.mp hrewB).1; omega
      have hgt := blockPc_strict_mono edit.rewritten env.base hlt0 hbound
      rw [blockPc_zero] at hgt; unfold tgtPc; omega
    have hptNext : (t.charge runtime 1).2.advance.frame.point =
        ⟨env.modAtom, env.tgtPc (env.targetBlock b) (origBlk.instrs.val.length + 1)⟩ := by
      simp only [State.charge, State.advance, State.atPc, htPt, tgtPc, Nat.add_assoc]
    have hnePt1 : (t.charge runtime 1).2.advance.frame.point ≠ ⟨env.modAtom, env.base⟩ := by
      rw [hptNext]; intro heq; exact hne1 (congrArg Point.pc heq)
    have hnePtT : t.frame.point ≠ ⟨env.modAtom, env.base⟩ := by
      rw [htPt]; intro heq; exact hneBaseT (congrArg Point.pc heq)
    have hnot2 : ¬ ∃ b' origBlk' args', edit.original.blocks.val[b']? = some origBlk' ∧
        origBlk'.term = .TailCallDirect edit.original.id args' ∧ edit.charges = false ∧
        (t.charge runtime 1).2.advance.frame.point =
          ⟨env.modAtom, env.tgtPc (env.targetBlock b') origBlk'.instrs.val.length⟩ := by
      rw [hptNext]
      rintro ⟨b', ob', a', hb', htm', hch', hpeq⟩
      exact env.body_after_charge_not_charge_pc hb htm hb' htm' hch' (congrArg Point.pc hpeq)
    have hyes : ∃ b' origBlk' args', edit.original.blocks.val[b']? = some origBlk' ∧
        origBlk'.term = .TailCallDirect edit.original.id args' ∧ edit.charges = false ∧
        t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b') origBlk'.instrs.val.length⟩ :=
      ⟨b, origBlk, args, hb, htm, hch, htPt⟩
    unfold tcoRank
    simp only [hnePt1, hnePtT, hnot2, hyes, ↓reduceIte]; omega
  exact TcoStepResult.of_stutter_next hstepT (charge_erase_eq runtime t.process.reds 1) hrelNext hrankDrop

/-- 1-to-1 lockstep for a rewritten self-tail call `.TailCallDirect edit.original.id args` →
`.Jump edit.header args` (both `charges = true` and `charges = false` after charge),
landing at `.body 0 0`. -/
theorem tco_tail_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {b : Nat} {origBlk relBlk rewBlk : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    (hb : edit.original.blocks.val[b]? = some origBlk)
    (hrelB : edit.relocated.blocks.val[env.targetBlock b]? = some relBlk)
    (hrewB : edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk)
    (htm : origBlk.term = .TailCallDirect edit.original.id args)
    (hsPt : s.frame.point = ⟨env.modAtom, env.srcPc b origBlk.instrs.val.length⟩)
    (htPt : t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) rewBlk.instrs.val.length⟩)
    (hregs : env.BodyRegs b origBlk.instrs.val.length s.frame.regs t.frame.regs)
    (_hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (_hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  obtain ⟨relB', hrelB', _, _, _, hrelT⟩ := edit.blockRel b origBlk hb
  cases Option.some.inj (hrelB.symm.trans hrelB')
  obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite _ relBlk hrelB
  cases Option.some.inj (hrewB.symm.trans hrewB')
  have hrelTm : relBlk.term = .TailCallDirect edit.original.id args := by
    rw [htm] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT; exact hrelT.symm
  unfold TailRewrite at htr
  simp only [hrelTm, ↓reduceIte] at htr
  have hrewTm : rewBlk.term = .Jump edit.header args := htr.2.2.2.1
  obtain ⟨tmS, hoffS, htmS, harrS, hbaseLeS⟩ :=
    function_block_term_at env.info.funcS env.origEntry_head hb
  obtain ⟨tmT, hoffT, htmT, harrT, hbaseLeT⟩ :=
    function_block_term_at env.info.funcT env.rewEntry_head hrewB
  have hplacedS := env.info.placedS _ hoffS
  have hplacedT := env.info.placedT _ hoffT
  rw [harrS] at hplacedS
  rw [harrT] at hplacedT
  have hcodeS : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control tmS) := by
    have hpcS : env.base + (CoreToFullSsa.blockPc edit.original env.base b - env.base + origBlk.instrs.val.length) =
        env.srcPc b origBlk.instrs.val.length := by unfold srcPc base at *; omega
    rw [hpcS] at hplacedS
    simp only [State.currentModule, hsPt, hplacedS]
  have hcodeT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (.control tmT) := by
    have hpcT : env.base + (CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b) - env.base + rewBlk.instrs.val.length) =
        env.tgtPc (env.targetBlock b) rewBlk.instrs.val.length := by unfold tgtPc base at *; omega
    rw [hpcT] at hplacedT
    simp only [State.currentModule, htPt, hplacedT]
  obtain ⟨rel0, hrel0, hrel0Par, _, _, _⟩ := edit.blockRel 0 edit.origEntry edit.origEntryAt
  obtain ⟨_, rew0, hrew0, htr0⟩ := edit.blockRewrite _ rel0 hrel0
  have hrew0Par : rew0.params = edit.origEntry.params := by
    have h1 : rew0.params = rel0.params := by
      unfold TailRewrite at htr0
      split at htr0
      · split at htr0
        · exact htr0.2.2.1
        · rw [htr0.2]
      · rw [htr0.2]
    exact h1.trans hrel0Par
  have hhdrAt : edit.rewritten.blocks.val[edit.header.val]? = some rew0 := by
    rw [edit.headerVal]; simpa using hrew0
  rw [hrewTm] at htmT
  simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hhdrAt, Option.bind_eq_bind,
    Option.bind_some, hrew0Par, Option.pure_def] at htmT
  split at htmT
  swap
  · simp at htmT
  rename_i hargsLenEq
  simp only [Option.bind_some, Option.some.injEq] at htmT
  subst tmT
  rw [htm] at htmS
  have hcalS : env.linkS.callee edit.original.id = some (edit.original, env.base) := by
    have hidFi : edit.original.id.val = fi.val := hpwf.idMatchesIndex fi.val edit.original edit.sourceFn
    cases hcS' : env.linkS.callee edit.original.id with
    | none => simp [CoreToFullSsa.term, hcS'] at htmS
    | some p0 =>
      rcases p0 with ⟨fS, pcS⟩
      rcases env.info.calleeRel edit.original.id fS pcS hcS' with ⟨_, rfl, rfl, _⟩ | ⟨hne, _, _⟩
      · rfl
      · exact absurd hidFi hne
  have hbounds : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length := fun u hu =>
    (hpwf.usesInBounds edit.original edit.sourceFn origBlk (List.mem_of_getElem? hb)).2 u (by simp [htm, tcoTermOperands, hu])
  have hdefs : ∀ u ∈ args.val, env.defUse.defined b origBlk.instrs.val.length u := fun u hu =>
    env.defUse.term_uses_def b origBlk u hb (by simp [htm, tcoTermOperands, hu])
  have hreadEq := env.bodyRegs_read_operands hregs hbounds hdefs
  cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
  | none =>
    have hstepT : FullSsa.step runtime target t = .stuck := by
      unfold FullSsa.step; rw [hcodeT]
      simp only [exec, execTerm, read_const_bool_true, ↓reduceIte, execEdge, zip_map_pair]
      have hnone := readArguments_none_of_mapM_none
        (edit.origEntry.params.val.map (CoreToFullSsa.slot env.entryT))
        (args.val.map (CoreToFullSsa.operand env.entryT))
        t.frame.regs (by simp [hargsLenEq]) hreadT
      unfold readArguments at hnone
      rw [hnone]
    exact TcoStepResult.of_stuck hstepT
  | some vals =>
    have hreadS : (args.val.map (CoreToFullSsa.operand env.entryS)).mapM (Operand.read s.frame.regs) = some vals :=
      hreadEq.trans hreadT
    have hvalsLen : vals.length = edit.origEntry.params.val.length := by
      have hml : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys → ys.length = xs.length := by
        intro α β f xs; induction xs with
        | nil => intro ys h; simp at h; cases h; rfl
        | cons x rest ih =>
          intro ys h
          simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨_, _, ws, hws, hyeq⟩ := h; cases hyeq; simp [ih hws]
      have := hml hreadT; simp at this; omega
    have hra := readArguments_zip_eq
      (edit.origEntry.params.val.map (CoreToFullSsa.slot env.entryT))
      (args.val.map (CoreToFullSsa.operand env.entryT))
      t.frame.regs vals (by simp [hargsLenEq]) hreadT
    let regsT' := writeArguments t.frame.regs
      ((edit.origEntry.params.val.map (CoreToFullSsa.slot env.entryT)).zip vals)
    set costT := if CoreToFullSsa.blockPc edit.rewritten env.base edit.header.val ≤ t.frame.point.pc then 1 else 0
    let tBase := (t.withRegs regsT').atPc (CoreToFullSsa.blockPc edit.rewritten env.base edit.header.val)
    let tNext : State World := { tBase with process := { t.process with reds := (Spec.charge runtime.sliceReds t.process.reds costT).2 } }
    have hstepT : FullSsa.step runtime target t =
        .next (Spec.charge runtime.sliceReds t.process.reds costT).1 tNext := by
      unfold FullSsa.step; rw [hcodeT]
      simp only [exec, execTerm, read_const_bool_true, ↓reduceIte, execEdge, zip_map_pair]
      unfold readArguments at hra
      rw [hra]
      simp only [jump_eq_charge, State.withRegs, regsT', writeArguments, tNext, tBase, costT, base]
    have hnodupS := hpwf.entryParamsNodup edit.original edit.origEntry edit.sourceFn edit.origEntryAt
    have hbodyRegs : env.BodyRegs 0 0 (fun slot => vals[slot]?) regsT' := by
      intro v _ hdef
      have hvMem := env.defUse.entry_def edit.origEntry edit.origEntryAt v hdef
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hvMem
      have hkAt : edit.origEntry.params.val[k]? = some v := by rw [List.getElem?_eq_getElem hkLt, hkEq]
      have hslS : CoreToFullSsa.slot env.entryS v = k := slot_entry_param hnodupS hkAt
      rw [hslS]
      exact (writeArguments_zip_slots hnodupS env.entryT hvalsLen.symm t.frame.regs k v hkAt).symm
    have hconv : edit.original.conv = .Boxed := hpwf.convBoxed edit.original edit.sourceFn
    have htmSEq : CoreToFullSsa.term edit.original env.base env.entryS (fun _ => none)
        (.TailCallDirect edit.original.id args) env.linkS =
        some (.callDirect env.base (args.val.map (CoreToFullSsa.operand env.entryS)) .tail) :=
      CoreToFullSsa.term_boxed_local_tail hcalS rfl hconv
        ((hpwf.entryParamLenEq edit.original edit.origEntry edit.sourceFn edit.origEntryAt).trans hargsLenEq)
    have htmSVal : tmS = .callDirect env.base (args.val.map (CoreToFullSsa.operand env.entryS)) .tail :=
      Option.some.inj (htmS.symm.trans htmSEq)
    subst htmSVal
    have hstepS : FullSsa.step runtime source s =
        .next (Spec.charge runtime.sliceReds s.process.reds 1).1
          { frame := ⟨⟨env.modAtom, env.base⟩, fun slot => vals[slot]?, [], none⟩
            stack := s.stack
            process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } } := by
      unfold FullSsa.step; rw [hcodeS]
      simp only [exec, execTerm, hreadS, callLocal, enterCall, TracedStep.prepend, List.append_nil,
        State.currentModule, hsPt, State.charge]
    have hrelNext : env.TcoRel
        { frame := ⟨⟨env.modAtom, env.base⟩, fun slot => vals[slot]?, [], none⟩
          stack := s.stack
          process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 } }
        tNext := by
      refine ⟨.body 0 0 edit.origEntry rel0 rew0 edit.origEntryAt
        (by simpa [targetBlock] using hrel0) (by simpa [targetBlock] using hrew0)
        (Nat.zero_le _) (by simp [srcPc, blockPc_zero]) ?_ hbodyRegs rfl hhT rfl hcT,
        hstack, sameProcess_charge runtime hproc 1 costT⟩
      simp only [tNext, tBase, State.atPc, State.withRegs, tgtPc, targetBlock, ↓reduceIte, Nat.add_zero, edit.headerVal]
      have : t.frame.point.modAtom = env.modAtom := by rw [htPt]
      rw [this]
    exact TcoStepResult.of_lockstep_next hstepS hstepT
      ((charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds costT).symm)
      hrelNext

/-! ### 3. Offset decomposition & `blockPc` helpers for external functions -/

theorem block_len_eq {g : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {b : ssa.SsaBlock} {ys : List Block}
    (h : CoreToFullSsa.block g base entry (fun _ => none) b link = some ys) :
    ys.length = b.instrs.val.length + 1 := by
  unfold CoreToFullSsa.block at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨body, hbody, _, _, hyeq⟩ := h
  cases hyeq
  have hml : ∀ {α β : Type} {f : α → Option β} {xs : List α} {zs : List β},
      xs.mapM f = some zs → zs.length = xs.length := by
    intro α β f xs; induction xs with
    | nil => intro zs hz; simp at hz; cases hz; rfl
    | cons x rest ih =>
      intro zs hz
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
      obtain ⟨_, _, ws, hws, hzeq⟩ := hz; cases hzeq; simp [ih hws]
  simp [hml hbody]

theorem function_off_cases {g : ssa.SsaFunction} {baseS baseT off : Nat}
    {arrS arrT : Array Block} {linkS linkT : CoreToFullSsa.Link}
    (hfS : CoreToFullSsa.function g baseS (fun _ => none) linkS = some arrS)
    (hfT : CoreToFullSsa.function g baseT (fun _ => none) linkT = some arrT)
    (hoffS : off < arrS.size) (hoffT : off < arrT.size) :
    ∃ (eb : ssa.SsaBlock) (blk : ssa.SsaBlock),
      g.blocks.val.head? = some eb ∧
      ((∃ (pos : Nat) (ins : ssa.SsaInstr),
        blk.instrs.val[pos]? = some ins ∧
        off + 1 < arrS.size ∧
        CoreToFullSsa.instr g baseS eb.params.val ins linkS = some (arrS[off]'hoffS) ∧
        CoreToFullSsa.instr g baseT eb.params.val ins linkT = some (arrT[off]'hoffT)) ∨
      (∃ (tmS tmT : Term),
        arrS[off]'hoffS = .control tmS ∧
        arrT[off]'hoffT = .control tmT ∧
        CoreToFullSsa.term g baseS eb.params.val (fun _ => none) blk.term linkS = some tmS ∧
        CoreToFullSsa.term g baseT eb.params.val (fun _ => none) blk.term linkT = some tmT)) := by
  unfold CoreToFullSsa.function at hfS hfT
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfS hfT
  obtain ⟨eb, heb, bsS, hbsS, hArrS⟩ := hfS
  obtain ⟨eb', heb', bsT, hbsT, hArrT⟩ := hfT
  cases hArrS; cases hArrT
  cases Option.some.inj (heb.symm.trans heb')
  have hgo : ∀ (blks : List ssa.SsaBlock) (xsS xsT : List (List Block)) (k : Nat),
      blks.mapM (fun b => CoreToFullSsa.block g baseS eb.params.val (fun _ => none) b linkS) = some xsS →
      blks.mapM (fun b => CoreToFullSsa.block g baseT eb.params.val (fun _ => none) b linkT) = some xsT →
      ∀ (hkS : k < xsS.flatten.length) (hkT : k < xsT.flatten.length),
      ∃ (blk : ssa.SsaBlock),
        (∃ (pos : Nat) (ins : ssa.SsaInstr),
          blk.instrs.val[pos]? = some ins ∧
          k + 1 < xsS.flatten.length ∧
          CoreToFullSsa.instr g baseS eb.params.val ins linkS = some (xsS.flatten[k]'hkS) ∧
          CoreToFullSsa.instr g baseT eb.params.val ins linkT = some (xsT.flatten[k]'hkT)) ∨
        (∃ (tmS tmT : Term),
          xsS.flatten[k]'hkS = .control tmS ∧
          xsT.flatten[k]'hkT = .control tmT ∧
          CoreToFullSsa.term g baseS eb.params.val (fun _ => none) blk.term linkS = some tmS ∧
          CoreToFullSsa.term g baseT eb.params.val (fun _ => none) blk.term linkT = some tmT) := by
    intro blks
    induction blks with
    | nil =>
      intro xsS xsT k hS _ hkS _
      simp at hS; subst hS; simp at hkS
    | cons b rest ih =>
      intro xsS xsT k hS hT hkS hkT
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS hT
      obtain ⟨yS, hyS, ysS, hysS, hxsS⟩ := hS; cases hxsS
      obtain ⟨yT, hyT, ysT, hysT, hxsT⟩ := hT; cases hxsT
      have hlenS := block_len_eq hyS
      have hlenT := block_len_eq hyT
      by_cases hlt : k < yS.length
      · have hltT : k < yT.length := by omega
        simp only [List.flatten_cons] at hkS hkT ⊢
        rw [List.getElem_append_left hlt, List.getElem_append_left hltT]
        unfold CoreToFullSsa.block at hyS hyT
        simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hyS hyT
        obtain ⟨bodyS, hbodyS, tmS, htmS, hyS'⟩ := hyS; cases hyS'
        obtain ⟨bodyT, hbodyT, tmT, htmT, hyT'⟩ := hyT; cases hyT'
        have hblS : bodyS.length = b.instrs.val.length := by
          have := hlenS; simp at this; exact this
        have hblT : bodyT.length = b.instrs.val.length := by
          have := hlenT; simp at this; exact this
        by_cases hpos : k < b.instrs.val.length
        · have hkBS : k < bodyS.length := by omega
          have hkBT : k < bodyT.length := by omega
          rw [List.getElem_append_left hkBS, List.getElem_append_left hkBT]
          have hmapGet : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (i : Nat),
              xs.mapM f = some ys → (hi : i < xs.length) → (hiy : i < ys.length) →
              f (xs[i]'hi) = some (ys[i]'hiy) := by
            intro α β f xs; induction xs with
            | nil => intro _ i _ hi; simp at hi
            | cons x rs ih' =>
              intro ys i hm hi hiy
              simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
              obtain ⟨v, hv, ws, hws, hyseq⟩ := hm; cases hyseq
              cases i with
              | zero => exact hv
              | succ j => exact ih' j hws (by simpa using hi) (by simpa using hiy)
          refine ⟨b, .inl ⟨k, b.instrs.val[k]'hpos, List.getElem?_eq_getElem hpos, ?_,
            hmapGet k hbodyS hpos hkBS, hmapGet k hbodyT hpos hkBT⟩⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hkS ⊢; omega
        · have hkeq : k = b.instrs.val.length := by simp at hlenS; omega
          refine ⟨b, .inr ⟨tmS, tmT, ?_, ?_, htmS, htmT⟩⟩
          · rw [List.getElem_append_right (by omega)]; simp [hkeq, hblS]
          · rw [List.getElem_append_right (by omega)]; simp [hkeq, hblT]
      · have hkS' : k - yS.length < ysS.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hkS; omega
        have hkT' : k - yT.length < ysT.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hkT; omega
        obtain ⟨blk, hres⟩ := ih ysS ysT (k - yS.length) hysS hysT hkS' (by omega)
        have hgetS : (yS :: ysS).flatten[k]'hkS = ysS.flatten[k - yS.length]'hkS' := by
          simp only [List.flatten_cons]; rw [List.getElem_append_right (by omega)]
        have hgetT : (yT :: ysT).flatten[k]'hkT = ysT.flatten[k - yS.length]'(by omega) := by
          simp only [List.flatten_cons]; rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hgetS, hgetT]
        refine ⟨blk, ?_⟩
        rcases hres with ⟨pos, ins, hins, hlt1, hiS, hiT⟩ | ⟨tmS, tmT, h1, h2, htS, htT⟩
        · exact .inl ⟨pos, ins, hins, by simp only [List.flatten_cons, List.length_append]; omega, hiS, hiT⟩
        · exact .inr ⟨tmS, tmT, h1, h2, htS, htT⟩
  have hkS : off < bsS.flatten.length := by simpa using hoffS
  have hkT : off < bsT.flatten.length := by simpa using hoffT
  obtain ⟨blk, hres⟩ := hgo g.blocks.val bsS bsT off hbsS hbsT hkS hkT
  refine ⟨eb, blk, heb, ?_⟩
  rcases hres with ⟨pos, ins, hins, hlt1, hiS, hiT⟩ | ⟨tmS, tmT, h1, h2, htS, htT⟩
  · exact .inl ⟨pos, ins, hins, by simpa using hlt1, by simpa using hiS, by simpa using hiT⟩
  · exact .inr ⟨tmS, tmT, by simpa using h1, by simpa using h2, htS, htT⟩

theorem blockPc_sub_base_eq (g : ssa.SsaFunction) (baseS baseT bi : Nat) :
    CoreToFullSsa.blockPc g baseT bi - baseT = CoreToFullSsa.blockPc g baseS bi - baseS := by
  have hgo : ∀ (blks : List ssa.SsaBlock) (a b : Nat),
      blks.foldl (fun pc blk => pc + blk.instrs.val.length + 1) a - a =
      blks.foldl (fun pc blk => pc + blk.instrs.val.length + 1) b - b := by
    intro blks; induction blks with
    | nil => intro a b; simp
    | cons x rest ih =>
      intro a b
      simp only [List.foldl_cons]
      have hgeA : a + x.instrs.val.length + 1 ≤
          rest.foldl (fun pc blk => pc + blk.instrs.val.length + 1) (a + x.instrs.val.length + 1) := by
        clear ih
        generalize a + x.instrs.val.length + 1 = c
        induction rest generalizing c with
        | nil => exact Nat.le_refl _
        | cons y rs ih' =>
          simp only [List.foldl_cons]
          exact Nat.le_trans (by omega) (ih' (c + y.instrs.val.length + 1))
      have hgeB : b + x.instrs.val.length + 1 ≤
          rest.foldl (fun pc blk => pc + blk.instrs.val.length + 1) (b + x.instrs.val.length + 1) := by
        clear ih hgeA
        generalize b + x.instrs.val.length + 1 = c
        induction rest generalizing c with
        | nil => exact Nat.le_refl _
        | cons y rs ih' =>
          simp only [List.foldl_cons]
          exact Nat.le_trans (by omega) (ih' (c + y.instrs.val.length + 1))
      have h1 := ih (a + x.instrs.val.length + 1) (b + x.instrs.val.length + 1)
      omega
  exact hgo (g.blocks.val.take bi) baseT baseS

theorem blockPc_lt_function_size {g : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block} {bi : Nat}
    (hf : CoreToFullSsa.function g base (fun _ => none) link = some arr)
    (hbi : g.blocks.val[bi]?.isSome = true) :
    CoreToFullSsa.blockPc g base bi - base < arr.size := by
  have hlt : bi < g.blocks.val.length := by
    cases h : g.blocks.val[bi]? with
    | none => simp [h] at hbi
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  unfold CoreToFullSsa.function at hf
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
  obtain ⟨eb, _, bs, hbs, hArr⟩ := hf
  cases hArr
  have hgo : ∀ (blks : List ssa.SsaBlock) (xs : List (List Block)) (b0 i : Nat),
      blks.mapM (fun blk => CoreToFullSsa.block g base eb.params.val (fun _ => none) blk link) = some xs →
      i < blks.length →
      (blks.take i).foldl (fun pc blk => pc + blk.instrs.val.length + 1) b0 - b0 < xs.flatten.length := by
    intro blks; induction blks with
    | nil => intro _ _ _ _ hi; simp at hi
    | cons blk rest ih =>
      intro xs b0 i hm hi
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨y, hy, ys, hys, hxseq⟩ := hm
      cases hxseq
      have hylen := block_len_eq hy
      cases i with
      | zero => simp [List.flatten_cons, hylen]
      | succ j =>
        simp only [List.take_succ_cons, List.foldl_cons, List.flatten_cons, List.length_append]
        have h1 := ih ys (b0 + blk.instrs.val.length + 1) j hys (by simpa using hi)
        have hge : b0 + blk.instrs.val.length + 1 ≤
            (rest.take j).foldl (fun pc b => pc + b.instrs.val.length + 1) (b0 + blk.instrs.val.length + 1) := by
          generalize b0 + blk.instrs.val.length + 1 = c
          generalize rest.take j = zs
          induction zs generalizing c with
          | nil => exact Nat.le_refl _
          | cons z rs ih' => simp only [List.foldl_cons]; exact Nat.le_trans (by omega) (ih' _)
        omega
  simpa [CoreToFullSsa.blockPc] using hgo g.blocks.val bs base bi hbs hlt

theorem blockPc_ge_base' (g : ssa.SsaFunction) (base bi : Nat) :
    base ≤ CoreToFullSsa.blockPc g base bi := by
  unfold CoreToFullSsa.blockPc
  generalize g.blocks.val.take bi = xs
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete
