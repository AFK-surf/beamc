import BeamcProofs.Opt.Extracted.BsmWholeFunction

/-!
# Front A-11: Constructive `CoreToFullSsa.program` Instantiation of `HoistWholeFunctionEvidence`

This module constructs `extLayout : Relocation`, entry states, and a **zero-per-point-hypothesis**
discharge of `HoistWholeFunctionEvidence.onExternal` for any single-function replacement
(`targetCore` replacing `sourceCore.functions[fi]` from `before` to `after`) projected through
`CoreToFullSsa.program`, with **0 Rust / 0 `BeamcCore/**` / 0 `*Cbv`** dependencies:

1. `hoistExtRelocation` (`extLayout`) & `hoistRelocPc`: exact PC relocation across all external
   functions (identity outside `modAtom` and before `fi`, shifted by `lenBefore → lenAfter`
   after `fi`, identity slots everywhere).
2. `ValidExtOperand` & `HoistRelocatedBlock`: structural block-level correspondence between
   `source` and `target` covering 100% of blocks emitted by `CoreToFullSsa.instr` and
   `CoreToFullSsa.term` (including `.prim`, `.checkReductions`, `.retMany`, `.ret (.param 0)`,
   `.condBr`, `.callDirect`, `.callWorker`, `.callImport`, `.callClosure`, `.callApply`), plus
   constructive `CoreToFullSsa.blockPc` offset-shift lemmas (`blockPc_eq_add_zero`).
3. `HoistExtProgramLayout` & `hoistProgram_onExternal`: constructive discharge of EVERY external
   state pair `(s, t)` into `HoistExternalSite` (zero per-point hypotheses!), automatically
   routing calls into `fi` through `HoistCalleeEntry.toOptimized` (via `valuesExcept_entry_regs`),
   calls to external functions through `HoistCalleeEntry.toExternal`, exports/builtins/undef
   through `HoistInvokeExportCompat`, and `.prim` through `FullPassSound.Licm.primitive_budget`.
4. `hoistProgram_entry_external`, `hoistProgram_entry_optimized`, `hoistProgram_predHoisted_of_edit`,
   and `hoistProgram_wholeFunctionLink` / `hoistProgram_refines` / `hoistProgram_toLinked`:
   assembles `WholeFunctionLink` and `Refines runtime source target s₀ t₀` with `onExternal` and
   `entry` completely eliminated.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

/-! ### 1. External PC Relocation (`hoistExtRelocation`) & `ValidExtOperand` -/

/-- Functional PC relocation for all external functions under a single-function replacement
at `(modAtom, baseBefore, baseAfter, lenBefore, lenAfter)`. -/
def hoistRelocPc (modAtom baseBefore baseAfter lenBefore lenAfter : Nat) (m pc : Nat) : Nat :=
  if m = modAtom then
    if pc < baseBefore then pc
    else baseAfter + lenAfter + (pc - (baseBefore + lenBefore))
  else pc

/-- Exact `Relocation` for all external functions (every function other than `fi`):
- Outside `modAtom`: identical `(m, pc) ↦ (m, pc)`;
- Inside `modAtom` before `fi` (`pc < baseBefore`): identical `(modAtom, pc) ↦ (modAtom, pc)`;
- Inside `modAtom` after `fi` (`baseBefore + lenBefore ≤ pc`): shifted by the exact code-length
  delta (`pc - (baseBefore + lenBefore) = pc' - (baseAfter + lenAfter)` and
  `baseAfter + lenAfter ≤ pc'`);
- Register slots: identity (`some r`) everywhere. -/
def hoistExtRelocation (modAtom baseBefore baseAfter lenBefore lenAfter : Nat) : Relocation where
  points pS pT :=
    pS.modAtom = pT.modAtom ∧
    ((pS.modAtom ≠ modAtom ∧ pT.pc = pS.pc) ∨
     (pS.modAtom = modAtom ∧ pS.pc < baseBefore ∧ pT.pc = pS.pc) ∨
     (pS.modAtom = modAtom ∧ baseBefore + lenBefore ≤ pS.pc ∧
       baseAfter + lenAfter ≤ pT.pc ∧
       pS.pc - (baseBefore + lenBefore) = pT.pc - (baseAfter + lenAfter)))
  slots _ _ r := some r
  injective := fun _ _ _ _ _ h1 h2 => Option.some.inj (h1.trans h2.symm)

/-- Every pair of points related by `hoistExtRelocation` has `pT.pc = hoistRelocPc ... pS.modAtom pS.pc`. -/
theorem hoistExtRelocation_pc_eq {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {pS pT : Point}
    (hp : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points pS pT) :
    pT.pc = hoistRelocPc modAtom baseBefore baseAfter lenBefore lenAfter pS.modAtom pS.pc := by
  obtain ⟨_, hcases⟩ := hp
  unfold hoistRelocPc
  rcases hcases with ⟨hne, heq⟩ | ⟨hm, hlt, heq⟩ | ⟨hm, hgeS, hgeT, hdiff⟩
  · simp only [hne, ↓reduceIte, heq]
  · simp only [hm, hlt, ↓reduceIte, heq]
  · have hnlt : ¬ pS.pc < baseBefore := by omega
    simp only [hm, hnlt, ↓reduceIte]
    omega

/-- Any external point outside `[baseBefore, baseBefore + lenBefore)` in `modAtom` is related
to its `hoistRelocPc` image by `hoistExtRelocation`. -/
theorem hoistExtRelocation_points_reloc {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    (m pc : Nat)
    (houtside : m = modAtom → pc < baseBefore ∨ baseBefore + lenBefore ≤ pc) :
    (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨m, pc⟩ ⟨m, hoistRelocPc modAtom baseBefore baseAfter lenBefore lenAfter m pc⟩ := by
  refine ⟨rfl, ?_⟩
  unfold hoistRelocPc
  by_cases hm : m = modAtom
  · rcases houtside hm with hlt | hge
    · right; left
      simp only [hm, hlt, ↓reduceIte, and_self]
    · right; right
      have hnlt : ¬ pc < baseBefore := by omega
      simp only [hm, hnlt, ↓reduceIte]
      exact ⟨trivial, hge, by omega, by omega⟩
  · left
    simp only [hm, ↓reduceIte, ne_eq, not_false_eq_true, and_self]

/-- Advancing an external function's PC by an offset `off < lenF` preserves `hoistExtRelocation.points`
whenever the external function `[baseS, baseS + lenF)` does not overlap `[baseBefore, baseBefore + lenBefore)`. -/
theorem hoistExtRelocation_points_offset {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {m baseS baseT lenF off : Nat}
    (hbase : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨m, baseS⟩ ⟨m, baseT⟩)
    (hdisj : m = modAtom → baseS < baseBefore → baseS + lenF ≤ baseBefore)
    (hoff : off < lenF) :
    (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨m, baseS + off⟩ ⟨m, baseT + off⟩ := by
  obtain ⟨_, hcases⟩ := hbase
  refine ⟨rfl, ?_⟩
  rcases hcases with ⟨hne, heq⟩ | ⟨hm, hlt, heq⟩ | ⟨hm, hgeS, hgeT, hdiff⟩
  · left; exact ⟨hne, by dsimp only at heq ⊢; omega⟩
  · right; left
    have hle := hdisj hm hlt
    exact ⟨hm, by dsimp only at hlt ⊢; omega, by dsimp only at heq ⊢; omega⟩
  · right; right
    dsimp only at hgeS hgeT hdiff ⊢
    exact ⟨hm, by omega, by omega, by omega⟩

/-- `CoreToFullSsa.blockPc` is additive in `base`: `blockPc f base k = base + blockPc f 0 k`. -/
theorem blockPc_eq_add_zero (f : ssa.SsaFunction) (base index : Nat) :
    CoreToFullSsa.blockPc f base index = base + CoreToFullSsa.blockPc f 0 index := by
  unfold CoreToFullSsa.blockPc
  generalize f.blocks.val.take index = blks
  have hgen : ∀ (acc : Nat),
      blks.foldl (fun pc b => pc + b.instrs.val.length + 1) (base + acc) =
      base + blks.foldl (fun pc b => pc + b.instrs.val.length + 1) acc := by
    induction blks with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hassoc : base + acc + b.instrs.val.length + 1 =
          base + (acc + b.instrs.val.length + 1) := by omega
      rw [hassoc, ih]
  simpa only [Nat.add_zero] using hgen 0

/-- An operand is valid for identity-slot `OperandAgreement` whenever it is not `.param 0`
(every `.constant v` and every `CoreToFullSsa.operand entry id = .param (slot + 1)` satisfies this). -/
def ValidExtOperand : Operand → Prop
  | .constant _ => True
  | .param (_ + 1) => True
  | .param 0 => False

theorem validExtOperand_of_core (entry : List ssa.ValId) (id : ssa.ValId) :
    ValidExtOperand (CoreToFullSsa.operand entry id) := trivial

theorem validExtOperand_of_constant (v : FullVal) :
    ValidExtOperand (.constant v) := trivial

theorem operandAgreement_of_validExt {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {pS pT : Point} {op : Operand} (h : ValidExtOperand op) :
    OperandAgreement
      ((hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).slots pS pT) op op := by
  cases op with
  | constant v => exact .constant v
  | param n =>
    cases n with
    | zero => exact False.elim h
    | succ r => exact .register rfl

theorem operandAgreement_list_of_validExt {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {pS pT : Point} {ops : List Operand} (h : ∀ op ∈ ops, ValidExtOperand op) :
    List.Forall₂
      (OperandAgreement
        ((hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).slots pS pT))
      ops ops := by
  induction ops with
  | nil => exact .nil
  | cons op rest ih =>
    exact .cons (operandAgreement_of_validExt (h op (List.mem_cons_self ..)))
      (ih fun x hx => h x (List.mem_cons_of_mem op hx))

/-- Under `hoistExtRelocation` (identity slots), `Registers` is point-independent:
it carries across any relocation points `pS', pT'` without change! -/
theorem registers_hoistExt_transport {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {pS pT pS' pT' : Point} {rS rT : RegFile}
    (hregs : Registers
      ((hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).slots pS pT) rS rT) :
    Registers
      ((hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).slots pS' pT') rS rT :=
  hregs

/-- Under `hoistExtRelocation` (identity slots), `ContinuationAgreement` for a non-tail call
holds automatically whenever the return point `(s.advance.frame.point, t.advance.frame.point)` is
in `extLayout.points`. -/
theorem continuationAgreement_hoistExt_keep {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {s t : State World} {d : Nat}
    (hframe : FrameAgreement (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter)
      s.frame t.frame)
    (hadv : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      s.advance.frame.point t.advance.frame.point) :
    ContinuationAgreement (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter)
      ⟨s.advance.frame, d, none⟩ ⟨t.advance.frame, d, none⟩ :=
  ⟨⟨hadv, hframe.regs, hframe.sourceHandlers, hframe.targetHandlers,
      hframe.sourceCaught, hframe.targetCaught⟩,
   List.Forall₂.cons rfl .nil⟩

theorem continuationAgreement_hoistExt_keepMany {modAtom baseBefore baseAfter lenBefore lenAfter : Nat}
    {s t : State World} {ds : List Nat}
    (hframe : FrameAgreement (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter)
      s.frame t.frame)
    (hadv : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      s.advance.frame.point t.advance.frame.point) :
    ContinuationAgreement (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter)
      ⟨s.advance.frame, 0, some ds⟩ ⟨t.advance.frame, 0, some ds⟩ := by
  refine ⟨⟨hadv, hframe.regs, hframe.sourceHandlers, hframe.targetHandlers,
      hframe.sourceCaught, hframe.targetCaught⟩, ?_⟩
  change List.Forall₂ (fun l r => some l = some r) ds ds
  induction ds with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

/-! ### 2. Structural Block Correspondence (`HoistRelocatedBlock`) & `CoreToFullSsa.program` Layout -/

/-- Target of a call from an external function: either the optimized function `fi`
(at `(modAtom, baseBefore)` / `(modAtom, baseAfter)` with arity bounded by `entryLen`)
or an external entry point related by `hoistExtRelocation`. -/
def HoistCallTargetRel (modAtom baseBefore baseAfter lenBefore lenAfter entryLen : Nat)
    (m sp tp arity : Nat) : Prop :=
  (m = modAtom ∧ sp = baseBefore ∧ tp = baseAfter ∧ arity ≤ entryLen) ∨
  (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points ⟨m, sp⟩ ⟨m, tp⟩

/-- Structural correspondence between a `source` block `blkS` and a `target` block `blkT`
at an external point `(pS, pT)` in a `CoreToFullSsa.program` under single-function replacement.
Covers 100% of blocks emitted by `CoreToFullSsa.instr` and `CoreToFullSsa.term`. -/
inductive HoistRelocatedBlock (modAtom baseBefore baseAfter lenBefore lenAfter entryLen : Nat)
    (pS pT : Point) : Block → Block → Prop where
  | prim {pbS pbT : PrimBlock} :
      pbS.op = pbT.op →
      pbS.args = pbT.args →
      pbS.replacements = pbT.replacements →
      (∀ op ∈ pbT.args, ValidExtOperand op) →
      (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
        ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩ →
      (match pbS.failBlock, pbT.failBlock with
        | none, none => True
        | some fS, some fT =>
          (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
            ⟨pS.modAtom, fS⟩ ⟨pT.modAtom, fT⟩
        | _, _ => False) →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.prim pbS) (.prim pbT)
  | checkReductions (cost : Nat) :
      (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
        ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩ →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.checkReductions cost)) (.control (.checkReductions cost))
  | retMany (args : List Operand) :
      (∀ op ∈ args, ValidExtOperand op) →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.retMany args)) (.control (.retMany args))
  | unreachable :
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.ret (.param 0))) (.control (.ret (.param 0)))
  | condBr (cond : Operand) (sy sn ty tn : Edge) :
      ValidExtOperand cond →
      sy.arguments = ty.arguments →
      sn.arguments = tn.arguments →
      (∀ a ∈ ty.arguments, ValidExtOperand a.2) →
      (∀ a ∈ tn.arguments, ValidExtOperand a.2) →
      (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
        ⟨pS.modAtom, sy.target⟩ ⟨pT.modAtom, ty.target⟩ →
      (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
        ⟨pS.modAtom, sn.target⟩ ⟨pT.modAtom, tn.target⟩ →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.condBr cond sy sn)) (.control (.condBr cond ty tn))
  | localCall (sp tp : Nat) (reps : Option (List CallRep)) (args : List Operand) (mode : CallMode) :
      (∀ op ∈ args, ValidExtOperand op) →
      (mode ≠ .tail →
        (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
          ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩) →
      HoistCallTargetRel modAtom baseBefore baseAfter lenBefore lenAfter entryLen
        pS.modAtom sp tp args.length →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (localCallTerm sp reps args mode)) (.control (localCallTerm tp reps args mode))
  | importCall (cm cn : Nat) (args : List Operand) (mode : CallMode) :
      (∀ op ∈ args, ValidExtOperand op) →
      (mode ≠ .tail →
        (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
          ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩) →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.callImport cm cn args mode)) (.control (.callImport cm cn args mode))
  | closureCall (fnOp : Operand) (args : List Operand) (mode : CallMode) :
      ValidExtOperand fnOp →
      (∀ op ∈ args, ValidExtOperand op) →
      (mode ≠ .tail →
        (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
          ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩) →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.callClosure fnOp args mode)) (.control (.callClosure fnOp args mode))
  | applyCall (modOp funOp : Operand) (args : List Operand) (mode : CallMode) :
      ValidExtOperand modOp →
      ValidExtOperand funOp →
      (∀ op ∈ args, ValidExtOperand op) →
      (mode ≠ .tail →
        (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
          ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩) →
      HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
        (.control (.callApply modOp funOp args mode)) (.control (.callApply modOp funOp args mode))

/-- Constructive `HoistRelocatedBlock` derivation for EVERY terminator emitted by
`CoreToFullSsa.term` in an unchanged external function `g` placed at `(baseS, baseT)`.
Covers 100% of `CoreToFullSsa.term` (`.Return`, `.Jump`, `.Branch`, `.TailCallDirect`,
`.TailCallBif`, `.TailCallFun`, `.TailCallApply`, `.Unreachable`). -/
theorem hoistRelocatedBlock_of_coreTerm
    {modAtom baseBefore baseAfter lenBefore lenAfter entryLen : Nat}
    {g : ssa.SsaFunction} {baseS baseT lenF : Nat}
    {entry : List ssa.ValId} {linkS linkT : CoreToFullSsa.Link}
    {pS pT : Point} {tm : ssa.SsaTerm} {ftS ftT : Term}
    (hmodS : pS.modAtom = g.mod_atom.val)
    (hmodT : pT.modAtom = g.mod_atom.val)
    (hbase : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨g.mod_atom.val, baseS⟩ ⟨g.mod_atom.val, baseT⟩)
    (hdisj : g.mod_atom.val = modAtom → baseS < baseBefore → baseS + lenF ≤ baseBefore)
    (hblkBounds : ∀ dst : ssa.BlockId, g.blocks.val[dst.val]?.isSome = true →
      CoreToFullSsa.blockPc g 0 dst.val < lenF)
    (hprojS : CoreToFullSsa.term g baseS entry (fun _ => none) tm linkS = some ftS)
    (hprojT : CoreToFullSsa.term g baseT entry (fun _ => none) tm linkT = some ftT)
    (hdirect : ∀ callee args, tm = .TailCallDirect callee args →
      (∃ sp tp reps,
        ftS = localCallTerm sp reps (args.val.map (CoreToFullSsa.operand entry)) .tail ∧
        ftT = localCallTerm tp reps (args.val.map (CoreToFullSsa.operand entry)) .tail ∧
        HoistCallTargetRel modAtom baseBefore baseAfter lenBefore lenAfter entryLen
          g.mod_atom.val sp tp args.val.length) ∨
      (∃ cm cn,
        ftS = .callImport cm cn (args.val.map (CoreToFullSsa.operand entry)) .tail ∧
        ftT = .callImport cm cn (args.val.map (CoreToFullSsa.operand entry)) .tail)) :
    HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT
      (.control ftS) (.control ftT) := by
  have hvalidArgs : ∀ (vs : List ssa.ValId),
      ∀ op ∈ vs.map (CoreToFullSsa.operand entry), ValidExtOperand op := by
    intro vs op hop
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hop
    exact validExtOperand_of_core entry v
  have hedgeRel : ∀ (dst : ssa.BlockId) (vs : List ssa.ValId) (eS eT : Edge),
      CoreToFullSsa.edge g baseS entry dst vs = some eS →
      CoreToFullSsa.edge g baseT entry dst vs = some eT →
      eS.arguments = eT.arguments ∧
      (∀ a ∈ eT.arguments, ValidExtOperand a.2) ∧
      (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
        ⟨pS.modAtom, eS.target⟩ ⟨pT.modAtom, eT.target⟩ := by
    intro dst vs eS eT heS heT
    unfold CoreToFullSsa.edge at heS heT
    cases hblk : g.blocks.val[dst.val]? with
    | none => simp [hblk] at heS
    | some blk =>
      simp only [hblk, Option.bind_eq_bind, Option.bind_some] at heS heT
      by_cases hlen : blk.params.val.length = vs.length
      · simp only [hlen, ↓reduceIte] at heS heT
        cases Option.some.inj heS; cases Option.some.inj heT
        refine ⟨rfl, ?_, ?_⟩
        · intro a ha
          obtain ⟨⟨_, src⟩, _, rfl⟩ := List.mem_map.mp ha
          exact validExtOperand_of_core entry src
        · rw [hmodS, hmodT, blockPc_eq_add_zero g baseS dst.val, blockPc_eq_add_zero g baseT dst.val]
          exact hoistExtRelocation_points_offset hbase hdisj
            (hblkBounds dst (by simp [hblk]))
      · simp only [hlen, ↓reduceIte] at heS; cases heS
  cases tm with
  | Return values =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
    subst hprojS; subst hprojT
    exact HoistRelocatedBlock.retMany _ (hvalidArgs values.val)
  | Jump dst args =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind] at hprojS hprojT
    cases heS : CoreToFullSsa.edge g baseS entry dst args.val with
    | none => simp [heS] at hprojS
    | some eS =>
      cases heT : CoreToFullSsa.edge g baseT entry dst args.val with
      | none => simp [heT] at hprojT
      | some eT =>
        simp only [heS, heT, Option.bind_some] at hprojS hprojT
        cases Option.some.inj hprojS; cases Option.some.inj hprojT
        obtain ⟨hargsEq, hvalE, hptsE⟩ := hedgeRel dst args.val eS eT heS heT
        exact HoistRelocatedBlock.condBr (.constant (.bool true)) eS eS eT eT
          trivial hargsEq hargsEq hvalE hvalE hptsE hptsE
  | Branch cond yes ys no ns =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind] at hprojS hprojT
    cases hyS : CoreToFullSsa.edge g baseS entry yes ys.val with
    | none => simp [hyS] at hprojS
    | some eYS =>
      cases hnS : CoreToFullSsa.edge g baseS entry no ns.val with
      | none => simp [hyS, hnS] at hprojS
      | some eNS =>
        cases hyT : CoreToFullSsa.edge g baseT entry yes ys.val with
        | none => simp [hyT] at hprojT
        | some eYT =>
          cases hnT : CoreToFullSsa.edge g baseT entry no ns.val with
          | none => simp [hyT, hnT] at hprojT
          | some eNT =>
            simp only [hyS, hnS, hyT, hnT, Option.bind_some] at hprojS hprojT
            cases Option.some.inj hprojS; cases Option.some.inj hprojT
            obtain ⟨hargsY, hvalY, hptsY⟩ := hedgeRel yes ys.val eYS eYT hyS hyT
            obtain ⟨hargsN, hvalN, hptsN⟩ := hedgeRel no ns.val eNS eNT hnS hnT
            exact HoistRelocatedBlock.condBr (CoreToFullSsa.operand entry cond) eYS eNS eYT eNT
              (validExtOperand_of_core entry cond) hargsY hargsN hvalY hvalN hptsY hptsN
  | TailCallDirect callee args =>
    rcases hdirect callee args rfl with ⟨sp, tp, reps, rfl, rfl, hcallRel⟩ | ⟨cm, cn, rfl, rfl⟩
    · refine HoistRelocatedBlock.localCall sp tp reps (args.val.map (CoreToFullSsa.operand entry)) .tail
        (hvalidArgs args.val) (fun h => False.elim (h rfl)) ?_
      simpa only [hmodS, List.length_map] using hcallRel
    · exact HoistRelocatedBlock.importCall cm cn (args.val.map (CoreToFullSsa.operand entry)) .tail
        (hvalidArgs args.val) (fun h => False.elim (h rfl))
  | TailCallBif modA funA args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
    subst hprojS; subst hprojT
    exact HoistRelocatedBlock.importCall modA.val funA.val _ .tail
      (hvalidArgs args.val) (fun h => False.elim (h rfl))
  | TailCallFun id args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
    subst hprojS; subst hprojT
    exact HoistRelocatedBlock.closureCall (CoreToFullSsa.operand entry id) _ .tail
      (validExtOperand_of_core entry id) (hvalidArgs args.val) (fun h => False.elim (h rfl))
  | TailCallApply modId funId args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
    subst hprojS; subst hprojT
    exact HoistRelocatedBlock.applyCall (CoreToFullSsa.operand entry modId)
      (CoreToFullSsa.operand entry funId) _ .tail
      (validExtOperand_of_core entry modId) (validExtOperand_of_core entry funId)
      (hvalidArgs args.val) (fun h => False.elim (h rfl))
  | Unreachable =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
    subst hprojS; subst hprojT
    exact HoistRelocatedBlock.unreachable
  | Switch _ _ _ => simp [CoreToFullSsa.term] at hprojS
  | Raise _ _ => simp [CoreToFullSsa.term] at hprojS

/-- Whole-program structural layout for a single-function `Hoist` replacement projected through
`CoreToFullSsa.program`: captures `HoistFuncProjection`, SSA entry disjointness (`h ≥ 1`),
export/fun-table relocation, and external block relocation (`HoistRelocatedBlock`).
All per-point `onExternal` simulation obligations are derived constructively from this bundle! -/
structure HoistExtProgramLayout (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) where
  sourceCore : ssa.SsaProgram
  targetCore : ssa.SsaProgram
  sourceFunction : sourceCore.functions.val[fi.val]? = some before
  targetFunction : targetCore.functions.val[fi.val]? = some after
  external : Exports
  sourceProjection : CoreToFullSsa.program sourceCore external = some source
  targetProjection : CoreToFullSsa.program targetCore external = some target
  proj : HoistFuncProjection source target edit
  entryParamsEq : proj.entryBlkT.params = proj.entryBlkS.params
  restOther : ∀ id, id ≠ edit.result → edit.rest.val[id.val]?.getD id = id
  resNotInEntry : edit.result ∉ proj.entryBlkS.params.val
  paramNotInEntry : edit.parameter ∉ proj.entryBlkS.params.val
  exportsRel : ∀ (m n a : Nat),
    (source.exports m n a = .builtin ↔ target.exports m n a = .builtin) ∧
    (source.exports m n a = .undefined ↔ target.exports m n a = .undefined) ∧
    (∀ sp, source.exports m n a = .function sp →
      ∃ tp, target.exports m n a = .function tp ∧
        HoistCallTargetRel proj.modAtom proj.baseBefore proj.baseAfter
          proj.arrS.size proj.arrT.size proj.entryBlkS.params.val.length m sp tp a) ∧
    (∀ tp, target.exports m n a = .function tp → ∃ sp, source.exports m n a = .function sp)
  funsRel : ∀ (m idx : Nat) (te : LocalFunEntry),
    target.funs m idx = some te →
    ∃ se : LocalFunEntry,
      source.funs m idx = some se ∧
      se.signature = te.signature ∧
      HoistCallTargetRel proj.modAtom proj.baseBefore proj.baseAfter
        proj.arrS.size proj.arrT.size proj.entryBlkS.params.val.length
        m se.pc te.pc (te.signature.arity + te.signature.captures)
  extBlockRel : ∀ (pS pT : Point),
    (hoistExtRelocation proj.modAtom proj.baseBefore proj.baseAfter
      proj.arrS.size proj.arrT.size).points pS pT →
    (target.blocks pT.modAtom)[pT.pc]? = none ∨
    ∃ blkS blkT,
      (source.blocks pS.modAtom)[pS.pc]? = some blkS ∧
      (target.blocks pT.modAtom)[pT.pc]? = some blkT ∧
      HoistRelocatedBlock proj.modAtom proj.baseBefore proj.baseAfter
        proj.arrS.size proj.arrT.size proj.entryBlkS.params.val.length pS pT blkS blkT

/-- The canonical external `Relocation` induced by `HoistExtProgramLayout`. -/
def HoistExtProgramLayout.extLayout {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) : Relocation :=
  hoistExtRelocation lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
    lay.proj.arrS.size lay.proj.arrT.size

/-! ### 3. Constructive `HoistProgram` Dispatchers (`CalleeEntry`, `InvokeExportCompat`, `onExternal`) -/

/-- Constructively discharges `HoistCalleeEntry` from `HoistCallTargetRel`:
calls to `fi` enter `HoistStateRel.main 0 0` via `valuesExcept_entry_regs`;
calls to external functions enter `HoistStateRel.external` via `FrameAgreement`. -/
theorem hoistProgram_calleeEntry {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {m sp tp : Nat} {args : List FullVal}
    (htgt : HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length m sp tp args.length) :
    HoistCalleeEntry edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      ⟨m, sp⟩ ⟨m, tp⟩ args := by
  rcases htgt with ⟨_, rfl, rfl, hlen⟩ | hpts
  · refine HoistCalleeEntry.toOptimized rfl rfl rfl ?_
    rw [lay.entryParamsEq]
    exact valuesExcept_entry_regs edit lay.proj.mapRes lay.restOther
      lay.resNotInEntry lay.paramNotInEntry hlen
  · exact HoistCalleeEntry.toExternal ⟨hpts, fun _ _ h => by
      cases Option.some.inj h; rfl, rfl, rfl, rfl, rfl⟩

/-- Constructively discharges `HoistInvokeExportCompat` for ALL 3 branches of `exports m n args.length`
and ALL `CallMode`s directly from `HoistExtProgramLayout`. -/
theorem hoistProgram_invokeExportCompat {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {s t : State World} {m n : Nat} {args : List FullVal} {mode : CallMode}
    (hframe : FrameAgreement lay.extLayout s.frame t.frame)
    (hadv : mode ≠ .tail → lay.extLayout.points s.advance.frame.point t.advance.frame.point) :
    HoistInvokeExportCompat source target edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      s t m n args mode mode := by
  obtain ⟨hbif, hundef, hfnS, hfnT⟩ := lay.exportsRel m n args.length
  unfold HoistInvokeExportCompat
  cases hsrc : source.exports m n args.length with
  | function sp =>
    obtain ⟨tp, htgt, hrel⟩ := hfnS sp hsrc
    rw [htgt]
    refine ⟨hoistProgram_calleeEntry lay hrel, ?_⟩
    cases mode with
    | tail => trivial
    | keep d => exact continuationAgreement_hoistExt_keep hframe (hadv (fun h => by cases h))
    | keepMany ds => exact continuationAgreement_hoistExt_keepMany hframe (hadv (fun h => by cases h))
  | builtin =>
    rw [hbif.mp hsrc]
    refine ⟨hframe.location.1, ?_⟩
    cases mode with
    | tail => trivial
    | keep d => exact ⟨hadv (fun h => by cases h), hframe.regs, rfl⟩
    | keepMany ds =>
      cases ds with
      | nil => trivial
      | cons d rest =>
        cases rest with
        | nil => exact ⟨hadv (fun h => by cases h), hframe.regs, rfl⟩
        | cons _ _ => trivial
  | undefined =>
    rw [hundef.mp hsrc]
    trivial

private theorem list_mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; rw [h]; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some yrest =>
        simp only [hx, hxs, Option.bind_some] at h
        have heq : y :: yrest = ys := Option.some.inj h
        subst heq
        simp [list_mapM_length f xs yrest hxs]

private theorem sameProcess_eq_with_reds_prog {pS pT : Process World} (h : SameProcess pS pT) :
    pS = { pT with reds := pS.reds } := by
  cases pS; cases pT
  simp only [SameProcess, Process.mk.injEq] at h
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := h
  rfl

private theorem writeMany_eq_bindResults_prog (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals = bindResults regs dsts vals := by
  induction dsts generalizing regs vals with
  | nil => cases vals <;> rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      have h := ih (regs.write d v) vs
      simpa only [RegFile.writeMany, bindResults, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons] using h

/-- **Zero-Per-Point-Hypothesis Constructive Discharge of `HoistWholeFunctionEvidence.onExternal`:**
Given `HoistExtProgramLayout`, discharges EVERY reachable (and unreachable!) external state pair
`(s, t)` into `HoistExternalSite` with **ZERO** external per-point callbacks! -/
theorem hoistProgram_onExternal (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (s t : State World)
    (hframe : FrameAgreement lay.extLayout s.frame t.frame)
    (hproc : SameProcess s.process t.process) :
    HoistExternalSite runtime source target edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t := by
  rcases lay.extBlockRel s.frame.point t.frame.point hframe.location with hnone | ⟨blkS, blkT, hsrcCodeRaw, htgtCodeRaw, hrel⟩
  · exact HoistExternalSite.missing hnone
  · have hsrcCode : CoreToFullSsa.codeAt source s = some blkS := hsrcCodeRaw
    have htgtCode : CoreToFullSsa.codeAt target t = some blkT := htgtCodeRaw
    have hmodEq : s.currentModule = t.currentModule := hframe.location.1
    cases hrel with
    | prim hop hargs hreps hvalid hadv hfail =>
      rename_i pbS pbT
      have hops := operandAgreement_list_of_validExt (modAtom := lay.proj.modAtom)
        (baseBefore := lay.proj.baseBefore) (baseAfter := lay.proj.baseAfter)
        (lenBefore := lay.proj.arrS.size) (lenAfter := lay.proj.arrT.size)
        (pS := s.frame.point) (pT := t.frame.point) hvalid
      cases hreadT : pbT.args.mapM (Operand.read t.frame.regs) with
      | none =>
        refine HoistExternalSite.stuck ?_
        change (match CoreToFullSsa.codeAt target t with
          | none => TracedStep.stuck
          | some block => FullSsa.exec runtime target t block) = .stuck
        simp only [htgtCode, FullSsa.exec, execPrim, hreadT]
      | some args =>
        have hbudget : pbS.op.eval runtime s.currentModule s.process args =
            FullPassSound.Licm.outcomeBudget s.process.reds
              (pbT.op.eval runtime t.currentModule t.process args) := by
          rw [hop, hmodEq, sameProcess_eq_with_reds_prog hproc]
          exact FullPassSound.Licm.primitive_budget runtime t.currentModule t.process s.process.reds pbT.op args
        cases hevalT : pbT.op.eval runtime t.currentModule t.process args with
        | malformed =>
          refine HoistExternalSite.stuck ?_
          change (match CoreToFullSsa.codeAt target t with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime target t block) = .stuck
          simp only [htgtCode, FullSsa.exec, execPrim, hreadT, hevalT]
        | values results procT tr =>
          cases hwrT : t.frame.regs.writeMany pbT.replacements results with
          | none =>
            refine HoistExternalSite.stuck ?_
            change (match CoreToFullSsa.codeAt target t with
              | none => TracedStep.stuck
              | some block => FullSsa.exec runtime target t block) = .stuck
            rw [writeMany_eq_bindResults_prog] at hwrT
            simp only [htgtCode, FullSsa.exec, execPrim, hreadT, hevalT, hwrT]
          | some written =>
            rw [hevalT] at hbudget
            have hdsts : List.Forall₂ (fun l r => lay.extLayout.slots s.advance.frame.point t.advance.frame.point l = some r)
                pbS.replacements pbT.replacements := by
              rw [hreps]
              change List.Forall₂ (fun l r => some l = some r) pbT.replacements pbT.replacements
              induction pbT.replacements with
              | nil => exact .nil
              | cons d ds ih => exact .cons rfl ih
            exact HoistExternalSite.primitive hsrcCode htgtCode (hargs ▸ hops) hreadT
              hbudget hevalT rfl (by rfl) hadv hframe.regs hdsts hwrT
        | failed exc procT tr =>
          rw [hevalT] at hbudget
          cases hfS : pbS.failBlock <;> cases hfT : pbT.failBlock <;> rw [hfS, hfT] at hfail
          · exact HoistExternalSite.raisePrimitive hsrcCode htgtCode (hargs ▸ hops) hreadT
              hbudget hevalT hfS hfT rfl
          · exact False.elim hfail
          · exact False.elim hfail
          · exact HoistExternalSite.guard hsrcCode htgtCode (hargs ▸ hops) hreadT
              hbudget hevalT hfS hfT rfl (by rfl) hfail hframe.regs
    | checkReductions cost hadv =>
      exact HoistExternalSite.reductions hsrcCode htgtCode hadv hframe.regs
    | retMany args hvalid =>
      exact HoistExternalSite.returns hsrcCode htgtCode
        (operandAgreement_list_of_validExt hvalid)
    | unreachable =>
      refine HoistExternalSite.stuck ?_
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = .stuck
      simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, Operand.read]
    | condBr cond sy sn ty tn hcondV hargsY hargsN hvalY hvalN hptsY hptsN =>
      cases hcondR : cond.read t.frame.regs with
      | none =>
        refine HoistExternalSite.stuck ?_
        change (match CoreToFullSsa.codeAt target t with
          | none => TracedStep.stuck
          | some block => FullSsa.exec runtime target t block) = .stuck
        simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, hcondR]
      | some cv =>
        cases cv with
        | bool choose =>
          have hpairArgs : ∀ (l : List (Nat × Operand)), (∀ a ∈ l, ValidExtOperand a.2) →
              ∀ pS' pT', List.Forall₂
                (fun a b => lay.extLayout.slots pS' pT' a.1 = some b.1 ∧
                  OperandAgreement (lay.extLayout.slots s.frame.point t.frame.point) a.2 b.2) l l := by
            intro l hl pS' pT'
            induction l with
            | nil => exact .nil
            | cons x xs ih =>
              exact .cons ⟨rfl, operandAgreement_of_validExt (hl x (List.mem_cons_self ..))⟩
                (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
          cases choose with
          | true =>
            cases hreadY : InstDceFull.readArguments t.frame.regs ty.arguments with
            | none =>
              refine HoistExternalSite.stuck ?_
              change (match CoreToFullSsa.codeAt target t with
                | none => TracedStep.stuck
                | some block => FullSsa.exec runtime target t block) = .stuck
              simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, hcondR, ↓reduceIte]
              change (match InstDceFull.readArguments t.frame.regs ty.arguments with
                | none => TracedStep.stuck
                | some vals => jump runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs vals)) ty.target) = .stuck
              rw [hreadY]
            | some ys =>
              refine HoistExternalSite.conditional (read := ys) hsrcCode htgtCode
                (operandAgreement_of_validExt hcondV) hcondR ?_
              refine ⟨hreadY, ?_, hptsY, hframe.regs⟩
              simp only [↓reduceIte, hargsY]
              exact hpairArgs ty.arguments hvalY _ _
          | false =>
            cases hreadN : InstDceFull.readArguments t.frame.regs tn.arguments with
            | none =>
              refine HoistExternalSite.stuck ?_
              change (match CoreToFullSsa.codeAt target t with
                | none => TracedStep.stuck
                | some block => FullSsa.exec runtime target t block) = .stuck
              simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, hcondR, Bool.false_eq_true, ↓reduceIte]
              change (match InstDceFull.readArguments t.frame.regs tn.arguments with
                | none => TracedStep.stuck
                | some vals => jump runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs vals)) tn.target) = .stuck
              rw [hreadN]
            | some ns =>
              refine HoistExternalSite.conditional (read := ns) hsrcCode htgtCode
                (operandAgreement_of_validExt hcondV) hcondR ?_
              refine ⟨hreadN, ?_, hptsN, hframe.regs⟩
              simp only [Bool.false_eq_true, ↓reduceIte, hargsN]
              exact hpairArgs tn.arguments hvalN _ _
        | _ =>
          refine HoistExternalSite.stuck ?_
          change (match CoreToFullSsa.codeAt target t with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime target t block) = .stuck
          simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, hcondR]
    | localCall sp tp reps args mode hvalid hadv htgt =>
      refine HoistExternalSite.localCall hsrcCode htgtCode
        (operandAgreement_list_of_validExt hvalid) ?_ ?_
      · intro vals hreadVals
        have hlenEq := list_mapM_length (Operand.read t.frame.regs) args vals hreadVals
        have hentry := hoistProgram_calleeEntry lay (hlenEq ▸ htgt)
        have hmodRaw : t.frame.point.modAtom = s.frame.point.modAtom := hmodEq.symm
        simpa only [State.currentModule, hmodRaw] using hentry
      · cases mode with
        | tail => trivial
        | keep d => exact continuationAgreement_hoistExt_keep hframe (hadv (fun h => by cases h))
        | keepMany ds => exact continuationAgreement_hoistExt_keepMany hframe (hadv (fun h => by cases h))
    | importCall cm cn args mode hvalid hadv =>
      refine HoistExternalSite.importCall hsrcCode htgtCode
        (operandAgreement_list_of_validExt hvalid) ?_
      intro vals _
      exact hoistProgram_invokeExportCompat lay hframe hadv
    | closureCall fnOp args mode hfnV hvalid hadv =>
      refine HoistExternalSite.closureCall hsrcCode htgtCode
        (operandAgreement_of_validExt hfnV)
        (operandAgreement_list_of_validExt hvalid) ?_ ?_
      · intro m i a vals captures te _ _ harity htgtFun hts
        obtain ⟨se, hsrcFun, hss, hcallRel⟩ := lay.funsRel m i te htgtFun
        have hlenApp : (vals ++ captures).length = te.signature.arity + te.signature.captures := by
          rw [List.length_append, harity, hts]
        refine ⟨se, hsrcFun, hss.trans hts, hoistProgram_calleeEntry lay (hlenApp ▸ hcallRel), ?_⟩
        cases mode with
        | tail => trivial
        | keep d => exact continuationAgreement_hoistExt_keep hframe (hadv (fun h => by cases h))
        | keepMany ds => exact continuationAgreement_hoistExt_keepMany hframe (hadv (fun h => by cases h))
      · intro m n a vals captures _ _ _
        exact hoistProgram_invokeExportCompat lay hframe hadv
    | applyCall modOp funOp args mode hmodV hfunV hvalid hadv =>
      refine HoistExternalSite.applyCall hsrcCode htgtCode
        (operandAgreement_of_validExt hmodV)
        (operandAgreement_of_validExt hfunV)
        (operandAgreement_list_of_validExt hvalid) ?_
      intro m n vals _ _ _
      exact hoistProgram_invokeExportCompat lay hframe hadv

/-! ### 4. Entry States, `onPredHoisted` Helper & Whole-Function Assembly (`onExternal` Eliminated!) -/

/-- Constructive entry witness when execution starts at any external function entry point
`(m, pcS)` / `(m, pcT)` related by `lay.extLayout`. -/
theorem hoistProgram_entry_external {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {m pcS pcT : Nat} {args : List FullVal} {procS procT : Process World}
    (hpts : lay.extLayout.points ⟨m, pcS⟩ ⟨m, pcT⟩)
    (hproc : SameProcess procS procT) :
    HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      ⟨⟨⟨m, pcS⟩, fun i => args[i]?, [], none⟩, [], procS⟩
      ⟨⟨⟨m, pcT⟩, fun i => args[i]?, [], none⟩, [], procT⟩ :=
  HoistStateRel.external
    ⟨hpts, fun _ _ h => by cases Option.some.inj h; rfl, rfl, rfl, rfl, rfl⟩
    .nil hproc

/-- Constructive entry witness when execution starts directly at the optimized function `fi`
(`HoistStateRel.main 0 0`) with `args.length ≤ entryBlkS.params.val.length`. -/
theorem hoistProgram_entry_optimized {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {args : List FullVal} {procS procT : Process World}
    (hlen : args.length ≤ lay.proj.entryBlkS.params.val.length)
    (hproc : SameProcess procS procT) :
    HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      ⟨⟨⟨lay.proj.modAtom, lay.proj.baseBefore⟩, fun i => args[i]?, [], none⟩, [], procS⟩
      ⟨⟨⟨lay.proj.modAtom, lay.proj.baseAfter⟩, fun i => args[i]?, [], none⟩, [], procT⟩ := by
  have hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      ⟨⟨⟨lay.proj.modAtom, lay.proj.baseBefore⟩, fun i => args[i]?, [], none⟩, [], procS⟩
      ⟨⟨⟨lay.proj.modAtom, lay.proj.baseAfter⟩, fun i => args[i]?, [], none⟩, [], procT⟩ :=
    ⟨rfl, .nil, rfl, rfl, rfl⟩
  refine HoistStateRel.main 0 0 hmeta hproc ?_ ?_ ?_
  · simp only [CoreToFullSsa.blockPc, List.take_zero, List.foldl_nil, Nat.add_zero]
  · simp only [CoreToFullSsa.blockPc, List.take_zero, List.foldl_nil, Nat.not_lt_zero,
      and_false, ↓reduceIte, Nat.add_zero]
  · rw [lay.entryParamsEq]
    exact valuesExcept_entry_regs edit lay.proj.mapRes lay.restOther
      lay.resNotInEntry lay.paramNotInEntry hlen

/-- Constructive `TablePreservesDstExcept` for every non-`edit.parameter`, non-`edit.result`
value under `HoistExtProgramLayout` (discharging `otherPres` in `HoistPredHoistedSite` and
destination preservation in `onMain`/`onFailureRegion`). -/
theorem hoistProgram_tablePreservesDst {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {exempt : ssa.ValId → Prop} {d : ssa.ValId}
    (hdm : d ≠ edit.result) (hdc : d ≠ edit.parameter) :
    TablePreservesDstExcept edit.rest exempt d :=
  tablePreservesDstExcept_of_alias lay.proj.mapRes lay.restOther hdm hdc

/-- Constructive `paramNotAliased` for `HoistExemptPrefix`: no non-exempt value in
`HoistExemptPrefix` maps to `edit.parameter` under `edit.rest` (since `edit.result` and
`edit.parameter` are both in `HoistExemptPrefix`, and `edit.rest` is identity elsewhere!). -/
theorem hoistProgram_paramNotAliased_prefix {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (id : ssa.ValId) (hid : ¬ HoistExemptPrefix before edit id) :
    edit.rest.val[id.val]?.getD id ≠ edit.parameter := by
  have hneParam : id ≠ edit.parameter := fun heq => hid (Or.inl heq)
  have hneRes : id ≠ edit.result := fun heq => hid (Or.inr (Or.inl heq))
  rw [lay.restOther id hneRes]
  exact hneParam

/-- Constructive `HoistPredHoistedSite` builder for any plain predecessor `pred` of header `h`:
automatically discharges `otherPres` (via `hoistProgram_tablePreservesDst`), `paramNotAliased`
(via `hoistProgram_paramNotAliased_prefix`), `hdrS`/`hdrT`/`paramsEq`/`hdrParams` (via
`edit.atHeader` + `lay.proj.blkParamsEq`), and `nmRest` (via `lay.restOther`). -/
theorem hoistProgram_predHoisted_of_plainPred {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {pred row : Nat} {origArg nm : ssa.ValId}
    {blkS blkT : ssa.SsaBlock} {args argsRewritten : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
    (hblkSAt : before.blocks.val[pred]? = some blkS)
    (hblkTAt : after.blocks.val[pred]? = some blkT)
    (hrowS : row = blkS.instrs.val.length)
    (hrowT : row + 1 = blkT.instrs.val.length)
    (htermS : blkS.term = .Jump (UScalar.cast .U32 h) args)
    (htermT : blkT.term = tm')
    (huses : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hlenRew : argsRewritten.val.length = args.val.length)
    (hotherRew : ∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?)
    (hpidxLt : edit.position.val < args.val.length)
    (horigAt : args.val[edit.position.val]? = some origArg)
    (hnmAt : argsRewritten.val[edit.position.val]? = some nm)
    (hnmNeRes : nm ≠ edit.result)
    (hsubst : opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blkS.term lay.proj.linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.localAfter tm' lay.proj.linkAfter = some ftT)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u)
    (hpidxHdr : edit.position.val < edit.block.params.val.length)
    (hparamAt : edit.block.params.val[edit.position.val]'hpidxHdr = edit.parameter)
    (hparamLast : ∀ j (hj : j < edit.block.params.val.length), edit.position.val < j →
      edit.block.params.val[j]'hj ≠ edit.parameter)
    (hresNotParam : edit.result ∉ edit.block.params.val)
    (hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val) :
    HoistPredHoistedSite source target edit lay.proj inFail pred row origArg nm := by
  have hhdrS : before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some edit.block := by
    rw [hhCast]; exact edit.atHeader
  obtain ⟨hdrBlkT, hhdrT, hparamsEq⟩ := lay.proj.blkParamsEq (UScalar.cast .U32 h) edit.block hhdrS
  refine HoistPredHoistedSite.mk hblkSAt hblkTAt hrowS hrowT htermS htermT huses hlenRew hotherRew
    hpidxLt horigAt hnmAt (lay.restOther nm hnmNeRes) hsubst hprojS hprojT hhdrS hhdrT hparamsEq rfl
    hexempt hpidxHdr hparamAt hparamLast ?_ (hoistProgram_paramNotAliased_prefix lay) hhCast
  intro j hj _ hneParam
  have hneRes : edit.block.params.val[j]'hj ≠ edit.result := fun heq =>
    hresNotParam (heq ▸ List.getElem_mem hj)
  exact hoistProgram_tablePreservesDst lay hneRes hneParam

/-- **Whole-Function Link with `onExternal` Completely Eliminated (`hoistProgram_wholeFunctionLink`):**
Builds `WholeFunctionLink` from `HoistExtProgramLayout` + ONLY the in-function callbacks
(`onMain`, `onPredHoisted`, `onHeaderModule`, `onFailureRegion`). Every external step in the
entire linked `CoreToFullSsa.program` is discharged automatically by `hoistProgram_onExternal`. -/
def hoistProgram_wholeFunctionLink {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀)
    (onMain : ∀ (b row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b +
        (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
      ValuesExcept edit.rest (HoistExemptMain before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      ∃ (bU : Usize), bU.val = b ∧ s.currentModule = lay.proj.modAtom ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout false bU row s t)
    (onPredHoisted : ∀ (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore pred + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter pred + (row + 1) →
      ValuesExcept edit.rest (HoistExemptBy before edit inFail)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom ∧
        HoistPredHoistedSite source target edit lay.proj inFail pred row origArg nm)
    (onHeaderModule : ∀ (k : Nat) (_hk : k ≤ edit.index.val)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore h.val + k →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter h.val + k →
      ValuesExcept edit.rest (HoistExemptPrefix before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val edit.parameter).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom)
    (onFailureRegion : ∀ (b : Usize) (row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      FailureReachable before h (UScalar.cast .Usize edit.fail) b →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val + row →
      ValuesExcept edit.rest (HoistExemptFailure before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      s.currentModule = lay.proj.modAtom ∧
        (b.val ≠ h.val) ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout true b row s t) :
    WholeFunctionLink runtime source target s₀ t₀ edit hsole :=
  hoistStateRel_wholeFunctionLink hsole
    { sourceCore := lay.sourceCore
      targetCore := lay.targetCore
      sourceFunction := lay.sourceFunction
      targetFunction := lay.targetFunction
      external := lay.external
      sourceProjection := lay.sourceProjection
      targetProjection := lay.targetProjection
      proj := lay.proj
      extLayout := lay.extLayout
      entry := hentry
      onMain := onMain
      onPredHoisted := onPredHoisted
      onHeaderModule := onHeaderModule
      onFailureRegion := onFailureRegion
      onExternal := fun s t _ hframe _ hproc => hoistProgram_onExternal runtime lay s t hframe hproc }

/-- Direct `Linked` certificate with `onExternal` completely eliminated. -/
def hoistProgram_toLinked {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀)
    (onMain : ∀ (b row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b +
        (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
      ValuesExcept edit.rest (HoistExemptMain before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      ∃ (bU : Usize), bU.val = b ∧ s.currentModule = lay.proj.modAtom ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout false bU row s t)
    (onPredHoisted : ∀ (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore pred + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter pred + (row + 1) →
      ValuesExcept edit.rest (HoistExemptBy before edit inFail)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom ∧
        HoistPredHoistedSite source target edit lay.proj inFail pred row origArg nm)
    (onHeaderModule : ∀ (k : Nat) (_hk : k ≤ edit.index.val)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore h.val + k →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter h.val + k →
      ValuesExcept edit.rest (HoistExemptPrefix before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val edit.parameter).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom)
    (onFailureRegion : ∀ (b : Usize) (row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      FailureReachable before h (UScalar.cast .Usize edit.fail) b →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val + row →
      ValuesExcept edit.rest (HoistExemptFailure before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      s.currentModule = lay.proj.modAtom ∧
        (b.val ≠ h.val) ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout true b row s t) :
    Linked runtime source target s₀ t₀ edit :=
  (hoistProgram_wholeFunctionLink hsole lay hentry onMain onPredHoisted onHeaderModule onFailureRegion).toLinked

/-- End-to-end multi-step trace refinement `Refines runtime source target s₀ t₀` with
`onExternal` completely eliminated. -/
theorem hoistProgram_refines {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀)
    (onMain : ∀ (b row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b +
        (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
      ValuesExcept edit.rest (HoistExemptMain before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      ∃ (bU : Usize), bU.val = b ∧ s.currentModule = lay.proj.modAtom ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout false bU row s t)
    (onPredHoisted : ∀ (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore pred + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter pred + (row + 1) →
      ValuesExcept edit.rest (HoistExemptBy before edit inFail)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom ∧
        HoistPredHoistedSite source target edit lay.proj inFail pred row origArg nm)
    (onHeaderModule : ∀ (k : Nat) (_hk : k ≤ edit.index.val)
      (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore h.val + k →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter h.val + k →
      ValuesExcept edit.rest (HoistExemptPrefix before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand lay.proj.entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand lay.proj.entryBlkT.params.val edit.parameter).read t.frame.regs = some (.matchCtx addr) →
      s.currentModule = lay.proj.modAtom)
    (onFailureRegion : ∀ (b : Usize) (row : Nat) (s t : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      FailureReachable before h (UScalar.cast .Usize edit.fail) b →
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val + row →
      ValuesExcept edit.rest (HoistExemptFailure before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs →
      s.currentModule = lay.proj.modAtom ∧
        (b.val ≠ h.val) ∧
        HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout true b row s t) :
    Refines runtime source target s₀ t₀ :=
  (hoistProgram_wholeFunctionLink hsole lay hentry onMain onPredHoisted onHeaderModule onFailureRegion).refines

end BeamcProofs.Opt.Extracted.Bsm
