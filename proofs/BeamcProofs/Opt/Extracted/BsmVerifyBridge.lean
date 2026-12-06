import BeamcProofs.Opt.Extracted.BsmProgramInstantiation
import BeamcProofs.Ssa.VerifyWF

/-!
# Front A-16: `HoistChain` Static Well-Formedness Preservation, `verify_code` Bridge & `BsmExt`/`Opt` Slice Bridge

This module reduces the per-step hypotheses of `Pipeline.hoist_function_refines_closed` and
`ProductionOptStage.ofBsmConcrete` to initial-program / function-level static invariants (with
**0 Rust / 0 `BeamcCore/**` / 0 `Sim/BeamToSsa/**` / 0 `*Cbv` / 0 reflection macros**):

1. `HoistProgramInitWf`, `HoistProgramInitWf.ofVerifyCode`, `hoistChain_struct`, and
   `hoistProgramWf_of_chain`:
   - Eliminates `HoistProgramWf` from every intermediate step of `HoistChain`! Only the 4 initial
     program-level properties on `(p, fi, f₀, external)` are needed once at entry, and
     `entryParamLenEq` is discharged directly from `ssa.verify.verify_code f₀ = ok 0#u8` via
     `BeamcProofs.Ssa.verify_struct`.
2. `SsaUniqueDef`, `SsaFuncStaticWf`, `hoistBeforeSsaWf_of_funcWf`,
   `hoistSourceStaticWf_uniqueDefEntry_of_ssaUniqueDef`,
   `hoistSourceStaticWf_uniqueDefNonStart_of_ssaUniqueDef`,
   `hoistSourceStaticWf_selfExportsArity_of_program`, and
   `hoistSourceStaticWf_selfFunsArity_of_program`:
   - Derives all 9 fields of `HoistBeforeSsaWf edit` from edit-independent function-level
     `SsaFuncStaticWf before` (+ `vtBound`), discharges 4 of the 8 fields of
     `HoistSourceStaticWf` (`uniqueDefEntry`, `uniqueDefNonStart`, `selfExportsArity`,
     `selfFunsArity`) automatically from `SsaUniqueDef before` and `CoreToFullSsa.program`,
     and wires them into `hoistConcrete_toLinked_initWf` on the exact concrete `lay` from
     `hoistProgram_layout_and_link` (eliminating vacuous quantification over arbitrary layouts).
3. `bsmExt_hoist_one_loop0_proj` and `bsmExt_hoist_one_agrees_with_opt`:
   - Pure-Lean slice bridge proving unconditionally that every accepted rewrite of PR #410
     `BsmExt.opt.bsm.hoist_one` produces the **exact same** transformed `SsaFunction` as
     `opt.bsm.hoist_one` (differing only in the PR #410 fact-table invalidation `fx1.vals[fi][c] := .Any`).
4. `hoistProgramInitWf_satisfiable_example`:
   - Explicit concrete 1-block `SsaProgram` witness confirming non-vacuous satisfiability of
     `HoistProgramInitWf` (0 `sorry`, 0 `native_decide`).
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

/-! ### 1. Initial Static Program Well-Formedness (`HoistProgramInitWf`) & `HoistChain` Preservation -/

/-- Initial-only static program well-formedness for single-function BSM hoisting on `(p, fi, f, external)`:
all 4 fields are preserved across every step of `HoistChain f fi`, and `headerNonEntry` (`0 < h.val`)
is supplied automatically by `semantic_refinement_ext_chain`. -/
structure HoistProgramInitWf (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction)
    (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i
  entryParamLenEq : ∀ eb, f.blocks.val.head? = some eb →
    f.param_types.val.length = eb.params.val.length
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → a = f.param_types.val.length
  externalNoMod : ∀ m n a pc, (CoreToFullSsa.programLink p).exportId m n a = none →
    external m n a = .function pc → m ≠ f.mod_atom.val

/-- Construct `HoistProgramInitWf` directly from `ssa.verify.verify_code f = ok 0#u8` (discharging
`entryParamLenEq` via `BeamcProofs.Ssa.verify_struct`) plus the 3 program-table invariants. -/
theorem HoistProgramInitWf.ofVerifyCode {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {external : Exports}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hid : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (hexp : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
      id.val = fi.val → a = f.param_types.val.length)
    (hext : ∀ m n a pc, (CoreToFullSsa.programLink p).exportId m n a = none →
      external m n a = .function pc → m ≠ f.mod_atom.val) :
    HoistProgramInitWf p fi f external where
  idMatchesIndex := hid
  entryParamLenEq := fun eb heb => by
    obtain ⟨⟨h0, _, hblkLen, hptLen, _⟩, _⟩ := BeamcProofs.Ssa.verify_struct f hverify
    have heb0 : f.blocks.val[0]? = some eb := by simpa [List.head?_eq_getElem?] using heb
    have hEq : f.blocks.val[0]'h0 = eb :=
      Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans heb0)
    rw [← hEq, hblkLen, hptLen]
  exportArityFi := hexp
  externalNoMod := hext

/-- Structural invariants preserved across any `HoistChain f₀ fi f`. -/
theorem hoistChain_struct {f₀ f : ssa.SsaFunction} {fi : Usize}
    (hchain : HoistChain f₀ fi f) :
    f.id = f₀.id ∧
    f.mod_atom = f₀.mod_atom ∧
    f.fun_atom = f₀.fun_atom ∧
    f.arity = f₀.arity ∧
    f.conv = f₀.conv ∧
    f.param_types = f₀.param_types ∧
    f.ret_types = f₀.ret_types ∧
    f.blocks.val.length = f₀.blocks.val.length ∧
    (∀ (b : Nat) (blk₀ : ssa.SsaBlock), f₀.blocks.val[b]? = some blk₀ →
      ∃ blk, f.blocks.val[b]? = some blk ∧ blk.params = blk₀.params) := by
  induction hchain with
  | refl =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ blk h => ⟨blk, h, rfl⟩⟩
  | step _ _ edit _ _ ih =>
    obtain ⟨hid, hmod, hfun, har, hconv, hpt, hrt, _, _, hblen, hblks, _⟩ := hoist_struct edit
    obtain ⟨hid0, hmod0, hfun0, har0, hconv0, hpt0, hrt0, hblen0, hblks0⟩ := ih
    refine ⟨hid.trans hid0, hmod.trans hmod0, hfun.trans hfun0, har.trans har0,
      hconv.trans hconv0, hpt.trans hpt0, hrt.trans hrt0, hblen.trans hblen0, fun b blk₀ h0 => ?_⟩
    obtain ⟨blkM, hblkM, hparamsM⟩ := hblks0 b blk₀ h0
    obtain ⟨blkN, hblkN, hparamsN⟩ := hblks b blkM hblkM
    exact ⟨blkN, hblkN, hparamsN.trans hparamsM⟩

/-- `HoistProgramInitWf` on `(p, fi, f₀, external)` automatically implies `HoistProgramWf` at
every reachable `(Pipeline.replaceFunction p fi f, fi, h, f, external)` with `0 < h.val`! -/
theorem hoistProgramWf_of_chain {p : ssa.SsaProgram} {fi h : Usize}
    {f₀ f : ssa.SsaFunction} {external : Exports}
    (hselected : p.functions.val[fi.val]? = some f₀)
    (hinit : HoistProgramInitWf p fi f₀ external)
    (hchain : HoistChain f₀ fi f)
    (hpos : 0 < h.val) :
    HoistProgramWf (Pipeline.replaceFunction p fi f) fi h f external := by
  obtain ⟨hid, hmod, _, _, _, hpt, _, hblen, hblks⟩ := hoistChain_struct hchain
  have hexpIdEq : ∀ m n a,
      (CoreToFullSsa.programLink (Pipeline.replaceFunction p fi f)).exportId m n a =
      (CoreToFullSsa.programLink p).exportId m n a := fun _ _ _ => rfl
  refine {
    idMatchesIndex := fun i g hg => by
      simp only [Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq] at hg
      by_cases hi : fi.val = i
      · subst hi
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hselected).1, Option.some.injEq] at hg
        subst g
        exact (congrArg (fun id : ssa.FuncId => id.val) hid).trans (hinit.idMatchesIndex fi.val f₀ hselected)
      · rw [List.getElem?_set_ne hi] at hg
        exact hinit.idMatchesIndex i g hg
    entryParamLenEq := fun eb heb => by
      have heb0 : f.blocks.val[0]? = some eb := by simpa [List.head?_eq_getElem?] using heb
      have h0Lt : 0 < f₀.blocks.val.length := by
        have := (List.getElem?_eq_some_iff.mp heb0).1
        omega
      let eb₀ := f₀.blocks.val[0]'h0Lt
      have heb₀At : f₀.blocks.val[0]? = some eb₀ := List.getElem?_eq_getElem h0Lt
      have heb₀Head : f₀.blocks.val.head? = some eb₀ := by simpa [List.head?_eq_getElem?] using heb₀At
      obtain ⟨eb', heb', hparams⟩ := hblks 0 eb₀ heb₀At
      have hebEq : eb' = eb := Option.some.inj (heb'.symm.trans heb0)
      subst hebEq
      rw [hpt, hparams]
      exact hinit.entryParamLenEq eb₀ heb₀Head
    exportArityFi := fun m n a id heid hfi => by
      rw [hexpIdEq] at heid
      rw [hpt]
      exact hinit.exportArityFi m n a id heid hfi
    externalNoMod := fun m n a pc heid hext => by
      rw [hexpIdEq] at heid
      rw [hmod]
      exact hinit.externalNoMod m n a pc heid hext
    headerNonEntry := hpos
  }

/-! ### 2. Function-Level SSA Invariants (`SsaUniqueDef`, `SsaFuncStaticWf`) & Static Bridges -/

/-- A definition site inside `f : ssa.SsaFunction`: either block `b`'s parameter, or instruction
`(b, row)` defining `v ∈ allInstrDests ins`. -/
def SsaDefSiteAt (f : ssa.SsaFunction) (v : ssa.ValId) (b : Nat) (pos : Option Nat) : Prop :=
  ∃ blk, f.blocks.val[b]? = some blk ∧
    match pos with
    | none => v ∈ blk.params.val
    | some row => ∃ ins, blk.instrs.val[row]? = some ins ∧ v ∈ allInstrDests ins

/-- SSA unique-definition invariant (checked by `ssa.verify.collect_defs`): every `ValId` has at
most one definition site `(b, pos)` across the entire function. -/
def SsaUniqueDef (f : ssa.SsaFunction) : Prop :=
  ∀ v b₁ p₁ b₂ p₂, SsaDefSiteAt f v b₁ p₁ → SsaDefSiteAt f v b₂ p₂ → b₁ = b₂ ∧ p₁ = p₂

/-- Edit-independent, function-level static SSA well-formedness for `before : ssa.SsaFunction`. -/
structure SsaFuncStaticWf (f : ssa.SsaFunction) : Prop where
  blocksBound : f.blocks.val.length < 2 ^ 32
  uniqueDef : SsaUniqueDef f
  defsInBounds : ∀ v b pos, SsaDefSiteAt f v b pos → v.val < f.val_types.val.length
  bsStartMatchTypes : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : Specret.Values) (fail : ssa.BlockId) (res param : ssa.ValId),
    f.blocks.val[b]? = some blk →
    blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
    dsts.val[0]? = some res →
    args.val[0]? = some param →
    f.val_types.val[res.val]? = f.val_types.val[param.val]?
  usesInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < f.val_types.val.length) ∧
    (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < f.val_types.val.length)
  cfgSuccsComplete : ∀ (bU : Usize) (blk : ssa.SsaBlock), f.blocks.val[bU.val]? = some blk →
    (∀ (dst : ssa.BlockId) (args : List ssa.ValId), TermJumpEdge blk.term dst args →
      ∃ succ, opt.cfg.block_succs f bU = ok succ ∧ dst ∈ succ.val) ∧
    (∀ (ins : ssa.SsaInstr) (fb : ssa.BlockId), ins ∈ blk.instrs.val → InstrFailBlock ins fb →
      ∃ succ, opt.cfg.block_succs f bU = ok succ ∧ fb ∈ succ.val)

private theorem mem_allInstrDests_of_instrDefVal {ins : ssa.SsaInstr} {d : ssa.ValId}
    (h : InstrDefVal ins d) : d ∈ allInstrDests ins := by
  cases ins <;> simp [InstrDefVal, allInstrDests, CoreToFullSsa.instrDests] at h ⊢ <;> omega

private theorem mem_allInstrDests_of_instrDests {ins : ssa.SsaInstr} {dsts : List ssa.ValId}
    (h : InstrDests ins dsts) : ∀ d ∈ dsts, d ∈ allInstrDests ins := by
  intro d hd
  cases h with
  | primBif hdsts => simp [allInstrDests, CoreToFullSsa.instrDests, hdsts] at hd ⊢; exact hd
  | callDirect => exact hd
  | callBif => exact hd
  | callApply => exact hd
  | callFun => exact hd

/-- Every `HoistBeforeSsaWf edit` follows from the edit-independent `SsaFuncStaticWf before`
plus the single arena-capacity bound `vtBound`. -/
theorem hoistBeforeSsaWf_of_funcWf {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hwf : SsaFuncStaticWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32) :
    HoistBeforeSsaWf edit := by
  have hresDef : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
    ⟨edit.block, edit.atHeader, .Prim edit.dsts .BsStartMatch edit.args (some edit.fail), edit.start,
      by simp [allInstrDests, CoreToFullSsa.instrDests, List.mem_of_getElem? edit.dst]⟩
  have hparamDef : SsaDefSiteAt before edit.parameter h.val none := by
    obtain ⟨hposAt, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simp only [BeamcProofs.Ssa.deref_val] at hposAt
    exact ⟨edit.block, edit.atHeader, List.mem_of_getElem? hposAt⟩
  refine {
    blocksBound := hwf.blocksBound
    vtBound := hvtBound
    resNotParam := fun hmem => by
      have hsite : SsaDefSiteAt before edit.result h.val none := ⟨edit.block, edit.atHeader, hmem⟩
      have ⟨_, hposEq⟩ := hwf.uniqueDef edit.result h.val (some edit.index.val) h.val none hresDef hsite
      cases hposEq
    resInBounds := hwf.defsInBounds edit.result h.val (some edit.index.val) hresDef
    paramInBounds := hwf.defsInBounds edit.parameter h.val none hparamDef
    resParamTypeEq := hwf.bsStartMatchTypes h.val edit.block edit.index.val
      edit.dsts edit.args edit.fail edit.result edit.parameter edit.atHeader edit.start edit.dst edit.arg
    usesInBounds := hwf.usesInBounds
    defsDistinctFromStart := fun b blk hblk => by
      refine ⟨fun hbNe d hd => ⟨fun hEq => ?_, fun hEq => ?_⟩,
        fun row ins hins hgt => ⟨fun d hdef => ⟨fun hEq => ?_, fun hEq => ?_⟩,
          fun dsts hdsts d hd => ⟨fun hEq => ?_, fun hEq => ?_⟩⟩⟩
      · subst hEq
        have ⟨hbEq, _⟩ := hwf.uniqueDef edit.result b none h.val (some edit.index.val)
          ⟨blk, hblk, hd⟩ hresDef
        exact hbNe hbEq
      · subst hEq
        have ⟨hbEq, _⟩ := hwf.uniqueDef edit.parameter b none h.val none
          ⟨blk, hblk, hd⟩ hparamDef
        exact hbNe hbEq
      · subst hEq
        have ⟨hbEq, hpEq⟩ := hwf.uniqueDef edit.result b (some row) h.val (some edit.index.val)
          ⟨blk, hblk, ins, hins, mem_allInstrDests_of_instrDefVal hdef⟩ hresDef
        have hrowEq := Option.some.inj hpEq
        have := hgt hbEq
        omega
      · subst hEq
        have ⟨_, hpEq⟩ := hwf.uniqueDef edit.parameter b (some row) h.val none
          ⟨blk, hblk, ins, hins, mem_allInstrDests_of_instrDefVal hdef⟩ hparamDef
        cases hpEq
      · subst hEq
        have ⟨hbEq, hpEq⟩ := hwf.uniqueDef edit.result b (some row) h.val (some edit.index.val)
          ⟨blk, hblk, ins, hins, mem_allInstrDests_of_instrDests hdsts edit.result hd⟩ hresDef
        have hrowEq := Option.some.inj hpEq
        have := hgt hbEq
        omega
      · subst hEq
        have ⟨_, hpEq⟩ := hwf.uniqueDef edit.parameter b (some row) h.val none
          ⟨blk, hblk, ins, hins, mem_allInstrDests_of_instrDests hdsts edit.parameter hd⟩ hparamDef
        cases hpEq
    cfgSuccsComplete := hwf.cfgSuccsComplete
  }

/-- `SsaUniqueDef before` discharges `HoistSourceStaticWf.uniqueDefEntry` automatically! -/
theorem hoistSourceStaticWf_uniqueDefEntry_of_ssaUniqueDef {before : ssa.SsaFunction}
    {entryBlkS : ssa.SsaBlock}
    (huniq : SsaUniqueDef before)
    (hentry : before.blocks.val.head? = some entryBlkS)
    (v : ssa.ValId) (hseed : SeedOrigin before v.val) :
    v ∉ entryBlkS.params.val := by
  intro hmem
  have hblk0 : before.blocks.val[0]? = some entryBlkS := by simpa [List.head?_eq_getElem?] using hentry
  have hsite0 : SsaDefSiteAt before v 0 none := ⟨entryBlkS, hblk0, hmem⟩
  obtain ⟨b, blk, hblk, hsrc⟩ := hseed
  rcases hsrc with ⟨row, dsts, args, fail, d, hins, hdsts, hdVal⟩ | ⟨hbPos, _, d, hdAt, hdVal, _⟩
  · have hEq : d = v := UScalar.eq_of_val_eq hdVal
    subst hEq
    have hsite1 : SsaDefSiteAt before d b (some row) :=
      ⟨blk, hblk, .Prim dsts .BsStartMatch args fail, hins,
        by simp [allInstrDests, CoreToFullSsa.instrDests, hdsts]⟩
    have ⟨_, hpEq⟩ := huniq d 0 none b (some row) hsite0 hsite1
    cases hpEq
  · have hEq : d = v := UScalar.eq_of_val_eq hdVal
    subst hEq
    have hsite1 : SsaDefSiteAt before d b none := ⟨blk, hblk, List.mem_of_getElem? hdAt⟩
    have ⟨hbEq, _⟩ := huniq d 0 none b none hsite0 hsite1
    omega

/-- `SsaUniqueDef before` discharges `HoistSourceStaticWf.uniqueDefNonStart` automatically! -/
theorem hoistSourceStaticWf_uniqueDefNonStart_of_ssaUniqueDef {before : ssa.SsaFunction}
    (huniq : SsaUniqueDef before)
    (b : Nat) (blk : ssa.SsaBlock) (row : Nat) (ins : ssa.SsaInstr)
    (hblk : before.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[row]? = some ins)
    (hnotStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail)
    (v : ssa.ValId) (hv : v ∈ allInstrDests ins) :
    ¬ SeedOrigin before v.val := by
  intro hseed
  have hsite0 : SsaDefSiteAt before v b (some row) := ⟨blk, hblk, ins, hins, hv⟩
  obtain ⟨b1, blk1, hblk1, hsrc⟩ := hseed
  rcases hsrc with ⟨row1, dsts, args, fail, d, hins1, hdsts, hdVal⟩ | ⟨_, _, d, hdAt, hdVal, _⟩
  · have hEq : d = v := UScalar.eq_of_val_eq hdVal
    subst hEq
    have hsite1 : SsaDefSiteAt before d b1 (some row1) :=
      ⟨blk1, hblk1, .Prim dsts .BsStartMatch args fail, hins1,
        by simp [allInstrDests, CoreToFullSsa.instrDests, hdsts]⟩
    have ⟨hbEq, hpEq⟩ := huniq d b (some row) b1 (some row1) hsite0 hsite1
    subst hbEq
    have hrowEq := Option.some.inj hpEq
    subst hrowEq
    have hblkEq := Option.some.inj (hblk.symm.trans hblk1)
    subst hblkEq
    have hinsEq := Option.some.inj (hins.symm.trans hins1)
    exact hnotStart dsts args fail hinsEq
  · have hEq : d = v := UScalar.eq_of_val_eq hdVal
    subst hEq
    have hsite1 : SsaDefSiteAt before d b1 none := ⟨blk1, hblk1, List.mem_of_getElem? hdAt⟩
    have ⟨_, hpEq⟩ := huniq d b (some row) b1 none hsite0 hsite1
    cases hpEq

/-- `CoreToFullSsa.program` + `HoistProgramWf` discharges `HoistSourceStaticWf.selfExportsArity`
automatically! -/
theorem hoistSourceStaticWf_selfExportsArity_of_program {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    {edit : Hoist before after facts next fi h}
    (hpwf : HoistProgramWf p fi h before external)
    (lay : HoistExtProgramLayout source target edit)
    (hrep : CoreToFullSsa.ProgramReplaceInfo p (Pipeline.replaceFunction p fi after)
      fi before after external source target)
    (hbaseEq : lay.proj.baseBefore = hrep.baseBefore)
    (harrSzEq : lay.proj.arrS.size = hrep.arrS.size) :
    ∀ (m n pc arity : Nat),
      source.exports m n arity = .function pc →
      InFuncPc lay ⟨m, pc⟩ →
      pc = lay.proj.baseBefore ∧ arity = lay.proj.entryBlkS.params.val.length := by
  intro m n pc arity hexp ⟨hmod, hge, hlt⟩
  have hmodB : m = before.mod_atom.val := hmod.trans lay.proj.modAtomEq
  cases heid : (CoreToFullSsa.programLink p).exportId m n arity with
  | none =>
    exfalso
    obtain ⟨hS, _⟩ := hrep.exportsEqExternal m n arity heid
    exact hpwf.externalNoMod m n arity pc heid (hS.symm.trans hexp) hmodB
  | some id =>
    obtain ⟨_, _, hfnS, _⟩ := hrep.exportsInternal m n arity id heid
    obtain ⟨_, _, hrel⟩ := hfnS pc hexp
    rcases hrel with ⟨_, hpcEq, _, hfi⟩ | ⟨hdisj, _⟩
    · refine ⟨hpcEq.trans hbaseEq.symm, ?_⟩
      exact (hpwf.exportArityFi m n arity id heid hfi).trans
        (hpwf.entryParamLenEq lay.proj.entryBlkS lay.proj.entryS)
    · exfalso
      have h1 := hdisj hmodB
      dsimp only at hge hlt
      rw [hbaseEq] at hge hlt
      rw [harrSzEq] at hlt
      omega

/-- `CoreToFullSsa.program` + `HoistProgramWf` discharges `HoistSourceStaticWf.selfFunsArity`
automatically! -/
theorem hoistSourceStaticWf_selfFunsArity_of_program {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    {edit : Hoist before after facts next fi h}
    (hpwf : HoistProgramWf p fi h before external)
    (lay : HoistExtProgramLayout source target edit)
    (hrep : CoreToFullSsa.ProgramReplaceInfo p (Pipeline.replaceFunction p fi after)
      fi before after external source target)
    (hbaseEq : lay.proj.baseBefore = hrep.baseBefore)
    (harrSzEq : lay.proj.arrS.size = hrep.arrS.size) :
    ∀ (m i : Nat) fe,
      source.funs m i = some fe →
      InFuncPc lay ⟨m, fe.pc⟩ →
      fe.pc = lay.proj.baseBefore ∧
        fe.signature.arity + fe.signature.captures = lay.proj.entryBlkS.params.val.length := by
  intro m i fe hfe ⟨hmod, hge, hlt⟩
  have hmodB : m = before.mod_atom.val := hmod.trans lay.proj.modAtomEq
  obtain ⟨_, _, _, hrel⟩ := hrep.funsRelS m i fe hfe
  rcases hrel with ⟨_, hpcEq, _, _, hsum⟩ | ⟨hdisj, _⟩
  · exact ⟨hpcEq.trans hbaseEq.symm, hsum.trans (hpwf.entryParamLenEq lay.proj.entryBlkS lay.proj.entryS)⟩
  · exfalso
    have h1 := hdisj hmodB
    dsimp only at hge hlt
    rw [hbaseEq] at hge hlt
    rw [harrSzEq] at hlt
    omega

/-- The 4 remaining fields of `HoistSourceStaticWf` after `uniqueDefEntry`, `uniqueDefNonStart`,
`selfExportsArity`, and `selfFunsArity` are discharged automatically by `SsaUniqueDef` and
`CoreToFullSsa.program_replaceFunction_info`. -/
structure HoistSourceStaticRemaining (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) where
  avail : HoistSsaAvailability before
  externalEntry : ∀ s tr s',
    step runtime source s = .next tr s' →
    ¬ InFuncPc lay s.frame.point →
    InFuncPc lay s'.frame.point →
    s.frame.handlers = [] →
    (s'.frame.point.pc = lay.proj.baseBefore ∧
      (∃ args : List FullVal, args.length = lay.proj.entryBlkS.params.val.length ∧
        s'.frame.regs = fun i => args[i]?) ∧
      s'.frame.handlers = [] ∧
      (s'.stack = s.stack ∨ ∃ c, s'.stack = c :: s.stack ∧ ¬ InFuncPc lay c.frame.point ∧ c.frame.handlers = [])) ∨
    (∃ c rest vals, s.stack = c :: rest ∧ s'.stack = rest ∧
      s'.frame.point = c.frame.point ∧ s'.frame.handlers = c.frame.handlers ∧
      c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) vals = some s'.frame.regs)
  externalStackPres : ∀ s tr s',
    step runtime source s = .next tr s' →
    ¬ InFuncPc lay s.frame.point →
    ¬ InFuncPc lay s'.frame.point →
    s.frame.handlers = [] →
    (∀ c ∈ s.stack, c.frame.handlers = []) →
    s'.frame.handlers = [] ∧
    (∀ c ∈ s'.stack, c.frame.handlers = []) ∧
    (∀ c ∈ s'.stack, c ∈ s.stack ∨ ¬ InFuncPc lay c.frame.point)
  selfLocalTarget : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat) (ins : ssa.SsaInstr)
    (pc : Nat) (args : List Operand) (mode : CallMode),
    before.blocks.val[b]? = some blk →
    ((row < blk.instrs.val.length ∧ blk.instrs.val[row]? = some ins ∧
      (CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore =
        some (.control (.callDirect pc args mode)) ∨
       ∃ params, CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore =
        some (.control (.callWorker pc params args mode)))) ∨
     (CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blk.term lay.proj.linkBefore =
        some (.callDirect pc args mode) ∨
      ∃ params, CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blk.term lay.proj.linkBefore =
        some (.callWorker pc params args mode))) →
    InFuncPc lay ⟨lay.proj.modAtom, pc⟩ →
    pc = lay.proj.baseBefore ∧ args.length = lay.proj.entryBlkS.params.val.length

/-- Concrete single-edit `WholeFunctionLink` certificate pinned to the **exact** concrete layout `lay`
produced by `hoistProgram_layout_and_link` on `(p, Pipeline.replaceFunction p fi after, external)`:
internally calls all 4 `hoistSourceStaticWf_*` bridge lemmas to construct `HoistSourceStaticWf`
from `HoistSourceStaticRemaining`, with ZERO quantification over arbitrary layouts. -/
noncomputable def hoistConcrete_wholeFunctionLink_initWf {runtime : Runtime World}
    {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external = some target)
    (hpwf : HoistProgramWf p fi h before external)
    (hfuncWf : SsaFuncStaticWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    (hrem : HoistSourceStaticRemaining runtime
      (hoistProgram_layout_and_link hpAt edit hsrc htgt hpwf
        (hoistBeforeSsaWf_of_funcWf edit hfuncWf hvtBound)).1)
    (call : ExportedCall) (process : Process World) {sPt tPt : Point}
    (hs : call.entry source = some sPt) (ht : call.entry target = some tPt) :
    WholeFunctionLink runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) edit hsole :=
  let hbwf := hoistBeforeSsaWf_of_funcWf edit hfuncWf hvtBound
  let res := hoistProgram_layout_and_link hpAt edit hsrc htgt hpwf hbwf
  let lay := res.1
  let hlink := res.2.1
  let harity := res.2.2.1
  let ⟨hrep, hbaseEq, harrSzEq⟩ := Classical.choice res.2.2.2
  let hswfLay : HoistSourceStaticWf runtime lay := {
    uniqueDefEntry := hoistSourceStaticWf_uniqueDefEntry_of_ssaUniqueDef hfuncWf.uniqueDef lay.proj.entryS
    uniqueDefNonStart := hoistSourceStaticWf_uniqueDefNonStart_of_ssaUniqueDef hfuncWf.uniqueDef
    avail := hrem.avail
    externalEntry := hrem.externalEntry
    externalStackPres := hrem.externalStackPres
    selfExportsArity := hoistSourceStaticWf_selfExportsArity_of_program hpwf lay hrep hbaseEq harrSzEq
    selfFunsArity := hoistSourceStaticWf_selfFunsArity_of_program hpwf lay hrep hbaseEq harrSzEq
    selfLocalTarget := hrem.selfLocalTarget
  }
  let ⟨hinit, hentry⟩ := hoistProgram_initial_rel lay hswfLay call process hs ht (harity call)
  hoistClosed_wholeFunctionLink hsole lay hlink hbwf hswfLay hinit hentry

/-- Concrete single-edit `Linked` certificate pinned to the **exact** concrete layout `lay`
produced by `hoistProgram_layout_and_link` (wrapper over `hoistConcrete_wholeFunctionLink_initWf`). -/
noncomputable def hoistConcrete_toLinked_initWf {runtime : Runtime World}
    {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external = some target)
    (hpwf : HoistProgramWf p fi h before external)
    (hfuncWf : SsaFuncStaticWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    (hrem : HoistSourceStaticRemaining runtime
      (hoistProgram_layout_and_link hpAt edit hsrc htgt hpwf
        (hoistBeforeSsaWf_of_funcWf edit hfuncWf hvtBound)).1)
    (call : ExportedCall) (process : Process World) {sPt tPt : Point}
    (hs : call.entry source = some sPt) (ht : call.entry target = some tPt) :
    Linked runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) edit :=
  (hoistConcrete_wholeFunctionLink_initWf hpAt edit hsole hsrc htgt hpwf hfuncWf hvtBound hrem
    call process hs ht).toLinked

/-! ### 3. Pure-Lean `BsmExt` ↔ `Opt` Slice Bridge (Carbon #491 P2-1) -/

/-- `BsmExt.opt.bsm.hoist_one_loop0` computes the exact same `feasible : Bool` first component
as `opt.bsm.hoist_one_loop0` (only tracking `has_ctx_edge` in its second component). -/
theorem bsmExt_hoist_one_loop0_proj
    (fid : ssa.FuncId) (i i1 : U32) (i2 : U16) (cc : ssa.CallConv)
    (v v1 : alloc.vec.Vec ssa.ValType) (v2 : alloc.vec.Vec ssa.SsaBlock)
    (v3 : alloc.vec.Vec ssa.ValType) (h pidx : Usize)
    (is_ctx : alloc.vec.Vec Bool) (es : alloc.vec.Vec (U32 × U32))
    (e : Usize) (feasible has_ctx fRes hRes : Bool)
    (hrun : BsmExt.opt.bsm.hoist_one_loop0 fid i i1 i2 cc v v1 v2 v3 h pidx is_ctx es e feasible has_ctx =
      ok (fRes, hRes)) :
    opt.bsm.hoist_one_loop0 fid i i1 i2 cc v v1 v2 v3 h pidx is_ctx es e feasible = ok fRes := by
  unfold BsmExt.opt.bsm.hoist_one_loop0 at hrun
  unfold opt.bsm.hoist_one_loop0
  -- Generalize over `(e, feasible, has_ctx)` via induction on `loop` fuel (well-founded on `es.len - e`)
  have hgen : ∀ (n : Nat) (e0 : Usize) (feas0 hctx0 : Bool),
      es.val.length - e0.val ≤ n →
      loop (fun (e1, feas1, hctx1) =>
        BsmExt.opt.bsm.hoist_one_loop0.body fid i i1 i2 cc v v1 v2 v3 h pidx is_ctx es e1 feas1 hctx1)
        (e0, feas0, hctx0) = ok (fRes, hRes) →
      loop (fun (e1, feas1) =>
        opt.bsm.hoist_one_loop0.body fid i i1 i2 cc v v1 v2 v3 h pidx is_ctx es e1 feas1)
        (e0, feas0) = ok fRes := by
    intro n
    induction n with
    | zero =>
      intro e0 feas0 hctx0 hle hloop
      rw [loop.eq_1] at hloop ⊢
      have hge : ¬ (e0 < es.len) := by
        change ¬ (e0.val < es.val.length); omega
      simp only [BsmExt.opt.bsm.hoist_one_loop0.body, opt.bsm.hoist_one_loop0.body, hge,
        ↓reduceIte, bind_ok] at hloop ⊢
      exact congrArg ok (congrArg Prod.fst (Result.ok_injective hloop))
    | succ k ih =>
      intro e0 feas0 hctx0 hle hloop
      rw [loop.eq_1] at hloop ⊢
      obtain ⟨cf, hbody, hcont⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
      by_cases hlt : e0 < es.len
      · have hltVal : e0.val < es.val.length := hlt
        let projCf : ControlFlow (Usize × Bool × Bool) (Bool × Bool) → ControlFlow (Usize × Bool) Bool
          | .cont (e1, f1, _) => .cont (e1, f1)
          | .done (f1, _) => .done f1
        have hstep : opt.bsm.hoist_one_loop0.body fid i i1 i2 cc v v1 v2 v3 h pidx is_ctx es e0 feas0 =
            ok (projCf cf) ∧
            (∀ e1 f1 h1, cf = .cont (e1, f1, h1) → e1.val = e0.val + 1) := by
          simp only [BsmExt.opt.bsm.hoist_one_loop0.body, hlt, ↓reduceIte] at hbody
          simp only [opt.bsm.hoist_one_loop0.body, hlt, ↓reduceIte]
          obtain ⟨⟨pred, arm⟩, hidx, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
          obtain ⟨o, ho, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
          have hoptBind : ∀ {α β} {x : Result α} {a : α} {k : α → Result β} {r : β},
              x = ok a → k a = ok r → (x >>= k) = ok r := fun hx hk =>
            (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, hx, hk⟩
          refine ⟨hoptBind hidx (hoptBind ho ?_), ?_⟩
          · obtain ⟨⟨feas1, hctx1⟩, hfeas, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
            obtain ⟨e1, he1, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
            cases Result.ok_injective hbody
            refine hoptBind ?_ (hoptBind he1 rfl)
            cases o with
            | none =>
              have := congrArg Prod.fst (Result.ok_injective hfeas)
              subst this; rfl
            | some a =>
              simp only [lift, bind_ok] at hfeas ⊢
              obtain ⟨b, hb, hfeas⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfeas
              refine hoptBind hb ?_
              cases b with
              | true =>
                simp only [↓reduceIte] at hfeas ⊢
                have := congrArg Prod.fst (Result.ok_injective hfeas)
                subst this; rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hfeas ⊢
                obtain ⟨sb, hsb, hfeas⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfeas
                refine hoptBind hsb ?_
                obtain ⟨jmp, hjmp, hfeas⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfeas
                refine hoptBind hjmp ?_
                obtain ⟨b1, hb1, hfeas⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfeas
                have := congrArg Prod.fst (Result.ok_injective hfeas)
                subst this
                exact hb1
          · intro e1 f1 h1 hcf
            subst hcf
            obtain ⟨_, _, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
            obtain ⟨e', he', hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
            cases Result.ok_injective hbody
            exact BeamcProofs.Ssa.add1_ok e0 e1 he'
        dsimp only
        rw [hstep.1, bind_ok]
        cases cf with
        | done p =>
          cases p with | mk f1 h1 =>
          dsimp only [projCf] at hcont ⊢
          exact congrArg ok (congrArg Prod.fst (Result.ok_injective hcont))
        | cont st =>
          cases st with | mk e1 rest =>
          cases rest with | mk f1 h1 =>
          dsimp only [projCf] at hcont ⊢
          have he1Val := hstep.2 e1 f1 h1 rfl
          exact ih e1 f1 h1 (by omega) hcont
      · simp only [BsmExt.opt.bsm.hoist_one_loop0.body, hlt, ↓reduceIte] at hbody
        cases Result.ok_injective hbody
        simp only [opt.bsm.hoist_one_loop0.body, hlt, ↓reduceIte, bind_ok]
        exact congrArg ok (congrArg Prod.fst (Result.ok_injective hcont))
  exact hgen (es.val.length - e.val) e feasible has_ctx (Nat.le_refl _) hrun

/-- **Pure-Lean `BsmExt` ↔ `Opt` Single-Step Slice Bridge:**
Whenever PR #410 `BsmExt.opt.bsm.hoist_one f fx fi h` accepts a header and produces `g`,
the baseline `opt.bsm.hoist_one f fx fi h` produces the **exact same** transformed `SsaFunction` `g`
(differing only in `BsmExt`'s PR #410 fact-table invalidation `fx1.vals[fi][c] := .Any`). -/
theorem bsmExt_hoist_one_agrees_with_opt {f g : ssa.SsaFunction} {fx gxExt : opt.facts.Facts}
    {fi h : Usize}
    (hrun : BsmExt.opt.bsm.hoist_one f fx fi h = ok (true, g, gxExt)) :
    ∃ gxOpt, opt.bsm.hoist_one f fx fi h = ok (true, g, gxOpt) := by
  unfold BsmExt.opt.bsm.hoist_one at hrun
  unfold opt.bsm.hoist_one
  obtain ⟨blk, hblk, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
  rw [hblk, bind_ok]
  dsimp only at hrun ⊢
  obtain ⟨o, ho, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
  rw [ho, bind_ok]
  cases o with
  | none => cases Result.ok_injective hrun
  | some index =>
    dsimp only at hrun ⊢
    obtain ⟨si, hsi, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
    rw [hsi, bind_ok]
    cases si with
    | Prim dsts po args fail =>
      cases fail with
      | none => cases Result.ok_injective hrun
      | some fb =>
        dsimp only at hrun ⊢
        obtain ⟨m, hm, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
        rw [hm, bind_ok]
        obtain ⟨c, hc, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
        rw [hc, bind_ok]
        obtain ⟨pidx, hpidx, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
        rw [hpidx, bind_ok]
        by_cases hmax : pidx = core.num.Usize.MAX
        · simp only [hmax, ↓reduceIte] at hrun; cases Result.ok_injective hrun
        · simp only [hmax, ↓reduceIte, lift, bind_ok] at hrun ⊢
          by_cases hsame : (UScalar.cast .Usize fb) = h
          · simp only [hsame, ↓reduceIte] at hrun; cases Result.ok_injective hrun
          · simp only [hsame, ↓reduceIte] at hrun ⊢
            obtain ⟨bSole, _, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
            cases bSole with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; cases Result.ok_injective hrun
            | true =>
              simp only [↓reduceIte] at hrun
              obtain ⟨params, hparams, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
              rw [hparams, bind_ok]
              obtain ⟨bClean, hclean, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
              rw [hclean, bind_ok]
              cases bClean with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; cases Result.ok_injective hrun
              | true =>
                simp only [↓reduceIte] at hrun ⊢
                obtain ⟨is_ctx, hctx, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                rw [hctx, bind_ok]
                obtain ⟨edges, hedges, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                rw [hedges, bind_ok]
                obtain ⟨v, hv, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                rw [hv, bind_ok]
                obtain ⟨es, hes, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                rw [hes, bind_ok]
                obtain ⟨bEmp, hemp, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                rw [hemp, bind_ok]
                cases bEmp with
                | true => simp only [↓reduceIte] at hrun; cases Result.ok_injective hrun
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
                  obtain ⟨⟨feas, hctxEdge⟩, hloop0, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                  have hloop0Opt := bsmExt_hoist_one_loop0_proj f.id f.mod_atom f.fun_atom
                    f.arity f.conv f.param_types f.ret_types f.blocks f.val_types h pidx is_ctx es
                    0#usize true false feas hctxEdge hloop0
                  rw [hloop0Opt, bind_ok]
                  obtain ⟨feas1, hloop1, hrun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                  rw [hloop1, bind_ok]
                  cases feas1 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; cases Result.ok_injective hrun
                  | true =>
                    simp only [↓reduceIte] at hrun ⊢
                    cases hctxEdge with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; cases Result.ok_injective hrun
                    | true =>
                      simp only [↓reduceIte] at hrun
                      obtain ⟨⟨fi1, i2, i3, i4, cc, v1, v2, v3, v4, fx1⟩, hloop2, hrun⟩ :=
                        (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                      refine ⟨fx1, ?_⟩
                      have hbind : ∀ {α β} {x : Result α} {a : α} {k : α → Result β} {r : β},
                          x = ok a → k a = ok r → (x >>= k) = ok r := fun hx hk =>
                        (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, hx, hk⟩
                      refine hbind hloop2 ?_
                      obtain ⟨⟨v5, c1⟩, hc1, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun
                      have hc1Eq : c1 = c := by
                        split at hc1
                        · obtain ⟨_, _, hc1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc1
                          obtain ⟨_, _, hc1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc1
                          exact (congrArg Prod.snd (Result.ok_injective hc1)).symm
                        · exact (congrArg Prod.snd (Result.ok_injective hc1)).symm
                      rw [hc1Eq] at hrun1
                      obtain ⟨⟨sb, idxBack⟩, hsb, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind hsb ?_
                      simp only [core.mem.replace] at hrun1 ⊢
                      obtain ⟨ni1, hni1, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind hni1 ?_
                      obtain ⟨⟨sb1, idxBack1⟩, hsb1, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind hsb1 ?_
                      obtain ⟨subst, hsubst, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind hsubst ?_
                      obtain ⟨⟨u, idxBack2⟩, hu, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind hu ?_
                      simp only [alloc.vec.Vec.deref_mut] at hrun1 ⊢
                      obtain ⟨⟨f1, rest⟩, happly, hrun1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrun1
                      refine hbind happly ?_
                      have hgEq : f1 = g := congrArg (fun t => t.2.1) (Result.ok_injective hrun1)
                      subst hgEq
                      rfl
    | _ => cases Result.ok_injective hrun

/-! ### 4. Concrete Non-Vacuous Satisfiability Witness (`HoistProgramInitWf`) -/

/-- Explicit 1-block `SsaProgram` witness confirming `HoistProgramInitWf` is non-vacuously satisfiable. -/
theorem hoistProgramInitWf_satisfiable_example :
    ∃ (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) (external : Exports),
      p.functions.val[fi.val]? = some f ∧ HoistProgramInitWf p fi f external := by
  let blk0 : ssa.SsaBlock := {
    id := 0#u32
    params := alloc.vec.Vec.new ssa.ValId
    instrs := alloc.vec.Vec.new ssa.SsaInstr
    term := .Unreachable
  }
  let f0 : ssa.SsaFunction := {
    id := 0#u32
    mod_atom := 1#u32
    fun_atom := 2#u32
    arity := 0#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.new ssa.ValType
    ret_types := alloc.vec.Vec.new ssa.ValType
    blocks := alloc.vec.Vec.from [blk0] (by scalar_tac)
    val_types := alloc.vec.Vec.new ssa.ValType
  }
  let p0 : ssa.SsaProgram := {
    atom_table := alloc.vec.Vec.new String
    functions := alloc.vec.Vec.from [f0] (by scalar_tac)
    exports := alloc.vec.Vec.new (U32 × U32 × U32 × ssa.FuncId)
    literals := alloc.vec.Vec.new ssa.LitNode
    on_load := alloc.vec.Vec.new ssa.FuncId
    records := alloc.vec.Vec.new ssa.SsaRecordDef
  }
  refine ⟨p0, 0#usize, f0, (fun _ _ _ => .undefined), by simp [p0, alloc.vec.Vec.from_val], ?_⟩
  refine {
    idMatchesIndex := fun i g hg => by
      cases i with
      | zero =>
        simp only [p0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hg
        subst g; rfl
      | succ j => simp [p0, alloc.vec.Vec.from_val] at hg
    entryParamLenEq := fun eb heb => by
      simp only [f0, alloc.vec.Vec.from_val, List.head?_cons, Option.some.injEq] at heb
      subst eb; rfl
    exportArityFi := fun m n a _ heid _ => by
      have : (CoreToFullSsa.programLink p0).exportId m n a = none := rfl
      rw [this] at heid; cases heid
    externalNoMod := fun _ _ _ _ _ hext => by cases hext
  }

/-- Explicit `arity = 1` concrete `SsaProgram` witness confirming joint non-vacuous satisfiability
of `HoistProgramInitWf` and `SsaFuncStaticWf` (locking out the `entryBlkS.params.length ≥ 1`
vacuity regression). -/
theorem hoistInitAndFuncWf_arity1_satisfiable_example :
    ∃ (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) (external : Exports),
      p.functions.val[fi.val]? = some f ∧
      f.arity.val = 1 ∧
      HoistProgramInitWf p fi f external ∧
      SsaFuncStaticWf f := by
  let blk0 : ssa.SsaBlock := {
    id := 0#u32
    params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    instrs := alloc.vec.Vec.new ssa.SsaInstr
    term := .Unreachable
  }
  let f0 : ssa.SsaFunction := {
    id := 0#u32
    mod_atom := 1#u32
    fun_atom := 2#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from [blk0] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  }
  let p0 : ssa.SsaProgram := {
    atom_table := alloc.vec.Vec.new String
    functions := alloc.vec.Vec.from [f0] (by scalar_tac)
    exports := alloc.vec.Vec.new (U32 × U32 × U32 × ssa.FuncId)
    literals := alloc.vec.Vec.new ssa.LitNode
    on_load := alloc.vec.Vec.new ssa.FuncId
    records := alloc.vec.Vec.new ssa.SsaRecordDef
  }
  refine ⟨p0, 0#usize, f0, (fun _ _ _ => .undefined), by simp [p0, alloc.vec.Vec.from_val], rfl, ?_, ?_⟩
  · refine {
      idMatchesIndex := fun i g hg => by
        cases i with
        | zero =>
          simp only [p0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hg
          subst g; rfl
        | succ j => simp [p0, alloc.vec.Vec.from_val] at hg
      entryParamLenEq := fun eb heb => by
        simp only [f0, alloc.vec.Vec.from_val, List.head?_cons, Option.some.injEq] at heb
        subst eb; simp [f0, blk0, alloc.vec.Vec.from_val]
      exportArityFi := fun m n a _ heid _ => by
        have : (CoreToFullSsa.programLink p0).exportId m n a = none := rfl
        rw [this] at heid; cases heid
      externalNoMod := fun _ _ _ _ _ hext => by cases hext
    }
  · refine {
      blocksBound := by simp [f0, alloc.vec.Vec.from_val]
      uniqueDef := fun v b₁ p₁ b₂ p₂ h1 h2 => by
        obtain ⟨blk1, hblk1, hsite1⟩ := h1
        obtain ⟨blk2, hblk2, hsite2⟩ := h2
        have hb1 : b₁ = 0 ∧ blk1 = blk0 := by
          cases b₁ with
          | zero =>
            simp only [f0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hblk1
            exact ⟨rfl, hblk1.symm⟩
          | succ _ => simp [f0, alloc.vec.Vec.from_val] at hblk1
        have hb2 : b₂ = 0 ∧ blk2 = blk0 := by
          cases b₂ with
          | zero =>
            simp only [f0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hblk2
            exact ⟨rfl, hblk2.symm⟩
          | succ _ => simp [f0, alloc.vec.Vec.from_val] at hblk2
        obtain ⟨rfl, rfl⟩ := hb1
        obtain ⟨rfl, rfl⟩ := hb2
        cases p₁ with
        | some r =>
          obtain ⟨_, hins, _⟩ := hsite1
          simp [blk0] at hins
        | none =>
          cases p₂ with
          | some r =>
            obtain ⟨_, hins, _⟩ := hsite2
            simp [blk0] at hins
          | none => exact ⟨rfl, rfl⟩
      defsInBounds := fun v b pos hsite => by
        obtain ⟨blk, hblk, hmem⟩ := hsite
        cases b with
        | zero =>
          simp only [f0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hblk
          subst blk
          cases pos with
          | none =>
            simp only [blk0, alloc.vec.Vec.from_val, List.mem_singleton] at hmem
            subst v; simp [f0, alloc.vec.Vec.from_val]
          | some _ =>
            obtain ⟨_, hins, _⟩ := hmem
            simp [blk0] at hins
        | succ _ => simp [f0, alloc.vec.Vec.from_val] at hblk
      bsStartMatchTypes := fun b blk _ _ _ _ _ _ hblk hins _ _ => by
        cases b with
        | zero =>
          simp only [f0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hblk
          subst blk; simp [blk0] at hins
        | succ _ => simp [f0, alloc.vec.Vec.from_val] at hblk
      usesInBounds := fun b blk hblk => by
        cases b with
        | zero =>
          simp only [f0, alloc.vec.Vec.from_val, List.getElem?_cons_zero, Option.some.injEq] at hblk
          subst blk
          refine ⟨fun _ hins => by simp [blk0] at hins, ?_⟩
          exact ⟨alloc.vec.Vec.new ssa.ValId, rfl, fun _ hu => by cases hu⟩
        | succ _ => simp [f0, alloc.vec.Vec.from_val] at hblk
      cfgSuccsComplete := fun bU blk hblk => by
        cases hb : bU.val with
        | zero =>
          simp only [f0, alloc.vec.Vec.from_val, hb, List.getElem?_cons_zero, Option.some.injEq] at hblk
          subst blk
          exact ⟨fun _ _ h => (by cases h),
            fun _ _ hins _ => by simp [blk0] at hins⟩
        | succ _ => simp [f0, alloc.vec.Vec.from_val, hb] at hblk
    }

end BeamcProofs.Opt.Extracted.Bsm
