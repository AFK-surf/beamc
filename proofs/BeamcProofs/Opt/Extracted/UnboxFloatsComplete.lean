/-
  Front A-21: Final Assembly of Zero-Callback Full-Trace Refinement & `StageBoundary`
  for `opt.unbox.unbox_floats` on `CoreToFullSsa.program`.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsSites

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open FullPassSound.ExtractedPassFullTrace

section Complete

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : Unbox.Rewrite p q fi facts updated count}
  {hpwf : UnboxFloatsProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### 1. Operand & `CoreToFullSsa.instr` agreement inside `fi` -/

/-- Under `UnboxRegs env b pos [] none`, any original `ValId` (`u.val < orig.val_types.val.length`)
reads the exact same `Option FullVal` on `source` and `target`. -/
theorem unboxRegs_read_orig (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    {u : ssa.ValId} (hu : u.val < edit.original.val_types.val.length) :
    (CoreToFullSsa.operand env.entry u).read rS = (CoreToFullSsa.operand env.entry u).read rT := by
  simp only [CoreToFullSsa.operand, Operand.read]
  exact hregs.origEq (CoreToFullSsa.slot env.entry u)
    (fun v raw hk hnb hsh => (env.shadow_slot_ne_orig hk hnb hsh hu).symm)
    (by simp)

theorem unboxRegs_read_orig_list (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    {us : List ssa.ValId} (hus : ∀ u ∈ us, u.val < edit.original.val_types.val.length) :
    (us.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read rS) =
      (us.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read rT) := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [unboxRegs_read_orig env hregs (hus u (List.mem_cons_self ..)),
        ih (fun x hx => hus x (List.mem_cons_of_mem u hx))]

/-- `valueType` agrees between `edit.original` and `env.after` on every in-bounds `ValId`. -/
private theorem after_valueType_eq (env : UnboxEnv edit hpwf hsrc htgt)
    {v : ssa.ValId} (hv : v.val < edit.original.val_types.val.length) :
    env.after.val_types.val[v.val]? = edit.original.val_types.val[v.val]? :=
  env.after_valTypes_eq hv

private theorem parameters_zero_boxes {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow old : Specret.Values} {ps : List ssa.ValId} {bs : List ssa.SsaInstr}
    (h : Parameters n kinds cf shadow old 0 ps bs) : bs = [] := by
  cases h; rfl

/-- A block `fb` with `fbBlk.params.val = []` has `br.boxes.val = []`, so jumping to `fb`
lands directly in `UnboxFrameRel.aligned fb 0 0`. -/
private theorem unbox_parameterless_block_frame (env : UnboxEnv edit hpwf hsrc htgt)
    {fb : Nat} {oldFb : ssa.SsaBlock} {rS rT : RegFile}
    (hfb : edit.original.blocks.val[fb]? = some oldFb)
    (hemp : oldFb.params.val = [])
    (hreach : env.dom.reach fb 0)
    (hregs : UnboxRegs env fb 0 [] none rS rT) :
    UnboxFrameRel env
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base fb⟩, rS, [], none⟩
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base fb⟩, rT, [], none⟩ := by
  have hfbLt : fb < edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
  obtain ⟨oldFb', midFb, newFb, hfb', _, hnewFb, ⟨hbrFb⟩, ⟨htrFb⟩⟩ := env.block_layout_exact hfbLt
  cases Option.some.inj (hfb'.symm.trans hfb)
  have hboxesNil : hbrFb.boxes.val = [] := by
    have hpar := hbrFb.parameters
    have hlen0 : oldFb.params.val.length = 0 := by simp [hemp]
    rw [hlen0] at hpar
    exact parameters_zero_boxes hpar
  have hal := alignedAt_zero hbrFb htrFb
  rw [hboxesNil] at hal
  exact UnboxFrameRel.aligned fb 0 0 oldFb midFb newFb hbrFb htrFb hfb hnewFb hreach (Nat.zero_le _)
    (by simpa [hboxesNil] using hal)
    (by simp) (by simp) rfl rfl rfl rfl hregs

/-- Local callee relation for `programLink p` vs `programLink q` inside `fi`. -/
theorem unbox_callee_rel_fi (env : UnboxEnv edit hpwf hsrc htgt) :
    ∀ id fS pcS, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS) →
      ∃ fT pcT, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = env.modAtom →
          Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length
            env.modAtom pcS pcT fS.param_types.val.length) := by
  have hentryLenEq : edit.original.param_types.val.length = env.entry.length :=
    hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
      (by simpa [List.head?_eq_getElem?] using env.entryS)
  intro id fS pcS hcS
  rcases env.info.calleeRel id fS pcS hcS with ⟨_, rfl, rfl, hcT⟩ | ⟨_, hdisj, hcT⟩
  · refine ⟨env.after, env.base, hcT, env.after_modAtom, env.after_funAtom, env.after_conv,
      env.after_paramTypes, env.after_retTypes, fun _ => Or.inl ⟨rfl, rfl, rfl, le_of_eq hentryLenEq⟩⟩
  · refine ⟨fS, _, hcT, rfl, rfl, rfl, rfl, rfl, fun hm => Or.inr ?_⟩
    have hpts := Bsm.hoistExtRelocation_points_reloc
      (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
      (lenBefore := env.lenS) (lenAfter := env.lenT) env.modAtom pcS (fun _ => hdisj hm)
    simpa only [hm, Bsm.hoistRelocPc] using hpts

private def contEval (f : ssa.SsaFunction) (base : Nat) : Option ssa.BlockId → Option (Option Nat)
  | none => some none
  | some id =>
    Option.bind f.blocks.val[id.val]? fun target =>
      if target.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base id.val)) else none

private def isI64Eval (f : ssa.SsaFunction) (id : ssa.ValId) : Bool :=
  match f.val_types.val[id.val]? with
  | some .I64 => true
  | _ => false

private def arithEval (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (op : I64Op) (dst lhs rhs : ssa.ValId) (fail : Option ssa.BlockId) : Option Block :=
  Option.bind (contEval f base fail) fun exit =>
    let pr := if isI64Eval f dst then (if fail.isNone then Prim.wrapI64 op else Prim.checkedI64 op) else
      if fail.isNone then (match op with | .add => .add | .sub => .sub | .mul => .mul)
      else Prim.fixnumChecked op
    some (Block.prim ⟨pr, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
      [CoreToFullSsa.slot entry dst], exit⟩)

private def divRawEval (f : ssa.SsaFunction) (dst lhs rhs : ssa.ValId) : Option Bool :=
  match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
  | some .Term, some .Term, some .Term => some false
  | some .I64, some .I64, some .I64 => some true
  | _, _, _ => none

private def divEval (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (remainder : Bool) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId) : Option Block := do
  let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
    | some .Term, some .Term, some .Term => some false
    | some .I64, some .I64, some .I64 => some true
    | _, _, _ => none
  let exit ← (do
    let b ← f.blocks.val[fail.val]?
    if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base fail.val)) else none)
  let prim := if remainder then Prim.intRem raw else Prim.intDiv raw
  return Block.prim ⟨prim, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
    [CoreToFullSsa.slot entry dst], exit⟩

private theorem arithEval_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {blk : Block}
    (h : arithEval f base entry op dst lhs rhs fail = some blk) :
    ∃ ex, contEval f base fail = some ex ∧
      blk = Block.prim ⟨if isI64Eval f dst
          then (if fail.isNone then Prim.wrapI64 op else Prim.checkedI64 op)
          else if fail.isNone then (match op with | .add => .add | .sub => .sub | .mul => .mul)
            else Prim.fixnumChecked op,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ := by
  unfold arithEval at h
  cases hc : contEval f base fail with
  | none => simp [hc] at h
  | some ex =>
    rw [hc] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    cases op <;> exact ⟨ex, rfl, h.symm⟩

private theorem divEval_body_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {rem : Bool} {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {blk : Block}
    (h : divEval f base entry rem dst lhs rhs fail = some blk) :
    ∃ raw ex,
      divRawEval f dst lhs rhs = some raw ∧
      contEval f base (some fail) = some ex ∧
      blk = Block.prim ⟨if rem then Prim.intRem raw else Prim.intDiv raw,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ := by
  unfold divEval at h
  cases hD : f.val_types.val[dst.val]? <;>
    cases hL : f.val_types.val[lhs.val]? <;>
    cases hR : f.val_types.val[rhs.val]? <;>
    simp only [hD, hL, hR, Bind.bind, Option.bind] at h
  all_goals try cases h
  cases ‹ssa.ValType› <;> cases ‹ssa.ValType› <;> cases ‹ssa.ValType› <;>
    dsimp only at h
  all_goals try cases h
  all_goals
    cases hb : f.blocks.val[fail.val]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      cases he : b.params.val.isEmpty with
      | false => simp [he] at h
      | true =>
        simp only [he, ↓reduceIte, Pure.pure, Option.some.injEq] at h
        exact ⟨_, some (CoreToFullSsa.blockPc f base fail.val),
          by simp [divRawEval, hD, hL, hR],
          by simp only [contEval, hb, Option.bind_some, he, ↓reduceIte], h.symm⟩

private theorem intDiv_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {link : CoreToFullSsa.Link} {blk : Block}
    (h : CoreToFullSsa.instr f base entry (.IntDiv dst lhs rhs fail) link = some blk) :
    ∃ raw ex,
      divRawEval f dst lhs rhs = some raw ∧
      contEval f base (some fail) = some ex ∧
      blk = Block.prim ⟨Prim.intDiv raw,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ :=
  divEval_body_spec (rem := false) h

private theorem intRem_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {link : CoreToFullSsa.Link} {blk : Block}
    (h : CoreToFullSsa.instr f base entry (.IntRem dst lhs rhs fail) link = some blk) :
    ∃ raw ex,
      divRawEval f dst lhs rhs = some raw ∧
      contEval f base (some fail) = some ex ∧
      blk = Block.prim ⟨Prim.intRem raw,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ :=
  divEval_body_spec (rem := true) h

private def primEval (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (dsts : Specret.Values) (op : ssa.PrimOp) (args : Specret.Values) (fail : Option ssa.BlockId) :
    Option Block :=
  match op, fail with
  | .Bif _ modAtom funAtom, none =>
    match dsts.val with
    | [dst] => some (Block.control (.callImport modAtom.val funAtom.val
        (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst))))
    | _ => none
  | _, _ =>
    Option.bind (CoreToFullSsa.prim op) fun translated =>
    Option.bind (contEval f base fail) fun exit =>
    some (Block.prim ⟨CoreToFullSsa.resultRep f dsts.val translated, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), exit⟩)

private theorem primEval_nonBif {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dsts : Specret.Values} {op : ssa.PrimOp} {args : Specret.Values} {fail : Option ssa.BlockId}
    {blk : Block}
    (hnb : ¬ ∃ idx m fn, op = .Bif idx m fn ∧ fail = none)
    (h : primEval f base entry dsts op args fail = some blk) :
    ∃ tr ex, CoreToFullSsa.prim op = some tr ∧ contEval f base fail = some ex ∧
      blk = .prim ⟨CoreToFullSsa.resultRep f dsts.val tr, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), ex⟩ := by
  have h2 : (Option.bind (CoreToFullSsa.prim op) fun translated =>
      Option.bind (contEval f base fail) fun exit =>
      some (Block.prim ⟨CoreToFullSsa.resultRep f dsts.val translated, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), exit⟩)) = some blk := by
    unfold primEval at h
    cases op with
    | Bif idx m fn =>
      cases fail with
      | none => exact absurd ⟨idx, m, fn, rfl, rfl⟩ hnb
      | some _ => exact h
    | _ => exact h
  obtain ⟨tr, hp, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ex, hc, heq⟩ := Option.bind_eq_some_iff.mp h3
  exact ⟨tr, ex, hp, hc, (Option.some.inj heq).symm⟩

/-- Helper: decode `CoreToFullSsa.continuation` without naming the private def. -/
private theorem cont_spec {f : ssa.SsaFunction} {base : Nat} {fail : Option ssa.BlockId} {out : Option Nat}
    (h : contEval f base fail = some out) :
    match fail with
    | none => out = none
    | some fb => ∃ blk, f.blocks.val[fb.val]? = some blk ∧ blk.params.val = [] ∧
        out = some (CoreToFullSsa.blockPc f base fb.val) := by
  cases fail with
  | none => exact (Option.some.inj h).symm
  | some fb =>
    obtain ⟨blk, hb, hif⟩ := Option.bind_eq_some_iff.mp h
    split at hif
    · rename_i he
      have hemp : blk.params.val = [] := by cases h0 : blk.params.val <;> simp_all
      exact ⟨blk, hb, hemp, (Option.some.inj hif).symm⟩
    · cases hif

/-- Helper: for any `ins` that lowers to `.prim pbS` and `.prim pbT` on `fS` and `fT` with
identical `val_types` on all operands and defs of `ins`, `pbS.failBlock` and `pbT.failBlock`
are either both `none` or both `some` targeting the same parameterless block `fb`. -/
private theorem prim_failBlock_match
    {fS fT : ssa.SsaFunction} {baseS baseT : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {linkS linkT : CoreToFullSsa.Link} {pbS pbT : PrimBlock}
    (_hvt : ∀ v : ssa.ValId, v.val < fS.val_types.val.length → fT.val_types.val[v.val]? = fS.val_types.val[v.val]?)
    (_hdefs : ∀ d ∈ verifierDestinations ins, d.val < fS.val_types.val.length)
    (_huses : ∀ u ∈ allInstrOperands ins, u.val < fS.val_types.val.length)
    (hS : CoreToFullSsa.instr fS baseS entry ins linkS = some (.prim pbS))
    (hT : CoreToFullSsa.instr fT baseT entry ins linkT = some (.prim pbT)) :
    match pbS.failBlock, pbT.failBlock with
    | none, none => True
    | some fS', some fT' => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
        Bsm.InstrFailBlock ins fb ∧
        fS.blocks.val[fb.val]? = some oldFb ∧ oldFb.params.val = [] ∧
        fS' = CoreToFullSsa.blockPc fS baseS fb.val ∧
        fT' = CoreToFullSsa.blockPc fT baseT fb.val
    | _, _ => False := by
  have hiS := CoreToFullSsa.instr_prim_info hS
  have hiT := CoreToFullSsa.instr_prim_info hT
  have hcheck : ∀ (fail : Option ssa.BlockId),
      (∀ fb, fail = some fb → Bsm.InstrFailBlock ins fb) →
      contEval fS baseS fail = some pbS.failBlock →
      contEval fT baseT fail = some pbT.failBlock →
      match pbS.failBlock, pbT.failBlock with
      | none, none => True
      | some fS', some fT' => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
          Bsm.InstrFailBlock ins fb ∧
          fS.blocks.val[fb.val]? = some oldFb ∧ oldFb.params.val = [] ∧
          fS' = CoreToFullSsa.blockPc fS baseS fb.val ∧
          fT' = CoreToFullSsa.blockPc fT baseT fb.val
      | _, _ => False := by
    intro fail hfbPred hcontS hcontT
    have cS := cont_spec hcontS
    have cT := cont_spec hcontT
    cases fail with
    | none => rw [cS, cT]; trivial
    | some fb =>
      obtain ⟨blkS, hblkS, hempS, heqS⟩ := cS
      obtain ⟨_, _, _, heqT⟩ := cT
      rw [heqS, heqT]
      exact ⟨fb, blkS, hfbPred fb rfl, hblkS, hempS, rfl, rfl⟩
  cases ins with
  | UnboxI64 dst src fail =>
    have extract : ∀ (f : ssa.SsaFunction) (base : Nat) (pb : PrimBlock) (link : CoreToFullSsa.Link),
        CoreToFullSsa.instr f base entry (.UnboxI64 dst src fail) link = some (Block.prim pb) →
        contEval f base (some fail) = some pb.failBlock := by
      intro f base pb link h
      have h' : Option.bind (contEval f base (some fail)) (fun exit =>
          some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand entry src], [CoreToFullSsa.slot entry dst], exit⟩)) =
          some (Block.prim pb) := h
      obtain ⟨ex, hc, heq⟩ := Option.bind_eq_some_iff.mp h'
      cases Option.some.inj heq; exact hc
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl)
      (extract fS baseS pbS linkS hS) (extract fT baseT pbT linkT hT)
  | IntDiv dst lhs rhs fail =>
    obtain ⟨_, exS, _, hcS, hblkS⟩ := intDiv_spec hS
    obtain ⟨_, exT, _, hcT, hblkT⟩ := intDiv_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | IntRem dst lhs rhs fail =>
    obtain ⟨_, exS, _, hcS, hblkS⟩ := intRem_spec hS
    obtain ⟨_, exT, _, hcT, hblkT⟩ := intRem_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Add dst lhs rhs fail =>
    obtain ⟨exS, hcS, hblkS⟩ := arithEval_spec hS
    obtain ⟨exT, hcT, hblkT⟩ := arithEval_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck fail (fun fb h => by rw [h]; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Sub dst lhs rhs fail =>
    obtain ⟨exS, hcS, hblkS⟩ := arithEval_spec hS
    obtain ⟨exT, hcT, hblkT⟩ := arithEval_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck fail (fun fb h => by rw [h]; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Mul dst lhs rhs fail =>
    obtain ⟨exS, hcS, hblkS⟩ := arithEval_spec hS
    obtain ⟨exT, hcT, hblkT⟩ := arithEval_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck fail (fun fb h => by rw [h]; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Prim dsts op args fail =>
    have hnb : ¬ ∃ idx m fn, op = .Bif idx m fn ∧ fail = none := by
      rintro ⟨idx, m, fn, rfl, rfl⟩
      have h' : primEval fS baseS entry dsts (.Bif idx m fn) args none = some (Block.prim pbS) := hS
      unfold primEval at h'
      cases hd : dsts.val with
      | nil => simp [hd] at h'
      | cons d ds => cases ds <;> simp [hd] at h'
    obtain ⟨_, exS, _, hcS, hblkS⟩ := primEval_nonBif hnb hS
    obtain ⟨_, exT, _, hcT, hblkT⟩ := primEval_nonBif hnb hT
    cases hblkS; cases hblkT
    exact hcheck fail (fun fb h => by rw [h]; rfl) hcS hcT
  | _ =>
    have hfS : pbS.failBlock = none := by
      cases hf : pbS.failBlock with
      | none => rfl
      | some fS' => obtain ⟨_, _, hm, _, _⟩ := hiS.2.2 fS' hf; cases hm
    have hfT : pbT.failBlock = none := by
      cases hf : pbT.failBlock with
      | none => rfl
      | some fT' => obtain ⟨_, _, hm, _, _⟩ := hiT.2.2 fT' hf; cases hm
    rw [hfS, hfT]; trivial

/-- Helper: in `fi`, a `.prim` instruction with identical op/args/replacements (`ds` plain non-`Known`)
and matching optional parameterless `failBlock` steps 1-for-1! -/
private theorem unbox_step_prim_inFi (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b pos off : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk}
    {htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    {pbS pbT : PrimBlock} {ds : List ssa.ValId}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hreach : env.dom.reach b pos)
    (hpos : pos < oldBlk.instrs.val.length)
    (halignedNext : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
      oldBlk newBlk hbr.boxes.val (pos + 1) (off + 1))
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + pos⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + off⟩)
    (hoffLe : off ≤ newBlk.instrs.val.length)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b pos [] none s.frame.regs t.frame.regs)
    (hcodeS : CoreToFullSsa.codeAt source s = some (.prim pbS))
    (hcodeT : CoreToFullSsa.codeAt target t = some (.prim pbT))
    (hop : pbS.op = pbT.op)
    (hargsEq : pbS.args.mapM (Operand.read s.frame.regs) = pbT.args.mapM (Operand.read t.frame.regs))
    (hrepS : pbS.replacements = ds.map (CoreToFullSsa.slot env.entry))
    (hrepT : pbT.replacements = ds.map (CoreToFullSsa.slot env.entry))
    (hdsEq : ds = verifierDestinations ins)
    (hdsPlain : ∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d)
    (hfail : match pbS.failBlock, pbT.failBlock with
      | none, none => True
      | some fS, some fT => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
          Bsm.InstrFailBlock ins fb ∧
          edit.original.blocks.val[fb.val]? = some oldFb ∧
          oldFb.params.val = [] ∧
          fS = CoreToFullSsa.blockPc edit.original env.base fb.val ∧
          fT = CoreToFullSsa.blockPc env.after env.base fb.val
      | _, _ => False) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hmodS : s.currentModule = env.modAtom := by change s.frame.point.modAtom = _; rw [hpcS]
  have hmodT : t.currentModule = env.modAtom := by change t.frame.point.modAtom = _; rw [hpcT]
  have hstepS : FullSsa.step runtime source s = execPrim runtime s pbS := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some blk => exec runtime source s blk) = _
    rw [hcodeS]; rfl
  have hstepT : FullSsa.step runtime target t = execPrim runtime t pbT := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = _
    rw [hcodeT]; rfl
  cases hreadT : pbT.args.mapM (Operand.read t.frame.regs) with
  | none =>
    apply retained_stuck runtime env
    simp only [hstepT, execPrim, hreadT]
  | some vals =>
    have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := hargsEq.trans hreadT
    have hevalEq : pbS.op.eval runtime s.currentModule s.process vals =
        pbT.op.eval runtime t.currentModule t.process vals := by
      rw [hop, hmodS, hmodT, hrel.proc]
    cases hevalT : pbT.op.eval runtime t.currentModule t.process vals with
    | malformed =>
      apply retained_stuck runtime env
      simp only [hstepT, execPrim, hreadT, hevalT]
    | values results proc' tr =>
      have hevalS : pbS.op.eval runtime s.currentModule s.process vals = .values results proc' tr :=
        hevalEq.trans hevalT
      -- Convert `bindResults` to `writeMany`
      have hbindEq : ∀ (reg : RegFile) (reps : List Nat) (rs : List FullVal),
          bindResults reg reps rs = reg.writeMany reps rs := by
        intro reg reps rs
        induction reps generalizing reg rs with
        | nil => cases rs <;> simp [bindResults, RegFile.writeMany]
        | cons r rest ih =>
          cases rs with
          | nil => simp [bindResults, RegFile.writeMany]
          | cons v vs =>
            simp only [bindResults, RegFile.writeMany, List.length_cons, Nat.add_right_cancel_iff,
              List.zip_cons_cons, List.foldl_cons] at ih ⊢
            exact ih (reg.write r v) vs
      cases hwrT : t.frame.regs.writeMany (ds.map (CoreToFullSsa.slot env.entry)) results with
      | none =>
        apply retained_stuck runtime env
        simp only [hstepT, execPrim, hreadT, hevalT, hrepT, hbindEq, hwrT]
      | some rT' =>
        obtain ⟨rS', hwrS, hregs'⟩ := writeMany_plain env hold hins hreach hdsEq hregs hdsPlain hwrT
        simp only [execPrim, hreadS, hevalS, hrepS, hbindEq, hwrS] at hstepS
        simp only [execPrim, hreadT, hevalT, hrepT, hbindEq, hwrT] at hstepT
        have hpcS' : ({ s with process := proc' }.advance.withRegs rS').frame.point =
            ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩ := by
          simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc]
        have hpcT' : ({ t with process := proc' }.advance.withRegs rT').frame.point =
            ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩ := by
          simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc]
        refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl⟩
        exact UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
          hold hnew (env.dom.reach_step_instr b pos oldBlk ins hold hins hreach) (by omega)
          halignedNext hpcS' hpcT' hhsS hhsT hcS hcT hregs'
    | failed exc proc' tr =>
      have hevalS : pbS.op.eval runtime s.currentModule s.process vals = .failed exc proc' tr :=
        hevalEq.trans hevalT
      simp only [execPrim, hreadS, hevalS] at hstepS
      simp only [execPrim, hreadT, hevalT] at hstepT
      cases hfS : pbS.failBlock <;> cases hfT : pbT.failBlock <;> rw [hfS, hfT] at hfail
      · -- Both `none`: raise exception!
        have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
        have hrS := raise_eq_done (s := { s with process := proc' }) (exc := exc) hhsS hsS
        have hrT := raise_eq_done (s := { t with process := proc' }) (exc := exc) hhsT hsT
        rw [hfS, hrS] at hstepS
        rw [hfT, hrT] at hstepT
        exact retained_done runtime env hstepS hstepT rfl
      · exact False.elim hfail
      · exact False.elim hfail
      · -- Both `some`: jump to parameterless fail block `fb`!
        obtain ⟨fb, oldFb, hfailBlk, hfbAt, hempFb, rfl, rfl⟩ := hfail
        have hfbLt : fb.val < edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hfbAt).1
        have hfbLtT : fb.val < env.after.blocks.val.length := by
          have := (env.block_layout_exact hfbLt)
          obtain ⟨_, _, _, _, _, hnewFb, _, _⟩ := this
          exact (List.getElem?_eq_some_iff.mp hnewFb).1
        have hbackS : CoreToFullSsa.blockPc edit.original env.base fb.val ≤
            CoreToFullSsa.blockPc edit.original env.base b + pos ↔ fb.val ≤ b :=
          blockPc_backedge_iff edit.original env.base hold (by omega) hfbLt
        have hbackT : CoreToFullSsa.blockPc env.after env.base fb.val ≤
            CoreToFullSsa.blockPc env.after env.base b + off ↔ fb.val ≤ b :=
          blockPc_backedge_iff env.after env.base hnew hoffLe hfbLtT
        have hreachFb : env.dom.reach fb.val 0 :=
          env.dom.reach_step_fail b pos oldBlk ins fb oldFb hold hins hfailBlk hfbAt hreach
        have hregsFb : UnboxRegs env fb.val 0 [] none s.frame.regs t.frame.regs :=
          ⟨hregs.origEq, hregs.shadowInv, fun v raw hkv hbox hav =>
            hregs.boxShadowInv v raw hkv hbox
              (env.dom.step_fail b pos oldBlk ins fb oldFb v raw hold hins hfailBlk hfbAt hreach
                (env.boxDef_of_kind_box hbox) hav)⟩
        rw [hfS] at hstepS; rw [hfT] at hstepT
        by_cases hle : fb.val ≤ b
        · simp only [jump, State.charge, TracedStep.prepend, hpcS, hpcT, hbackS.mpr hle, hbackT.mpr hle, ↓reduceIte] at hstepS hstepT
          refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl⟩
          have hfr := unbox_parameterless_block_frame env hfbAt hempFb hreachFb hregsFb
          simpa only [State.atPc, hpcS, hpcT, hhsS, hhsT, hcS, hcT] using hfr
        · simp only [jump, TracedStep.prepend, hpcS, hpcT, mt hbackS.mp hle, mt hbackT.mp hle, ↓reduceIte] at hstepS hstepT
          refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl⟩
          have hfr := unbox_parameterless_block_frame env hfbAt hempFb hreachFb hregsFb
          simpa only [State.atPc, hpcS, hpcT, hhsS, hhsT, hcS, hcT] using hfr

/-- Site Handler 3: aligned instruction inside `fi` (`pos < oldBlk.instrs.val.length`). -/
theorem unbox_site_aligned_instr (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b pos off : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk}
    {htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hreach : env.dom.reach b pos)
    (hpos : pos < oldBlk.instrs.val.length)
    (haligned : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
      oldBlk newBlk hbr.boxes.val pos off)
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + pos⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + off⟩)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b pos [] none s.frame.regs t.frame.regs) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  obtain ⟨pre, suf, hnewEq, hpreLen, hpreEx⟩ := haligned
  obtain ⟨_, hsplit⟩ := exactInstrs_split hbr.code (Nat.le_of_lt hpos) (htr.code ▸ hnewEq) hpreEx
  obtain ⟨ins, emitted, suf', hinsAt, hex, hsufEq, hnextEx⟩ := hsplit hpos
  have hmodS : s.currentModule = env.modAtom := by change s.frame.point.modAtom = _; rw [hpcS]
  have hmodT : t.currentModule = env.modAtom := by change t.frame.point.modAtom = _; rw [hpcT]
  have hinsElem : oldBlk.instrs.val[pos]'hpos = ins :=
    Option.some.inj ((List.getElem?_eq_getElem hpos).symm.trans hinsAt)
  have hcodeS : CoreToFullSsa.codeAt source s =
      CoreToFullSsa.instr edit.original env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) p) := by
    rw [← hinsElem]
    exact Bsm.codeAt_instr_of_function env.info.funcS
      (fun off' hoff' => by rw [hmodS]; exact env.info.placedS off' hoff')
      env.entryS hold hpos (by rw [hpcS])
  have huses : ∀ u ∈ allInstrOperands ins, u.val < edit.original.val_types.val.length :=
    (hpwf.usesInBounds edit.original edit.originalAt oldBlk (List.mem_of_getElem? hold)).1
      ins (List.mem_of_getElem? hinsAt)
  cases hex with
  | @literal result raw bits defs hdefsRun hlen1 h0 hltN hcf hkind hsh =>
    -- Emitted `[ins, .ConstFloatBits raw bits]`: both execute `ins`, landing in `.litShadow`!
    have hoffLt : off < newBlk.instrs.val.length := by
      rw [hnewEq, hsufEq, List.length_append, List.length_append]; simp; omega
    have hoff1Lt : off + 1 < newBlk.instrs.val.length := by
      rw [hnewEq, hsufEq, List.length_append, List.length_append]; simp; omega
    have hnewInsAt : newBlk.instrs.val[off]? = some ins := by
      rw [hnewEq, hsufEq, List.getElem?_append_right (by omega), hpreLen]
      simp
    have hnewLitAt : newBlk.instrs.val[off + 1]? = some (.ConstFloatBits raw bits) := by
      rw [hnewEq, hsufEq, List.getElem?_append_right (by omega), hpreLen]
      have : off + 1 - off = 1 := by omega
      rw [this]; simp
    have hnewElem : newBlk.instrs.val[off]'hoffLt = ins :=
      Option.some.inj ((List.getElem?_eq_getElem hoffLt).symm.trans hnewInsAt)
    have hcodeT : CoreToFullSsa.codeAt target t =
        CoreToFullSsa.instr env.after env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) q) := by
      change CoreToFullSsa.codeAt target t =
        CoreToFullSsa.instr env.after env.base env.entryBlkS.params.val ins (CoreToFullSsa.programLink (funIndex := none) q)
      rw [← env.entryParamsEq, ← hnewElem]
      exact Bsm.codeAt_instr_of_function env.info.funcT
        (fun off' hoff' => by rw [hmodT]; exact env.info.placedT off' hoff')
        env.entryT hnew hoffLt (by rw [hpcT])
    have halNext : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
        oldBlk newBlk hbr.boxes.val (pos + 1) (off + 2) :=
      ⟨pre ++ [ins, .ConstFloatBits raw bits], suf',
        by rw [hnewEq, hsufEq, List.append_assoc], by simp [hpreLen], hnextEx⟩
    -- Determine exact `CoreToFullSsa.instr` projection from `env.cls.origin`
    have horig := env.cls.origin result.val (.Lit bits) hkind
    have hdefsEq : env.cls.defs = edit.defs :=
      Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
    have hpd := production_definitions (hpwf.defsUnique edit.original edit.originalAt)
      (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions
    have hbLt : b < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hold).1
      have := hpwf.blocksBound edit.original edit.originalAt; omega
    have hposLt : pos < 2 ^ 32 := by
      have := hpwf.instrsBound edit.original edit.originalAt oldBlk (List.mem_of_getElem? hold); omega
    let bU : U32 := ⟨BitVec.ofNat 32 b⟩
    let posU : U32 := ⟨BitVec.ofNat 32 pos⟩
    have hbU : bU.val = b := by change (BitVec.ofNat 32 b).toNat = b; simp; omega
    have hposU : posU.val = pos := by change (BitVec.ofNat 32 pos).toNat = pos; simp; omega
    have hresMem : result ∈ defs.val := List.mem_of_getElem? h0
    have hdefExact : edit.defs.val[result.val]? = some (.Instr bU posU) :=
      hpd.instr (row := bU) (index := posU) (hbU ▸ hold) (hposU ▸ hinsAt) hdefsRun hresMem
    cases horig with
    | @instruction blkIdx insIdx blk' ins' _ htermTy hdefAt hblk' hins' hio =>
      rw [hdefsEq] at hdefAt
      have heq := Option.some.inj (hdefAt.symm.trans hdefExact)
      have hblkEq : blkIdx = bU := by injection heq
      have hinsIdxEq : insIdx = posU := by injection heq
      subst hblkEq; subst hinsIdxEq
      rw [hbU] at hblk'; cases Option.some.inj (hblk'.symm.trans hold)
      rw [hposU] at hins'; cases Option.some.inj (hins'.symm.trans hinsAt)
      have hnbV : ∀ r0, edit.kinds.val[result.val]? ≠ some (.Box r0) := by
        intro r0 h; rw [hkind] at h; cases h
      have hresLt : result.val < edit.original.val_types.val.length := (env.shadow_of_known_fresh hcf hnbV).1
      have hvDest : verifierDestinations ins = [result] := by
        have h1 := production_destinations hdefsRun
        have hlen1' : defs.val.length = 1 := by
          have := congrArg UScalar.val hlen1; simpa using this
        cases hdv : defs.val with
        | nil => simp [hdv] at hlen1'
        | cons d0 drest =>
          rw [hdv] at h0 hlen1'
          cases drest with
          | cons _ _ => simp at hlen1'
          | nil =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
            subst h0; rw [← h1, hdv]
      have htermTyT : env.after.val_types.val[result.val]? = some .Term :=
        (env.after_valTypes_eq hresLt).trans htermTy
      have hprojBoth :
          CoreToFullSsa.codeAt source s =
            some (.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))],
              [CoreToFullSsa.slot env.entry result], none⟩) ∧
          CoreToFullSsa.codeAt target t =
            some (.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))],
              [CoreToFullSsa.slot env.entry result], none⟩) := by
        cases hio with
        | bits dst _ =>
          have hdstEq : dst = result := by
            have h1 := production_destinations hdefsRun
            rw [h1] at hresMem; exact (List.mem_singleton.mp hresMem).symm
          subst hdstEq
          constructor
          · rw [hcodeS]
            change (match edit.original.val_types.val[dst.val]? with
              | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
              | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
              | _ => none) = _
            rw [htermTy]
          · rw [hcodeT]
            change (match env.after.val_types.val[dst.val]? with
              | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
              | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
              | _ => none) = _
            rw [htermTyT]
        | @literal dst litId _ hlitGet =>
          have hdstEq : dst = result := by
            have h1 := production_destinations hdefsRun
            rw [h1] at hresMem; exact (List.mem_singleton.mp hresMem).symm
          subst hdstEq
          have hlitAt : p.literals.val[litId.val]? = some (.FloatBits bits) := by
            simp only [core.slice.Slice.get, core.slice.index.Usize.get,
              Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val, cast_usize] at hlitGet
            exact Result.ok_injective hlitGet
          have hlinkLitS : (CoreToFullSsa.programLink (funIndex := none) p).literal litId.val =
              some (.floatBits (UInt64.ofNat bits.val)) := by
            have hfold : ∀ (step : Array (Option FullVal) → ssa.LitNode → Option FullVal)
                (hstep : ∀ a, step a (.FloatBits bits) = some (.floatBits (UInt64.ofNat bits.val)))
                (nodes : List ssa.LitNode) (acc : Array (Option FullVal)) (i : Nat),
                nodes[i]? = some (.FloatBits bits) →
                (nodes.foldl (fun es node => es.push (step es node)) acc)[acc.size + i]? =
                  some (some (.floatBits (UInt64.ofNat bits.val))) := by
              intro step hstep nodes
              induction nodes with
              | nil => intro acc i h; cases h
              | cons nd rest ih =>
                intro acc i h
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at h
                  subst h
                  simp only [List.foldl_cons, Nat.add_zero]
                  have hpres : ∀ (l : List ssa.LitNode) (a : Array (Option FullVal)) (k : Nat),
                      k < a.size →
                      (l.foldl (fun es node => es.push (step es node)) a)[k]? = a[k]? := by
                    intro l
                    induction l with
                    | nil => intro a k _; rfl
                    | cons x xs ihx =>
                      intro a k hk
                      rw [List.foldl_cons, ihx _ k (by simp; omega)]
                      rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
                  rw [hpres rest _ acc.size (by simp), Array.getElem?_push_size, hstep]
                | succ i' =>
                  simp only [List.getElem?_cons_succ] at h
                  simp only [List.foldl_cons]
                  have := ih (acc.push (step acc nd)) i' h
                  simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i'] using this
            have htab : (CoreToFullSsa.literalTable p)[litId.val]? =
                some (some (.floatBits (UInt64.ofNat bits.val))) := by
              unfold CoreToFullSsa.literalTable
              have h0 : 0 + litId.val = litId.val := Nat.zero_add _
              rw [← h0]
              exact hfold _ (fun _ => rfl) p.literals.val #[] litId.val hlitAt
            change ((CoreToFullSsa.literalTable p)[litId.val]?.join) = _
            rw [htab]; rfl
          have hlinkLitT : (CoreToFullSsa.programLink (funIndex := none) q).literal litId.val =
              some (.floatBits (UInt64.ofNat bits.val)) := by
            rw [env.info.literalEq, hlinkLitS]
          constructor
          · rw [hcodeS]
            change (Option.bind edit.original.val_types.val[dst.val]? fun t => match t with
              | .Term => Option.bind ((CoreToFullSsa.programLink (funIndex := none) p).literal litId.val) fun v =>
                  some (Block.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)
              | _ => none) = _
            rw [htermTy, Option.bind_some, hlinkLitS, Option.bind_some]
          · rw [hcodeT]
            change (Option.bind env.after.val_types.val[dst.val]? fun t => match t with
              | .Term => Option.bind ((CoreToFullSsa.programLink (funIndex := none) q).literal litId.val) fun v =>
                  some (Block.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)
              | _ => none) = _
            rw [htermTyT, Option.bind_some, hlinkLitT, Option.bind_some]
      have hstepS : FullSsa.step runtime source s =
          .next [] (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot env.entry result)
            (.floatBits (UInt64.ofNat bits.val)))) := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hprojBoth.1]; rfl
      have hstepT : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry result)
            (.floatBits (UInt64.ofNat bits.val)))) := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hprojBoth.2]; rfl
      have hpcS' : (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot env.entry result)
          (.floatBits (UInt64.ofNat bits.val)))).frame.point =
          ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩ := by
        simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc]
      have hpcT' : (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry result)
          (.floatBits (UInt64.ofNat bits.val)))).frame.point =
          ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩ := by
        simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc]
      refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, hrel.proc⟩
      exact UnboxFrameRel.litShadow b pos off oldBlk midBlk newBlk hbr htr result raw bits
        hold hnew (env.dom.reach_step_instr b pos oldBlk ins hold hinsAt hreach) hpos halNext
        hnewLitAt hcf hnbV hsh hpcS' hpcT' hhsS hhsT hcS hcT
        (unboxRegs_start_lit env hregs hold hinsAt hreach hvDest hkind hresLt)
  | copied hdefsEx hnot =>
    -- Emitted `[ins]`: both execute `ins` 1-for-1!
    obtain ⟨defs, hdefsRun⟩ := hdefsEx
    have hplain := copied_dests_not_known env hold hinsAt hdefsRun hnot
    have hoffLt : off < newBlk.instrs.val.length := by
      rw [hnewEq, hsufEq, List.length_append, List.length_append]; simp; omega
    have hnewInsAt : newBlk.instrs.val[off]? = some ins := by
      rw [hnewEq, hsufEq, List.getElem?_append_right (by omega), hpreLen]; simp
    have hnewElem : newBlk.instrs.val[off]'hoffLt = ins :=
      Option.some.inj ((List.getElem?_eq_getElem hoffLt).symm.trans hnewInsAt)
    have hcodeT : CoreToFullSsa.codeAt target t =
        CoreToFullSsa.instr env.after env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) q) := by
      change CoreToFullSsa.codeAt target t =
        CoreToFullSsa.instr env.after env.base env.entryBlkS.params.val ins (CoreToFullSsa.programLink (funIndex := none) q)
      rw [← env.entryParamsEq, ← hnewElem]
      exact Bsm.codeAt_instr_of_function env.info.funcT
        (fun off' hoff' => by rw [hmodT]; exact env.info.placedT off' hoff')
        env.entryT hnew hoffLt (by rw [hpcT])
    have halNext : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
        oldBlk newBlk hbr.boxes.val (pos + 1) (off + 1) :=
      ⟨pre ++ [ins], suf', by rw [hnewEq, hsufEq, List.append_assoc], by simp [hpreLen], hnextEx⟩
    -- If `CoreToFullSsa.instr` fails on `target`, target is `.stuck`
    cases hprojT : CoreToFullSsa.instr env.after env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) q) with
    | none =>
      apply retained_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT, hprojT]
    | some blkT =>
      -- Since `funcS` succeeded, `CoreToFullSsa.instr` on `source` also succeeds!
      have hmapM_at : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {k : Nat} {a : α},
          xs.mapM f = some ys → xs[k]? = some a → ∃ b, ys[k]? = some b ∧ f a = some b := by
        intro α β f xs
        induction xs with
        | nil => intro _ k _ _ h; simp at h
        | cons x rest ih =>
          intro ys k a hm hk
          simp only [List.mapM_cons, Bind.bind, Option.bind] at hm
          cases hx : f x with
          | none => rw [hx] at hm; cases hm
          | some y =>
            cases hr : rest.mapM f with
            | none => rw [hx, hr] at hm; cases hm
            | some yrs =>
              simp only [hx, hr, Option.pure_def, Option.some.injEq] at hm
              subst hm
              cases k with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                subst hk; exact ⟨y, rfl, hx⟩
              | succ k' =>
                simp only [List.getElem?_cons_succ] at hk ⊢
                exact ih hr hk
      have hprojSEx : ∃ blkS, CoreToFullSsa.instr edit.original env.base env.entry ins
          (CoreToFullSsa.programLink (funIndex := none) p) = some blkS := by
        have hfunc := env.info.funcS
        unfold CoreToFullSsa.function at hfunc
        rw [env.entryS] at hfunc
        simp only [Bind.bind, Option.bind] at hfunc
        cases hbm : edit.original.blocks.val.mapM (fun blk =>
            CoreToFullSsa.block edit.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) with
        | none => rw [hbm] at hfunc; cases hfunc
        | some blks =>
          obtain ⟨bProj, _, hbEq⟩ := hmapM_at hbm hold
          unfold CoreToFullSsa.block at hbEq
          cases him : oldBlk.instrs.val.mapM (fun i =>
              CoreToFullSsa.instr edit.original env.base env.entry i (CoreToFullSsa.programLink (funIndex := none) p)) with
          | none => rw [him] at hbEq; cases hbEq
          | some insProj =>
            obtain ⟨blkS, _, hS⟩ := hmapM_at him hinsAt
            exact ⟨blkS, hS⟩
      obtain ⟨blkS, hprojS⟩ := hprojSEx
      have hcodeS' : CoreToFullSsa.codeAt source s = some blkS := hcodeS.trans hprojS
      have hcodeT' : CoreToFullSsa.codeAt target t = some blkT := hcodeT.trans hprojT
      have hreachNext : env.dom.reach b (pos + 1) :=
        env.dom.reach_step_instr b pos oldBlk ins hold hinsAt hreach
      have hplainNonPrim : (∀ ds op args, ins ≠ .Prim ds op args none) →
          ∀ d ∈ verifierDestinations ins,
            d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d := by
        intro hnp d hd
        rcases hplain d hd with ⟨hdLt, hnk | ⟨_, ds, args, hEq, _, _, _⟩⟩
        · exact ⟨hdLt, hnk⟩
        · exact False.elim (hnp ds .FloatBox args hEq)
      -- Continuation helper for non-tail calls inside `fi`
      have hmkCont (ds : List ssa.ValId) (hdsEq : ds = verifierDestinations ins)
          (hdsP : ∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d) :
          ∀ {mode : CallMode} {s1 t1 : State World},
            s1.frame = s.frame → t1.frame = t.frame →
            (match mode with
              | .tail => True
              | .keep d => [d] = ds.map (CoreToFullSsa.slot env.entry)
              | .keepMany dsts => dsts = ds.map (CoreToFullSsa.slot env.entry)) →
            match mode with
            | .tail => True
            | .keep d => UnboxContRel env ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
            | .keepMany dsts => UnboxContRel env ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩ := by
        intro mode s1 t1 hfS hfT hmode
        have hmkF : ∀ rS' rT', UnboxRegs env b (pos + 1) [] none rS' rT' →
            UnboxFrameRel env { s1.advance.frame with regs := rS' } { t1.advance.frame with regs := rT' } := by
          intro rS' rT' hr'
          have hpcS' : ({ s1.advance.frame with regs := rS' }).point =
              ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩ := by
            simp only [State.advance, State.atPc, hfS, hpcS, Nat.add_assoc]
          have hpcT' : ({ t1.advance.frame with regs := rT' }).point =
              ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩ := by
            simp only [State.advance, State.atPc, hfT, hpcT, Nat.add_assoc]
          exact UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
            hold hnew hreachNext (by omega) halNext hpcS' hpcT'
            (by simp [State.advance, State.atPc, hfS, hhsS])
            (by simp [State.advance, State.atPc, hfT, hhsT])
            (by simp [State.advance, State.atPc, hfS, hcS])
            (by simp [State.advance, State.atPc, hfT, hcT]) hr'
        cases mode with
        | tail => trivial
        | keep d =>
          exact UnboxContRel.inFi b pos oldBlk ins ds hold hinsAt hreach hdsEq hmkF
            (by simpa [State.advance, State.atPc, hfS, hfT] using hregs)
            rfl rfl (by simpa using hmode) hdsP rfl rfl
        | keepMany dsts =>
          exact UnboxContRel.inFi b pos oldBlk ins ds hold hinsAt hreach hdsEq hmkF
            (by simpa [State.advance, State.atPc, hfS, hfT] using hregs)
            rfl rfl (by simpa using hmode) hdsP rfl rfl
      -- Helper: any `.prim` with `hprojS` and `hprojT` has matching `failBlock` (if any) at a parameterless block!
      have hfailMatch : ∀ (pbS pbT : PrimBlock),
          CoreToFullSsa.instr edit.original env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) p) = some (.prim pbS) →
          CoreToFullSsa.instr env.after env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) q) = some (.prim pbT) →
          match pbS.failBlock, pbT.failBlock with
          | none, none => True
          | some fS, some fT => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
              Bsm.InstrFailBlock ins fb ∧
              edit.original.blocks.val[fb.val]? = some oldFb ∧ oldFb.params.val = [] ∧
              fS = CoreToFullSsa.blockPc edit.original env.base fb.val ∧
              fT = CoreToFullSsa.blockPc env.after env.base fb.val
          | _, _ => False := fun pbS pbT hS hT =>
        prim_failBlock_match (fun v hv => env.after_valTypes_eq hv)
          (fun d hd => (hplain d hd).1) huses hS hT
      -- Helper: for any `.prim` instruction, `pbS.op = pbT.op` and `pbS.args = pbT.args`!
      have hprimS := fun (pbS pbT : PrimBlock) (ds : List ssa.ValId)
          (hS : blkS = .prim pbS) (hT : blkT = .prim pbT)
          (hop : pbS.op = pbT.op)
          (hargs : pbS.args.mapM (Operand.read s.frame.regs) = pbT.args.mapM (Operand.read t.frame.regs))
          (hrS : pbS.replacements = ds.map (CoreToFullSsa.slot env.entry))
          (hrT : pbT.replacements = ds.map (CoreToFullSsa.slot env.entry))
          (hdsEq : ds = verifierDestinations ins)
          (hdsP : ∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d) =>
        unbox_step_prim_inFi (htr := htr) runtime env hrel hold hinsAt hnew hreach hpos halNext hpcS hpcT (by omega)
          hhsS hhsT hcS hcT hregs (hS ▸ hcodeS') (hT ▸ hcodeT') hop hargs hrS hrT hdsEq hdsP
          (hfailMatch pbS pbT (hS ▸ hprojS) (hT ▸ hprojT))
      -- Helper: for any `.prim` instruction whose `hprojS` and `hprojT` produce `.prim pbS`/`.prim pbT`,
      -- we only need `pbS.op = pbT.op`, `pbS.args = pbT.args`, and `pbS.args` reads agree!
      cases ins with
      | ConstSmall dst n =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hvt := env.after_valTypes_eq hdP.1
        have hS' : Option.bind (match edit.original.val_types.val[dst.val]? with
            | some .Term => some (FullVal.int n.val)
            | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
            | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
            | _ => none) (fun v => some (Block.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)) = some blkS := hprojS
        have hT' : Option.bind (match env.after.val_types.val[dst.val]? with
            | some .Term => some (FullVal.int n.val)
            | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
            | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
            | _ => none) (fun v => some (Block.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)) = some blkT := hprojT
        rw [hvt] at hT'
        obtain ⟨vS, hvS, heqS⟩ := Option.bind_eq_some_iff.mp hS'
        obtain ⟨vT, hvT, heqT⟩ := Option.bind_eq_some_iff.mp hT'
        cases Option.some.inj (hvS.symm.trans hvT)
        exact hprimS _ _ [dst] (Option.some.inj heqS).symm (Option.some.inj heqT).symm rfl rfl rfl rfl rfl (by simpa using hdP)
      | ConstAtom dst _ | ConstNil dst =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl rfl rfl rfl rfl (by simpa using hdP)
      | ConstLiteral dst litId =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        obtain ⟨valS, hlitS, hblkS⟩ := CoreToFullSsa.instr_literal_resolved hprojS
        obtain ⟨valT, hlitT, hblkT⟩ := CoreToFullSsa.instr_literal_resolved hprojT
        have htabEq : CoreToFullSsa.literalTable q = CoreToFullSsa.literalTable p := by
          rw [CoreToFullSsa.literalTable_congr (p := q) (q := p) (by rw [edit.tables]) (by rw [edit.tables])]
        rw [htabEq, hlitS] at hlitT
        cases Option.some.inj (Option.some.inj hlitT)
        exact hprimS _ _ [dst] hblkS hblkT rfl rfl rfl rfl rfl (by simpa using hdP)
      | ConstFloatBits dst bits =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hvt := env.after_valTypes_eq hdP.1
        have hS' : (match edit.original.val_types.val[dst.val]? with
            | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | _ => none) = some blkS := hprojS
        have hT' : (match env.after.val_types.val[dst.val]? with
            | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | _ => none) = some blkT := hprojT
        rw [hvt] at hT'
        cases hty : edit.original.val_types.val[dst.val]? with
        | none => simp [hty] at hS'
        | some ty =>
          cases ty with
          | Term =>
            simp only [hty, Option.some.injEq] at hS' hT'
            exact hprimS _ _ [dst] hS'.symm hT'.symm rfl rfl rfl rfl rfl (by simpa using hdP)
          | F64 =>
            simp only [hty, Option.some.injEq] at hS' hT'
            exact hprimS _ _ [dst] hS'.symm hT'.symm rfl rfl rfl rfl rfl (by simpa using hdP)
          | _ => simp [hty] at hS'
      | BoxI64 dst src | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hsrcLt : src.val < edit.original.val_types.val.length := huses src (by simp [allInstrOperands])
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (by simpa using unboxRegs_read_orig_list env hregs (us := [src]) (by simpa using hsrcLt))
          rfl rfl rfl (by simpa using hdP)
      | UnboxI64 dst src fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hsrcLt : src.val < edit.original.val_types.val.length := huses src (by simp [allInstrOperands])
        have hS' : Option.bind (contEval edit.original env.base (some fail)) (fun exit =>
            some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand env.entry src], [CoreToFullSsa.slot env.entry dst], exit⟩)) = some blkS := hprojS
        have hT' : Option.bind (contEval env.after env.base (some fail)) (fun exit =>
            some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand env.entry src], [CoreToFullSsa.slot env.entry dst], exit⟩)) = some blkT := hprojT
        obtain ⟨exS, _, heqS⟩ := Option.bind_eq_some_iff.mp hS'
        obtain ⟨exT, _, heqT⟩ := Option.bind_eq_some_iff.mp hT'
        exact hprimS _ _ [dst] (Option.some.inj heqS).symm (Option.some.inj heqT).symm rfl
          (by simpa using unboxRegs_read_orig_list env hregs (us := [src]) (by simpa using hsrcLt))
          rfl rfl rfl (by simpa using hdP)
      | Add dst lhs rhs fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        obtain ⟨_, _, hS⟩ := arithEval_spec hprojS
        obtain ⟨_, _, hT⟩ := arithEval_spec hprojT
        exact hprimS _ _ [dst] hS hT (by simp only [isI64Eval, hvtD])
          (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl rfl (by simpa using hdP)
      | Sub dst lhs rhs fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        obtain ⟨_, _, hS⟩ := arithEval_spec hprojS
        obtain ⟨_, _, hT⟩ := arithEval_spec hprojT
        exact hprimS _ _ [dst] hS hT (by simp only [isI64Eval, hvtD])
          (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl rfl (by simpa using hdP)
      | Mul dst lhs rhs fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        obtain ⟨_, _, hS⟩ := arithEval_spec hprojS
        obtain ⟨_, _, hT⟩ := arithEval_spec hprojT
        exact hprimS _ _ [dst] hS hT (by simp only [isI64Eval, hvtD])
          (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl rfl (by simpa using hdP)
      | IntDiv dst lhs rhs fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        obtain ⟨rS, _, hrS, _, hS⟩ := intDiv_spec hprojS
        obtain ⟨rT, _, hrT, _, hT⟩ := intDiv_spec hprojT
        rw [divRawEval, hvtD, hvtL, hvtR] at hrT; rw [divRawEval] at hrS; rw [hrS] at hrT; cases Option.some.inj hrT
        exact hprimS _ _ [dst] hS hT rfl
          (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl rfl (by simpa using hdP)
      | IntRem dst lhs rhs fail =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        obtain ⟨rS, _, hrS, _, hS⟩ := intRem_spec hprojS
        obtain ⟨rT, _, hrT, _, hT⟩ := intRem_spec hprojT
        rw [divRawEval, hvtD, hvtL, hvtR] at hrT; rw [divRawEval] at hrS; rw [hrS] at hrT; cases Option.some.inj hrT
        exact hprimS _ _ [dst] hS hT rfl
          (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl rfl (by simpa using hdP)
      | CmpEq dst lhs rhs =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        have hS' : (if ((match edit.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match edit.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison true edit.original.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkS := hprojS
        have hT' : (if ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison true env.after.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkT := hprojT
        cases hoS : CoreToFullSsa.intComparison true edit.original.val_types.val[dst.val]? with
        | none => simp [hoS] at hS'
        | some opS =>
          rw [hvtD, hoS] at hT'
          rw [hoS] at hS'
          have hS'' : blkS = Block.prim ⟨opS, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩ := by
            by_cases hc : ((match edit.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                           (match edit.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) = true
            · rw [ite_eq_left hc] at hS'; exact (Option.some.inj hS').symm
            · rw [ite_eq_right hc] at hS'; cases hS'
          have hT'' : blkT = Block.prim ⟨opS, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩ := by
            by_cases hc : ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                           (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) = true
            · rw [ite_eq_left hc] at hT'; exact (Option.some.inj hT').symm
            · rw [ite_eq_right hc] at hT'; cases hT'
          exact hprimS _ _ [dst] hS'' hT'' rfl
            (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
            rfl rfl rfl (by simpa using hdP)
      | CmpLt dst lhs rhs =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        have hS' : (if ((match edit.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match edit.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison false edit.original.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkS := hprojS
        have hT' : (if ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison false env.after.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkT := hprojT
        cases hoS : CoreToFullSsa.intComparison false edit.original.val_types.val[dst.val]? with
        | none => simp [hoS] at hS'
        | some opS =>
          rw [hvtD, hoS] at hT'
          rw [hoS] at hS'
          have hS'' : blkS = Block.prim ⟨opS, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩ := by
            by_cases hc : ((match edit.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                           (match edit.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) = true
            · rw [ite_eq_left hc] at hS'; exact (Option.some.inj hS').symm
            · rw [ite_eq_right hc] at hS'; cases hS'
          have hT'' : blkT = Block.prim ⟨opS, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩ := by
            by_cases hc : ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                           (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) = true
            · rw [ite_eq_left hc] at hT'; exact (Option.some.inj hT').symm
            · rw [ite_eq_right hc] at hT'; cases hT'
          exact hprimS _ _ [dst] hS'' hT'' rfl
            (by simpa using unboxRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
            rfl rfl rfl (by simpa using hdP)
      | Send dst pid msg _ =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have hpLt : pid.val < edit.original.val_types.val.length := huses pid (by simp [allInstrOperands])
        have hmLt : msg.val < edit.original.val_types.val.length := huses msg (by simp [allInstrOperands])
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (by simpa using unboxRegs_read_orig_list env hregs (us := [pid, msg]) (by simp [hpLt, hmLt]))
          rfl rfl rfl (by simpa using hdP)
      | MakeTuple dst args _ =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length := huses
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (unboxRegs_read_orig_list env hregs haLt) rfl rfl rfl (by simpa using hdP)
      | MakeFun dst id free =>
        have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
        have haLt : ∀ u ∈ free.val, u.val < edit.original.val_types.val.length := huses
        simp only [CoreToFullSsa.instr, Bind.bind, Option.bind] at hprojS hprojT
        cases hcS : (CoreToFullSsa.programLink (funIndex := none) p).callee id with
        | none => rw [hcS] at hprojS; cases hprojS
        | some cal =>
          obtain ⟨fS, pcS⟩ := cal
          obtain ⟨fT, pcT, hcT, hmodF, _, _, _, _, _⟩ := unbox_callee_rel_fi env id fS pcS hcS
          rw [hcS] at hprojS; rw [hcT] at hprojT
          dsimp only at hprojS hprojT
          simp only [CoreToFullSsa.programLink_closureKey] at hprojS hprojT
          cases hfnS : (CoreToFullSsa.programLink (funIndex := none) p).funs fS.mod_atom.val id.val with
          | none => rw [hfnS] at hprojS; cases hprojS
          | some feS =>
            have hfnS' : source.funs fS.mod_atom.val id.val = some feS := by
              rw [env.info.funsTables.1]; exact hfnS
            obtain ⟨feT, hfnT', hsigEq, _⟩ := env.info.funsRelS fS.mod_atom.val id.val feS hfnS'
            have hfnT : (CoreToFullSsa.programLink (funIndex := none) q).funs fT.mod_atom.val id.val = some feT := by
              rw [hmodF, ← env.info.funsTables.2]; exact hfnT'
            rw [hfnS] at hprojS; rw [hfnT] at hprojT
            dsimp only at hprojS hprojT
            rw [hsigEq] at hprojT
            split at hprojS
            · rename_i hcap
              rw [ite_eq_left hcap] at hprojT
              cases hprojS; cases hprojT
              exact hprimS _ _ [dst] rfl rfl (by rw [hmodF]) (unboxRegs_read_orig_list env hregs haLt)
                rfl rfl rfl (by simpa using hdP)
            · cases hprojS
      | RecvRemove | HeapCheck _ | Line _ =>
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [] hprojS.symm hprojT.symm rfl rfl rfl rfl rfl (by simp)
      | RedsCheck cost =>
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        subst hprojS; subst hprojT
        have hstepS : FullSsa.step runtime source s =
            let (tr, next) := s.charge runtime cost.val; .next tr next.advance := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
          rw [hcodeS']; rfl
        have hstepT : FullSsa.step runtime target t =
            let (tr, next) := t.charge runtime cost.val; .next tr next.advance := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
          rw [hcodeT']; rfl
        simp only [State.charge, hrel.proc] at hstepS hstepT
        refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl⟩
        exact UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
          hold hnew hreachNext (by omega) halNext
          (by simp only [State.advance, State.atPc, hpcS, Nat.add_assoc])
          (by simp only [State.advance, State.atPc, hpcT, Nat.add_assoc])
          hhsS hhsT hcS hcT (unboxRegs_step_noop env hregs hold hinsAt hreach rfl)
      | Prim dsts op args fail =>
        have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length := huses
        by_cases hbif : ∃ idx modAtom funAtom, op = .Bif idx modAtom funAtom ∧ fail = none
        · rcases hbif with ⟨idx, modAtom, funAtom, rfl, rfl⟩
          have hdsP : ∀ d ∈ dsts.val, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d := by
            intro d hd
            rcases hplain d (by simpa [verifierDestinations] using hd) with ⟨h1, h2 | ⟨_, _, _, hcon, _, _, _⟩⟩
            · exact ⟨h1, h2⟩
            · cases hcon
          cases hdv : dsts.val with
          | nil => simp [CoreToFullSsa.instr, hdv] at hprojS
          | cons d0 drest =>
            cases drest with
            | cons _ _ => simp [CoreToFullSsa.instr, hdv] at hprojS
            | nil =>
              simp only [CoreToFullSsa.instr, hdv, Option.some.injEq] at hprojS hprojT
              subst hprojS; subst hprojT
              have hstepS : FullSsa.step runtime source s =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                  | some vals => callExt runtime source.exports source.funs s modAtom.val funAtom.val vals (.keep (CoreToFullSsa.slot env.entry d0))
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
                rw [hcodeS']; rfl
              have hstepT : FullSsa.step runtime target t =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                  | some vals => callExt runtime target.exports target.funs t modAtom.val funAtom.val vals (.keep (CoreToFullSsa.slot env.entry d0))
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
                rw [hcodeT']; rfl
              have hreadEq := unboxRegs_read_orig_list env hregs haLt
              cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none =>
                apply retained_stuck runtime env
                rw [hstepT, hreadT]
              | some vals =>
                rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
                simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
                have hd0P : d0.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d0 :=
                  hdsP d0 (by simp [hdv])
                refine unbox_invokeExport_step runtime env
                  (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT
                  (hmkCont [d0] (by simp [verifierDestinations, hdv]) (by simpa using hd0P)
                    (mode := .keep (CoreToFullSsa.slot env.entry d0)) rfl rfl rfl)
                  (fun val => UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                    hold hnew hreachNext (by omega) halNext
                    (by simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                    (by simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
                    hhsS hhsT hcS hcT (unboxRegs_write_plain env hregs hold hinsAt hreach
                      (by simp [verifierDestinations, hdv]) hd0P.1 hd0P.2 val))
        · by_cases hfb : ∃ d0 raw, op = .FloatBox ∧ fail = none ∧ dsts.val = [d0] ∧ args.val = [raw] ∧ Known edit.certain d0
          · -- Pre-existing `.Prim [d0] .FloatBox [raw] none` with `Known d0` (`FKind.Box raw` reuse)!
            rcases hfb with ⟨d0, raw, rfl, rfl, hdvs, havs, hknownD0⟩
            have hplD0 := hplain d0 (by simp [verifierDestinations, hdvs])
            have hd0Lt : d0.val < edit.original.val_types.val.length := hplD0.1
            have hboxD0 : edit.kinds.val[d0.val]? = some (.Box raw) := by
              rcases hplD0.2 with hnk | ⟨raw', dsts', args', hEq, _, ha', hk'⟩
              · exact False.elim (hnk hknownD0)
              · cases hEq
                rw [havs] at ha'
                cases List.cons.inj ha' |>.1
                exact hk'
            obtain ⟨trS, exS, htrS, hexS, hblkS⟩ := primEval_nonBif (f := edit.original) (base := env.base) hbif hprojS
            obtain ⟨trT, exT, htrT, hexT, hblkT⟩ := primEval_nonBif (f := env.after) (base := env.base) hbif hprojT
            have htrEq : trS = .floatBox := by
              simp only [CoreToFullSsa.prim, Option.some.injEq] at htrS; exact htrS.symm
            have htrEqT : trT = .floatBox := by
              simp only [CoreToFullSsa.prim, Option.some.injEq] at htrT; exact htrT.symm
            have hexEqS : exS = none := cont_spec hexS
            have hexEqT : exT = none := cont_spec hexT
            subst htrEq; subst htrEqT; subst hexEqS; subst hexEqT
            have hrawLt : raw.val < edit.original.val_types.val.length := haLt raw (by simp [havs])
            have hreadEq := unboxRegs_read_orig env hregs hrawLt
            have hstepS : FullSsa.step runtime source s =
                execPrim runtime s ⟨.floatBox, [CoreToFullSsa.operand env.entry raw],
                  [CoreToFullSsa.slot env.entry d0], none⟩ := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS', hblkS, hdvs, havs]; rfl
            have hstepT : FullSsa.step runtime target t =
                execPrim runtime t ⟨.floatBox, [CoreToFullSsa.operand env.entry raw],
                  [CoreToFullSsa.slot env.entry d0], none⟩ := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT', hblkT, hdvs, havs]; rfl
            cases hrawT : (CoreToFullSsa.operand env.entry raw).read t.frame.regs with
            | none =>
              apply retained_stuck runtime env
              simp only [hstepT, execPrim, List.mapM_cons, hrawT]; rfl
            | some vRaw =>
              have hrawS : (CoreToFullSsa.operand env.entry raw).read s.frame.regs = some vRaw :=
                hreadEq.trans hrawT
              cases vRaw with
              | f64 bits =>
                have hrawT' : t.frame.regs (CoreToFullSsa.slot env.entry raw) = some (.f64 bits) := by
                  simpa [CoreToFullSsa.operand, Operand.read] using hrawT
                have hstepS' : FullSsa.step runtime source s =
                    .next [] (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot env.entry d0) (.floatBits bits))) := by
                  rw [hstepS]; simp only [execPrim, List.mapM_cons, List.mapM_nil, hrawS]; rfl
                have hstepT' : FullSsa.step runtime target t =
                    .next [] (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry d0) (.floatBits bits))) := by
                  rw [hstepT]; simp only [execPrim, List.mapM_cons, List.mapM_nil, hrawT]; rfl
                have hpcS' : (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot env.entry d0) (.floatBits bits))).frame.point =
                    ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩ := by
                  simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc]
                have hpcT' : (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry d0) (.floatBits bits))).frame.point =
                    ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩ := by
                  simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc]
                refine retained_step_one runtime env hstepS' hstepT' rfl ⟨?_, hrel.stack, hrel.proc⟩
                exact UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                  hold hnew hreachNext (by omega) halNext hpcS' hpcT' hhsS hhsT hcS hcT
                  (unboxRegs_write_box env hregs hold hinsAt hreach hdvs havs hd0Lt hknownD0 hboxD0 hrawT')
              | _ =>
                apply retained_stuck runtime env
                rw [hstepT]; simp only [execPrim, List.mapM_cons, List.mapM_nil, hrawT]; rfl
          · have hdsP : ∀ d ∈ dsts.val, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d := by
              intro d hd
              rcases hplain d (by simpa [verifierDestinations] using hd) with ⟨h1, h2 | ⟨raw', dsts', args', hEq, hdv', hav', _⟩⟩
              · exact ⟨h1, h2⟩
              · cases hEq
                refine ⟨h1, fun hk => hfb ⟨d, raw', rfl, rfl, hdv', hav', hk⟩⟩
            obtain ⟨trS, _, htrS, _, hblkS⟩ := primEval_nonBif hbif hprojS
            obtain ⟨trT, _, htrT, _, hblkT⟩ := primEval_nonBif hbif hprojT
            cases Option.some.inj (htrS.symm.trans htrT)
            exact hprimS _ _ dsts.val hblkS hblkT
              (CoreToFullSsa.resultRep_congr (fun d hd => after_valueType_eq env (hdsP d hd).1) _).symm
              (unboxRegs_read_orig_list env hregs haLt) rfl rfl rfl hdsP
      | CallDirect dsts id args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length := huses
          have hdsP : ∀ d ∈ dsts.val, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d :=
            fun d hd => hplainNonPrim (by rintro _ _ _ h; cases h) d (by simpa [verifierDestinations] using hd)
          have hprojT' : CoreToFullSsa.instr edit.original env.base env.entry (.CallDirect dsts id args none)
              (CoreToFullSsa.programLink (funIndex := none) q) = some blkT := by
            have hmodEqF : env.after.mod_atom.val = edit.original.mod_atom.val := congrArg (·.val) env.after_modAtom
            simpa only [CoreToFullSsa.instr, hmodEqF] using hprojT
          simp only [CoreToFullSsa.instr] at hprojS hprojT'
          obtain ⟨tmS, htmS, rfl⟩ := Option.map_eq_some_iff.mp hprojS
          obtain ⟨tmT, htmT, rfl⟩ := Option.map_eq_some_iff.mp hprojT'
          rcases CoreToFullSsa.directCall_relocate_info
              (Rel := Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length)
              htmS htmT (unbox_callee_rel_fi env) env.info.exportIdEq with
            ⟨sp, tp, reps, rfl, rfl, htar⟩ | ⟨m, n, rfl, rfl⟩
          · -- Local direct/worker call
            have hreadEq := unboxRegs_read_orig_list env hregs haLt
            cases reps with
            | none =>
              have hstepS : FullSsa.step runtime source s =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                  | some vals => callLocal runtime s sp vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry)))
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
                rw [hcodeS']; rfl
              have hstepT : FullSsa.step runtime target t =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                  | some vals => callLocal runtime t tp vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry)))
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
                rw [hcodeT']; rfl
              cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
              | some vals =>
                have hlenV : vals.length = args.val.length := by
                  have := list_mapM_length_u hreadT; simpa using this
                rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
                simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hpcS, hpcT, TracedStep.prepend] at hstepS hstepT
                refine retained_step_one runtime env hstepS hstepT rfl
                  ⟨unbox_callee_frame env (hlenV ▸ htar),
                   .cons (hmkCont dsts.val rfl hdsP (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl) hrel.stack, rfl⟩
            | some rs =>
              have hstepS : FullSsa.step runtime source s =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                  | some vals => if CallRep.acceptsAll rs vals then callLocal runtime s sp vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) else TracedStep.stuck
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
                rw [hcodeS']; rfl
              have hstepT : FullSsa.step runtime target t =
                  match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                  | some vals => if CallRep.acceptsAll rs vals then callLocal runtime t tp vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) else TracedStep.stuck
                  | none => TracedStep.stuck := by
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
                rw [hcodeT']; rfl
              cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
              | some vals =>
                by_cases hacc : CallRep.acceptsAll rs vals
                · have hlenV : vals.length = args.val.length := by
                    have := list_mapM_length_u hreadT; simpa using this
                  simp only [hreadEq, hreadT, hacc, ↓reduceIte] at hstepS
                  simp only [hreadT, hacc, ↓reduceIte] at hstepT
                  simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hpcS, hpcT, TracedStep.prepend] at hstepS hstepT
                  refine retained_step_one runtime env hstepS hstepT rfl
                    ⟨unbox_callee_frame env (hlenV ▸ htar),
                     .cons (hmkCont dsts.val rfl hdsP (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl) hrel.stack, rfl⟩
                · apply retained_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
          · -- Export call
            have hreadEq := unboxRegs_read_orig_list env hregs haLt
            have hstepS : FullSsa.step runtime source s =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                | some vals => callExt runtime source.exports source.funs s m n vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry)))
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS']; rfl
            have hstepT : FullSsa.step runtime target t =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                | some vals => callExt runtime target.exports target.funs t m n vals (.keepMany (dsts.val.map (CoreToFullSsa.slot env.entry)))
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT']; rfl
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
              simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
              refine unbox_invokeExport_step runtime env
                (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT
                (hmkCont dsts.val rfl hdsP (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl)
                (fun val => by
                  cases hd : dsts.val with
                  | nil => trivial
                  | cons d0 drest =>
                    cases drest with
                    | cons _ _ => trivial
                    | nil =>
                      have hd0P := hdsP d0 (by simp [hd])
                      exact UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                        hold hnew hreachNext (by omega) halNext
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
                        hhsS hhsT hcS hcT (unboxRegs_write_plain env hregs hold hinsAt hreach
                          (by simp [verifierDestinations, hd]) hd0P.1 hd0P.2 val))
      | CallBif dst modAtom funAtom args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length := huses
          have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
          simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
          subst hprojS; subst hprojT
          have hstepS : FullSsa.step runtime source s =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
              | some vals => callExt runtime source.exports source.funs s modAtom.val funAtom.val vals (.keep (CoreToFullSsa.slot env.entry dst))
              | none => .stuck := by
            change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
            rw [hcodeS']; rfl
          have hstepT : FullSsa.step runtime target t =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | some vals => callExt runtime target.exports target.funs t modAtom.val funAtom.val vals (.keep (CoreToFullSsa.slot env.entry dst))
              | none => .stuck := by
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
            rw [hcodeT']; rfl
          have hreadEq := unboxRegs_read_orig_list env hregs haLt
          cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
          | some vals =>
            rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
            simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
            refine unbox_invokeExport_step runtime env
              (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
              (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
              ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT
              (hmkCont [dst] rfl (by simpa using hdP) (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
              (fun val => UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                hold hnew hreachNext (by omega) halNext
                (by simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                (by simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
                hhsS hhsT hcS hcT (unboxRegs_write_plain env hregs hold hinsAt hreach rfl hdP.1 hdP.2 val))
      | CallApply dst modV funV args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hmLt : modV.val < edit.original.val_types.val.length := huses modV (by simp [allInstrOperands])
          have hfLt : funV.val < edit.original.val_types.val.length := huses funV (by simp [allInstrOperands])
          have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
            fun u hu => huses u (by simp [allInstrOperands, hu])
          have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
          simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
          subst hprojS; subst hprojT
          have hstepS : FullSsa.step runtime source s =
              match (CoreToFullSsa.operand env.entry modV).read s.frame.regs,
                    (CoreToFullSsa.operand env.entry funV).read s.frame.regs,
                    (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
              | some mv, some fv, some vals => apply runtime source.exports source.funs s mv fv vals (.keep (CoreToFullSsa.slot env.entry dst))
              | _, _, _ => .stuck := by
            change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
            rw [hcodeS']; rfl
          have hstepT : FullSsa.step runtime target t =
              match (CoreToFullSsa.operand env.entry modV).read t.frame.regs,
                    (CoreToFullSsa.operand env.entry funV).read t.frame.regs,
                    (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | some mv, some fv, some vals => apply runtime target.exports target.funs t mv fv vals (.keep (CoreToFullSsa.slot env.entry dst))
              | _, _, _ => .stuck := by
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
            rw [hcodeT']; rfl
          rw [unboxRegs_read_orig env hregs hmLt, unboxRegs_read_orig env hregs hfLt,
              unboxRegs_read_orig_list env hregs haLt] at hstepS
          cases hmR : (CoreToFullSsa.operand env.entry modV).read t.frame.regs with
          | none => apply retained_stuck runtime env; rw [hstepT, hmR]
          | some mv =>
            cases hfR : (CoreToFullSsa.operand env.entry funV).read t.frame.regs with
            | none => apply retained_stuck runtime env; rw [hstepT, hmR, hfR]
            | some fv =>
              cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none => apply retained_stuck runtime env; rw [hstepT, hmR, hfR, haR]
              | some vals =>
                rw [hmR, hfR, haR] at hstepS hstepT
                simp only [apply, State.charge, hrel.proc] at hstepS hstepT
                cases mv with
                | atom m =>
                  cases fv with
                  | atom n =>
                    have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
                        (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
                      intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
                    rw [hpreC] at hstepS hstepT
                    refine unbox_invokeExport_step runtime env
                      (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                      (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                      ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT
                      (hmkCont [dst] rfl (by simpa using hdP) (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
                      (fun val => UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                        hold hnew hreachNext (by omega) halNext
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
                        hhsS hhsT hcS hcT (unboxRegs_write_plain env hregs hold hinsAt hreach rfl hdP.1 hdP.2 val))
                  | _ =>
                    have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact retained_done runtime env hstepS hstepT rfl
                | _ =>
                  have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                  rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                  rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                  simp only [TracedStep.prepend] at hstepS hstepT
                  exact retained_done runtime env hstepS hstepT rfl
      | CallFun dst funId args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hfLt : funId.val < edit.original.val_types.val.length := huses funId (by simp [allInstrOperands])
          have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
            fun u hu => huses u (by simp [allInstrOperands, hu])
          have hdP := hplainNonPrim (by rintro _ _ _ h; cases h) dst (by simp [verifierDestinations])
          simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
          subst hprojS; subst hprojT
          have hstepS : FullSsa.step runtime source s =
              match (CoreToFullSsa.operand env.entry funId).read s.frame.regs,
                    (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
              | some fv, some vals => callFun runtime source.exports source.funs s fv vals (.keep (CoreToFullSsa.slot env.entry dst))
              | _, _ => .stuck := by
            change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
            rw [hcodeS']; rfl
          have hstepT : FullSsa.step runtime target t =
              match (CoreToFullSsa.operand env.entry funId).read t.frame.regs,
                    (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | some fv, some vals => callFun runtime target.exports target.funs t fv vals (.keep (CoreToFullSsa.slot env.entry dst))
              | _, _ => .stuck := by
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
            rw [hcodeT']; rfl
          rw [unboxRegs_read_orig env hregs hfLt, unboxRegs_read_orig_list env hregs haLt] at hstepS
          cases hfR : (CoreToFullSsa.operand env.entry funId).read t.frame.regs with
          | none => apply retained_stuck runtime env; rw [hstepT, hfR]
          | some fv =>
            cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply retained_stuck runtime env; rw [hstepT, hfR, haR]
            | some vals =>
              rw [hfR, haR] at hstepS hstepT
              simp only [callFun, State.charge, hrel.proc] at hstepS hstepT
              cases fv with
              | fn ftarget captures =>
                cases ftarget with
                | «local» m idx arity =>
                  dsimp only at hstepS hstepT
                  by_cases har : vals.length ≠ arity
                  · rw [ite_eq_left har] at hstepS hstepT
                    have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact retained_done runtime env hstepS hstepT rfl
                  · simp only [har, ↓reduceIte] at hstepS hstepT
                    cases hft : target.funs m idx with
                    | none =>
                      have hfsNone : source.funs m idx = none := by
                        cases found : source.funs m idx with
                        | none => rfl
                        | some se =>
                          obtain ⟨te, hte, _⟩ := env.info.funsRelS m idx se found
                          rw [hft] at hte
                          cases hte
                      simp only [hft] at hstepT
                      simp only [hfsNone] at hstepS
                      have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                      rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                      rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                      simp only [TracedStep.prepend] at hstepS hstepT
                      exact retained_done runtime env hstepS hstepT rfl
                    | some te =>
                      obtain ⟨se, hfs, hsig, hrelPc⟩ := env.info.funsRelT m idx te hft
                      simp only [hfs, hsig] at hstepS
                      simp only [hft] at hstepT
                      by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
                      · simp only [hsigOk, ↓reduceIte, enterCall, TracedStep.prepend] at hstepS hstepT
                        have hlenApp : (vals ++ captures).length = te.signature.arity + te.signature.captures := by
                          have haEq : vals.length = arity := Classical.not_not.mp har
                          rw [List.length_append, haEq, hsigOk]
                        have hentryLenEq : edit.original.param_types.val.length = env.entry.length :=
                          hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
                            (by simpa [List.head?_eq_getElem?] using env.entryS)
                        have hfnFrame : UnboxFrameRel env
                            ⟨⟨m, se.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩
                            ⟨⟨m, te.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩ := by
                          rcases hrelPc with ⟨rfl, hpcSe, hpcTe, _, hsum⟩ | ⟨hdisj, hpcTe⟩
                          · rw [hpcSe, hpcTe]
                            exact unbox_entry_fi_frame env (le_of_eq (hlenApp.trans (hsum.trans hentryLenEq)))
                          · have hpts := Bsm.hoistExtRelocation_points_reloc
                              (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
                              (lenBefore := env.lenS) (lenAfter := env.lenT) m se.pc hdisj
                            exact unbox_entry_ext_frame env (by simpa only [UnboxEnv.extLayout, Bsm.hoistRelocPc, ← hpcTe] using hpts)
                        exact retained_step_one runtime env hstepS hstepT rfl
                          ⟨hfnFrame, .cons (hmkCont [dst] rfl (by simpa using hdP) (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl) hrel.stack, rfl⟩
                      · simp only [hsigOk, ↓reduceIte] at hstepS hstepT
                        have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                        rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                        rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                        simp only [TracedStep.prepend] at hstepS hstepT
                        exact retained_done runtime env hstepS hstepT rfl
                | exported m n arity =>
                  by_cases har : vals.length = arity
                  · simp only [har, ↓reduceIte] at hstepS hstepT
                    have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
                        (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
                      intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
                    rw [hpreC] at hstepS hstepT
                    refine unbox_invokeExport_step runtime env
                      (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                      (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                      ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT
                      (hmkCont [dst] rfl (by simpa using hdP) (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
                      (fun val => UnboxFrameRel.aligned b (pos + 1) (off + 1) oldBlk midBlk newBlk hbr htr
                        hold hnew hreachNext (by omega) halNext
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
                        hhsS hhsT hcS hcT (unboxRegs_write_plain env hregs hold hinsAt hreach rfl hdP.1 hdP.2 val))
                  · simp only [har, ↓reduceIte] at hstepS hstepT
                    have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact retained_done runtime env hstepS hstepT rfl
                | legacy _ =>
                  have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                  dsimp only at hstepS hstepT
                  rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                  rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                  simp only [TracedStep.prepend] at hstepS hstepT
                  exact retained_done runtime env hstepS hstepT rfl
              | _ =>
                have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                dsimp only at hstepS hstepT
                rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT
                exact retained_done runtime env hstepS hstepT rfl
      | _ => simp [CoreToFullSsa.instr] at hprojS

end Complete

end BeamcProofs.Opt.Extracted.Unbox
