/-
  Front A-23: Concrete Zero-Callback Bridge for `opt.unbox.unbox_ints` on `CoreToFullSsa.program`

  Part 4 (`UnboxIntsInstrSite.lean`):
  - Site Handler 4a (`unboxInts_site_aligned_instr`): covers all instructions inside `fi`
    (`constEmit`, `arithEmit`, `keep` with `.BoxI64`, and `keep` with all other `SsaInstr`s).
-/
import BeamcProofs.Opt.Extracted.UnboxIntsSites

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands list_mapM_length_u raise_eq_done)
open UnboxIntsEnv (intTargetOffset intTargetOffset_zero intTargetOffset_succ intTargetOffset_end intTargetOffset_getElem)

section InstrSite

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : IntRewrite p q fi facts updated count}
  {hpwf : UnboxIntsProgramCoreWf p fi facts external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### Local `CoreToFullSsa.instr` decoding helpers (mirrors `UnboxFloatsComplete`) -/

private def contEvalI (f : ssa.SsaFunction) (base : Nat) : Option ssa.BlockId → Option (Option Nat)
  | none => some none
  | some id =>
    Option.bind f.blocks.val[id.val]? fun target =>
      if target.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base id.val)) else none

private def isI64EvalI (f : ssa.SsaFunction) (id : ssa.ValId) : Bool :=
  match f.val_types.val[id.val]? with
  | some .I64 => true
  | _ => false

private def arithEvalI (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (op : I64Op) (dst lhs rhs : ssa.ValId) (fail : Option ssa.BlockId) : Option Block :=
  Option.bind (contEvalI f base fail) fun exit =>
    let pr := if isI64EvalI f dst then (if fail.isNone then Prim.wrapI64 op else Prim.checkedI64 op) else
      if fail.isNone then (match op with | .add => .add | .sub => .sub | .mul => .mul)
      else Prim.fixnumChecked op
    some (Block.prim ⟨pr, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
      [CoreToFullSsa.slot entry dst], exit⟩)

private def divRawEvalI (f : ssa.SsaFunction) (dst lhs rhs : ssa.ValId) : Option Bool :=
  match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
  | some .Term, some .Term, some .Term => some false
  | some .I64, some .I64, some .I64 => some true
  | _, _, _ => none

private def divEvalI (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (remainder : Bool) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId) : Option Block := do
  let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
    | some .Term, some .Term, some .Term => some false
    | some .I64, some .I64, some .I64 => some true
    | _, _, _ => none
  let exit ← contEvalI f base (some fail)
  let prim := if remainder then Prim.intRem raw else Prim.intDiv raw
  return Block.prim ⟨prim, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
    [CoreToFullSsa.slot entry dst], exit⟩

private theorem arithEvalI_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {blk : Block}
    (h : arithEvalI f base entry op dst lhs rhs fail = some blk) :
    ∃ ex, contEvalI f base fail = some ex ∧
      blk = Block.prim ⟨if isI64EvalI f dst
          then (if fail.isNone then Prim.wrapI64 op else Prim.checkedI64 op)
          else if fail.isNone then (match op with | .add => .add | .sub => .sub | .mul => .mul)
            else Prim.fixnumChecked op,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ := by
  unfold arithEvalI at h
  cases hc : contEvalI f base fail with
  | none => simp [hc] at h
  | some ex =>
    rw [hc] at h; simp only [Option.bind_some, Option.some.injEq] at h
    cases op <;> exact ⟨ex, rfl, h.symm⟩

private theorem divEvalI_spec {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {rem : Bool} {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {blk : Block}
    (h : divEvalI f base entry rem dst lhs rhs fail = some blk) :
    ∃ raw ex, divRawEvalI f dst lhs rhs = some raw ∧
      contEvalI f base (some fail) = some ex ∧
      blk = Block.prim ⟨if rem then Prim.intRem raw else Prim.intDiv raw,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], ex⟩ := by
  unfold divEvalI at h
  cases hD : f.val_types.val[dst.val]? <;>
    cases hL : f.val_types.val[lhs.val]? <;>
    cases hR : f.val_types.val[rhs.val]? <;>
    simp only [hD, hL, hR, Bind.bind, Option.bind] at h
  all_goals try cases h
  cases ‹ssa.ValType› <;> cases ‹ssa.ValType› <;> cases ‹ssa.ValType› <;>
    dsimp only at h
  all_goals try cases h
  all_goals
    cases hc : contEvalI f base (some fail) with
    | none => simp [hc] at h
    | some ex =>
      simp only [hc, Pure.pure, Option.some.injEq] at h
      exact ⟨_, ex, by simp [divRawEvalI, hD, hL, hR], rfl, h.symm⟩

private def primEvalI (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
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
    Option.bind (contEvalI f base fail) fun exit =>
    some (Block.prim ⟨CoreToFullSsa.resultRep f dsts.val translated,
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), exit⟩)

private theorem primEvalI_nonBif {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dsts : Specret.Values} {op : ssa.PrimOp} {args : Specret.Values} {fail : Option ssa.BlockId}
    {blk : Block}
    (hnb : ¬ ∃ idx m fn, op = .Bif idx m fn ∧ fail = none)
    (h : primEvalI f base entry dsts op args fail = some blk) :
    ∃ tr ex, CoreToFullSsa.prim op = some tr ∧ contEvalI f base fail = some ex ∧
      blk = .prim ⟨CoreToFullSsa.resultRep f dsts.val tr, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), ex⟩ := by
  have h2 : (Option.bind (CoreToFullSsa.prim op) fun translated =>
      Option.bind (contEvalI f base fail) fun exit =>
      some (Block.prim ⟨CoreToFullSsa.resultRep f dsts.val translated,
        args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), exit⟩)) =
        some blk := by
    unfold primEvalI at h
    cases op with
    | Bif idx m fn =>
      cases fail with
      | none => exact absurd ⟨idx, m, fn, rfl, rfl⟩ hnb
      | some _ => exact h
    | _ => exact h
  obtain ⟨tr, hp, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ex, hc, heq⟩ := Option.bind_eq_some_iff.mp h3
  exact ⟨tr, ex, hp, hc, (Option.some.inj heq).symm⟩

private theorem contI_spec {f : ssa.SsaFunction} {base : Nat} {fail : Option ssa.BlockId} {out : Option Nat}
    (h : contEvalI f base fail = some out) :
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

private theorem prim_failBlock_matchI
    {fS fT : ssa.SsaFunction} {baseS baseT : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {linkS linkT : CoreToFullSsa.Link} {pbS pbT : PrimBlock}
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
      contEvalI fS baseS fail = some pbS.failBlock →
      contEvalI fT baseT fail = some pbT.failBlock →
      match pbS.failBlock, pbT.failBlock with
      | none, none => True
      | some fS', some fT' => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
          Bsm.InstrFailBlock ins fb ∧
          fS.blocks.val[fb.val]? = some oldFb ∧ oldFb.params.val = [] ∧
          fS' = CoreToFullSsa.blockPc fS baseS fb.val ∧
          fT' = CoreToFullSsa.blockPc fT baseT fb.val
      | _, _ => False := by
    intro fail hfbPred hcontS hcontT
    have cS := contI_spec hcontS
    have cT := contI_spec hcontT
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
        contEvalI f base (some fail) = some pb.failBlock := by
      intro f base pb link h
      have h' : Option.bind (contEvalI f base (some fail)) (fun exit =>
          some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand entry src], [CoreToFullSsa.slot entry dst], exit⟩)) =
          some (Block.prim pb) := h
      obtain ⟨ex, hc, heq⟩ := Option.bind_eq_some_iff.mp h'
      cases Option.some.inj heq; exact hc
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl)
      (extract fS baseS pbS linkS hS) (extract fT baseT pbT linkT hT)
  | IntDiv dst lhs rhs fail =>
    have hS' : divEvalI fS baseS entry false dst lhs rhs fail = some (Block.prim pbS) := hS
    have hT' : divEvalI fT baseT entry false dst lhs rhs fail = some (Block.prim pbT) := hT
    obtain ⟨_, exS, _, hcS, hblkS⟩ := divEvalI_spec hS'
    obtain ⟨_, exT, _, hcT, hblkT⟩ := divEvalI_spec hT'
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | IntRem dst lhs rhs fail =>
    have hS' : divEvalI fS baseS entry true dst lhs rhs fail = some (Block.prim pbS) := hS
    have hT' : divEvalI fT baseT entry true dst lhs rhs fail = some (Block.prim pbT) := hT
    obtain ⟨_, exS, _, hcS, hblkS⟩ := divEvalI_spec hS'
    obtain ⟨_, exT, _, hcT, hblkT⟩ := divEvalI_spec hT'
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck (some fail) (fun fb h => by cases Option.some.inj h; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    obtain ⟨exS, hcS, hblkS⟩ := arithEvalI_spec hS
    obtain ⟨exT, hcT, hblkT⟩ := arithEvalI_spec hT
    have hfS : pbS.failBlock = exS := by have := Block.prim.inj hblkS; rw [this]
    have hfT : pbT.failBlock = exT := by have := Block.prim.inj hblkT; rw [this]
    exact hcheck fail (fun fb h => by rw [h]; rfl) (hfS ▸ hcS) (hfT ▸ hcT)
  | Prim dsts op args fail =>
    have hnb : ¬ ∃ idx m fn, op = .Bif idx m fn ∧ fail = none := by
      rintro ⟨idx, m, fn, rfl, rfl⟩
      have h' : primEvalI fS baseS entry dsts (.Bif idx m fn) args none = some (Block.prim pbS) := hS
      unfold primEvalI at h'
      cases hd : dsts.val with
      | nil => simp [hd] at h'
      | cons d ds => cases ds <;> simp [hd] at h'
    obtain ⟨_, exS, _, hcS, hblkS⟩ := primEvalI_nonBif hnb hS
    obtain ⟨_, exT, _, hcT, hblkT⟩ := primEvalI_nonBif hnb hT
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

/-- Helper: extract element projection from `List.mapM`. -/
private theorem mapM_at {α β : Type} {fn : α → Option β} {xs : List α} {ys : List β}
    {i : Nat} {a : α} (hm : xs.mapM fn = some ys) (hi : xs[i]? = some a) :
    ∃ y, ys[i]? = some y ∧ fn a = some y := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [List.mapM_cons, Bind.bind, Option.bind] at hm
    cases hx : fn x with
    | none => simp [hx] at hm
    | some y =>
      cases hr : rest.mapM fn with
      | none => simp [hx, hr] at hm
      | some yrs =>
        simp only [hx, hr, Option.pure_def, Option.some.injEq] at hm
        subst hm
        cases i with
        | zero => simp at hi; subst hi; exact ⟨y, rfl, hx⟩
        | succ i' => exact ih (ys := yrs) hr hi

private theorem arith_proj_term_op {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {op : I64Op} {d l r : ssa.ValId} {pb : PrimBlock}
    (hproj : CoreToFullSsa.instr f base entry
      (match op with | .add => .Add d l r none | .sub => .Sub d l r none | .mul => .Mul d l r none)
      link = some (.prim pb))
    (hvt : f.val_types.val[d.val]? = some .Term) :
    pb.op = match op with | .add => .add | .sub => .sub | .mul => .mul := by
  have h1 : arithEvalI f base entry op d l r none = some (.prim pb) := by
    cases op <;> exact hproj
  obtain ⟨_, _, hblk⟩ := arithEvalI_spec h1
  have hni : isI64EvalI f d = false := by simp [isI64EvalI, hvt]
  rw [hni] at hblk
  have hop := congrArg PrimBlock.op (Block.prim.inj hblk)
  cases op <;> simpa using hop

private theorem termArith_eval_no_i64 {World : Type} {runtime : Runtime World}
    {m : Nat} {proc proc' : Process World} {op : I64Op} {vals results : List FullVal}
    {tr : Trace} {v : FullVal} {a : Int64}
    (heval : (match op with | .add => Prim.add | .sub => Prim.sub | .mul => Prim.mul).eval
      runtime m proc vals = .values results proc' tr)
    (hmem : v ∈ results) (hv : v = .i64 a) : False := by
  obtain ⟨w, rfl, hw⟩ := Prim.eval_boxed_arith_values runtime m proc op heval
  simp only [List.mem_singleton] at hmem
  subst hmem
  rcases hw with ⟨z, rfl⟩ | ⟨bits, rfl⟩ <;> cases hv

/-! ### Site Handler 4a: `unboxInts_site_aligned_instr` -/

theorem unboxInts_site_aligned_instr (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (hRange : env.factsInd = none →
      IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b pos : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hposLt : pos < oldBlk.instrs.val.length)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
      intTargetOffset hbm.boxes hbm.chunks pos)
    (hregs : env.UnboxIntsRegs b pos s.frame.regs t.frame.regs)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  generalize hinsDef : oldBlk.instrs.val[pos]'hposLt = ins
  have hinsAt : oldBlk.instrs.val[pos]? = some ins := by rw [← hinsDef]; exact List.getElem?_eq_getElem hposLt
  have hposCh : pos < hbm.chunks.length := by rw [hbm.chunksLen]; exact hposLt
  generalize hchDef : hbm.chunks[pos]'hposCh = ch
  have hch : hbm.chunks[pos]? = some ch := by rw [← hchDef]; exact List.getElem?_eq_getElem hposCh
  clear hinsDef hchDef
  have hemit := hbm.chunksEmit pos ins ch hinsAt hch
  have hcodeAll := congrArg (fun v => v.val) htr.code
  have huses : ∀ u ∈ allInstrOperands ins, u.val < edit.analysis.original.val_types.val.length :=
    (hpwf.usesInBounds _ edit.analysis.originalAt oldBlk (List.mem_of_getElem? hold)).1
      ins (List.mem_of_getElem? hinsAt)
  cases hemit with
  | @constEmit dst raw c hdLt hknD hkD hrawD =>
    -- Case 1: `.ConstSmall dst c` → `[.ConstSmall dst c, .ConstSmall raw c]`
    have hnewIns0 : newBlk.instrs.val[intTargetOffset hbm.boxes hbm.chunks pos]? = some (.ConstSmall dst c) := by
      rw [hcodeAll, hbm.instrsEq]
      simpa using intTargetOffset_getElem (boxes := hbm.boxes) (chunks := hbm.chunks) hch (k := 0) rfl
    have hcodeS := codeAt_source_instr env hmodS hold hinsAt hpcS
    have hcodeT := codeAt_target_instr env hmodT hnew hnewIns0 hpcT
    have hdstTermS : edit.analysis.original.val_types.val[dst.val]? = some .Term := by
      obtain ⟨k, hkAt, hcl⟩ := env.hkindCl (UScalar.cast .Usize dst) (by rw [cast_usize]; exact hdLt)
      rw [cast_usize] at hkAt; cases Option.some.inj (hkAt.symm.trans hkD)
      have hty := (classify_int_value_ne_no hcl (by intro h; cases h)).1
      rwa [cast_usize] at hty
    have hdstTermT : env.after.val_types.val[dst.val]? = some .Term :=
      (env.after_valTypes_eq hdLt).trans hdstTermS
    have hcodeS' : CoreToFullSsa.codeAt source s =
        some (.prim ⟨.move, [.constant (.int c.val)], [CoreToFullSsa.slot env.entry dst], none⟩) := by
      have h0 : CoreToFullSsa.codeAt source s =
          Option.bind (match edit.analysis.original.val_types.val[dst.val]? with
            | some .Term => some (FullVal.int c.val)
            | some .I64 => some (FullVal.i64 (Int64.ofInt c.val))
            | some .Bool => if c.val = 0 then some (FullVal.bool false) else if c.val = 1 then some (FullVal.bool true) else none
            | _ => none)
            (fun v => some (.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)) := hcodeS
      rw [hdstTermS] at h0; exact h0
    have hcodeT' : CoreToFullSsa.codeAt target t =
        some (.prim ⟨.move, [.constant (.int c.val)], [CoreToFullSsa.slot env.entry dst], none⟩) := by
      have h0 : CoreToFullSsa.codeAt target t =
          Option.bind (match env.after.val_types.val[dst.val]? with
            | some .Term => some (FullVal.int c.val)
            | some .I64 => some (FullVal.i64 (Int64.ofInt c.val))
            | some .Bool => if c.val = 0 then some (FullVal.bool false) else if c.val = 1 then some (FullVal.bool true) else none
            | _ => none)
            (fun v => some (.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry dst], none⟩)) := hcodeT
      rw [hdstTermT] at h0; exact h0
    obtain ⟨trS, hstepS, hobsS⟩ := (DualAbi.conversion_step (runtime := runtime) (program := source) hcodeS' rfl rfl rfl).transition
    obtain ⟨trT, hstepT, hobsT⟩ := (DualAbi.conversion_step (runtime := runtime) (program := target) hcodeT' rfl rfl rfl).transition
    refine intStep_one runtime env hstepS hstepT (by rw [hobsS, hobsT]) ⟨?_, hrel.stack, hrel.proc, hrel.sReach.next hstepS⟩
    exact UnboxIntsEnv.UnboxIntsFrameRel.constShadow b pos oldBlk midBlk newBlk hbm htr
      dst raw c s.frame.regs t.frame.regs hmodS hmodT hold hmid hnew hinsAt hch
      hdLt hknD hkD hrawD
      (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
      (by simp [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
      hregs rfl rfl hhsS hhsT hcS hcT
  | @arithEmit op dst l r raw sl sr hdLt hknD hkD hrawD hsl hsr =>
    -- Case 2: `arithmeticRow op dst l r` → `[arithmeticRow op raw sl sr, .BoxI64 dst raw]`
    have hnbD : ∀ x, edit.analysis.kinds.val[dst.val]? ≠ some (.Box x) := by
      intro x h; rw [hkD] at h; cases h
    obtain ⟨r', hr', _, _, hrawTy⟩ := env.shadow_of_known_fresh hknD hnbD
    cases Option.some.inj (hrawD.symm.trans hr')
    have hnewIns0 : newBlk.instrs.val[intTargetOffset hbm.boxes hbm.chunks pos]? =
        some (arithmeticRow op raw sl sr) := by
      rw [hcodeAll, hbm.instrsEq]
      simpa using intTargetOffset_getElem (boxes := hbm.boxes) (chunks := hbm.chunks) hch (k := 0) rfl
    have hcodeT := codeAt_target_instr env hmodT hnew hnewIns0 hpcT
    have hprojT := raw_arithmetic_projection (f := env.after) env.base env.entry
      (CoreToFullSsa.programLink (funIndex := none) q) (SpecLoop.arithmeticOp op) (dst := raw) (lhs := sl) (rhs := sr) hrawTy
    rw [← arithmeticRow_eq] at hprojT
    have hcodeT' := hcodeT.trans hprojT
    -- Extract `ArithmeticFacts` and `Known live l`, `Known live r`
    obtain ⟨k, hkAt, hcl⟩ := env.hkindCl (UScalar.cast .Usize dst) (by rw [cast_usize]; exact hdLt)
    rw [cast_usize] at hkAt; cases Option.some.inj (hkAt.symm.trans hkD)
    obtain ⟨_, _, _, _, _, _, _, _, ⟨af⟩⟩ := classify_int_value_ne_no hcl (by intro h; cases h)
    have ⟨hknL, hknR⟩ : Known edit.analysis.live l ∧ Known edit.analysis.live r := by
      have hcl' := env.hclosed (UScalar.cast .Usize dst) (by change (UScalar.cast .Usize dst).val < _; rw [cast_usize]; exact hdLt)
      have hcont : opt.util.BitSet.contains edit.analysis.live (UScalar.cast .Usize dst) = ok true := hknD
      have hAr := hcl' hcont
      rw [cast_usize, hkD] at hAr
      exact hAr
    -- Case-split on target's raw operand reads
    cases hreadL : t.frame.regs (CoreToFullSsa.slot env.entry sl) with
    | none =>
      apply intStep_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
      rw [hcodeT']; simp [exec, execPrim, CoreToFullSsa.operand, Operand.read, hreadL]
    | some vl =>
      cases vl with
      | i64 a =>
        cases hreadR : t.frame.regs (CoreToFullSsa.slot env.entry sr) with
        | none =>
          apply intStep_stuck runtime env
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
          rw [hcodeT']; simp [exec, execPrim, CoreToFullSsa.operand, Operand.read, hreadL, hreadR]
        | some vr =>
          cases vr with
          | i64 bVal =>
            -- Helper: relate `t.frame.regs (slot sArg) = some (.i64 val)` to `s.frame.regs (slot arg) = some (.int val.toInt)`
            -- and discharge `rangeInv`!
            have hargRel : ∀ (arg sArg : ssa.ValId) (val : Int64),
                (arg = l ∨ arg = r) →
                Known edit.analysis.live arg →
                edit.shadow.val[arg.val]? = some sArg →
                (∀ r0, IsIntBoxDef edit.analysis.original arg r0 → env.dom.avail b pos arg) →
                t.frame.regs (CoreToFullSsa.slot env.entry sArg) = some (.i64 val) →
                s.frame.regs (CoreToFullSsa.slot env.entry arg) = some (.int val.toInt) ∧
                (∀ vf lo hi, opt.facts.Facts.val facts fi arg = ok vf →
                  opt.facts.int_range vf = ok (some (lo, hi)) → lo.val ≤ val.toInt ∧ val.toInt ≤ hi.val) := by
              intro arg sArg val hargLR hknA hsA havFn htA
              obtain ⟨haLt, ka, hka, _⟩ := env.known_kind hknA
              have hsArg : s.frame.regs (CoreToFullSsa.slot env.entry arg) = some (.int val.toInt) := by
                cases ka with
                | Box r0 =>
                  have hrEq : sArg = r0 := Option.some.inj (hsA.symm.trans (env.shadow_of_known_box hknA hka))
                  subst hrEq
                  rcases hregs.boxShadowInv arg sArg hknA hka (havFn sArg (env.boxDef_of_kind_box haLt hka)) with hnone | ⟨a', ht', hs'⟩
                  · rw [hnone] at htA; cases htA
                  · rw [ht'] at htA; cases Option.some.inj htA; exact hs'
                | No | Const _ | Arith _ _ _ | Param | BitBin _ _ _ | BitUn _ _ | Fix =>
                  have hnbA : ∀ r0, edit.analysis.kinds.val[arg.val]? ≠ some (.Box r0) := by
                    intro r0 h; rw [hka] at h; cases h
                  rcases hregs.shadowInv arg sArg hknA hnbA hsA with hnone | ⟨a', ht', hs'⟩
                  · rw [hnone] at htA; cases htA
                  · rw [ht'] at htA; cases Option.some.inj htA; exact hs'
              refine ⟨hsArg, ?_⟩
              cases hind : env.factsInd with
              | some ind =>
                exact (hregs.staticFacts ind hind).rangeInv arg sArg val hknA hsA (fun r0 hr0 =>
                  havFn r0 (env.boxDef_of_kind_box haLt hr0)) htA
              | none =>
                exact hRange hind s b pos oldBlk op dst l r hrel.sReach hmodS hold hinsAt hpcS
                  arg hargLR val.toInt hsArg
            have ⟨hreadLS, hrgL⟩ := hargRel l sl a (Or.inl rfl) hknL hsl
              (fun r0 hbd => (env.dom.arith_arg_avail b pos oldBlk op dst l r r0 hold hinsAt hregs.reach).1 hbd) hreadL
            have ⟨hreadRS, hrgR⟩ := hargRel r sr bVal (Or.inr rfl) hknR hsr
              (fun r0 hbd => (env.dom.arith_arg_avail b pos oldBlk op dst l r r0 hold hinsAt hregs.reach).2 hbd) hreadR
            have ⟨hloA, hhiA⟩ := hrgL af.leftFact af.leftRange.1 af.leftRange.2 af.leftValue af.leftInterval
            have ⟨hloB, hhiB⟩ := hrgR af.rightFact af.rightRange.1 af.rightRange.2 af.rightValue af.rightInterval
            obtain ⟨trT, hstepT, hobsT⟩ := (SpecLoop.wrap_step (runtime := runtime) (program := target) (s := t)
              hcodeT'
              (by simpa [CoreToFullSsa.operand, Operand.read] using hreadL)
              (by simpa [CoreToFullSsa.operand, Operand.read] using hreadR)).transition
            have hrank : env.unboxIntsRank
                (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry raw)
                  (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt bVal.toInt))))) s <
                env.unboxIntsRank t s := by
              have hlt := blockPc_add_lt_lenT env hnew (k := intTargetOffset hbm.boxes hbm.chunks pos)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hnewIns0).1)
              simp only [UnboxIntsEnv.unboxIntsRank, State.advance, State.withRegs, State.atPc, hpcT]
              omega
            refine intStep_targetSilent runtime env hstepT hobsT ⟨?_, hrel.stack, hrel.proc, hrel.sReach⟩ hrank
            exact UnboxIntsEnv.UnboxIntsFrameRel.arithBox b pos oldBlk midBlk newBlk hbm htr
              op dst l r raw a bVal af t.frame.regs hmodS hmodT hold hmid hnew hinsAt
              ⟨sl, sr, hch⟩ hdLt hknD hkD hrawD hloA hhiA hloB hhiB hreadLS hreadRS hpcS
              (by simp [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
              hregs rfl hhsS hhsT hcS hcT
          | _ =>
            apply intStep_stuck runtime env
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
            rw [hcodeT']; cases SpecLoop.arithmeticOp op <;> (simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hreadL, hreadR, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
      | _ =>
        apply intStep_stuck runtime env
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
        rw [hcodeT']
        cases hreadR : t.frame.regs (CoreToFullSsa.slot env.entry sr) with
        | none => simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hreadL, hreadR, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some vr => cases SpecLoop.arithmeticOp op <;> (simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hreadL, hreadR, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  | @keep _ hnot =>
    -- Case 3: kept instruction `ch = [ins]`
    have hnewIns0 : newBlk.instrs.val[intTargetOffset hbm.boxes hbm.chunks pos]? = some ins := by
      rw [hcodeAll, hbm.instrsEq]
      simpa using intTargetOffset_getElem (boxes := hbm.boxes) (chunks := hbm.chunks) hch (k := 0) rfl
    have hcodeS := codeAt_source_instr env hmodS hold hinsAt hpcS
    have hcodeT := codeAt_target_instr env hmodT hnew hnewIns0 hpcT
    have hoffNext : intTargetOffset hbm.boxes hbm.chunks (pos + 1) =
        intTargetOffset hbm.boxes hbm.chunks pos + 1 := by
      rw [intTargetOffset_succ hch]; rfl
    -- Subcase 3a: pre-existing `.BoxI64 d raw` (may be `Known live d`!)
    by_cases hbox : ∃ d raw, ins = .BoxI64 d raw
    · rcases hbox with ⟨d, raw, hinsEq⟩
      rw [hinsEq] at hinsAt hnewIns0 hcodeS hcodeT huses
      have hdLt : d.val < edit.analysis.original.val_types.val.length :=
        hpwf.defsInBounds _ edit.analysis.originalAt d (List.mem_flatMap.mpr
          ⟨oldBlk, List.mem_of_getElem? hold, List.mem_append_right _
            (List.mem_flatMap.mpr ⟨.BoxI64 d raw, List.mem_of_getElem? hinsAt, by simp [verifierDestinations]⟩)⟩)
      have hrawLt : raw.val < edit.analysis.original.val_types.val.length :=
        huses raw (by simp [allInstrOperands])
      have hreadEq : s.frame.regs (CoreToFullSsa.slot env.entry raw) =
          t.frame.regs (CoreToFullSsa.slot env.entry raw) :=
        hregs.agree _ (env.slot_lt_orig_bound hrawLt)
      have hcodeT' : CoreToFullSsa.codeAt target t = some (Block.prim
          { op := .boxI64, args := [CoreToFullSsa.operand env.entry raw],
            replacements := [CoreToFullSsa.slot env.entry d], failBlock := none }) := hcodeT
      cases hrawT : t.frame.regs (CoreToFullSsa.slot env.entry raw) with
      | none =>
        apply intStep_stuck runtime env
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
        rw [hcodeT']; simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hrawT, Option.bind_eq_bind, Option.bind_none]
      | some vr =>
        cases vr with
        | i64 a =>
          have hrawS : s.frame.regs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) := hreadEq.trans hrawT
          obtain ⟨trS, hstepS, hobsS⟩ := (SpecLoop.box_step (runtime := runtime) (program := source) (s := s) hcodeS
            (by simpa [CoreToFullSsa.operand, Operand.read] using hrawS)).transition
          obtain ⟨trT, hstepT, hobsT⟩ := (SpecLoop.box_step (runtime := runtime) (program := target) (s := t) hcodeT
            (by simpa [CoreToFullSsa.operand, Operand.read] using hrawT)).transition
          refine intStep_one runtime env hstepS hstepT (by rw [hobsS, hobsT]) ⟨?_, hrel.stack, hrel.proc, hrel.sReach.next hstepS⟩
          exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
            hmodS hmodT hold hmid hnew (by omega)
            (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
            (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
            (env.unboxIntsRegs_write_box hold hinsAt hdLt hrawT hregs) hhsS hhsT hcS hcT
        | _ =>
          apply intStep_stuck runtime env
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
          rw [hcodeT']; simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hrawT, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
    · -- Subcase 3b: every other kept instruction (all dests are plain non-`Known`)
      have hnoBox : ∀ v raw, ins ≠ .BoxI64 v raw := fun v raw h => hbox ⟨v, raw, h⟩
      have hpushNew : ∀ d : ssa.ValId,
          ∃ v1, alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) d = ok v1 ∧ v1.val = [d] := fun d => by
        obtain ⟨v1, hv1, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) d (by simp [alloc.vec.Vec.new]; scalar_tac))
        exact ⟨v1, hv1, by simpa [alloc.vec.Vec.new] using hval⟩
      have hnot' : (∀ d c, ins = .ConstSmall d c →
            ¬(Known edit.analysis.live d ∧ edit.analysis.kinds.val[d.val]? = some (.Const c))) ∧
          (∀ op d l r, ins = arithmeticRow op d l r →
            ¬(Known edit.analysis.live d ∧ edit.analysis.kinds.val[d.val]? = some (.Arith op l r))) := by
        constructor
        · rintro d c rfl ⟨hkn, hk⟩
          have hdLt : d.val < edit.analysis.original.val_types.val.length :=
            hpwf.defsInBounds _ edit.analysis.originalAt d (List.mem_flatMap.mpr
              ⟨oldBlk, List.mem_of_getElem? hold, List.mem_append_right _
                (List.mem_flatMap.mpr ⟨.ConstSmall d c, List.mem_of_getElem? hinsAt, by simp [verifierDestinations]⟩)⟩)
          obtain ⟨v1, hv1, hval⟩ := hpushNew d
          have hdefs : opt.ir.instr_defs (.ConstSmall d c) (alloc.vec.Vec.new ssa.ValId) = ok v1 := by
            unfold opt.ir.instr_defs; simp only [hv1]
          exact (hnot v1 hdefs (by simp [hval]) d (by simp [hval]) hdLt hkn (.Const c) hk).1 c rfl
        · rintro op d l r hinsEq ⟨hkn, hk⟩
          have hdLt : d.val < edit.analysis.original.val_types.val.length :=
            hpwf.defsInBounds _ edit.analysis.originalAt d (List.mem_flatMap.mpr
              ⟨oldBlk, List.mem_of_getElem? hold, List.mem_append_right _
                (List.mem_flatMap.mpr ⟨ins, List.mem_of_getElem? hinsAt, by
                  rw [hinsEq]; unfold arithmeticRow; split <;> (try split) <;> simp [verifierDestinations]⟩)⟩)
          obtain ⟨v1, hv1, hval⟩ := hpushNew d
          have hdefs : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok v1 := by
            rw [hinsEq]; unfold arithmeticRow
            split
            · unfold opt.ir.instr_defs; simp only [hv1]
            · split <;> (unfold opt.ir.instr_defs; simp only [hv1])
          exact (hnot v1 hdefs (by simp [hval]) d (by simp [hval]) hdLt hkn (.Arith op l r) hk).2 op l r rfl
      have hplain := kept_nonbox_dests_plain env hbm hold hinsAt hch hnot' hnoBox
      -- Extract `blkS` and `blkT` from `env.info.funcS` and `env.info.funcT`
      have hprojSEx : ∃ blkS, CoreToFullSsa.instr edit.analysis.original env.base env.entry ins
          (CoreToFullSsa.programLink (funIndex := none) p) = some blkS := by
        have hfunc := env.info.funcS; unfold CoreToFullSsa.function at hfunc
        rw [env.entryS] at hfunc; simp only [Bind.bind, Option.bind] at hfunc
        cases hbmS : edit.analysis.original.blocks.val.mapM (fun blk =>
            CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) with
        | none => rw [hbmS] at hfunc; cases hfunc
        | some blks =>
          obtain ⟨_, _, hbEq⟩ := mapM_at hbmS hold
          unfold CoreToFullSsa.block at hbEq
          cases him : oldBlk.instrs.val.mapM (fun i =>
              CoreToFullSsa.instr edit.analysis.original env.base env.entry i (CoreToFullSsa.programLink (funIndex := none) p)) with
          | none => rw [him] at hbEq; cases hbEq
          | some _ => obtain ⟨blkS, _, hS⟩ := mapM_at him hinsAt; exact ⟨blkS, hS⟩
      have hprojTEx : ∃ blkT, CoreToFullSsa.instr env.after env.base env.entry ins
          (CoreToFullSsa.programLink (funIndex := none) q) = some blkT := by
        have hfunc := env.info.funcT; unfold CoreToFullSsa.function at hfunc
        rw [env.entryT] at hfunc; simp only [Bind.bind, Option.bind] at hfunc
        cases hbmT : edit.remapped.val.mapM (fun blk =>
            CoreToFullSsa.block env.after env.base env.entryBlkT.params.val (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) q)) with
        | none => rw [hbmT] at hfunc; cases hfunc
        | some blks =>
          obtain ⟨_, _, hbEq⟩ := mapM_at hbmT hnew
          unfold CoreToFullSsa.block at hbEq
          cases him : newBlk.instrs.val.mapM (fun i =>
              CoreToFullSsa.instr env.after env.base env.entryBlkT.params.val i (CoreToFullSsa.programLink (funIndex := none) q)) with
          | none => rw [him] at hbEq; cases hbEq
          | some _ =>
            obtain ⟨blkT, _, hT⟩ := mapM_at him hnewIns0
            rw [env.entryParamsEq] at hT; exact ⟨blkT, hT⟩
      obtain ⟨blkS, hprojS⟩ := hprojSEx
      obtain ⟨blkT, hprojT⟩ := hprojTEx
      have hcodeS' : CoreToFullSsa.codeAt source s = some blkS := hcodeS.trans hprojS
      have hcodeT' : CoreToFullSsa.codeAt target t = some blkT := hcodeT.trans hprojT
      -- Continuation helper for non-tail calls inside `fi`
      have hmkCont (ds : List ssa.ValId) (hdsSub : ∀ d ∈ ds, d ∈ verifierDestinations ins)
          (hnoConst : ∀ d n, ins ≠ .ConstSmall d n) (hnoUnbox : ∀ d s fl, ins ≠ .UnboxI64 d s fl)
          (hnoArith : ∀ op d l r, ins ≠ arithmeticRow op d l r) :
          ∀ {mode : CallMode} {s1 t1 : State World},
            s1.frame = s.frame → t1.frame = t.frame →
            (match mode with
              | .tail => True
              | .keep d => [d] = ds.map (CoreToFullSsa.slot env.entry)
              | .keepMany dsts => dsts = ds.map (CoreToFullSsa.slot env.entry)) →
            match mode with
            | .tail => True
            | .keep d => env.UnboxIntsContRel ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
            | .keepMany dsts => env.UnboxIntsContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩ := by
        intro mode s1 t1 hfS hfT hmode
        cases mode with
        | tail => trivial
        | keep d =>
          refine UnboxIntsEnv.UnboxIntsContRel.inFi b pos oldBlk midBlk newBlk hbm htr ins
            (by simp [State.advance, State.atPc, hfS, hmodS])
            (by simp [State.advance, State.atPc, hfT, hmodT])
            hold hmid hnew hinsAt hch hplain hnoBox hnoConst hnoUnbox hnoArith
            (by simp [State.advance, State.atPc, hfS, hpcS, Nat.add_assoc])
            (by simp [State.advance, State.atPc, hfT, hpcT, Nat.add_assoc])
            (by simpa [State.advance, State.atPc, hfS, hfT] using hregs)
            (by simp [State.advance, State.atPc, hfS, hhsS])
            (by simp [State.advance, State.atPc, hfT, hhsT])
            (by simp [State.advance, State.atPc, hfS, hcS])
            (by simp [State.advance, State.atPc, hfT, hcT])
            rfl rfl (fun x hx => by
              simp only [Option.getD_none, hmode, List.mem_map] at hx
              obtain ⟨vd, hvd, rfl⟩ := hx; exact ⟨vd, hdsSub vd hvd, rfl⟩) rfl rfl
        | keepMany dsts =>
          refine UnboxIntsEnv.UnboxIntsContRel.inFi b pos oldBlk midBlk newBlk hbm htr ins
            (by simp [State.advance, State.atPc, hfS, hmodS])
            (by simp [State.advance, State.atPc, hfT, hmodT])
            hold hmid hnew hinsAt hch hplain hnoBox hnoConst hnoUnbox hnoArith
            (by simp [State.advance, State.atPc, hfS, hpcS, Nat.add_assoc])
            (by simp [State.advance, State.atPc, hfT, hpcT, Nat.add_assoc])
            (by simpa [State.advance, State.atPc, hfS, hfT] using hregs)
            (by simp [State.advance, State.atPc, hfS, hhsS])
            (by simp [State.advance, State.atPc, hfT, hhsT])
            (by simp [State.advance, State.atPc, hfS, hcS])
            (by simp [State.advance, State.atPc, hfT, hcT])
            rfl rfl (fun x hx => by
              simp only [Option.getD_some, hmode, List.mem_map] at hx
              obtain ⟨vd, hvd, rfl⟩ := hx; exact ⟨vd, hdsSub vd hvd, rfl⟩) rfl rfl
      have hprimS := fun (pbS pbT : PrimBlock) (ds : List ssa.ValId)
          (hS : blkS = .prim pbS) (hT : blkT = .prim pbT)
          (hop : pbS.op = pbT.op)
          (hargs : pbS.args.mapM (Operand.read s.frame.regs) = pbT.args.mapM (Operand.read t.frame.regs))
          (hrS : pbS.replacements = ds.map (CoreToFullSsa.slot env.entry))
          (hrT : pbT.replacements = ds.map (CoreToFullSsa.slot env.entry))
          (hdsSub : ∀ d ∈ ds, d ∈ verifierDestinations ins) =>
        unboxInts_step_prim_inFi (htr := htr) runtime env hrel hmodS hmodT hold hmid hnew hinsAt hch
          hnoBox hpcS hpcT hhsS hhsT hcS hcT hregs (hS ▸ hcodeS') (hT ▸ hcodeT') hop hargs hrS hrT
          hdsSub (fun d hd => hplain d (hdsSub d hd))
          (fun vals results proc' tr hreadS hevalS ind hind d v hmem a hvEq vf lo hi hvf hrg => by
            have hsf := hregs.staticFacts ind hind
            have hprojPb : CoreToFullSsa.instr edit.analysis.original env.base env.entry ins
                (CoreToFullSsa.programLink (funIndex := none) p) = some (.prim pbS) := hS ▸ hprojS
            have hdIn : d ∈ verifierDestinations ins := hdsSub d (List.of_mem_zip hmem).1
            have hvMem : v ∈ results := (List.of_mem_zip hmem).2
            cases hInsEq : ins with
            | ConstSmall dst n =>
              rw [hInsEq] at hdIn hprojPb hinsAt
              simp only [verifierDestinations, List.mem_singleton] at hdIn; subst hdIn
              have hS' : Option.bind (match edit.analysis.original.val_types.val[d.val]? with
                  | some .Term => some (FullVal.int n.val)
                  | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
                  | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
                  | _ => none) (fun v => some (Block.prim ⟨.move, [.constant v], [CoreToFullSsa.slot env.entry d], none⟩)) = some (.prim pbS) := hprojPb
              obtain ⟨cv, hcv, hpbEq⟩ := Option.bind_eq_some_iff.mp hS'
              cases Block.prim.inj (Option.some.inj hpbEq)
              have hvalsEq : vals = [cv] := (Option.some.inj hreadS).symm
              subst hvalsEq
              have hresEq : results = [cv] := by
                change PrimOutcome.values [cv] s.process [] = PrimOutcome.values results proc' tr at hevalS
                exact (PrimOutcome.values.inj hevalS).1.symm
              rw [hresEq, List.mem_singleton] at hvMem; subst hvMem
              cases hvt : edit.analysis.original.val_types.val[d.val]? with
              | none => simp [hvt] at hcv
              | some vt =>
                cases vt with
                | I64 =>
                  simp [hvt] at hcv; subst hcv
                  cases FullVal.i64.inj hvEq
                  have htoInt : (Int64.ofInt n.val).toInt = n.val :=
                    Int64.toInt_ofInt_of_le n.hBounds.1 n.hBounds.2
                  rw [htoInt]
                  exact ind.constRange b oldBlk hold hsf.exec d n (List.mem_of_getElem? hinsAt) vf lo hi hvf hrg
                | Term => simp [hvt] at hcv; subst hcv; cases hvEq
                | F64 | RawHeapPtr => simp [hvt] at hcv
                | Bool => simp [hvt] at hcv; split at hcv <;> [ (cases Option.some.inj hcv; cases hvEq) ; (split at hcv <;> [ (cases Option.some.inj hcv; cases hvEq) ; cases hcv ]) ]
            | UnboxI64 dst src fail =>
              rw [hInsEq] at hdIn hprojPb hinsAt
              simp only [verifierDestinations, List.mem_singleton] at hdIn; subst hdIn
              have hS' : Option.bind (contEvalI edit.analysis.original env.base (some fail))
                  (fun ex => some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand env.entry src],
                    [CoreToFullSsa.slot env.entry d], ex⟩)) = some (.prim pbS) := hprojPb
              obtain ⟨ex, _, hpbEq⟩ := Option.bind_eq_some_iff.mp hS'
              cases Block.prim.inj (Option.some.inj hpbEq)
              cases vals with
              | nil => simp [Prim.eval] at hevalS
              | cons v0 rest =>
                cases rest with
                | cons _ _ => simp [Prim.eval] at hevalS
                | nil =>
                  cases v0 with
                  | int z =>
                    by_cases hsm : fixMin ≤ z ∧ z ≤ fixMax
                    · have hresEq : results = [.i64 (Int64.ofInt z)] := by
                        have h1 : (if fixMin ≤ z ∧ z ≤ fixMax then PrimOutcome.values [.i64 (Int64.ofInt z)] s.process []
                            else PrimOutcome.failed ⟨.error, .atom atomBadarg, .nil⟩ s.process []) =
                            PrimOutcome.values results proc' tr := hevalS
                        rw [ite_eq_left hsm] at h1
                        exact (PrimOutcome.values.inj h1).1.symm
                      rw [hresEq, List.mem_singleton] at hvMem; subst hvMem
                      cases FullVal.i64.inj hvEq
                      have hsmB : -(2 ^ 59 : Int) ≤ z ∧ z ≤ 2 ^ 59 - 1 := by
                        simpa [fixMin, fixMax] using hsm
                      have htoInt : (Int64.ofInt z).toInt = z :=
                        Int64.toInt_ofInt_of_le (by omega) (by omega)
                      rw [htoInt]
                      have ⟨hlo, hhi⟩ := ind.i64UnboxRange b oldBlk hold hsf.exec d src fail
                        (List.mem_of_getElem? hinsAt) vf lo hi hvf hrg
                      omega
                    · have h1 : (if fixMin ≤ z ∧ z ≤ fixMax then PrimOutcome.values [.i64 (Int64.ofInt z)] s.process []
                          else PrimOutcome.failed ⟨.error, .atom atomBadarg, .nil⟩ s.process []) =
                          PrimOutcome.values results proc' tr := hevalS
                      rw [ite_eq_right hsm] at h1; cases h1
                  | _ => simp [Prim.eval] at hevalS
            | BoxI64 d' raw' => exact absurd hInsEq (hnoBox d' raw')
            | _ =>
              have hnoA : ∀ op d' l' r', ins = arithmeticRow op d' l' r' →
                  edit.analysis.original.val_types.val[d'.val]? ≠ some .Term := by
                intro op d' l' r' hA hvtT
                rw [hA] at hprojPb
                unfold arithmeticRow at hprojPb
                split at hprojPb
                · have hpb := arith_proj_term_op (op := .add) hprojPb hvtT
                  rw [hpb] at hevalS; exact termArith_eval_no_i64 (op := .add) hevalS hvMem hvEq
                · split at hprojPb
                  · have hpb := arith_proj_term_op (op := .sub) hprojPb hvtT
                    rw [hpb] at hevalS; exact termArith_eval_no_i64 (op := .sub) hevalS hvMem hvEq
                  · have hpb := arith_proj_term_op (op := .mul) hprojPb hvtT
                    rw [hpb] at hevalS; exact termArith_eval_no_i64 (op := .mul) hevalS hvMem hvEq
              exact False.elim (ind.i64OtherNoRange b oldBlk ins hold hsf.exec
                (List.mem_of_getElem? hinsAt)
                (fun _ _ h => by rw [hInsEq] at h; cases h)
                (fun _ _ _ h => by rw [hInsEq] at h; cases h)
                hnoBox hnoA d hdIn vf lo hi hvf hrg))
          (prim_failBlock_matchI (hS ▸ hprojS) (hT ▸ hprojT))
      cases ins with
      | BoxI64 d raw => exact absurd rfl (hnoBox d raw)
      | ConstSmall dst n =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hvt := env.after_valTypes_eq hdP.1
        have hS' : Option.bind (match edit.analysis.original.val_types.val[dst.val]? with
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
        exact hprimS _ _ [dst] (Option.some.inj heqS).symm (Option.some.inj heqT).symm rfl rfl rfl rfl (by simp [verifierDestinations])
      | ConstAtom dst _ | ConstNil dst =>
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl rfl rfl rfl (by simp [verifierDestinations])
      | ConstLiteral dst litId =>
        obtain ⟨valS, hlitS, hblkS⟩ := CoreToFullSsa.instr_literal_resolved hprojS
        obtain ⟨valT, hlitT, hblkT⟩ := CoreToFullSsa.instr_literal_resolved hprojT
        have htabEq : CoreToFullSsa.literalTable q = CoreToFullSsa.literalTable p := by
          have h1 : q.literals = p.literals := by rw [edit.install]
          have h2 : q.records = p.records := by rw [edit.install]
          exact CoreToFullSsa.literalTable_congr h1 h2
        rw [htabEq, hlitS] at hlitT
        cases Option.some.inj (Option.some.inj hlitT)
        exact hprimS _ _ [dst] hblkS hblkT rfl rfl rfl rfl (by simp [verifierDestinations])
      | ConstFloatBits dst bits =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hvt := env.after_valTypes_eq hdP.1
        have hS' : (match edit.analysis.original.val_types.val[dst.val]? with
            | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | _ => none) = some blkS := hprojS
        have hT' : (match env.after.val_types.val[dst.val]? with
            | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot env.entry dst], none⟩)
            | _ => none) = some blkT := hprojT
        rw [hvt] at hT'
        cases hty : edit.analysis.original.val_types.val[dst.val]? with
        | none => simp [hty] at hS'
        | some ty =>
          cases ty with
          | Term | F64 =>
            simp only [hty, Option.some.injEq] at hS' hT'
            exact hprimS _ _ [dst] hS'.symm hT'.symm rfl rfl rfl rfl (by simp [verifierDestinations])
          | _ => simp [hty] at hS'
      | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
        have hsrcLt : src.val < edit.analysis.original.val_types.val.length := huses src (by simp [allInstrOperands])
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [src]) (by simpa using hsrcLt))
          rfl rfl (by simp [verifierDestinations])
      | UnboxI64 dst src fail =>
        have hsrcLt : src.val < edit.analysis.original.val_types.val.length := huses src (by simp [allInstrOperands])
        have hS' : Option.bind (contEvalI edit.analysis.original env.base (some fail)) (fun exit =>
            some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand env.entry src], [CoreToFullSsa.slot env.entry dst], exit⟩)) = some blkS := hprojS
        have hT' : Option.bind (contEvalI env.after env.base (some fail)) (fun exit =>
            some (Block.prim ⟨.unboxI64, [CoreToFullSsa.operand env.entry src], [CoreToFullSsa.slot env.entry dst], exit⟩)) = some blkT := hprojT
        obtain ⟨_, _, heqS⟩ := Option.bind_eq_some_iff.mp hS'
        obtain ⟨_, _, heqT⟩ := Option.bind_eq_some_iff.mp hT'
        exact hprimS _ _ [dst] (Option.some.inj heqS).symm (Option.some.inj heqT).symm rfl
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [src]) (by simpa using hsrcLt))
          rfl rfl (by simp [verifierDestinations])
      | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.analysis.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.analysis.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1
        obtain ⟨_, _, hS⟩ := arithEvalI_spec hprojS
        obtain ⟨_, _, hT⟩ := arithEvalI_spec hprojT
        exact hprimS _ _ [dst] hS hT (by simp only [isI64EvalI, hvtD])
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl (by simp [verifierDestinations])
      | IntDiv dst lhs rhs fail =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.analysis.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.analysis.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        have hS0 : divEvalI edit.analysis.original env.base env.entry false dst lhs rhs fail = some blkS := hprojS
        have hT0 : divEvalI env.after env.base env.entry false dst lhs rhs fail = some blkT := hprojT
        obtain ⟨_, _, hrS, _, hS⟩ := divEvalI_spec hS0
        obtain ⟨_, _, hrT, _, hT⟩ := divEvalI_spec hT0
        rw [divRawEvalI, hvtD, hvtL, hvtR] at hrT; rw [divRawEvalI] at hrS; rw [hrS] at hrT; cases Option.some.inj hrT
        exact hprimS _ _ [dst] hS hT rfl
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl (by simp [verifierDestinations])
      | IntRem dst lhs rhs fail =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.analysis.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.analysis.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        have hS0 : divEvalI edit.analysis.original env.base env.entry true dst lhs rhs fail = some blkS := hprojS
        have hT0 : divEvalI env.after env.base env.entry true dst lhs rhs fail = some blkT := hprojT
        obtain ⟨_, _, hrS, _, hS⟩ := divEvalI_spec hS0
        obtain ⟨_, _, hrT, _, hT⟩ := divEvalI_spec hT0
        rw [divRawEvalI, hvtD, hvtL, hvtR] at hrT; rw [divRawEvalI] at hrS; rw [hrS] at hrT; cases Option.some.inj hrT
        exact hprimS _ _ [dst] hS hT rfl
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
          rfl rfl (by simp [verifierDestinations])
      | CmpEq dst lhs rhs =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.analysis.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.analysis.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        have hS' : (if ((match edit.analysis.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match edit.analysis.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison true edit.analysis.original.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkS := hprojS
        have hT' : (if ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison true env.after.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkT := hprojT
        rw [hvtL, hvtR, hvtD] at hT'
        cases hoS : CoreToFullSsa.intComparison true edit.analysis.original.val_types.val[dst.val]? with
        | none => simp [hoS] at hS'
        | some opS =>
          rw [hoS] at hS' hT'
          cases hcond : ((match edit.analysis.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
              (match edit.analysis.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) with
          | false => simp [hcond] at hS'
          | true =>
            simp only [hcond, ↓reduceIte, Option.map_some, Option.some.injEq] at hS' hT'
            exact hprimS _ _ [dst] hS'.symm hT'.symm rfl
              (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
              rfl rfl (by simp [verifierDestinations])
      | CmpLt dst lhs rhs =>
        have hdP := hplain dst (by simp [verifierDestinations])
        have hlLt : lhs.val < edit.analysis.original.val_types.val.length := huses lhs (by simp [allInstrOperands])
        have hrLt : rhs.val < edit.analysis.original.val_types.val.length := huses rhs (by simp [allInstrOperands])
        have hvtD := env.after_valTypes_eq hdP.1; have hvtL := env.after_valTypes_eq hlLt; have hvtR := env.after_valTypes_eq hrLt
        have hS' : (if ((match edit.analysis.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match edit.analysis.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison false edit.analysis.original.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkS := hprojS
        have hT' : (if ((match env.after.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
                        (match env.after.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) then
            (CoreToFullSsa.intComparison false env.after.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [CoreToFullSsa.operand env.entry lhs, CoreToFullSsa.operand env.entry rhs], [CoreToFullSsa.slot env.entry dst], none⟩)
          else none) = some blkT := hprojT
        rw [hvtL, hvtR, hvtD] at hT'
        cases hoS : CoreToFullSsa.intComparison false edit.analysis.original.val_types.val[dst.val]? with
        | none => simp [hoS] at hS'
        | some opS =>
          rw [hoS] at hS' hT'
          cases hcond : ((match edit.analysis.original.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
              (match edit.analysis.original.val_types.val[rhs.val]? with | some .I64 => true | _ => false)) with
          | false => simp [hcond] at hS'
          | true =>
            simp only [hcond, ↓reduceIte, Option.map_some, Option.some.injEq] at hS' hT'
            exact hprimS _ _ [dst] hS'.symm hT'.symm rfl
              (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [lhs, rhs]) (by simp [hlLt, hrLt]))
              rfl rfl (by simp [verifierDestinations])
      | Send dst pid msg fail =>
        have hpLt : pid.val < edit.analysis.original.val_types.val.length := huses pid (by simp [allInstrOperands])
        have hmLt : msg.val < edit.analysis.original.val_types.val.length := huses msg (by simp [allInstrOperands])
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (by simpa using unboxIntsRegs_read_orig_list env hregs (us := [pid, msg]) (by simp [hpLt, hmLt]))
          rfl rfl (by simp [verifierDestinations])
      | MakeCons _ _ _ =>
        simp [CoreToFullSsa.instr] at hprojS
      | MakeTuple dst args _ =>
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [dst] hprojS.symm hprojT.symm rfl
          (unboxIntsRegs_read_orig_list env hregs huses) rfl rfl (by simp [verifierDestinations])
      | MakeFun dst id free =>
        simp only [CoreToFullSsa.instr, Bind.bind, Option.bind] at hprojS hprojT
        cases hcS' : (CoreToFullSsa.programLink (funIndex := none) p).callee id with
        | none => rw [hcS'] at hprojS; cases hprojS
        | some cal =>
          obtain ⟨fS, pcS⟩ := cal
          obtain ⟨fT, pcT, hcT', hmodF, _, _, _, _, _⟩ := unboxInts_callee_rel_fi env id fS pcS hcS'
          rw [hcS'] at hprojS; rw [hcT'] at hprojT; dsimp only at hprojS hprojT
          simp only [CoreToFullSsa.programLink_closureKey] at hprojS hprojT
          cases hfnS : (CoreToFullSsa.programLink (funIndex := none) p).funs fS.mod_atom.val id.val with
          | none => rw [hfnS] at hprojS; cases hprojS
          | some feS =>
            have hfnS' : source.funs fS.mod_atom.val id.val = some feS := by rw [env.info.funsTables.1]; exact hfnS
            obtain ⟨feT, hfnT', hsigEq, _⟩ := env.info.funsRelS fS.mod_atom.val id.val feS hfnS'
            have hfnT : (CoreToFullSsa.programLink (funIndex := none) q).funs fT.mod_atom.val id.val = some feT := by
              rw [hmodF, ← env.info.funsTables.2]; exact hfnT'
            rw [hfnS] at hprojS; rw [hfnT] at hprojT; dsimp only at hprojS hprojT
            rw [hsigEq] at hprojT
            split at hprojS
            · rename_i hcap; rw [ite_eq_left hcap] at hprojT; cases hprojS; cases hprojT
              exact hprimS _ _ [dst] rfl rfl (by rw [hmodF]) (unboxIntsRegs_read_orig_list env hregs huses)
                rfl rfl (by simp [verifierDestinations])
            · cases hprojS
      | RecvRemove | HeapCheck _ | Line _ =>
        simp only [CoreToFullSsa.instr, Option.some.injEq] at hprojS hprojT
        exact hprimS _ _ [] hprojS.symm hprojT.symm rfl rfl rfl rfl (by simp)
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
        refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
        exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
          hmodS hmodT hold hmid hnew (by omega)
          (by simp only [State.advance, State.atPc, hpcS, Nat.add_assoc])
          (by simp only [State.advance, State.atPc, hpcT, hoffNext, Nat.add_assoc])
          (env.unboxIntsRegs_step_noop hold hinsAt hnoBox hregs) hhsS hhsT hcS hcT
      | Prim dsts op args fail =>
        by_cases hbif : ∃ idx modAtom funAtom, op = .Bif idx modAtom funAtom ∧ fail = none
        · rcases hbif with ⟨idx, modAtom, funAtom, rfl, rfl⟩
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
              have hreadEq := unboxIntsRegs_read_orig_list env hregs (us := args.val)
                (fun u hu => huses u (by simp [allInstrOperands, hu]))
              cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
              | some vals =>
                rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
                simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
                have hd0P := hplain d0 (by simp [verifierDestinations, hdv])
                refine unboxInts_invokeExport_step runtime env hrel.sReach
                  (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                  (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                  hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT
                  (hmkCont [d0] (by simp [verifierDestinations, hdv])
                    (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                    (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                    (mode := .keep (CoreToFullSsa.slot env.entry d0)) rfl rfl rfl)
                  (fun val => UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
                    (by simp [State.advance, State.withRegs, State.atPc, hmodS])
                    (by simp [State.advance, State.withRegs, State.atPc, hmodT])
                    hold hmid hnew (by omega)
                    (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                    (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
                    (env.unboxIntsRegs_write_plain hold hinsAt (by simp [verifierDestinations, hdv]) hnoBox hd0P.1 hd0P.2
                      (fun ind hind _ _ vf lo hi hvf hrg => False.elim <| ind.i64OtherNoRange b oldBlk _ hold (hregs.staticFacts ind hind).exec
                        (List.mem_of_getElem? hinsAt) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hnoBox
                        (fun _ _ _ _ h _ => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                        d0 (by simp [verifierDestinations, hdv]) vf lo hi hvf hrg) hregs)
                    (by simp [State.advance, State.withRegs, State.atPc, hhsS])
                    (by simp [State.advance, State.withRegs, State.atPc, hhsT])
                    (by simp [State.advance, State.withRegs, State.atPc, hcS])
                    (by simp [State.advance, State.withRegs, State.atPc, hcT]))
        · obtain ⟨_, _, htrS, _, hblkS⟩ := primEvalI_nonBif hbif hprojS
          obtain ⟨_, _, htrT, _, hblkT⟩ := primEvalI_nonBif hbif hprojT
          cases Option.some.inj (htrS.symm.trans htrT)
          -- the destinations keep their types (`hplain`), so both sides take the same
          -- representation (`resultRep`, S-BOOLREP)
          exact hprimS _ _ dsts.val hblkS hblkT
            (CoreToFullSsa.resultRep_congr (fun d hd =>
              (env.after_valTypes_eq (hplain d (by simp [verifierDestinations, hd])).1).symm) _)
            (unboxIntsRegs_read_orig_list env hregs huses) rfl rfl (by simp [verifierDestinations])
      | CallDirect dsts id args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hprojT' : CoreToFullSsa.instr edit.analysis.original env.base env.entry (.CallDirect dsts id args none)
              (CoreToFullSsa.programLink (funIndex := none) q) = some blkT := by
            have hmodEqF : env.after.mod_atom.val = edit.analysis.original.mod_atom.val := congrArg (·.val) env.after_modAtom
            simpa only [CoreToFullSsa.instr, hmodEqF] using hprojT
          simp only [CoreToFullSsa.instr] at hprojS hprojT'
          obtain ⟨tmS, htmS, rfl⟩ := Option.map_eq_some_iff.mp hprojS
          obtain ⟨tmT, htmT, rfl⟩ := Option.map_eq_some_iff.mp hprojT'
          rcases CoreToFullSsa.directCall_relocate_info
              (Rel := Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length)
              htmS htmT (unboxInts_callee_rel_fi env) env.info.exportIdEq with
            ⟨sp, tp, reps, rfl, rfl, htar⟩ | ⟨m, n, rfl, rfl⟩
          · have hreadEq := unboxIntsRegs_read_orig_list env hregs (us := args.val)
              (fun u hu => huses u (by simp [allInstrOperands, hu]))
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
              | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
              | some vals =>
                have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
                rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
                simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hmodS, hmodT, TracedStep.prepend] at hstepS hstepT
                refine intStep_one runtime env hstepS hstepT rfl
                  ⟨unboxInts_callee_frame env (sp := ⟨env.modAtom, sp⟩) (tp := ⟨env.modAtom, tp⟩) (hlenV ▸ htar) rfl,
                   .cons (hmkCont dsts.val (by simp [verifierDestinations])
                     (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                     (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                     (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl) hrel.stack, rfl, hrel.sReach.next hstepS⟩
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
              | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
              | some vals =>
                by_cases hacc : CallRep.acceptsAll rs vals
                · have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
                  simp only [hreadEq, hreadT, hacc, ↓reduceIte] at hstepS
                  simp only [hreadT, hacc, ↓reduceIte] at hstepT
                  simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hmodS, hmodT, TracedStep.prepend] at hstepS hstepT
                  refine intStep_one runtime env hstepS hstepT rfl
                    ⟨unboxInts_callee_frame env (sp := ⟨env.modAtom, sp⟩) (tp := ⟨env.modAtom, tp⟩) (hlenV ▸ htar) rfl,
                     .cons (hmkCont dsts.val (by simp [verifierDestinations])
                     (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                     (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                     (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl) hrel.stack, rfl, hrel.sReach.next hstepS⟩
                · apply intStep_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
          · have hreadEq := unboxIntsRegs_read_orig_list env hregs (us := args.val)
              (fun u hu => huses u (by simp [allInstrOperands, hu]))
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
            | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
              simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
              refine unboxInts_invokeExport_step runtime env hrel.sReach
                (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT
                (hmkCont dsts.val (by simp [verifierDestinations])
                  (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                  (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                  (mode := .keepMany (dsts.val.map (CoreToFullSsa.slot env.entry))) rfl rfl rfl)
                (fun val => by
                  cases hd : dsts.val with
                  | nil => trivial
                  | cons d0 drest =>
                    cases drest with
                    | cons _ _ => trivial
                    | nil =>
                      have hd0P := hplain d0 (by simp [verifierDestinations, hd])
                      exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
                        (by simp [State.advance, State.withRegs, State.atPc, hmodS])
                        (by simp [State.advance, State.withRegs, State.atPc, hmodT])
                        hold hmid hnew (by omega)
                        (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
                        (env.unboxIntsRegs_write_plain hold hinsAt (by simp [verifierDestinations, hd]) hnoBox hd0P.1 hd0P.2
                          (fun ind hind _ _ vf lo hi hvf hrg => False.elim <| ind.i64OtherNoRange b oldBlk _ hold (hregs.staticFacts ind hind).exec
                            (List.mem_of_getElem? hinsAt) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hnoBox
                            (fun _ _ _ _ h _ => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                            d0 (by simp [verifierDestinations, hd]) vf lo hi hvf hrg) hregs)
                        (by simp [State.advance, State.withRegs, State.atPc, hhsS])
                        (by simp [State.advance, State.withRegs, State.atPc, hhsT])
                        (by simp [State.advance, State.withRegs, State.atPc, hcS])
                        (by simp [State.advance, State.withRegs, State.atPc, hcT]))
      | CallBif dst modAtom funAtom args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hdP := hplain dst (by simp [verifierDestinations])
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
          have hreadEq := unboxIntsRegs_read_orig_list env hregs (us := args.val)
            (fun u hu => huses u (by simp [allInstrOperands, hu]))
          cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
          | some vals =>
            rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
            simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
            refine unboxInts_invokeExport_step runtime env hrel.sReach
              (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
              (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
              hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT
              (hmkCont [dst] (by simp [verifierDestinations])
                (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
              (fun val => UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
                (by simp [State.advance, State.withRegs, State.atPc, hmodS])
                (by simp [State.advance, State.withRegs, State.atPc, hmodT])
                hold hmid hnew (by omega)
                (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
                (env.unboxIntsRegs_write_plain hold hinsAt (by simp [verifierDestinations]) hnoBox hdP.1 hdP.2
                  (fun ind hind _ _ vf lo hi hvf hrg => False.elim <| ind.i64OtherNoRange b oldBlk _ hold (hregs.staticFacts ind hind).exec
                    (List.mem_of_getElem? hinsAt) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hnoBox
                    (fun _ _ _ _ h _ => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                    dst (by simp [verifierDestinations]) vf lo hi hvf hrg) hregs)
                (by simp [State.advance, State.withRegs, State.atPc, hhsS])
                (by simp [State.advance, State.withRegs, State.atPc, hhsT])
                (by simp [State.advance, State.withRegs, State.atPc, hcS])
                (by simp [State.advance, State.withRegs, State.atPc, hcT]))
      | CallApply dst modV funV args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hmLt : modV.val < edit.analysis.original.val_types.val.length := huses modV (by simp [allInstrOperands])
          have hfLt : funV.val < edit.analysis.original.val_types.val.length := huses funV (by simp [allInstrOperands])
          have haLt : ∀ u ∈ args.val, u.val < edit.analysis.original.val_types.val.length :=
            fun u hu => huses u (by simp [allInstrOperands, hu])
          have hdP := hplain dst (by simp [verifierDestinations])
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
          rw [env.operand_read_agree hregs hmLt, env.operand_read_agree hregs hfLt,
              unboxIntsRegs_read_orig_list env hregs haLt] at hstepS
          cases hmR : (CoreToFullSsa.operand env.entry modV).read t.frame.regs with
          | none => apply intStep_stuck runtime env; rw [hstepT, hmR]
          | some mv =>
            cases hfR : (CoreToFullSsa.operand env.entry funV).read t.frame.regs with
            | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR]
            | some fv =>
              cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR, haR]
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
                    refine unboxInts_invokeExport_step runtime env hrel.sReach
                      (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                      (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                      hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT
                      (hmkCont [dst] (by simp [verifierDestinations])
                        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                        (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                        (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
                      (fun val => UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
                        (by simp [State.advance, State.withRegs, State.atPc, hmodS])
                        (by simp [State.advance, State.withRegs, State.atPc, hmodT])
                        hold hmid hnew (by omega)
                        (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
                        (env.unboxIntsRegs_write_plain hold hinsAt (by simp [verifierDestinations]) hnoBox hdP.1 hdP.2
                          (fun ind hind _ _ vf lo hi hvf hrg => False.elim <| ind.i64OtherNoRange b oldBlk _ hold (hregs.staticFacts ind hind).exec
                            (List.mem_of_getElem? hinsAt) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hnoBox
                            (fun _ _ _ _ h _ => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                            dst (by simp [verifierDestinations]) vf lo hi hvf hrg) hregs)
                        (by simp [State.advance, State.withRegs, State.atPc, hhsS])
                        (by simp [State.advance, State.withRegs, State.atPc, hhsT])
                        (by simp [State.advance, State.withRegs, State.atPc, hcS])
                        (by simp [State.advance, State.withRegs, State.atPc, hcT]))
                  | _ =>
                    have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact intStep_done runtime env hstepS hstepT rfl
                | _ =>
                  have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                  rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                  rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                  simp only [TracedStep.prepend] at hstepS hstepT
                  exact intStep_done runtime env hstepS hstepT rfl
      | CallFun dst funId args fail =>
        cases fail with
        | some _ => simp [CoreToFullSsa.instr] at hprojS
        | none =>
          have hfLt : funId.val < edit.analysis.original.val_types.val.length := huses funId (by simp [allInstrOperands])
          have haLt : ∀ u ∈ args.val, u.val < edit.analysis.original.val_types.val.length :=
            fun u hu => huses u (by simp [allInstrOperands, hu])
          have hdP := hplain dst (by simp [verifierDestinations])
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
          rw [env.operand_read_agree hregs hfLt, unboxIntsRegs_read_orig_list env hregs haLt] at hstepS
          cases hfR : (CoreToFullSsa.operand env.entry funId).read t.frame.regs with
          | none => apply intStep_stuck runtime env; rw [hstepT, hfR]
          | some fv =>
            cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply intStep_stuck runtime env; rw [hstepT, hfR, haR]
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
                    have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact intStep_done runtime env hstepS hstepT rfl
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
                      have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                      rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                      rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                      simp only [TracedStep.prepend] at hstepS hstepT
                      exact intStep_done runtime env hstepS hstepT rfl
                    | some te =>
                      obtain ⟨se, hfs, hsig, hrelPc⟩ := env.info.funsRelT m idx te hft
                      simp only [hfs, hsig] at hstepS; simp only [hft] at hstepT
                      by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
                      · simp only [hsigOk, ↓reduceIte, enterCall, TracedStep.prepend] at hstepS hstepT
                        have hlenApp : (vals ++ captures).length = te.signature.arity + te.signature.captures := by
                          have haEq : vals.length = arity := Classical.not_not.mp har
                          rw [List.length_append, haEq, hsigOk]
                        have hentryLenEq : edit.analysis.original.param_types.val.length = env.entry.length :=
                          hpwf.entryParamLenEq edit.analysis.original env.entryBlkS edit.analysis.originalAt
                            (by simpa [List.head?_eq_getElem?] using env.entryS)
                        have hfnFrame : env.UnboxIntsFrameRel
                            ⟨⟨m, se.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩
                            ⟨⟨m, te.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩ := by
                          rcases hrelPc with ⟨rfl, hpcSe, hpcTe, _, hsum⟩ | ⟨hdisj, hpcTe⟩
                          · rw [hpcSe, hpcTe]
                            exact unboxInts_entry_fi_frame env (le_of_eq (hlenApp.trans (hsum.trans hentryLenEq)))
                          · have hpts := Bsm.hoistExtRelocation_points_reloc
                              (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
                              (lenBefore := env.lenS) (lenAfter := env.lenT) m se.pc hdisj
                            exact unboxInts_entry_ext_frame env (by simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc, ← hpcTe] using hpts)
                        exact intStep_one runtime env hstepS hstepT rfl
                          ⟨hfnFrame, .cons (hmkCont [dst] (by simp [verifierDestinations])
                            (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                            (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                            (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl) hrel.stack, rfl, hrel.sReach.next hstepS⟩
                      · simp only [hsigOk, ↓reduceIte] at hstepS hstepT
                        have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                        rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                        rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                        simp only [TracedStep.prepend] at hstepS hstepT
                        exact intStep_done runtime env hstepS hstepT rfl
                | exported m n arity =>
                  by_cases har : vals.length = arity
                  · simp only [har, ↓reduceIte] at hstepS hstepT
                    have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
                        (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
                      intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
                    rw [hpreC] at hstepS hstepT
                    refine unboxInts_invokeExport_step runtime env hrel.sReach
                      (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                      (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                      hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT
                      (hmkCont [dst] (by simp [verifierDestinations])
                        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
                        (fun _ _ _ _ h => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                        (mode := .keep (CoreToFullSsa.slot env.entry dst)) rfl rfl rfl)
                      (fun val => UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
                        (by simp [State.advance, State.withRegs, State.atPc, hmodS])
                        (by simp [State.advance, State.withRegs, State.atPc, hmodT])
                        hold hmid hnew (by omega)
                        (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
                        (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
                        (env.unboxIntsRegs_write_plain hold hinsAt (by simp [verifierDestinations]) hnoBox hdP.1 hdP.2
                          (fun ind hind _ _ vf lo hi hvf hrg => False.elim <| ind.i64OtherNoRange b oldBlk _ hold (hregs.staticFacts ind hind).exec
                            (List.mem_of_getElem? hinsAt) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hnoBox
                            (fun _ _ _ _ h _ => by unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)])
                            dst (by simp [verifierDestinations]) vf lo hi hvf hrg) hregs)
                        (by simp [State.advance, State.withRegs, State.atPc, hhsS])
                        (by simp [State.advance, State.withRegs, State.atPc, hhsT])
                        (by simp [State.advance, State.withRegs, State.atPc, hcS])
                        (by simp [State.advance, State.withRegs, State.atPc, hcT]))
                  · simp only [har, ↓reduceIte] at hstepS hstepT
                    have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                    rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                    rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                    simp only [TracedStep.prepend] at hstepS hstepT
                    exact intStep_done runtime env hstepS hstepT rfl
                | legacy _ =>
                  dsimp only at hstepS hstepT
                  have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                  rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                  rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                  simp only [TracedStep.prepend] at hstepS hstepT
                  exact intStep_done runtime env hstepS hstepT rfl
              | _ =>
                have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                dsimp only at hstepS hstepT
                rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT
                exact intStep_done runtime env hstepS hstepT rfl
      | _ => simp [CoreToFullSsa.instr] at hprojS

end InstrSite

end BeamcProofs.Opt.Extracted.UnboxScalar
