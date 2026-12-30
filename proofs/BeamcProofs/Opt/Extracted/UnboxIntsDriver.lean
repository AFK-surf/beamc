/-
  Front A-23: Concrete Zero-Callback Bridge for `opt.unbox.unbox_ints` on `CoreToFullSsa.program`

  Part 5 (`UnboxIntsDriver.lean`):
  - Terminator rewrite decoding (`terminatorRewrite_jump`, `terminatorRewrite_branch`,
    `terminatorRewrite_other`) and `known_of_masked_arm`.
  - Edge register preservation (`unboxIntsRegs_edge_write`).
  - Site Handler 4b (`unboxInts_site_aligned_term`): all terminators inside `fi`.
  - Site Handler 5 (`unboxInts_site_external`): all blocks outside `fi`.
  - Whole-program assembly:
    - `unboxInts_step_site`, `unboxInts_core_fullTraceRefines`, `unboxInts_stageBoundary`
    - `ProductionOptStage.ofUnboxIntsConcrete`
    - `ProductionOptStage.ofUnboxConcrete` (composing `unbox_ints` + `unbox_floats` on `opt.unbox.unbox`).
-/
import BeamcProofs.Opt.Extracted.UnboxIntsInstrSite
import BeamcProofs.Opt.Extracted.UnboxFloatsDriver
import BeamcProofs.Opt.Extracted.TrivialPhis

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open FullPassSound.ExtractedPassFullTrace
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands list_mapM_length_u
  blockPc_backedge_iff function_arr_size raise_eq_done)
open UnboxIntsEnv (intTargetOffset intTargetOffset_zero intTargetOffset_succ intTargetOffset_end intTargetOffset_getElem)

section Driver

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : IntRewrite p q fi facts updated count}
  {hpwf : UnboxIntsProgramCoreWf p fi facts external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### 1. Terminator Rewrite Decoding (`Unbox.TerminatorRewrite`) -/

private theorem arms_zero_eqI {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t1 : ssa.SsaTerm}
    (h : Unbox.Arms masks shadow arms t0 0 t1) : t1 = t0 := by
  cases h; rfl

private theorem arms_one_invI {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t1 : ssa.SsaTerm}
    (h : Unbox.Arms masks shadow arms t0 1 t1) :
    ∃ arm dst, arms.val[0]? = some (arm, dst) ∧ Unbox.Arm masks shadow t0 arm dst t1 := by
  cases h with
  | advance h0 hat harm => cases arms_zero_eqI h0; exact ⟨_, _, hat, harm⟩

private theorem arms_two_invI {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t2 : ssa.SsaTerm}
    (h : Unbox.Arms masks shadow arms t0 2 t2) :
    ∃ arm0 dst0 t1 arm1 dst1,
      arms.val[0]? = some (arm0, dst0) ∧ Unbox.Arm masks shadow t0 arm0 dst0 t1 ∧
      arms.val[1]? = some (arm1, dst1) ∧ Unbox.Arm masks shadow t1 arm1 dst1 t2 := by
  cases h with
  | advance h1 hat1 harm1 =>
    obtain ⟨arm0, dst0, hat0, harm0⟩ := arms_one_invI h1
    exact ⟨arm0, dst0, _, _, _, hat0, harm0, hat1, harm1⟩

private theorem term_arms_jump_valI {dst : ssa.BlockId} {args : Specret.Values}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms (.Jump dst args) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_JUMP, dst)] := by
  unfold opt.ir.term_arms at h
  simpa [alloc.vec.Vec.new] using push_ok _ _ _ h

private theorem term_arms_branch_valI {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : Specret.Values} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms (.Branch cond yes ys no ns) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_THEN, yes), (opt.ir.ARM_ELSE, no)] := by
  unfold opt.ir.term_arms at h
  obtain ⟨v1, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
  have hp1 := push_ok _ _ _ h1
  have hp2 := push_ok _ _ _ h2
  simp [alloc.vec.Vec.new] at hp1
  simpa [hp1] using hp2

private theorem term_arms_empty_otherI {tm : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms tm (alloc.vec.Vec.new _) = ok arms)
    (hother : (∃ vs, tm = .Return vs) ∨ (∃ c args, tm = .TailCallDirect c args) ∨
      (∃ m f args, tm = .TailCallBif m f args) ∨ (∃ f args, tm = .TailCallFun f args) ∨
      (∃ m f args, tm = .TailCallApply m f args) ∨ tm = .Unreachable ∨ (∃ c r, tm = .Raise c r)) :
    arms.val = [] := by
  rcases hother with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩
  all_goals unfold opt.ir.term_arms at h; cases Result.ok_injective h; rfl

private theorem terminatorRewrite_jumpI {masks : Unbox.Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock} {dst : ssa.BlockId} {oldArgs : Specret.Values}
    (htr : Unbox.TerminatorRewrite masks shadow midBlk newBlk)
    (hm : midBlk.term = .Jump dst oldArgs) :
    ∃ mask newArgs, masks.val[dst.val]? = some mask ∧
      Unbox.Arguments mask.deref shadow.deref oldArgs.deref oldArgs.val.length newArgs.val ∧
      newBlk.term = .Jump dst newArgs := by
  have hlisted := htr.listed; rw [hm] at hlisted
  have hval := term_arms_jump_valI hlisted
  have hed := htr.edits; rw [hm, hval] at hed
  obtain ⟨arm0, dst0, hat0, harm0⟩ := arms_one_invI hed
  rw [hval] at hat0; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat0
  rcases hat0 with ⟨rfl, rfl⟩
  generalize ht' : newBlk.term = t' at harm0
  cases harm0 with
  | noArgs hopen => simp [opt.ir.arm_args_mut] at hopen
  | withArgs hopen hmask hargs =>
    simp only [opt.ir.arm_args_mut, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen
    rcases hopen with ⟨h1, hput⟩; cases Option.some.inj h1
    refine ⟨_, _, by simpa [BeamcProofs.Ssa.deref_val] using hmask, hargs, ?_⟩
    rw [← hput]

private theorem terminatorRewrite_branchI {masks : Unbox.Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {oldYs oldNs : Specret.Values}
    (htr : Unbox.TerminatorRewrite masks shadow midBlk newBlk)
    (hm : midBlk.term = .Branch cond yes oldYs no oldNs) :
    ∃ mY mN newYs newNs,
      masks.val[yes.val]? = some mY ∧ masks.val[no.val]? = some mN ∧
      Unbox.Arguments mY.deref shadow.deref oldYs.deref oldYs.val.length newYs.val ∧
      Unbox.Arguments mN.deref shadow.deref oldNs.deref oldNs.val.length newNs.val ∧
      newBlk.term = .Branch cond yes newYs no newNs := by
  have hlisted := htr.listed; rw [hm] at hlisted
  have hval := term_arms_branch_valI hlisted
  have hed := htr.edits; rw [hm, hval] at hed
  obtain ⟨arm0, dst0, t1, arm1, dst1, hat0, harm0, hat1, harm1⟩ := arms_two_invI hed
  rw [hval] at hat0 hat1
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat1
  rcases hat0 with ⟨rfl, rfl⟩; rcases hat1 with ⟨rfl, rfl⟩
  cases harm0 with
  | noArgs hopen => simp [opt.ir.arm_args_mut, opt.ir.ARM_THEN] at hopen
  | withArgs hopen0 hmaskY hargsY =>
    simp only [opt.ir.arm_args_mut, opt.ir.ARM_THEN, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen0
    rcases hopen0 with ⟨h1, hput0⟩; cases Option.some.inj h1
    rw [← hput0] at harm1
    generalize ht' : newBlk.term = t' at harm1
    cases harm1 with
    | noArgs hopen => simp [opt.ir.arm_args_mut, opt.ir.ARM_ELSE] at hopen
    | withArgs hopen1 hmaskN hargsN =>
      have hneTE : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN; decide
      simp only [opt.ir.arm_args_mut, hneTE, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen1
      rcases hopen1 with ⟨h2, hput1⟩; cases Option.some.inj h2
      refine ⟨_, _, _, _, by simpa [BeamcProofs.Ssa.deref_val] using hmaskY,
        by simpa [BeamcProofs.Ssa.deref_val] using hmaskN, hargsY, hargsN, ?_⟩
      rw [← hput1]

private theorem terminatorRewrite_otherI {masks : Unbox.Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock}
    (htr : Unbox.TerminatorRewrite masks shadow midBlk newBlk)
    (hother : (∃ vs, midBlk.term = .Return vs) ∨ (∃ c args, midBlk.term = .TailCallDirect c args) ∨
      (∃ m f args, midBlk.term = .TailCallBif m f args) ∨ (∃ f args, midBlk.term = .TailCallFun f args) ∨
      (∃ m f args, midBlk.term = .TailCallApply m f args) ∨ midBlk.term = .Unreachable ∨ (∃ c r, midBlk.term = .Raise c r)) :
    newBlk.term = midBlk.term := by
  have hval := term_arms_empty_otherI htr.listed hother
  have hed := htr.edits; rw [hval] at hed
  exact arms_zero_eqI hed

private theorem noSwitch_of_funcI {f : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link}
    {arr : Array Block} (hfunc : CoreToFullSsa.function f base (fun _ => none) link = some arr) :
    ∀ b ∈ f.blocks.val, noSwitch b.term := by
  unfold CoreToFullSsa.function at hfunc
  cases h0 : f.blocks.val.head? with
  | none => simp [h0] at hfunc
  | some eb =>
    simp only [h0, Bind.bind, Option.bind] at hfunc
    cases hm : f.blocks.val.mapM (fun b => CoreToFullSsa.block f base eb.params.val (fun _ => none) b link) with
    | none => simp [hm] at hfunc
    | some bs =>
      intro b hb
      obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hb
      have hmap : ∀ {α β : Type} {fn : α → Option β} {xs : List α} {ys : List β} {i : Nat} {a : α},
          xs.mapM fn = some ys → xs[i]? = some a → ∃ y, fn a = some y := by
        intro α β fn xs; induction xs with
        | nil => intro _ _ _ _ h; simp at h
        | cons x rest ih =>
          intro ys i a h hi; simp only [List.mapM_cons, Bind.bind, Option.bind] at h
          cases hfx : fn x with
          | none => simp [hfx] at h
          | some fx =>
            cases hfr : rest.mapM fn with
            | none => simp [hfx, hfr] at h
            | some fr => cases i with | zero => simp at hi; subst hi; exact ⟨fx, hfx⟩ | succ i' => exact ih hfr hi
      obtain ⟨_, hblkSome⟩ := hmap hm (by rw [List.getElem?_eq_getElem hk, hbk])
      unfold CoreToFullSsa.block at hblkSome
      obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp hblkSome
      obtain ⟨_, htSome, _⟩ := Option.bind_eq_some_iff.mp h2
      cases htm : b.term with | Switch _ _ _ => rw [htm] at htSome; cases htSome | _ => trivial

/-! ### 2. Masked Edge Closure & `unboxIntsRegs_edge_write` -/

private theorem known_of_masked_armI (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b : Nat} {oldBlk : ssa.SsaBlock} {arm : U32} {dst : ssa.BlockId} {oldArgs : Specret.Values}
    {mask : alloc.vec.Vec Bool} {k : Nat} {arg : ssa.ValId}
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (harm : (arm, dst, oldArgs) ∈ referenceArms oldBlk.term)
    (hmask : edit.masks.val[dst.val]? = some mask)
    (hmt : mask.val[k]? = some true)
    (harg : oldArgs.val[k]? = some arg) :
    Known edit.analysis.live arg := by
  have hdstLtM : dst.val < edit.masks.val.length := (List.getElem?_eq_some_iff.mp hmask).1
  have hdstLt : dst.val < edit.analysis.original.blocks.val.length := by rw [← env.hmasksLen]; exact hdstLtM
  have hbind : (edit.masks.val[dst.val]?.bind fun m => m.val[k]?) = some true := by rw [hmask]; exact hmt
  obtain ⟨v, hvLt, hvLive, hvParam, bu, ku, hbuEq, hkuEq, hvDef⟩ := (env.hmasksIff dst.val k hdstLtM).mp hbind
  have hprod := production_incoming_edges (Nat.le_of_lt (hpwf.blocksBound _ edit.analysis.originalAt))
    (noSwitch_of_funcI env.info.funcS) edit.analysis.incomingEdges
  have hlenE : edit.analysis.edges.val.length = edit.analysis.original.blocks.val.length := hprod.1
  let group := edit.analysis.edges.val[dst.val]'(by omega)
  have hgroup : edit.analysis.edges.val[dst.val]? = some group := List.getElem?_eq_getElem (by omega)
  have hclV := env.hclosed v hvLt hvLive
  rw [hvParam] at hclV
  have hinc : Unbox.Incoming edit.analysis.original edit.analysis.live ku group :=
    hclV bu ku group hvDef (by rw [hbuEq]; exact hgroup)
  have hbLt32 : b < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.mp hold).1
    have := hpwf.blocksBound _ edit.analysis.originalAt; omega
  let bU : U32 := UScalar.ofNatCore b hbLt32
  have hbU : bU.val = b := rfl
  have hmemG : (bU, arm) ∈ group.val := by
    have hiff := hprod.2.2 dst.val (bU, arm)
    have hmemAt : (bU, arm) ∈ Dce.incomingAt edit.analysis.edges dst.val := by
      refine hiff.mpr ⟨hdstLt, by rw [hbU]; exact (List.getElem?_eq_some_iff.mp hold).1,
        oldBlk, dst, by rw [hbU]; exact hold, rfl, ?_⟩
      exact (lists_reference_arm (noSwitch_of_funcI env.info.funcS oldBlk (List.mem_of_getElem? hold))).mpr
        ⟨oldArgs, harm⟩
    simpa [Dce.incomingAt, hgroup] using hmemAt
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hmemG
  obtain ⟨val, hedge, hknown⟩ := hinc idx bU arm (by rw [List.getElem?_eq_getElem hidxLt, hidxEq])
  have hedgeArg : opt.rewrite.edge_arg edit.analysis.original bU arm (UScalar.cast .Usize ku) = ok (some arg) := by
    unfold opt.rewrite.edge_arg
    have hidxBlk : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        edit.analysis.original.blocks (UScalar.cast .Usize bU) = ok oldBlk := by
      rw [alloc.vec.Vec.index_slice_index]; unfold alloc.vec.Vec.index_usize; simp [hbU, hold]
    simp only [lift, bind_ok, hidxBlk]
    have hopen : opt.ir.arm_args oldBlk.term arm = ok (some oldArgs) := by
      cases htm : oldBlk.term with
      | Jump d jargs =>
        rw [htm] at harm; simp only [referenceArms, List.mem_singleton, Prod.mk.injEq] at harm
        rcases harm with ⟨rfl, rfl, rfl⟩; simp [opt.ir.arm_args]
      | Branch c y ys n ns =>
        rw [htm] at harm; simp only [referenceArms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at harm
        rcases harm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [opt.ir.arm_args, opt.ir.ARM_THEN]
        · have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN; decide
          simp [opt.ir.arm_args, hne]
      | _ => rw [htm] at harm; simp [referenceArms] at harm
    rw [hopen, bind_ok]; dsimp only
    have hkuLt : UScalar.cast .Usize ku < oldArgs.len := by
      have hkLt : k < oldArgs.val.length := (List.getElem?_eq_some_iff.mp harg).1
      change (UScalar.cast .Usize ku).val < oldArgs.val.length
      rw [cast_usize, hkuEq]; exact hkLt
    rw [ite_eq_left hkuLt]
    have hidxArg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
        oldArgs (UScalar.cast .Usize ku) = ok arg := by
      rw [alloc.vec.Vec.index_slice_index]; unfold alloc.vec.Vec.index_usize; simp [hkuEq, harg]
    rw [hidxArg, bind_ok]
  cases Option.some.inj (Result.ok_injective (hedge.symm.trans hedgeArg))
  exact hknown

/-- Reading & writing edge arguments across a `TerminatorRewrite` edge preserves `UnboxIntsRegs`
into `UnboxIntsPrologueRegs env dst.val hbmDst.boxes 0`! -/
private theorem unboxIntsRegs_edge_write (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b : Nat} {oldBlk : ssa.SsaBlock}
    {dst : ssa.BlockId} {oldDst midDst newDst : ssa.SsaBlock}
    {hbmDst : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldDst midDst}
    {htrDst : Unbox.TerminatorRewrite edit.masks edit.shadow midDst newDst}
    {mask : alloc.vec.Vec Bool} {oldArgs newArgs : Specret.Values}
    {rS rT : RegFile} {srcEdge tgtEdge : Edge} {right : List (Nat × FullVal)}
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hedge : oldBlk.term = .Jump dst oldArgs ∨
      (∃ c t1 a1 t2 a2, oldBlk.term = .Branch c t1 a1 t2 a2 ∧
        ((dst = t1 ∧ oldArgs = a1) ∨ (dst = t2 ∧ oldArgs = a2))))
    (holdDst : edit.analysis.original.blocks.val[dst.val]? = some oldDst)
    (hnewDst : edit.remapped.val[dst.val]? = some newDst)
    (hmask : edit.masks.val[dst.val]? = some mask)
    (hargs : Unbox.Arguments mask.deref edit.shadow.deref oldArgs.deref oldArgs.val.length newArgs.val)
    (hregs : env.UnboxIntsRegs b oldBlk.instrs.val.length rS rT)
    (hargWf : ∀ (k : Nat) arg, oldArgs.val[k]? = some arg →
      arg.val < edit.analysis.original.val_types.val.length ∧
      (mask.val[k]? = some true → Known edit.analysis.live arg))
    (hsrcE : CoreToFullSsa.edge edit.analysis.original env.base env.entry dst oldArgs.val = some srcEdge)
    (htgtE : CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val = some tgtEdge)
    (hreadT : readArguments rT tgtEdge.arguments = some right) :
    ∃ left,
      readArguments rS srcEdge.arguments = some left ∧
      env.UnboxIntsPrologueRegs dst.val hbmDst.boxes 0 (writeArguments rS left) (writeArguments rT right) := by
  -- Unpack `srcEdge` and `tgtEdge`
  have hsrcE' : srcEdge = ⟨CoreToFullSsa.blockPc edit.analysis.original env.base dst.val,
      (oldDst.params.val.zip oldArgs.val).map (fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a))⟩ ∧
      oldDst.params.val.length = oldArgs.val.length := by
    unfold CoreToFullSsa.edge at hsrcE; simp only [holdDst, Bind.bind, Option.bind] at hsrcE
    split at hsrcE
    · rename_i hlen; exact ⟨(Option.some.inj hsrcE).symm, hlen⟩
    · cases hsrcE
  have htgtE' : tgtEdge = ⟨CoreToFullSsa.blockPc env.after env.base dst.val,
      (newDst.params.val.zip newArgs.val).map (fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a))⟩ ∧
      newDst.params.val.length = newArgs.val.length := by
    unfold CoreToFullSsa.edge at htgtE
    have hblkT : env.after.blocks.val[dst.val]? = some newDst := hnewDst
    simp only [hblkT, Bind.bind, Option.bind] at htgtE
    split at htgtE
    · rename_i hlen; exact ⟨(Option.some.inj htgtE).symm, hlen⟩
    · cases htgtE
  rcases hsrcE' with ⟨rfl, hlenS⟩
  rcases htgtE' with ⟨rfl, hlenT⟩
  have hparamsEq : newDst.params.val = midDst.params.val := congrArg (fun v => v.val) htrDst.params
  have hdstLtM : dst.val < edit.masks.val.length := (List.getElem?_eq_some_iff.mp hmask).1
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
  -- Extract positional `Argument` from `Unbox.Arguments`
  have hargAt : ∀ {m : Nat} {out : List ssa.ValId}
      (ha : Unbox.Arguments mask.deref edit.shadow.deref oldArgs.deref m out)
      {k : Nat} {aS aT : ssa.ValId},
      oldArgs.val[k]? = some aS → out[k]? = some aT →
      Unbox.Argument mask.deref edit.shadow.deref k aS aT := by
    intro m out ha; induction ha with
    | initial => intro k _ _ _ h; simp at h
    | @append i rest aS0 aT0 hprev h0 hat0 ih =>
      intro k aS aT haS haT
      have hlenR : rest.length = i := by
        clear ih haS haT hat0 aT0 aS0 h0
        induction hprev with
        | initial => rfl
        | append _ _ _ ih' => simp [ih']
      by_cases hki : k < i
      · rw [List.getElem?_append_left (by omega)] at haT; exact ih haS haT
      · rw [List.getElem?_append_right (by omega)] at haT
        cases hd : k - i with
        | zero =>
          have hkeq : k = i := by omega
          subst hkeq; rw [hlenR, Nat.sub_self] at haT; simp only [List.getElem?_cons_zero, Option.some.injEq] at haT; subst haT
          rw [BeamcProofs.Ssa.deref_val] at h0
          cases Option.some.inj (h0.symm.trans haS); exact hat0
        | succ d =>
          have hlt1 : ¬(k - i < 1) := by omega
          rw [List.getElem?_eq_none (by simp; omega)] at haT; cases haT
  -- Relate `mask[k] = some true` to `pS = oldDst.params[k]` being a `Known` `.Param`
  have hmaskIffParam : ∀ {k : Nat} {pS : ssa.ValId},
      oldDst.params.val[k]? = some pS →
      (mask.val[k]? = some true ↔
        pS.val < edit.analysis.original.val_types.val.length ∧
        Known edit.analysis.live pS ∧
        edit.analysis.kinds.val[pS.val]? = some .Param) := by
    intro k pS hpS
    have hpSLt : pS.val < edit.analysis.original.val_types.val.length :=
      hdefInB pS (List.mem_flatMap.mpr ⟨oldDst, List.mem_of_getElem? holdDst, List.mem_append_left _ (List.mem_of_getElem? hpS)⟩)
    have hdstLt32 : dst.val < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp holdDst).1
      have := hpwf.blocksBound _ edit.analysis.originalAt; omega
    have hkLt32 : k < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hpS).1
      have := Unbox.block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? holdDst); omega
    let dstU : U32 := UScalar.ofNatCore dst.val hdstLt32
    let kU : U32 := UScalar.ofNatCore k hkLt32
    have hdefP : edit.analysis.defs.val[pS.val]? = some (.Param dstU kU) :=
      hdefSites.param (row := dstU) (index := kU) holdDst hpS
    constructor
    · intro hmt
      have hbind : (edit.masks.val[dst.val]?.bind fun m => m.val[k]?) = some true := by rw [hmask]; exact hmt
      obtain ⟨v, hvLt, hvLive, hvKind, bu, ku, hbuEq, hkuEq, hvDef⟩ := (env.hmasksIff dst.val k hdstLtM).mp hbind
      have hbuEq' : bu = dstU := UScalar.eq_of_val_eq hbuEq
      have hkuEq' : ku = kU := UScalar.eq_of_val_eq hkuEq
      subst hbuEq'; subst hkuEq'
      -- `v = pS` by uniqueness of definitions!
      have hvLt32 : v.val < 2 ^ 32 := by omega
      let vId : ssa.ValId := UScalar.ofNatCore v.val hvLt32
      have hvIdVal : vId.val = v.val := rfl
      have hvOrigin := FullPassSound.Dce.production_definition_origin huniq hdefInB edit.analysis.definitionSites
        (by rw [hvIdVal]; exact hvDef) (by simp)
      obtain ⟨row, blk', hrowBlk, hcase⟩ := hvOrigin
      rcases hcase with ⟨idx', hidxP, hsiteEq⟩ | ⟨_, _, _, _, hc⟩
      · have hrowLt32 : row < 2 ^ 32 := by
          have := (List.getElem?_eq_some_iff.mp hrowBlk).1
          have := hpwf.blocksBound _ edit.analysis.originalAt; omega
        have hidxLt32 : idx' < 2 ^ 32 := by
          have := (List.getElem?_eq_some_iff.mp hidxP).1
          have := Unbox.block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? hrowBlk); omega
        have hrowEq : row = dst.val := by
          injection hsiteEq with h1 _
          have h1v := congrArg UScalar.val h1
          have : row % 2 ^ 32 = dst.val := h1v.symm
          rw [Nat.mod_eq_of_lt hrowLt32] at this; exact this
        have hidxEq : idx' = k := by
          injection hsiteEq with _ h2
          have h2v := congrArg UScalar.val h2
          have : idx' % 2 ^ 32 = k := h2v.symm
          rw [Nat.mod_eq_of_lt hidxLt32] at this; exact this
        subst hrowEq; subst hidxEq
        cases Option.some.inj (holdDst.symm.trans hrowBlk)
        have hvValEq : v.val = pS.val := by
          have := Option.some.inj (hpS.symm.trans hidxP)
          exact hvIdVal.symm.trans (congrArg UScalar.val this.symm)
        have hvLive' : Known edit.analysis.live pS := by
          unfold Known; have : UScalar.cast .Usize pS = v := UScalar.eq_of_val_eq (by rw [cast_usize]; exact hvValEq.symm)
          rw [this]; exact hvLive
        exact ⟨hpSLt, hvLive', by rw [← hvValEq]; exact hvKind⟩
      · cases hc
    · rintro ⟨_, hknP, hkP⟩
      have hbind : (edit.masks.val[dst.val]?.bind fun m => m.val[k]?) = some true :=
        (env.hmasksIff dst.val k hdstLtM).mpr ⟨UScalar.cast .Usize pS, by rw [cast_usize]; exact hpSLt,
          hknP, by rw [cast_usize]; exact hkP, dstU, kU, rfl, rfl, by rw [cast_usize]; exact hdefP⟩
      rw [hmask] at hbind; exact hbind
  have hreachDst : env.dom.reach dst.val 0 := by
    have hedgeJ : Bsm.TermJumpEdge oldBlk.term dst oldArgs.val := by
      rcases hedge with h | ⟨c, t1, a1, t2, a2, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [h]; exact .jump
      · rw [h]; exact .branchYes
      · rw [h]; exact .branchNo
    exact env.dom.reach_step_jump b oldBlk dst oldDst oldArgs.val hold hedgeJ holdDst hregs.reach
  have hEdgeFacts : ∀ ind, env.factsInd = some ind →
      ind.exec dst.val ∧
      ∀ (k : Nat) (pS aS : ssa.ValId),
        oldDst.params.val[k]? = some pS → oldArgs.val[k]? = some aS →
        ∀ vfP loP hiP, opt.facts.Facts.val facts fi pS = ok vfP →
          opt.facts.int_range vfP = ok (some (loP, hiP)) →
          ∃ vfA loA hiA,
            opt.facts.Facts.val facts fi aS = ok vfA ∧
            opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
            loP.val ≤ loA.val ∧ hiA.val ≤ hiP.val := by
    intro ind hind
    have hsf := hregs.staticFacts ind hind
    rcases hedge with hjump | ⟨c, t1, a1, t2, a2, hbr, hArm⟩
    · obtain ⟨rf, hrf, hpr⟩ := ind.paramRange b oldBlk opt.ir.ARM_JUMP dst oldArgs oldDst
        hold hsf.exec (Or.inl ⟨hjump, rfl⟩) holdDst
      have hrfNew : rf = { vals := Array.repeat 3#usize core.num.U32.MAX, facts := Array.repeat 3#usize witness.ValFact.Any, n := 0#usize, feasible := true } := by
        simp only [opt.facts.refine_arm, hjump, opt.facts.EdgeRefine.new, Result.ok.injEq] at hrf
        exact hrf.symm
      have ⟨hexecD, hargRange⟩ := hpr (by rw [hrfNew])
      refine ⟨hexecD, fun k pS aS hpS haS vfP loP hiP hvfP hrgP => ?_⟩
      obtain ⟨vfA, loA, hiA, hEA, hrgA, hloLe, hhiLe⟩ := hargRange k pS aS hpS haS vfP loP hiP hvfP hrgP
      obtain ⟨vfA', hEA', hvalA⟩ := edge_arg_fact_of_n_zero (rf := rf) ind.valsEq (by rw [hrfNew]) aS
      cases Result.ok_injective (hEA.symm.trans hEA')
      exact ⟨vfA, loA, hiA, hvalA, hrgA, hloLe, hhiLe⟩
    · rcases hArm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rf, hrf, hpr⟩ := ind.paramRange b oldBlk opt.ir.ARM_THEN dst oldArgs oldDst
          hold hsf.exec (Or.inr ⟨c, dst, oldArgs, t2, a2, hbr, Or.inl ⟨rfl, rfl, rfl⟩⟩) holdDst
        obtain ⟨hfeas, hunref⟩ := ind.branchEdgeUnrefined b oldBlk c dst oldArgs t2 a2
          opt.ir.ARM_THEN dst oldArgs rf hold hsf.exec hbr (Or.inl ⟨rfl, rfl, rfl⟩) hrf
        have ⟨hexecD, hargRange⟩ := hpr hfeas
        refine ⟨hexecD, fun k pS aS hpS haS vfP loP hiP hvfP hrgP => ?_⟩
        obtain ⟨af, loR, hiR, hEA, hrgR, hloP, hhiP⟩ := hargRange k pS aS hpS haS vfP loP hiP hvfP hrgP
        obtain ⟨vfA, loA, hiA, hvalA, hrgA, hloR, hhiR⟩ :=
          hunref aS (List.mem_of_getElem? haS) af loR hiR hEA hrgR
        exact ⟨vfA, loA, hiA, hvalA, hrgA, le_trans hloP hloR, le_trans hhiR hhiP⟩
      · obtain ⟨rf, hrf, hpr⟩ := ind.paramRange b oldBlk opt.ir.ARM_ELSE dst oldArgs oldDst
          hold hsf.exec (Or.inr ⟨c, t1, a1, dst, oldArgs, hbr, Or.inr ⟨rfl, rfl, rfl⟩⟩) holdDst
        obtain ⟨hfeas, hunref⟩ := ind.branchEdgeUnrefined b oldBlk c t1 a1 dst oldArgs
          opt.ir.ARM_ELSE dst oldArgs rf hold hsf.exec hbr (Or.inr ⟨rfl, rfl, rfl⟩) hrf
        have ⟨hexecD, hargRange⟩ := hpr hfeas
        refine ⟨hexecD, fun k pS aS hpS haS vfP loP hiP hvfP hrgP => ?_⟩
        obtain ⟨af, loR, hiR, hEA, hrgR, hloP, hhiP⟩ := hargRange k pS aS hpS haS vfP loP hiP hvfP hrgP
        obtain ⟨vfA, loA, hiA, hvalA, hrgA, hloR, hhiR⟩ :=
          hunref aS (List.mem_of_getElem? haS) af loR hiR hEA hrgR
        exact ⟨vfA, loA, hiA, hvalA, hrgA, le_trans hloP hloR, le_trans hhiR hhiP⟩
  -- Step-by-step argument reader & relation
  have hreadStep : ∀ (k : Nat) (pS aS pT aT : ssa.ValId),
      oldDst.params.val[k]? = some pS → oldArgs.val[k]? = some aS →
      newDst.params.val[k]? = some pT → newArgs.val[k]? = some aT →
      ∀ vT, (CoreToFullSsa.operand env.entry aT).read rT = some vT →
      ∃ vS, (CoreToFullSsa.operand env.entry aS).read rS = some vS ∧
        ((¬ (pS.val < edit.analysis.original.val_types.val.length ∧ Known edit.analysis.live pS ∧
              edit.analysis.kinds.val[pS.val]? = some .Param) ∧ pT = pS ∧ vS = vT ∧
            (∀ ind, env.factsInd = some ind →
              ∀ a : Int64, vS = .i64 a → ∀ vf lo hi, opt.facts.Facts.val facts fi pS = ok vf →
                opt.facts.int_range vf = ok (some (lo, hi)) → lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val)) ∨
         (pS.val < edit.analysis.original.val_types.val.length ∧ Known edit.analysis.live pS ∧
          edit.analysis.kinds.val[pS.val]? = some .Param ∧
          edit.shadow.val[pS.val]? = some pT ∧
          (∃ rawB, .BoxI64 pS pT ∈ hbmDst.boxes ∧ rawB = pT) ∧
          (∃ a : Int64, vT = .i64 a ∧ vS = .int a.toInt ∧
            ∀ ind, env.factsInd = some ind →
              ∀ vf lo hi, opt.facts.Facts.val facts fi pS = ok vf →
                opt.facts.int_range vf = ok (some (lo, hi)) → lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val))) := by
    intro k pS aS pT aT hpS haS hpT haT vT hvT
    have hpe := hbmDst.paramEmit.getElem_iff hpS
    have hargK := hargAt hargs haS haT
    have ⟨haSLt, haSKnOfMask⟩ := hargWf k aS haS
    rcases hpe with ⟨hpSLt, hknP, hkP, raw, hshP, hnewRaw, hboxMem⟩ | ⟨hnotP, hnewSame⟩
    · have hpTEq : pT = raw := Option.some.inj ((hparamsEq ▸ hpT).symm.trans hnewRaw)
      subst hpTEq
      have hmaskTrue : mask.val[k]? = some true := (hmaskIffParam hpS).mpr ⟨hpSLt, hknP, hkP⟩
      have hknA : Known edit.analysis.live aS := haSKnOfMask hmaskTrue
      have hshA : edit.shadow.val[aS.val]? = some aT := by
        cases hargK with
        | raw _ hsh => rwa [BeamcProofs.Ssa.deref_val] at hsh
        | keep hne => rw [BeamcProofs.Ssa.deref_val] at hne; exact absurd hmaskTrue hne
      obtain ⟨_, ka, hka, _⟩ := env.known_kind hknA
      have hshRel : rT (CoreToFullSsa.slot env.entry aT) = none ∨
          ∃ a : Int64, rT (CoreToFullSsa.slot env.entry aT) = some (.i64 a) ∧
            rS (CoreToFullSsa.slot env.entry aS) = some (.int a.toInt) := by
        cases ka with
        | Box r0 =>
          have hrEq : aT = r0 := Option.some.inj (hshA.symm.trans (env.shadow_of_known_box hknA hka))
          subst hrEq
          have havA := env.dom.term_arg_avail b oldBlk dst oldArgs k aS aT hold hedge hregs.reach haS
            (env.boxDef_of_kind_box haSLt hka)
          exact hregs.boxShadowInv aS aT hknA hka havA
        | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | Param | BitBin _ _ _ | BitUn _ _ | Fix =>
          have hnbA : ∀ r0, edit.analysis.kinds.val[aS.val]? ≠ some (.Box r0) := by
            intro r0 h; rw [hka] at h; cases h
          exact hregs.shadowInv aS aT hknA hnbA hshA
      simp only [CoreToFullSsa.operand, Operand.read] at hvT ⊢
      rcases hshRel with hnone | ⟨a, htEq, hsEq⟩
      · rw [hnone] at hvT; cases hvT
      · rw [htEq] at hvT; cases Option.some.inj hvT
        refine ⟨.int a.toInt, hsEq, Or.inr ⟨hpSLt, hknP, hkP, hshP, ⟨pT, hboxMem, rfl⟩, ⟨a, rfl, rfl, ?_⟩⟩⟩
        intro ind hind vf lo hi hvf hrg
        have hsf := hregs.staticFacts ind hind
        have hrgA := hsf.rangeInv aS aT a hknA hshA (fun r0 hr0 =>
          env.dom.term_arg_avail b oldBlk dst oldArgs k aS r0 hold hedge hregs.reach haS (env.boxDef_of_kind_box haSLt hr0)) htEq
        obtain ⟨vfa, loA, hiA, hvfa, hrgA', hloLe, hhiLe⟩ := (hEdgeFacts ind hind).2 k pS aS hpS haS vf lo hi hvf hrg
        have ⟨h1, h2⟩ := hrgA vfa loA hiA hvfa hrgA'
        exact ⟨le_trans hloLe h1, le_trans h2 hhiLe⟩
    · have hpTEq : pT = pS := Option.some.inj ((hparamsEq ▸ hpT).symm.trans hnewSame)
      have hnotP' : ¬(pS.val < edit.analysis.original.val_types.val.length ∧ Known edit.analysis.live pS ∧
          edit.analysis.kinds.val[pS.val]? = some .Param) := fun ⟨h1, h2, h3⟩ => hnotP h1 h2 h3
      have hmaskFalse : mask.val[k]? ≠ some true := fun hmt => hnotP' ((hmaskIffParam hpS).mp hmt)
      have haTEq : aT = aS := by
        cases hargK with
        | raw hmt _ => rw [BeamcProofs.Ssa.deref_val] at hmt; exact absurd hmt hmaskFalse
        | keep _ => rfl
      subst haTEq
      have hreadEq := env.operand_read_agree hregs haSLt
      refine ⟨vT, hreadEq.trans hvT, Or.inl ⟨hnotP', hpTEq, rfl, ?_⟩⟩
      intro ind hind a hvEq vf lo hi hvf hrg
      have hsf := hregs.staticFacts ind hind
      have hsRead : rS (CoreToFullSsa.slot env.entry aT) = some (.i64 a) := by
        have h := hreadEq.trans hvT
        simp only [CoreToFullSsa.operand, Operand.read] at h
        rw [hvEq] at h; exact h
      obtain ⟨vfa, loA, hiA, hvfa, hrgA', hloLe, hhiLe⟩ := (hEdgeFacts ind hind).2 k pS aT hpS haS vf lo hi hvf hrg
      have ⟨h1, h2⟩ := hsf.i64RangeInv aT a hsRead vfa loA hiA hvfa hrgA'
      exact ⟨le_trans hloLe h1, le_trans h2 hhiLe⟩
  -- Initial `UnboxIntsPrologueRegs env dst.val hbmDst.boxes 0 rS rT` before writing edge args
  -- Wait: `pendingReady` on `(rS, rT)` only needs to hold AFTER all edge args are written!
  -- So we prove by induction over the prefix `0..m` that `agreeNonPending`, `shadowInv`, `boxShadowInv`, `rangeInv`
  -- hold on `(curS, curT)` AND `pendingReady` holds for all `boxes[j]` whose `p` is among the ALREADY-written params!
  have hnotKnownOfNotParam : ∀ {k : Nat} {pS : ssa.ValId},
      oldDst.params.val[k]? = some pS →
      ¬ (pS.val < edit.analysis.original.val_types.val.length ∧ Known edit.analysis.live pS ∧
          edit.analysis.kinds.val[pS.val]? = some .Param) →
      pS.val < edit.analysis.original.val_types.val.length ∧ ¬ Known edit.analysis.live pS := by
    intro k pS hpS hnot
    have hpSLt : pS.val < edit.analysis.original.val_types.val.length :=
      hdefInB pS (List.mem_flatMap.mpr ⟨oldDst, List.mem_of_getElem? holdDst, List.mem_append_left _ (List.mem_of_getElem? hpS)⟩)
    refine ⟨hpSLt, fun hkn => hnot ⟨hpSLt, hkn, ?_⟩⟩
    obtain ⟨_, kv, hkv, hkvNe⟩ := env.known_kind hkn
    obtain ⟨kv', hkv', hcl⟩ := env.hkindCl (UScalar.cast .Usize pS) (by rw [cast_usize]; exact hpSLt)
    rw [cast_usize] at hkv'; cases Option.some.inj (hkv'.symm.trans hkv)
    have hdstLt32 : dst.val < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp holdDst).1; have := hpwf.blocksBound _ edit.analysis.originalAt; omega
    have hkLt32 : k < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hpS).1
      have := Unbox.block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? holdDst); omega
    have hdefP := hdefSites.param (row := UScalar.ofNatCore dst.val hdstLt32) (index := UScalar.ofNatCore k hkLt32) holdDst hpS
    obtain ⟨_, hcls⟩ := classify_int_value_ne_no hcl hkvNe
    cases kv with
    | No => exact absurd rfl hkvNe
    | Param => exact hkv
    | Const _ => obtain ⟨_, _, _, _, hdefAt, _, _⟩ := hcls; rw [cast_usize] at hdefAt; cases Option.some.inj (hdefAt.symm.trans hdefP)
    | Box _ => obtain ⟨_, _, _, _, hdefAt, _, _⟩ := hcls; rw [cast_usize] at hdefAt; cases Option.some.inj (hdefAt.symm.trans hdefP)
    | Arith _ _ _ => obtain ⟨_, _, _, _, hdefAt, _, _, _⟩ := hcls; rw [cast_usize] at hdefAt; cases Option.some.inj (hdefAt.symm.trans hdefP)
    | BitBin op l r => exact absurd rfl ((env.hnoBitOrFix pS.val _ hkv).1 op l r)
    | BitUn op x => exact absurd rfl ((env.hnoBitOrFix pS.val _ hkv).2.1 op x)
    | Fix => exact absurd rfl (env.hnoBitOrFix pS.val _ hkv).2.2.1
    | Div l r => exact absurd rfl ((env.hnoBitOrFix pS.val _ hkv).2.2.2.1 l r)
    | Rem l r => exact absurd rfl ((env.hnoBitOrFix pS.val _ hkv).2.2.2.2 l r)
  have hparamsNodup : oldDst.params.val.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 oldDst (List.mem_of_getElem? holdDst))).1
  have hstepJumpAvail : ∀ v raw, IsIntBoxDef edit.analysis.original v raw →
      env.dom.avail dst.val 0 v → env.dom.avail b oldBlk.instrs.val.length v :=
    fun v raw hbd hav => env.dom.step_jump b oldBlk dst oldDst oldArgs v raw hold hedge holdDst hregs.reach hbd hav
  -- Invariant over writing edge arguments from index `k` onwards
  let EdgeInv (k : Nat) (curS curT : RegFile) : Prop :=
    (∀ s < env.entry.length + edit.analysis.original.val_types.val.length,
      (∀ (idx : Nat) (p raw : ssa.ValId), hbmDst.boxes[idx]? = some (ssa.SsaInstr.BoxI64 p raw) → s ≠ CoreToFullSsa.slot env.entry p) →
      curS s = curT s) ∧
    (∀ (idx : Nat) (p raw : ssa.ValId), hbmDst.boxes[idx]? = some (ssa.SsaInstr.BoxI64 p raw) →
      (∃ j < k, oldDst.params.val[j]? = some p) →
      ∀ a : Int64, curT (CoreToFullSsa.slot env.entry raw) = some (.i64 a) →
        curS (CoreToFullSsa.slot env.entry p) = some (.int a.toInt)) ∧
    (∀ (v raw : ssa.ValId), Known edit.analysis.live v →
      (∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r)) →
      edit.shadow.val[v.val]? = some raw →
      curT (CoreToFullSsa.slot env.entry raw) = none ∨
        ∃ a : Int64, curT (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
          curS (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)) ∧
    (∀ (v raw : ssa.ValId), Known edit.analysis.live v →
      edit.analysis.kinds.val[v.val]? = some (.Box raw) →
      env.dom.avail dst.val 0 v →
      curT (CoreToFullSsa.slot env.entry raw) = none ∨
        ∃ a : Int64, curT (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
          curS (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)) ∧
    (∀ ind, env.factsInd = some ind →
      UnboxIntsEnv.UnboxIntsStaticFacts env ind dst.val 0 curS curT)
  have hinitInv : EdgeInv 0 rS rT := by
    refine ⟨fun s hs _ => hregs.agree s hs, fun _ _ _ _ ⟨j, hj, _⟩ => by omega, hregs.shadowInv, ?_, ?_⟩
    · intro v raw hkn hkBox hav
      obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
      exact hregs.boxShadowInv v raw hkn hkBox (hstepJumpAvail v raw (env.boxDef_of_kind_box hvLt hkBox) hav)
    · intro ind hind
      have hsf := hregs.staticFacts ind hind
      refine ⟨(hEdgeFacts ind hind).1, ?_, hsf.i64RangeInv⟩
      intro v raw a hkn hraw hav ht
      refine hsf.rangeInv v raw a hkn hraw (fun r hr => ?_) ht
      obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
      exact hstepJumpAvail v r (env.boxDef_of_kind_box hvLt hr) (hav r hr)
  -- Induction over suffix lists starting at index `k`
  have hind : ∀ (k : Nat) (psS asS psT asT : List ssa.ValId),
      (∀ j p a, psS[j]? = some p → asS[j]? = some a → oldDst.params.val[k + j]? = some p ∧ oldArgs.val[k + j]? = some a) →
      (∀ j p a, psT[j]? = some p → asT[j]? = some a → newDst.params.val[k + j]? = some p ∧ newArgs.val[k + j]? = some a) →
      psS.length = asS.length → psT.length = asT.length → psS.length = psT.length →
      ∀ (curS curT : RegFile), EdgeInv k curS curT →
      ∀ rt, readArguments rT ((psT.zip asT).map fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) = some rt →
      ∃ lt,
        readArguments rS ((psS.zip asS).map fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) = some lt ∧
        EdgeInv (k + psS.length) (writeArguments curS lt) (writeArguments curT rt) := by
    intro k psS; induction psS generalizing k with
    | nil =>
      intro asS psT asT _ _ h1 h2 h3 curS curT hcur rt hread
      cases asS with | cons _ _ => simp at h1 | nil =>
      cases psT with | cons _ _ => simp at h3 | nil =>
      cases asT with | cons _ _ => simp at h2 | nil =>
      simp only [List.zip_nil_left, List.map_nil, readArguments, List.mapM_nil, Option.pure_def, Option.some.injEq] at hread
      subst hread; exact ⟨[], rfl, by simpa [writeArguments] using hcur⟩
    | cons pS restPS ih =>
      intro asS psT asT hSzip hTzip h1 h2 h3 curS curT hcur rt hread
      cases asS with | nil => simp at h1 | cons aS restAS =>
      cases psT with | nil => simp at h3 | cons pT restPT =>
      cases asT with | nil => simp at h2 | cons aT restAT =>
      simp only [List.zip_cons_cons, List.map_cons, readArguments, List.mapM_cons, Bind.bind, Option.bind] at hread
      cases hvT : (CoreToFullSsa.operand env.entry aT).read rT with
      | none => simp [hvT] at hread
      | some vT =>
        simp only [hvT, Option.map_some] at hread
        cases hrestT : readArguments rT ((restPT.zip restAT).map fun (d, a) =>
            (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) with
        | none => unfold readArguments at hrestT; rw [hrestT] at hread; cases hread
        | some rtRest =>
          unfold readArguments at hrestT; rw [hrestT] at hread
          simp only [Option.pure_def, Option.some.injEq] at hread; subst hread
          have ⟨hpSAt, haSAt⟩ := hSzip 0 pS aS rfl rfl
          have ⟨hpTAt, haTAt⟩ := hTzip 0 pT aT rfl rfl
          rw [Nat.add_zero] at hpSAt haSAt hpTAt haTAt
          obtain ⟨vS, hvS, hcase⟩ := hreadStep k pS aS pT aT hpSAt haSAt hpTAt haTAt vT hvT
          rcases hcur with ⟨hAg, hPend, hSh, hBoxSh, hSF⟩
          have hcurNext : EdgeInv (k + 1)
              (curS.write (CoreToFullSsa.slot env.entry pS) vS)
              (curT.write (CoreToFullSsa.slot env.entry pT) vT) := by
            rcases hcase with ⟨hnotP, hpTEq, rfl, hi64PS⟩ | ⟨hpSLt, hknP, hkP, hshP, ⟨_, hboxMem, _⟩, ⟨aVal, rfl, rfl, hrgAVal⟩⟩
            · rw [hpTEq]
              have ⟨hpSLt, hpSNotKn⟩ := hnotKnownOfNotParam hpSAt hnotP
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro s hs hnotB
                by_cases hsp : s = CoreToFullSsa.slot env.entry pS
                · subst hsp; simp [RegFile.write]
                · simp [RegFile.write, Ne.symm hsp, hAg s hs hnotB]
              · intro idx pB rawB hgetB ⟨j, hj, hpBAt⟩ a htB
                obtain ⟨_, _, heqB, _, _, hknB, hkB, hrawB⟩ := hbmDst.paramEmit.boxes_origin (List.mem_of_getElem? hgetB)
                cases heqB
                have hnbB : ∀ r0, edit.analysis.kinds.val[pB.val]? ≠ some (.Box r0) := by intro r0 h; rw [hkB] at h; cases h
                have hneR : CoreToFullSsa.slot env.entry rawB ≠ CoreToFullSsa.slot env.entry pS :=
                  env.shadow_slot_ne_orig hknB hnbB hrawB hpSLt
                have hneP : CoreToFullSsa.slot env.entry pB ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                  hpSNotKn (CoreToFullSsa.slot_injective env.entry h ▸ hknB)
                have hjLt : j < k := by
                  by_contra hge; have hjk : j = k := by omega
                  subst hjk; rw [hpSAt] at hpBAt; cases Option.some.inj hpBAt; exact hpSNotKn hknB
                simp only [RegFile.write, ite_eq_right (Ne.symm hneR)] at htB
                simp only [RegFile.write, ite_eq_right (Ne.symm hneP)]
                exact hPend idx pB rawB hgetB ⟨j, hjLt, hpBAt⟩ a htB
              · intro v raw hknV hnbV hshV
                have hneV : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                  hpSNotKn (CoreToFullSsa.slot_injective env.entry h ▸ hknV)
                have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pS :=
                  env.shadow_slot_ne_orig hknV hnbV hshV hpSLt
                simp only [RegFile.write, ite_eq_right (Ne.symm hneV), ite_eq_right (Ne.symm hneR)]
                exact hSh v raw hknV hnbV hshV
              · intro v raw hknV hkBox havV
                have hneV : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                  hpSNotKn (CoreToFullSsa.slot_injective env.entry h ▸ hknV)
                obtain ⟨hvLt, _, _, _⟩ := env.known_kind hknV
                have hnotPar := env.dom.box_raw_not_param_at_avail dst.val oldDst v raw holdDst hreachDst
                  (env.boxDef_of_kind_box hvLt hkBox) havV
                have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                  hnotPar (CoreToFullSsa.slot_injective env.entry h ▸ List.mem_of_getElem? hpSAt)
                simp only [RegFile.write, ite_eq_right (Ne.symm hneV), ite_eq_right (Ne.symm hneR)]
                exact hBoxSh v raw hknV hkBox havV
              · intro ind hind
                have hsf := hSF ind hind
                refine ⟨hsf.exec, ?_, ?_⟩
                · intro v raw a hknV hshV havV htV
                  obtain ⟨hvLt, kv, hkv, _⟩ := env.known_kind hknV
                  cases kv with
                  | Box r0 =>
                    have hrEq : raw = r0 := Option.some.inj (hshV.symm.trans (env.shadow_of_known_box hknV hkv))
                    subst hrEq
                    have hnotPar := env.dom.box_raw_not_param_at_avail dst.val oldDst v raw holdDst hreachDst
                      (env.boxDef_of_kind_box hvLt hkv) (havV raw hkv)
                    have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                      hnotPar (CoreToFullSsa.slot_injective env.entry h ▸ List.mem_of_getElem? hpSAt)
                    simp only [RegFile.write, ite_eq_right (Ne.symm hneR)] at htV
                    exact hsf.rangeInv v raw a hknV hshV havV htV
                  | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | Param | BitBin _ _ _ | BitUn _ _ | Fix =>
                    have hnbV : ∀ r0, edit.analysis.kinds.val[v.val]? ≠ some (.Box r0) := by intro r0 h; rw [hkv] at h; cases h
                    have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pS :=
                      env.shadow_slot_ne_orig hknV hnbV hshV hpSLt
                    simp only [RegFile.write, ite_eq_right (Ne.symm hneR)] at htV
                    exact hsf.rangeInv v raw a hknV hshV havV htV
                · intro v a hsV vf lo hi hvf hrg
                  by_cases hvEq : v = pS
                  · subst hvEq
                    simp [RegFile.write] at hsV
                    exact hi64PS ind hind a hsV vf lo hi hvf hrg
                  · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS :=
                      fun h => hvEq (CoreToFullSsa.slot_injective env.entry h)
                    simp [RegFile.write, Ne.symm hne] at hsV
                    exact hsf.i64RangeInv v a hsV vf lo hi hvf hrg
            · -- Masked param `pS` with `shadow[pS] = some pT`, `.BoxI64 pS pT ∈ hbmDst.boxes`
              have hnbP : ∀ r0, edit.analysis.kinds.val[pS.val]? ≠ some (.Box r0) := by intro r0 h; rw [hkP] at h; cases h
              obtain ⟨idxB, hidxBLt, hidxBEq⟩ := List.getElem_of_mem hboxMem
              have hboxAt : hbmDst.boxes[idxB]? = some (.BoxI64 pS pT) := by rw [List.getElem?_eq_getElem hidxBLt, hidxBEq]
              have hpTNeOrig : ∀ s < env.entry.length + edit.analysis.original.val_types.val.length,
                  s ≠ CoreToFullSsa.slot env.entry pT := by
                intro s hs heq
                obtain ⟨r', hr', hge, _, _⟩ := env.shadow_of_known_fresh hknP hnbP
                cases Option.some.inj (hshP.symm.trans hr')
                rw [Unbox.UnboxEnv.slot_not_in_entry env.entry (env.shadow_not_in_entry hknP hnbP hshP)] at heq
                omega
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro s hs hnotB
                have hneS : s ≠ CoreToFullSsa.slot env.entry pS := hnotB idxB pS pT hboxAt
                have hneT : s ≠ CoreToFullSsa.slot env.entry pT := hpTNeOrig s hs
                simp only [RegFile.write, ite_eq_right (Ne.symm hneS), ite_eq_right (Ne.symm hneT)]
                exact hAg s hs hnotB
              · intro idx pB rawB hgetB ⟨j, hj, hpBAt⟩ a htB
                obtain ⟨_, _, heqB, _, _, hknB, hkB, hrawB⟩ := hbmDst.paramEmit.boxes_origin (List.mem_of_getElem? hgetB)
                cases heqB
                have hnbB : ∀ r0, edit.analysis.kinds.val[pB.val]? ≠ some (.Box r0) := by intro r0 h; rw [hkB] at h; cases h
                by_cases hpEq : pB = pS
                · subst hpEq
                  cases Option.some.inj (hshP.symm.trans hrawB)
                  simp only [RegFile.write, ite_true] at htB ⊢
                  cases Option.some.inj htB; rfl
                · have hneP : CoreToFullSsa.slot env.entry pB ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                    hpEq (CoreToFullSsa.slot_injective env.entry h)
                  have hneR : CoreToFullSsa.slot env.entry rawB ≠ CoreToFullSsa.slot env.entry pT := fun h =>
                    hpEq (env.shadow_slot_inj hknB hknP hnbB hnbP hrawB hshP h)
                  have hjLt : j < k := by
                    by_contra hge; have hjk : j = k := by omega
                    subst hjk; rw [hpSAt] at hpBAt; cases Option.some.inj hpBAt; exact hpEq rfl
                  simp only [RegFile.write, ite_eq_right (Ne.symm hneR)] at htB
                  simp only [RegFile.write, ite_eq_right (Ne.symm hneP)]
                  exact hPend idx pB rawB hgetB ⟨j, hjLt, hpBAt⟩ a htB
              · intro v raw hknV hnbV hshV
                by_cases hvEq : v = pS
                · subst hvEq
                  cases Option.some.inj (hshP.symm.trans hshV)
                  exact Or.inr ⟨aVal, by simp [RegFile.write], by simp [RegFile.write]⟩
                · have hneS : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                    hvEq (CoreToFullSsa.slot_injective env.entry h)
                  have hneT : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pT := fun h =>
                    hvEq (env.shadow_slot_inj hknV hknP hnbV hnbP hshV hshP h)
                  simp only [RegFile.write, ite_eq_right (Ne.symm hneS), ite_eq_right (Ne.symm hneT)]
                  exact hSh v raw hknV hnbV hshV
              · intro v raw hknV hkBox havV
                have hvNe : v ≠ pS := fun h => by subst h; rw [hkP] at hkBox; cases hkBox
                have hneS : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS := fun h =>
                  hvNe (CoreToFullSsa.slot_injective env.entry h)
                obtain ⟨hvLt, _, _, _⟩ := env.known_kind hknV
                have hbd := env.boxDef_of_kind_box hvLt hkBox
                have hrawLt : raw.val < edit.analysis.original.val_types.val.length := by
                  rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
                  exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
                    (.BoxI64 v raw) (List.mem_of_getElem? hinsv) raw (by simp [allInstrOperands])
                have hneT : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pT :=
                  hpTNeOrig _ (env.slot_lt_orig_bound hrawLt)
                simp only [RegFile.write, ite_eq_right (Ne.symm hneS), ite_eq_right (Ne.symm hneT)]
                exact hBoxSh v raw hknV hkBox havV
              · intro ind hind
                have hsf := hSF ind hind
                refine ⟨hsf.exec, ?_, ?_⟩
                · intro v raw a hknV hshV havV htV
                  obtain ⟨hvLt, kv, hkv, _⟩ := env.known_kind hknV
                  cases kv with
                  | Box r0 =>
                    have hrEq : raw = r0 := Option.some.inj (hshV.symm.trans (env.shadow_of_known_box hknV hkv))
                    subst hrEq
                    have hbd := env.boxDef_of_kind_box hvLt hkv
                    have hrawLt : raw.val < edit.analysis.original.val_types.val.length := by
                      rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
                      exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
                        (.BoxI64 v raw) (List.mem_of_getElem? hinsv) raw (by simp [allInstrOperands])
                    have hneT : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pT :=
                      hpTNeOrig _ (env.slot_lt_orig_bound hrawLt)
                    simp only [RegFile.write, ite_eq_right (Ne.symm hneT)] at htV
                    exact hsf.rangeInv v raw a hknV hshV havV htV
                  | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | Param | BitBin _ _ _ | BitUn _ _ | Fix =>
                    have hnbV : ∀ r0, edit.analysis.kinds.val[v.val]? ≠ some (.Box r0) := by intro r0 h; rw [hkv] at h; cases h
                    by_cases hvEq : v = pS
                    · subst hvEq
                      cases Option.some.inj (hshP.symm.trans hshV)
                      simp only [RegFile.write, ite_true] at htV
                      cases Option.some.inj htV
                      exact hrgAVal ind hind
                    · have hneT : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry pT := fun h =>
                        hvEq (env.shadow_slot_inj hknV hknP hnbV hnbP hshV hshP h)
                      simp only [RegFile.write, ite_eq_right (Ne.symm hneT)] at htV
                      exact hsf.rangeInv v raw a hknV hshV havV htV
                · intro v a hsV vf lo hi hvf hrg
                  by_cases hvEq : v = pS
                  · subst hvEq; simp [RegFile.write] at hsV
                  · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry pS :=
                      fun h => hvEq (CoreToFullSsa.slot_injective env.entry h)
                    simp [RegFile.write, Ne.symm hne] at hsV
                    exact hsf.i64RangeInv v a hsV vf lo hi hvf hrg
          obtain ⟨ltRest, hreadS', hfinal⟩ := ih (k + 1) restAS restPT restAT
            (fun j p a hp ha => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hSzip (j + 1) p a hp ha)
            (fun j p a hp ha => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hTzip (j + 1) p a hp ha)
            (by simpa using h1) (by simpa using h2) (by simpa using h3) _ _ hcurNext rtRest hrestT
          refine ⟨(CoreToFullSsa.slot env.entry pS, vS) :: ltRest, ?_, ?_⟩
          · simp only [List.zip_cons_cons, List.map_cons, readArguments, List.mapM_cons, hvS, Option.map_some]
            unfold readArguments at hreadS'; rw [hreadS']; rfl
          · simpa only [writeArguments, List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 restPS.length] using hfinal
  have hlenEq : oldDst.params.val.length = newDst.params.val.length := by
    rw [hparamsEq, hbmDst.paramEmit.length_eq]
  obtain ⟨left, hreadS, hfin⟩ := hind 0 oldDst.params.val oldArgs.val newDst.params.val newArgs.val
    (fun j p a hp ha => ⟨by simpa using hp, by simpa using ha⟩)
    (fun j p a hp ha => ⟨by simpa using hp, by simpa using ha⟩)
    hlenS hlenT hlenEq rS rT hinitInv right hreadT
  rcases hfin with ⟨hAg, hPend, hSh, hBoxSh, hSF⟩
  refine ⟨left, hreadS, ⟨hreachDst, Nat.zero_le _, ?_, ?_, hSh, hBoxSh, hSF⟩⟩
  · intro s hs hnotP; exact hAg s hs (fun idx p raw hget => hnotP idx p raw (Nat.zero_le _) hget)
  · intro idx p raw _ hget a ht
    obtain ⟨_, _, heq, hpMem, _, _, _, _⟩ := hbmDst.paramEmit.boxes_origin (List.mem_of_getElem? hget)
    cases heq
    obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hpMem
    exact hPend idx p raw hget ⟨j, by simpa using hjLt, by rw [List.getElem?_eq_getElem hjLt, hjEq]⟩ a ht

/-! ### 3. Site Handler 4b: `aligned` terminator (`pos = oldBlk.instrs.val.length`) -/

private theorem codeAt_source_term (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s : State World} {b : Nat} {oldBlk : ssa.SsaBlock}
    (hmod : s.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + oldBlk.instrs.val.length) :
    CoreToFullSsa.codeAt source s =
      (CoreToFullSsa.term edit.analysis.original env.base env.entry (fun _ => none) oldBlk.term
        (CoreToFullSsa.programLink (funIndex := none) p)).map Block.control :=
  Bsm.codeAt_term_of_function (program := source) (s := s) env.info.funcS
    (fun off hoff => by change (source.blocks s.frame.point.modAtom)[env.base + off]? = _; rw [hmod]; exact env.info.placedS off hoff)
    env.entryS hold hpc

private theorem codeAt_target_term (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {t : State World} {b : Nat} {newBlk : ssa.SsaBlock}
    (hmod : t.frame.point.modAtom = env.modAtom)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hpc : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b + newBlk.instrs.val.length) :
    CoreToFullSsa.codeAt target t =
      (CoreToFullSsa.term env.after env.base env.entry (fun _ => none) newBlk.term
        (CoreToFullSsa.programLink (funIndex := none) q)).map Block.control := by
  have h := Bsm.codeAt_term_of_function (program := target) (s := t) env.info.funcT
    (fun off hoff => by change (target.blocks t.frame.point.modAtom)[env.base + off]? = _; rw [hmod]; exact env.info.placedT off hoff)
    env.entryT hnew hpc
  rwa [env.entryParamsEq] at h

/-- Entering block `dst` after edge writes lands in `boxPrologue` (if `boxes ≠ []`) or `aligned` (if `boxes = []`). -/
private theorem unboxInts_enter_block_frame (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {dst : ssa.BlockId} {oldDst midDst newDst : ssa.SsaBlock}
    {hbmDst : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldDst midDst}
    {htrDst : Unbox.TerminatorRewrite edit.masks edit.shadow midDst newDst}
    {rS' rT' : RegFile}
    (holdDst : edit.analysis.original.blocks.val[dst.val]? = some oldDst)
    (hmidDst : edit.rewritten.val[dst.val]? = some midDst)
    (hnewDst : edit.remapped.val[dst.val]? = some newDst)
    (hp : env.UnboxIntsPrologueRegs dst.val hbmDst.boxes 0 rS' rT') :
    env.UnboxIntsFrameRel
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc edit.analysis.original env.base dst.val⟩, rS', [], none⟩
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base dst.val⟩, rT', [], none⟩ := by
  cases hbx : hbmDst.boxes with
  | nil =>
    rw [hbx] at hp
    have hregs0 := env.unboxIntsPrologue_done hp
    exact UnboxIntsEnv.UnboxIntsFrameRel.aligned dst.val 0 oldDst midDst newDst hbmDst htrDst
      rfl rfl holdDst hmidDst hnewDst (Nat.zero_le _)
      (by simp) (by simp [intTargetOffset, hbx]) hregs0 rfl rfl rfl rfl
  | cons _ _ =>
    exact UnboxIntsEnv.UnboxIntsFrameRel.boxPrologue dst.val 0 oldDst midDst newDst hbmDst htrDst
      rfl rfl holdDst hmidDst hnewDst (by rw [hbx]; simp)
      rfl (by simp) hp rfl rfl rfl rfl

theorem unboxInts_site_aligned_term (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (_hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + oldBlk.instrs.val.length)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
      intTargetOffset hbm.boxes hbm.chunks oldBlk.instrs.val.length)
    (hregs : env.UnboxIntsRegs b oldBlk.instrs.val.length s.frame.regs t.frame.regs)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have hoffEnd : intTargetOffset hbm.boxes hbm.chunks oldBlk.instrs.val.length = newBlk.instrs.val.length := by
    have hcode := congrArg (fun v => v.val) htr.code
    rw [intTargetOffset_end hbm.chunksLen, hcode, hbm.instrsEq]
  have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b + newBlk.instrs.val.length := by
    rw [hpcT, hoffEnd]
  have hcodeS := codeAt_source_term env hmodS hold hpcS
  have hcodeT := codeAt_target_term env hmodT hnew hpcT'
  have huses : ∀ u ∈ allTermOperands oldBlk.term, u.val < edit.analysis.original.val_types.val.length :=
    (hpwf.usesInBounds _ edit.analysis.originalAt oldBlk (List.mem_of_getElem? hold)).2
  have hmidTerm : midBlk.term = oldBlk.term := hbm.termEq
  -- Helper for taking a jump/branch edge `dst`
  have htakeEdge : ∀ {dst : ssa.BlockId} {mask : alloc.vec.Vec Bool} {oldArgs newArgs : Specret.Values}
      {srcEdge tgtEdge : Edge} {right : List (Nat × FullVal)},
      (oldBlk.term = .Jump dst oldArgs ∨
        (∃ c t1 a1 t2 a2, oldBlk.term = .Branch c t1 a1 t2 a2 ∧
          ((dst = t1 ∧ oldArgs = a1) ∨ (dst = t2 ∧ oldArgs = a2)))) →
      edit.masks.val[dst.val]? = some mask →
      Unbox.Arguments mask.deref edit.shadow.deref oldArgs.deref oldArgs.val.length newArgs.val →
      (∀ (k : Nat) arg, oldArgs.val[k]? = some arg →
        arg.val < edit.analysis.original.val_types.val.length ∧
        (mask.val[k]? = some true → Known edit.analysis.live arg)) →
      CoreToFullSsa.edge edit.analysis.original env.base env.entry dst oldArgs.val = some srcEdge →
      CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val = some tgtEdge →
      readArguments t.frame.regs tgtEdge.arguments = some right →
      (∀ left, readArguments s.frame.regs srcEdge.arguments = some left →
        FullSsa.step runtime source s = jump runtime (s.withRegs (writeArguments s.frame.regs left)) srcEdge.target) →
      FullSsa.step runtime target t = jump runtime (t.withRegs (writeArguments t.frame.regs right)) tgtEdge.target →
      IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
    intro dst mask oldArgs newArgs srcEdge tgtEdge right hedge hmask hargs hargWf hsrcE htgtE hreadT hstepSFn hstepT
    have hdstLt : dst.val < edit.analysis.original.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp hmask).1; have := env.hmasksLen; omega
    obtain ⟨oldDst, midDst, newDst, holdDst, hmidDst, hnewDst, ⟨hbmDst⟩, ⟨htrDst⟩⟩ := env.block_layout_exact hdstLt
    obtain ⟨left, hreadS, hpDst⟩ := unboxIntsRegs_edge_write env (hbmDst := hbmDst) (htrDst := htrDst)
      hold hedge holdDst hnewDst hmask hargs hregs hargWf hsrcE htgtE hreadT
    have hstepS := hstepSFn left hreadS
    have hsrcTarget : srcEdge.target = CoreToFullSsa.blockPc edit.analysis.original env.base dst.val := by
      unfold CoreToFullSsa.edge at hsrcE; simp only [holdDst, Bind.bind, Option.bind] at hsrcE
      split at hsrcE
      · cases Option.some.inj hsrcE; rfl
      · cases hsrcE
    have htgtTarget : tgtEdge.target = CoreToFullSsa.blockPc env.after env.base dst.val := by
      unfold CoreToFullSsa.edge at htgtE
      have hblkT : env.after.blocks.val[dst.val]? = some newDst := hnewDst
      simp only [hblkT, Bind.bind, Option.bind] at htgtE
      split at htgtE
      · cases Option.some.inj htgtE; rfl
      · cases htgtE
    rw [hsrcTarget] at hstepS; rw [htgtTarget] at hstepT
    have hdstLtT : dst.val < env.after.blocks.val.length := (List.getElem?_eq_some_iff.mp hnewDst).1
    have hbackIff : CoreToFullSsa.blockPc edit.analysis.original env.base dst.val ≤ s.frame.point.pc ↔
        CoreToFullSsa.blockPc env.after env.base dst.val ≤ t.frame.point.pc := by
      rw [hpcS, hpcT',
        blockPc_backedge_iff edit.analysis.original env.base hold le_rfl hdstLt,
        blockPc_backedge_iff env.after env.base hnew le_rfl hdstLtT]
    have hframeDst := unboxInts_enter_block_frame env (hbmDst := hbmDst) (htrDst := htrDst)
      holdDst hmidDst hnewDst hpDst
    by_cases hle : CoreToFullSsa.blockPc edit.analysis.original env.base dst.val ≤ s.frame.point.pc
    · simp only [jump, State.withRegs, State.atPc, State.charge, hrel.proc, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
      refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
      simpa only [hmodS, hmodT, hhsS, hhsT, hcS, hcT] using hframeDst
    · simp only [jump, State.withRegs, State.atPc, hrel.proc, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
      refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
      simpa only [hmodS, hmodT, hhsS, hhsT, hcS, hcT] using hframeDst
  cases htm : oldBlk.term with
  | Switch _ _ _ =>
    exact absurd (noSwitch_of_funcI env.info.funcS oldBlk (List.mem_of_getElem? hold)) (by simp [noSwitch, htm])
  | Unreachable =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmidTerm.trans htm)))))))
    rw [hmidTerm, htm] at hnewT
    apply intStep_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
    rw [hcodeT, hnewT]; rfl
  | Jump dst oldArgs =>
    obtain ⟨mask, newArgs, hmask, hargs, hnewT⟩ := terminatorRewrite_jumpI htr (hmidTerm.trans htm)
    rw [htm] at hcodeS; rw [hnewT] at hcodeT
    simp only [CoreToFullSsa.term] at hcodeS hcodeT
    cases htgtE : CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val with
    | none =>
      apply intStep_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT, htgtE]; rfl
    | some tgtEdge =>
      cases hsrcE : CoreToFullSsa.edge edit.analysis.original env.base env.entry dst oldArgs.val with
      | none =>
        -- Impossible because `htgtE = some` implies `dst` exists and `oldDst.params.length = oldArgs.length`
        have hdstLt : dst.val < edit.analysis.original.blocks.val.length := by
          have := (List.getElem?_eq_some_iff.mp hmask).1; have := env.hmasksLen; omega
        obtain ⟨oldDst, midDst, newDst, holdDst, _, hnewDst, ⟨hbmDst⟩, ⟨htrDst⟩⟩ := env.block_layout_exact hdstLt
        unfold CoreToFullSsa.edge at htgtE hsrcE
        have hblkT : env.after.blocks.val[dst.val]? = some newDst := hnewDst
        simp only [hblkT, Bind.bind, Option.bind] at htgtE
        simp only [holdDst, Bind.bind, Option.bind] at hsrcE
        split at htgtE
        · rename_i hlenT
          have hlenArgs : newArgs.val.length = oldArgs.val.length := by
            have hgen : ∀ {m : Nat} {out : List ssa.ValId},
                Unbox.Arguments mask.deref edit.shadow.deref oldArgs.deref m out → out.length = m := by
              intro m out h; induction h with | initial => rfl | append _ _ _ ih => simp [ih]
            exact hgen hargs
          have hlenP : oldDst.params.val.length = newDst.params.val.length := by
            rw [congrArg (fun v => v.val) htrDst.params, hbmDst.paramEmit.length_eq]
          rw [ite_eq_left (by omega)] at hsrcE; cases hsrcE
        · cases htgtE
      | some srcEdge =>
        rw [hsrcE] at hcodeS; rw [htgtE] at hcodeT
        dsimp only [Option.map] at hcodeS hcodeT
        cases hreadT : readArguments t.frame.regs tgtEdge.arguments with
        | none =>
          apply intStep_stuck runtime env
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
          rw [hcodeT]; simp only [exec, execTerm, execEdge, Operand.read, readArguments] at hreadT ⊢; simp [hreadT]
        | some right =>
          refine htakeEdge (Or.inl htm) hmask hargs (fun k arg harg =>
            ⟨huses arg (by simp [allTermOperands, htm, List.mem_of_getElem? harg]),
             fun hmt => known_of_masked_armI env (arm := opt.ir.ARM_JUMP) hold (by simp [referenceArms, htm]) hmask hmt harg⟩)
            hsrcE htgtE hreadT
            (fun left hreadS => by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS]; simp only [exec, execTerm, execEdge, Operand.read, readArguments, writeArguments] at hreadS ⊢; simp [hreadS])
            (by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT]; simp only [exec, execTerm, execEdge, Operand.read, readArguments, writeArguments] at hreadT ⊢; simp [hreadT])
  | Branch cond yes oldYs no oldNs =>
    obtain ⟨mY, mN, newYs, newNs, hmY, hmN, haY, haN, hnewT⟩ := terminatorRewrite_branchI htr (hmidTerm.trans htm)
    rw [htm] at hcodeS; rw [hnewT] at hcodeT
    simp only [CoreToFullSsa.term, Bind.bind, Option.bind] at hcodeS hcodeT
    have hcondLt : cond.val < edit.analysis.original.val_types.val.length :=
      huses cond (by simp [allTermOperands, htm])
    cases htY : CoreToFullSsa.edge env.after env.base env.entry yes newYs.val with
    | none =>
      apply intStep_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT, htY]; rfl
    | some tgtY =>
      cases htN : CoreToFullSsa.edge env.after env.base env.entry no newNs.val with
      | none =>
        apply intStep_stuck runtime env
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
        rw [hcodeT, htY, htN]; rfl
      | some tgtN =>
        have hsrcEdgeEx : ∀ (d : ssa.BlockId) (m : alloc.vec.Vec Bool) (oa na : Specret.Values) (te : Edge),
            edit.masks.val[d.val]? = some m →
            Unbox.Arguments m.deref edit.shadow.deref oa.deref oa.val.length na.val →
            CoreToFullSsa.edge env.after env.base env.entry d na.val = some te →
            ∃ se, CoreToFullSsa.edge edit.analysis.original env.base env.entry d oa.val = some se := by
          intro d m oa na te hm ha hte
          have hdLt : d.val < edit.analysis.original.blocks.val.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1; have := env.hmasksLen; omega
          obtain ⟨oldD, midD, newD, holdD, _, hnewD, ⟨hbmD⟩, ⟨htrD⟩⟩ := env.block_layout_exact hdLt
          unfold CoreToFullSsa.edge at hte ⊢
          have hblkT : env.after.blocks.val[d.val]? = some newD := hnewD
          simp only [hblkT, Bind.bind, Option.bind] at hte; simp only [holdD, Bind.bind, Option.bind]
          split at hte
          · rename_i hlenT
            have hlenA : na.val.length = oa.val.length := by
              have hgen : ∀ {m' : Nat} {out : List ssa.ValId},
                  Unbox.Arguments m.deref edit.shadow.deref oa.deref m' out → out.length = m' := by
                intro m' out h; induction h with | initial => rfl | append _ _ _ ih => simp [ih]
              exact hgen ha
            have hlenP : oldD.params.val.length = newD.params.val.length := by
              rw [congrArg (fun v => v.val) htrD.params, hbmD.paramEmit.length_eq]
            rw [ite_eq_left (by omega)]; exact ⟨_, rfl⟩
          · cases hte
        obtain ⟨srcY, hsY⟩ := hsrcEdgeEx yes mY oldYs newYs tgtY hmY haY htY
        obtain ⟨srcN, hsN⟩ := hsrcEdgeEx no mN oldNs newNs tgtN hmN haN htN
        rw [hsY, hsN] at hcodeS; rw [htY, htN] at hcodeT
        simp only [Pure.pure, Option.map_some] at hcodeS hcodeT
        have hcondEq := env.operand_read_agree hregs hcondLt
        cases hcondT : (CoreToFullSsa.operand env.entry cond).read t.frame.regs with
        | none =>
          apply intStep_stuck runtime env
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
          rw [hcodeT]; simp [exec, execTerm, hcondT]
        | some cv =>
          cases cv with
          | bool choose =>
            cases choose with
            | true =>
              cases hreadT : readArguments t.frame.regs tgtY.arguments with
              | none =>
                apply intStep_stuck runtime env
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
                rw [hcodeT]; simp only [exec, execTerm, execEdge, hcondT, readArguments] at hreadT ⊢; simp [hreadT]
              | some right =>
                refine htakeEdge (Or.inr ⟨cond, yes, oldYs, no, oldNs, htm, Or.inl ⟨rfl, rfl⟩⟩) hmY haY
                  (fun k arg harg => ⟨huses arg (by simp [allTermOperands, htm, List.mem_of_getElem? harg]),
                    fun hmt => known_of_masked_armI env (arm := opt.ir.ARM_THEN) hold (by simp [referenceArms, htm]) hmY hmt harg⟩)
                  hsY htY hreadT
                  (fun left hreadS => by
                    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
                    rw [hcodeS]; simp only [exec, execTerm, execEdge, hcondEq.trans hcondT, readArguments, writeArguments] at hreadS ⊢; simp [hreadS])
                  (by
                    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
                    rw [hcodeT]; simp only [exec, execTerm, execEdge, hcondT, readArguments, writeArguments] at hreadT ⊢; simp [hreadT])
            | false =>
              cases hreadT : readArguments t.frame.regs tgtN.arguments with
              | none =>
                apply intStep_stuck runtime env
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
                rw [hcodeT]; simp only [exec, execTerm, execEdge, hcondT, readArguments] at hreadT ⊢; simp [hreadT]
              | some right =>
                refine htakeEdge (Or.inr ⟨cond, yes, oldYs, no, oldNs, htm, Or.inr ⟨rfl, rfl⟩⟩) hmN haN
                  (fun k arg harg => ⟨huses arg (by simp [allTermOperands, htm, List.mem_of_getElem? harg]),
                    fun hmt => known_of_masked_armI env (arm := opt.ir.ARM_ELSE) hold (by simp [referenceArms, htm]) hmN hmt harg⟩)
                  hsN htN hreadT
                  (fun left hreadS => by
                    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
                    rw [hcodeS]; simp only [exec, execTerm, execEdge, hcondEq.trans hcondT, readArguments, writeArguments] at hreadS ⊢; simp [hreadS])
                  (by
                    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
                    rw [hcodeT]; simp only [exec, execTerm, execEdge, hcondT, readArguments, writeArguments] at hreadT ⊢; simp [hreadT])
          | _ =>
            apply intStep_stuck runtime env
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
            rw [hcodeT]; simp [exec, execTerm, hcondT]
  | Raise cls rsn =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cls, rsn, hmidTerm.trans htm⟩))))))
    apply intStep_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
    rw [hcodeT, hnewT, hmidTerm, htm]; rfl
  | Return vs =>
    have hnewT := terminatorRewrite_otherI htr (Or.inl ⟨vs, hmidTerm.trans htm⟩)
    rw [hmidTerm, htm] at hnewT; rw [htm] at hcodeS; rw [hnewT] at hcodeT
    have hreadEq := unboxIntsRegs_read_orig_list env hregs (by simpa [allTermOperands, htm] using huses)
    have hstepS : FullSsa.step runtime source s =
        match (vs.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
        | some vals => returnValues s vals | none => .stuck := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
      rw [hcodeS]; rfl
    have hstepT : FullSsa.step runtime target t =
        match (vs.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
        | some vals => returnValues t vals | none => .stuck := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
      rw [hcodeT]; rfl
    rw [hreadEq] at hstepS
    cases hvR : (vs.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
    | none => apply intStep_stuck runtime env; rw [hstepT, hvR]
    | some vals =>
      rw [hvR] at hstepS hstepT
      exact unboxInts_return_step runtime env hrel.sReach hrel.stack hrel.proc (vals := vals) (tr := [])
        (by cases h : returnValues s vals <;> simp [hstepS, h, TracedStep.prepend])
        (by cases h : returnValues t vals <;> simp [hstepT, h, TracedStep.prepend])
  | TailCallDirect callee args =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inl ⟨callee, args, hmidTerm.trans htm⟩))
    rw [hmidTerm, htm] at hnewT; rw [htm] at hcodeS; rw [hnewT] at hcodeT
    have hreadEq := unboxIntsRegs_read_orig_list env hregs (by simpa [allTermOperands, htm] using huses)
    have hmodEqF : env.after.mod_atom.val = edit.analysis.original.mod_atom.val := congrArg (·.val) env.after_modAtom
    cases htT : CoreToFullSsa.term env.after env.base env.entry (fun _ => none) (.TailCallDirect callee args) (CoreToFullSsa.programLink (funIndex := none) q) with
    | none =>
      apply intStep_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT, htT]; rfl
    | some tmT =>
      cases htS : CoreToFullSsa.term edit.analysis.original env.base env.entry (fun _ => none) (.TailCallDirect callee args) (CoreToFullSsa.programLink (funIndex := none) p) with
      | none =>
        -- Impossible since `funcS` succeeded on `oldBlk`
        have hfunc := env.info.funcS; unfold CoreToFullSsa.function at hfunc
        rw [env.entryS] at hfunc; simp only [Bind.bind, Option.bind] at hfunc
        cases hbmS : edit.analysis.original.blocks.val.mapM (fun blk =>
            CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) with
        | none => rw [hbmS] at hfunc; cases hfunc
        | some blks =>
          have hmem : ∃ y, CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) oldBlk (CoreToFullSsa.programLink (funIndex := none) p) = some y := by
            clear hfunc
            have hgen : ∀ (xs : List ssa.SsaBlock) (blks : List (List Block)) (b : Nat),
                xs.mapM (fun blk => CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) = some blks →
                xs[b]? = some oldBlk →
                ∃ y, CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) oldBlk (CoreToFullSsa.programLink (funIndex := none) p) = some y := by
              intro xs; induction xs with
              | nil => intro _ _ _ h; simp at h
              | cons x r ih =>
                intro blks b hbm hget
                simp only [List.mapM_cons, Bind.bind, Option.bind] at hbm
                cases hx : CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) x (CoreToFullSsa.programLink (funIndex := none) p) with
                | none => simp [hx] at hbm
                | some y =>
                  cases hr : r.mapM (fun blk => CoreToFullSsa.block edit.analysis.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) with
                  | none => simp [hx, hr] at hbm
                  | some yrs =>
                    cases b with
                    | zero => simp at hget; subst hget; exact ⟨y, hx⟩
                    | succ b' => exact ih yrs b' hr hget
            exact hgen edit.analysis.original.blocks.val blks b hbmS hold
          obtain ⟨_, hbOk⟩ := hmem
          unfold CoreToFullSsa.block at hbOk
          obtain ⟨_, _, hb2⟩ := Option.bind_eq_some_iff.mp hbOk
          obtain ⟨_, htmOk, _⟩ := Option.bind_eq_some_iff.mp hb2
          rw [htm, htS] at htmOk; cases htmOk
      | some tmS =>
        rw [htS] at hcodeS; rw [htT] at hcodeT; simp only [Option.map_some] at hcodeS hcodeT
        have htS' : CoreToFullSsa.term edit.analysis.original env.base env.entry (fun _ => none)
            (.TailCallDirect callee args) (CoreToFullSsa.programLink (funIndex := none) p) = some tmS := htS
        have htT' : CoreToFullSsa.term edit.analysis.original env.base env.entry (fun _ => none)
            (.TailCallDirect callee args) (CoreToFullSsa.programLink (funIndex := none) q) = some tmT := by
          simpa only [CoreToFullSsa.term, hmodEqF] using htT
        simp only [CoreToFullSsa.term] at htS' htT'
        have hrelCal : (∃ sp tp reps, tmS = (match reps with | none => Term.callDirect sp (args.val.map (CoreToFullSsa.operand env.entry)) .tail | some rs => Term.callWorker sp rs (args.val.map (CoreToFullSsa.operand env.entry)) .tail) ∧
            tmT = (match reps with | none => Term.callDirect tp (args.val.map (CoreToFullSsa.operand env.entry)) .tail | some rs => Term.callWorker tp rs (args.val.map (CoreToFullSsa.operand env.entry)) .tail) ∧
            Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length env.modAtom sp tp args.val.length) ∨
            (∃ m n, tmS = Term.callImport m n (args.val.map (CoreToFullSsa.operand env.entry)) .tail ∧
              tmT = Term.callImport m n (args.val.map (CoreToFullSsa.operand env.entry)) .tail) := by
          cases hcalS : (CoreToFullSsa.programLink (funIndex := none) p).callee callee with
          | none => simp [hcalS] at htS'
          | some cs =>
            cases hcalT : (CoreToFullSsa.programLink (funIndex := none) q).callee callee with
            | none => simp [hcalT] at htT'
            | some ct =>
              simp only [hcalS, hcalT] at htS' htT'
              exact CoreToFullSsa.directCall_relocate_info
                (Rel := Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length)
                htS' htT' (unboxInts_callee_rel_fi env) env.info.exportIdEq
        rcases hrelCal with ⟨sp, tp, reps, rfl, rfl, htar⟩ | ⟨m, n, rfl, rfl⟩
        · cases reps with
          | none =>
            have hstepS : FullSsa.step runtime source s =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                | some vals => callLocal runtime s sp vals .tail | none => .stuck := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS]; rfl
            have hstepT : FullSsa.step runtime target t =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                | some vals => callLocal runtime t tp vals .tail | none => .stuck := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT]; rfl
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
              rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
              simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hmodS, hmodT, TracedStep.prepend] at hstepS hstepT
              exact intStep_one runtime env hstepS hstepT rfl
                ⟨unboxInts_callee_frame env (sp := ⟨env.modAtom, sp⟩) (tp := ⟨env.modAtom, tp⟩) (hlenV ▸ htar) rfl, hrel.stack, rfl, hrel.sReach.next hstepS⟩
          | some rs =>
            have hstepS : FullSsa.step runtime source s =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                | some vals => if CallRep.acceptsAll rs vals then callLocal runtime s sp vals .tail else .stuck | none => .stuck := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS]; rfl
            have hstepT : FullSsa.step runtime target t =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                | some vals => if CallRep.acceptsAll rs vals then callLocal runtime t tp vals .tail else .stuck | none => .stuck := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT]; rfl
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              by_cases hacc : CallRep.acceptsAll rs vals
              · have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
                simp only [hreadEq, hreadT, hacc, ↓reduceIte] at hstepS; simp only [hreadT, hacc, ↓reduceIte] at hstepT
                simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hmodS, hmodT, TracedStep.prepend] at hstepS hstepT
                exact intStep_one runtime env hstepS hstepT rfl
                  ⟨unboxInts_callee_frame env (sp := ⟨env.modAtom, sp⟩) (tp := ⟨env.modAtom, tp⟩) (hlenV ▸ htar) rfl, hrel.stack, rfl, hrel.sReach.next hstepS⟩
              · apply intStep_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
        · have hstepS : FullSsa.step runtime source s =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
              | some vals => callExt runtime source.exports source.funs s m n vals .tail | none => .stuck := by
            change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
            rw [hcodeS]; rfl
          have hstepT : FullSsa.step runtime target t =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | some vals => callExt runtime target.exports target.funs t m n vals .tail | none => .stuck := by
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
            rw [hcodeT]; rfl
          cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
          | some vals =>
            rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
            simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
            exact unboxInts_invokeExport_step runtime env hrel.sReach
              (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
              (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
              hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT trivial (fun _ => trivial)
  | TailCallBif modAtom funAtom args =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inr (Or.inl ⟨modAtom, funAtom, args, hmidTerm.trans htm⟩)))
    rw [hmidTerm, htm] at hnewT; rw [htm] at hcodeS; rw [hnewT] at hcodeT
    have hreadEq := unboxIntsRegs_read_orig_list env hregs (by simpa [allTermOperands, htm] using huses)
    have hstepS : FullSsa.step runtime source s =
        match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
        | some vals => callExt runtime source.exports source.funs s modAtom.val funAtom.val vals .tail | none => .stuck := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
      rw [hcodeS]; rfl
    have hstepT : FullSsa.step runtime target t =
        match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
        | some vals => callExt runtime target.exports target.funs t modAtom.val funAtom.val vals .tail | none => .stuck := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
      rw [hcodeT]; rfl
    cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
    | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
    | some vals =>
      rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
      simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
      exact unboxInts_invokeExport_step runtime env hrel.sReach
        (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
        (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
        hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT trivial (fun _ => trivial)
  | TailCallApply modV funV args =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨modV, funV, args, hmidTerm.trans htm⟩)))))
    rw [hmidTerm, htm] at hnewT; rw [htm] at hcodeS; rw [hnewT] at hcodeT
    have hmLt : modV.val < edit.analysis.original.val_types.val.length := huses modV (by simp [allTermOperands, htm])
    have hfLt : funV.val < edit.analysis.original.val_types.val.length := huses funV (by simp [allTermOperands, htm])
    have haLt : ∀ u ∈ args.val, u.val < edit.analysis.original.val_types.val.length :=
      fun u hu => huses u (by simp [allTermOperands, htm, hu])
    have hstepS : FullSsa.step runtime source s =
        match (CoreToFullSsa.operand env.entry modV).read s.frame.regs,
              (CoreToFullSsa.operand env.entry funV).read s.frame.regs,
              (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
        | some mv, some fv, some vals => apply runtime source.exports source.funs s mv fv vals .tail | _, _, _ => .stuck := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
      rw [hcodeS]; rfl
    have hstepT : FullSsa.step runtime target t =
        match (CoreToFullSsa.operand env.entry modV).read t.frame.regs,
              (CoreToFullSsa.operand env.entry funV).read t.frame.regs,
              (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
        | some mv, some fv, some vals => apply runtime target.exports target.funs t mv fv vals .tail | _, _, _ => .stuck := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
      rw [hcodeT]; rfl
    rw [env.operand_read_agree hregs hmLt, env.operand_read_agree hregs hfLt, unboxIntsRegs_read_orig_list env hregs haLt] at hstepS
    cases hmR : (CoreToFullSsa.operand env.entry modV).read t.frame.regs with
    | none => apply intStep_stuck runtime env; rw [hstepT, hmR]
    | some mv =>
      cases hfR : (CoreToFullSsa.operand env.entry funV).read t.frame.regs with
      | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR]
      | some fv =>
        cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
        | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR, haR]
        | some vals =>
          rw [hmR, hfR, haR] at hstepS hstepT; simp only [apply, State.charge, hrel.proc] at hstepS hstepT
          cases mv with
          | atom m =>
            cases fv with
            | atom n =>
              have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
                  (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
                intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
              rw [hpreC] at hstepS hstepT
              exact unboxInts_invokeExport_step runtime env hrel.sReach
                (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT trivial (fun _ => trivial)
            | _ =>
              have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
              rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
              rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
              simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
          | _ =>
            have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
            rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
            rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
            simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
  | TailCallFun funId args =>
    have hnewT := terminatorRewrite_otherI htr (Or.inr (Or.inr (Or.inr (Or.inl ⟨funId, args, hmidTerm.trans htm⟩))))
    rw [hmidTerm, htm] at hnewT; rw [htm] at hcodeS; rw [hnewT] at hcodeT
    have hfLt : funId.val < edit.analysis.original.val_types.val.length := huses funId (by simp [allTermOperands, htm])
    have haLt : ∀ u ∈ args.val, u.val < edit.analysis.original.val_types.val.length :=
      fun u hu => huses u (by simp [allTermOperands, htm, hu])
    have hstepS : FullSsa.step runtime source s =
        match (CoreToFullSsa.operand env.entry funId).read s.frame.regs,
              (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
        | some fv, some vals => callFun runtime source.exports source.funs s fv vals .tail | _, _ => .stuck := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
      rw [hcodeS]; rfl
    have hstepT : FullSsa.step runtime target t =
        match (CoreToFullSsa.operand env.entry funId).read t.frame.regs,
              (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
        | some fv, some vals => callFun runtime target.exports target.funs t fv vals .tail | _, _ => .stuck := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
      rw [hcodeT]; rfl
    rw [env.operand_read_agree hregs hfLt, unboxIntsRegs_read_orig_list env hregs haLt] at hstepS
    cases hfR : (CoreToFullSsa.operand env.entry funId).read t.frame.regs with
    | none => apply intStep_stuck runtime env; rw [hstepT, hfR]
    | some fv =>
      cases haR : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
      | none => apply intStep_stuck runtime env; rw [hstepT, hfR, haR]
      | some vals =>
        rw [hfR, haR] at hstepS hstepT; simp only [callFun, State.charge, hrel.proc] at hstepS hstepT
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
              simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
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
                    have haEq : vals.length = arity := Classical.not_not.mp har; rw [List.length_append, haEq, hsigOk]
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
                  exact intStep_one runtime env hstepS hstepT rfl ⟨hfnFrame, hrel.stack, rfl, hrel.sReach.next hstepS⟩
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
              exact unboxInts_invokeExport_step runtime env hrel.sReach
                (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
                hrel.frame hrel.stack rfl (by simp [State.currentModule, hmodS, hmodT]) hstepS hstepT trivial (fun _ => trivial)
            · simp only [har, ↓reduceIte] at hstepS hstepT
              have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
              rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
              rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
              simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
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
          simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl

/-! ### 4. Site Handler 5: External blocks outside `fi` -/

private theorem blockPc_row_lt_sizeI {g : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link}
    {arr : Array Block} {b row : Nat} {blk : ssa.SsaBlock}
    (hfunc : CoreToFullSsa.function g base (fun _ => none) link = some arr)
    (hblk : g.blocks.val[b]? = some blk) (hrow : row ≤ blk.instrs.val.length) :
    CoreToFullSsa.blockPc g 0 b + row < arr.size := by
  have hsz := function_arr_size g base hfunc
  have hbLt : b < g.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  have hdrop : g.blocks.val.drop b = blk :: g.blocks.val.drop (b + 1) := by
    rw [List.drop_eq_getElem_cons hbLt]
    have hEq := Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk); rw [hEq]
  have hfold : ∀ (xs : List ssa.SsaBlock) (acc : Nat),
      acc ≤ xs.foldl (fun pc b => pc + b.instrs.val.length + 1) acc := by
    intro xs; induction xs with | nil => intro _; exact le_rfl | cons x r ih =>
      intro acc; simp only [List.foldl_cons]; exact le_trans (by omega) (ih _)
  rw [hsz]; unfold CoreToFullSsa.blockPc
  have htake : g.blocks.val = g.blocks.val.take b ++ blk :: g.blocks.val.drop (b + 1) := by
    rw [← hdrop, List.take_append_drop]
  conv_rhs => rw [List.take_of_length_le le_rfl, htake, List.foldl_append, List.foldl_cons]
  have hle := hfold (g.blocks.val.drop (b + 1))
    ((g.blocks.val.take b).foldl (fun pc b => pc + b.instrs.val.length + 1) 0 + blk.instrs.val.length + 1)
  omega

private theorem mkExtFrameI (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {fS fT : Frame}
    (hpts : env.extLayout.points fS.point fT.point)
    (hregs : fS.regs = fT.regs)
    (hhsS : fS.handlers = []) (hhsT : fT.handlers = [])
    (hcS : fS.caught = none) (hcT : fT.caught = none) :
    env.UnboxIntsFrameRel fS fT :=
  UnboxIntsEnv.UnboxIntsFrameRel.external
    { location := hpts
      regs := fun _ _ hr => by cases Option.some.inj hr; exact congrFun hregs _
      sourceHandlers := hhsS
      targetHandlers := hhsT
      sourceCaught := hcS
      targetCaught := hcT }

private theorem ext_pc_leI (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {pS1 pT1 pS2 pT2 : Point}
    (h1 : env.extLayout.points pS1 pT1) (h2 : env.extLayout.points pS2 pT2)
    (hm : pS1.modAtom = pS2.modAtom) :
    pS1.pc ≤ pS2.pc ↔ pT1.pc ≤ pT2.pc := by
  rcases h1 with ⟨_, ⟨hne1, hpc1⟩ | ⟨hm1, hlt1, hpc1⟩ | ⟨hm1, hge1, _, hpc1⟩⟩ <;>
  rcases h2 with ⟨_, ⟨hne2, hpc2⟩ | ⟨hm2, hlt2, hpc2⟩ | ⟨hm2, hge2, _, hpc2⟩⟩
  all_goals first | (exfalso; exact hne1 (hm.trans hm2)) | (exfalso; exact hne2 (hm.symm.trans hm1)) | omega

theorem unboxInts_site_external (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    (hpts : env.extLayout.points s.frame.point t.frame.point)
    (hregsEq : s.frame.regs = t.frame.regs)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have hmodEq : s.frame.point.modAtom = t.frame.point.modAtom := hpts.1
  have hpcT : t.frame.point.pc = Bsm.hoistRelocPc env.modAtom env.base env.base
      env.lenS env.lenT s.frame.point.modAtom s.frame.point.pc := Bsm.hoistExtRelocation_pc_eq hpts
  have hout : s.frame.point.modAtom = env.modAtom →
      s.frame.point.pc < env.base ∨ env.base + env.lenS ≤ s.frame.point.pc := by
    intro hm; rcases hpts.2 with ⟨hne, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hge, _, _⟩
    · exact absurd hm hne
    · exact Or.inl hlt
    · exact Or.inr hge
  rcases env.info.extBlockAt s.frame.point.modAtom s.frame.point.pc t.frame.point.pc hout
      (by simpa only [Bsm.hoistRelocPc] using hpcT) with
    hnone | ⟨g, baseS, baseT, off, arrGS, arrGT, hoff, hsize, hgMod, hpcS, hpcTEq, hdisjLt, hdisjGe,
      hbaseT, hfuncGS, hfuncGT, hsrcAt, htgtAt⟩
  · apply intStep_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
    have : CoreToFullSsa.codeAt target t = none := by
      change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = none
      rw [← hmodEq]; exact hnone.2
    rw [this]
  · have hcodeS : CoreToFullSsa.codeAt source s = some (arrGS[off]'(hsize.symm ▸ hoff)) := hsrcAt
    have hcodeT : CoreToFullSsa.codeAt target t = some (arrGT[off]'hoff) := by
      change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _; rw [← hmodEq]; exact htgtAt
    obtain ⟨b, blk, row, hblk, hrowLe, hpcOff⟩ :=
      Bsm.decodePc_of_function hfuncGT (by omega : baseT ≤ baseT + off) (by omega)
    have hoffEq : off = CoreToFullSsa.blockPc g 0 b + row := by
      rw [Bsm.blockPc_eq_add_zero g baseT b] at hpcOff; omega
    obtain ⟨entryG, hentryG⟩ : ∃ eb, g.blocks.val.head? = some eb := by
      have hf := hfuncGS; unfold CoreToFullSsa.function at hf
      cases h0 : g.blocks.val.head? with | none => rw [h0] at hf; cases hf | some eb => exact ⟨eb, rfl⟩
    have hbasePts : env.extLayout.points ⟨g.mod_atom.val, baseS⟩ ⟨g.mod_atom.val, baseT⟩ := by
      have hbaseOut : g.mod_atom.val = env.modAtom → baseS < env.base ∨ env.base + env.lenS ≤ baseS := fun hm => by
        by_cases hlt : baseS < env.base; exact Or.inl hlt; exact Or.inr (hdisjGe (hgMod.symm.trans hm) hlt)
      have hp := Bsm.hoistExtRelocation_points_reloc
        (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
        (lenBefore := env.lenS) (lenAfter := env.lenT) g.mod_atom.val baseS hbaseOut
      have hbaseT' : baseT = (if g.mod_atom.val = env.modAtom then
          if baseS < env.base then baseS else env.base + env.lenT + (baseS - (env.base + env.lenS))
        else baseS) := by simpa only [hgMod] using hbaseT
      simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc, ← hbaseT'] using hp
    have hdisjG : g.mod_atom.val = env.modAtom → baseS < env.base → baseS + arrGS.size ≤ env.base :=
      fun hm hlt => hdisjLt (hgMod.symm.trans hm) hlt
    have hblkBoundsG : ∀ dst : ssa.BlockId, g.blocks.val[dst.val]?.isSome = true →
        CoreToFullSsa.blockPc g 0 dst.val < arrGS.size := by
      intro dst hsome; obtain ⟨blkD, hblkD⟩ := Option.isSome_iff_exists.mp hsome
      have := blockPc_row_lt_sizeI hfuncGS hblkD (Nat.zero_le _); omega
    have hentryLenEq : edit.analysis.original.param_types.val.length = env.entry.length :=
      hpwf.entryParamLenEq edit.analysis.original env.entryBlkS edit.analysis.originalAt
        (by simpa [List.head?_eq_getElem?] using env.entryS)
    have hcalleeG : ∀ id fS pcS0, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS0) →
        ∃ fT pcT0, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT0) ∧
          fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
          fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
          (fS.mod_atom.val = g.mod_atom.val →
            Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length
              g.mod_atom.val pcS0 pcT0 fS.param_types.val.length) := by
      intro id fS pcS0 hcS
      rcases env.info.calleeRel id fS pcS0 hcS with ⟨_, rfl, rfl, hcT⟩ | ⟨_, hdisjC, hcT⟩
      · refine ⟨env.after, env.base, hcT, env.after_modAtom, env.after_funAtom, env.after_conv,
          env.after_paramTypes, env.after_retTypes, fun hm => Or.inl ⟨hm.symm, rfl, rfl, le_of_eq hentryLenEq⟩⟩
      · refine ⟨fS, _, hcT, rfl, rfl, rfl, rfl, rfl, fun hm => Or.inr ?_⟩
        have hp := Bsm.hoistExtRelocation_points_reloc
          (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
          (lenBefore := env.lenS) (lenAfter := env.lenT) g.mod_atom.val pcS0 (fun h0 => hdisjC (hm.trans h0))
        simpa only [hm, Bsm.hoistRelocPc] using hp
    have hrelBlk : Bsm.HoistRelocatedBlock env.modAtom env.base env.base env.lenS env.lenT env.entry.length
        s.frame.point t.frame.point (arrGS[off]'(hsize.symm ▸ hoff)) (arrGT[off]'hoff) := by
      let dummyProc : Process Unit := { pid := ⟨0, 0, 0, 0⟩, reds := 0, heap := #[], mailbox := {}, world := () }
      let mkPad (arr : Array Block) (base : Nat) : Program := {
        blocks := fun _ => Array.replicate base (.control (.ret (.param 0))) ++ arr
        atomTable := [], funs := fun _ _ => none, exports := fun _ _ _ => .undefined
      }
      have hpadProg : ∀ (arr : Array Block) (base m o : Nat) (ho : o < arr.size),
          ((mkPad arr base).blocks m)[base + o]? = some (arr[o]'ho) := by
        intro arr base m o ho
        have hszP : (Array.replicate base (Block.control (.ret (.param 0)))).size = base := by simp
        have hltP : base + o < (Array.replicate base (Block.control (.ret (.param 0))) ++ arr).size := by
          rw [Array.size_append, hszP]; omega
        change (Array.replicate base (Block.control (.ret (.param 0))) ++ arr)[base + o]? = some (arr[o]'ho)
        rw [Array.getElem?_eq_getElem hltP, Array.getElem_append_right (by omega)]; congr 1; simp [hszP]
      let stS : State Unit := State.initial ⟨g.mod_atom.val, baseS + off⟩ dummyProc []
      let stT : State Unit := State.initial ⟨g.mod_atom.val, baseT + off⟩ dummyProc []
      have hpcSOff : stS.frame.point.pc = CoreToFullSsa.blockPc g baseS b + row := by
        change baseS + off = CoreToFullSsa.blockPc g baseS b + row; rw [Bsm.blockPc_eq_add_zero g baseS b]; omega
      have hpcTOff : stT.frame.point.pc = CoreToFullSsa.blockPc g baseT b + row := by
        change baseT + off = CoreToFullSsa.blockPc g baseT b + row; rw [Bsm.blockPc_eq_add_zero g baseT b]; omega
      by_cases hrowLt : row < blk.instrs.val.length
      · have hcS' := Bsm.codeAt_instr_of_function (program := mkPad arrGS baseS) (s := stS)
          hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hrowLt hpcSOff
        have hcT' := Bsm.codeAt_instr_of_function (program := mkPad arrGT baseT) (s := stT)
          hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hrowLt hpcTOff
        have hprojS : CoreToFullSsa.instr g baseS entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) p) =
            some (arrGS[off]'(hsize.symm ▸ hoff)) :=
          hcS'.symm.trans (by simpa only [CoreToFullSsa.codeAt, stS, State.initial, State.currentModule] using
            (hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)))
        have hprojT : CoreToFullSsa.instr g baseT entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) q) =
            some (arrGT[off]'hoff) :=
          hcT'.symm.trans (by simpa only [CoreToFullSsa.codeAt, stT, State.initial, State.currentModule] using
            (hpadProg arrGT baseT stT.currentModule off hoff))
        have hoffSucc : off + 1 < arrGS.size := by
          have := blockPc_row_lt_sizeI hfuncGS hblk (Nat.succ_le_of_lt hrowLt); omega
        have hnextPts : env.extLayout.points ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩
            ⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩ := by
          have h1 := Bsm.hoistExtRelocation_points_offset hbasePts hdisjG hoffSucc
          simpa only [UnboxIntsEnv.extLayout, hgMod, hmodEq, hpcS, hpcTEq, Nat.add_assoc] using h1
        exact Bsm.hoistRelocatedBlock_of_coreInstr (hmodS := hgMod.symm) (hmodT := hmodEq.symm.trans hgMod.symm)
          hbasePts hdisjG hnextPts hblkBoundsG hprojS hprojT env.info.literalEq hcalleeG env.info.exportIdEq
          (fun m idx feS hfeS => by
            rw [← env.info.funsTables.1] at hfeS
            obtain ⟨feT, hfeT, hsig, _⟩ := env.info.funsRelS m idx feS hfeS
            exact ⟨feT, by rw [← env.info.funsTables.2]; exact hfeT, hsig⟩)
      · have hrowEq : row = blk.instrs.val.length := Nat.le_antisymm hrowLe (Nat.not_lt.mp hrowLt)
        subst hrowEq
        have hcS' := Bsm.codeAt_term_of_function (program := mkPad arrGS baseS) (s := stS)
          hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hpcSOff
        have hcT' := Bsm.codeAt_term_of_function (program := mkPad arrGT baseT) (s := stT)
          hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hpcTOff
        have h1S := hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)
        have h1T := hpadProg arrGT baseT stT.currentModule off hoff
        simp only [CoreToFullSsa.codeAt, stS, State.initial] at hcS'
        simp only [CoreToFullSsa.codeAt, stT, State.initial] at hcT'
        rw [h1S] at hcS'; rw [h1T] at hcT'
        cases htS : CoreToFullSsa.term g baseS entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) p) with
        | none => simp [htS] at hcS'
        | some ftS =>
          cases htT : CoreToFullSsa.term g baseT entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) q) with
          | none => simp [htT] at hcT'
          | some ftT =>
            simp only [htS, Option.map_some, Option.some.injEq] at hcS'
            simp only [htT, Option.map_some, Option.some.injEq] at hcT'
            rw [hcS', hcT']
            refine Bsm.hoistRelocatedBlock_of_coreTerm (hmodS := hgMod.symm)
              (hmodT := hmodEq.symm.trans hgMod.symm) hbasePts hdisjG hblkBoundsG htS htT ?_
            intro callee args htm
            rw [htm] at htS htT; simp only [CoreToFullSsa.term] at htS htT
            cases hlcS : (CoreToFullSsa.programLink (funIndex := none) p).callee callee with
            | none => simp [hlcS] at htS
            | some p0 =>
              obtain ⟨fT, pcT0, hlcT, _, _, _, _, _, _⟩ := hcalleeG callee p0.1 p0.2 hlcS
              simp only [hlcS] at htS; simp only [hlcT] at htT
              rcases CoreToFullSsa.directCall_relocate_info
                  (Rel := Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length)
                  htS htT hcalleeG env.info.exportIdEq with
                ⟨sp, tp, reps, rfl, rfl, hrelC⟩ | ⟨cm, cn, rfl, rfl⟩
              · left; exact ⟨sp, tp, reps, by cases reps <;> rfl, by cases reps <;> rfl, hrelC⟩
              · right; exact ⟨cm, cn, rfl, rfl⟩
    have hmkExtCont : ∀ (s1 t1 : State World) (mode : CallMode),
        s1.frame = s.frame → t1.frame = t.frame →
        (mode ≠ .tail → env.extLayout.points ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩
          ⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩) →
        match mode with
        | .tail => True
        | .keep d => env.UnboxIntsContRel ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
        | .keepMany dsts => env.UnboxIntsContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩ := by
      intro s1 t1 mode hfS hfT hadv
      cases mode with
      | tail => trivial
      | keep d =>
        refine UnboxIntsEnv.UnboxIntsContRel.external ⟨⟨
          by simpa [State.advance, State.atPc, hfS, hfT] using hadv (by intro h; cases h),
          fun r r' hr => by cases Option.some.inj hr; simp [State.advance, State.atPc, hfS, hfT, hregsEq],
          by simp [State.advance, State.atPc, hfS, hhsS], by simp [State.advance, State.atPc, hfT, hhsT],
          by simp [State.advance, State.atPc, hfS, hcS], by simp [State.advance, State.atPc, hfT, hcT]⟩,
          List.Forall₂.cons rfl .nil, ⟨rfl, rfl⟩⟩
      | keepMany dsts =>
        refine UnboxIntsEnv.UnboxIntsContRel.external ⟨⟨
          by simpa [State.advance, State.atPc, hfS, hfT] using hadv (by intro h; cases h),
          fun r r' hr => by cases Option.some.inj hr; simp [State.advance, State.atPc, hfS, hfT, hregsEq],
          by simp [State.advance, State.atPc, hfS, hhsS], by simp [State.advance, State.atPc, hfT, hhsT],
          by simp [State.advance, State.atPc, hfS, hcS], by simp [State.advance, State.atPc, hfT, hcT]⟩,
          List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl⟩⟩
    generalize hblkSEq : (arrGS[off]'(hsize.symm ▸ hoff)) = blkS at hrelBlk hcodeS
    generalize hblkTEq : (arrGT[off]'hoff) = blkT at hrelBlk hcodeT
    cases hrelBlk with
    | @prim pbS pbT hop hargs hreps _ hadv hfail =>
      have hstepS : FullSsa.step runtime source s = execPrim runtime s pbS := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = execPrim runtime t pbT := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      cases hreadT : pbT.args.mapM (Operand.read t.frame.regs) with
      | none => apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT]
      | some vals =>
        have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := by rw [hargs, hregsEq]; exact hreadT
        have hevalEq : pbS.op.eval runtime s.currentModule s.process vals =
            pbT.op.eval runtime t.currentModule t.process vals := by
          change pbS.op.eval runtime s.frame.point.modAtom s.process vals =
            pbT.op.eval runtime t.frame.point.modAtom t.process vals
          rw [hop, hmodEq, hrel.proc]
        cases hevalT : pbT.op.eval runtime t.currentModule t.process vals with
        | malformed => apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT]
        | values results proc' tr =>
          have hevalS := hevalEq.trans hevalT
          cases hwrT : bindResults t.frame.regs pbT.replacements results with
          | none => apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT, hwrT]
          | some rT' =>
            have hwrS : bindResults s.frame.regs pbS.replacements results = some rT' := by
              rw [hregsEq, hreps]; exact hwrT
            simp only [execPrim, hreadS, hevalS, hwrS] at hstepS
            simp only [execPrim, hreadT, hevalT, hwrT] at hstepT
            refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
            exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv) rfl hhsS hhsT hcS hcT
        | failed exc proc' tr =>
          have hevalS := hevalEq.trans hevalT
          simp only [execPrim, hreadS, hevalS] at hstepS; simp only [execPrim, hreadT, hevalT] at hstepT
          cases hfS : pbS.failBlock <;> cases hfT : pbT.failBlock <;> simp only [hfS, hfT] at hfail hstepS hstepT
          · have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
            rw [raise_eq_done (s := { s with process := proc' }) hhsS hsS] at hstepS
            rw [raise_eq_done (s := { t with process := proc' }) hhsT hsT] at hstepT
            simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
          · rename_i fS fT
            have hbackIff : fS ≤ s.frame.point.pc ↔ fT ≤ t.frame.point.pc := ext_pc_leI env hfail hpts rfl
            by_cases hle : fS ≤ s.frame.point.pc
            · simp only [jump, State.atPc, State.charge, hle, hbackIff.mp hle, ↓reduceIte, TracedStep.prepend] at hstepS hstepT
              exact intStep_one runtime env hstepS hstepT rfl
                ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.atPc] using hfail) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
            · simp only [jump, State.atPc, hle, mt hbackIff.mpr hle, ↓reduceIte, TracedStep.prepend] at hstepS hstepT
              exact intStep_one runtime env hstepS hstepT rfl
                ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.atPc] using hfail) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
    | checkReductions cost hadv =>
      have hstepS : FullSsa.step runtime source s = let (tr, next) := s.charge runtime cost; .next tr next.advance := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = let (tr, next) := t.charge runtime cost; .next tr next.advance := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      simp only [State.charge, hrel.proc] at hstepS hstepT
      exact intStep_one runtime env hstepS hstepT rfl
        ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.atPc] using hadv) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
    | unreachable =>
      have hstepS : FullSsa.step runtime source s = match (Operand.param 0).read s.frame.regs with | some v => returnValues s [v] | none => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = match (Operand.param 0).read t.frame.regs with | some v => returnValues t [v] | none => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hvR : (Operand.param 0).read t.frame.regs with
      | none => apply intStep_stuck runtime env; rw [hstepT, hvR]
      | some v =>
        rw [hvR] at hstepS hstepT
        exact unboxInts_return_step runtime env hrel.sReach hrel.stack hrel.proc (vals := [v]) (tr := [])
          (by cases h : returnValues s [v] <;> simp [hstepS, h, TracedStep.prepend])
          (by cases h : returnValues t [v] <;> simp [hstepT, h, TracedStep.prepend])
    | retMany ops _ =>
      have hstepS : FullSsa.step runtime source s = match ops.mapM (Operand.read s.frame.regs) with | some vs => returnValues s vs | none => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = match ops.mapM (Operand.read t.frame.regs) with | some vs => returnValues t vs | none => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hvR : ops.mapM (Operand.read t.frame.regs) with
      | none => apply intStep_stuck runtime env; rw [hstepT, hvR]
      | some vs =>
        rw [hvR] at hstepS hstepT
        exact unboxInts_return_step runtime env hrel.sReach hrel.stack hrel.proc (vals := vs) (tr := [])
          (by cases h : returnValues s vs <;> simp [hstepS, h, TracedStep.prepend])
          (by cases h : returnValues t vs <;> simp [hstepT, h, TracedStep.prepend])
    | condBr cond sy sn ty tn _ hargsY hargsN _ _ hptsY hptsN =>
      have hstepS : FullSsa.step runtime source s = match cond.read s.frame.regs with
          | some (.bool b) =>
            let e := if b then sy else sn
            match readArguments s.frame.regs e.arguments with | none => .stuck | some bs => jump runtime (s.withRegs (writeArguments s.frame.regs bs)) e.target
          | _ => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; dsimp only [exec, execTerm, execEdge, readArguments, writeArguments]; cases cond.read s.frame.regs with | none => rfl | some v => cases v <;> rfl
      have hstepT : FullSsa.step runtime target t = match cond.read t.frame.regs with
          | some (.bool b) =>
            let e := if b then ty else tn
            match readArguments t.frame.regs e.arguments with | none => .stuck | some bs => jump runtime (t.withRegs (writeArguments t.frame.regs bs)) e.target
          | _ => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; dsimp only [exec, execTerm, execEdge, readArguments, writeArguments]; cases cond.read t.frame.regs with | none => rfl | some v => cases v <;> rfl
      cases hcondR : cond.read t.frame.regs with
      | none => apply intStep_stuck runtime env; rw [hstepT, hcondR]
      | some cv =>
        cases cv with
        | bool choose =>
          cases choose with
          | true =>
            cases hreadY : readArguments t.frame.regs ty.arguments with
            | none => apply intStep_stuck runtime env; simp only [hstepT, hcondR, ↓reduceIte, hreadY]
            | some ys =>
              have hbackIff : sy.target ≤ s.frame.point.pc ↔ ty.target ≤ t.frame.point.pc := ext_pc_leI env hptsY hpts rfl
              simp only [hregsEq, hcondR, ↓reduceIte, hargsY, hreadY] at hstepS; simp only [hcondR, ↓reduceIte, hreadY] at hstepT
              by_cases hle : sy.target ≤ s.frame.point.pc
              · simp only [jump, State.withRegs, State.atPc, State.charge, hrel.proc, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
                exact intStep_one runtime env hstepS hstepT rfl ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout] using hptsY) (by simp) hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
              · simp only [jump, State.withRegs, State.atPc, hrel.proc, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
                exact intStep_one runtime env hstepS hstepT rfl ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout] using hptsY) (by simp) hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
          | false =>
            cases hreadN : readArguments t.frame.regs tn.arguments with
            | none => apply intStep_stuck runtime env; simp only [hstepT, hcondR, Bool.false_eq_true, ↓reduceIte, hreadN]
            | some ns =>
              have hbackIff : sn.target ≤ s.frame.point.pc ↔ tn.target ≤ t.frame.point.pc := ext_pc_leI env hptsN hpts rfl
              simp only [hregsEq, hcondR, Bool.false_eq_true, ↓reduceIte, hargsN, hreadN] at hstepS; simp only [hcondR, Bool.false_eq_true, ↓reduceIte, hreadN] at hstepT
              by_cases hle : sn.target ≤ s.frame.point.pc
              · simp only [jump, State.withRegs, State.atPc, State.charge, hrel.proc, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
                exact intStep_one runtime env hstepS hstepT rfl ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout] using hptsN) (by simp) hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
              · simp only [jump, State.withRegs, State.atPc, hrel.proc, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
                exact intStep_one runtime env hstepS hstepT rfl ⟨mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout] using hptsN) (by simp) hhsS hhsT hcS hcT, hrel.stack, rfl, hrel.sReach.next hstepS⟩
        | _ => apply intStep_stuck runtime env; rw [hstepT, hcondR]
    | localCall sp tp reps args mode _ hadv htgtC =>
      cases reps with
      | none =>
        have hstepS : FullSsa.step runtime source s = match args.mapM (Operand.read s.frame.regs) with | some vals => callLocal runtime s sp vals mode | none => .stuck := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
        have hstepT : FullSsa.step runtime target t = match args.mapM (Operand.read t.frame.regs) with | some vals => callLocal runtime t tp vals mode | none => .stuck := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
        cases hreadT : args.mapM (Operand.read t.frame.regs) with
        | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
        | some vals =>
          have hlenV := list_mapM_length_u hreadT
          rw [hregsEq, hreadT] at hstepS; rw [hreadT] at hstepT
          simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, TracedStep.prepend] at hstepS hstepT
          rw [← hmodEq] at hstepT
          cases mode with
          | tail => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, hrel.stack, rfl, hrel.sReach.next hstepS⟩
          | keep d => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, .cons (hmkExtCont _ _ (.keep d) rfl rfl hadv) hrel.stack, rfl, hrel.sReach.next hstepS⟩
          | keepMany ds => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, .cons (hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) hrel.stack, rfl, hrel.sReach.next hstepS⟩
      | some rs =>
        have hstepS : FullSsa.step runtime source s = match args.mapM (Operand.read s.frame.regs) with | some vals => if CallRep.acceptsAll rs vals then callLocal runtime s sp vals mode else .stuck | none => .stuck := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
        have hstepT : FullSsa.step runtime target t = match args.mapM (Operand.read t.frame.regs) with | some vals => if CallRep.acceptsAll rs vals then callLocal runtime t tp vals mode else .stuck | none => .stuck := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
        cases hreadT : args.mapM (Operand.read t.frame.regs) with
        | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
        | some vals =>
          by_cases hacc : CallRep.acceptsAll rs vals
          · have hlenV := list_mapM_length_u hreadT
            simp only [hregsEq, hreadT, hacc, ↓reduceIte] at hstepS; simp only [hreadT, hacc, ↓reduceIte] at hstepT
            simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, TracedStep.prepend] at hstepS hstepT
            rw [← hmodEq] at hstepT
            cases mode with
            | tail => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, hrel.stack, rfl, hrel.sReach.next hstepS⟩
            | keep d => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, .cons (hmkExtCont _ _ (.keep d) rfl rfl hadv) hrel.stack, rfl, hrel.sReach.next hstepS⟩
            | keepMany ds => exact intStep_one runtime env hstepS hstepT rfl ⟨unboxInts_callee_frame env (sp := ⟨s.frame.point.modAtom, sp⟩) (tp := ⟨s.frame.point.modAtom, tp⟩) (hlenV ▸ htgtC) rfl, .cons (hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) hrel.stack, rfl, hrel.sReach.next hstepS⟩
          · apply intStep_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
    | importCall cm cn args mode _ hadv =>
      have hstepS : FullSsa.step runtime source s = match args.mapM (Operand.read s.frame.regs) with | some vals => callExt runtime source.exports source.funs s cm cn vals mode | none => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = match args.mapM (Operand.read t.frame.regs) with | some vals => callExt runtime target.exports target.funs t cm cn vals mode | none => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      cases hreadT : args.mapM (Operand.read t.frame.regs) with
      | none => apply intStep_stuck runtime env; rw [hstepT, hreadT]
      | some vals =>
        rw [hregsEq, hreadT] at hstepS; rw [hreadT] at hstepT; simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
        refine unboxInts_invokeExport_step runtime env hrel.sReach
          (s1 := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
          (t1 := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } })
          hrel.frame hrel.stack rfl hmodEq hstepS hstepT
          (by cases mode with | tail => trivial | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
        intro val; cases mode with
        | tail => trivial
        | keep d => exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
        | keepMany ds => cases ds with | nil => trivial | cons d0 drest => cases drest with | cons _ _ => trivial | nil =>
          exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
    | closureCall fnOp args mode _ _ hadv =>
      have hstepS : FullSsa.step runtime source s = match fnOp.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with | some fv, some vals => callFun runtime source.exports source.funs s fv vals mode | _, _ => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = match fnOp.read t.frame.regs, args.mapM (Operand.read t.frame.regs) with | some fv, some vals => callFun runtime target.exports target.funs t fv vals mode | _, _ => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hfR : fnOp.read t.frame.regs with
      | none => apply intStep_stuck runtime env; rw [hstepT, hfR]
      | some fv =>
        cases haR : args.mapM (Operand.read t.frame.regs) with
        | none => apply intStep_stuck runtime env; rw [hstepT, hfR, haR]
        | some vals =>
          rw [hfR, haR] at hstepS hstepT; simp only [callFun, State.charge, hrel.proc] at hstepS hstepT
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
                simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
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
                      have haEq : vals.length = arity := Classical.not_not.mp har; rw [List.length_append, haEq, hsigOk]
                    have hfnFrame : env.UnboxIntsFrameRel
                        ⟨⟨m, se.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩
                        ⟨⟨m, te.pc⟩, fun i => (vals ++ captures)[i]?, [], none⟩ := by
                      rcases hrelPc with ⟨rfl, hpcSe, hpcTe, _, hsum⟩ | ⟨hdisj, hpcTe⟩
                      · rw [hpcSe, hpcTe]; exact unboxInts_entry_fi_frame env (le_of_eq (hlenApp.trans (hsum.trans hentryLenEq)))
                      · have hpts := Bsm.hoistExtRelocation_points_reloc
                          (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
                          (lenBefore := env.lenS) (lenAfter := env.lenT) m se.pc hdisj
                        exact unboxInts_entry_ext_frame env (by simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc, ← hpcTe] using hpts)
                    have hc := hmkExtCont _ _ mode rfl rfl hadv
                    refine intStep_one runtime env hstepS hstepT rfl ⟨hfnFrame, ?_, rfl, hrel.sReach.next hstepS⟩
                    cases mode with | tail => exact hrel.stack | keep _ => exact .cons hc hrel.stack | keepMany _ => exact .cons hc hrel.stack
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
                  hrel.frame hrel.stack rfl hmodEq hstepS hstepT
                  (by cases mode with | tail => trivial | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
                intro val; cases mode with
                | tail => trivial
                | keep d => exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
                | keepMany ds => cases ds with | nil => trivial | cons d0 drest => cases drest with | cons _ _ => trivial | nil =>
                  exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
              · simp only [har, ↓reduceIte] at hstepS hstepT
                have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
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
            simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
    | applyCall modOp funOp args mode _ _ _ hadv =>
      have hstepS : FullSsa.step runtime source s = match modOp.read s.frame.regs, funOp.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with | some mv, some fv, some vals => apply runtime source.exports source.funs s mv fv vals mode | _, _, _ => .stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _; rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t = match modOp.read t.frame.regs, funOp.read t.frame.regs, args.mapM (Operand.read t.frame.regs) with | some mv, some fv, some vals => apply runtime target.exports target.funs t mv fv vals mode | _, _, _ => .stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _; rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hmR : modOp.read t.frame.regs with
      | none => apply intStep_stuck runtime env; rw [hstepT, hmR]
      | some mv =>
        cases hfR : funOp.read t.frame.regs with
        | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR]
        | some fv =>
          cases haR : args.mapM (Operand.read t.frame.regs) with
          | none => apply intStep_stuck runtime env; rw [hstepT, hmR, hfR, haR]
          | some vals =>
            rw [hmR, hfR, haR] at hstepS hstepT; simp only [apply, State.charge, hrel.proc] at hstepS hstepT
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
                  hrel.frame hrel.stack rfl hmodEq hstepS hstepT
                  (by cases mode with | tail => trivial | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
                intro val; cases mode with
                | tail => trivial
                | keep d => exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
                | keepMany ds => cases ds with | nil => trivial | cons d0 drest => cases drest with | cons _ _ => trivial | nil =>
                  exact mkExtFrameI env (by simpa [UnboxIntsEnv.extLayout, State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h)) (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
              | _ =>
                have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
                rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl
            | _ =>
              have ⟨hsS, hsT⟩ := unboxIntsStack_handlers env hrel.stack
              rw [raise_eq_done (s := { s with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
              rw [raise_eq_done (s := { t with process := { s.process with reds := (charge runtime.sliceReds s.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
              simp only [TracedStep.prepend] at hstepS hstepT; exact intStep_done runtime env hstepS hstepT rfl

/-! ### 5. Whole-Program Assembly: `unboxInts_core_fullTraceRefines` & `unboxInts_stageBoundary` -/

theorem unboxInts_step_site (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (hRange : env.factsInd = none →
      IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  cases hfr : hrel.frame with
  | external hfa =>
    exact unboxInts_site_external runtime env hrel hfa.location (funext fun r => hfa.regs r r rfl)
      hfa.sourceHandlers hfa.targetHandlers hfa.sourceCaught hfa.targetCaught
  | boxPrologue b j oldBlk midBlk newBlk hbm htr hmodS hmodT hold hmid hnew hjLt hpcS hpcT hp hhsS hhsT hcS hcT =>
    exact unboxInts_site_boxPrologue runtime env hrel (hbm := hbm) (htr := htr)
      hmodS hmodT hold hmid hnew hjLt hpcS hpcT hp hhsS hhsT hcS hcT
  | constShadow b pos oldBlk midBlk newBlk hbm htr dst raw c sRegs0 tRegs0 hmodS hmodT hold hmid hnew
      hins hch hdLt hknD hkD hrawD hpcS hpcT hr0 hrS hrT hhsS hhsT hcS hcT =>
    exact unboxInts_site_constShadow runtime env hrel (hbm := hbm) (htr := htr)
      hmodS hmodT hold hmid hnew hins hch hdLt hknD hkD hrawD hpcS hpcT hr0 hrS hrT hhsS hhsT hcS hcT
  | arithBox b pos oldBlk midBlk newBlk hbm htr op dst l r raw a bVal af tRegs0 hmodS hmodT hold hmid hnew
      hins hchEx hdLt hknD hkD hrawD hloA hhiA hloB hhiB hreadL hreadR hpcS hpcT hr0 hrT hhsS hhsT hcS hcT =>
    exact unboxInts_site_arithBox runtime env hrel (hbm := hbm) (htr := htr) (af := af)
      hmodS hmodT hold hmid hnew hins hchEx hdLt hknD hkD hrawD hloA hhiA hloB hhiB hreadL hreadR hpcS hpcT hr0 hrT hhsS hhsT hcS hcT
  | aligned b pos oldBlk midBlk newBlk hbm htr hmodS hmodT hold hmid hnew hpos hpcS hpcT hregs hhsS hhsT hcS hcT =>
    by_cases hlt : pos < oldBlk.instrs.val.length
    · exact unboxInts_site_aligned_instr runtime env hRange hrel (hbm := hbm) (htr := htr)
        hmodS hmodT hold hmid hnew hlt hpcS hpcT hregs hhsS hhsT hcS hcT
    · have hposEq : pos = oldBlk.instrs.val.length := Nat.le_antisymm hpos (Nat.not_lt.mp hlt)
      subst hposEq
      exact unboxInts_site_aligned_term runtime env hrel (hbm := hbm) (htr := htr)
        hmodS hmodT hold hmid hnew hpcS hpcT hregs hhsS hhsT hcS hcT

private theorem unboxInts_initial_rel (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (call : ExportedCall) (process : Process World) {s₀ t₀ : Point}
    (hvalid : call.ValidFor source)
    (hs₀ : call.entry source = some s₀) (ht₀ : call.entry target = some t₀) :
    env.UnboxIntsRel runtime (State.initial s₀ process call.args) (State.initial t₀ process call.args) := by
  have hsReach : ProgramReachable runtime source (State.initial s₀ process call.args) :=
    ProgramReachable.entry call process s₀ hvalid hs₀
  have hsExp : source.exports call.modAtom call.funAtom call.args.length = .function s₀.pc ∧ s₀.modAtom = call.modAtom := by
    unfold ExportedCall.entry at hs₀; split at hs₀
    · cases he : source.exports call.modAtom call.funAtom call.args.length with
      | function pc => rw [he] at hs₀; cases Option.some.inj hs₀; exact ⟨rfl, rfl⟩
      | _ => rw [he] at hs₀; cases hs₀
    · cases hs₀
  have htExp : target.exports call.modAtom call.funAtom call.args.length = .function t₀.pc ∧ t₀.modAtom = call.modAtom := by
    unfold ExportedCall.entry at ht₀; split at ht₀
    · cases he : target.exports call.modAtom call.funAtom call.args.length with
      | function pc => rw [he] at ht₀; cases Option.some.inj ht₀; exact ⟨rfl, rfl⟩
      | _ => rw [he] at ht₀; cases ht₀
    · cases ht₀
  rcases s₀ with ⟨sM, sPc⟩; rcases t₀ with ⟨tM, tPc⟩
  simp only at hsExp htExp
  rcases hsExp with ⟨hsE, rfl⟩; rcases htExp with ⟨htE, rfl⟩
  refine ⟨?_, .nil, rfl, hsReach⟩
  cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
  | none =>
    obtain ⟨hS, hT⟩ := env.info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
    have hpcEq : sPc = tPc := Export.function.inj (hsE.symm.trans (hS.trans (hT.symm.trans htE)))
    subst hpcEq
    have hneMod : call.modAtom ≠ env.modAtom := fun hm =>
      hpwf.externalNoMod edit.analysis.original edit.analysis.originalAt call.funAtom call.args.length sPc
        (by dsimp only [UnboxIntsEnv.modAtom] at hm; rw [← hm]; exact hS.symm.trans hsE)
    exact unboxInts_entry_ext_frame env ⟨rfl, Or.inl ⟨hneMod, rfl⟩⟩
  | some id =>
    obtain ⟨_, _, hfnS, _⟩ := env.info.exportsInternal call.modAtom call.funAtom call.args.length id heid
    obtain ⟨pcT', htE', hrelPc⟩ := hfnS sPc hsE
    cases Export.function.inj (htE'.symm.trans htE)
    rcases hrelPc with ⟨hmodC, rfl, rfl, hfiId⟩ | ⟨hdisj, rfl⟩
    · have harity := hpwf.exportArityFi call.modAtom call.funAtom call.args.length id heid hfiId
        edit.analysis.original edit.analysis.originalAt
      have hentryLen := hpwf.entryParamLenEq edit.analysis.original env.entryBlkS edit.analysis.originalAt
        (by simpa [List.head?_eq_getElem?] using env.entryS)
      simpa only [State.initial, hmodC] using unboxInts_entry_fi_frame env (le_of_eq (harity.trans hentryLen))
    · have hpts := Bsm.hoistExtRelocation_points_reloc
        (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
        (lenBefore := env.lenS) (lenAfter := env.lenT) call.modAtom sPc hdisj
      exact unboxInts_entry_ext_frame env (by simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc] using hpts)

/-- **Runtime-Fact End-to-End `FullTraceRefines` for `opt.unbox.unbox_ints`**:
Uses `UnboxIntsProgramCoreWf` + `IntArithOperandRangeSound` (e.g. from `FactRuntime` /
`FactStackRuntime`), requiring ZERO `IntFactsInductive` / `hbranchUnref` / `hi64*` premises. -/
theorem unboxInts_runtime_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external)
    (hRange : ∀ (edit : IntRewrite p q fi facts next count) (env : UnboxIntsEnv edit hpwf hsrc htgt),
      IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi)
    (call : ExportedCall) (process : Process World) {s₀ t₀ : Point}
    (hvalid : call.ValidFor source)
    (hs₀ : call.entry source = some s₀) (ht₀ : call.entry target = some t₀) :
    ExtractedStutteringBridge.FullTraceRefines runtime source target
      (State.initial s₀ process call.args) (State.initial t₀ process call.args) := by
  rcases integer_production run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · cases Option.some.inj (hsrc.symm.trans htgt)
    cases Option.some.inj (hs₀.symm.trans ht₀)
    exact ⟨fun _ hv => hv, InfiniteTraceRefines.refl _ _⟩
  · obtain ⟨env, hnone⟩ := UnboxIntsEnv.buildWith edit hpwf hsrc htgt none
    have hinit := unboxInts_initial_rel runtime env call process hvalid hs₀ ht₀
    have hlink : IntegerLink runtime source target
        (State.initial s₀ process call.args) (State.initial t₀ process call.args) edit := {
      external := external
      sourceProjection := hsrc
      targetProjection := htgt
      related := env.UnboxIntsRel runtime
      initial := hinit
      sites := fun s t _ hrel => .retained (unboxInts_step_site runtime env (fun _ => hRange edit env) hrel).matched
    }
    exact ⟨hlink.refines.1,
      infinite_refines_of_paired_stutter hinit (fun s t _ hrel {_ _} hstep =>
        (unboxInts_step_site runtime env (fun _ => hRange edit env) hrel).progress hstep)⟩

/-- **Zero-Callback End-to-End `FullTraceRefines` for `opt.unbox.unbox_ints`**:
Constructively proves both finite `Refines` and `InfiniteTraceRefinesAt` directly from
`opt.unbox.unbox_ints p fi facts = ok (count, q, next)`, `CoreToFullSsa.program`, and
purely static `UnboxIntsProgramWf p fi facts external`. -/
theorem unboxInts_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxIntsProgramWf p fi facts external)
    (call : ExportedCall) (process : Process World) {s₀ t₀ : Point}
    (hvalid : call.ValidFor source)
    (hs₀ : call.entry source = some s₀) (ht₀ : call.entry target = some t₀) :
    ExtractedStutteringBridge.FullTraceRefines runtime source target
      (State.initial s₀ process call.args) (State.initial t₀ process call.args) := by
  rcases integer_production run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · cases Option.some.inj (hsrc.symm.trans htgt)
    cases Option.some.inj (hs₀.symm.trans ht₀)
    exact ⟨fun _ hv => hv, InfiniteTraceRefines.refl _ _⟩
  · obtain ⟨factsInd⟩ := hpwf.factsInductive _ edit.analysis.originalAt
    obtain ⟨env, hsome⟩ := UnboxIntsEnv.buildWith edit hpwf.toUnboxIntsProgramCoreWf hsrc htgt (some factsInd)
    have hinit := unboxInts_initial_rel runtime env call process hvalid hs₀ ht₀
    have hRangeVac : env.factsInd = none →
        IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi :=
      fun h => by rw [hsome] at h; cases h
    have hlink : IntegerLink runtime source target
        (State.initial s₀ process call.args) (State.initial t₀ process call.args) edit := {
      external := external
      sourceProjection := hsrc
      targetProjection := htgt
      related := env.UnboxIntsRel runtime
      initial := hinit
      sites := fun s t _ hrel => .retained (unboxInts_step_site runtime env hRangeVac hrel).matched
    }
    exact ⟨hlink.refines.1,
      infinite_refines_of_paired_stutter hinit (fun s t _ hrel {_ _} hstep =>
        (unboxInts_step_site runtime env hRangeVac hrel).progress hstep)⟩

/-- **Zero-Callback `StageBoundary` for `opt.unbox.unbox_ints`**. -/
theorem unboxInts_stageBoundary
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external) :
    StageBoundary source target := by
  rcases integer_production run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · cases Option.some.inj (hsrc.symm.trans htgt)
    exact StageBoundary.refl source
  · obtain ⟨env, _⟩ := UnboxIntsEnv.buildWith edit hpwf hsrc htgt none
    have hatomsEq : target.atomTable = source.atomTable := by
      have h1 := (CoreToFullSsa.program_tables hsrc).1
      have h2 := (CoreToFullSsa.program_tables htgt).1
      have h3 : q.atom_table = p.atom_table := by rw [edit.install]
      rw [h1, h2, h3]
    refine ⟨?_, ?_, hatomsEq⟩
    · intro call
      unfold ExportedCall.entry
      cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        obtain ⟨hS, hT⟩ := env.info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
        rw [hS, hT]
      | some id =>
        obtain ⟨_, _, hfnS, hfnT⟩ := env.info.exportsInternal call.modAtom call.funAtom call.args.length id heid
        have hiff : (∃ pcS, source.exports call.modAtom call.funAtom call.args.length = .function pcS) ↔
            (∃ pcT, target.exports call.modAtom call.funAtom call.args.length = .function pcT) :=
          ⟨fun ⟨pcS, hs⟩ => let ⟨pcT, ht, _⟩ := hfnS pcS hs; ⟨pcT, ht⟩,
           fun ⟨pcT, ht⟩ => let ⟨pcS, hs⟩ := hfnT pcT ht; ⟨pcS, hs⟩⟩
        split
        · cases hs : source.exports call.modAtom call.funAtom call.args.length <;>
          cases ht : target.exports call.modAtom call.funAtom call.args.length
          all_goals try rfl
          · exfalso; obtain ⟨_, h'⟩ := hiff.mp ⟨_, hs⟩; rw [ht] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mp ⟨_, hs⟩; rw [ht] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mpr ⟨_, ht⟩; rw [hs] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mpr ⟨_, ht⟩; rw [hs] at h'; cases h'
        · rfl
    · funext m idx
      simp only [funSignatures]
      cases hft : target.funs m idx with
      | none =>
        cases hfs : source.funs m idx with
        | none => rfl
        | some feS => obtain ⟨feT, hft', _, _⟩ := env.info.funsRelS m idx feS hfs; rw [hft] at hft'; cases hft'
      | some feT =>
        obtain ⟨feS, hfs, hsig, _⟩ := env.info.funsRelT m idx feT hft
        simp [hfs, hsig]

end Driver

end BeamcProofs.Opt.Extracted.UnboxScalar

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- **Runtime-Fact `UnboxInts` (`opt.unbox.unbox_ints`) Production Stage:**
Constructs a full `ProductionOptStage contract source target` directly from
`UnboxIntsProgramCoreWf` + `IntArithOperandRangeSound` (discharged by `FactRuntime` /
`FactStackRuntime`), with ZERO `IntFactsInductive` / `hbranchUnref` / `hi64*` premises. -/
theorem ProductionOptStage.ofUnboxIntsRuntime {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxScalar.UnboxIntsProgramCoreWf p fi facts external)
    (hRange : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      ∀ (edit : UnboxScalar.IntRewrite p q fi facts next count)
        (env : UnboxScalar.UnboxIntsEnv edit hpwf sourceLink targetLink),
        UnboxScalar.IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi) :
    ProductionOptStage contract source target :=
  .ofRefines (UnboxScalar.unboxInts_stageBoundary run sourceLink targetLink hpwf)
    (fun {World} runtime hc _ call process {t s} hvalid ht hs => by
      rcases UnboxScalar.integer_production run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
      · cases Option.some.inj (sourceLink.symm.trans targetLink)
        cases Option.some.inj (hs.symm.trans ht)
        exact ⟨fun _ hv => hv, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
      · obtain ⟨env, _⟩ := UnboxScalar.UnboxIntsEnv.buildWith edit hpwf sourceLink targetLink none
        have hlink : UnboxScalar.IntegerLink runtime source target
            (State.initial s process call.args) (State.initial t process call.args) edit := {
          external := external
          sourceProjection := sourceLink
          targetProjection := targetLink
          related := env.UnboxIntsRel runtime
          initial := UnboxScalar.unboxInts_initial_rel runtime env call process hvalid hs ht
          sites := fun s' t' _ hrel =>
            .retained (UnboxScalar.unboxInts_step_site runtime env (fun _ => hRange runtime hc edit env) hrel).matched
        }
        exact hlink.refines)
    (.ofCoreLowering targetLink fun {_} runtime hc _ call process {_ _} hvalid ht hs =>
      (UnboxScalar.unboxInts_runtime_fullTraceRefines runtime run sourceLink targetLink hpwf
        (hRange runtime hc) call process hvalid hs ht).infinite)

/-- **Zero-Callback Concrete `UnboxInts` (`opt.unbox.unbox_ints`) Production Stage:**
Constructs a full `ProductionOptStage contract source target` (finite `Refines` +
`InfiniteTraceRefinesAt` + `PreemptionCertificate` + `StageBoundary`) directly from
`opt.unbox.unbox_ints p fi facts = ok (count, q, next)`, `CoreToFullSsa.program`
lowerings of `p` and `q`, and purely static `UnboxScalar.UnboxIntsProgramWf p fi facts external`,
with ZERO manual `links`, `StageProgress`, `StageBoundary`, or `PairedStepProgress`
callbacks. -/
theorem ProductionOptStage.ofUnboxIntsConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxScalar.UnboxIntsProgramWf p fi facts external) :
    ProductionOptStage contract source target :=
  .ofRefines (UnboxScalar.unboxInts_stageBoundary run sourceLink targetLink hpwf.toUnboxIntsProgramCoreWf)
    (fun {World} runtime _ _ call process {t s} hvalid ht hs => by
      rcases UnboxScalar.integer_production run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
      · cases Option.some.inj (sourceLink.symm.trans targetLink)
        cases Option.some.inj (hs.symm.trans ht)
        exact ⟨fun _ hv => hv, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
      · obtain ⟨factsInd⟩ := hpwf.factsInductive _ edit.analysis.originalAt
        obtain ⟨env, hsome⟩ := UnboxScalar.UnboxIntsEnv.buildWith edit hpwf.toUnboxIntsProgramCoreWf sourceLink targetLink (some factsInd)
        have hRangeVac : env.factsInd = none →
            UnboxScalar.IntArithOperandRangeSound runtime source edit.analysis.original env.base env.entry facts fi :=
          fun h => by rw [hsome] at h; cases h
        have hlink : UnboxScalar.IntegerLink runtime source target
            (State.initial s process call.args) (State.initial t process call.args) edit := {
          external := external
          sourceProjection := sourceLink
          targetProjection := targetLink
          related := env.UnboxIntsRel runtime
          initial := UnboxScalar.unboxInts_initial_rel runtime env call process hvalid hs ht
          sites := fun s' t' _ hrel => .retained (UnboxScalar.unboxInts_step_site runtime env hRangeVac hrel).matched
        }
        exact hlink.refines)
    (.ofCoreLowering targetLink fun {_} runtime _ _ call process {_ _} hvalid ht hs =>
      (UnboxScalar.unboxInts_core_fullTraceRefines runtime run sourceLink targetLink hpwf call process hvalid hs ht).infinite)

/-- **Zero-Callback Concrete Full `opt.unbox.unbox` Production Stage:**
Composes `ProductionOptStage.ofUnboxIntsConcrete`, `ProductionOptStage.ofUnboxFloatsConcrete`,
and trailing `TrivialPhis.StaticSteps.stage` across the full `opt.unbox.unbox` entry point
(automatically discharging `NoComparison` from `CoreToFullSsa.program` projection). -/
theorem ProductionOptStage.ofUnboxConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwfInt : UnboxScalar.UnboxIntsProgramWf p fi facts external)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (hmid : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∃ mid floatedCode : FullSsa.Program,
        CoreToFullSsa.program (funIndex := none) stages.ints external = some mid ∧
        CoreToFullSsa.program (funIndex := none) stages.floated external = some floatedCode ∧
        UnboxScalar.NoConversion stages.ints fi stages.intFacts ∧
        UnboxScalar.NoSqrt stages.ints fi stages.intFacts ∧
        UnboxScalar.NoTrunc stages.ints fi stages.intFacts ∧
        Unbox.UnboxFloatsProgramWf stages.ints fi external ∧
        TrivialPhis.StaticSteps fi next stages.floated stages.floatedFn stages.finalFn) :
    ProductionOptStage contract source target := by
  obtain ⟨stages⟩ := UnboxScalar.production run
  obtain ⟨mid, floatedCode, hmidLink, hfloatedLink, hconv, hsqrt, htrunc, hpwfF, htriv⟩ := hmid stages
  obtain ⟨_, h1, hf1⟩ := UnboxScalar.float_conv_unchanged hconv stages.conversionRun
  obtain ⟨_, h2, hf2⟩ := UnboxScalar.sqrt_unchanged (by rw [h1, hf1]; exact hsqrt) stages.squareRootRun
  obtain ⟨_, h3, hf3⟩ := UnboxScalar.trunc_unchanged (by rw [h2, hf2, h1, hf1]; exact htrunc) stages.truncRun
  have htrLink : CoreToFullSsa.program (funIndex := none) stages.truncated external = some mid := by
    rw [h3, h2, h1]; exact hmidLink
  have hcmp := UnboxScalar.no_comparison_of_projection (fi := fi) (facts := stages.truncFacts) htrLink
  have h4 := (UnboxScalar.float_cmp_unchanged hcmp stages.comparisonRun).2.1
  have heq : stages.compared = stages.ints := h4.trans (h3.trans (h2.trans h1))
  have s1 : ProductionOptStage contract source mid :=
    .ofUnboxIntsConcrete stages.intRun sourceLink hmidLink hpwfInt
  have s2 : ProductionOptStage contract mid floatedCode :=
    .ofUnboxFloatsConcrete stages.floatRun (by rw [heq]; exact hmidLink) hfloatedLink (by rw [heq]; exact hpwfF)
  have s3 : ProductionOptStage contract floatedCode target :=
    htriv.stage stages.floatedAt hfloatedLink (stages.outEq ▸ targetLink) outside
  exact ⟨fun runtime hc =>
    ((ProductionPipeline.single s1 |>.append (ProductionPipeline.single s2)).sound runtime hc).trans
      (s3.sound runtime hc)⟩

end BeamcProofs.Opt.FullPassSound
