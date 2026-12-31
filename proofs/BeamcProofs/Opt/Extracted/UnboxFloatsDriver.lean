import BeamcProofs.Opt.Extracted.UnboxFloatsComplete
import BeamcProofs.Opt.Extracted.UnboxMasks
import BeamcProofs.Opt.Extracted.BsmProgramInstantiation
import BeamcProofs.Opt.Extracted.BsmProgramEvidence
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

/-! # Concrete Driver for `opt.unbox.unbox_floats`: Terminators, External Blocks & Zero-Callback Assembly

Completes the zero-callback concrete bridge for `opt.unbox.unbox_floats`:
1. Site Handler 4 (`unbox_site_aligned_term`): `.Jump`, `.Branch`, `.Return`, `.TailCallDirect`,
   `.TailCallBif`, `.TailCallFun`, `.TailCallApply`, `.Unreachable` inside `fi`.
2. Site Handler 5 (`unbox_site_external`): all blocks outside `fi` via `env.info.extBlockAt`,
   `Bsm.hoistRelocatedBlock_of_coreInstr`, and `Bsm.hoistRelocatedBlock_of_coreTerm`.
3. Whole-program assembly:
   - `unbox_ranked_linked`: `UnboxRankedLinked` for any `ExportedCall`.
   - `unboxFloats_core_fullTraceRefines`: `FullTraceRefines` directly from `unbox_floats`,
     `CoreToFullSsa.program`, and purely static `UnboxFloatsProgramWf`.
   - `unboxFloats_stageBoundary`: `StageBoundary source target` directly from `unbox_floats` + `hpwf`.
-/

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Dce (IncomingEdges ProductionDefinitions
  production_incoming_edges referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open FullPassSound.ExtractedPassFullTrace
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge (FullTraceRefines)
open BeamcProofs.Opt.Extracted.InstDceFull (readArguments writeArguments)

section Driver

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : Rewrite p q fi facts updated count}
  {hpwf : UnboxFloatsProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### 1. Terminator Rewrite Decoding (`Arms` / `Arm` / `Arguments`) -/

private theorem arms_zero_eq {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t1 : ssa.SsaTerm}
    (h : Arms masks shadow arms t0 0 t1) : t1 = t0 := by
  cases h; rfl

private theorem arms_one_inv {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t1 : ssa.SsaTerm}
    (h : Arms masks shadow arms t0 1 t1) :
    ∃ arm dst, arms.val[0]? = some (arm, dst) ∧ Arm masks shadow t0 arm dst t1 := by
  cases h with
  | advance h0 hat harm =>
    cases arms_zero_eq h0
    exact ⟨_, _, hat, harm⟩

private theorem arms_two_inv {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {t0 t2 : ssa.SsaTerm}
    (h : Arms masks shadow arms t0 2 t2) :
    ∃ arm0 dst0 t1 arm1 dst1,
      arms.val[0]? = some (arm0, dst0) ∧ Arm masks shadow t0 arm0 dst0 t1 ∧
      arms.val[1]? = some (arm1, dst1) ∧ Arm masks shadow t1 arm1 dst1 t2 := by
  cases h with
  | advance h1 hat1 harm1 =>
    obtain ⟨arm0, dst0, hat0, harm0⟩ := arms_one_inv h1
    exact ⟨arm0, dst0, _, _, _, hat0, harm0, hat1, harm1⟩

theorem term_arms_jump_val {dst : ssa.BlockId} {args : Specret.Values}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms (.Jump dst args) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_JUMP, dst)] := by
  unfold opt.ir.term_arms at h
  have hp := push_ok _ _ _ h
  simpa [alloc.vec.Vec.new, opt.ir.ARM_JUMP] using hp

theorem term_arms_branch_val {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : Specret.Values} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms (.Branch cond yes ys no ns) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_THEN, yes), (opt.ir.ARM_ELSE, no)] := by
  unfold opt.ir.term_arms at h
  obtain ⟨v1, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
  have hp1 := push_ok _ _ _ h1
  have hp2 := push_ok _ _ _ h2
  simp [alloc.vec.Vec.new] at hp1
  simpa [hp1, opt.ir.ARM_THEN, opt.ir.ARM_ELSE] using hp2

private theorem term_arms_empty_other {tm : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (h : opt.ir.term_arms tm (alloc.vec.Vec.new _) = ok arms)
    (hother : (∃ vs, tm = .Return vs) ∨ (∃ c args, tm = .TailCallDirect c args) ∨
      (∃ m f args, tm = .TailCallBif m f args) ∨ (∃ f args, tm = .TailCallFun f args) ∨
      (∃ m f args, tm = .TailCallApply m f args) ∨ tm = .Unreachable) :
    arms.val = [] := by
  rcases hother with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl
  all_goals
    unfold opt.ir.term_arms at h
    cases Result.ok_injective h
    rfl

private theorem terminatorRewrite_jump {masks : Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock} {dst : ssa.BlockId} {oldArgs : Specret.Values}
    (htr : TerminatorRewrite masks shadow midBlk newBlk)
    (hm : midBlk.term = .Jump dst oldArgs) :
    ∃ mask newArgs, masks.val[dst.val]? = some mask ∧
      Arguments mask.deref shadow.deref oldArgs.deref oldArgs.val.length newArgs.val ∧
      newBlk.term = .Jump dst newArgs := by
  have hlisted := htr.listed
  rw [hm] at hlisted
  have hval := term_arms_jump_val hlisted
  have hed := htr.edits
  rw [hm, hval] at hed
  obtain ⟨arm0, dst0, hat0, harm0⟩ := arms_one_inv hed
  rw [hval] at hat0; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat0
  rcases hat0 with ⟨rfl, rfl⟩
  generalize ht' : newBlk.term = t' at harm0
  cases harm0 with
  | noArgs hopen => simp [opt.ir.arm_args_mut] at hopen
  | withArgs hopen hmask hargs =>
    simp only [opt.ir.arm_args_mut, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen
    rcases hopen with ⟨h1, hput⟩
    cases Option.some.inj h1
    refine ⟨_, _, by simpa [BeamcProofs.Ssa.deref_val] using hmask, hargs, ?_⟩
    rw [← hput]

private theorem terminatorRewrite_branch {masks : Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {oldYs oldNs : Specret.Values}
    (htr : TerminatorRewrite masks shadow midBlk newBlk)
    (hm : midBlk.term = .Branch cond yes oldYs no oldNs) :
    ∃ mY mN newYs newNs,
      masks.val[yes.val]? = some mY ∧
      masks.val[no.val]? = some mN ∧
      Arguments mY.deref shadow.deref oldYs.deref oldYs.val.length newYs.val ∧
      Arguments mN.deref shadow.deref oldNs.deref oldNs.val.length newNs.val ∧
      newBlk.term = .Branch cond yes newYs no newNs := by
  have hlisted := htr.listed
  rw [hm] at hlisted
  have hval := term_arms_branch_val hlisted
  have hed := htr.edits
  rw [hm, hval] at hed
  obtain ⟨arm0, dst0, t1, arm1, dst1, hat0, harm0, hat1, harm1⟩ := arms_two_inv hed
  rw [hval] at hat0 hat1
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hat1
  rcases hat0 with ⟨rfl, rfl⟩; rcases hat1 with ⟨rfl, rfl⟩
  cases harm0 with
  | noArgs hopen => simp [opt.ir.arm_args_mut, opt.ir.ARM_THEN] at hopen
  | withArgs hopen0 hmaskY hargsY =>
    simp only [opt.ir.arm_args_mut, opt.ir.ARM_THEN, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen0
    rcases hopen0 with ⟨h1, hput0⟩
    cases Option.some.inj h1
    rw [← hput0] at harm1
    generalize ht' : newBlk.term = t' at harm1
    cases harm1 with
    | noArgs hopen => simp [opt.ir.arm_args_mut, opt.ir.ARM_ELSE] at hopen
    | withArgs hopen1 hmaskN hargsN =>
      have hneTE : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN; decide
      simp only [opt.ir.arm_args_mut, hneTE, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hopen1
      rcases hopen1 with ⟨h2, hput1⟩
      cases Option.some.inj h2
      refine ⟨_, _, _, _, by simpa [BeamcProofs.Ssa.deref_val] using hmaskY,
        by simpa [BeamcProofs.Ssa.deref_val] using hmaskN, hargsY, hargsN, ?_⟩
      rw [← hput1]

private theorem terminatorRewrite_other {masks : Masks} {shadow : Specret.Values}
    {midBlk newBlk : ssa.SsaBlock}
    (htr : TerminatorRewrite masks shadow midBlk newBlk)
    (hother : (∃ vs, midBlk.term = .Return vs) ∨ (∃ c args, midBlk.term = .TailCallDirect c args) ∨
      (∃ m f args, midBlk.term = .TailCallBif m f args) ∨ (∃ f args, midBlk.term = .TailCallFun f args) ∨
      (∃ m f args, midBlk.term = .TailCallApply m f args) ∨ midBlk.term = .Unreachable) :
    newBlk.term = midBlk.term := by
  have hval := term_arms_empty_other htr.listed hother
  have hed := htr.edits
  rw [hval] at hed
  exact arms_zero_eq hed

/-! ### 2. Masked Edge Argument Closure (`Known edit.certain arg`) & Edge Register Writing -/

private theorem noSwitch_of_func {f : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link}
    {arr : Array Block}
    (hfunc : CoreToFullSsa.function f base (fun _ => none) link = some arr) :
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
        intro α β fn xs
        induction xs with
        | nil => intro _ _ _ _ h; simp at h
        | cons x rest ih =>
          intro ys i a h hi
          simp only [List.mapM_cons, Bind.bind, Option.bind] at h
          cases hfx : fn x with
          | none => simp [hfx] at h
          | some fx =>
            cases hfr : rest.mapM fn with
            | none => simp [hfx, hfr] at h
            | some fr =>
              cases i with
              | zero => simp at hi; subst hi; exact ⟨fx, hfx⟩
              | succ i' => exact ih hfr hi
      obtain ⟨_, hblkSome⟩ := hmap hm (by rw [List.getElem?_eq_getElem hk, hbk])
      unfold CoreToFullSsa.block at hblkSome
      obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp hblkSome
      obtain ⟨_, htSome, _⟩ := Option.bind_eq_some_iff.mp h2
      cases htm : b.term with
      | Switch _ _ _ => rw [htm] at htSome; cases htSome
      | _ => trivial

/-- Every `true` entry in `edit.masks[b][k]` came from a `MaskWrite i` with `i < val_types.len`,
`contains cf i = ok true`, `kinds[i] = some .Param`, and `defs[i] = some (.Param pb pp)` at `(b, k)`. -/
private theorem mask_true_origin (_env : UnboxEnv edit hpwf hsrc htgt)
    {b k : Nat} {mask : alloc.vec.Vec Bool}
    (hmask : edit.masks.val[b]? = some mask)
    (hmt : mask.val[k]? = some true) :
    ∃ (i : Usize) (pb pp : U32),
      i < edit.original.val_types.len ∧
      edit.certain.contains i = ok true ∧
      edit.kinds.val[i.val]? = some .Param ∧
      edit.defs.val[i.val]? = some (.Param pb pp) ∧
      pb.val = b ∧ pp.val = k := by
  -- Step 1: `edit.blankMasks` has all `false` entries (from `edit.clearMasks`)
  have hblankFalse : ∀ (b0 k0 : Nat) (m0 : alloc.vec.Vec Bool), edit.blankMasks.val[b0]? = some m0 → m0.val[k0]? ≠ some true := by
    have hrun3 := edit.clearMasks
    unfold opt.unbox.unbox_floats_loop3 at hrun3
    refine loop_partial _
      (fun (st : Usize × Masks) => ∀ (b0 k0 : Nat) (m0 : alloc.vec.Vec Bool), st.2.val[b0]? = some m0 → m0.val[k0]? ≠ some true)
      (fun (out : Masks) => ∀ (b0 k0 : Nat) (m0 : alloc.vec.Vec Bool), out.val[b0]? = some m0 → m0.val[k0]? ≠ some true)
      ?_ _ (fun _ _ _ h => by simp [alloc.vec.Vec.with_capacity] at h) _ hrun3
    rintro ⟨curB, curM⟩ hinv
    constructor
    · intro out hstop
      simp only [opt.unbox.unbox_floats_loop3.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; exact hinv
    · rintro ⟨nextB, nextM⟩ hstep
      obtain ⟨_, m, _, hmRep, hpush⟩ := false_mask_row hstep
      intro b0 k0 m0 hm0
      rw [hpush] at hm0
      by_cases hlt : b0 < curM.val.length
      · rw [List.getElem?_append_left hlt] at hm0
        exact hinv b0 k0 m0 hm0
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hm0
        cases h0 : b0 - curM.val.length with
        | zero =>
          simp only [h0, List.getElem?_cons_zero, Option.some.injEq] at hm0
          subst hm0; rw [hmRep]
          intro ht
          have hmem := List.mem_of_getElem? ht
          simp [List.mem_replicate] at hmem
        | succ d => simp [h0] at hm0
  -- Step 2: `edit.selectMasks` (`unbox_floats_loop4`) only sets entries via `MaskWrite`
  let P (curM : Masks) : Prop :=
    ∀ b0 k0 m0, curM.val[b0]? = some m0 → m0.val[k0]? = some true →
      ∃ (i : Usize) (pb pp : U32),
        i < edit.original.val_types.len ∧
        edit.certain.contains i = ok true ∧
        edit.kinds.val[i.val]? = some .Param ∧
        edit.defs.val[i.val]? = some (.Param pb pp) ∧
        pb.val = b0 ∧ pp.val = k0
  have hrun4 := edit.selectMasks
  unfold opt.unbox.unbox_floats_loop4 at hrun4
  have hfinal : P edit.masks := by
    refine loop_partial _ (fun (_, curM) => P curM) P ?_ _
      (fun b0 k0 m0 hm0 ht => absurd ht (hblankFalse b0 k0 m0 hm0)) _ hrun4
    rintro ⟨curI, curM⟩ hinv
    constructor
    · intro out hstop
      simp only [opt.unbox.unbox_floats_loop4.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; exact hinv
    · rintro ⟨nextI, nextM⟩ hstep
      have hltI : curI < edit.original.val_types.len := by
        simp only [opt.unbox.unbox_floats_loop4.body] at hstep
        split at hstep
        · assumption
        · cases Result.ok_injective hstep
      rcases write_mask_row hstep with rfl | ⟨⟨mw⟩⟩
      · exact hinv
      · intro b0 k0 m0 hm0 ht
        rw [mw.rows] at hm0
        by_cases hbeq : b0 = mw.block.val
        · subst hbeq
          have hltB : mw.block.val < curM.val.length := (List.getElem?_eq_some_iff.mp mw.oldAt).1
          rw [List.getElem?_set_self hltB] at hm0
          cases Option.some.inj hm0
          rw [mw.bits] at ht
          by_cases hkeq : k0 = mw.position.val
          · subst hkeq
            exact ⟨curI, mw.block, mw.position, hltI, mw.selected, mw.classified, mw.definition, rfl, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hkeq)] at ht
            exact hinv mw.block.val k0 mw.old mw.oldAt ht
        · rw [List.getElem?_set_ne (Ne.symm hbeq)] at hm0
          exact hinv b0 k0 m0 hm0 ht
  exact hfinal b k mask hmask hmt

/-- For any normal arm `(arm, dst, oldArgs)` from block `b` in `edit.original`,
if `mask[k] = some true` and `oldArgs[k] = some arg`, then `Known edit.certain arg`. -/
private theorem known_of_masked_arm (env : UnboxEnv edit hpwf hsrc htgt)
    {b : Nat} {oldBlk : ssa.SsaBlock} {arm : U32} {dst : ssa.BlockId} {oldArgs : Specret.Values}
    {mask : alloc.vec.Vec Bool} {k : Nat} {arg : ssa.ValId}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (harm : (arm, dst, oldArgs) ∈ referenceArms oldBlk.term)
    (hmask : edit.masks.val[dst.val]? = some mask)
    (hmt : mask.val[k]? = some true)
    (harg : oldArgs.val[k]? = some arg) :
    Known edit.certain arg := by
  obtain ⟨i, pb, pp, hiLt, hcf, hkind, hdef, hpbEq, hppEq⟩ := mask_true_origin env hmask hmt
  have hdefsEq : env.cls.defs = edit.defs := Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
  have hprod := production_incoming_edges (Nat.le_of_lt (hpwf.blocksBound edit.original edit.originalAt))
    (noSwitch_of_func env.info.funcS) env.cls.incoming
  have hdstLt : dst.val < edit.original.blocks.val.length := by
    have hms := masks_spec edit hpwf env.hgBlocks
    have := (List.getElem?_eq_some_iff.mp hmask).1
    omega
  have hlenE : env.cls.edges.val.length = edit.original.blocks.val.length := hprod.1
  obtain ⟨group, hgroup⟩ : ∃ g, env.cls.edges.val[dst.val]? = some g :=
    ⟨env.cls.edges.val[dst.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hdefCls : env.cls.defs.val[i.val]? = some (.Param pb pp) := by rw [hdefsEq]; exact hdef
  have hgroupPb : env.cls.edges.val[pb.val]? = some group := by rw [hpbEq]; exact hgroup
  have hinc : Incoming edit.original edit.certain pp group :=
    env.cls.closed i hiLt hcf hkind pb pp group hdefCls hgroupPb
  -- Show `(bU, arm) ∈ group.val` via `hprod.2.2`
  have hbLt32 : b < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.mp hold).1
    have := hpwf.blocksBound edit.original edit.originalAt; omega
  let bU : U32 := ⟨BitVec.ofNat 32 b⟩
  have hbU : bU.val = b := by
    change (BitVec.ofNat 32 b).toNat = b
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hbLt32
  have hmemG : (bU, arm) ∈ group.val := by
    have hiff := hprod.2.2 dst.val (bU, arm)
    have hmemAt : (bU, arm) ∈ Dce.incomingAt env.cls.edges dst.val := by
      refine hiff.mpr ⟨hdstLt, by rw [hbU]; exact (List.getElem?_eq_some_iff.mp hold).1,
        oldBlk, dst, by rw [hbU]; exact hold, rfl, ?_⟩
      exact (lists_reference_arm (noSwitch_of_func env.info.funcS oldBlk (List.mem_of_getElem? hold))).mpr
        ⟨oldArgs, harm⟩
    simpa [Dce.incomingAt, hgroup] using hmemAt
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hmemG
  obtain ⟨val, hedge, hknown⟩ := hinc idx bU arm (by rw [List.getElem?_eq_getElem hidxLt, hidxEq])
  -- Show `opt.rewrite.edge_arg edit.original bU arm (UScalar.cast .Usize pp) = ok (some arg)`
  have hedgeArg : opt.rewrite.edge_arg edit.original bU arm (UScalar.cast .Usize pp) = ok (some arg) := by
    unfold opt.rewrite.edge_arg
    have hidxBlk : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        edit.original.blocks (UScalar.cast .Usize bU) = ok oldBlk := by
      rw [alloc.vec.Vec.index_slice_index]; unfold alloc.vec.Vec.index_usize
      simp [hbU, hold]
    simp only [lift, bind_ok, hidxBlk]
    have hopen : opt.ir.arm_args oldBlk.term arm = ok (some oldArgs) := by
      cases htm : oldBlk.term with
      | Jump d jargs =>
        rw [htm] at harm; simp only [referenceArms, List.mem_singleton, Prod.mk.injEq] at harm
        rcases harm with ⟨rfl, rfl, rfl⟩
        simp [opt.ir.arm_args]
      | Branch c y ys n ns =>
        rw [htm] at harm; simp only [referenceArms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at harm
        rcases harm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [opt.ir.arm_args, opt.ir.ARM_THEN]
        · have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN; decide
          simp [opt.ir.arm_args, hne]
      | _ => rw [htm] at harm; simp [referenceArms] at harm
    rw [hopen, bind_ok]
    dsimp only
    have hppLt : UScalar.cast .Usize pp < oldArgs.len := by
      have hkLt : k < oldArgs.val.length := (List.getElem?_eq_some_iff.mp harg).1
      change (UScalar.cast .Usize pp).val < oldArgs.val.length
      rw [cast_usize, hppEq]; exact hkLt
    rw [ite_eq_left hppLt]
    have hidxArg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
        oldArgs (UScalar.cast .Usize pp) = ok arg := by
      rw [alloc.vec.Vec.index_slice_index]; unfold alloc.vec.Vec.index_usize
      simp [hppEq, harg]
    rw [hidxArg, bind_ok]
  cases Option.some.inj (Result.ok_injective (hedge.symm.trans hedgeArg))
  exact hknown

/-- Reading & writing edge arguments across a `TerminatorRewrite` edge preserves `UnboxRegs`
(transitioning from `(b, oldBlk.instrs.val.length)` to `(dst, 0)` with `hbrDst.boxes.val`)
and satisfies `ValueAgreement`. -/
private theorem unboxRegs_edge_write (env : UnboxEnv edit hpwf hsrc htgt)
    {b : Nat} {oldBlk : ssa.SsaBlock}
    {dst : ssa.BlockId} {oldDst midDst newDst : ssa.SsaBlock}
    {hbrDst : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldDst midDst}
    {htrDst : TerminatorRewrite edit.masks edit.shadow midDst newDst}
    {mask : alloc.vec.Vec Bool} {oldArgs newArgs : Specret.Values}
    {rS rT : RegFile} {srcEdge tgtEdge : Edge} {right : List (Nat × FullVal)}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hedge : Bsm.TermJumpEdge oldBlk.term dst oldArgs.val)
    (hreach : env.dom.reach b oldBlk.instrs.val.length)
    (holdDst : edit.original.blocks.val[dst.val]? = some oldDst)
    (hnewDst : edit.remapped.val[dst.val]? = some newDst)
    (hmask : edit.masks.val[dst.val]? = some mask)
    (hargs : Arguments mask.deref edit.shadow.deref oldArgs.deref oldArgs.val.length newArgs.val)
    (hregs : UnboxRegs env b oldBlk.instrs.val.length [] none rS rT)
    (hargWf : ∀ (k : Nat) arg, oldArgs.val[k]? = some arg →
      arg.val < edit.original.val_types.val.length ∧ (mask.val[k]? = some true → Known edit.certain arg))
    (hsrcE : CoreToFullSsa.edge edit.original env.base env.entry dst oldArgs.val = some srcEdge)
    (htgtE : CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val = some tgtEdge)
    (hreadT : readArguments rT tgtEdge.arguments = some right) :
    ∃ left,
      readArguments rS srcEdge.arguments = some left ∧
      List.Forall₂ (fun l r => ValueAgreement l.2 r.2) left right ∧
      UnboxRegs env dst.val 0 hbrDst.boxes.val none (writeArguments rS left) (writeArguments rT right) := by
  -- Unpack `srcEdge` and `tgtEdge`
  have hsrcE' : srcEdge = ⟨CoreToFullSsa.blockPc edit.original env.base dst.val,
      (oldDst.params.val.zip oldArgs.val).map (fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a))⟩ ∧
      oldDst.params.val.length = oldArgs.val.length := by
    unfold CoreToFullSsa.edge at hsrcE
    simp only [holdDst, Bind.bind, Option.bind] at hsrcE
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
  -- Get `mask` characterization
  obtain ⟨mask', hmask', hmaskLen, hmaskIff⟩ := env.hmasksAt dst.val oldDst holdDst
  cases Option.some.inj (hmask'.symm.trans hmask)
  -- Helper: extract positional `Argument` from `Arguments`
  have hargAt : ∀ {m : Nat} {out : List ssa.ValId}
      (ha : Arguments mask.deref edit.shadow.deref oldArgs.deref m out)
      {k : Nat} {aS aT : ssa.ValId},
      oldArgs.val[k]? = some aS → out[k]? = some aT →
      Argument mask.deref edit.shadow.deref k aS aT := by
    intro m out ha
    induction ha with
    | initial => intro k _ _ _ h; simp at h
    | @append i ps old val hprev holdI hstep ih =>
      intro k aS aT hS hT
      have hlenP := hprev.length
      by_cases hlt : k < i
      · rw [List.getElem?_append_left (by omega)] at hT
        exact ih hS hT
      · have hkeq : k = i := by
          have := (List.getElem?_eq_some_iff.mp hT).1; simp [hlenP] at this; omega
        subst hkeq
        rw [List.getElem?_append_right (by omega), hlenP, Nat.sub_self, List.getElem?_cons_zero] at hT
        cases Option.some.inj hT
        have holdI' : oldArgs.val[k]? = some old := by simpa [BeamcProofs.Ssa.deref_val] using holdI
        cases Option.some.inj (holdI'.symm.trans hS)
        exact hstep
  -- Helper: extract `Parameter` + `boxes` membership from `hbrDst.parameters`
  have hparProps := parameters_props hbrDst.parameters
  have hparAt : ∀ {k : Nat} {pS pT : ssa.ValId},
      oldDst.params.val[k]? = some pS → midDst.params.val[k]? = some pT →
      (¬ IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧ pT = pS) ∨
      (IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧
        edit.shadow.val[pS.val]? = some pT ∧
        ∃ dsts args : Specret.Values, dsts.val = [pS] ∧ args.val = [pT] ∧
          ssa.SsaInstr.Prim dsts .FloatBox args none ∈ hbrDst.boxes.val) := by
    have hgo : ∀ {m : Nat} {ps : List ssa.ValId} {bs : List ssa.SsaInstr}
        (hp : Parameters edit.original.val_types.len edit.kinds edit.certain edit.shadow oldDst.params m ps bs)
        {k : Nat} {pS pT : ssa.ValId},
        oldDst.params.val[k]? = some pS → ps[k]? = some pT →
        (¬ IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧ pT = pS) ∨
        (IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧
          edit.shadow.val[pS.val]? = some pT ∧
          ∃ dsts args : Specret.Values, dsts.val = [pS] ∧ args.val = [pT] ∧
            ssa.SsaInstr.Prim dsts .FloatBox args none ∈ bs) := by
      intro m ps bs hp
      induction hp with
      | initial => intro k _ _ _ h; simp at h
      | @append i ps0 bs0 src raw em hprev hsrcI hpar ih =>
        intro k pS pT hS hT
        have hlen0 : ps0.length = i := (parameters_props hprev).1
        by_cases hlt : k < i
        · rw [List.getElem?_append_left (by omega)] at hT
          rcases ih hS hT with h1 | ⟨hphi, hsh, ds, args, hds, hargs', hmem⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hphi, hsh, ds, args, hds, hargs', List.mem_append_left _ hmem⟩
        · have hkeq : k = i := by
            have := (List.getElem?_eq_some_iff.mp hT).1; simp [hlen0] at this; omega
          subst hkeq
          rw [List.getElem?_append_right (by omega), hlen0, Nat.sub_self, List.getElem?_cons_zero] at hT
          cases Option.some.inj hT
          cases Option.some.inj (hsrcI.symm.trans hS)
          cases hpar with
          | keep hnot => exact Or.inl ⟨hnot, rfl⟩
          | @replace raw' dsts args hphi hsh hds has =>
            exact Or.inr ⟨hphi, hsh, dsts, args, hds, has, List.mem_append_right _ (by simp)⟩
    exact fun {_ _ _} hS hT => hgo hbrDst.parameters hS hT
  -- Build `left` by induction on `k` (or directly via `readArguments` on zipped lists)
  have hlenPar : midDst.params.val.length = oldDst.params.val.length := hparProps.1
  have hlenZip : (oldDst.params.val.zip oldArgs.val).length = oldArgs.val.length := by simp [hlenS]
  have hlenZipT : (newDst.params.val.zip newArgs.val).length = oldArgs.val.length := by
    simp [hparamsEq, hlenPar, hlenS, hargs.length]
  -- Pointwise correspondence between `k`-th source arg and `k`-th target arg!
  have hreadStep : ∀ (k : Nat) (pS aS pT aT : ssa.ValId),
      oldDst.params.val[k]? = some pS → oldArgs.val[k]? = some aS →
      newDst.params.val[k]? = some pT → newArgs.val[k]? = some aT →
      ∀ vT, (CoreToFullSsa.operand env.entry aT).read rT = some vT →
      ∃ vS, (CoreToFullSsa.operand env.entry aS).read rS = some vS ∧
        ValueAgreement vS vT ∧
        ((¬ IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧ pT = pS ∧ vS = vT) ∨
         (IsPhi edit.original.val_types.len edit.kinds edit.certain pS ∧
          edit.shadow.val[pS.val]? = some pT ∧
          ∃ bits : UInt64, vS = .floatBits bits ∧ vT = .f64 bits)) := by
    intro k pS aS pT aT hpS haS hpT haT vT hvT
    have hargStep := hargAt hargs haS haT
    have ⟨haSLt, haSKnown⟩ := hargWf k aS haS
    cases hargStep with
    | keep hnotMask =>
      -- `mask[k] ≠ some true`, so `¬ IsPhi pS`!
      have hnotPhi : ¬ IsPhi edit.original.val_types.len edit.kinds edit.certain pS := by
        intro hphi
        exact hnotMask (by simpa [BeamcProofs.Ssa.deref_val] using (hmaskIff k).mpr ⟨pS, hpS, hphi⟩)
      have hpTEq : pT = pS := by
        rcases hparAt hpS (hparamsEq ▸ hpT) with ⟨_, h⟩ | ⟨hphi, _⟩
        · exact h
        · exact absurd hphi hnotPhi
      have hreadS : (CoreToFullSsa.operand env.entry aS).read rS = some vT := by
        rw [unboxRegs_read_orig env hregs haSLt]; exact hvT
      exact ⟨vT, hreadS, ValueAgreement.keep _, Or.inl ⟨hnotPhi, hpTEq, rfl⟩⟩
    | raw hmaskK hshArg =>
      have hmaskK' : mask.val[k]? = some true := by simpa [BeamcProofs.Ssa.deref_val] using hmaskK
      have hshArg' : edit.shadow.val[aS.val]? = some aT := by simpa [BeamcProofs.Ssa.deref_val] using hshArg
      have hknownArg : Known edit.certain aS := haSKnown hmaskK'
      have hphiP : IsPhi edit.original.val_types.len edit.kinds edit.certain pS := by
        obtain ⟨v', hv', hphi'⟩ := (hmaskIff k).mp hmaskK'
        cases Option.some.inj (hv'.symm.trans hpS)
        exact hphi'
      have hshP : edit.shadow.val[pS.val]? = some pT := by
        rcases hparAt hpS (hparamsEq ▸ hpT) with ⟨hnot, _⟩ | ⟨_, hsh, _⟩
        · exact absurd hphiP hnot
        · exact hsh
      -- Case split on whether `aS` is a `.Box` reuse (`boxShadowInv`) or a fresh shadow (`shadowInv`)!
      have hreadR : rT (CoreToFullSsa.slot env.entry aT) = some vT := by
        simpa [CoreToFullSsa.operand, Operand.read] using hvT
      cases hkndA : edit.kinds.val[aS.val]? with
      | some kd =>
        cases kd with
        | Box r0 =>
          have hr0Eq : r0 = aT := Option.some.inj ((env.shadow_of_known_box hknownArg hkndA).2.symm.trans hshArg')
          subst r0
          have havA : env.dom.avail b oldBlk.instrs.val.length aS :=
            env.dom.term_arg_avail b oldBlk dst oldArgs.val aS aT hold hedge hreach
              (List.mem_of_getElem? haS) (env.boxDef_of_kind_box hkndA)
          obtain ⟨bits, hSbits, hTbits⟩ := hregs.boxShadowInv aS aT hknownArg hkndA havA
          rw [hTbits] at hreadR; cases Option.some.inj hreadR
          have hreadS : (CoreToFullSsa.operand env.entry aS).read rS = some (.floatBits bits) := by
            simpa [CoreToFullSsa.operand, Operand.read] using hSbits
          exact ⟨.floatBits bits, hreadS, ValueAgreement.raw bits, Or.inr ⟨hphiP, hshP, bits, rfl, rfl⟩⟩
        | No | Lit _ | Param =>
          have hnbA : ∀ r0, edit.kinds.val[aS.val]? ≠ some (.Box r0) := by
            intro r0 h; rw [hkndA] at h; cases h
          have hshRel := hregs.shadowInv aS aT hknownArg hnbA hshArg'
          rcases hshRel with ⟨_, hnone⟩ | ⟨bits, hSbits, hTbits⟩
          · rw [hnone] at hreadR; cases hreadR
          · rw [hTbits] at hreadR; cases Option.some.inj hreadR
            have hreadS : (CoreToFullSsa.operand env.entry aS).read rS = some (.floatBits bits) := by
              simpa [CoreToFullSsa.operand, Operand.read] using hSbits
            exact ⟨.floatBits bits, hreadS, ValueAgreement.raw bits, Or.inr ⟨hphiP, hshP, bits, rfl, rfl⟩⟩
      | none =>
        have hnbA : ∀ r0, edit.kinds.val[aS.val]? ≠ some (.Box r0) := by
          intro r0 h; rw [hkndA] at h; cases h
        have hshRel := hregs.shadowInv aS aT hknownArg hnbA hshArg'
        rcases hshRel with ⟨_, hnone⟩ | ⟨bits, hSbits, hTbits⟩
        · rw [hnone] at hreadR; cases hreadR
        · rw [hTbits] at hreadR; cases Option.some.inj hreadR
          have hreadS : (CoreToFullSsa.operand env.entry aS).read rS = some (.floatBits bits) := by
            simpa [CoreToFullSsa.operand, Operand.read] using hSbits
          exact ⟨.floatBits bits, hreadS, ValueAgreement.raw bits, Or.inr ⟨hphiP, hshP, bits, rfl, rfl⟩⟩
  -- Any param `pS` of `oldDst` with `¬ IsPhi ... pS` is NOT `Known edit.certain pS`
  have hnotKnownOfNotPhi : ∀ (k : Nat) (pS : ssa.ValId),
      oldDst.params.val[k]? = some pS →
      ¬ IsPhi edit.original.val_types.len edit.kinds edit.certain pS →
      pS.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain pS := by
    intro k pS hpS hnotPhi
    have hpMem : pS ∈ edit.original.blocks.val.flatMap verifierBlockDefinitions := by
      refine List.mem_flatMap.mpr ⟨oldDst, List.mem_of_getElem? holdDst, ?_⟩
      simp only [verifierBlockDefinitions, List.mem_append]
      exact Or.inl (List.mem_of_getElem? hpS)
    have hpLt : pS.val < edit.original.val_types.val.length :=
      hpwf.defsInBounds edit.original edit.originalAt pS hpMem
    refine ⟨hpLt, fun hknown => ?_⟩
    have hbmem : bmem edit.certain pS.val = true := by
      have hc := contains_eq edit.certain (UScalar.cast .Usize pS)
      rw [hknown] at hc; simpa [cast_usize] using (Result.ok_injective hc).symm
    obtain ⟨_, kd, hkd, hkdNe⟩ := classification_known_props env.cls pS.val hbmem
    have hko := env.cls.origin pS.val kd hkd
    cases hko with
    | no => exact hkdNe rfl
    | parameter _ _ _ _ _ _ =>
      exact hnotPhi ⟨by simpa [cast_usize] using hpLt, hknown, hkd⟩
    | @instruction bi pi row ins _ _ hdefAt hbi hpi hio =>
      have hdefsEq : env.cls.defs = edit.defs :=
        Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
      have horig := production_definition_origin (hpwf.defsUnique edit.original edit.originalAt)
        (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions (hdefsEq ▸ hdefAt)
        (by intro h; cases h)
      rcases horig with ⟨rIdx, rBlk, hrBlk, ⟨_, _, hcon⟩ | ⟨iIdx, opc, hopc, hdest, _⟩⟩
      · cases hcon
      · -- `pS` appears both as a param of `oldDst` and as an instruction destination of `rBlk`, contradicting `hpwf.defsUnique`!
        have hnd := hpwf.defsUnique edit.original edit.originalAt
        by_cases hbeq : rIdx = dst.val
        · cases Option.some.inj ((hbeq ▸ hrBlk).symm.trans holdDst)
          have hblkNd : (verifierBlockDefinitions oldDst).Nodup := by
            have hsub : ∀ {α : Type} {l : List (List α)} {x : List α},
                l.flatten.Nodup → x ∈ l → x.Nodup := by
              intro α l x hn hx
              induction l with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.flatten_cons, List.nodup_append] at hn
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact hn.1
                · exact ih hn.2.1 hmem
            exact hsub (by simpa [List.flatMap] using hnd)
              (List.mem_map.mpr ⟨oldDst, List.mem_of_getElem? holdDst, rfl⟩)
          simp only [verifierBlockDefinitions, List.nodup_append] at hblkNd
          exact hblkNd.2.2 pS (List.mem_of_getElem? hpS) pS
            (List.mem_flatMap.mpr ⟨opc, List.mem_of_getElem? hopc, hdest⟩) rfl
        · -- Different blocks `rIdx ≠ dst.val`
          have hdisj : ∀ {α : Type} {l : List (List α)} {i j : Nat} {a b : List α},
              l.flatten.Nodup → l[i]? = some a → l[j]? = some b → i ≠ j → ∀ x ∈ a, x ∉ b := by
            intro α l
            induction l with
            | nil => intro _ _ _ _ _ hi; simp at hi
            | cons y ys ih =>
              intro i j a b hn hi hj hne x hxa hxb
              simp only [List.flatten_cons, List.nodup_append] at hn
              cases i with
              | zero =>
                cases j with
                | zero => exact hne rfl
                | succ j' =>
                  simp at hi; subst hi
                  exact hn.2.2 x hxa x (List.mem_flatten.mpr ⟨b, List.mem_of_getElem? hj, hxb⟩) rfl
              | succ i' =>
                cases j with
                | zero =>
                  simp at hj; subst hj
                  exact hn.2.2 x hxb x (List.mem_flatten.mpr ⟨a, List.mem_of_getElem? hi, hxa⟩) rfl
                | succ j' =>
                  exact ih hn.2.1 hi hj (fun h => hne (congrArg Nat.succ h)) x hxa hxb
          have hmapBi : (edit.original.blocks.val.map verifierBlockDefinitions)[rIdx]? = some (verifierBlockDefinitions rBlk) := by
            rw [List.getElem?_map, hrBlk]; rfl
          have hmapDst : (edit.original.blocks.val.map verifierBlockDefinitions)[dst.val]? = some (verifierBlockDefinitions oldDst) := by
            rw [List.getElem?_map, holdDst]; rfl
          exact hdisj (by simpa [List.flatMap] using hnd) hmapBi hmapDst hbeq pS
            (by simp only [verifierBlockDefinitions, List.mem_append]
                exact Or.inr (List.mem_flatMap.mpr ⟨opc, List.mem_of_getElem? hopc, hdest⟩))
            (by simp only [verifierBlockDefinitions, List.mem_append]
                exact Or.inl (List.mem_of_getElem? hpS))
  -- Inductively read `left` and step-preserve `UnboxRegs env dst.val 0 hbrDst.boxes.val none` across all writes!
  have hreachDst : env.dom.reach dst.val 0 :=
    env.dom.reach_step_jump b oldBlk dst oldDst oldArgs.val hold hedge holdDst hreach
  have hgo : ∀ (k : Nat) (psS asS psT asT : List ssa.ValId)
      (hSzip : ∀ j p a, psS[j]? = some p → asS[j]? = some a →
        oldDst.params.val[k + j]? = some p ∧ oldArgs.val[k + j]? = some a)
      (hTzip : ∀ j p a, psT[j]? = some p → asT[j]? = some a →
        newDst.params.val[k + j]? = some p ∧ newArgs.val[k + j]? = some a)
      (hlen1 : psS.length = asS.length) (hlen2 : psT.length = asT.length) (hlen3 : psS.length = psT.length)
      (curS curT : RegFile) (hcur : UnboxRegs env dst.val 0 hbrDst.boxes.val none curS curT)
      (rt : List (Nat × FullVal))
      (hread : readArguments rT ((psT.zip asT).map fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) = some rt),
      ∃ lt,
        readArguments rS ((psS.zip asS).map fun (d, a) => (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) = some lt ∧
        List.Forall₂ (fun l r => ValueAgreement l.2 r.2) lt rt ∧
        UnboxRegs env dst.val 0 hbrDst.boxes.val none (writeArguments curS lt) (writeArguments curT rt) := by
    intro k psS
    induction psS generalizing k with
    | nil =>
      intro asS psT asT _ _ hlen1 hlen2 hlen3 curS curT hcur rt hread
      cases asS with | cons _ _ => simp at hlen1 | nil =>
      cases psT with | cons _ _ => simp at hlen3 | nil =>
      cases asT with | cons _ _ => simp at hlen2 | nil =>
      simp only [List.zip_nil_left, List.map_nil, readArguments, List.mapM_nil, Option.pure_def, Option.some.injEq] at hread
      subst hread
      exact ⟨[], rfl, .nil, hcur⟩
    | cons pS restPS ih =>
      intro asS psT asT hSzip hTzip hlen1 hlen2 hlen3 curS curT hcur rt hread
      cases asS with | nil => simp at hlen1 | cons aS restAS =>
      cases psT with | nil => simp at hlen3 | cons pT restPT =>
      cases asT with | nil => simp at hlen2 | cons aT restAT =>
      simp only [List.zip_cons_cons, List.map_cons, readArguments, List.mapM_cons, Bind.bind, Option.bind] at hread
      cases hvT : (CoreToFullSsa.operand env.entry aT).read rT with
      | none => simp [hvT] at hread
      | some vT =>
        simp only [hvT, Option.map_some] at hread
        cases hrestT : readArguments rT ((restPT.zip restAT).map fun (d, a) =>
            (CoreToFullSsa.slot env.entry d, CoreToFullSsa.operand env.entry a)) with
        | none => unfold readArguments at hrestT; rw [hrestT] at hread; cases hread
        | some rtRest =>
          unfold readArguments at hrestT
          rw [hrestT] at hread
          simp only [Option.pure_def, Option.some.injEq] at hread
          subst hread
          have ⟨hpSAt, haSAt⟩ := hSzip 0 pS aS rfl rfl
          have ⟨hpTAt, haTAt⟩ := hTzip 0 pT aT rfl rfl
          rw [Nat.add_zero] at hpSAt haSAt hpTAt haTAt
          obtain ⟨vS, hvS, hvAgree, hcase⟩ := hreadStep k pS aS pT aT hpSAt haSAt hpTAt haTAt vT hvT
          -- Update `curS` and `curT` with `(slot pS, vS)` and `(slot pT, vT)`!
          have hcurNext : UnboxRegs env dst.val 0 hbrDst.boxes.val none
              (curS.write (CoreToFullSsa.slot env.entry pS) vS)
              (curT.write (CoreToFullSsa.slot env.entry pT) vT) := by
            rcases hcase with ⟨hnotPhi, hpTEq, hvEq⟩ | ⟨hphi, hshP, bits, hvS', hvT'⟩
            · rw [hpTEq, hvEq]
              have ⟨hpSLt, hpSNotK⟩ := hnotKnownOfNotPhi k pS hpSAt hnotPhi
              constructor
              · intro sl hnotSh hnotBox
                simp only [RegFile.write]
                split
                · rfl
                · exact hcur.origEq sl hnotSh hnotBox
              · intro v raw hkv hnbV hshV
                have hneV : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry v := fun heq =>
                  hpSNotK (CoreToFullSsa.slot_injective env.entry heq ▸ hkv)
                have hneR : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry raw := fun heq =>
                  env.shadow_slot_ne_orig hkv hnbV hshV hpSLt heq.symm
                simp only [RegFile.write, ite_eq_right hneV, ite_eq_right hneR]
                exact hcur.shadowInv v raw hkv hnbV hshV
              · intro w rw hkw hboxW havW
                have hneW : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry w := fun heq =>
                  hpSNotK (CoreToFullSsa.slot_injective env.entry heq ▸ hkw)
                have hnotPar := env.dom.box_raw_not_param_at_avail dst.val oldDst w rw holdDst hreachDst
                  (env.boxDef_of_kind_box hboxW) havW
                have hneR : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry rw := fun heq =>
                  hnotPar (CoreToFullSsa.slot_injective env.entry heq ▸ List.mem_of_getElem? hpSAt)
                simp only [RegFile.write, ite_eq_right hneW, ite_eq_right hneR]
                exact hcur.boxShadowInv w rw hkw hboxW havW
            · -- `IsPhi pS`, `shadow[pS] = some pT`, `pS ∈ hbrDst.boxes.val.filterMap boxInstrDst`
              rw [hvS', hvT']
              have hnbP : ∀ r0, edit.kinds.val[pS.val]? ≠ some (.Box r0) := by
                intro r0 h; rw [hphi.2.2] at h; cases h
              have hboxMem : pS ∈ hbrDst.boxes.val.filterMap boxInstrDst := by
                rcases hparAt hpSAt (hparamsEq ▸ hpTAt) with ⟨hnot, _⟩ | ⟨_, _, ds, args, hds, _, hmem⟩
                · exact absurd hphi hnot
                · exact List.mem_filterMap.mpr ⟨.Prim ds .FloatBox args none, hmem, by simp [boxInstrDst, hds]⟩
              constructor
              · intro sl hnotSh hnotBox
                have hneS : CoreToFullSsa.slot env.entry pS ≠ sl := (hnotBox pS hboxMem).symm
                have hneT : CoreToFullSsa.slot env.entry pT ≠ sl := (hnotSh pS pT hphi.2.1 hnbP hshP).symm
                simp only [RegFile.write, ite_eq_right hneS, ite_eq_right hneT]
                exact hcur.origEq sl hnotSh hnotBox
              · intro v raw hkv hnbV hshV
                by_cases hveq : v = pS
                · subst hveq
                  cases Option.some.inj (hshP.symm.trans hshV)
                  right; exact ⟨bits, by simp [RegFile.write], by simp [RegFile.write]⟩
                · have hneS : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry v := fun heq =>
                    hveq (CoreToFullSsa.slot_injective env.entry heq).symm
                  have hneT : CoreToFullSsa.slot env.entry pT ≠ CoreToFullSsa.slot env.entry raw := fun heq =>
                    hveq (env.shadow_slot_inj hphi.2.1 hkv hnbP hnbV hshP hshV heq).symm
                  simp only [RegFile.write, ite_eq_right hneS, ite_eq_right hneT]
                  exact hcur.shadowInv v raw hkv hnbV hshV
              · intro w rw hkw hboxW havW
                have hneW : CoreToFullSsa.slot env.entry pS ≠ CoreToFullSsa.slot env.entry w := fun heq => by
                  have hpw := CoreToFullSsa.slot_injective env.entry heq
                  subst hpw; rw [hphi.2.2] at hboxW; cases hboxW
                obtain ⟨_, _, blkv, dsts', args', hblkv, hinsv, _, ha'⟩ := env.boxDef_of_kind_box hboxW
                have hrwLt : rw.val < edit.original.val_types.val.length :=
                  (hpwf.usesInBounds edit.original edit.originalAt blkv (List.mem_of_getElem? hblkv)).1
                    (.Prim dsts' .FloatBox args' none) (List.mem_of_getElem? hinsv) rw
                    (by simp [allInstrOperands, ha'])
                have hneR : CoreToFullSsa.slot env.entry pT ≠ CoreToFullSsa.slot env.entry rw :=
                  env.shadow_slot_ne_orig hphi.2.1 hnbP hshP hrwLt
                simp only [RegFile.write, ite_eq_right hneW, ite_eq_right hneR]
                exact hcur.boxShadowInv w rw hkw hboxW havW
          obtain ⟨ltRest, hreadRest, hforRest, hregsFinal⟩ := ih (k + 1) restAS restPT restAT
            (fun j p a hp ha => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hSzip (j + 1) p a hp ha)
            (fun j p a hp ha => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hTzip (j + 1) p a hp ha)
            (by simpa using hlen1) (by simpa using hlen2) (by simpa using hlen3)
            _ _ hcurNext rtRest (by simpa [readArguments] using hrestT)
          refine ⟨(CoreToFullSsa.slot env.entry pS, vS) :: ltRest, ?_, .cons hvAgree hforRest, ?_⟩
          · simp only [List.zip_cons_cons, List.map_cons, readArguments, List.mapM_cons,
              hvS, Option.map_some, Bind.bind, Option.bind]
            simp only [readArguments] at hreadRest
            rw [hreadRest]; rfl
          · simpa [writeArguments, List.foldl_cons] using hregsFinal
  have hcur0 : UnboxRegs env dst.val 0 hbrDst.boxes.val none rS rT :=
    ⟨fun sl h1 _ => hregs.origEq sl h1 (by intro _ h; simp at h), hregs.shadowInv,
     fun v raw hkv hbox hav => hregs.boxShadowInv v raw hkv hbox
       (env.dom.step_jump b oldBlk dst oldDst oldArgs.val v raw hold hedge holdDst hreach
         (env.boxDef_of_kind_box hbox) hav)⟩
  exact hgo 0 oldDst.params.val oldArgs.val newDst.params.val newArgs.val
    (fun j p a hp ha => ⟨by simpa using hp, by simpa using ha⟩)
    (fun j p a hp ha => ⟨by simpa using hp, by simpa using ha⟩)
    hlenS hlenT (by rw [hlenS, hlenT, hargs.length]) rS rT hcur0 right hreadT

/-! ### 3. Site Handler 4: Aligned Terminator Inside `fi` (`pos = oldBlk.instrs.val.length`) -/

/-- Helper: execute a `.Jump` or `.Branch` edge in `fi` and emit `UnboxRankedSite.edge` (or `retained_stuck`). -/
private theorem unbox_edge_step_inFi (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b pos off : Nat} {oldBlk newBlk : ssa.SsaBlock}
    {dst : ssa.BlockId} {mask : alloc.vec.Vec Bool} {oldArgs newArgs : Specret.Values}
    {condS condT : Operand} {choose : Bool} {srcYes srcNo tgtYes tgtNo : Edge}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hedge : Bsm.TermJumpEdge oldBlk.term dst oldArgs.val)
    (hreach : env.dom.reach b pos)
    (hposEq : pos = oldBlk.instrs.val.length)
    (hoffEq : off = newBlk.instrs.val.length)
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + pos⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + off⟩)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b pos [] none s.frame.regs t.frame.regs)
    (hmask : edit.masks.val[dst.val]? = some mask)
    (hargs : Arguments mask.deref edit.shadow.deref oldArgs.deref oldArgs.val.length newArgs.val)
    (hargWf : ∀ (k : Nat) arg, oldArgs.val[k]? = some arg →
      arg.val < edit.original.val_types.val.length ∧ (mask.val[k]? = some true → Known edit.certain arg))
    (hsrcEdge : CoreToFullSsa.edge edit.original env.base env.entry dst oldArgs.val =
      some (if choose then srcYes else srcNo))
    (htgtEdge : CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val =
      some (if choose then tgtYes else tgtNo))
    (hcodeS : CoreToFullSsa.codeAt source s = some (.control (.condBr condS srcYes srcNo)))
    (hcodeT : CoreToFullSsa.codeAt target t = some (.control (.condBr condT tgtYes tgtNo)))
    (hchS : condS.read s.frame.regs = some (.bool choose))
    (hchT : condT.read t.frame.regs = some (.bool choose)) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hdstLt : dst.val < edit.original.blocks.val.length := by
    have hms := masks_spec edit hpwf env.hgBlocks
    have := (List.getElem?_eq_some_iff.mp hmask).1; omega
  obtain ⟨oldDst, midDst, newDst, holdDst, _, hnewDst, ⟨hbrDst⟩, ⟨htrDst⟩⟩ := env.block_layout_exact hdstLt
  have hdstLtT : dst.val < env.after.blocks.val.length := (List.getElem?_eq_some_iff.mp hnewDst).1
  have hreachEnd : env.dom.reach b oldBlk.instrs.val.length := hposEq ▸ hreach
  have hreachDst : env.dom.reach dst.val 0 :=
    env.dom.reach_step_jump b oldBlk dst oldDst oldArgs.val hold hedge holdDst hreachEnd
  cases hreadT : readArguments t.frame.regs (if choose then tgtYes else tgtNo).arguments with
  | none =>
    apply retained_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
    rw [hcodeT]
    simp only [exec, execTerm, hchT]
    cases choose <;> simp only [↓reduceIte, Bool.false_eq_true] at hreadT ⊢
    all_goals
      change (match readArguments t.frame.regs _ with | none => TracedStep.stuck | some _ => _) = .stuck
      rw [hreadT]
  | some right =>
    obtain ⟨left, hreadS, hvals, hregsAfter⟩ :=
      unboxRegs_edge_write env (hbrDst := hbrDst) (htrDst := htrDst) hold hedge hreachEnd holdDst hnewDst hmask hargs
        (hposEq ▸ hregs) hargWf hsrcEdge htgtEdge hreadT
    have hsrcTarget : (if choose then srcYes else srcNo).target = CoreToFullSsa.blockPc edit.original env.base dst.val := by
      unfold CoreToFullSsa.edge at hsrcEdge
      simp only [holdDst, Bind.bind, Option.bind] at hsrcEdge
      split at hsrcEdge
      · have h1 := Option.some.inj hsrcEdge; rw [← h1]
      · cases hsrcEdge
    have htgtTarget : (if choose then tgtYes else tgtNo).target = CoreToFullSsa.blockPc env.after env.base dst.val := by
      unfold CoreToFullSsa.edge at htgtEdge
      have hblkT : env.after.blocks.val[dst.val]? = some newDst := hnewDst
      simp only [hblkT, Bind.bind, Option.bind] at htgtEdge
      split at htgtEdge
      · have h1 := Option.some.inj htgtEdge; rw [← h1]
      · cases htgtEdge
    -- Backedge cost agrees on both sides!
    have hbackS : CoreToFullSsa.blockPc edit.original env.base dst.val ≤
        CoreToFullSsa.blockPc edit.original env.base b + pos ↔ dst.val ≤ b :=
      blockPc_backedge_iff edit.original env.base hold (le_of_eq hposEq) hdstLt
    have hbackT : CoreToFullSsa.blockPc env.after env.base dst.val ≤
        CoreToFullSsa.blockPc env.after env.base b + off ↔ dst.val ≤ b :=
      blockPc_backedge_iff env.after env.base hnew (le_of_eq hoffEq) hdstLtT
    refine .edge {
      dest := dst
      mask := mask
      maskAt := hmask
      oldArgs := oldArgs
      newArgs := newArgs
      arguments := hargs
      sourceBase := env.base
      targetBase := env.base
      sourceEntry := env.entry
      targetEntry := env.entry
      sourceCondition := condS
      targetCondition := condT
      choose := choose
      sourceYes := srcYes
      sourceNo := srcNo
      targetYes := tgtYes
      targetNo := tgtNo
      sourceEdge := hsrcEdge
      targetEdge := htgtEdge
      sourceCode := hcodeS
      targetCode := hcodeT
      sourceChoice := hchS
      targetChoice := hchT
      sourceBindings := left
      targetBindings := right
      sourceRead := hreadS
      targetRead := hreadT
      values := hvals
      continuation := by
        have hprocEq : (edgeState runtime s (if choose then srcYes else srcNo) left).process =
            (edgeState runtime t (if choose then tgtYes else tgtNo) right).process := by
          unfold edgeState
          simp only [hsrcTarget, htgtTarget, State.withRegs, State.atPc, hpcS, hpcT, hrel.proc]
          by_cases hle : dst.val ≤ b
          · simp [hbackS.mpr hle, hbackT.mpr hle]
          · simp [mt hbackS.mp hle, mt hbackT.mp hle]
        have hpcS' : (edgeState runtime s (if choose then srcYes else srcNo) left).frame.point =
            ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base dst.val⟩ := by
          unfold edgeState; simp only [hsrcTarget, State.withRegs, State.atPc, hpcS]
        have hpcT' : (edgeState runtime t (if choose then tgtYes else tgtNo) right).frame.point =
            ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base dst.val⟩ := by
          unfold edgeState; simp only [htgtTarget, State.withRegs, State.atPc, hpcT]
        have hregsS' : (edgeState runtime s (if choose then srcYes else srcNo) left).frame.regs =
            writeArguments s.frame.regs left := by
          unfold edgeState; simp only [State.withRegs, State.atPc]
        have hregsT' : (edgeState runtime t (if choose then tgtYes else tgtNo) right).frame.regs =
            writeArguments t.frame.regs right := by
          unfold edgeState; simp only [State.withRegs, State.atPc]
        have hhsS' : (edgeState runtime s (if choose then srcYes else srcNo) left).frame.handlers = [] := by
          unfold edgeState; simp only [State.withRegs, State.atPc, hhsS]
        have hhsT' : (edgeState runtime t (if choose then tgtYes else tgtNo) right).frame.handlers = [] := by
          unfold edgeState; simp only [State.withRegs, State.atPc, hhsT]
        have hcS' : (edgeState runtime s (if choose then srcYes else srcNo) left).frame.caught = none := by
          unfold edgeState; simp only [State.withRegs, State.atPc, hcS]
        have hcT' : (edgeState runtime t (if choose then tgtYes else tgtNo) right).frame.caught = none := by
          unfold edgeState; simp only [State.withRegs, State.atPc, hcT]
        have hstkS' : (edgeState runtime s (if choose then srcYes else srcNo) left).stack = s.stack := by
          unfold edgeState; simp only [State.withRegs, State.atPc]
        have hstkT' : (edgeState runtime t (if choose then tgtYes else tgtNo) right).stack = t.stack := by
          unfold edgeState; simp only [State.withRegs, State.atPc]
        refine ⟨?_, by rw [hstkS', hstkT']; exact hrel.stack, hprocEq⟩
        cases hbox : hbrDst.boxes.val with
        | nil =>
          have hal0 := alignedAt_zero hbrDst htrDst
          rw [hbox] at hal0
          exact UnboxFrameRel.aligned dst.val 0 0 oldDst midDst newDst hbrDst htrDst holdDst hnewDst
            hreachDst (Nat.zero_le _) (by simpa [hbox] using hal0)
            (by simpa using hpcS') (by simpa using hpcT') hhsS' hhsT' hcS' hcT'
            (by rw [hregsS', hregsT', ← hbox]; exact hregsAfter)
        | cons bx rest =>
          exact UnboxFrameRel.boxPrologue dst.val 0 oldDst midDst newDst hbrDst htrDst holdDst hnewDst
            hreachDst (by simp [hbox]) hpcS' (by simpa using hpcT') hhsS' hhsT' hcS' hcT'
            (by rw [hregsS', hregsT']; simpa [List.drop_zero] using hregsAfter)
    }

/-- Site Handler 4: aligned terminator inside `fi` (`pos = oldBlk.instrs.val.length`). -/
theorem unbox_site_aligned_term (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b pos off : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk}
    {htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hreach : env.dom.reach b pos)
    (hposEq : pos = oldBlk.instrs.val.length)
    (haligned : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
      oldBlk newBlk hbr.boxes.val pos off)
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + pos⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + off⟩)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b pos [] none s.frame.regs t.frame.regs) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  obtain ⟨pre, suf, hnewEq, hpreLen, hexPre⟩ := haligned
  have hsufNil : suf = [] := (exactInstrs_split hbr.code (le_of_eq hposEq)
    ((congrArg (fun v => v.val) htr.code).symm.trans hnewEq) hexPre).1 hposEq
  have hoffEq : off = newBlk.instrs.val.length := by
    rw [← hpreLen, hnewEq, hsufNil, List.append_nil]
  have hmodS : s.currentModule = env.modAtom := by change s.frame.point.modAtom = _; rw [hpcS]
  have hmodT : t.currentModule = env.modAtom := by change t.frame.point.modAtom = _; rw [hpcT]
  have hcodeS : CoreToFullSsa.codeAt source s =
      (CoreToFullSsa.term edit.original env.base env.entry (fun _ => none) oldBlk.term
        (CoreToFullSsa.programLink (funIndex := none) p)).map Block.control := by
    exact Bsm.codeAt_term_of_function env.info.funcS
      (fun off' hoff' => by rw [hmodS]; exact env.info.placedS off' hoff')
      env.entryS hold (by rw [hpcS, hposEq])
  have hcodeT : CoreToFullSsa.codeAt target t =
      (CoreToFullSsa.term env.after env.base env.entry (fun _ => none) newBlk.term
        (CoreToFullSsa.programLink (funIndex := none) q)).map Block.control := by
    change CoreToFullSsa.codeAt target t =
      (CoreToFullSsa.term env.after env.base env.entryBlkS.params.val (fun _ => none) newBlk.term
        (CoreToFullSsa.programLink (funIndex := none) q)).map Block.control
    rw [← env.entryParamsEq]
    exact Bsm.codeAt_term_of_function env.info.funcT
      (fun off' hoff' => by rw [hmodT]; exact env.info.placedT off' hoff')
      env.entryT hnew (by rw [hpcT, hoffEq])
  have htermUses : ∀ u ∈ allTermOperands oldBlk.term, u.val < edit.original.val_types.val.length :=
    (hpwf.usesInBounds edit.original edit.originalAt oldBlk (List.mem_of_getElem? hold)).2
  have hmidTerm : midBlk.term = oldBlk.term := hbr.term
  cases htT : CoreToFullSsa.term env.after env.base env.entry (fun _ => none) newBlk.term
      (CoreToFullSsa.programLink (funIndex := none) q) with
  | none =>
    apply retained_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
    rw [hcodeT, htT]; rfl
  | some tmT =>
    -- Source terminator also lowers since `env.info.funcS` succeeded!
    obtain ⟨tmS, htS⟩ : ∃ tmS, CoreToFullSsa.term edit.original env.base env.entry (fun _ => none) oldBlk.term
        (CoreToFullSsa.programLink (funIndex := none) p) = some tmS := by
      have hfuncS := env.info.funcS; unfold CoreToFullSsa.function at hfuncS
      rw [env.entryS] at hfuncS; simp only [Bind.bind, Option.bind] at hfuncS
      cases hbm : edit.original.blocks.val.mapM (fun blk =>
          CoreToFullSsa.block edit.original env.base env.entry (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p)) with
      | none => simp [hbm] at hfuncS
      | some bs =>
        have hmap : ∀ {α β : Type} {fn : α → Option β} {xs : List α} {ys : List β} {i : Nat} {a : α},
            xs.mapM fn = some ys → xs[i]? = some a → ∃ y, fn a = some y := by
          intro α β fn xs
          induction xs with
          | nil => intro _ _ _ _ h; simp at h
          | cons x rest ih =>
            intro ys i a h hi
            simp only [List.mapM_cons, Bind.bind, Option.bind] at h
            cases hfx : fn x with
            | none => simp [hfx] at h
            | some fx =>
              cases hfr : rest.mapM fn with
              | none => simp [hfx, hfr] at h
              | some fr =>
                cases i with
                | zero => simp at hi; subst hi; exact ⟨fx, hfx⟩
                | succ i' => exact ih hfr hi
        obtain ⟨_, hblkSome⟩ := hmap hbm hold
        unfold CoreToFullSsa.block at hblkSome
        obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp hblkSome
        obtain ⟨tmS, htmS, _⟩ := Option.bind_eq_some_iff.mp h2
        exact ⟨tmS, htmS⟩
    have hcodeS' : CoreToFullSsa.codeAt source s = some (.control tmS) := by rw [hcodeS, htS]; rfl
    have hcodeT' : CoreToFullSsa.codeAt target t = some (.control tmT) := by rw [hcodeT, htT]; rfl
    cases htm : oldBlk.term with
    | Jump dst oldArgs =>
      obtain ⟨mask, newArgs, hmask, hargs, hnewTm⟩ := terminatorRewrite_jump htr (hmidTerm.trans htm)
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Bind.bind, Option.bind] at htS htT
      cases heS : CoreToFullSsa.edge edit.original env.base env.entry dst oldArgs.val with
      | none => simp [heS] at htS
      | some eS =>
        cases heT : CoreToFullSsa.edge env.after env.base env.entry dst newArgs.val with
        | none => simp [heT] at htT
        | some eT =>
          simp only [heS, Option.pure_def, Option.some.injEq] at htS
          simp only [heT, Option.pure_def, Option.some.injEq] at htT
          subst htS; subst htT
          exact unbox_edge_step_inFi runtime env hrel hold hnew (by rw [htm]; exact .jump) hreach
            hposEq hoffEq hpcS hpcT hhsS hhsT hcS hcT hregs
            hmask hargs
            (fun k arg harg => ⟨htermUses arg (by simp [htm, allTermOperands, List.mem_of_getElem? harg]),
              fun hmt => known_of_masked_arm env (arm := opt.ir.ARM_JUMP) hold (by rw [htm]; simp [referenceArms]) hmask hmt harg⟩)
            (choose := true) (by simpa using heS) (by simpa using heT) hcodeS' hcodeT' rfl rfl
    | Branch cond yes oldYs no oldNs =>
      obtain ⟨mY, mN, newYs, newNs, hmY, hmN, haY, haN, hnewTm⟩ := terminatorRewrite_branch htr (hmidTerm.trans htm)
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Bind.bind, Option.bind] at htS htT
      cases heSY : CoreToFullSsa.edge edit.original env.base env.entry yes oldYs.val with
      | none => simp [heSY] at htS
      | some eSY =>
        cases heSN : CoreToFullSsa.edge edit.original env.base env.entry no oldNs.val with
        | none => simp [heSY, heSN] at htS
        | some eSN =>
          cases heTY : CoreToFullSsa.edge env.after env.base env.entry yes newYs.val with
          | none => simp [heTY] at htT
          | some eTY =>
            cases heTN : CoreToFullSsa.edge env.after env.base env.entry no newNs.val with
            | none => simp [heTY, heTN] at htT
            | some eTN =>
              simp only [heSY, heSN, Option.pure_def, Option.some.injEq] at htS
              simp only [heTY, heTN, Option.pure_def, Option.some.injEq] at htT
              subst htS; subst htT
              have hcondLt : cond.val < edit.original.val_types.val.length :=
                htermUses cond (by simp [htm, allTermOperands])
              have hcondEq := unboxRegs_read_orig env hregs hcondLt
              cases hcondR : (CoreToFullSsa.operand env.entry cond).read t.frame.regs with
              | none =>
                apply retained_stuck runtime env
                change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
                rw [hcodeT']; simp [exec, execTerm, hcondR]
              | some cv =>
                cases cv with
                | bool choose =>
                  cases choose with
                  | true =>
                    exact unbox_edge_step_inFi runtime env hrel hold hnew (by rw [htm]; exact .branchYes) hreach
                      hposEq hoffEq hpcS hpcT hhsS hhsT hcS hcT hregs
                      hmY haY
                      (fun k arg harg => ⟨htermUses arg (by simp [htm, allTermOperands, List.mem_of_getElem? harg]),
                        fun hmt => known_of_masked_arm env (arm := opt.ir.ARM_THEN) hold (by rw [htm]; simp [referenceArms]) hmY hmt harg⟩)
                      (choose := true) (by simpa using heSY) (by simpa using heTY) hcodeS' hcodeT'
                      (hcondEq.trans hcondR) hcondR
                  | false =>
                    exact unbox_edge_step_inFi runtime env hrel hold hnew (by rw [htm]; exact .branchNo) hreach
                      hposEq hoffEq hpcS hpcT hhsS hhsT hcS hcT hregs
                      hmN haN
                      (fun k arg harg => ⟨htermUses arg (by simp [htm, allTermOperands, List.mem_of_getElem? harg]),
                        fun hmt => known_of_masked_arm env (arm := opt.ir.ARM_ELSE) hold (by rw [htm]; simp [referenceArms]) hmN hmt harg⟩)
                      (choose := false) (by simpa using heSN) (by simpa using heTN) hcodeS' hcodeT'
                      (hcondEq.trans hcondR) hcondR
                | _ =>
                  apply retained_stuck runtime env
                  change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
                  rw [hcodeT']; simp [exec, execTerm, hcondR]
    | Return vals =>
      have hnewTm := terminatorRewrite_other htr (Or.inl ⟨vals, hmidTerm.trans htm⟩)
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htS htT
      subst htS; subst htT
      have hvLt : ∀ u ∈ vals.val, u.val < edit.original.val_types.val.length :=
        fun u hu => htermUses u (by simp [htm, allTermOperands, hu])
      have hreadEq := unboxRegs_read_orig_list env hregs hvLt
      have hstepS : FullSsa.step runtime source s =
          match (vals.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
          | some rs => returnValues s rs
          | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS']; rfl
      have hstepT : FullSsa.step runtime target t =
          match (vals.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | some rs => returnValues t rs
          | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT']; rfl
      cases hreadT : (vals.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
      | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
      | some rs =>
        rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
        have hpn : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := fun x => by cases x <;> rfl
        exact unbox_returnValues_step runtime env hrel (preTr := [])
          (by rw [hpn]; exact hstepS) (by rw [hpn]; exact hstepT)
    | TailCallDirect callee args =>
      have hnewTm := terminatorRewrite_other htr (Or.inr (Or.inl ⟨callee, args, hmidTerm.trans htm⟩))
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
        fun u hu => htermUses u (by simp [htm, allTermOperands, hu])
      simp only [CoreToFullSsa.term] at htS htT
      cases hlcS : (CoreToFullSsa.programLink (funIndex := none) p).callee callee with
      | none => simp [hlcS] at htS
      | some p0 =>
        obtain ⟨fT, pcT0, hlcT, _, _, _, _, _, _⟩ := unbox_callee_rel_fi env callee p0.1 p0.2 hlcS
        simp only [hlcS] at htS; simp only [hlcT] at htT
        rw [env.after_modAtom] at htT
        rcases CoreToFullSsa.directCall_relocate_info
            (Rel := Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length)
            htS htT (unbox_callee_rel_fi env) env.info.exportIdEq with
          ⟨sp, tp, reps, rfl, rfl, htar⟩ | ⟨m, n, rfl, rfl⟩
        · have hreadEq := unboxRegs_read_orig_list env hregs haLt
          cases reps with
          | none =>
            have hstepS : FullSsa.step runtime source s =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                | some vals => callLocal runtime s sp vals .tail
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS']; rfl
            have hstepT : FullSsa.step runtime target t =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                | some vals => callLocal runtime t tp vals .tail
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT']; rfl
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
              rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
              simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hpcS, hpcT, TracedStep.prepend] at hstepS hstepT
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨unbox_callee_frame env (hlenV ▸ htar), hrel.stack, rfl⟩
          | some rs =>
            have hstepS : FullSsa.step runtime source s =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
                | some vals => if CallRep.acceptsAll rs vals then callLocal runtime s sp vals .tail else TracedStep.stuck
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
              rw [hcodeS']; rfl
            have hstepT : FullSsa.step runtime target t =
                match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
                | some vals => if CallRep.acceptsAll rs vals then callLocal runtime t tp vals .tail else TracedStep.stuck
                | none => TracedStep.stuck := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
              rw [hcodeT']; rfl
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
            | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
            | some vals =>
              by_cases hacc : CallRep.acceptsAll rs vals
              · have hlenV : vals.length = args.val.length := by have := list_mapM_length_u hreadT; simpa using this
                simp only [hreadEq, hreadT, hacc, ↓reduceIte] at hstepS
                simp only [hreadT, hacc, ↓reduceIte] at hstepT
                simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, hpcS, hpcT, TracedStep.prepend] at hstepS hstepT
                exact retained_step_one runtime env hstepS hstepT rfl
                  ⟨unbox_callee_frame env (hlenV ▸ htar), hrel.stack, rfl⟩
              · apply retained_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
        · have hreadEq := unboxRegs_read_orig_list env hregs haLt
          have hstepS : FullSsa.step runtime source s =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
              | some vals => callExt runtime source.exports source.funs s m n vals .tail
              | none => TracedStep.stuck := by
            change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
            rw [hcodeS']; rfl
          have hstepT : FullSsa.step runtime target t =
              match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
              | some vals => callExt runtime target.exports target.funs t m n vals .tail
              | none => TracedStep.stuck := by
            change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
            rw [hcodeT']; rfl
          cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
          | some vals =>
            rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
            simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
            exact unbox_invokeExport_step runtime env
              (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
              (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
              ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT trivial (fun _ => trivial)
    | TailCallBif modAtom funAtom args =>
      have hnewTm := terminatorRewrite_other htr (Or.inr (Or.inr (Or.inl ⟨modAtom, funAtom, args, hmidTerm.trans htm⟩)))
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htS htT
      subst htS; subst htT
      have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
        fun u hu => htermUses u (by simp [htm, allTermOperands, hu])
      have hreadEq := unboxRegs_read_orig_list env hregs haLt
      have hstepS : FullSsa.step runtime source s =
          match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
          | some vals => callExt runtime source.exports source.funs s modAtom.val funAtom.val vals .tail
          | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS']; rfl
      have hstepT : FullSsa.step runtime target t =
          match (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | some vals => callExt runtime target.exports target.funs t modAtom.val funAtom.val vals .tail
          | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT']; rfl
      cases hreadT : (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
      | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
      | some vals =>
        rw [hreadEq, hreadT] at hstepS; rw [hreadT] at hstepT
        simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
        exact unbox_invokeExport_step runtime env
          (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
          (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
          ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT trivial (fun _ => trivial)
    | TailCallFun funId args =>
      have hnewTm := terminatorRewrite_other htr (Or.inr (Or.inr (Or.inr (Or.inl ⟨funId, args, hmidTerm.trans htm⟩))))
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htS htT
      subst htS; subst htT
      have hfLt : funId.val < edit.original.val_types.val.length := htermUses funId (by simp [htm, allTermOperands])
      have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
        fun u hu => htermUses u (by simp [htm, allTermOperands, hu])
      have hstepS : FullSsa.step runtime source s =
          match (CoreToFullSsa.operand env.entry funId).read s.frame.regs,
                (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
          | some fv, some vals => callFun runtime source.exports source.funs s fv vals .tail
          | _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS']; rfl
      have hstepT : FullSsa.step runtime target t =
          match (CoreToFullSsa.operand env.entry funId).read t.frame.regs,
                (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | some fv, some vals => callFun runtime target.exports target.funs t fv vals .tail
          | _, _ => TracedStep.stuck := by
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
                  simp only [hfs, hsig] at hstepS; simp only [hft] at hstepT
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
                    exact retained_step_one runtime env hstepS hstepT rfl ⟨hfnFrame, hrel.stack, rfl⟩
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
                exact unbox_invokeExport_step runtime env
                  (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT trivial (fun _ => trivial)
              · simp only [har, ↓reduceIte] at hstepS hstepT
                have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT
                exact retained_done runtime env hstepS hstepT rfl
            | legacy _ =>
              dsimp only at hstepS hstepT
              have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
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
    | TailCallApply modV funV args =>
      have hnewTm := terminatorRewrite_other htr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨modV, funV, args, hmidTerm.trans htm⟩)))))
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htS htT
      subst htS; subst htT
      have hmLt : modV.val < edit.original.val_types.val.length := htermUses modV (by simp [htm, allTermOperands])
      have hfLt : funV.val < edit.original.val_types.val.length := htermUses funV (by simp [htm, allTermOperands])
      have haLt : ∀ u ∈ args.val, u.val < edit.original.val_types.val.length :=
        fun u hu => htermUses u (by simp [htm, allTermOperands, hu])
      have hstepS : FullSsa.step runtime source s =
          match (CoreToFullSsa.operand env.entry modV).read s.frame.regs,
                (CoreToFullSsa.operand env.entry funV).read s.frame.regs,
                (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read s.frame.regs) with
          | some mv, some fv, some vals => apply runtime source.exports source.funs s mv fv vals .tail
          | _, _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS']; rfl
      have hstepT : FullSsa.step runtime target t =
          match (CoreToFullSsa.operand env.entry modV).read t.frame.regs,
                (CoreToFullSsa.operand env.entry funV).read t.frame.regs,
                (args.val.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read t.frame.regs) with
          | some mv, some fv, some vals => apply runtime target.exports target.funs t mv fv vals .tail
          | _, _, _ => TracedStep.stuck := by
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
                exact unbox_invokeExport_step runtime env
                  (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
                  ⟨hrel.frame, hrel.stack, rfl⟩ (by simp [State.currentModule, hpcS, hpcT]) hstepS hstepT trivial (fun _ => trivial)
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
    | Unreachable =>
      have hnewTm := terminatorRewrite_other htr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmidTerm.trans htm))))))
      rw [hmidTerm, htm] at hnewTm
      rw [htm] at htS; rw [hnewTm] at htT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htS htT
      subst htS; subst htT
      -- `.ret (.param 0)` always evaluates `Operand.read _ (.param 0) = none`, hence `.stuck`!
      apply retained_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT']; rfl
    | _ => rw [htm] at htS; cases htS

/-! ### 4. Site Handler 5: External Blocks Outside `fi` -/

private theorem unbox_blockPc_row_lt_size {g : ssa.SsaFunction} {base : Nat}
    {loc : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function g base loc link = some arr)
    {b : Nat} {blk : ssa.SsaBlock} (hblk : g.blocks.val[b]? = some blk)
    {row : Nat} (hrow : row ≤ blk.instrs.val.length) :
    CoreToFullSsa.blockPc g 0 b + row < arr.size := by
  have hsz := function_arr_size g base hfunc
  rw [hsz]
  have hlen : b < g.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  have hdrop : g.blocks.val.drop b = blk :: g.blocks.val.drop (b + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    have := List.getElem?_eq_getElem hlen; rw [hblk] at this; cases Option.some.inj this; rfl
  have hfold : ∀ (l : List ssa.SsaBlock) (n : Nat),
      l.foldl (fun acc bl => acc + bl.instrs.val.length + 1) n =
        n + l.foldl (fun acc bl => acc + bl.instrs.val.length + 1) 0 := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons x xs ih =>
      intro n
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (n + x.instrs.val.length + 1), ih (x.instrs.val.length + 1)]
      omega
  unfold CoreToFullSsa.blockPc
  have htake : g.blocks.val = g.blocks.val.take b ++ blk :: g.blocks.val.drop (b + 1) := by
    rw [← hdrop, List.take_append_drop]
  conv_rhs => rw [List.take_of_length_le (Nat.le_refl _), htake, List.foldl_append, List.foldl_cons]
  rw [hfold (g.blocks.val.drop (b + 1))]
  omega

private theorem mkExtFrame (env : UnboxEnv edit hpwf hsrc htgt)
    {fS fT : Frame}
    (hpts : (Bsm.hoistExtRelocation env.modAtom env.base env.base env.lenS env.lenT).points fS.point fT.point)
    (hregs : fS.regs = fT.regs)
    (hhsS : fS.handlers = []) (hhsT : fT.handlers = [])
    (hcS : fS.caught = none) (hcT : fT.caught = none) :
    UnboxFrameRel env fS fT :=
  UnboxFrameRel.external ⟨hpts, fun _ _ hr => by cases Option.some.inj hr; rw [hregs], hhsS, hhsT, hcS, hcT⟩

private theorem unbox_ext_pc_le (env : UnboxEnv edit hpwf hsrc htgt)
    {pS1 pT1 pS2 pT2 : Point}
    (h1 : env.extLayout.points pS1 pT1) (h2 : env.extLayout.points pS2 pT2)
    (hm : pS1.modAtom = pS2.modAtom) :
    pS1.pc ≤ pS2.pc ↔ pT1.pc ≤ pT2.pc := by
  rcases h1 with ⟨_, ⟨hne1, hpc1⟩ | ⟨hm1, hlt1, hpc1⟩ | ⟨hm1, hge1, _, hpc1⟩⟩ <;>
  rcases h2 with ⟨_, ⟨hne2, hpc2⟩ | ⟨hm2, hlt2, hpc2⟩ | ⟨hm2, hge2, _, hpc2⟩⟩
  all_goals first | (exfalso; exact hne1 (hm.trans hm2)) | (exfalso; exact hne2 (hm.symm.trans hm1)) | omega

/-- Site Handler 5: any external frame outside `fi` steps 1-for-1 (or both stuck/done),
via `env.info.extBlockAt` + `Bsm.hoistRelocatedBlock_of_coreInstr` / `Bsm.hoistRelocatedBlock_of_coreTerm`. -/
theorem unbox_site_external (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    (hpts : env.extLayout.points s.frame.point t.frame.point)
    (hregsEq : s.frame.regs = t.frame.regs)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hmodEq : s.frame.point.modAtom = t.frame.point.modAtom := hpts.1
  have hpcT : t.frame.point.pc = Bsm.hoistRelocPc env.modAtom env.base env.base
      env.lenS env.lenT s.frame.point.modAtom s.frame.point.pc :=
    Bsm.hoistExtRelocation_pc_eq hpts
  have hout : s.frame.point.modAtom = env.modAtom →
      s.frame.point.pc < env.base ∨ env.base + env.lenS ≤ s.frame.point.pc := by
    intro hm
    rcases hpts.2 with ⟨hne, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hge, _, _⟩
    · exact absurd hm hne
    · exact Or.inl hlt
    · exact Or.inr hge
  rcases env.info.extBlockAt s.frame.point.modAtom s.frame.point.pc t.frame.point.pc hout
      (by simpa only [Bsm.hoistRelocPc] using hpcT) with
    hnone | ⟨g, baseS, baseT, off, arrGS, arrGT, hoff, hsize, hgMod, hpcS, hpcTEq, hdisjLt, hdisjGe,
      hbaseT, hfuncGS, hfuncGT, hsrcAt, htgtAt⟩
  · apply retained_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
    have : CoreToFullSsa.codeAt target t = none := by
      change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = none
      rw [← hmodEq]; exact hnone.2
    rw [this]
  · -- Decode `(b, blk, row)` in external function `g` and apply `Bsm.hoistRelocatedBlock_of_coreInstr`/`Term`!
    have hcodeS : CoreToFullSsa.codeAt source s = some (arrGS[off]'(hsize.symm ▸ hoff)) := hsrcAt
    have hcodeT : CoreToFullSsa.codeAt target t = some (arrGT[off]'hoff) := by
      change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
      rw [← hmodEq]; exact htgtAt
    obtain ⟨b, blk, row, hblk, hrowLe, hpcOff⟩ :=
      Bsm.decodePc_of_function hfuncGT (by omega : baseT ≤ baseT + off) (by omega)
    have hoffEq : off = CoreToFullSsa.blockPc g 0 b + row := by
      rw [Bsm.blockPc_eq_add_zero g baseT b] at hpcOff; omega
    obtain ⟨entryG, hentryG⟩ : ∃ eb, g.blocks.val.head? = some eb := by
      have hf := hfuncGS; unfold CoreToFullSsa.function at hf
      cases h0 : g.blocks.val.head? with
      | none => rw [h0] at hf; cases hf
      | some eb => exact ⟨eb, rfl⟩
    have hbasePts : env.extLayout.points ⟨g.mod_atom.val, baseS⟩ ⟨g.mod_atom.val, baseT⟩ := by
      have hbaseOut : g.mod_atom.val = env.modAtom → baseS < env.base ∨ env.base + env.lenS ≤ baseS := by
        intro hm
        by_cases hlt : baseS < env.base
        · exact Or.inl hlt
        · exact Or.inr (hdisjGe (hgMod.symm.trans hm) hlt)
      have hp := Bsm.hoistExtRelocation_points_reloc
        (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
        (lenBefore := env.lenS) (lenAfter := env.lenT) g.mod_atom.val baseS hbaseOut
      have hbaseT' : baseT = (if g.mod_atom.val = env.modAtom then
          if baseS < env.base then baseS else env.base + env.lenT + (baseS - (env.base + env.lenS))
        else baseS) := by simpa only [hgMod] using hbaseT
      simpa only [UnboxEnv.extLayout, Bsm.hoistRelocPc, ← hbaseT'] using hp
    have hdisjG : g.mod_atom.val = env.modAtom → baseS < env.base → baseS + arrGS.size ≤ env.base :=
      fun hm hlt => hdisjLt (hgMod.symm.trans hm) hlt
    have hblkBoundsG : ∀ dst : ssa.BlockId, g.blocks.val[dst.val]?.isSome = true →
        CoreToFullSsa.blockPc g 0 dst.val < arrGS.size := by
      intro dst hsome
      obtain ⟨blkD, hblkD⟩ := Option.isSome_iff_exists.mp hsome
      have := unbox_blockPc_row_lt_size hfuncGS hblkD (Nat.zero_le _)
      omega
    have hentryLenEq : edit.original.param_types.val.length = env.entry.length :=
      hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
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
    -- Obtain `Bsm.HoistRelocatedBlock` on `(arrGS[off], arrGT[off])`!
    have hrelBlk : Bsm.HoistRelocatedBlock env.modAtom env.base env.base env.lenS env.lenT env.entry.length
        s.frame.point t.frame.point (arrGS[off]'(hsize.symm ▸ hoff)) (arrGT[off]'hoff) := by
      let dummyProc : Process Unit := { pid := ⟨0, 0, 0, 0⟩, reds := 0, heap := #[], mailbox := {}, world := () }
      let mkPad (arr : Array Block) (base : Nat) : Program := {
        blocks := fun _ => Array.replicate base (.control (.ret (.param 0))) ++ arr
        atomTable := [], funs := fun _ _ => none, exports := fun _ _ _ => .undefined
      }
      have hpadProg : ∀ (arr : Array Block) (base : Nat) (m : Nat) (o : Nat) (ho : o < arr.size),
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
        change baseS + off = CoreToFullSsa.blockPc g baseS b + row
        rw [Bsm.blockPc_eq_add_zero g baseS b]; omega
      have hpcTOff : stT.frame.point.pc = CoreToFullSsa.blockPc g baseT b + row := by
        change baseT + off = CoreToFullSsa.blockPc g baseT b + row
        rw [Bsm.blockPc_eq_add_zero g baseT b]; omega
      by_cases hrowLt : row < blk.instrs.val.length
      · have hcS := Bsm.codeAt_instr_of_function (program := mkPad arrGS baseS) (s := stS)
          hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hrowLt hpcSOff
        have hcT := Bsm.codeAt_instr_of_function (program := mkPad arrGT baseT) (s := stT)
          hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hrowLt hpcTOff
        have hprojS : CoreToFullSsa.instr g baseS entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) p) =
            some (arrGS[off]'(hsize.symm ▸ hoff)) :=
          hcS.symm.trans (by
            simpa only [CoreToFullSsa.codeAt, stS, State.initial, State.currentModule] using
              (hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)))
        have hprojT : CoreToFullSsa.instr g baseT entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) q) =
            some (arrGT[off]'hoff) :=
          hcT.symm.trans (by
            simpa only [CoreToFullSsa.codeAt, stT, State.initial, State.currentModule] using
              (hpadProg arrGT baseT stT.currentModule off hoff))
        have hoffSucc : off + 1 < arrGS.size := by
          have := unbox_blockPc_row_lt_size hfuncGS hblk (Nat.succ_le_of_lt hrowLt); omega
        have hnextPts : env.extLayout.points ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩
            ⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩ := by
          have h1 := Bsm.hoistExtRelocation_points_offset hbasePts hdisjG hoffSucc
          simpa only [UnboxEnv.extLayout, hgMod, hmodEq, hpcS, hpcTEq, Nat.add_assoc] using h1
        exact Bsm.hoistRelocatedBlock_of_coreInstr (hmodS := hgMod.symm) (hmodT := hmodEq.symm.trans hgMod.symm)
          hbasePts hdisjG hnextPts hblkBoundsG hprojS hprojT env.info.literalEq hcalleeG env.info.exportIdEq
          (fun m idx feS hfeS => by
            rw [← env.info.funsTables.1] at hfeS
            obtain ⟨feT, hfeT, hsig, _⟩ := env.info.funsRelS m idx feS hfeS
            exact ⟨feT, by rw [← env.info.funsTables.2]; exact hfeT, hsig⟩)
      · have hrowEq : row = blk.instrs.val.length := Nat.le_antisymm hrowLe (Nat.not_lt.mp hrowLt)
        subst hrowEq
        have hcS := Bsm.codeAt_term_of_function (program := mkPad arrGS baseS) (s := stS)
          hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hpcSOff
        have hcT := Bsm.codeAt_term_of_function (program := mkPad arrGT baseT) (s := stT)
          hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hpcTOff
        have h1S := hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)
        have h1T := hpadProg arrGT baseT stT.currentModule off hoff
        simp only [CoreToFullSsa.codeAt, stS, State.initial] at hcS
        simp only [CoreToFullSsa.codeAt, stT, State.initial] at hcT
        rw [h1S] at hcS; rw [h1T] at hcT
        cases htS : CoreToFullSsa.term g baseS entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) p) with
        | none => simp [htS] at hcS
        | some ftS =>
          cases htT : CoreToFullSsa.term g baseT entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) q) with
          | none => simp [htT] at hcT
          | some ftT =>
            simp only [htS, Option.map_some, Option.some.injEq] at hcS
            simp only [htT, Option.map_some, Option.some.injEq] at hcT
            rw [hcS, hcT]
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
    -- Helper: `UnboxContRel.external` for any non-tail `CallMode`
    have hmkExtCont : ∀ (s1 t1 : State World) (mode : CallMode),
        s1.frame = s.frame → t1.frame = t.frame →
        (mode ≠ .tail → env.extLayout.points ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩
          ⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩) →
        match mode with
        | .tail => True
        | .keep d => UnboxContRel env ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
        | .keepMany dsts => UnboxContRel env ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩ := by
      intro s1 t1 mode hfS hfT hadv
      cases mode with
      | tail => trivial
      | keep d =>
        refine UnboxContRel.external ⟨⟨
          by simpa [State.advance, State.atPc, hfS, hfT] using hadv (by intro h; cases h),
          fun r r' hr => by cases Option.some.inj hr; simp [State.advance, State.atPc, hfS, hfT, hregsEq],
          by simp [State.advance, State.atPc, hfS, hhsS],
          by simp [State.advance, State.atPc, hfT, hhsT],
          by simp [State.advance, State.atPc, hfS, hcS],
          by simp [State.advance, State.atPc, hfT, hcT]⟩,
          List.Forall₂.cons rfl .nil, ⟨rfl, rfl⟩⟩
      | keepMany dsts =>
        refine UnboxContRel.external ⟨⟨
          by simpa [State.advance, State.atPc, hfS, hfT] using hadv (by intro h; cases h),
          fun r r' hr => by cases Option.some.inj hr; simp [State.advance, State.atPc, hfS, hfT, hregsEq],
          by simp [State.advance, State.atPc, hfS, hhsS],
          by simp [State.advance, State.atPc, hfT, hhsT],
          by simp [State.advance, State.atPc, hfS, hcS],
          by simp [State.advance, State.atPc, hfT, hcT]⟩,
          List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl⟩⟩
    -- Now case-split on `hrelBlk` (all 8 constructors of `Bsm.HoistRelocatedBlock`)!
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
      | none => apply retained_stuck runtime env; simp only [hstepT, execPrim, hreadT]
      | some vals =>
        have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := by
          rw [hargs, hregsEq]; exact hreadT
        have hevalEq : pbS.op.eval runtime s.currentModule s.process vals =
            pbT.op.eval runtime t.currentModule t.process vals := by
          change pbS.op.eval runtime s.frame.point.modAtom s.process vals =
            pbT.op.eval runtime t.frame.point.modAtom t.process vals
          rw [hop, hmodEq, hrel.proc]
        cases hevalT : pbT.op.eval runtime t.currentModule t.process vals with
        | malformed => apply retained_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT]
        | values results proc' tr =>
          have hevalS := hevalEq.trans hevalT
          cases hwrT : bindResults t.frame.regs pbT.replacements results with
          | none => apply retained_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT, hwrT]
          | some rT' =>
            have hwrS : bindResults s.frame.regs pbS.replacements results = some rT' := by
              rw [hregsEq, hreps]; exact hwrT
            simp only [execPrim, hreadS, hevalS, hwrS] at hstepS
            simp only [execPrim, hreadT, hevalT, hwrT] at hstepT
            refine retained_step_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl⟩
            exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv)
              rfl hhsS hhsT hcS hcT
        | failed exc proc' tr =>
          have hevalS := hevalEq.trans hevalT
          simp only [execPrim, hreadS, hevalS] at hstepS
          simp only [execPrim, hreadT, hevalT] at hstepT
          cases hfS : pbS.failBlock <;> cases hfT : pbT.failBlock <;> rw [hfS, hfT] at hfail
          · have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
            rw [hfS, raise_eq_done (s := { s with process := proc' }) hhsS hsS] at hstepS
            rw [hfT, raise_eq_done (s := { t with process := proc' }) hhsT hsT] at hstepT
            exact retained_done runtime env hstepS hstepT rfl
          · exact False.elim hfail
          · exact False.elim hfail
          · -- Jump to relocated external failBlock!
            rename_i fS fT
            have hbackIff : fS ≤ s.frame.point.pc ↔ fT ≤ t.frame.point.pc :=
              unbox_ext_pc_le env hfail hpts rfl
            rw [hfS] at hstepS; rw [hfT] at hstepT
            by_cases hle : fS ≤ s.frame.point.pc
            · simp only [jump, State.charge, TracedStep.prepend, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨mkExtFrame env (by simpa [State.atPc] using hfail) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl⟩
            · simp only [jump, TracedStep.prepend, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨mkExtFrame env (by simpa [State.atPc] using hfail) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl⟩
    | checkReductions cost hadv =>
      have hstepS : FullSsa.step runtime source s =
          let (tr, next) := s.charge runtime cost; .next tr next.advance := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t =
          let (tr, next) := t.charge runtime cost; .next tr next.advance := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      simp only [State.charge, hrel.proc] at hstepS hstepT
      exact retained_step_one runtime env hstepS hstepT rfl
        ⟨mkExtFrame env (by simpa [State.advance, State.atPc] using hadv) hregsEq hhsS hhsT hcS hcT, hrel.stack, rfl⟩
    | retMany args _ =>
      have hstepS : FullSsa.step runtime source s =
          match args.mapM (Operand.read s.frame.regs) with | some rs => returnValues s rs | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t =
          match args.mapM (Operand.read t.frame.regs) with | some rs => returnValues t rs | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      cases hreadT : args.mapM (Operand.read t.frame.regs) with
      | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
      | some rs =>
        rw [hregsEq, hreadT] at hstepS; rw [hreadT] at hstepT
        have hpn : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := fun x => by cases x <;> rfl
        exact unbox_returnValues_step runtime env hrel (preTr := [])
          (by rw [hpn]; exact hstepS) (by rw [hpn]; exact hstepT)
    | unreachable =>
      apply retained_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = .stuck
      rw [hcodeT]; rfl
    | condBr cond sy sn ty tn _ hargsY hargsN _ _ hptsY hptsN =>
      have hstepS : FullSsa.step runtime source s =
          match cond.read s.frame.regs with
          | some (.bool b) =>
            let e := if b then sy else sn
            match readArguments s.frame.regs e.arguments with
            | none => TracedStep.stuck
            | some vals => jump runtime (s.withRegs (writeArguments s.frame.regs vals)) e.target
          | _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; dsimp only [exec, execTerm]
        cases cond.read s.frame.regs with
        | some v => cases v with
          | bool b => cases b <;> rfl
          | _ => rfl
        | none => rfl
      have hstepT : FullSsa.step runtime target t =
          match cond.read t.frame.regs with
          | some (.bool b) =>
            let e := if b then ty else tn
            match readArguments t.frame.regs e.arguments with
            | none => TracedStep.stuck
            | some vals => jump runtime (t.withRegs (writeArguments t.frame.regs vals)) e.target
          | _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; dsimp only [exec, execTerm]
        cases cond.read t.frame.regs with
        | some v => cases v with
          | bool b => cases b <;> rfl
          | _ => rfl
        | none => rfl
      cases hcondR : cond.read t.frame.regs with
      | none => apply retained_stuck runtime env; rw [hstepT, hcondR]
      | some cv =>
        cases cv with
        | bool choose =>
          cases choose with
          | true =>
            cases hreadY : readArguments t.frame.regs ty.arguments with
            | none => apply retained_stuck runtime env; simp only [hstepT, hcondR, ↓reduceIte, hreadY]
            | some ys =>
              have hbackIff : sy.target ≤ s.frame.point.pc ↔ ty.target ≤ t.frame.point.pc :=
                unbox_ext_pc_le env hptsY hpts rfl
              simp only [hregsEq, hcondR, ↓reduceIte, hargsY, hreadY] at hstepS
              simp only [hcondR, ↓reduceIte, hreadY] at hstepT
              by_cases hle : sy.target ≤ s.frame.point.pc
              · simp only [jump, State.withRegs, State.atPc, State.charge, hrel.proc, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
                exact retained_step_one runtime env hstepS hstepT rfl
                  ⟨mkExtFrame env (by simpa [hregsEq] using hptsY) rfl hhsS hhsT hcS hcT, hrel.stack, rfl⟩
              · simp only [jump, State.withRegs, State.atPc, hrel.proc, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
                exact retained_step_one runtime env hstepS hstepT rfl
                  ⟨mkExtFrame env (by simpa [hregsEq] using hptsY) rfl hhsS hhsT hcS hcT, hrel.stack, rfl⟩
          | false =>
            cases hreadN : readArguments t.frame.regs tn.arguments with
            | none => apply retained_stuck runtime env; simp only [hstepT, hcondR, Bool.false_eq_true, ↓reduceIte, hreadN]
            | some ns =>
              have hbackIff : sn.target ≤ s.frame.point.pc ↔ tn.target ≤ t.frame.point.pc :=
                unbox_ext_pc_le env hptsN hpts rfl
              simp only [hregsEq, hcondR, Bool.false_eq_true, ↓reduceIte, hargsN, hreadN] at hstepS
              simp only [hcondR, Bool.false_eq_true, ↓reduceIte, hreadN] at hstepT
              by_cases hle : sn.target ≤ s.frame.point.pc
              · simp only [jump, State.withRegs, State.atPc, State.charge, hrel.proc, hle, hbackIff.mp hle, ↓reduceIte] at hstepS hstepT
                exact retained_step_one runtime env hstepS hstepT rfl
                  ⟨mkExtFrame env (by simpa [hregsEq] using hptsN) rfl hhsS hhsT hcS hcT, hrel.stack, rfl⟩
              · simp only [jump, State.withRegs, State.atPc, hrel.proc, hle, mt hbackIff.mpr hle, ↓reduceIte] at hstepS hstepT
                exact retained_step_one runtime env hstepS hstepT rfl
                  ⟨mkExtFrame env (by simpa [hregsEq] using hptsN) rfl hhsS hhsT hcS hcT, hrel.stack, rfl⟩
        | _ => apply retained_stuck runtime env; rw [hstepT, hcondR]
    | localCall sp tp reps args mode _ hadv htgtC =>
      have hpushStack : ∀ (s1 t1 : State World), s1.frame = s.frame → t1.frame = t.frame →
          s1.stack = s.stack → t1.stack = t.stack →
          List.Forall₂ (UnboxContRel env)
            (match mode with | .tail => s1.stack | .keep d => ⟨s1.advance.frame, d, none, none⟩ :: s1.stack | .keepMany ds => ⟨s1.advance.frame, 0, some ds, none⟩ :: s1.stack)
            (match mode with | .tail => t1.stack | .keep d => ⟨t1.advance.frame, d, none, none⟩ :: t1.stack | .keepMany ds => ⟨t1.advance.frame, 0, some ds, none⟩ :: t1.stack) := by
        intro s1 t1 hfS hfT hsS hsT
        have hc := hmkExtCont s1 t1 mode hfS hfT hadv
        cases mode with
        | tail => rw [hsS, hsT]; exact hrel.stack
        | keep d => rw [hsS, hsT]; exact .cons hc hrel.stack
        | keepMany ds => rw [hsS, hsT]; exact .cons hc hrel.stack
      cases reps with
      | none =>
        have hstepS : FullSsa.step runtime source s =
            match args.mapM (Operand.read s.frame.regs) with | some vals => callLocal runtime s sp vals mode | none => TracedStep.stuck := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
          rw [hcodeS]; rfl
        have hstepT : FullSsa.step runtime target t =
            match args.mapM (Operand.read t.frame.regs) with | some vals => callLocal runtime t tp vals mode | none => TracedStep.stuck := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
          rw [hcodeT]; rfl
        cases hreadT : args.mapM (Operand.read t.frame.regs) with
        | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
        | some vals =>
          have hlenV := list_mapM_length_u hreadT
          rw [hregsEq, hreadT] at hstepS; rw [hreadT] at hstepT
          simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, TracedStep.prepend] at hstepS hstepT
          rw [← hmodEq] at hstepT
          cases mode with
          | tail =>
            exact retained_step_one runtime env hstepS hstepT rfl
              ⟨unbox_callee_frame env (hlenV ▸ htgtC), hrel.stack, rfl⟩
          | keep d =>
            exact retained_step_one runtime env hstepS hstepT rfl
              ⟨unbox_callee_frame env (hlenV ▸ htgtC),
               .cons (hmkExtCont _ _ (.keep d) rfl rfl hadv) hrel.stack, rfl⟩
          | keepMany ds =>
            exact retained_step_one runtime env hstepS hstepT rfl
              ⟨unbox_callee_frame env (hlenV ▸ htgtC),
               .cons (hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) hrel.stack, rfl⟩
      | some rs =>
        have hstepS : FullSsa.step runtime source s =
            match args.mapM (Operand.read s.frame.regs) with
            | some vals => if CallRep.acceptsAll rs vals then callLocal runtime s sp vals mode else TracedStep.stuck
            | none => TracedStep.stuck := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
          rw [hcodeS]; rfl
        have hstepT : FullSsa.step runtime target t =
            match args.mapM (Operand.read t.frame.regs) with
            | some vals => if CallRep.acceptsAll rs vals then callLocal runtime t tp vals mode else TracedStep.stuck
            | none => TracedStep.stuck := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
          rw [hcodeT]; rfl
        cases hreadT : args.mapM (Operand.read t.frame.regs) with
        | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
        | some vals =>
          by_cases hacc : CallRep.acceptsAll rs vals
          · have hlenV := list_mapM_length_u hreadT
            simp only [hregsEq, hreadT, hacc, ↓reduceIte] at hstepS
            simp only [hreadT, hacc, ↓reduceIte] at hstepT
            simp only [callLocal, enterCall, State.charge, State.currentModule, hrel.proc, TracedStep.prepend] at hstepS hstepT
            rw [← hmodEq] at hstepT
            cases mode with
            | tail =>
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨unbox_callee_frame env (hlenV ▸ htgtC), hrel.stack, rfl⟩
            | keep d =>
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨unbox_callee_frame env (hlenV ▸ htgtC),
                 .cons (hmkExtCont _ _ (.keep d) rfl rfl hadv) hrel.stack, rfl⟩
            | keepMany ds =>
              exact retained_step_one runtime env hstepS hstepT rfl
                ⟨unbox_callee_frame env (hlenV ▸ htgtC),
                 .cons (hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) hrel.stack, rfl⟩
          · apply retained_stuck runtime env; simp only [hstepT, hreadT, hacc, Bool.false_eq_true, ↓reduceIte]
    | importCall cm cn args mode _ hadv =>
      have hstepS : FullSsa.step runtime source s =
          match args.mapM (Operand.read s.frame.regs) with | some vals => callExt runtime source.exports source.funs s cm cn vals mode | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t =
          match args.mapM (Operand.read t.frame.regs) with | some vals => callExt runtime target.exports target.funs t cm cn vals mode | none => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      cases hreadT : args.mapM (Operand.read t.frame.regs) with
      | none => apply retained_stuck runtime env; rw [hstepT, hreadT]
      | some vals =>
        rw [hregsEq, hreadT] at hstepS; rw [hreadT] at hstepT
        simp only [callExt, State.charge, hrel.proc] at hstepS hstepT
        refine unbox_invokeExport_step runtime env
          (s1 := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
          (t1 := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } })
          ⟨hrel.frame, hrel.stack, rfl⟩ hmodEq hstepS hstepT
          (by cases mode with
            | tail => trivial
            | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv
            | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
        intro val
        cases mode with
        | tail => trivial
        | keep d =>
          exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
            (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
        | keepMany ds =>
          cases ds with
          | nil => trivial
          | cons d0 drest =>
            cases drest with
            | cons _ _ => trivial
            | nil =>
              exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
                (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
    | closureCall fnOp args mode _ _ hadv =>
      have hstepS : FullSsa.step runtime source s =
          match fnOp.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with
          | some fv, some vals => callFun runtime source.exports source.funs s fv vals mode
          | _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t =
          match fnOp.read t.frame.regs, args.mapM (Operand.read t.frame.regs) with
          | some fv, some vals => callFun runtime target.exports target.funs t fv vals mode
          | _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hfR : fnOp.read t.frame.regs with
      | none => apply retained_stuck runtime env; rw [hstepT, hfR]
      | some fv =>
        cases haR : args.mapM (Operand.read t.frame.regs) with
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
                  simp only [hfs, hsig] at hstepS; simp only [hft] at hstepT
                  by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
                  · simp only [hsigOk, ↓reduceIte, enterCall, TracedStep.prepend] at hstepS hstepT
                    have hlenApp : (vals ++ captures).length = te.signature.arity + te.signature.captures := by
                      have haEq : vals.length = arity := Classical.not_not.mp har
                      rw [List.length_append, haEq, hsigOk]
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
                    have hc := hmkExtCont _ _ mode rfl rfl hadv
                    refine retained_step_one runtime env hstepS hstepT rfl ⟨hfnFrame, ?_, rfl⟩
                    cases mode with
                    | tail => exact hrel.stack
                    | keep _ => exact .cons hc hrel.stack
                    | keepMany _ => exact .cons hc hrel.stack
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
                  ⟨hrel.frame, hrel.stack, rfl⟩ hmodEq hstepS hstepT
                  (by cases mode with
            | tail => trivial
            | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv
            | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
                intro val
                cases mode with
                | tail => trivial
                | keep d =>
                  exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
                    (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
                | keepMany ds =>
                  cases ds with
                  | nil => trivial
                  | cons d0 drest =>
                    cases drest with
                    | cons _ _ => trivial
                    | nil =>
                      exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
                        (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
              · simp only [har, ↓reduceIte] at hstepS hstepT
                have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
                rw [raise_eq_done (s := { s with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsS) hsS] at hstepS
                rw [raise_eq_done (s := { t with process := { t.process with reds := (charge runtime.sliceReds t.process.reds 1).2 } }) (by simpa using hhsT) hsT] at hstepT
                simp only [TracedStep.prepend] at hstepS hstepT
                exact retained_done runtime env hstepS hstepT rfl
            | legacy _ =>
              dsimp only at hstepS hstepT
              have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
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
    | applyCall modOp funOp args mode _ _ _ hadv =>
      have hstepS : FullSsa.step runtime source s =
          match modOp.read s.frame.regs, funOp.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with
          | some mv, some fv, some vals => apply runtime source.exports source.funs s mv fv vals mode
          | _, _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
        rw [hcodeS]; rfl
      have hstepT : FullSsa.step runtime target t =
          match modOp.read t.frame.regs, funOp.read t.frame.regs, args.mapM (Operand.read t.frame.regs) with
          | some mv, some fv, some vals => apply runtime target.exports target.funs t mv fv vals mode
          | _, _, _ => TracedStep.stuck := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
        rw [hcodeT]; rfl
      rw [hregsEq] at hstepS
      cases hmR : modOp.read t.frame.regs with
      | none => apply retained_stuck runtime env; rw [hstepT, hmR]
      | some mv =>
        cases hfR : funOp.read t.frame.regs with
        | none => apply retained_stuck runtime env; rw [hstepT, hmR, hfR]
        | some fv =>
          cases haR : args.mapM (Operand.read t.frame.regs) with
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
                  ⟨hrel.frame, hrel.stack, rfl⟩ hmodEq hstepS hstepT
                  (by cases mode with
            | tail => trivial
            | keep d => exact hmkExtCont _ _ (.keep d) rfl rfl hadv
            | keepMany ds => exact hmkExtCont _ _ (.keepMany ds) rfl rfl hadv) ?_
                intro val
                cases mode with
                | tail => trivial
                | keep d =>
                  exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
                    (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
                | keepMany ds =>
                  cases ds with
                  | nil => trivial
                  | cons d0 drest =>
                    cases drest with
                    | cons _ _ => trivial
                    | nil =>
                      exact mkExtFrame env (by simpa [State.advance, State.withRegs, State.atPc] using hadv (by intro h; cases h))
                        (by simp [State.advance, State.withRegs, State.atPc, hregsEq]) hhsS hhsT hcS hcT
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

/-! ### 5. Whole-Program Assembly: `UnboxRankedLinked`, `FullTraceRefines`, `StageBoundary` -/

/-- Master dispatch across all 5 site handlers. -/
theorem unbox_step_site (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  cases hfr : hrel.frame with
  | external hfa =>
    exact unbox_site_external runtime env hrel hfa.location (funext fun r => hfa.regs r r rfl)
      hfa.sourceHandlers hfa.targetHandlers hfa.sourceCaught hfa.targetCaught
  | boxPrologue b k oldBlk midBlk newBlk hbr htr hold hnew hreach hk hpcS hpcT hhsS hhsT hcS hcT hregs =>
    exact unbox_site_boxPrologue runtime env hrel (hbr := hbr) (htr := htr) hold hnew hreach hk hpcS hpcT hhsS hhsT hcS hcT hregs
  | aligned b pos off oldBlk midBlk newBlk hbr htr hold hnew hreach hpos haligned hpcS hpcT hhsS hhsT hcS hcT hregs =>
    by_cases hlt : pos < oldBlk.instrs.val.length
    · exact unbox_site_aligned_instr runtime env hrel (htr := htr) hold hnew hreach hlt haligned hpcS hpcT hhsS hhsT hcS hcT hregs
    · exact unbox_site_aligned_term runtime env hrel (htr := htr) hold hnew hreach (Nat.le_antisymm hpos (Nat.not_lt.mp hlt))
        haligned hpcS hpcT hhsS hhsT hcS hcT hregs
  | litShadow b pos off oldBlk midBlk newBlk hbr htr v raw bits hold hnew hreach hpos halNext hlitAt hcf hnb hsh hpcS hpcT hhsS hhsT hcS hcT hregs =>
    exact unbox_site_litShadow runtime env hrel (hbr := hbr) (htr := htr) hold hnew hreach hpos halNext hlitAt hcf hnb hsh hpcS hpcT hhsS hhsT hcS hcT hregs

/-- Concrete `UnboxRankedLinked` for any `ExportedCall` with `call.entry source = some s₀` and
`call.entry target = some t₀`. -/
theorem unbox_ranked_linked (runtime : Runtime World)
    (edit : Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (call : ExportedCall) (process : Process World) {s₀ t₀ : Point}
    (hs₀ : call.entry source = some s₀) (ht₀ : call.entry target = some t₀) :
    Nonempty (UnboxRankedLinked runtime source target
      (State.initial s₀ process call.args) (State.initial t₀ process call.args) edit) := by
  obtain ⟨env⟩ := UnboxEnv.build edit hpwf hsrc htgt
  -- Show `UnboxFrameRel env` on the initial call frame!
  have hinitFrame : UnboxFrameRel env
      (State.initial s₀ process call.args).frame (State.initial t₀ process call.args).frame := by
    have hsExp : source.exports call.modAtom call.funAtom call.args.length = .function s₀.pc ∧
        s₀.modAtom = call.modAtom := by
      unfold ExportedCall.entry at hs₀
      split at hs₀
      · cases he : source.exports call.modAtom call.funAtom call.args.length with
        | function pc => rw [he] at hs₀; cases Option.some.inj hs₀; exact ⟨rfl, rfl⟩
        | _ => rw [he] at hs₀; cases hs₀
      · cases hs₀
    have htExp : target.exports call.modAtom call.funAtom call.args.length = .function t₀.pc ∧
        t₀.modAtom = call.modAtom := by
      unfold ExportedCall.entry at ht₀
      split at ht₀
      · cases he : target.exports call.modAtom call.funAtom call.args.length with
        | function pc => rw [he] at ht₀; cases Option.some.inj ht₀; exact ⟨rfl, rfl⟩
        | _ => rw [he] at ht₀; cases ht₀
      · cases ht₀
    rcases s₀ with ⟨sM, sPc⟩; rcases t₀ with ⟨tM, tPc⟩
    simp only at hsExp htExp
    rcases hsExp with ⟨hsE, rfl⟩; rcases htExp with ⟨htE, rfl⟩
    cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
    | none =>
      obtain ⟨hS, hT⟩ := env.info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
      have hpcEq : sPc = tPc := Export.function.inj (hsE.symm.trans (hS.trans (hT.symm.trans htE)))
      subst hpcEq
      have hneMod : call.modAtom ≠ env.modAtom := fun hm =>
        hpwf.externalNoMod edit.original edit.originalAt call.funAtom call.args.length sPc
          (by dsimp only [UnboxEnv.modAtom] at hm; rw [← hm]; exact hS.symm.trans hsE)
      exact unbox_entry_ext_frame env ⟨rfl, Or.inl ⟨hneMod, rfl⟩⟩
    | some id =>
      obtain ⟨_, _, hfnS, _⟩ := env.info.exportsInternal call.modAtom call.funAtom call.args.length id heid
      obtain ⟨pcT', htE', hrelPc⟩ := hfnS sPc hsE
      cases Export.function.inj (htE'.symm.trans htE)
      rcases hrelPc with ⟨hmodC, rfl, rfl, hfiId⟩ | ⟨hdisj, rfl⟩
      · have harity := hpwf.exportArityFi call.modAtom call.funAtom call.args.length id heid hfiId
          edit.original edit.originalAt
        have hentryLen := hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
          (by simpa [List.head?_eq_getElem?] using env.entryS)
        have hf := unbox_entry_fi_frame env (le_of_eq (harity.trans hentryLen))
        simpa only [State.initial, hmodC] using hf
      · have hpts := Bsm.hoistExtRelocation_points_reloc
          (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
          (lenBefore := env.lenS) (lenAfter := env.lenT) call.modAtom sPc hdisj
        exact unbox_entry_ext_frame env (by simpa only [UnboxEnv.extLayout, Bsm.hoistRelocPc] using hpts)
  exact ⟨{
    external := external
    sourceProjection := hsrc
    targetProjection := htgt
    related := UnboxRel env
    rank := unboxRank env
    initial := ⟨hinitFrame, .nil, rfl⟩
    sites := fun s t _ hrel => unbox_step_site runtime env hrel
  }⟩

/-- **Zero-Callback End-to-End `FullTraceRefines` for `opt.unbox.unbox_floats`**:
Constructively proves both finite `Refines` and `InfiniteTraceRefinesAt` directly from
`opt.unbox.unbox_floats p fi facts = ok (count, q, next)`, `CoreToFullSsa.program`, and
purely static `UnboxFloatsProgramWf p fi external`. -/
theorem unboxFloats_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (call : ExportedCall) (process : Process World) {s₀ t₀ : Point}
    (hs₀ : call.entry source = some s₀) (ht₀ : call.entry target = some t₀) :
    FullTraceRefines runtime source target
      (State.initial s₀ process call.args) (State.initial t₀ process call.args) := by
  let prog (r : ssa.SsaProgram) : Program := (CoreToFullSsa.program (funIndex := none) r external).getD source
  let init (r : ssa.SsaProgram) : State World :=
    State.initial ((call.entry (prog r)).getD s₀) process call.args
  have hprogP : prog p = source := by simp only [prog, hsrc, Option.getD_some]
  have hprogQ : prog q = target := by simp only [prog, htgt, Option.getD_some]
  have hinitP : init p = State.initial s₀ process call.args := by
    simp only [init, hprogP, hs₀, Option.getD_some]
  have hinitQ : init q = State.initial t₀ process call.args := by
    simp only [init, hprogQ, ht₀, Option.getD_some]
  have hft := extracted_unbox_floats_fullTraceRefines runtime run prog init (fun edit => by
    simpa only [hprogP, hprogQ, hinitP, hinitQ] using
      unbox_ranked_linked runtime edit hpwf hsrc htgt call process hs₀ ht₀)
  simpa only [hprogP, hprogQ, hinitP, hinitQ] using hft

/-- **Zero-Callback `StageBoundary` for `opt.unbox.unbox_floats`**:
Derives `StageBoundary source target` directly from `opt.unbox.unbox_floats`, `CoreToFullSsa.program`,
and `UnboxFloatsProgramWf`. -/
theorem unboxFloats_stageBoundary
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : UnboxFloatsProgramWf p fi external) :
    StageBoundary source target := by
  rcases production run with ⟨_, rfl, _⟩ | hed
  · cases Option.some.inj (hsrc.symm.trans htgt)
    exact StageBoundary.refl source
  · obtain ⟨edit⟩ := hed
    obtain ⟨env⟩ := UnboxEnv.build edit hpwf hsrc htgt
    have hatomsEq : target.atomTable = source.atomTable := by
      have h1 := (CoreToFullSsa.program_tables hsrc).1
      have h2 := (CoreToFullSsa.program_tables htgt).1
      have h3 : q.atom_table = p.atom_table := by rw [edit.tables]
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
        | some feS =>
          obtain ⟨feT, hft', _, _⟩ := env.info.funsRelS m idx feS hfs
          rw [hft] at hft'; cases hft'
      | some feT =>
        obtain ⟨feS, hfs, hsig, _⟩ := env.info.funsRelT m idx feT hft
        simp [hfs, hsig]

end Driver

end BeamcProofs.Opt.Extracted.Unbox

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- **Zero-Callback Concrete `UnboxFloats` (`opt.unbox.unbox_floats`) Production Stage:**
Constructs a full `ProductionOptStage contract source target` (finite `Refines` +
`InfiniteTraceRefinesAt` + `PreemptionCertificate` + `StageBoundary`) directly from
`opt.unbox.unbox_floats p fi facts = ok (count, q, next)`, `CoreToFullSsa.program`
lowerings of `p` and `q`, and purely static `Unbox.UnboxFloatsProgramWf p fi external`,
with ZERO manual `links`, `StageProgress`, `StageBoundary`, or `PairedStepProgress`
callbacks. -/
theorem ProductionOptStage.ofUnboxFloatsConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : Unbox.UnboxFloatsProgramWf p fi external) :
    ProductionOptStage contract source target :=
  .ofRefines (Unbox.unboxFloats_stageBoundary run sourceLink targetLink hpwf)
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      let prog (r : ssa.SsaProgram) : FullSsa.Program := (CoreToFullSsa.program (funIndex := none) r external).getD source
      let init (r : ssa.SsaProgram) : State World :=
        State.initial ((call.entry (prog r)).getD s) process call.args
      have hprogP : prog p = source := by simp only [prog, sourceLink, Option.getD_some]
      have hprogQ : prog q = target := by simp only [prog, targetLink, Option.getD_some]
      have hinitP : init p = State.initial s process call.args := by
        simp only [init, hprogP, hs, Option.getD_some]
      have hinitQ : init q = State.initial t process call.args := by
        simp only [init, hprogQ, ht, Option.getD_some]
      have href := Unbox.semantic_refinement runtime run prog init (fun edit => by
        obtain ⟨rl⟩ := Unbox.unbox_ranked_linked runtime edit hpwf sourceLink targetLink call process hs ht
        exact ⟨by simpa only [hprogP, hprogQ, hinitP, hinitQ] using rl.toLinked⟩)
      simpa only [hprogP, hprogQ, hinitP, hinitQ] using href)
    (.ofCoreLowering targetLink fun {_} runtime _ _ call process {_ _} _ ht hs =>
      (Unbox.unboxFloats_core_fullTraceRefines runtime run sourceLink targetLink hpwf call process hs ht).infinite)

end BeamcProofs.Opt.FullPassSound

