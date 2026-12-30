import BeamcProofs.Opt.Extracted.BsmVerifyBridge
import BeamcProofs.Ssa.VerifyBuildSegments

/-!
# Front A-17 / A-18: Single-Step `Hoist` Preservation of `SsaFuncCoreWf`, `HoistChain` Propagation & Constructive `block_succs` Totality

This module closes Goal 2 of Front A-17 and Goal 1 of Front A-18 (pure Lean, 0 Rust / 0 `BeamcCore/**` / 0 `*Cbv`):

1. `SsaFuncCoreWf f`:
   - Edit-independent, pure-SSA function-level static well-formedness bundling all 10 fields
     closed under `Bsm.Hoist`:
     `blocksBound`, `uniqueDef`, `defsInBounds`, `bsStartMatchTypes` (`some .Term`),
     `edgeArgTypes`, `usesInBounds`, `edgesInBounds`, `noSwitch`, `valTypesBound`, and
     `nonDefInstrsBound`.
   - `SsaFuncCoreWf.ofVerifyCode`: discharges `edgeArgTypes` and `edgesInBounds` directly from
     `ssa.verify.verify_code f = ok 0#u8` via `BeamcProofs.Ssa.verify_struct`.
   - `noSwitch_of_coreToFullSsa_program`: derives `noSwitch` automatically from
     `CoreToFullSsa.program p external = some source`.
2. `block_succs_ok_of_coreWf`, `block_succs_complete_of_ok` & `SsaFuncCoreWf.toStaticWf`:
   - Proves constructively (covering both the `≤ 64` `push_unique` branch and the `> 64`
     `Dedup`/`block_succs_dedup` branch of `opt.cfg.block_succs`) that `SsaFuncCoreWf f` implies
     BOTH totality (`∃ succ, opt.cfg.block_succs f bU = ok succ`) AND completeness (every
     `TermJumpEdge` target and every `InstrFailBlock` target lies in `succ.val`), discharging
     `SsaFuncStaticWf.cfgSuccsComplete` with ZERO per-step `hsuccOk` premise.
3. `hoist_preserves_ssaFuncCoreWf` & `hoistChain_ssaFuncCoreWf`:
   - Proves single-step preservation of all 10 fields of `SsaFuncCoreWf` across any accepted
     `edit : Hoist before after facts next fi h` (assuming only `vtBound`), via direct induction
     on `edit.emitted` (`EdgeRewrites`), header removal (`edit.prepared`), and `apply_subst`
     (`edit.substituted`).
   - Propagates `SsaFuncCoreWf` across `HoistChain` so `Pipeline.hoist_function_refines_initWf`
     and `ProductionOptStage.ofBsmConcrete` require `SsaFuncCoreWf before` **only once at entry**.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok add1_ok vidx_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

/-! ### 1. Pure-SSA Closed Function Well-Formedness (`SsaFuncCoreWf`) & `verify_code` / `CoreToFullSsa` Bridges -/

/-- Edit-independent pure-SSA function well-formedness (10 fields) closed under single-step
`Bsm.Hoist` and sufficient to prove constructive totality + completeness of `opt.cfg.block_succs`. -/
structure SsaFuncCoreWf (f : ssa.SsaFunction) : Prop where
  blocksBound : f.blocks.val.length < 2 ^ 32
  uniqueDef : SsaUniqueDef f
  defsInBounds : ∀ v b pos, SsaDefSiteAt f v b pos → v.val < f.val_types.val.length
  bsStartMatchTypes : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : Specret.Values) (fail : ssa.BlockId) (res param : ssa.ValId),
    f.blocks.val[b]? = some blk →
    blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
    dsts.val[0]? = some res →
    args.val[0]? = some param →
    f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term
  edgeArgTypes : ∀ (b : Nat) (blk : ssa.SsaBlock) (dst : ssa.BlockId) (args : List ssa.ValId)
      (dstBlk : ssa.SsaBlock),
    f.blocks.val[b]? = some blk →
    TermJumpEdge blk.term dst args →
    f.blocks.val[dst.val]? = some dstBlk →
    args.length = dstBlk.params.val.length ∧
    ∀ k (hk : k < args.length) (hk' : k < dstBlk.params.val.length),
      f.val_types.val[args[k].val]? = f.val_types.val[(dstBlk.params.val[k]).val]?
  usesInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < f.val_types.val.length) ∧
    (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < f.val_types.val.length)
  edgesInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ (dst : ssa.BlockId) (args : List ssa.ValId), TermJumpEdge blk.term dst args →
      dst.val < f.blocks.val.length) ∧
    (∀ (ins : ssa.SsaInstr) (fb : ssa.BlockId), ins ∈ blk.instrs.val → InstrFailBlock ins fb →
      fb.val < f.blocks.val.length)
  noSwitch : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    match blk.term with | .Switch _ _ _ _ _ => False | _ => True
  valTypesBound : f.val_types.val.length < 2 ^ 31
  nonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (blk.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31

/-- Automatically derive `noSwitch` for any function `f` in a program compiled by
`CoreToFullSsa.program` (since `CoreToFullSsa.term` rejects `.Switch`). -/
theorem noSwitch_of_coreToFullSsa_program {p : ssa.SsaProgram} {fi : Usize}
    {f : ssa.SsaFunction} {external : Exports} {source : Program}
    (hpAt : p.functions.val[fi.val]? = some f)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source) :
    ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      match blk.term with | .Switch _ _ _ _ _ => False | _ => True := by
  obtain ⟨base, arr, hfunc⟩ := CoreToFullSsa.program_function_some hsrc (List.mem_of_getElem? hpAt)
  unfold CoreToFullSsa.function at hfunc
  cases hent : f.blocks.val.head? with
  | none => rw [hent] at hfunc; cases hfunc
  | some entryBlk =>
    rw [hent] at hfunc; simp only [Bind.bind, Option.bind] at hfunc
    cases hmap : f.blocks.val.mapM (fun b0 => CoreToFullSsa.block f base entryBlk.params.val (fun _ => none) b0 (CoreToFullSsa.programLink (funIndex := none) p)) with
    | none => rw [hmap] at hfunc; cases hfunc
    | some blks =>
      intro b blk hblk
      have hmem : blk ∈ f.blocks.val := List.mem_of_getElem? hblk
      have hblkOk : ∃ lb, CoreToFullSsa.block f base entryBlk.params.val (fun _ => none) blk (CoreToFullSsa.programLink (funIndex := none) p) = some lb := by
        clear hfunc hblk
        generalize hbl : f.blocks.val = bs at hmap hmem
        clear hbl
        induction bs generalizing blks with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.mapM_cons, Bind.bind, Option.bind] at hmap
          cases hx : CoreToFullSsa.block f base entryBlk.params.val (fun _ => none) x (CoreToFullSsa.programLink (funIndex := none) p) with
          | none => rw [hx] at hmap; cases hmap
          | some lx =>
            rw [hx] at hmap
            cases hxs : xs.mapM (fun b0 => CoreToFullSsa.block f base entryBlk.params.val (fun _ => none) b0 (CoreToFullSsa.programLink (funIndex := none) p)) with
            | none => rw [hxs] at hmap; cases hmap
            | some lxs =>
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact ⟨lx, hx⟩
              · exact ih lxs hxs hrest
      obtain ⟨lb, hlb⟩ := hblkOk
      unfold CoreToFullSsa.block at hlb
      simp only [Bind.bind, Option.bind] at hlb
      cases hb1 : blk.instrs.val.mapM (fun i => CoreToFullSsa.instr f base entryBlk.params.val i (CoreToFullSsa.programLink (funIndex := none) p)) with
      | none => rw [hb1] at hlb; cases hlb
      | some body =>
        rw [hb1] at hlb
        cases htm : blk.term with
        | Switch _ _ _ _ _ => rw [htm] at hlb; simp [CoreToFullSsa.term] at hlb
        | _ => trivial

private theorem edgeOK_of_termOK {f : ssa.SsaFunction} {tm : ssa.SsaTerm} {dst : ssa.BlockId}
    {args : List ssa.ValId} (ht : BeamcProofs.Ssa.TermOK f tm) (he : TermJumpEdge tm dst args) :
    BeamcProofs.Ssa.EdgeOK f dst args := by
  cases he with
  | jump => exact ht
  | branchYes => exact ht.2.1
  | branchNo => exact ht.2.2

theorem edgeOf_of_instrFailBlock {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : InstrFailBlock ins fb) : BeamcProofs.Ssa.edgeOf ins = some fb := by
  cases ins with
  | UnboxI64 _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | Add _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | Sub _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | Mul _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | IntDiv _ _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | IntRem _ _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | Prim _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | _ => simp [InstrFailBlock] at h

/-- Construct `SsaFuncCoreWf` directly from `ssa.verify.verify_code f = ok 0#u8`, discharging
`blocksBound`, `edgeArgTypes`, and `edgesInBounds` automatically via
`BeamcProofs.Ssa.verify_code_blocks_bound` and `BeamcProofs.Ssa.verify_struct`. -/
theorem SsaFuncCoreWf.ofVerifyCode {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (huniqueDef : SsaUniqueDef f)
    (hdefsInBounds : ∀ v b pos, SsaDefSiteAt f v b pos → v.val < f.val_types.val.length)
    (hbsm : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
        (dsts args : Specret.Values) (fail : ssa.BlockId) (res param : ssa.ValId),
      f.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res →
      args.val[0]? = some param →
      f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term)
    (huses : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (∀ ins ∈ blk.instrs.val, ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
        ∀ u ∈ us.val, u.val < f.val_types.val.length) ∧
      (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
        ∀ u ∈ us.val, u.val < f.val_types.val.length))
    (hnoSwitch : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      match blk.term with | .Switch _ _ _ _ _ => False | _ => True)
    (hvalTypesBound : f.val_types.val.length < 2 ^ 31)
    (hnonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31) :
    SsaFuncCoreWf f := by
  obtain ⟨_, hblksOk⟩ := BeamcProofs.Ssa.verify_struct f hverify
  refine {
    blocksBound := BeamcProofs.Ssa.verify_code_blocks_bound hverify
    uniqueDef := huniqueDef
    defsInBounds := hdefsInBounds
    bsStartMatchTypes := hbsm
    edgeArgTypes := fun b blk dst args dstBlk hblk hedge hdstBlk => by
      have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hblkEq : f.blocks.val[b]'hbLt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
      have htermOk := (hblksOk b hbLt).1
      rw [hblkEq] at htermOk
      obtain ⟨hdstLt, hlenEq, htyEq⟩ := edgeOK_of_termOK htermOk hedge
      have hdstEq : f.blocks.val[dst.val]'hdstLt = dstBlk :=
        Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdstBlk)
      rw [hdstEq] at hlenEq htyEq
      refine ⟨hlenEq.symm, fun k hk hk' => ?_⟩
      obtain ⟨ha, hp, hEq⟩ := htyEq k hk hk'
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hp, hEq]
    usesInBounds := huses
    edgesInBounds := fun b blk hblk => by
      have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hblkEq : f.blocks.val[b]'hbLt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
      obtain ⟨htermOk, hexcOk⟩ := hblksOk b hbLt
      rw [hblkEq] at htermOk hexcOk
      refine ⟨fun dst args hedge => (edgeOK_of_termOK htermOk hedge).1, fun ins fb hins hfb => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hins
      exact (hexcOk i hi fb (edgeOf_of_instrFailBlock hfb)).1
    noSwitch := hnoSwitch
    valTypesBound := hvalTypesBound
    nonDefInstrsBound := hnonDefInstrsBound
  }

/-- Top-level wrapper combining `SsaFuncCoreWf.ofVerifyCode` with `noSwitch_of_coreToFullSsa_program`
so callers with `CoreToFullSsa.program p external = some source` do not supply `noSwitch` separately. -/
theorem SsaFuncCoreWf.ofVerifyCodeAndProgram {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {external : Exports} {source : Program}
    (hpAt : p.functions.val[fi.val]? = some f)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (huniqueDef : SsaUniqueDef f)
    (hdefsInBounds : ∀ v b pos, SsaDefSiteAt f v b pos → v.val < f.val_types.val.length)
    (hbsm : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
        (dsts args : Specret.Values) (fail : ssa.BlockId) (res param : ssa.ValId),
      f.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res →
      args.val[0]? = some param →
      f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term)
    (huses : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (∀ ins ∈ blk.instrs.val, ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
        ∀ u ∈ us.val, u.val < f.val_types.val.length) ∧
      (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
        ∀ u ∈ us.val, u.val < f.val_types.val.length))
    (hvalTypesBound : f.val_types.val.length < 2 ^ 31)
    (hnonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31) :
    SsaFuncCoreWf f :=
  SsaFuncCoreWf.ofVerifyCode hverify huniqueDef hdefsInBounds hbsm huses
    (noSwitch_of_coreToFullSsa_program hpAt hsrc) hvalTypesBound hnonDefInstrsBound

/-! ### 2. Soundness of `opt.cfg.block_succs` (`block_succs_complete_of_ok`) -/

theorem instr_side_exit_of_failBlock {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : InstrFailBlock ins fb) : opt.ir.instr_side_exit ins = ok (some fb) := by
  cases ins with
  | UnboxI64 _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | Add _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | Sub _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | Mul _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | IntDiv _ _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | IntRem _ _ _ fail => simp [InstrFailBlock] at h; subst h; rfl
  | Prim _ _ _ ofail => cases ofail <;> simp [InstrFailBlock] at h; subst h; rfl
  | _ => simp [InstrFailBlock] at h

private theorem push_unique_loop_spec (v : alloc.vec.Vec U32) (x : U32) (k : Usize) (found : Bool)
    (out : Bool) (hrun : opt.cfg.push_unique_loop v x k found = ok out)
    (hinv0 : found = true → x ∈ v.val)
    (hprev : ∀ j < k.val, v.val[j]? = some x → found = true) :
    (out = true → x ∈ v.val) ∧ (∀ j < v.val.length, v.val[j]? = some x → out = true) := by
  unfold opt.cfg.push_unique_loop at hrun
  refine loop_partial _
    (fun st : Usize × Bool =>
      (st.2 = true → x ∈ v.val) ∧ (∀ j < st.1.val, v.val[j]? = some x → st.2 = true))
    (fun res => (res = true → x ∈ v.val) ∧ (∀ j < v.val.length, v.val[j]? = some x → res = true))
    ?_ (k, found) ⟨hinv0, hprev⟩ out hrun
  rintro ⟨i, fnd⟩ ⟨hfnd, hbef⟩
  dsimp only at hfnd hbef
  constructor
  · intro res hstop
    simp only [opt.cfg.push_unique_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : v.val.length ≤ i.val := by scalar_tac
      exact ⟨hfnd, fun j hj hget => hbef j (Nat.lt_of_lt_of_le hj hge') hget⟩
  · rintro ⟨i', fnd'⟩ hstep
    simp only [opt.cfg.push_unique_loop.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨vi, hvi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hviLt, rfl⟩ := vidx_ok _ _ _ hvi
      obtain ⟨f1, hf1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨i1, hi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hiEq := add1_ok _ _ hi1
      dsimp only
      refine ⟨fun htrue => ?_, fun j hj hget => ?_⟩
      · split at hf1
        · rename_i hEq; cases Result.ok_injective hf1; rw [← hEq]; exact List.getElem_mem hviLt
        · cases Result.ok_injective hf1; exact hfnd htrue
      · by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem hviLt, Option.some.injEq] at hget
          rw [hget] at hf1
          simp only [↓reduceIte] at hf1
          exact (Result.ok_injective hf1).symm
        · have hjLt : j < i.val := by omega
          have hft : fnd = true := hbef j hjLt hget
          split at hf1
          · exact (Result.ok_injective hf1).symm
          · cases Result.ok_injective hf1; exact hft
    · cases Result.ok_injective hstep

private theorem push_unique_mem {v out : alloc.vec.Vec U32} {x : U32}
    (hrun : opt.cfg.push_unique v x = ok out) :
    x ∈ out.val ∧ ∀ y ∈ v.val, y ∈ out.val := by
  unfold opt.cfg.push_unique at hrun
  obtain ⟨found, hloop, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨hfoundMem, _⟩ := push_unique_loop_spec v x 0#usize false found hloop
    (fun h => by cases h) (fun _ hj => by simp at hj)
  cases found with
  | true =>
    cases Result.ok_injective hrun
    exact ⟨hfoundMem rfl, fun _ hy => hy⟩
  | false =>
    have hpush := push_ok _ _ _ hrun
    rw [hpush]
    exact ⟨by simp, fun y hy => List.mem_append_left _ hy⟩

private theorem block_succs_loop0_spec {v : alloc.vec.Vec ssa.SsaInstr} {out res : alloc.vec.Vec U32}
    {nb : U32} {i : Usize}
    (hrun : opt.cfg.block_succs_loop0 v out nb i = ok res) :
    (∀ y ∈ out.val, y ∈ res.val) ∧
    (∀ k, i.val ≤ k → k < v.val.length →
      ∀ ins fb, v.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
        fb.val < nb.val → fb ∈ res.val) := by
  unfold opt.cfg.block_succs_loop0 at hrun
  refine loop_partial _
    (fun st : alloc.vec.Vec U32 × Usize =>
      (∀ y ∈ out.val, y ∈ st.1.val) ∧
      (∀ k, i.val ≤ k → k < st.2.val →
        ∀ ins fb, v.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
          fb.val < nb.val → fb ∈ st.1.val))
    (fun res =>
      (∀ y ∈ out.val, y ∈ res.val) ∧
      (∀ k, i.val ≤ k → k < v.val.length →
        ∀ ins fb, v.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
          fb.val < nb.val → fb ∈ res.val))
    ?_ (out, i) ⟨fun _ hy => hy, fun _ h1 h2 => by dsimp only at h2; omega⟩ res hrun
  rintro ⟨cur, j⟩ ⟨hmono, hseen⟩
  dsimp only at hmono hseen
  constructor
  · intro r hstop
    simp only [opt.cfg.block_succs_loop0.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : v.val.length ≤ j.val := by scalar_tac
      exact ⟨hmono, fun k h1 h2 => hseen k h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨cur', j'⟩ hstep
    simp only [opt.cfg.block_succs_loop0.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨si, hsi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hsiLt, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨o, ho, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨cur1, hcur1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨j1, hj1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hjEq := add1_ok _ _ hj1
      have hcurMono : ∀ y ∈ cur.val, y ∈ cur'.val := by
        cases o with
        | none => cases Result.ok_injective hcur1; exact fun _ hy => hy
        | some t =>
          dsimp only at hcur1
          split at hcur1
          · exact (push_unique_mem hcur1).2
          · cases Result.ok_injective hcur1; exact fun _ hy => hy
      dsimp only
      refine ⟨fun y hy => hcurMono y (hmono y hy), fun k hk1 hk2 ins fb hins hse hfbLt => ?_⟩
      by_cases hkj : k = j.val
      · subst hkj
        rw [List.getElem?_eq_getElem hsiLt, Option.some.injEq] at hins
        subst hins
        rw [hse] at ho
        cases Result.ok_injective ho
        have hltNb : fb < nb := by scalar_tac
        simp only [hltNb, ↓reduceIte] at hcur1
        exact (push_unique_mem hcur1).1
      · exact hcurMono fb (hseen k hk1 (by omega) ins fb hins hse hfbLt)
    · cases Result.ok_injective hstep

private theorem block_succs_loop1_spec {ts : alloc.vec.Vec ssa.BlockId} {out res : alloc.vec.Vec U32}
    {nb : U32} {k : Usize}
    (hrun : opt.cfg.block_succs_loop1 ts out nb k = ok res) :
    (∀ y ∈ out.val, y ∈ res.val) ∧
    (∀ j, k.val ≤ j → j < ts.val.length →
      ∀ dst, ts.val[j]? = some dst → dst.val < nb.val → dst ∈ res.val) := by
  unfold opt.cfg.block_succs_loop1 at hrun
  refine loop_partial _
    (fun st : alloc.vec.Vec U32 × Usize =>
      (∀ y ∈ out.val, y ∈ st.1.val) ∧
      (∀ j, k.val ≤ j → j < st.2.val →
        ∀ dst, ts.val[j]? = some dst → dst.val < nb.val → dst ∈ st.1.val))
    (fun res =>
      (∀ y ∈ out.val, y ∈ res.val) ∧
      (∀ j, k.val ≤ j → j < ts.val.length →
        ∀ dst, ts.val[j]? = some dst → dst.val < nb.val → dst ∈ res.val))
    ?_ (out, k) ⟨fun _ hy => hy, fun _ h1 h2 => by dsimp only at h2; omega⟩ res hrun
  rintro ⟨cur, j⟩ ⟨hmono, hseen⟩
  dsimp only at hmono hseen
  constructor
  · intro r hstop
    simp only [opt.cfg.block_succs_loop1.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : ts.val.length ≤ j.val := by scalar_tac
      exact ⟨hmono, fun i h1 h2 => hseen i h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨cur', j'⟩ hstep
    simp only [opt.cfg.block_succs_loop1.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨bi, hbi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hbiLt, rfl⟩ := vidx_ok _ _ _ hbi
      obtain ⟨cur1, hcur1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨j1, hj1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hjEq := add1_ok _ _ hj1
      have hcurMono : ∀ y ∈ cur.val, y ∈ cur'.val := by
        split at hcur1
        · exact (push_unique_mem hcur1).2
        · cases Result.ok_injective hcur1; exact fun _ hy => hy
      dsimp only
      refine ⟨fun y hy => hcurMono y (hmono y hy), fun i hi1 hi2 dst hdst hdstLt => ?_⟩
      by_cases hij : i = j.val
      · subst hij
        rw [List.getElem?_eq_getElem hbiLt, Option.some.injEq] at hdst
        subst hdst
        have hltNb : ts.val[j.val]'hbiLt < nb := by scalar_tac
        simp only [hltNb, ↓reduceIte] at hcur1
        exact (push_unique_mem hcur1).1
      · exact hcurMono dst (hseen i hi1 (by omega) dst hdst hdstLt)
    · cases Result.ok_injective hstep

private theorem term_succs_loop_mem {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    {out res : alloc.vec.Vec ssa.BlockId} {i : Usize}
    (hrun : opt.ir.term_succs_loop out arms i = ok res) :
    (∀ y ∈ out.val, y ∈ res.val) ∧
    (∀ j, i.val ≤ j → j < arms.val.length →
      ∀ a dst, arms.val[j]? = some (a, dst) → dst ∈ res.val) := by
  unfold opt.ir.term_succs_loop at hrun
  refine loop_partial _
    (fun st : alloc.vec.Vec ssa.BlockId × Usize =>
      (∀ y ∈ out.val, y ∈ st.1.val) ∧
      (∀ j, i.val ≤ j → j < st.2.val →
        ∀ a dst, arms.val[j]? = some (a, dst) → dst ∈ st.1.val))
    (fun res =>
      (∀ y ∈ out.val, y ∈ res.val) ∧
      (∀ j, i.val ≤ j → j < arms.val.length →
        ∀ a dst, arms.val[j]? = some (a, dst) → dst ∈ res.val))
    ?_ (out, i) ⟨fun _ hy => hy, fun _ h1 h2 => by dsimp only at h2; omega⟩ res hrun
  rintro ⟨cur, k⟩ ⟨hmono, hseen⟩
  dsimp only at hmono hseen
  constructor
  · intro r hstop
    simp only [opt.ir.term_succs_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : arms.val.length ≤ k.val := by scalar_tac
      exact ⟨hmono, fun j h1 h2 => hseen j h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨cur', k'⟩ hstep
    simp only [opt.ir.term_succs_loop.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨p, hp, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hpLt, rfl⟩ := vidx_ok _ _ _ hp
      obtain ⟨cur1, hcur1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k1, hk1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hkEq := add1_ok _ _ hk1
      have hpush := push_ok _ _ _ hcur1
      dsimp only
      refine ⟨fun y hy => by rw [hpush]; exact List.mem_append_left _ (hmono y hy),
        fun j hj1 hj2 a dst had => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk
        rw [List.getElem?_eq_getElem hpLt, Option.some.injEq] at had
        have h2 : (arms.val.get ⟨k.val, hpLt⟩).2 = dst := by
          simpa [List.get_eq_getElem] using congrArg Prod.snd had
        rw [hpush, h2]; simp
      · rw [hpush]; exact List.mem_append_left _ (hseen j hj1 (by omega) a dst had)
    · cases Result.ok_injective hstep

private theorem term_succs_mem_of_jumpEdge {tm : ssa.SsaTerm} {dst : ssa.BlockId}
    {args : List ssa.ValId} {ts : alloc.vec.Vec ssa.BlockId}
    (he : TermJumpEdge tm dst args)
    (hrun : opt.ir.term_succs tm (alloc.vec.Vec.new ssa.BlockId) = ok ts) :
    dst ∈ ts.val := by
  unfold opt.ir.term_succs at hrun
  obtain ⟨arms, harms, hloop⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, hmem⟩ := term_succs_loop_mem hloop
  cases he with
  | jump =>
    unfold opt.ir.term_arms at harms
    have hp := push_ok _ _ _ harms
    exact hmem 0 (Nat.zero_le _) (by rw [hp]; simp) opt.ir.ARM_JUMP dst (by rw [hp]; simp)
  | branchYes =>
    unfold opt.ir.term_arms at harms
    obtain ⟨v1, hv1, harms⟩ := (bind_eq_ok _ _ _).mp harms
    have hp1 := push_ok _ _ _ hv1
    have hp2 := push_ok _ _ _ harms
    exact hmem 0 (Nat.zero_le _) (by rw [hp2, hp1]; simp) opt.ir.ARM_THEN dst (by rw [hp2, hp1]; simp)
  | branchNo =>
    unfold opt.ir.term_arms at harms
    obtain ⟨v1, hv1, harms⟩ := (bind_eq_ok _ _ _).mp harms
    have hp1 := push_ok _ _ _ hv1
    have hp2 := push_ok _ _ _ harms
    exact hmem 1 (Nat.zero_le _) (by rw [hp2, hp1]; simp) opt.ir.ARM_ELSE dst (by rw [hp2, hp1]; simp)

/-- Invariant for `opt.cfg.Dedup`: any value `y` marked with `d.stamp` is already in `out.val`. -/
private def DedupInv (d : opt.cfg.Dedup) (out : alloc.vec.Vec U32) : Prop :=
  ∀ y : U32, d.mark.val[y.val]? = some d.stamp → y ∈ out.val

private theorem dedup_push_spec {d d' : opt.cfg.Dedup} {out out' : alloc.vec.Vec U32} {x : U32}
    (hinv : DedupInv d out)
    (hrun : opt.cfg.Dedup.push d out x = ok (d', out')) :
    DedupInv d' out' ∧ x ∈ out'.val ∧ ∀ y ∈ out.val, y ∈ out'.val := by
  unfold opt.cfg.Dedup.push at hrun
  simp only [lift, bind_ok] at hrun
  obtain ⟨m, hm, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨hmLt, rfl⟩ := vidx_ok _ _ _ hm
  rw [cast_usize] at hmLt
  split at hrun
  · rename_i hne
    obtain ⟨⟨_, back⟩, hmut, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨v1, hv1, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    cases Result.ok_injective hrun
    have hv1Eq := push_ok _ _ _ hv1
    obtain ⟨_, hbackEq⟩ := Specret.open_row hmut
    have hback : (back d.stamp).val = d.mark.val.set x.val d.stamp := by
      have h1 := congrArg (fun v : alloc.vec.Vec U32 => v.val) (congrFun hbackEq d.stamp)
      simpa [alloc.vec.Vec.set_val_eq, cast_usize] using h1
    refine ⟨fun y hy => ?_, by rw [hv1Eq]; simp, fun y hy => by rw [hv1Eq]; exact List.mem_append_left _ hy⟩
    dsimp only at hy
    rw [hback] at hy
    by_cases hyx : x.val = y.val
    · have hEq : y = x := UScalar.eq_of_val_eq hyx.symm
      subst hEq; rw [hv1Eq]; simp
    · rw [List.getElem?_set_ne hyx] at hy
      rw [hv1Eq]; exact List.mem_append_left _ (hinv y hy)
  · rename_i heq
    cases Result.ok_injective hrun
    have hmEq : d.mark.val[x.val]? = some d.stamp := by
      have h1 : d.mark.val[x.val]'hmLt = d.stamp := by
        have : ¬ (d.mark.val[(UScalar.cast .Usize x).val] != d.stamp) = true := heq
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
        simpa [cast_usize] using this
      rw [List.getElem?_eq_getElem hmLt, h1]
    exact ⟨hinv, hinv x hmEq, fun _ hy => hy⟩

private theorem dedup_next_list_inv {d d1 : opt.cfg.Dedup}
    (h0 : d.stamp = 0#u32)
    (hmark : ∀ i, i < d.mark.val.length → d.mark.val[i]? = some opt.cfg.NONE)
    (hrun : opt.cfg.Dedup.next_list d = ok d1) :
    DedupInv d1 (alloc.vec.Vec.new U32) := by
  unfold opt.cfg.Dedup.next_list at hrun
  rw [h0] at hrun
  obtain ⟨st, hst, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  have hstEq : st = 1#u32 := Result.ok_injective (hst.symm.trans (by rfl : (0#u32 : U32) + 1#u32 = ok 1#u32))
  subst hstEq
  have hne : ¬ ((1#u32 : U32) = opt.cfg.NONE) := by
    intro h
    have hv := congrArg UScalar.val h
    simp only [opt.cfg.NONE, core.num.U32.MAX, U32.rMax] at hv
    norm_num at hv
  simp only [hne, ↓reduceIte] at hrun
  cases Result.ok_injective hrun
  intro y hy
  dsimp only at hy
  have hyLt : y.val < d.mark.val.length := (List.getElem?_eq_some_iff.mp hy).1
  have hnone := hmark y.val hyLt
  rw [hnone, Option.some.injEq] at hy
  exact absurd hy.symm hne

private theorem push_block_succs_loop_spec {nb : U32} {blk : ssa.SsaBlock}
    {d d1 : opt.cfg.Dedup} {out out1 : alloc.vec.Vec U32} {tm : ssa.SsaTerm} {i : Usize}
    (hinv : DedupInv d out)
    (hrun : opt.cfg.push_block_succs_loop d out nb blk i = ok (d1, out1, tm)) :
    DedupInv d1 out1 ∧ tm = blk.term ∧
    (∀ y ∈ out.val, y ∈ out1.val) ∧
    (∀ k, i.val ≤ k → k < blk.instrs.val.length →
      ∀ ins fb, blk.instrs.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
        fb.val < nb.val → fb ∈ out1.val) := by
  unfold opt.cfg.push_block_succs_loop at hrun
  refine loop_partial _
    (fun st : opt.cfg.Dedup × alloc.vec.Vec U32 × Usize =>
      DedupInv st.1 st.2.1 ∧
      (∀ y ∈ out.val, y ∈ st.2.1.val) ∧
      (∀ k, i.val ≤ k → k < st.2.2.val →
        ∀ ins fb, blk.instrs.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
          fb.val < nb.val → fb ∈ st.2.1.val))
    (fun res =>
      DedupInv res.1 res.2.1 ∧ res.2.2 = blk.term ∧
      (∀ y ∈ out.val, y ∈ res.2.1.val) ∧
      (∀ k, i.val ≤ k → k < blk.instrs.val.length →
        ∀ ins fb, blk.instrs.val[k]? = some ins → opt.ir.instr_side_exit ins = ok (some fb) →
          fb.val < nb.val → fb ∈ res.2.1.val))
    ?_ (d, out, i) ⟨hinv, fun _ hy => hy, fun _ h1 h2 => by dsimp only at h2; omega⟩ (d1, out1, tm) hrun
  rintro ⟨dc, cur, j⟩ ⟨hdinv, hmono, hseen⟩
  dsimp only at hdinv hmono hseen
  constructor
  · rintro ⟨dr, r, tr⟩ hstop
    simp only [opt.cfg.push_block_succs_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : blk.instrs.val.length ≤ j.val := by scalar_tac
      exact ⟨hdinv, rfl, hmono, fun k h1 h2 => hseen k h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨dc', cur', j'⟩ hstep
    simp only [opt.cfg.push_block_succs_loop.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨si, hsi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hsiLt, rfl⟩ := vidx_ok _ _ _ hsi
      obtain ⟨o, ho, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨d2, cur2⟩, hd2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨j1, hj1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hjEq := add1_ok _ _ hj1
      have ⟨hd2Inv, hcurMono⟩ : DedupInv dc' cur' ∧ ∀ y ∈ cur.val, y ∈ cur'.val := by
        cases o with
        | none => cases Result.ok_injective hd2; exact ⟨hdinv, fun _ hy => hy⟩
        | some t =>
          dsimp only at hd2
          split at hd2
          · obtain ⟨hi2, _, hm2⟩ := dedup_push_spec hdinv hd2
            exact ⟨hi2, hm2⟩
          · cases Result.ok_injective hd2; exact ⟨hdinv, fun _ hy => hy⟩
      dsimp only
      refine ⟨hd2Inv, fun y hy => hcurMono y (hmono y hy),
        fun k hk1 hk2 ins fb hins hse hfbLt => ?_⟩
      by_cases hkj : k = j.val
      · subst hkj
        rw [List.getElem?_eq_getElem hsiLt, Option.some.injEq] at hins
        subst hins
        rw [hse] at ho
        cases Result.ok_injective ho
        have hltNb : fb < nb := by scalar_tac
        simp only [hltNb, ↓reduceIte] at hd2
        exact (dedup_push_spec hdinv hd2).2.1
      · exact hcurMono fb (hseen k hk1 (by omega) ins fb hins hse hfbLt)
    · cases Result.ok_injective hstep

private theorem push_term_succs_spec {tm : ssa.SsaTerm} {nb : U32}
    {d d1 : opt.cfg.Dedup} {out out1 : alloc.vec.Vec U32}
    (hinv : DedupInv d out)
    (hrun : opt.cfg.push_term_succs tm nb d out = ok (d1, out1)) :
    (∀ y ∈ out.val, y ∈ out1.val) ∧
    (∀ dst args, TermJumpEdge tm dst args → dst.val < nb.val → dst ∈ out1.val) := by
  cases tm with
  | Jump target args =>
    unfold opt.cfg.push_term_succs at hrun
    dsimp only at hrun
    split at hrun
    · obtain ⟨_, hmem, hmono⟩ := dedup_push_spec hinv hrun
      refine ⟨hmono, fun dst _ he _ => ?_⟩
      cases he; exact hmem
    · rename_i hge
      cases Result.ok_injective hrun
      refine ⟨fun _ hy => hy, fun dst _ he hlt => ?_⟩
      cases he
      have : nb.val ≤ target.val := by scalar_tac
      omega
  | Branch cond tb ta eb ea =>
    unfold opt.cfg.push_term_succs at hrun
    dsimp only at hrun
    obtain ⟨⟨d2, out2⟩, h1, h2⟩ := (bind_eq_ok _ _ _).mp hrun
    have ⟨hd2Inv, hmono1, htb⟩ : DedupInv d2 out2 ∧ (∀ y ∈ out.val, y ∈ out2.val) ∧
        (tb.val < nb.val → tb ∈ out2.val) := by
      split at h1
      · obtain ⟨hi, hm, hmo⟩ := dedup_push_spec hinv h1
        exact ⟨hi, hmo, fun _ => hm⟩
      · rename_i hge
        cases Result.ok_injective h1
        refine ⟨hinv, fun _ hy => hy, fun hlt => ?_⟩
        have : nb.val ≤ tb.val := by scalar_tac
        omega
    have ⟨hmono2, heb⟩ : (∀ y ∈ out2.val, y ∈ out1.val) ∧ (eb.val < nb.val → eb ∈ out1.val) := by
      split at h2
      · obtain ⟨_, hm, hmo⟩ := dedup_push_spec hd2Inv h2
        exact ⟨hmo, fun _ => hm⟩
      · rename_i hge
        cases Result.ok_injective h2
        refine ⟨fun _ hy => hy, fun hlt => ?_⟩
        have : nb.val ≤ eb.val := by scalar_tac
        omega
    refine ⟨fun y hy => hmono2 y (hmono1 y hy), fun dst _ he hlt => ?_⟩
    cases he with
    | branchYes => exact hmono2 tb (htb hlt)
    | branchNo => exact heb hlt
  | Switch val kind cases_ defBb defArgs =>
    unfold opt.cfg.push_term_succs at hrun
    dsimp only at hrun
    obtain ⟨⟨d2, out2⟩, h1, h2⟩ := (bind_eq_ok _ _ _).mp hrun
    have hmono1 : ∀ y ∈ out.val, y ∈ out2.val := by
      unfold opt.cfg.push_term_succs_loop at h1
      refine loop_partial _
        (fun st : opt.cfg.Dedup × alloc.vec.Vec U32 × Usize =>
          DedupInv st.1 st.2.1 ∧ ∀ y ∈ out.val, y ∈ st.2.1.val)
        (fun res => ∀ y ∈ out.val, y ∈ res.2.val)
        ?_ (d, out, 0#usize) ⟨hinv, fun _ hy => hy⟩ (d2, out2) h1
      rintro ⟨dc, cur, j⟩ ⟨hdinv, hm⟩
      dsimp only at hdinv hm
      constructor
      · rintro ⟨dr, r⟩ hstop
        simp only [opt.cfg.push_term_succs_loop.body] at hstop
        split at hstop
        · simp [bind_eq_ok] at hstop
        · cases Result.ok_injective hstop; exact hm
      · rintro ⟨dc', cur', j'⟩ hstep
        simp only [opt.cfg.push_term_succs_loop.body] at hstep
        split at hstep
        · obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨⟨_, _⟩, hd2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          dsimp only
          split at hd2
          · obtain ⟨hi, _, hmo⟩ := dedup_push_spec hdinv hd2
            exact ⟨hi, fun y hy => hmo y (hm y hy)⟩
          · cases Result.ok_injective hd2; exact ⟨hdinv, hm⟩
        · cases Result.ok_injective hstep
    have hd2Inv : DedupInv d2 out2 := by
      unfold opt.cfg.push_term_succs_loop at h1
      refine loop_partial _
        (fun st : opt.cfg.Dedup × alloc.vec.Vec U32 × Usize => DedupInv st.1 st.2.1)
        (fun res => DedupInv res.1 res.2)
        ?_ (d, out, 0#usize) hinv (d2, out2) h1
      rintro ⟨dc, cur, j⟩ hdinv
      dsimp only at hdinv
      constructor
      · rintro ⟨dr, r⟩ hstop
        simp only [opt.cfg.push_term_succs_loop.body] at hstop
        split at hstop
        · simp [bind_eq_ok] at hstop
        · cases Result.ok_injective hstop; exact hdinv
      · rintro ⟨dc', cur', j'⟩ hstep
        simp only [opt.cfg.push_term_succs_loop.body] at hstep
        split at hstep
        · obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨⟨_, _⟩, hd2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          dsimp only
          split at hd2
          · exact (dedup_push_spec hdinv hd2).1
          · cases Result.ok_injective hd2; exact hdinv
        · cases Result.ok_injective hstep
    have hmono2 : ∀ y ∈ out2.val, y ∈ out1.val := by
      split at h2
      · exact (dedup_push_spec hd2Inv h2).2.2
      · cases Result.ok_injective h2; exact fun _ hy => hy
    exact ⟨fun y hy => hmono2 y (hmono1 y hy), fun _ _ he => nomatch he⟩
  | Return _ | TailCallDirect _ _ | TailCallBif _ _ | TailCallApply _ _ _ | TailCallFun _ _ | Raise _ | Unreachable =>
    unfold opt.cfg.push_term_succs at hrun
    cases Result.ok_injective hrun
    exact ⟨fun _ hy => hy, fun _ _ he => nomatch he⟩

/-- **Constructive Completeness of `opt.cfg.block_succs` (`block_succs_complete_of_ok`):**
Whenever `f.blocks.val.length < 2 ^ 32`, `f.blocks.val[bU.val]? = some blk`, `edgesInBounds`,
and `opt.cfg.block_succs f bU = ok succ`, every `TermJumpEdge` target and every `InstrFailBlock`
target lies in `succ.val` (covering both the `≤ 64` `push_unique` and `> 64` `Dedup` branches). -/
theorem block_succs_complete_of_ok {f : ssa.SsaFunction} {bU : Usize} {blk : ssa.SsaBlock}
    {succ : alloc.vec.Vec U32}
    (hblen : f.blocks.val.length < 2 ^ 32)
    (hblk : f.blocks.val[bU.val]? = some blk)
    (hedges :
      (∀ (dst : ssa.BlockId) (args : List ssa.ValId), TermJumpEdge blk.term dst args →
        dst.val < f.blocks.val.length) ∧
      (∀ (ins : ssa.SsaInstr) (fb : ssa.BlockId), ins ∈ blk.instrs.val → InstrFailBlock ins fb →
        fb.val < f.blocks.val.length))
    (hrun : opt.cfg.block_succs f bU = ok succ) :
    (∀ (dst : ssa.BlockId) (args : List ssa.ValId), TermJumpEdge blk.term dst args → dst ∈ succ.val) ∧
    (∀ (ins : ssa.SsaInstr) (fb : ssa.BlockId), ins ∈ blk.instrs.val → InstrFailBlock ins fb →
      fb ∈ succ.val) := by
  have hnbVal : (UScalar.cast .U32 f.blocks.len : U32).val = f.blocks.val.length := by
    have hlen : f.blocks.len.val = f.blocks.val.length := rfl
    have hlt : f.blocks.len.val < 2 ^ 32 := by rw [hlen]; exact hblen
    rw [← hlen]
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt
  unfold opt.cfg.block_succs at hrun
  obtain ⟨blk1, hblk1, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨hblk1Lt, rfl⟩ := vidx_ok _ _ _ hblk1
  have hblkEq : f.blocks.val[bU.val]'hblk1Lt = blk :=
    Option.some.inj ((List.getElem?_eq_getElem hblk1Lt).symm.trans hblk)
  obtain ⟨ts, hts, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  split at hrun
  · -- `> 64`: `Dedup` branch
    obtain ⟨d0, hd0, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨⟨out, _⟩, hdedup, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    cases Result.ok_injective hrun
    unfold opt.cfg.Dedup.new at hd0
    obtain ⟨mark, hmark, hd0⟩ := (bind_eq_ok _ _ _).mp hd0
    cases Result.ok_injective hd0
    unfold opt.cfg.block_succs_dedup at hdedup
    obtain ⟨d1, hd1, hdedup⟩ := (bind_eq_ok _ _ _).mp hdedup
    obtain ⟨⟨_, out'⟩, hpush, hdedup⟩ := (bind_eq_ok _ _ _).mp hdedup
    cases Result.ok_injective hdedup
    have hmarkAll : ∀ i, i < mark.val.length → mark.val[i]? = some opt.cfg.NONE := by
      intro i hi
      have hres := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        f.blocks.len opt.cfg.NONE rfl
      rw [hmark] at hres
      have hvalEq : mark.val = ([] : List U32).resize f.blocks.len.val opt.cfg.NONE := by
        simpa [Aeneas.Std.WP.spec_ok, alloc.vec.Vec.new] using hres
      rw [hvalEq] at hi ⊢
      have hresNil : ∀ (n : Nat) (x : U32), ([] : List U32).resize n x = List.replicate n x := by
        intro n x; unfold List.resize; simp
      rw [hresNil] at hi ⊢
      rw [List.getElem?_eq_getElem hi, List.getElem_replicate]
    have hd1Inv : DedupInv d1 (alloc.vec.Vec.new U32) :=
      dedup_next_list_inv rfl hmarkAll hd1
    unfold opt.cfg.push_block_succs at hpush
    simp only [lift, bind_ok] at hpush
    obtain ⟨blk2, hblk2, hpush⟩ := (bind_eq_ok _ _ _).mp hpush
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hblk2
    obtain ⟨⟨d2, out2, tm2⟩, hloop, hterm⟩ := (bind_eq_ok _ _ _).mp hpush
    obtain ⟨hd2Inv, rfl, _, hinstrs⟩ := push_block_succs_loop_spec hd1Inv hloop
    obtain ⟨hmonoT, htermMem⟩ := push_term_succs_spec hd2Inv hterm
    refine ⟨fun dst args hedge => ?_, fun ins fb hins hfb => ?_⟩
    · rw [hblkEq] at htermMem
      exact htermMem dst args hedge (hnbVal ▸ hedges.1 dst args hedge)
    · rw [hblkEq] at hinstrs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hins
      exact hmonoT fb (hinstrs k (Nat.zero_le _) hk _ fb (List.getElem?_eq_getElem hk)
        (instr_side_exit_of_failBlock hfb) (hnbVal ▸ hedges.2 _ fb hins hfb))
  · -- `≤ 64`: `push_unique` branch
    simp only [lift, bind_ok] at hrun
    obtain ⟨out0, hloop0, hloop1⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨_, hinstrs⟩ := block_succs_loop0_spec hloop0
    obtain ⟨hmono1, hterms⟩ := block_succs_loop1_spec hloop1
    refine ⟨fun dst args hedge => ?_, fun ins fb hins hfb => ?_⟩
    · rw [hblkEq] at hts
      have hmemTs := term_succs_mem_of_jumpEdge hedge hts
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmemTs
      exact hterms j (Nat.zero_le _) hj _ (List.getElem?_eq_getElem hj)
        (hnbVal ▸ hedges.1 _ args hedge)
    · rw [hblkEq] at hinstrs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hins
      exact hmono1 fb (hinstrs k (Nat.zero_le _) hk _ fb (List.getElem?_eq_getElem hk)
        (instr_side_exit_of_failBlock hfb) (hnbVal ▸ hedges.2 _ fb hins hfb))

private theorem list_len_eq_filter_split {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

private theorem filter_range_len_eq {α : Type} (l : List α) (p : α → Bool) :
    ((List.range l.length).filter (fun r => match l[r]? with | some x => p x | none => false)).length =
    (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    simp only [List.getElem?_cons_zero]
    have hcomp : ((fun r => match (x :: xs)[r]? with | some y => p y | none => false) ∘ Nat.succ) =
        (fun r => match xs[r]? with | some y => p y | none => false) := by
      funext r; simp
    have h1 : (List.filter (fun r => match (x :: xs)[r]? with | some y => p y | none => false)
        (List.map Nat.succ (List.range xs.length))).length = (xs.filter p).length := by
      rw [List.filter_map, List.length_map, hcomp, ih]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.length_cons, h1, List.filter_cons]
    · simp [hp, h1]

/-- Constructive capacity bound `blk.instrs.val.length + 2 ≤ Usize.max` derived from
`SsaFuncCoreWf` (`uniqueDef`, `defsInBounds`, `valTypesBound`, `nonDefInstrsBound`). -/
theorem SsaFuncCoreWf.instrsLen_add_two_le_usizeMax {f : ssa.SsaFunction}
    (hcore : SsaFuncCoreWf f) {b : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) :
    blk.instrs.val.length + 2 ≤ Usize.max := by
  let pEmpty : ssa.SsaInstr → Bool := fun ins => (allInstrDests ins).isEmpty
  have hsplit := list_len_eq_filter_split blk.instrs.val pEmpty
  have hnonDef := hcore.nonDefInstrsBound b blk hblk
  let rows := (List.range blk.instrs.val.length).filter
    (fun r => match blk.instrs.val[r]? with | some ins => !pEmpty ins | none => false)
  have hrowsLen : rows.length = (blk.instrs.val.filter (fun ins => !pEmpty ins)).length := by
    dsimp only [rows]
    convert filter_range_len_eq blk.instrs.val (fun ins => !pEmpty ins)
    rename_i r
    cases blk.instrs.val[r]? <;> rfl
  let firstDef : Nat → Nat := fun r =>
    match blk.instrs.val[r]? with
    | some ins =>
      match allInstrDests ins with
      | v :: _ => v.val
      | [] => 0
    | none => 0
  have hmemInfo : ∀ r ∈ rows, ∃ ins v vs, blk.instrs.val[r]? = some ins ∧
      allInstrDests ins = v :: vs ∧ firstDef r = v.val ∧ v.val < f.val_types.val.length := by
    intro r hr
    obtain ⟨hmemR, hpred⟩ := List.mem_filter.mp hr
    have hrLt : r < blk.instrs.val.length := List.mem_range.mp hmemR
    have hinsAt : blk.instrs.val[r]? = some (blk.instrs.val[r]'hrLt) := List.getElem?_eq_getElem hrLt
    rw [hinsAt] at hpred
    cases hd : allInstrDests (blk.instrs.val[r]'hrLt) with
    | nil => simp [pEmpty, hd] at hpred
    | cons v vs =>
      have hsite : SsaDefSiteAt f v b (some r) :=
        ⟨blk, hblk, blk.instrs.val[r]'hrLt, hinsAt, hd ▸ List.mem_cons_self ..⟩
      refine ⟨blk.instrs.val[r]'hrLt, v, vs, hinsAt, hd, ?_, hcore.defsInBounds v b (some r) hsite⟩
      simp [firstDef, hinsAt, hd]
  have hnodupRows : rows.Nodup := (List.nodup_range).filter _
  have hnodupMap : (rows.map firstDef).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodupRows]
    intro r1 hr1 r2 hr2 hEq
    obtain ⟨ins1, v1, vs1, hins1, hd1, hf1, _⟩ := hmemInfo r1 hr1
    obtain ⟨ins2, v2, vs2, hins2, hd2, hf2, _⟩ := hmemInfo r2 hr2
    have hvEq : v1 = v2 := UScalar.eq_of_val_eq (hf1.symm.trans (hEq.trans hf2))
    subst hvEq
    have hs1 : SsaDefSiteAt f v1 b (some r1) := ⟨blk, hblk, ins1, hins1, hd1 ▸ List.mem_cons_self ..⟩
    have hs2 : SsaDefSiteAt f v1 b (some r2) := ⟨blk, hblk, ins2, hins2, hd2 ▸ List.mem_cons_self ..⟩
    exact Option.some.inj (hcore.uniqueDef v1 b (some r1) b (some r2) hs1 hs2).2
  have hsub : (rows.map firstDef).toFinset ⊆ (List.range f.val_types.val.length).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, _, _, _, hf, hlt⟩ := hmemInfo r hr
    rw [List.mem_range, hf]; exact hlt
  have hdefLe : (blk.instrs.val.filter (fun ins => !pEmpty ins)).length ≤ f.val_types.val.length := by
    rw [← hrowsLen, ← List.length_map (f := firstDef), ← List.toFinset_card_of_nodup hnodupMap]
    calc (rows.map firstDef).toFinset.card
        ≤ (List.range f.val_types.val.length).toFinset.card := Finset.card_le_card hsub
      _ = (List.range f.val_types.val.length).length := List.toFinset_card_of_nodup List.nodup_range
      _ = f.val_types.val.length := List.length_range
  have hvt := hcore.valTypesBound
  dsimp only [pEmpty] at hsplit hdefLe
  have hlt32 : blk.instrs.val.length + 2 < 2 ^ 32 := by omega
  have hmax32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  omega

private theorem vec_index_slice_ok {T : Type} (v : alloc.vec.Vec T) (k : Usize) (hk : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok (v.val[k.val]'hk) := by
  obtain ⟨x, hx, hxEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec v k hk)
  exact hxEq ▸ hx

private theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := x) (y := y) h)

private theorem usize_add_one_ok (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ z, x + 1#usize = ok z ∧ z.val = x.val + 1 := by
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 1#usize (by simpa using h)
  exact ⟨z, hz, by simpa using hv⟩

private theorem instr_side_exit_ok (ins : ssa.SsaInstr) :
    ∃ o, opt.ir.instr_side_exit ins = ok o := by
  cases ins <;> exact ⟨_, rfl⟩

private theorem term_succs_ok_of_noSwitch {tm : ssa.SsaTerm}
    (hns : match tm with | .Switch _ _ _ _ _ => False | _ => True) :
    ∃ ts, opt.ir.term_succs tm (alloc.vec.Vec.new ssa.BlockId) = ok ts ∧ ts.val.length ≤ 2 := by
  have hloop : ∀ (out : alloc.vec.Vec ssa.BlockId) (arms : alloc.vec.Vec (U32 × ssa.BlockId)) (k : Usize),
      out.val.length + (arms.val.length - k.val) ≤ Usize.max →
      ∃ ts, opt.ir.term_succs_loop out arms k = ok ts ∧
        ts.val.length = out.val.length + (arms.val.length - k.val) := by
    intro out arms k hcap
    have hgen : ∀ n (out : alloc.vec.Vec ssa.BlockId) (k : Usize),
        arms.val.length - k.val ≤ n →
        out.val.length + (arms.val.length - k.val) ≤ Usize.max →
        ∃ ts, opt.ir.term_succs_loop out arms k = ok ts ∧
          ts.val.length = out.val.length + (arms.val.length - k.val) := by
      intro n
      induction n with
      | zero =>
        intro out k hn _
        unfold opt.ir.term_succs_loop; rw [loop]
        have hnotLt : ¬ k < alloc.vec.Vec.len arms := by
          intro h; have : k.val < arms.val.length := h; omega
        simp [opt.ir.term_succs_loop.body, hnotLt]; omega
      | succ n ih =>
        intro out k hn hcap
        unfold opt.ir.term_succs_loop; rw [loop]
        by_cases hlt : k < alloc.vec.Vec.len arms
        · have hkLt : k.val < arms.val.length := hlt
          simp only [opt.ir.term_succs_loop.body, hlt, ↓reduceIte]
          have hv := vec_index_slice_ok arms k hkLt
          rcases hpair : arms.val[k.val]'hkLt with ⟨tag, bi⟩
          rw [hpair] at hv
          obtain ⟨out1, hout1, hout1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec out bi (by omega))
          have hk1Le : k.val + 1 ≤ Usize.max := by have := arms.property; omega
          obtain ⟨k1, hk1, hk1Val⟩ := usize_add_one_ok k hk1Le
          simp only [hv, bind_ok, hk1]
          obtain ⟨ts, hts, hlen⟩ := ih out1 k1 (by omega) (by simp [hout1Val]; omega)
          exact ⟨ts, by simpa [opt.ir.term_succs_loop, opt.ir.term_succs_loop.body, hout1] using hts, by simp [hout1Val] at hlen; omega⟩
        · have hnotLt : ¬ k.val < arms.val.length := hlt
          simp [opt.ir.term_succs_loop.body, hlt]; omega
    exact hgen (arms.val.length - k.val) out k (Nat.le_refl _) hcap
  cases tm with
  | Switch _ _ _ _ _ => exact False.elim hns
  | Return _ | TailCallDirect _ _ | Raise _ _ | Unreachable | TailCallApply _ _ _ | TailCallFun _ _ | TailCallBif _ _ _ =>
    unfold opt.ir.term_succs
    simp only [opt.ir.term_arms, bind_ok]
    obtain ⟨ts, hts, hlen⟩ := hloop (alloc.vec.Vec.new ssa.BlockId) (alloc.vec.Vec.new (U32 × ssa.BlockId)) 0#usize
      (by simp [alloc.vec.Vec.new])
    exact ⟨ts, hts, by change ts.val.length = 0 + (0 - 0) at hlen; omega⟩
  | Jump target _ =>
    unfold opt.ir.term_succs
    simp only [opt.ir.term_arms]
    obtain ⟨a1, ha1, ha1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_JUMP, target)
        (by simp [alloc.vec.Vec.new]; scalar_tac))
    simp only [ha1, bind_ok]
    obtain ⟨ts, hts, hlen⟩ := hloop (alloc.vec.Vec.new ssa.BlockId) a1 0#usize
      (by simp [alloc.vec.Vec.new, ha1Val]; scalar_tac)
    exact ⟨ts, hts, by simp [alloc.vec.Vec.new, ha1Val] at hlen; omega⟩
  | Branch _ then_bb _ else_bb _ =>
    unfold opt.ir.term_succs
    simp only [opt.ir.term_arms]
    obtain ⟨a1, ha1, ha1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_THEN, then_bb)
        (by simp [alloc.vec.Vec.new]; scalar_tac))
    simp only [ha1, bind_ok]
    obtain ⟨a2, ha2, ha2Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec a1 (opt.ir.ARM_ELSE, else_bb)
        (by simp [ha1Val, alloc.vec.Vec.new]; scalar_tac))
    simp only [ha2, bind_ok]
    obtain ⟨ts, hts, hlen⟩ := hloop (alloc.vec.Vec.new ssa.BlockId) a2 0#usize
      (by simp [alloc.vec.Vec.new, ha2Val, ha1Val]; scalar_tac)
    exact ⟨ts, hts, by simp [alloc.vec.Vec.new, ha2Val, ha1Val] at hlen; omega⟩

private theorem push_unique_loop_ok (v : alloc.vec.Vec U32) (x : U32) (k : Usize) (found : Bool) :
    ∃ b, opt.cfg.push_unique_loop v x k found = ok b := by
  have hgen : ∀ n (k : Usize) (found : Bool), v.val.length - k.val ≤ n →
      ∃ b, opt.cfg.push_unique_loop v x k found = ok b := by
    intro n
    induction n with
    | zero =>
      intro k found hn
      unfold opt.cfg.push_unique_loop
      rw [loop]
      have hnotLt : ¬ k < alloc.vec.Vec.len v := by
        intro h; have : k.val < v.val.length := h; omega
      simp [opt.cfg.push_unique_loop.body, hnotLt]
    | succ n ih =>
      intro k found hn
      unfold opt.cfg.push_unique_loop
      rw [loop]
      by_cases hlt : k < alloc.vec.Vec.len v
      · have hkLt : k.val < v.val.length := hlt
        simp only [opt.cfg.push_unique_loop.body, hlt, ↓reduceIte]
        have helem := vec_index_slice_ok v k hkLt
        simp only [helem, bind_ok]
        have hk1Le : k.val + 1 ≤ Usize.max := by
          have := v.property; omega
        obtain ⟨k1, hk1, hk1Val⟩ := usize_add_one_ok k hk1Le
        split <;> simp only [bind_ok, hk1]
        · exact ih k1 true (by omega)
        · exact ih k1 found (by omega)
      · simp [opt.cfg.push_unique_loop.body, hlt]
  exact hgen (v.val.length - k.val) k found (Nat.le_refl _)

private theorem push_unique_ok (v : alloc.vec.Vec U32) (x : U32)
    (hlt : v.val.length < Usize.max) :
    ∃ v', opt.cfg.push_unique v x = ok v' ∧ v'.val.length ≤ v.val.length + 1 := by
  unfold opt.cfg.push_unique
  obtain ⟨found, hfound⟩ := push_unique_loop_ok v x 0#usize false
  simp only [hfound, bind_ok]
  cases found with
  | true => exact ⟨v, rfl, by omega⟩
  | false =>
    obtain ⟨v', hv', hv'Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec v x (by scalar_tac))
    exact ⟨v', hv', by simp [hv'Val]⟩

private theorem block_succs_loop0_ok (v : alloc.vec.Vec ssa.SsaInstr) (nb : U32)
    (out : alloc.vec.Vec U32) (i : Usize)
    (hcap : out.val.length + (v.val.length - i.val) ≤ Usize.max) :
    ∃ out', opt.cfg.block_succs_loop0 v out nb i = ok out' ∧
      out'.val.length ≤ out.val.length + (v.val.length - i.val) := by
  have hgen : ∀ n (out : alloc.vec.Vec U32) (i : Usize),
      v.val.length - i.val ≤ n →
      out.val.length + (v.val.length - i.val) ≤ Usize.max →
      ∃ out', opt.cfg.block_succs_loop0 v out nb i = ok out' ∧
        out'.val.length ≤ out.val.length + (v.val.length - i.val) := by
    intro n
    induction n with
    | zero =>
      intro out i hn _
      unfold opt.cfg.block_succs_loop0; rw [loop]
      have hnotLt : ¬ i < alloc.vec.Vec.len v := by intro h; have : i.val < v.val.length := h; omega
      simp [opt.cfg.block_succs_loop0.body, hnotLt]
    | succ n ih =>
      intro out i hn hcap
      unfold opt.cfg.block_succs_loop0; rw [loop]
      by_cases hlt : i < alloc.vec.Vec.len v
      · have hiLt : i.val < v.val.length := hlt
        simp only [opt.cfg.block_succs_loop0.body, hlt, ↓reduceIte]
        have hsi := vec_index_slice_ok v i hiLt
        simp only [hsi, bind_ok]
        obtain ⟨o, ho⟩ := instr_side_exit_ok (v.val[i.val]'hiLt)
        simp only [ho, bind_ok]
        have hi1Le : i.val + 1 ≤ Usize.max := by have := v.property; omega
        obtain ⟨i2, hi2, hi2Val⟩ := usize_add_one_ok i hi1Le
        cases o with
        | none =>
          simp only [bind_ok, hi2]
          obtain ⟨out', hout', hlen'⟩ := ih out i2 (by omega) (by omega)
          exact ⟨out', hout', by omega⟩
        | some t =>
          by_cases htn : t < nb
          · simp only [htn, ↓reduceIte]
            obtain ⟨out1, hout1, hout1Len⟩ := push_unique_ok out t (by omega)
            simp only [hout1, bind_ok, hi2]
            obtain ⟨out', hout', hlen'⟩ := ih out1 i2 (by omega) (by omega)
            exact ⟨out', hout', by omega⟩
          · simp only [htn, ↓reduceIte, bind_ok, hi2]
            obtain ⟨out', hout', hlen'⟩ := ih out i2 (by omega) (by omega)
            exact ⟨out', hout', by omega⟩
      · simp [opt.cfg.block_succs_loop0.body, hlt]
  exact hgen (v.val.length - i.val) out i (Nat.le_refl _) hcap

private theorem block_succs_loop1_ok (ts : alloc.vec.Vec ssa.BlockId) (nb : U32)
    (out : alloc.vec.Vec U32) (k : Usize)
    (hcap : out.val.length + (ts.val.length - k.val) ≤ Usize.max) :
    ∃ out', opt.cfg.block_succs_loop1 ts out nb k = ok out' := by
  have hgen : ∀ n (out : alloc.vec.Vec U32) (k : Usize),
      ts.val.length - k.val ≤ n →
      out.val.length + (ts.val.length - k.val) ≤ Usize.max →
      ∃ out', opt.cfg.block_succs_loop1 ts out nb k = ok out' := by
    intro n
    induction n with
    | zero =>
      intro out k hn _
      unfold opt.cfg.block_succs_loop1; rw [loop]
      have hnotLt : ¬ k < alloc.vec.Vec.len ts := by intro h; have : k.val < ts.val.length := h; omega
      simp [opt.cfg.block_succs_loop1.body, hnotLt]
    | succ n ih =>
      intro out k hn hcap
      unfold opt.cfg.block_succs_loop1; rw [loop]
      by_cases hlt : k < alloc.vec.Vec.len ts
      · have hkLt : k.val < ts.val.length := hlt
        simp only [opt.cfg.block_succs_loop1.body, hlt, ↓reduceIte]
        have hbi := vec_index_slice_ok ts k hkLt
        simp only [hbi, bind_ok]
        set bi := ts.val[k.val]'hkLt
        have houtStep : ∃ out1, (if bi < nb then opt.cfg.push_unique out bi else ok out) = ok out1 ∧
            out1.val.length ≤ out.val.length + 1 := by
          by_cases hbn : bi < nb
          · simp only [hbn, ↓reduceIte]; exact push_unique_ok out bi (by omega)
          · simp only [hbn, ↓reduceIte]; exact ⟨out, rfl, by omega⟩
        obtain ⟨out1, hout1, hout1Len⟩ := houtStep
        simp only [hout1, bind_ok]
        have hk1Le : k.val + 1 ≤ Usize.max := by have := ts.property; omega
        obtain ⟨k1, hk1, hk1Val⟩ := usize_add_one_ok k hk1Le
        simp only [hk1, bind_ok]
        exact ih out1 k1 (by omega) (by omega)
      · simp [opt.cfg.block_succs_loop1.body, hlt]
  exact hgen (ts.val.length - k.val) out k (Nat.le_refl _) hcap

private theorem dedup_push_ok (d : opt.cfg.Dedup) (out : alloc.vec.Vec U32) (x : U32)
    (hx : x.val < d.mark.val.length) (hcap : out.val.length < Usize.max) :
    ∃ d' out', opt.cfg.Dedup.push d out x = ok (d', out') ∧
      d'.mark.val.length = d.mark.val.length ∧ out'.val.length ≤ out.val.length + 1 := by
  unfold opt.cfg.Dedup.push
  simp only [lift, bind_ok]
  have hcastVal : (UScalar.cast .Usize x).val = x.val := cast_usize x
  have hm := vec_index_slice_ok d.mark (UScalar.cast .Usize x) (hcastVal ▸ hx)
  simp only [hm, bind_ok]
  set m := d.mark.val[(UScalar.cast .Usize x).val]'(hcastVal ▸ hx)
  cases hne : (m != d.stamp) with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨⟨v0, sback⟩, hmut, _, hsback⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (Slice.index_mut_usize_spec d.mark.slice (UScalar.cast .Usize x) (hcastVal ▸ hx))
    have hmut' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) d.mark (UScalar.cast .Usize x) =
        ok (v0, fun o' => { slice := sback o' }) := by
      simp only [alloc.vec.Vec.index_mut, hmut]
      simp [Bind.bind, Pure.pure]
    simp only [hmut', bind_ok]
    obtain ⟨v1, hv1, hv1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec out x (by scalar_tac))
    simp only [hv1, bind_ok]
    exact ⟨{ d with mark := { slice := sback d.stamp } }, v1, rfl,
      by change (sback d.stamp).val.length = d.mark.val.length; rw [hsback, Slice.set_val_eq, List.length_set]; rfl,
      by simp [hv1Val]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨d, out, rfl, rfl, by omega⟩

private theorem push_block_succs_loop_ok (nb : U32) (blk : ssa.SsaBlock)
    (d : opt.cfg.Dedup) (out : alloc.vec.Vec U32) (i : Usize)
    (hmark : d.mark.val.length = nb.val)
    (hcap : out.val.length + (blk.instrs.val.length - i.val) + 2 ≤ Usize.max) :
    ∃ d' out', opt.cfg.push_block_succs_loop d out nb blk i = ok (d', out', blk.term) ∧
      d'.mark.val.length = nb.val ∧ out'.val.length ≤ out.val.length + (blk.instrs.val.length - i.val) := by
  have hgen : ∀ n (d : opt.cfg.Dedup) (out : alloc.vec.Vec U32) (i : Usize),
      blk.instrs.val.length - i.val ≤ n →
      d.mark.val.length = nb.val →
      out.val.length + (blk.instrs.val.length - i.val) + 2 ≤ Usize.max →
      ∃ d' out', opt.cfg.push_block_succs_loop d out nb blk i = ok (d', out', blk.term) ∧
        d'.mark.val.length = nb.val ∧ out'.val.length ≤ out.val.length + (blk.instrs.val.length - i.val) := by
    intro n
    induction n with
    | zero =>
      intro d out i hn hmark _
      unfold opt.cfg.push_block_succs_loop; rw [loop]
      have hnotLt : ¬ i < alloc.vec.Vec.len blk.instrs := by
        intro h; have : i.val < blk.instrs.val.length := h; omega
      simp [opt.cfg.push_block_succs_loop.body, hnotLt, hmark]
    | succ n ih =>
      intro d out i hn hmark hcap
      unfold opt.cfg.push_block_succs_loop; rw [loop]
      by_cases hlt : i < alloc.vec.Vec.len blk.instrs
      · have hiLt : i.val < blk.instrs.val.length := hlt
        simp only [opt.cfg.push_block_succs_loop.body, hlt, ↓reduceIte]
        have hsi := vec_index_slice_ok blk.instrs i hiLt
        simp only [hsi, bind_ok]
        obtain ⟨o, ho⟩ := instr_side_exit_ok (blk.instrs.val[i.val]'hiLt)
        simp only [ho, bind_ok]
        have hi1Le : i.val + 1 ≤ Usize.max := by have := blk.instrs.property; omega
        obtain ⟨i2, hi2, hi2Val⟩ := usize_add_one_ok i hi1Le
        cases o with
        | none =>
          simp only [bind_ok, hi2]
          obtain ⟨d', out', hrec, hml', hol'⟩ := ih d out i2 (by omega) hmark (by omega)
          exact ⟨d', out', by simpa [opt.cfg.push_block_succs_loop, opt.cfg.push_block_succs_loop.body] using hrec, hml', by omega⟩
        | some t =>
          by_cases htn : t < nb
          · simp only [htn, ↓reduceIte]
            have htLt : t.val < d.mark.val.length := by have : t.val < nb.val := htn; omega
            obtain ⟨d1, out1, hpush, hml1, hol1⟩ := dedup_push_ok d out t htLt (by omega)
            simp only [hpush, bind_ok, hi2]
            obtain ⟨d', out', hrec, hml', hol'⟩ := ih d1 out1 i2 (by omega) (hml1.trans hmark) (by omega)
            exact ⟨d', out', by simpa [opt.cfg.push_block_succs_loop, opt.cfg.push_block_succs_loop.body] using hrec, hml', by omega⟩
          · simp only [htn, ↓reduceIte, bind_ok, hi2]
            obtain ⟨d', out', hrec, hml', hol'⟩ := ih d out i2 (by omega) hmark (by omega)
            exact ⟨d', out', by simpa [opt.cfg.push_block_succs_loop, opt.cfg.push_block_succs_loop.body] using hrec, hml', by omega⟩
      · simp [opt.cfg.push_block_succs_loop.body, hlt, hmark]
  exact hgen (blk.instrs.val.length - i.val) d out i (Nat.le_refl _) hmark hcap

private theorem push_term_succs_ok (tm : ssa.SsaTerm) (nb : U32)
    (d : opt.cfg.Dedup) (out : alloc.vec.Vec U32)
    (hns : match tm with | .Switch _ _ _ _ _ => False | _ => True)
    (hmark : d.mark.val.length = nb.val)
    (hcap : out.val.length + 2 ≤ Usize.max) :
    ∃ d' out', opt.cfg.push_term_succs tm nb d out = ok (d', out') := by
  cases tm with
  | Switch _ _ _ _ _ => exact False.elim hns
  | Return _ | TailCallDirect _ _ | Raise _ _ | Unreachable | TailCallApply _ _ _ | TailCallFun _ _ | TailCallBif _ _ _ =>
    exact ⟨d, out, rfl⟩
  | Jump target _ =>
    unfold opt.cfg.push_term_succs
    by_cases ht : target < nb
    · simp only [ht, ↓reduceIte]
      have htLt : target.val < d.mark.val.length := by have : target.val < nb.val := ht; omega
      obtain ⟨d', out', hpush, _, _⟩ := dedup_push_ok d out target htLt (by omega)
      exact ⟨d', out', hpush⟩
    · simp only [ht, ↓reduceIte]; exact ⟨d, out, rfl⟩
  | Branch _ then_bb _ else_bb _ =>
    unfold opt.cfg.push_term_succs
    have h1 : ∃ d1 out1, (if then_bb < nb then opt.cfg.Dedup.push d out then_bb else ok (d, out)) = ok (d1, out1) ∧
        d1.mark.val.length = nb.val ∧ out1.val.length ≤ out.val.length + 1 := by
      by_cases ht : then_bb < nb
      · simp only [ht, ↓reduceIte]
        have htLt : then_bb.val < d.mark.val.length := by have : then_bb.val < nb.val := ht; omega
        obtain ⟨d1, out1, hpush, hml, hol⟩ := dedup_push_ok d out then_bb htLt (by omega)
        exact ⟨d1, out1, hpush, hml.trans hmark, hol⟩
      · simp only [ht, ↓reduceIte]; exact ⟨d, out, rfl, hmark, by omega⟩
    obtain ⟨d1, out1, h1Eq, hml1, hol1⟩ := h1
    simp only [h1Eq, bind_ok]
    by_cases he : else_bb < nb
    · simp only [he, ↓reduceIte]
      have heLt : else_bb.val < d1.mark.val.length := by have : else_bb.val < nb.val := he; omega
      obtain ⟨d2, out2, hpush, _, _⟩ := dedup_push_ok d1 out1 else_bb heLt (by omega)
      exact ⟨d2, out2, hpush⟩
    · simp only [he, ↓reduceIte]; exact ⟨d1, out1, rfl⟩

/-- **Front A-18 Goal 1 (`block_succs_ok_of_coreWf`):**
Constructive totality of `opt.cfg.block_succs f bU` directly from `SsaFuncCoreWf f`, covering
BOTH the `≤ 64` (`push_unique`) branch and the `> 64` (`Dedup` / `block_succs_dedup`) branch,
eliminating per-step `hsuccOk` premises across `HoistChain`! -/
theorem block_succs_ok_of_coreWf {f : ssa.SsaFunction} {bU : Usize} {blk : ssa.SsaBlock}
    (hcore : SsaFuncCoreWf f)
    (hblk : f.blocks.val[bU.val]? = some blk) :
    ∃ succ, opt.cfg.block_succs f bU = ok succ := by
  have hbLt : bU.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  have hblkAt : f.blocks.val[bU.val]'hbLt = blk :=
    Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
  have hlenCap := hcore.instrsLen_add_two_le_usizeMax hblk
  unfold opt.cfg.block_succs
  have hidx := vec_index_slice_ok f.blocks bU hbLt
  rw [hblkAt] at hidx
  simp only [hidx, bind_ok]
  obtain ⟨ts, hts, htsLen⟩ := term_succs_ok_of_noSwitch (hcore.noSwitch bU.val blk hblk)
  simp only [hts, bind_ok]
  obtain ⟨i2, hi2, hi2Val⟩ := usize_add_ok (alloc.vec.Vec.len ts) (alloc.vec.Vec.len blk.instrs) (by
      change ts.val.length + blk.instrs.val.length ≤ Usize.max; omega)
  simp only [hi2, bind_ok]
  have hnbVal : (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)).val = f.blocks.val.length := by
    have hlt32 : f.blocks.val.length < 2 ^ 32 := hcore.blocksBound
    simpa [alloc.vec.Vec.len, UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
  by_cases hgt : i2 > 64#usize
  · simp only [hgt, ↓reduceIte]
    unfold opt.cfg.Dedup.new
    obtain ⟨mark, hmark, hmarkVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (alloc.vec.Vec.len f.blocks) opt.cfg.NONE rfl)
    simp only [hmark, bind_ok]
    unfold opt.cfg.block_succs_dedup
    unfold opt.cfg.Dedup.next_list
    obtain ⟨s1, hs1, hs1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    have h01 : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
      have : s1 = 1#u32 := UScalar.eq_of_val_eq (by simpa using hs1Val)
      exact this ▸ hs1
    have h1Ne : (1#u32 : U32) ≠ opt.cfg.NONE := by
      intro hc; have : (1#u32 : U32).val = opt.cfg.NONE.val := congrArg UScalar.val hc
      have hmax : U32.rMax = 4294967295 := rfl
      simp [opt.cfg.NONE, core.num.U32.MAX, hmax] at this
    simp only [h01, bind_ok, h1Ne, ↓reduceIte]
    unfold opt.cfg.push_block_succs
    simp only [lift, bind_ok, hidx]
    have hmarkNb : mark.val.length = (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)).val := by
      rw [hmarkVal, List.resize_length, hnbVal]; rfl
    obtain ⟨d1, out1, hloop, hml1, hol1⟩ := push_block_succs_loop_ok
      (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)) blk
      { mark := mark, stamp := 1#u32 } (alloc.vec.Vec.new U32) 0#usize
      hmarkNb (by simp [alloc.vec.Vec.new]; omega)
    rw [hloop]; simp only [bind_ok]
    obtain ⟨d2, out2, htm⟩ := push_term_succs_ok blk.term
      (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)) d1 out1
      (hcore.noSwitch bU.val blk hblk) hml1 (by simp [alloc.vec.Vec.new] at hol1; omega)
    exact ⟨out2, by simp [htm]⟩
  · simp only [hgt, ↓reduceIte, lift, bind_ok]
    obtain ⟨out0, hloop0, hout0Len⟩ := block_succs_loop0_ok blk.instrs
      (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)) (alloc.vec.Vec.new U32) 0#usize
      (by simp [alloc.vec.Vec.new])
    simp only [hloop0, bind_ok]
    obtain ⟨out1, hloop1⟩ := block_succs_loop1_ok ts
      (UScalar.cast .U32 (alloc.vec.Vec.len f.blocks)) out0 0#usize
      (by simp [alloc.vec.Vec.new] at hout0Len; omega)
    exact ⟨out1, hloop1⟩

/-- Lift `SsaFuncCoreWf f` directly to full `SsaFuncStaticWf f` (ZERO `hsuccOk` premise,
discharged constructively via `block_succs_ok_of_coreWf`). -/
theorem SsaFuncCoreWf.toStaticWf {f : ssa.SsaFunction}
    (hcore : SsaFuncCoreWf f) :
    SsaFuncStaticWf f where
  blocksBound := hcore.blocksBound
  uniqueDef := hcore.uniqueDef
  defsInBounds := hcore.defsInBounds
  bsStartMatchTypes := fun b blk row dsts args fail res param hblk hins hdst harg => by
    obtain ⟨hr, hp⟩ := hcore.bsStartMatchTypes b blk row dsts args fail res param hblk hins hdst harg
    exact hr.trans hp.symm
  usesInBounds := hcore.usesInBounds
  cfgSuccsComplete := fun bU blk hblk => by
    obtain ⟨succ, hsucc⟩ := block_succs_ok_of_coreWf hcore hblk
    obtain ⟨ht, hf⟩ := block_succs_complete_of_ok hcore.blocksBound hblk (hcore.edgesInBounds bU.val blk hblk) hsucc
    exact ⟨fun dst args hedge => ⟨succ, hsucc, ht dst args hedge⟩,
      fun ins fb hins hfb => ⟨succ, hsucc, hf ins fb hins hfb⟩⟩

/-! ### 3. Single-Step `Hoist` Preservation of `SsaFuncCoreWf` & `HoistChain` Propagation -/

private theorem vec_push_of_lt {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlt : v.val.length < Usize.max) :
    ∃ out, alloc.vec.Vec.push v x = ok out ∧ out.val = v.val ++ [x] := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨out, hout, hval⟩

private theorem vec_push_of_len {α : Type} {v1 v2 out1 : alloc.vec.Vec α} {x1 x2 : α}
    (hlen : v2.val.length = v1.val.length)
    (h1 : alloc.vec.Vec.push v1 x1 = ok out1) :
    ∃ out2, alloc.vec.Vec.push v2 x2 = ok out2 ∧ out2.val = v2.val ++ [x2] := by
  have hle : out1.val.length ≤ Usize.max := out1.property
  rw [push_ok _ _ _ h1, List.length_append, List.length_singleton] at hle
  exact vec_push_of_lt v2 x2 (by omega)

private theorem push_all_of_len {s1 s2 : Slice ssa.ValId} {b1 b2 a1 : alloc.vec.Vec ssa.ValId}
    (hsLen : s2.val.length = s1.val.length) (hbLen : b2.val.length = b1.val.length)
    (h1 : opt.ir.push_all s1 b1 = ok a1) :
    ∃ a2, opt.ir.push_all s2 b2 = ok a2 ∧ a2.val = b2.val ++ s2.val := by
  have ha1Eq := FactOperands.append_uses h1
  have hmax : b1.val.length + s1.val.length ≤ Usize.max := by
    have := a1.property
    rw [ha1Eq, List.length_append] at this
    exact this
  have hloop : ∀ (n : Nat) (k : Usize) (cur : alloc.vec.Vec ssa.ValId),
      s2.val.length - k.val = n →
      k.val ≤ s2.val.length →
      cur.val.length + (s2.val.length - k.val) ≤ Usize.max →
      ∃ out, opt.ir.push_all_loop s2 cur k = ok out ∧ out.val = cur.val ++ s2.val.drop k.val := by
    intro n
    induction n with
    | zero =>
      intro k cur hn hkle _
      have hge : s2.val.length ≤ k.val := by omega
      refine ⟨cur, ?_, by simp [List.drop_eq_nil_of_le hge]⟩
      unfold opt.ir.push_all_loop
      rw [loop]
      simp only [opt.ir.push_all_loop.body]
      have hnotLt : ¬ (k < s2.len) := by
        intro h; have : k.val < s2.val.length := by scalar_tac
        omega
      simp [hnotLt]
    | succ m ih =>
      intro k cur hn hkle hbound
      have hkLt : k.val < s2.val.length := by omega
      have hpushLt : cur.val.length < Usize.max := by omega
      have hk1Le : k.val + 1 ≤ Usize.max := by
        have := s2.property; omega
      obtain ⟨cur1, hcur1, hcur1Val⟩ := vec_push_of_lt cur (s2.val[k.val]'hkLt) hpushLt
      have hk1Ex : ∃ k1 : Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
        obtain ⟨k1, hk1, hk1v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        exact ⟨k1, hk1, by simpa using hk1v⟩
      obtain ⟨k1, hk1, hk1Val⟩ := hk1Ex
      have hidx : Slice.index_usize s2 k = ok (s2.val[k.val]'hkLt) := by
        simp [Slice.index_usize, hkLt]
      obtain ⟨out, hout, houtVal⟩ := ih k1 cur1 (by omega) (by omega)
        (by rw [hcur1Val, List.length_append, List.length_singleton]; omega)
      refine ⟨out, ?_, ?_⟩
      · unfold opt.ir.push_all_loop
        rw [loop]
        simp only [opt.ir.push_all_loop.body]
        have hltU : k < s2.len := by scalar_tac
        simp only [hltU, ↓reduceIte, hidx, bind_ok, hcur1, hk1]
        exact hout
      · rw [houtVal, hcur1Val, hk1Val, List.append_assoc, List.singleton_append,
          ← List.drop_eq_getElem_cons hkLt]
  simpa using hloop s2.val.length 0#usize b2 (by simp) (Nat.zero_le _) (by simp; omega)

private theorem r_all_val {s s1 : Slice ssa.ValId} {table : Slice ssa.ValId}
    (hrun : opt.ir.r_all s table = ok s1) :
    s1.val = s.val.map (fun id => table.val[id.val]?.getD id) := by
  have := RewriteSubst.operand_rows hrun
  exact this

private theorem instr_subst_uses_preserves {ins ins' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (hsub : opt.ir.instr_subst_uses ins table = ok ins') :
    allInstrDests ins' = allInstrDests ins ∧
    (∀ fb, InstrFailBlock ins' fb ↔ InstrFailBlock ins fb) ∧
    (∀ dsts' args' fail', ins' = .Prim dsts' .BsStartMatch args' (some fail') →
      ∃ args, ins = .Prim dsts' .BsStartMatch args (some fail') ∧
        args'.val = args.val.map (fun u => table.val[u.val]?.getD u)) ∧
    (∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.instr_uses ins' (alloc.vec.Vec.new ssa.ValId) = ok us' ∧
        us'.val = us.val.map (fun u => table.val[u.val]?.getD u)) := by
  let f : ssa.ValId → ssa.ValId := fun u => table.val[u.val]?.getD u
  have hr : ∀ x y, opt.ir.r x table = ok y → y = f x := fun x y h =>
    Result.ok_injective (h.symm.trans (RewriteSubst.lookup table x))
  have h1use : ∀ (x x' : ssa.ValId) (us : alloc.vec.Vec ssa.ValId),
      x' = f x →
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok us →
      ∃ us', alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x' = ok us' ∧ us'.val = us.val.map f := by
    intro x x' us hx hu
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := x') rfl hu
    exact ⟨us', hu', by rw [hu'Val, push_ok _ _ _ hu, hx]; simp [alloc.vec.Vec.new, f]⟩
  have h2use : ∀ (x y x' y' : ssa.ValId) (us : alloc.vec.Vec ssa.ValId),
      x' = f x → y' = f y →
      (do let o1 ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x; alloc.vec.Vec.push o1 y) = ok us →
      ∃ us', (do let o1 ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x'; alloc.vec.Vec.push o1 y') = ok us' ∧
        us'.val = us.val.map f := by
    intro x y x' y' us hx hy hu
    obtain ⟨o1, ho1, ho2⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := x') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := y')
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    exact ⟨us', by simp [ho1', hu'], by
      rw [hu'Val, ho1'Val, push_ok _ _ _ ho2, push_ok _ _ _ ho1, hx, hy]
      simp [alloc.vec.Vec.new, f]⟩
  have hvecUse : ∀ (args args' : Specret.Values) (us : alloc.vec.Vec ssa.ValId),
      args'.val = args.val.map f →
      opt.ir.push_all args.deref (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.push_all args'.deref (alloc.vec.Vec.new ssa.ValId) = ok us' ∧ us'.val = us.val.map f := by
    intro args args' us hargs hu
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := args'.deref) (b2 := alloc.vec.Vec.new ssa.ValId)
      (by simp [BeamcProofs.Ssa.deref_val, hargs]) rfl hu
    exact ⟨us', hu', by
      rw [hu'Val, FactOperands.append_uses hu]
      simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]⟩
  cases ins with
  | ConstSmall _ _ | ConstAtom _ _ | ConstNil _ | ConstFloatBits _ _
  | RecvPeek _ _ | RecvRemove | RedsCheck _ | HeapCheck _ | Line _ | ConstLiteral _ _ =>
    simp only [opt.ir.instr_subst_uses] at hsub
    have hEq := Result.ok_injective hsub
    subst hEq
    refine ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h), fun us hu => ?_⟩
    simp only [opt.ir.instr_uses] at hu ⊢
    have hus := Result.ok_injective hu
    subst hus
    exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
  | BoxI64 d s | UnboxI64 d s _ | TupleGet d s _ | ConsHead d s | ConsTail d s =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨s', hs', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h),
      fun us hu => h1use s s' us (hr s s' hs') hu⟩
  | Add d a b o | Sub d a b o | Mul d a b o =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨a', ha', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨b', hb', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact ⟨rfl, fun _ => by cases o <;> simp [InstrFailBlock], (fun _ _ _ h => by cases h),
      fun us hu => h2use a b a' b' us (hr a a' ha') (hr b b' hb') hu⟩
  | IntDiv d a b _ | IntRem d a b _
  | CmpEq d a b | CmpLt d a b | MakeCons d a b | Send d a b _ =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨a', ha', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨b', hb', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact ⟨rfl, fun _ => by simp [InstrFailBlock], (fun _ _ _ h => by cases h),
      fun us hu => h2use a b a' b' us (hr a a' ha') (hr b b' hb') hu⟩
  | RecvWait ot o =>
    cases ot with
    | none =>
      simp only [opt.ir.instr_subst_uses] at hsub
      cases Result.ok_injective hsub
      refine ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h), fun us hu => ?_⟩
      simp only [opt.ir.instr_uses] at hu ⊢
      cases Result.ok_injective hu
      exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
    | some t =>
      simp only [opt.ir.instr_subst_uses] at hsub
      obtain ⟨t', ht', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      exact ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h),
        fun us hu => h1use t t' us (hr t t' ht') hu⟩
  | MakeTuple d args _ | CallDirect d _ args _ | CallBif d _ _ args _ | MakeFun d _ args =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    exact ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h),
      fun us hu => hvecUse args { slice := s1 } us hargs hu⟩
  | CallApply d m fn args _ =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨m', hm', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h), fun us hu => ?_⟩
    simp only [opt.ir.instr_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := m') rfl ho1
    obtain ⟨o2', ho2', ho2'Val⟩ := vec_push_of_len (x2 := fn')
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho2'Val, ho1'Val, push_ok _ _ _ ho2, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, ho2'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho2, push_ok _ _ _ ho1,
      hr m m' hm', hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]
  | CallFun d fn args _ =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨rfl, fun _ => Iff.rfl, (fun _ _ _ h => by cases h), fun us hu => ?_⟩
    simp only [opt.ir.instr_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := fn') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', hu'], ?_⟩
    rw [hu'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho1, hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]
  | Prim dsts op args ofail =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨rfl, fun _ => by cases ofail <;> simp [InstrFailBlock], fun dsts' args' fail' hEq => ?_,
      fun us hu => hvecUse args _ us hargs hu⟩
    cases hEq
    exact ⟨args, rfl, hargs⟩

private theorem term_subst_cases_preserves {cases_ cases' : alloc.vec.Vec ssa.SwitchCase}
    {table : Slice ssa.ValId} {k : Usize}
    (hrun : opt.ir.term_subst_uses_loop table cases_ k = ok cases') :
    cases'.val.length = cases_.val.length ∧
    ∀ j, k.val ≤ j → j < cases_.val.length →
      ∀ sc sc', cases_.val[j]? = some sc → cases'.val[j]? = some sc' →
        sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u) := by
  unfold opt.ir.term_subst_uses_loop at hrun
  refine loop_partial _
    (fun st : alloc.vec.Vec ssa.SwitchCase × Usize =>
      st.1.val.length = cases_.val.length ∧
      (∀ j, st.2.val ≤ j → j < cases_.val.length → st.1.val[j]? = cases_.val[j]?) ∧
      (∀ j, k.val ≤ j → j < st.2.val →
        ∀ sc sc', cases_.val[j]? = some sc → st.1.val[j]? = some sc' →
          sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u)))
    (fun res =>
      res.val.length = cases_.val.length ∧
      ∀ j, k.val ≤ j → j < cases_.val.length →
        ∀ sc sc', cases_.val[j]? = some sc → res.val[j]? = some sc' →
          sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u))
    ?_ (cases_, k) ⟨rfl, fun _ _ _ => rfl, fun _ h1 h2 => by dsimp only at h2; omega⟩ cases' hrun
  rintro ⟨cur, i⟩ ⟨hlen, hafter, hbefore⟩
  dsimp only at hlen hafter hbefore
  constructor
  · intro res hstop
    simp only [opt.ir.term_subst_uses_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : cases_.val.length ≤ i.val := by rw [← hlen]; scalar_tac
      exact ⟨hlen, fun j h1 h2 => hbefore j h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨cur', i'⟩ hstep
    simp only [opt.ir.term_subst_uses_loop.body, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨⟨sc, back⟩, hmut, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨s1, hs1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨i1, hi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hiEq := add1_ok _ _ hi1
      obtain ⟨hread, hback⟩ := Specret.open_row hmut
      have hiLt : i.val < cases_.val.length := by rw [← hlen]; scalar_tac
      have hscAt : cases_.val[i.val]? = some sc := (hafter i.val (Nat.le_refl _) hiLt).symm.trans hread
      have hbackVal : (back { sc with args := { slice := s1 } }).val =
          cur.val.set i.val { sc with args := { slice := s1 } } := by
        have h1 := congrArg (fun v : alloc.vec.Vec ssa.SwitchCase => v.val)
          (congrFun hback { sc with args := { slice := s1 } })
        simpa [alloc.vec.Vec.set_val_eq] using h1
      have hargsMap : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val =
          sc.args.val.map (fun u => table.val[u.val]?.getD u) := r_all_val hs1
      dsimp only
      refine ⟨by rw [hbackVal, List.length_set, hlen], fun j hj1 hj2 => ?_,
        fun j hj1 hj2 sc0 sc' hsc0 hsc' => ?_⟩
      · rw [hbackVal, List.getElem?_set_ne (by omega)]
        exact hafter j (by omega) hj2
      · rw [hbackVal] at hsc'
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_set_self (by omega), Option.some.injEq] at hsc'
          have hscEq : sc = sc0 := Option.some.inj (hscAt.symm.trans hsc0)
          subst hscEq; subst hsc'
          exact ⟨rfl, hargsMap⟩
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hsc'
          exact hbefore j hj1 (by omega) sc0 sc' hsc0 hsc'
    · cases Result.ok_injective hstep

private theorem term_uses_loop_map {cases1 cases2 : alloc.vec.Vec ssa.SwitchCase}
    {b1 b2 a1 : alloc.vec.Vec ssa.ValId} {f : ssa.ValId → ssa.ValId}
    (hlen : cases2.val.length = cases1.val.length)
    (hcases : ∀ j, j < cases1.val.length → ∀ sc1 sc2,
      cases1.val[j]? = some sc1 → cases2.val[j]? = some sc2 →
      sc2.args.val = sc1.args.val.map f)
    (hb : b2.val = b1.val.map f)
    (h1 : opt.ir.term_uses_loop cases1 b1 0#usize = ok a1) :
    ∃ a2, opt.ir.term_uses_loop cases2 b2 0#usize = ok a2 ∧ a2.val = a1.val.map f := by
  have hgen : ∀ (n : Nat) (k : Usize) (c1 c2 : alloc.vec.Vec ssa.ValId),
      cases1.val.length - k.val = n →
      k.val ≤ cases1.val.length →
      c2.val = c1.val.map f →
      opt.ir.term_uses_loop cases1 c1 k = ok a1 →
      ∃ a2, opt.ir.term_uses_loop cases2 c2 k = ok a2 ∧ a2.val = a1.val.map f := by
    intro n
    induction n with
    | zero =>
      intro k c1 c2 hn hkle hc hloop
      have hge : cases1.val.length ≤ k.val := by omega
      unfold opt.ir.term_uses_loop at hloop
      rw [loop] at hloop
      simp only [opt.ir.term_uses_loop.body] at hloop
      have hnotLt1 : ¬ (k < cases1.len) := by
        intro h; have : k.val < cases1.val.length := by scalar_tac
        omega
      simp only [hnotLt1, ↓reduceIte, bind_ok] at hloop
      cases Result.ok_injective hloop
      refine ⟨c2, ?_, hc⟩
      unfold opt.ir.term_uses_loop
      rw [loop]
      simp only [opt.ir.term_uses_loop.body]
      have hnotLt2 : ¬ (k < cases2.len) := by
        intro h; have : k.val < cases2.val.length := by scalar_tac
        omega
      simp [hnotLt2]
    | succ m ih =>
      intro k c1 c2 hn hkle hc hloop
      have hkLt1 : k.val < cases1.val.length := by omega
      have hkLt2 : k.val < cases2.val.length := by omega
      unfold opt.ir.term_uses_loop at hloop
      rw [loop] at hloop
      simp only [opt.ir.term_uses_loop.body] at hloop
      have hlt1 : k < cases1.len := by scalar_tac
      simp only [hlt1, ↓reduceIte] at hloop
      obtain ⟨r, hr, hloop⟩ := (bind_eq_ok _ _ _).mp hloop
      obtain ⟨sc1, hsc1, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsc1
      obtain ⟨c1', hc1', hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨k1, hk1, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases Result.ok_injective hr
      have hk1Val := add1_ok _ _ hk1
      have hscMap := hcases k.val hkLt1 _ _ (List.getElem?_eq_getElem hkLt1) (List.getElem?_eq_getElem hkLt2)
      obtain ⟨c2', hc2', hc2'Val⟩ := push_all_of_len (s2 := (cases2.val[k.val]'hkLt2).args.deref) (b2 := c2)
        (by simp [BeamcProofs.Ssa.deref_val, hscMap]) (by rw [hc, List.length_map]) hc1'
      have hc'Map : c2'.val = c1'.val.map f := by
        rw [hc2'Val, FactOperands.append_uses hc1', List.map_append, hc]
        simp [BeamcProofs.Ssa.deref_val, hscMap]
      obtain ⟨a2, ha2, ha2Val⟩ := ih k1 c1' c2' (by omega) (by omega) hc'Map hloop
      refine ⟨a2, ?_, ha2Val⟩
      unfold opt.ir.term_uses_loop
      rw [loop]
      simp only [opt.ir.term_uses_loop.body]
      have hlt2 : k < cases2.len := by scalar_tac
      have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SwitchCase) cases2 k =
          ok (cases2.val[k.val]'hkLt2) := by
        obtain ⟨v, hv, hvEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
          (alloc.vec.Vec.index_usize_spec cases2 k (by scalar_tac))
        exact hvEq ▸ hv
      simp only [hlt2, ↓reduceIte, hidx2, bind_ok, hc2', hk1]
      exact ha2
  exact hgen cases1.val.length 0#usize b1 b2 (by simp) (Nat.zero_le _) hb h1

private theorem term_subst_uses_preserves {tm tm' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (hsub : opt.ir.term_subst_uses tm table = ok tm') :
    (∀ dst args', TermJumpEdge tm' dst args' →
      ∃ args, TermJumpEdge tm dst args ∧ args' = args.map (fun u => table.val[u.val]?.getD u)) ∧
    (∀ us, opt.ir.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.term_uses tm' (alloc.vec.Vec.new ssa.ValId) = ok us' ∧
        us'.val = us.val.map (fun u => table.val[u.val]?.getD u)) := by
  let f : ssa.ValId → ssa.ValId := fun u => table.val[u.val]?.getD u
  have hr : ∀ x y, opt.ir.r x table = ok y → y = f x := fun x y h =>
    Result.ok_injective (h.symm.trans (RewriteSubst.lookup table x))
  cases tm with
  | Return v | TailCallDirect _ v | TailCallBif _ _ v =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hv : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = v.val.map f := r_all_val hs1
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := alloc.vec.Vec.new ssa.ValId) (by simp [BeamcProofs.Ssa.deref_val, hv]) rfl hu
    exact ⟨us', hu', by rw [hu'Val, FactOperands.append_uses hu]; simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hv, f]⟩
  | Jump dst args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨fun dst' args' he => ?_, fun us hu => ?_⟩
    · cases he; exact ⟨args.val, .jump, hargs⟩
    · obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
        (b2 := alloc.vec.Vec.new ssa.ValId) (by simp [BeamcProofs.Ssa.deref_val, hargs]) rfl hu
      exact ⟨us', hu', by rw [hu'Val, FactOperands.append_uses hu]; simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]⟩
  | Branch cond tb ta eb ea =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨c', hc', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s2, hs2, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hta : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = ta.val.map f := r_all_val hs1
    have hea : ({ slice := s2 } : alloc.vec.Vec ssa.ValId).val = ea.val.map f := r_all_val hs2
    refine ⟨fun dst' args' he => ?_, fun us hu => ?_⟩
    · cases he with
      | branchYes => exact ⟨ta.val, .branchYes, hta⟩
      | branchNo => exact ⟨ea.val, .branchNo, hea⟩
    · simp only [opt.ir.term_uses] at hu ⊢
      obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
      obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
      obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := c') rfl ho1
      obtain ⟨o2', ho2', ho2'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
        (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hta])
        (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
      obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s2 } : alloc.vec.Vec ssa.ValId).deref)
        (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hea])
        (by rw [ho2'Val, FactOperands.append_uses ho2, ho1'Val, push_ok _ _ _ ho1]; simp [BeamcProofs.Ssa.deref_val, hta]) hu
      refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
      rw [hu'Val, ho2'Val, ho1'Val, FactOperands.append_uses hu, FactOperands.append_uses ho2,
        push_ok _ _ _ ho1, hr cond c' hc']
      simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hta, hea, f]
  | Raise k r =>
    simp only [opt.ir.term_subst_uses] at hsub
    obtain ⟨r', hr', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := r') rfl hu
    exact ⟨us', hu', by rw [hu'Val, push_ok _ _ _ hu, hr r r' hr']; simp [alloc.vec.Vec.new, f]⟩
  | Unreachable =>
    simp only [opt.ir.term_subst_uses] at hsub
    cases Result.ok_injective hsub
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    simp only [opt.ir.term_uses] at hu ⊢
    cases Result.ok_injective hu
    exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
  | Switch val kind cases_ defBb defArgs =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨v', hv', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨cases', hcases', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    obtain ⟨hclen, hcMap⟩ := term_subst_cases_preserves hcases'
    have hdef : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = defArgs.val.map f := r_all_val hs1
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := v') rfl ho1
    have ho1Map : o1'.val = o1.val.map f := by
      rw [ho1'Val, push_ok _ _ _ ho1, hr val v' hv']; simp [alloc.vec.Vec.new, f]
    obtain ⟨o2', ho2', ho2'Map⟩ := term_uses_loop_map hclen
      (fun j hj sc1 sc2 h1 h2 => (hcMap j (Nat.zero_le _) hj sc1 sc2 h1 h2).2) ho1Map ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hdef, f]) (by rw [ho2'Map, List.length_map]) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, FactOperands.append_uses hu, List.map_append, ho2'Map]
    simp [BeamcProofs.Ssa.deref_val, hdef, f]
  | TailCallApply m fn args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨m', hm', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := m') rfl ho1
    obtain ⟨o2', ho2', ho2'Val⟩ := vec_push_of_len (x2 := fn')
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho2'Val, ho1'Val, push_ok _ _ _ ho2, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, ho2'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho2, push_ok _ _ _ ho1,
      hr m m' hm', hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]
  | TailCallFun fn args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    refine ⟨(fun _ _ he => by cases he), fun us hu => ?_⟩
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := fn') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', hu'], ?_⟩
    rw [hu'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho1, hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]

/-- Single `Emitted` step on a plain `.Jump (UScalar.cast .U32 h) args` predecessor preserves
`SsaFuncCoreWf`. -/
private theorem emitted_preserves_ssaFuncCoreWf
    {fi h : Usize} {exit pred : U32} {position : Usize}
    {f g : ssa.SsaFunction} {fx gx : opt.facts.Facts} {input : ssa.ValId}
    (em : Emitted fi exit pred opt.ir.ARM_JUMP position f g fx gx input)
    (hwf : SsaFuncCoreWf f)
    (hvtLt : f.val_types.val.length + 1 < 2 ^ 31)
    (hexitLt : exit.val < f.blocks.val.length)
    (hargs : ∃ args, em.original.term = .Jump (UScalar.cast .U32 h) args ∧
      args.val[position.val]? = some input)
    (hhdr : ∃ hdrBlk, f.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlk ∧
      ∀ p, hdrBlk.params.val[position.val]? = some p → f.val_types.val[p.val]? = some .Term) :
    SsaFuncCoreWf g := by
  obtain ⟨_, _, _, _, _, _, _, hvtEq, hfreshFn, hblen, hblks⟩ := emitted_struct em
  have hfreshVal : em.fresh.val = f.val_types.val.length := hfreshFn (by omega)
  have hvtLenG : g.val_types.val.length = f.val_types.val.length + 1 := by
    rw [hvtEq, List.length_append, List.length_singleton]
  have hvtOld : ∀ (v : Nat), v < f.val_types.val.length → g.val_types.val[v]? = f.val_types.val[v]? := by
    intro v hv; rw [hvtEq, List.getElem?_append_left hv]
  have hvtFresh : g.val_types.val[em.fresh.val]? = some .Term := by
    rw [hvtEq, hfreshVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hgrownBlks : em.grown.blocks = f.blocks := by
    have hrun := em.allocated
    simp only [opt.rewrite.new_val, lift, bind_ok] at hrun
    obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    exact (congrArg (fun o : ssa.ValId × ssa.SsaFunction × opt.facts.Facts => o.2.1.blocks)
      (Result.ok_injective hrun)).symm
  have horigAt : f.blocks.val[pred.val]? = some em.original := by
    have := em.row; rw [hgrownBlks, em.predIndex] at this; exact this
  have hotherBlk : ∀ b, b ≠ pred.val → g.blocks.val[b]? = f.blocks.val[b]? := by
    intro b hb
    rw [em.final, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact Ne.symm hb),
      em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact Ne.symm hb),
      hgrownBlks]
  have hupdTerm : em.updated.term = em.original.term := by
    have hr := em.reopened
    have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
    rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
    rw [← hr]
  obtain ⟨args, htermOrig, hargAt⟩ := hargs
  have htermUpd : em.updated.term = .Jump (UScalar.cast .U32 h) args := hupdTerm.trans htermOrig
  have hjumpEdit := ArmEdit.jump (htermUpd ▸ em.renamed)
  have htermNew : em.term = .Jump (UScalar.cast .U32 h) (args.set position em.fresh) := hjumpEdit.1
  have hplaced := em.placed
  obtain ⟨hdrBlk, hhdrAt, hhdrTy⟩ := hhdr
  have ⟨hargLen, hargTy⟩ := hwf.edgeArgTypes pred.val em.original (UScalar.cast .U32 h) args.val hdrBlk
    horigAt (htermOrig ▸ .jump) hhdrAt
  have hposLt : position.val < args.val.length := (List.getElem?_eq_some_iff.mp hargAt).1
  have hposLtP : position.val < hdrBlk.params.val.length := by omega
  have hparamAt : hdrBlk.params.val[position.val]? = some (hdrBlk.params.val[position.val]'hposLtP) :=
    List.getElem?_eq_getElem hposLtP
  have hinputTy : f.val_types.val[input.val]? = some .Term := by
    have h1 := hargTy position.val hposLt hposLtP
    have h2 : args.val[position.val]'hposLt = input :=
      Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hargAt)
    rw [h2] at h1
    exact h1.trans (hhdrTy _ hparamAt)
  have hinputLt : input.val < f.val_types.val.length :=
    (List.getElem?_eq_some_iff.mp hinputTy).1
  -- Classify every def site in `g`
  have hdefClassify : ∀ v b pos, SsaDefSiteAt g v b pos →
      SsaDefSiteAt f v b pos ∨ (v = em.fresh ∧ b = pred.val ∧ pos = some em.original.instrs.val.length) := by
    intro v b pos ⟨blkG, hblkG, hsite⟩
    by_cases hbp : b = pred.val
    · subst hbp
      have hblkEq : blkG = { em.original with instrs := em.instructions, term := em.term } :=
        Option.some.inj (hblkG.symm.trans hplaced)
      subst hblkEq
      cases pos with
      | none => exact Or.inl ⟨em.original, horigAt, hsite⟩
      | some row =>
        obtain ⟨ins, hins, hmem⟩ := hsite
        dsimp only at hins
        rw [em.appended] at hins
        by_cases hrowLt : row < em.original.instrs.val.length
        · rw [List.getElem?_append_left hrowLt] at hins
          exact Or.inl ⟨em.original, horigAt, ins, hins, hmem⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hrowLt)] at hins
          cases hdiff : row - em.original.instrs.val.length with
          | zero =>
            rw [hdiff] at hins
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hins
            subst hins
            have hrowEq : row = em.original.instrs.val.length := by omega
            simp only [allInstrDests, CoreToFullSsa.instrDests, em.destination, List.mem_singleton] at hmem
            exact Or.inr ⟨hmem, rfl, congrArg some hrowEq⟩
          | succ k =>
            rw [hdiff] at hins; simp at hins
    · rw [hotherBlk b hbp] at hblkG
      exact Or.inl ⟨blkG, hblkG, hsite⟩
  refine {
    blocksBound := by rw [hblen]; exact hwf.blocksBound
    uniqueDef := fun v b1 p1 b2 p2 h1 h2 => by
      rcases hdefClassify v b1 p1 h1 with h1Old | ⟨rfl, rfl, rfl⟩
      · rcases hdefClassify v b2 p2 h2 with h2Old | ⟨rfl, rfl, rfl⟩
        · exact hwf.uniqueDef v b1 p1 b2 p2 h1Old h2Old
        · have := hwf.defsInBounds em.fresh b1 p1 h1Old
          omega
      · rcases hdefClassify em.fresh b2 p2 h2 with h2Old | ⟨_, rfl, rfl⟩
        · have := hwf.defsInBounds em.fresh b2 p2 h2Old
          omega
        · exact ⟨rfl, rfl⟩
    defsInBounds := fun v b pos h => by
      rcases hdefClassify v b pos h with hOld | ⟨rfl, _, _⟩
      · have := hwf.defsInBounds v b pos hOld; omega
      · omega
    bsStartMatchTypes := fun b blk row dsts args' fail res param hblk hins hdst harg => by
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq
        dsimp only at hins
        rw [em.appended] at hins
        by_cases hrowLt : row < em.original.instrs.val.length
        · rw [List.getElem?_append_left hrowLt] at hins
          obtain ⟨hr, hp⟩ := hwf.bsStartMatchTypes pred.val em.original row dsts args' fail res param
            horigAt hins hdst harg
          exact ⟨(hvtOld res.val (List.getElem?_eq_some_iff.mp hr).1).trans hr,
            (hvtOld param.val (List.getElem?_eq_some_iff.mp hp).1).trans hp⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hrowLt)] at hins
          cases hdiff : row - em.original.instrs.val.length with
          | zero =>
            rw [hdiff] at hins
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hins
            cases hins
            rw [em.destination] at hdst
            rw [em.argument] at harg
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hdst harg
            subst hdst; subst harg
            exact ⟨hvtFresh, (hvtOld input.val hinputLt).trans hinputTy⟩
          | succ k => rw [hdiff] at hins; simp at hins
      · rw [hotherBlk b hbp] at hblk
        obtain ⟨hr, hp⟩ := hwf.bsStartMatchTypes b blk row dsts args' fail res param hblk hins hdst harg
        exact ⟨(hvtOld res.val (List.getElem?_eq_some_iff.mp hr).1).trans hr,
          (hvtOld param.val (List.getElem?_eq_some_iff.mp hp).1).trans hp⟩
    edgeArgTypes := fun b blk dst argsG dstBlk hblk hedge hdstBlk => by
      have ⟨dstBlkF, hdstBlkF, hdstPar⟩ : ∃ dstBlkF, f.blocks.val[dst.val]? = some dstBlkF ∧
          dstBlk.params = dstBlkF.params := by
        have hlt : dst.val < f.blocks.val.length := by
          have := (List.getElem?_eq_some_iff.mp hdstBlk).1; omega
        obtain ⟨blk', hblk', hpar, _⟩ := hblks dst.val (f.blocks.val[dst.val]'hlt) (List.getElem?_eq_getElem hlt)
        have hEq : blk' = dstBlk := Option.some.inj (hblk'.symm.trans hdstBlk)
        exact ⟨f.blocks.val[dst.val]'hlt, List.getElem?_eq_getElem hlt, hEq ▸ hpar⟩
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq
        dsimp only at hedge
        rw [htermNew] at hedge
        cases hedge
        have hdstEq : dstBlkF = hdrBlk := Option.some.inj (hdstBlkF.symm.trans hhdrAt)
        subst hdstEq
        rw [alloc.vec.Vec.set_val_eq, hdstPar]
        refine ⟨by rw [List.length_set, hargLen], fun k hk hk' => ?_⟩
        rw [List.length_set] at hk
        by_cases hkp : k = position.val
        · subst hkp
          rw [List.getElem_set_self]
          have hpTy := hhdrTy _ (List.getElem?_eq_getElem hk')
          have hpLt := (List.getElem?_eq_some_iff.mp hpTy).1
          rw [hvtFresh, hvtOld _ hpLt, hpTy]
        · rw [List.getElem_set_ne (Ne.symm hkp)]
          have hty := hargTy k hk hk'
          have h1Lt : (args.val[k]'hk).val < f.val_types.val.length := by
            obtain ⟨us, hus, husLt⟩ := (hwf.usesInBounds pred.val em.original horigAt).2
            rw [htermOrig] at hus
            have hEq := FactOperands.append_uses hus
            have hmem : args.val[k]'hk ∈ us.val := by
              rw [hEq]; simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]
            exact husLt _ hmem
          have h2Lt : (dstBlkF.params.val[k]'hk').val < f.val_types.val.length :=
            hwf.defsInBounds _ (UScalar.cast .U32 h : ssa.BlockId).val none
              ⟨dstBlkF, hhdrAt, List.getElem_mem hk'⟩
          rw [hvtOld _ h1Lt, hvtOld _ h2Lt, hty]
      · rw [hotherBlk b hbp] at hblk
        obtain ⟨hlen, hty⟩ := hwf.edgeArgTypes b blk dst argsG dstBlkF hblk hedge hdstBlkF
        rw [hdstPar]
        refine ⟨hlen, fun k hk hk' => ?_⟩
        have h2Lt : (dstBlkF.params.val[k]'hk').val < f.val_types.val.length :=
          hwf.defsInBounds _ dst.val none ⟨dstBlkF, hdstBlkF, List.getElem_mem hk'⟩
        have htyk := hty k hk hk'
        have h1Lt : (argsG[k]'hk).val < f.val_types.val.length := by
          have : f.val_types.val[(dstBlkF.params.val[k]'hk').val]? ≠ none := by
            rw [List.getElem?_eq_getElem h2Lt]; simp
          rw [← htyk] at this
          exact (List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp this |>.choose_spec)).1
        rw [hvtOld _ h1Lt, hvtOld _ h2Lt, htyk]
    usesInBounds := fun b blk hblk => by
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq
        obtain ⟨hinsOld, usOld, husOld, husOldLt⟩ := hwf.usesInBounds pred.val em.original horigAt
        refine ⟨fun ins hins => ?_, ?_⟩
        · dsimp only at hins
          rw [em.appended, List.mem_append, List.mem_singleton] at hins
          rcases hins with hmemOld | rfl
          · obtain ⟨us, hus, hlt⟩ := hinsOld ins hmemOld
            exact ⟨us, hus, fun u hu => by have := hlt u hu; omega⟩
          · -- Newly inserted `.Prim em.dsts .BsStartMatch em.args (some exit)` has single use `input`
            have h1Lt : 0 < Usize.max := by scalar_tac
            have hpush1 : ∃ us1, opt.ir.push_all em.args.deref (alloc.vec.Vec.new ssa.ValId) = ok us1 ∧
                us1.val = [input] := by
              rw [htermOrig] at husOld
              have hlen1 : em.args.val.length = 1 := by rw [em.argument]; rfl
              have hargsPos : 1 ≤ args.val.length := by omega
              have hpushOne : ∃ o1, alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) input = ok o1 ∧
                  o1.val = [input] := by
                obtain ⟨o1, ho1, ho1v⟩ := vec_push_of_lt (alloc.vec.Vec.new ssa.ValId) input (by simp [alloc.vec.Vec.new]; omega)
                exact ⟨o1, ho1, by simpa [alloc.vec.Vec.new] using ho1v⟩
              obtain ⟨o1, ho1, ho1Val⟩ := hpushOne
              have h0lt : (0#usize : Usize) < em.args.deref.len := by
                simp only [Slice.len, BeamcProofs.Ssa.deref_val, hlen1]; scalar_tac
              have h1ge : ¬ ((1#usize : Usize) < em.args.deref.len) := by
                intro h; have : (1 : Nat) < em.args.val.length := by simpa [Slice.len, BeamcProofs.Ssa.deref_val] using h
                omega
              have hidx0 : Slice.index_usize em.args.deref 0#usize = ok input := by
                simp [Slice.index_usize, BeamcProofs.Ssa.deref_val, em.argument]
              have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
                obtain ⟨k1, hk1, hk1v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
                have hEq : k1 = 1#usize := UScalar.eq_of_val_eq (by simpa using hk1v)
                exact hEq ▸ hk1
              refine ⟨o1, ?_, ho1Val⟩
              unfold opt.ir.push_all opt.ir.push_all_loop
              rw [loop]
              simp only [opt.ir.push_all_loop.body, h0lt, ↓reduceIte, hidx0, bind_ok, ho1, h01]
              rw [loop]
              simp [h1ge]
            obtain ⟨us1, hus1, hus1Val⟩ := hpush1
            exact ⟨us1, hus1, fun u hu => by rw [hus1Val, List.mem_singleton] at hu; subst hu; omega⟩
        · dsimp only
          rw [htermNew]
          rw [htermOrig] at husOld
          obtain ⟨us', hus', hus'Val⟩ := push_all_of_len (s2 := (args.set position em.fresh).deref)
            (b2 := alloc.vec.Vec.new ssa.ValId)
            (by simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.set_val_eq]) rfl husOld
          refine ⟨us', hus', fun u hu => ?_⟩
          rw [hus'Val] at hu
          have hu' : u ∈ args.val.set position.val em.fresh := by
            simpa [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val, alloc.vec.Vec.set_val_eq] using hu
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu'
          have hkA : k < args.val.length := by simpa [List.length_set] using hk
          by_cases hkp : k = position.val
          · subst hkp
            simp only [List.getElem_set_self]; omega
          · simp only [List.getElem_set_ne (Ne.symm hkp)]
            have hmemOld : args.val[k]'hkA ∈ usOld.val := by
              rw [FactOperands.append_uses husOld]; simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]
            have := husOldLt _ hmemOld; omega
      · rw [hotherBlk b hbp] at hblk
        obtain ⟨hinsOld, usOld, husOld, husOldLt⟩ := hwf.usesInBounds b blk hblk
        exact ⟨fun ins hins => by
            obtain ⟨us, hus, hlt⟩ := hinsOld ins hins
            exact ⟨us, hus, fun u hu => by have := hlt u hu; omega⟩,
          usOld, husOld, fun u hu => by have := husOldLt u hu; omega⟩
    edgesInBounds := fun b blk hblk => by
      rw [hblen]
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq
        obtain ⟨htOld, hfOld⟩ := hwf.edgesInBounds pred.val em.original horigAt
        refine ⟨fun dst argsG hedge => ?_, fun ins fb hins hfb => ?_⟩
        · dsimp only at hedge; rw [htermNew] at hedge; cases hedge
          exact htOld _ args.val (htermOrig ▸ .jump)
        · dsimp only at hins
          rw [em.appended, List.mem_append, List.mem_singleton] at hins
          rcases hins with hmemOld | rfl
          · exact hfOld ins fb hmemOld hfb
          · simp [InstrFailBlock] at hfb; subst hfb; exact hexitLt
      · rw [hotherBlk b hbp] at hblk
        exact hwf.edgesInBounds b blk hblk
    noSwitch := fun b blk hblk => by
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq; dsimp only; rw [htermNew]; trivial
      · rw [hotherBlk b hbp] at hblk
        exact hwf.noSwitch b blk hblk
    valTypesBound := by rw [hvtLenG]; omega
    nonDefInstrsBound := fun b blk hblk => by
      by_cases hbp : b = pred.val
      · subst hbp
        have hblkEq : blk = { em.original with instrs := em.instructions, term := em.term } :=
          Option.some.inj (hblk.symm.trans hplaced)
        subst hblkEq; dsimp only
        rw [em.appended, List.filter_append]
        have hprimNonEmpty : (allInstrDests (.Prim em.dsts .BsStartMatch em.args (some exit))).isEmpty = false := by
          simp [allInstrDests, CoreToFullSsa.instrDests, em.destination]
        simp only [List.filter_cons, hprimNonEmpty, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        exact hwf.nonDefInstrsBound pred.val em.original horigAt
      · rw [hotherBlk b hbp] at hblk
        exact hwf.nonDefInstrsBound b blk hblk
  }

/-- **Single-Step `Hoist` Preservation of `SsaFuncCoreWf` (`hoist_preserves_ssaFuncCoreWf`):**
Every accepted production `edit : Hoist before after facts next fi h` preserves all 10 fields of
`SsaFuncCoreWf` assuming only the arena-capacity bound `vtBound`. -/
theorem hoist_preserves_ssaFuncCoreWf {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hwf : SsaFuncCoreWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 31) :
    SsaFuncCoreWf after := by
  -- 1. Header facts from `edit.start`
  have ⟨hresTy, hparamTy⟩ := hwf.bsStartMatchTypes h.val edit.block edit.index.val
    edit.dsts edit.args edit.fail edit.result edit.parameter
    edit.atHeader edit.start edit.dst edit.arg
  have hexitLt : edit.fail.val < before.blocks.val.length :=
    (hwf.edgesInBounds h.val edit.block edit.atHeader).2 _ edit.fail
      (List.mem_of_getElem? edit.start) rfl
  have hhCastVal : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
    have hhLt : h.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp edit.atHeader).1
    have hlt32 : h.val < 2 ^ 32 := Nat.lt_trans hhLt hwf.blocksBound
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
  have hposAt : edit.block.params.val[edit.position.val]? = some edit.parameter := by
    obtain ⟨hp, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simpa [BeamcProofs.Ssa.deref_val] using hp
  -- 2. Stage A: `edit.emitted` (`EdgeRewrites`) preserves `SsaFuncCoreWf`
  have hInsWf : SsaFuncCoreWf edit.inserted := by
    have hgen : ∀ {n : Nat} {fn : ssa.SsaFunction} {fxn : opt.facts.Facts},
        EdgeRewrites fi edit.fail edit.position edit.marks edit.incoming before facts n fn fxn →
        n ≤ edit.incoming.val.length →
        SsaFuncCoreWf fn ∧
        fn.val_types.val.length ≤ before.val_types.val.length + n ∧
        (∀ (b : Nat) (blk0 : ssa.SsaBlock) (args0 : Specret.Values), before.blocks.val[b]? = some blk0 →
          blk0.term = .Jump (UScalar.cast .U32 h) args0 →
          ∃ blkN argsN, fn.blocks.val[b]? = some blkN ∧
            blkN.term = .Jump (UScalar.cast .U32 h) argsN ∧
            argsN.val.length = args0.val.length) ∧
        (∀ b, (∀ p : U32, p.val = b → ¬ PlainPredecessor before h p) →
          fn.blocks.val[b]? = before.blocks.val[b]?) ∧
        (∀ (v : Nat) (ty : ssa.ValType), before.val_types.val[v]? = some ty → fn.val_types.val[v]? = some ty) ∧
        (∃ hdrBlk, fn.blocks.val[h.val]? = some hdrBlk ∧ hdrBlk.params = edit.block.params) := by
      intro n fn fxn rew
      induction rew with
      | start =>
        intro _
        exact ⟨hwf, by simp, fun b blk0 args0 h0 ht0 => ⟨blk0, args0, h0, ht0, rfl⟩,
          fun _ _ => rfl, fun _ _ h => h, ⟨edit.block, edit.atHeader, rfl⟩⟩
      | @advance k pred arm fcur fnext fxcur fxnext hrew hinc hstep ih =>
        intro hkle
        obtain ⟨ihWf, ihVtLen, ihJumps, ihUntouched, ihVtMono, ihHdr⟩ := ih (by omega)
        cases hstep with
        | existing _ _ =>
          exact ⟨ihWf, by omega, ihJumps, ihUntouched, ihVtMono, ihHdr⟩
        | @insert arg _ _ hargCur hmarkFalse hem =>
          obtain ⟨em⟩ := hem
          obtain ⟨_, _, _, _, _, _, _, hvtEq, _, hblen, hblks⟩ := emitted_struct em
          obtain ⟨v0, hv0, hfeas⟩ := edit.accepted k pred arm hinc
          have hpp : PlainPredecessor before h pred := by
            rcases hfeas with hctx | hpp
            · by_contra hnotPp
              have hsame : fcur.blocks.val[pred.val]? = before.blocks.val[pred.val]? :=
                ihUntouched pred.val (fun p hp => by
                  have hEq : p = pred := UScalar.eq_of_val_eq hp
                  exact hEq ▸ hnotPp)
              have hargEq : opt.rewrite.edge_arg fcur pred arm edit.position =
                  opt.rewrite.edge_arg before pred arm edit.position := by
                unfold opt.rewrite.edge_arg
                simp only [lift, bind_ok]
                have hlt : pred.val < before.blocks.val.length := by
                  unfold opt.rewrite.edge_arg at hv0
                  simp only [lift, bind_ok] at hv0
                  obtain ⟨_, hb0, _⟩ := (bind_eq_ok _ _ _).mp hv0
                  obtain ⟨hbLt, _⟩ := vidx_ok _ _ _ hb0
                  rw [cast_usize] at hbLt; exact hbLt
                have hltC : pred.val < fcur.blocks.val.length := by
                  have := (edgeRewrites_struct hrew).2.2.2.2.2.2.2.2.2.1; omega
                have hgetB : before.blocks.val[pred.val]? = some (before.blocks.val[pred.val]'hlt) :=
                  List.getElem?_eq_getElem hlt
                have hgetC : fcur.blocks.val[pred.val]? = some (fcur.blocks.val[pred.val]'hltC) :=
                  List.getElem?_eq_getElem hltC
                have hblkEq : fcur.blocks.val[pred.val]'hltC = before.blocks.val[pred.val]'hlt :=
                  Option.some.inj (hgetC.symm.trans (hsame.trans hgetB))
                have hidxC : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
                    fcur.blocks (UScalar.cast .Usize pred) = ok (fcur.blocks.val[pred.val]'hltC) := by
                  obtain ⟨v, hv, hvEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
                    (alloc.vec.Vec.index_usize_spec fcur.blocks (UScalar.cast .Usize pred) (by rw [cast_usize]; exact hltC))
                  have h1 : v = fcur.blocks.val[pred.val]'hltC := by simpa [cast_usize] using hvEq
                  exact h1 ▸ hv
                have hidxB : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
                    before.blocks (UScalar.cast .Usize pred) = ok (before.blocks.val[pred.val]'hlt) := by
                  obtain ⟨v, hv, hvEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
                    (alloc.vec.Vec.index_usize_spec before.blocks (UScalar.cast .Usize pred) (by rw [cast_usize]; exact hlt))
                  have h1 : v = before.blocks.val[pred.val]'hlt := by simpa [cast_usize] using hvEq
                  exact h1 ▸ hv
                rw [hidxC, hidxB, hblkEq]
              rw [hargEq, hv0] at hargCur
              cases Result.ok_injective hargCur
              change edit.marks.val[v0.val]? = some false at hmarkFalse
              change edit.marks.val[v0.val]? = some true at hctx
              rw [hctx] at hmarkFalse; cases hmarkFalse
            · exact hpp
          have hppSave := hpp
          obtain ⟨_, blk0, tgt0, args0, hblk0At, hterm0⟩ := hppSave
          have htgt0Eq : tgt0 = UScalar.cast .U32 h := by
            have hnsAll : ∀ blk ∈ before.blocks.val, Dce.noSwitch blk.term := by
              intro blk hmem
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
              have hns := hwf.noSwitch i _ (List.getElem?_eq_getElem hi)
              cases htm : (before.blocks.val[i]'hi).term with
              | Switch _ _ _ _ _ => rw [htm] at hns; exact False.elim hns
              | _ => simp [Dce.noSwitch]
            have hprod := Dce.production_incoming_edges (Nat.le_of_lt hwf.blocksBound)
              hnsAll edit.predecessorScan
            have hmemAt : (pred, arm) ∈ Dce.incomingAt edit.edges h.val := by
              simpa [Dce.incomingAt, edit.atIncoming] using List.mem_of_getElem? hinc
            obtain ⟨_, _, blk', target0, hblk', htgt0, hlist⟩ := (hprod.2.2 h.val (pred, arm)).mp hmemAt
            cases Option.some.inj (hblk0At.symm.trans hblk')
            rw [hterm0] at hlist
            obtain ⟨_, href⟩ := (Dce.lists_reference_arm (by trivial)).mp hlist
            simp only [Dce.referenceArms, List.mem_singleton, Prod.mk.injEq] at href
            exact UScalar.eq_of_val_eq ((href.2.1.symm ▸ htgt0).trans hhCastVal.symm)
          subst htgt0Eq
          have harmEq : arm = opt.ir.ARM_JUMP := by
            unfold opt.rewrite.edge_arg at hv0
            simp only [lift, bind_ok] at hv0
            obtain ⟨b0, hb0, hv0⟩ := (bind_eq_ok _ _ _).mp hv0
            obtain ⟨hb0Lt, rfl⟩ := vidx_ok _ _ _ hb0
            have hb0Eq : before.blocks.val[(UScalar.cast .Usize pred).val]'hb0Lt = blk0 := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem hb0Lt, cast_usize]
              exact hblk0At
            have htmEq : (before.blocks.val[(UScalar.cast .Usize pred).val]'hb0Lt).term =
                .Jump (UScalar.cast .U32 h) args0 := hb0Eq ▸ hterm0
            rw [htmEq] at hv0
            unfold opt.ir.arm_args at hv0
            by_cases ha : arm = opt.ir.ARM_JUMP
            · exact ha
            · simp [ha] at hv0
          subst harmEq
          obtain ⟨blkCur, argsCur, hblkCurAt, htermCur, hlenCur⟩ := ihJumps pred.val blk0 args0 hblk0At hterm0
          have hgrownBlks : em.grown.blocks = fcur.blocks := by
            have hrun := em.allocated
            simp only [opt.rewrite.new_val, lift, bind_ok] at hrun
            obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            exact (congrArg (fun o : ssa.ValId × ssa.SsaFunction × opt.facts.Facts => o.2.1.blocks)
              (Result.ok_injective hrun)).symm
          have horigEq : em.original = blkCur := by
            have h1 := em.row; rw [hgrownBlks, em.predIndex] at h1
            exact Option.some.inj (h1.symm.trans hblkCurAt)
          have hargCurSome : argsCur.val[edit.position.val]? = some (arg.getD 0#u32) := by
            unfold opt.rewrite.edge_arg at hargCur
            simp only [lift, bind_ok] at hargCur
            obtain ⟨bc, hbc, hargCur⟩ := (bind_eq_ok _ _ _).mp hargCur
            obtain ⟨hbcLt, rfl⟩ := vidx_ok _ _ _ hbc
            have hbcEq : fcur.blocks.val[(UScalar.cast .Usize pred).val]'hbcLt = blkCur := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem hbcLt, cast_usize]
              exact hblkCurAt
            have htmEq : (fcur.blocks.val[(UScalar.cast .Usize pred).val]'hbcLt).term =
                .Jump (UScalar.cast .U32 h) argsCur := hbcEq ▸ htermCur
            rw [htmEq] at hargCur
            simp only [opt.ir.arm_args, ↓reduceIte, bind_ok] at hargCur
            split at hargCur
            · obtain ⟨v, hv, hargCur⟩ := (bind_eq_ok _ _ _).mp hargCur
              obtain ⟨hvLt, rfl⟩ := vidx_ok _ _ _ hv
              cases Result.ok_injective hargCur
              exact List.getElem?_eq_getElem hvLt
            · rename_i hge
              cases Result.ok_injective hargCur
              -- Impossible: `edit.position.val < args0.val.length = argsCur.val.length`
              have hposLt0 : edit.position.val < args0.val.length := by
                unfold opt.rewrite.edge_arg at hv0
                simp only [lift, bind_ok] at hv0
                obtain ⟨b0, hb0, hv0⟩ := (bind_eq_ok _ _ _).mp hv0
                obtain ⟨hb0Lt, rfl⟩ := vidx_ok _ _ _ hb0
                have hb0Eq : before.blocks.val[(UScalar.cast .Usize pred).val]'hb0Lt = blk0 := by
                  apply Option.some.inj
                  rw [← List.getElem?_eq_getElem hb0Lt, cast_usize]
                  exact hblk0At
                have htmEq : (before.blocks.val[(UScalar.cast .Usize pred).val]'hb0Lt).term =
                    .Jump (UScalar.cast .U32 h) args0 := hb0Eq ▸ hterm0
                rw [htmEq] at hv0
                simp only [opt.ir.arm_args, ↓reduceIte, bind_ok] at hv0
                split at hv0
                · rename_i hlt0; scalar_tac
                · simp at hv0
              have : argsCur.val.length ≤ edit.position.val := by scalar_tac
              omega
          have hvtLtCur : fcur.val_types.val.length + 1 < 2 ^ 31 := by omega
          have hexitLtCur : edit.fail.val < fcur.blocks.val.length := by
            have := (edgeRewrites_struct hrew).2.2.2.2.2.2.2.2.2.1; omega
          obtain ⟨hdrBlk, hhdrAt, hhdrPar⟩ := ihHdr
          have hhdrCond : ∃ hdrBlk', fcur.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlk' ∧
              ∀ p, hdrBlk'.params.val[edit.position.val]? = some p → fcur.val_types.val[p.val]? = some .Term := by
            refine ⟨hdrBlk, by rw [hhCastVal]; exact hhdrAt, fun p hp => ?_⟩
            rw [hhdrPar] at hp
            have hpEq : p = edit.parameter := Option.some.inj (hp.symm.trans hposAt)
            subst hpEq
            exact ihVtMono _ _ hparamTy
          have hnextWf := emitted_preserves_ssaFuncCoreWf em ihWf hvtLtCur hexitLtCur
            ⟨argsCur, horigEq ▸ htermCur, hargCurSome⟩ hhdrCond
          have hotherBlk : ∀ b, b ≠ pred.val → fnext.blocks.val[b]? = fcur.blocks.val[b]? := by
            intro b hb
            rw [em.final, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact Ne.symm hb),
              em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact Ne.symm hb),
              hgrownBlks]
          have hupdTerm : em.updated.term = em.original.term := by
            have hr := em.reopened
            have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
            rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
            rw [← hr]
          have htermNew : em.term = .Jump (UScalar.cast .U32 h) (argsCur.set edit.position em.fresh) :=
            (ArmEdit.jump ((hupdTerm.trans (horigEq ▸ htermCur)) ▸ em.renamed)).1
          refine ⟨hnextWf, by rw [hvtEq, List.length_append, List.length_singleton]; omega,
            fun b blkB argsB hB htB => ?_, fun b hnotP => ?_, fun v ty hv => ?_, ?_⟩
          · by_cases hbp : b = pred.val
            · subst hbp
              have hblkBEq : blkB = blk0 := Option.some.inj (hB.symm.trans hblk0At)
              subst hblkBEq
              rw [hterm0, ssa.SsaTerm.Jump.injEq] at htB
              obtain ⟨_, rfl⟩ := htB
              refine ⟨{ em.original with instrs := em.instructions, term := em.term },
                argsCur.set edit.position em.fresh, em.placed, htermNew, ?_⟩
              rw [alloc.vec.Vec.set_val_eq, List.length_set, hlenCur]
            · rw [hotherBlk b hbp]
              exact ihJumps b blkB argsB hB htB
          · have hbp : b ≠ pred.val := fun hEq => hnotP pred hEq.symm hpp
            rw [hotherBlk b hbp]
            exact ihUntouched b hnotP
          · have hvCur := ihVtMono v ty hv
            have hvLt : v < fcur.val_types.val.length := (List.getElem?_eq_some_iff.mp hvCur).1
            rw [hvtEq, List.getElem?_append_left hvLt]
            exact hvCur
          · obtain ⟨hdrNext, hhdrNext, hparNext, _⟩ := hblks h.val hdrBlk hhdrAt
            exact ⟨hdrNext, hhdrNext, hparNext.trans hhdrPar⟩
    exact (hgen edit.emitted (Nat.le_refl _)).1
  -- 3. Stage B: `edit.prepared` (removing `edit.index` from block `h`) preserves `SsaFuncCoreWf`
  have hPrepWf : SsaFuncCoreWf edit.prepared := by
    have hclrLt : h.val < edit.cleared.val.length := (List.getElem?_eq_some_iff.mp edit.reopened).1
    have hinsLt : h.val < edit.inserted.blocks.val.length :=
      (List.getElem?_eq_some_iff.mp edit.beforeRemoval).1
    have hempty : edit.emptyHeader = { edit.insertedHeader with instrs := alloc.vec.Vec.new ssa.SsaInstr } := by
      have hre := edit.reopened
      rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hinsLt] at hre
      exact (Option.some.inj hre).symm
    have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.insertedHeader with instrs := edit.trimmed } := by
      rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hclrLt, hempty]
    have hprepOther : ∀ b, b ≠ h.val → edit.prepared.blocks.val[b]? = edit.inserted.blocks.val[b]? := by
      intro b hb
      rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hb),
        edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hb)]
    have hprepVt : edit.prepared.val_types = edit.inserted.val_types := by rw [edit.preparedEq]
    have hprepBlen : edit.prepared.blocks.val.length = edit.inserted.blocks.val.length := by
      rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.length_set, edit.clearHeader,
        alloc.vec.Vec.set_val_eq, List.length_set]
    have htrimEq : edit.trimmed.val =
        (edit.insertedHeader.instrs.val.zipIdx.filter (fun (_, i) => i != edit.index.val)).map Prod.fst :=
      edit.removed
    -- Map any index `row` in `edit.trimmed` injectively back to its original index in `edit.insertedHeader.instrs`
    have htrimMap : ∀ (row : Nat) (ins : ssa.SsaInstr), edit.trimmed.val[row]? = some ins →
        ∃ origRow, origRow = (if row < edit.index.val then row else row + 1) ∧
          edit.insertedHeader.instrs.val[origRow]? = some ins := by
      -- Standard property of erasing one index `edit.index.val` from a list
      have hfilterEq : ∀ (l : List ssa.SsaInstr) (p : Nat),
          (l.zipIdx.filter (fun (_, i) => i != p)).map Prod.fst = l.eraseIdx p := by
        intro l p
        have hgen : ∀ (l : List ssa.SsaInstr) (off p : Nat),
            ((l.zipIdx off).filter (fun (_, i) => i != p)).map Prod.fst =
              if p < off then l else l.eraseIdx (p - off) := by
          intro l
          induction l with
          | nil => intro off p; split <;> simp
          | cons x xs ih =>
            intro off p
            simp only [List.zipIdx_cons, List.filter_cons]
            by_cases hlt : p < off
            · have hne : (off != p) = true := by simp; omega
              simp only [hlt, ↓reduceIte, hne, List.map_cons]
              rw [ih (off + 1) p]
              have hlt1 : p < off + 1 := by omega
              simp [hlt1]
            · by_cases hEq : off = p
              · subst hEq
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, Nat.sub_self,
                  List.eraseIdx_cons_zero]
                rw [ih (off + 1) off]
                have hlt1 : off < off + 1 := Nat.lt_succ_self off
                simp [hlt1]
              · have hne : (off != p) = true := by simp; omega
                have hgt : off < p := by omega
                have hsub : p - off = (p - (off + 1)) + 1 := by omega
                simp only [hlt, ↓reduceIte, hne, List.map_cons, hsub, List.eraseIdx_cons_succ]
                rw [ih (off + 1) p]
                have hnotLt1 : ¬ (p < off + 1) := by omega
                simp [hnotLt1]
        simpa using hgen l 0 p
      intro row ins hrow
      rw [htrimEq, hfilterEq] at hrow
      refine ⟨if row < edit.index.val then row else row + 1, rfl, ?_⟩
      by_cases hlt : row < edit.index.val
      · simp only [hlt, ↓reduceIte]
        rw [List.getElem?_eraseIdx_of_lt hlt] at hrow
        exact hrow
      · simp only [hlt, ↓reduceIte]
        rw [List.getElem?_eraseIdx_of_ge (Nat.le_of_not_lt hlt)] at hrow
        exact hrow
    have hdefInj : ∀ v b pos, SsaDefSiteAt edit.prepared v b pos →
        ∃ pos', SsaDefSiteAt edit.inserted v b pos' ∧
          (b = h.val → match pos, pos' with
            | none, none => True
            | some r, some r' => r' = (if r < edit.index.val then r else r + 1)
            | _, _ => False) ∧
          (b ≠ h.val → pos' = pos) := by
      intro v b pos ⟨blkP, hblkP, hsite⟩
      by_cases hbh : b = h.val
      · subst hbh
        have hblkEq : blkP = { edit.insertedHeader with instrs := edit.trimmed } :=
          Option.some.inj (hblkP.symm.trans hprepH)
        subst hblkEq
        cases pos with
        | none =>
          exact ⟨none, ⟨edit.insertedHeader, edit.beforeRemoval, hsite⟩, fun _ => trivial, fun hne => absurd rfl hne⟩
        | some row =>
          obtain ⟨ins, hins, hmem⟩ := hsite
          obtain ⟨origRow, horigEq, horigAt⟩ := htrimMap row ins hins
          exact ⟨some origRow, ⟨edit.insertedHeader, edit.beforeRemoval, ins, horigAt, hmem⟩,
            fun _ => horigEq, fun hne => absurd rfl hne⟩
      · rw [hprepOther b hbh] at hblkP
        exact ⟨pos, ⟨blkP, hblkP, hsite⟩, fun hEq => absurd hEq hbh, fun _ => rfl⟩
    refine {
      blocksBound := by rw [hprepBlen]; exact hInsWf.blocksBound
      uniqueDef := fun v b1 p1 b2 p2 h1 h2 => by
        obtain ⟨p1', h1', h1H, h1O⟩ := hdefInj v b1 p1 h1
        obtain ⟨p2', h2', h2H, h2O⟩ := hdefInj v b2 p2 h2
        obtain ⟨hbEq, hp'Eq⟩ := hInsWf.uniqueDef v b1 p1' b2 p2' h1' h2'
        subst hbEq
        refine ⟨rfl, ?_⟩
        by_cases hbh : b1 = h.val
        · have h1m := h1H hbh
          have h2m := h2H hbh
          cases p1 <;> cases p2 <;> cases p1' <;> cases p2' <;> simp at hp'Eq h1m h2m ⊢
          split at h1m <;> split at h2m <;> omega
        · rw [← h1O hbh, ← h2O hbh, hp'Eq]
      defsInBounds := fun v b pos h => by
        obtain ⟨pos', h', _, _⟩ := hdefInj v b pos h
        rw [hprepVt]; exact hInsWf.defsInBounds v b pos' h'
      bsStartMatchTypes := fun b blk row dsts args fail res param hblk hins hdst harg => by
        rw [hprepVt]
        by_cases hbh : b = h.val
        · subst hbh
          have hblkEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
            Option.some.inj (hblk.symm.trans hprepH)
          subst hblkEq
          obtain ⟨origRow, _, horigAt⟩ := htrimMap row _ hins
          exact hInsWf.bsStartMatchTypes h.val edit.insertedHeader origRow dsts args fail res param
            edit.beforeRemoval horigAt hdst harg
        · rw [hprepOther b hbh] at hblk
          exact hInsWf.bsStartMatchTypes b blk row dsts args fail res param hblk hins hdst harg
      edgeArgTypes := fun b blk dst args dstBlk hblk hedge hdstBlk => by
        rw [hprepVt]
        have ⟨blkI, hblkI, htermI⟩ : ∃ blkI, edit.inserted.blocks.val[b]? = some blkI ∧ blkI.term = blk.term := by
          by_cases hbh : b = h.val
          · subst hbh
            have hEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
              Option.some.inj (hblk.symm.trans hprepH)
            subst hEq; exact ⟨edit.insertedHeader, edit.beforeRemoval, rfl⟩
          · rw [hprepOther b hbh] at hblk; exact ⟨blk, hblk, rfl⟩
        have ⟨dstBlkI, hdstBlkI, hparI⟩ : ∃ dstBlkI, edit.inserted.blocks.val[dst.val]? = some dstBlkI ∧
            dstBlk.params = dstBlkI.params := by
          by_cases hdh : dst.val = h.val
          · rw [hdh] at hdstBlk ⊢
            have hEq : dstBlk = { edit.insertedHeader with instrs := edit.trimmed } :=
              Option.some.inj (hdstBlk.symm.trans hprepH)
            subst hEq; exact ⟨edit.insertedHeader, edit.beforeRemoval, rfl⟩
          · rw [hprepOther dst.val hdh] at hdstBlk; exact ⟨dstBlk, hdstBlk, rfl⟩
        rw [hparI]
        exact hInsWf.edgeArgTypes b blkI dst args dstBlkI hblkI (htermI.symm ▸ hedge) hdstBlkI
      usesInBounds := fun b blk hblk => by
        rw [hprepVt]
        by_cases hbh : b = h.val
        · subst hbh
          have hEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
            Option.some.inj (hblk.symm.trans hprepH)
          subst hEq
          obtain ⟨hinsI, htermI⟩ := hInsWf.usesInBounds h.val edit.insertedHeader edit.beforeRemoval
          refine ⟨fun ins hins => ?_, htermI⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hins
          obtain ⟨origRow, _, horigAt⟩ := htrimMap r _ (List.getElem?_eq_getElem hr)
          exact hinsI _ (List.mem_of_getElem? horigAt)
        · rw [hprepOther b hbh] at hblk
          exact hInsWf.usesInBounds b blk hblk
      edgesInBounds := fun b blk hblk => by
        rw [hprepBlen]
        by_cases hbh : b = h.val
        · subst hbh
          have hEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
            Option.some.inj (hblk.symm.trans hprepH)
          subst hEq
          obtain ⟨htI, hfI⟩ := hInsWf.edgesInBounds h.val edit.insertedHeader edit.beforeRemoval
          refine ⟨htI, fun ins fb hins hfb => ?_⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hins
          obtain ⟨origRow, _, horigAt⟩ := htrimMap r _ (List.getElem?_eq_getElem hr)
          exact hfI _ fb (List.mem_of_getElem? horigAt) hfb
        · rw [hprepOther b hbh] at hblk
          exact hInsWf.edgesInBounds b blk hblk
      noSwitch := fun b blk hblk => by
        by_cases hbh : b = h.val
        · subst hbh
          have hEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
            Option.some.inj (hblk.symm.trans hprepH)
          subst hEq; exact hInsWf.noSwitch h.val edit.insertedHeader edit.beforeRemoval
        · rw [hprepOther b hbh] at hblk
          exact hInsWf.noSwitch b blk hblk
      valTypesBound := by rw [edit.preparedEq]; exact hInsWf.valTypesBound
      nonDefInstrsBound := fun b blk hblk => by
        by_cases hbh : b = h.val
        · subst hbh
          have hEq : blk = { edit.insertedHeader with instrs := edit.trimmed } :=
            Option.some.inj (hblk.symm.trans hprepH)
          subst hEq; dsimp only
          have hbound := hInsWf.nonDefInstrsBound h.val edit.insertedHeader edit.beforeRemoval
          have hle : (edit.trimmed.val.filter (fun ins => (allInstrDests ins).isEmpty)).length ≤
              (edit.insertedHeader.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length := by
            rw [edit.removed]
            have hzip : ∀ (l : List ssa.SsaInstr) (n : Nat), (l.zipIdx n).map Prod.fst = l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ih => intro n; simp [List.zipIdx, ih]
            have hsub : (List.map Prod.fst (List.filter (fun x => x.2 != edit.index.val)
                edit.insertedHeader.instrs.val.zipIdx)).Sublist edit.insertedHeader.instrs.val := by
              have h1 := List.Sublist.map Prod.fst (List.filter_sublist (p := fun x : ssa.SsaInstr × Nat => x.2 != edit.index.val) (l := edit.insertedHeader.instrs.val.zipIdx))
              simpa [hzip] using h1
            exact List.Sublist.length_le (hsub.filter _)
          omega
        · rw [hprepOther b hbh] at hblk
          exact hInsWf.nonDefInstrsBound b blk hblk
    }
  -- 4. Stage C: `edit.substituted` (`apply_subst`) preserves `SsaFuncCoreWf`
  obtain ⟨_, hsubstMeta, hsubstLen, hsubstRows⟩ := RewriteSubst.apply_subst_rows edit.substituted
  have hafterVt : after.val_types = edit.prepared.val_types := by
    have h1 := congrArg ssa.SsaFunction.val_types hsubstMeta
    exact h1
  have hresLtB : edit.result.val < before.val_types.val.length := (List.getElem?_eq_some_iff.mp hresTy).1
  have hparamLtB : edit.parameter.val < before.val_types.val.length := (List.getElem?_eq_some_iff.mp hparamTy).1
  have hresNeParam : edit.result ≠ edit.parameter := by
    intro hEq
    have h1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
      ⟨edit.block, edit.atHeader, _, edit.start,
        by simp [allInstrDests, CoreToFullSsa.instrDests, List.mem_of_getElem? edit.dst]⟩
    have h2 : SsaDefSiteAt before edit.parameter h.val none :=
      ⟨edit.block, edit.atHeader, List.mem_of_getElem? hposAt⟩
    have ⟨_, hpEq⟩ := hwf.uniqueDef edit.result h.val (some edit.index.val) h.val none h1 (hEq ▸ h2)
    cases hpEq
  have ⟨hmapRes, hrestOther⟩ := hoist_rest_alias edit hresNeParam.symm (by have := (hoist_val_types_len_le edit).2; omega)
  have hvtBeforeMono : ∀ (v : Nat) (ty : ssa.ValType),
      before.val_types.val[v]? = some ty → edit.prepared.val_types.val[v]? = some ty := by
    intro v ty hv
    rw [edit.preparedEq]
    exact (edgeRewrites_struct edit.emitted).2.2.2.2.2.2.2.2.1 v ty hv
  have hmapTy : ∀ (u : ssa.ValId),
      edit.prepared.val_types.val[(edit.rest.val[u.val]?.getD u).val]? = edit.prepared.val_types.val[u.val]? := by
    intro u
    by_cases hu : u = edit.result
    · subst hu
      rw [hmapRes, hvtBeforeMono _ _ hparamTy, hvtBeforeMono _ _ hresTy]
    · rw [hrestOther u hu]
  have hmapLt : ∀ (u : ssa.ValId), u.val < edit.prepared.val_types.val.length →
      (edit.rest.val[u.val]?.getD u).val < edit.prepared.val_types.val.length := by
    intro u hu
    by_cases hEq : u = edit.result
    · subst hEq
      rw [hmapRes]
      exact (List.getElem?_eq_some_iff.mp (hvtBeforeMono _ _ hparamTy)).1
    · rw [hrestOther u hEq]; exact hu
  have hblkBack : ∀ (b : Nat) (blkA : ssa.SsaBlock), after.blocks.val[b]? = some blkA →
      ∃ blkP, edit.prepared.blocks.val[b]? = some blkP ∧ RewriteSubst.Block edit.rest blkP blkA := by
    intro b blkA hblkA
    have hbLt : b < edit.prepared.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp hblkA).1; omega
    obtain ⟨blkA', hblkA', hrow⟩ := hsubstRows b (edit.prepared.blocks.val[b]'hbLt) (List.getElem?_eq_getElem hbLt)
    have hEq : blkA' = blkA := Option.some.inj (hblkA'.symm.trans hblkA)
    exact ⟨edit.prepared.blocks.val[b]'hbLt, List.getElem?_eq_getElem hbLt, hEq ▸ hrow⟩
  have hdefSame : ∀ v b pos, SsaDefSiteAt after v b pos → SsaDefSiteAt edit.prepared v b pos := by
    intro v b pos ⟨blkA, hblkA, hsite⟩
    obtain ⟨blkP, hblkP, _, hparEq, hinsRows, _⟩ := hblkBack b blkA hblkA
    cases pos with
    | none => exact ⟨blkP, hblkP, hparEq ▸ hsite⟩
    | some row =>
      obtain ⟨insA, hinsA, hmemA⟩ := hsite
      have hrowLt : row < blkP.instrs.val.length := by
        have := (List.getElem?_eq_some_iff.mp hinsA).1; have := hinsRows.1; omega
      obtain ⟨insA', hinsA', hsub⟩ := hinsRows.2 row (blkP.instrs.val[row]'hrowLt) (List.getElem?_eq_getElem hrowLt)
      have hEq : insA' = insA := Option.some.inj (hinsA'.symm.trans hinsA)
      subst hEq
      have hdestEq := (instr_subst_uses_preserves hsub).1
      exact ⟨blkP, hblkP, blkP.instrs.val[row]'hrowLt, List.getElem?_eq_getElem hrowLt, hdestEq ▸ hmemA⟩
  refine {
    blocksBound := by rw [← hsubstLen]; exact hPrepWf.blocksBound
    uniqueDef := fun v b1 p1 b2 p2 h1 h2 =>
      hPrepWf.uniqueDef v b1 p1 b2 p2 (hdefSame v b1 p1 h1) (hdefSame v b2 p2 h2)
    defsInBounds := fun v b pos h => by
      rw [hafterVt]; exact hPrepWf.defsInBounds v b pos (hdefSame v b pos h)
    bsStartMatchTypes := fun b blkA row dsts argsA fail res param hblkA hinsA hdst harg => by
      rw [hafterVt]
      obtain ⟨blkP, hblkP, _, _, hinsRows, _⟩ := hblkBack b blkA hblkA
      have hrowLt : row < blkP.instrs.val.length := by
        have := (List.getElem?_eq_some_iff.mp hinsA).1; have := hinsRows.1; omega
      obtain ⟨insA', hinsA', hsub⟩ := hinsRows.2 row (blkP.instrs.val[row]'hrowLt) (List.getElem?_eq_getElem hrowLt)
      have hEq : insA' = .Prim dsts .BsStartMatch argsA (some fail) := Option.some.inj (hinsA'.symm.trans hinsA)
      obtain ⟨argsP, hinsP, hargsMap⟩ := (instr_subst_uses_preserves hsub).2.2.1 dsts argsA fail hEq
      have h0Lt : 0 < argsP.val.length := by
        have := (List.getElem?_eq_some_iff.mp harg).1; rw [hargsMap, List.length_map] at this; exact this
      rw [hargsMap, List.getElem?_map, List.getElem?_eq_getElem h0Lt, Option.map_some, Option.some.injEq] at harg
      subst harg
      obtain ⟨hr, hp⟩ := hPrepWf.bsStartMatchTypes b blkP row dsts argsP fail res (argsP.val[0]'h0Lt)
        hblkP (hinsP ▸ List.getElem?_eq_getElem hrowLt) hdst (List.getElem?_eq_getElem h0Lt)
      exact ⟨hr, (hmapTy _).trans hp⟩
    edgeArgTypes := fun b blkA dst argsA dstBlkA hblkA hedgeA hdstBlkA => by
      rw [hafterVt]
      obtain ⟨blkP, hblkP, _, _, _, htermSub⟩ := hblkBack b blkA hblkA
      obtain ⟨dstBlkP, hdstBlkP, _, hdstParEq, _, _⟩ := hblkBack dst.val dstBlkA hdstBlkA
      obtain ⟨argsP, hedgeP, hargsMap⟩ := (term_subst_uses_preserves htermSub).1 dst argsA hedgeA
      obtain ⟨hlenP, htyP⟩ := hPrepWf.edgeArgTypes b blkP dst argsP dstBlkP hblkP hedgeP hdstBlkP
      rw [hdstParEq]
      refine ⟨by rw [hargsMap, List.length_map, hlenP], fun k hk hk' => ?_⟩
      have hkP : k < argsP.length := by rw [hargsMap, List.length_map] at hk; exact hk
      have hargK : argsA[k]'hk = edit.rest.val[(argsP[k]'hkP).val]?.getD (argsP[k]'hkP) := by
        simp [hargsMap]
      rw [hargK, hmapTy, htyP k hkP hk']
    usesInBounds := fun b blkA hblkA => by
      rw [hafterVt]
      obtain ⟨blkP, hblkP, _, _, hinsRows, htermSub⟩ := hblkBack b blkA hblkA
      obtain ⟨hinsP, usP, husP, husPLt⟩ := hPrepWf.usesInBounds b blkP hblkP
      refine ⟨fun insA hinsA => ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hinsA
        have hrP : r < blkP.instrs.val.length := by have := hinsRows.1; omega
        obtain ⟨insA', hinsA', hsub⟩ := hinsRows.2 r (blkP.instrs.val[r]'hrP) (List.getElem?_eq_getElem hrP)
        have hEq : insA' = blkA.instrs.val[r]'hr :=
          Option.some.inj (hinsA'.symm.trans (List.getElem?_eq_getElem hr))
        subst hEq
        obtain ⟨us, hus, husLt⟩ := hinsP _ (List.getElem_mem hrP)
        obtain ⟨us', hus', hus'Map⟩ := (instr_subst_uses_preserves hsub).2.2.2 us hus
        refine ⟨us', hus', fun u hu => ?_⟩
        rw [hus'Map, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        exact hmapLt v (husLt v hv)
      · obtain ⟨us', hus', hus'Map⟩ := (term_subst_uses_preserves htermSub).2 usP husP
        refine ⟨us', hus', fun u hu => ?_⟩
        rw [hus'Map, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        exact hmapLt v (husPLt v hv)
    edgesInBounds := fun b blkA hblkA => by
      rw [← hsubstLen]
      obtain ⟨blkP, hblkP, _, _, hinsRows, htermSub⟩ := hblkBack b blkA hblkA
      obtain ⟨htP, hfP⟩ := hPrepWf.edgesInBounds b blkP hblkP
      refine ⟨fun dst argsA hedgeA => ?_, fun insA fb hinsA hfb => ?_⟩
      · obtain ⟨argsP, hedgeP, _⟩ := (term_subst_uses_preserves htermSub).1 dst argsA hedgeA
        exact htP dst argsP hedgeP
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hinsA
        have hrP : r < blkP.instrs.val.length := by have := hinsRows.1; omega
        obtain ⟨insA', hinsA', hsub⟩ := hinsRows.2 r (blkP.instrs.val[r]'hrP) (List.getElem?_eq_getElem hrP)
        have hEq : insA' = blkA.instrs.val[r]'hr :=
          Option.some.inj (hinsA'.symm.trans (List.getElem?_eq_getElem hr))
        subst hEq
        exact hfP _ fb (List.getElem_mem hrP) ((instr_subst_uses_preserves hsub).2.1 fb |>.mp hfb)
    noSwitch := fun b blkA hblkA => by
      obtain ⟨blkP, hblkP, _, _, _, htermSub⟩ := hblkBack b blkA hblkA
      have hns := hPrepWf.noSwitch b blkP hblkP
      cases htmP : blkP.term with
      | Switch _ _ _ _ _ => rw [htmP] at hns; exact False.elim hns
      | Return _ | Jump _ _ | TailCallDirect _ _ | TailCallBif _ _ =>
        rw [htmP] at htermSub; simp only [opt.ir.term_subst_uses, lift, bind_ok] at htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        rw [← Result.ok_injective htermSub]; trivial
      | Branch _ _ _ _ _ | TailCallApply _ _ _ =>
        rw [htmP] at htermSub; simp only [opt.ir.term_subst_uses, lift, bind_ok] at htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        rw [← Result.ok_injective htermSub]; trivial
      | Raise _ _ =>
        rw [htmP] at htermSub; simp only [opt.ir.term_subst_uses] at htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        rw [← Result.ok_injective htermSub]; trivial
      | Unreachable =>
        rw [htmP] at htermSub; simp only [opt.ir.term_subst_uses] at htermSub
        rw [← Result.ok_injective htermSub]; trivial
      | TailCallFun _ _ =>
        rw [htmP] at htermSub; simp only [opt.ir.term_subst_uses, lift, bind_ok] at htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        obtain ⟨_, _, htermSub⟩ := (bind_eq_ok _ _ _).mp htermSub
        rw [← Result.ok_injective htermSub]; trivial
    valTypesBound := hafterVt ▸ hPrepWf.valTypesBound
    nonDefInstrsBound := fun b blkA hblkA => by
      obtain ⟨blkP, hblkP, _, _, hinsRows, _⟩ := hblkBack b blkA hblkA
      have hbound := hPrepWf.nonDefInstrsBound b blkP hblkP
      have hflen : (blkA.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length =
          (blkP.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length := by
        rw [← filter_range_len_eq blkA.instrs.val, ← filter_range_len_eq blkP.instrs.val, hinsRows.1]
        congr 1
        apply List.filter_congr
        intro r hr
        have hrP : r < blkP.instrs.val.length := hinsRows.1 ▸ List.mem_range.mp hr
        obtain ⟨insA', hinsA', hsub⟩ := hinsRows.2 r (blkP.instrs.val[r]'hrP) (List.getElem?_eq_getElem hrP)
        rw [List.getElem?_eq_getElem hrP, hinsA']
        exact congrArg List.isEmpty (instr_subst_uses_preserves hsub).1
      omega
  }

/-- **Multi-Step `HoistChain` Propagation of `SsaFuncCoreWf` (`hoistChain_ssaFuncCoreWf`):**
If `SsaFuncCoreWf f₀` holds ONCE on the initial function `f₀` and every step along `HoistChain f₀ fi`
satisfies the arena-capacity bound `vtBound`, then `SsaFuncCoreWf f` holds for EVERY reachable
function `f` in `HoistChain f₀ fi`! -/
theorem hoistChain_ssaFuncCoreWf {f₀ f : ssa.SsaFunction} {fi : Usize}
    (hinit : SsaFuncCoreWf f₀)
    (hvtAll : ∀ {a b : ssa.SsaFunction} {fx gx : opt.facts.Facts} {h : Usize}
      (edit : Hoist a b fx gx fi h),
      HoistChain f₀ fi a → 0 < h.val →
      SoleUseAtStart a h edit.index edit.parameter →
      HasContextEdge a edit.position edit.marks edit.incoming →
      a.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (hchain : HoistChain f₀ fi f) :
    SsaFuncCoreWf f := by
  induction hchain with
  | refl => exact hinit
  | step hprev hpos edit hsole hctx ih =>
    exact hoist_preserves_ssaFuncCoreWf edit ih (hvtAll edit hprev hpos hsole hctx)

/-! ### 4. Explicit `arity = 1` Non-Vacuous Witness of `HoistProgramInitWf ∧ SsaFuncCoreWf ∧ HoistSsaAvailability` -/

/-- Explicit concrete `arity = 1` function and program witnessing `HoistProgramInitWf`,
the strengthened `SsaFuncCoreWf` (all 10 fields), AND `HoistSsaAvailability` simultaneously
(0 `sorry`, 0 `native_decide`). -/
theorem hoistInitAndCoreWf_arity1_satisfiable_example :
    ∃ (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) (external : Exports),
      p.functions.val[fi.val]? = some f ∧
      f.arity.val = 1 ∧
      HoistProgramInitWf p fi f external ∧
      SsaFuncCoreWf f ∧
      Nonempty (HoistSsaAvailability f) := by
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
  let ext0 : Exports := fun _ _ _ => .undefined
  refine ⟨p0, 0#usize, f0, ext0, by simp [p0, alloc.vec.Vec.from_val], rfl, ?_, ?_, ?_⟩
  · refine {
      idMatchesIndex := fun i g hg => by
        cases i with
        | zero => simp [p0, f0, alloc.vec.Vec.from_val] at hg; subst hg; rfl
        | succ k => simp [p0, alloc.vec.Vec.from_val] at hg
      entryParamLenEq := fun eb heb => by
        simp [f0, alloc.vec.Vec.from_val] at heb
        subst heb
        simp [f0, blk0, alloc.vec.Vec.from_val]
      exportArityFi := fun m n a _ heid _ => by
        have : (CoreToFullSsa.programLink (funIndex := none) p0).exportId m n a = none := rfl
        rw [this] at heid; cases heid
      externalNoMod := fun _ _ _ _ _ hext => by cases hext
    }
  · refine {
      blocksBound := by decide
      uniqueDef := fun v b₁ p₁ b₂ p₂ h₁ h₂ => by
        have honly : ∀ b pos, SsaDefSiteAt f0 v b pos → b = 0 ∧ pos = none := by
          intro b pos ⟨blk, hblk, hsite⟩
          cases b with
          | zero =>
            simp [f0, alloc.vec.Vec.from_val] at hblk
            subst hblk
            cases pos with
            | none => exact ⟨rfl, rfl⟩
            | some r =>
              obtain ⟨ins, hins, _⟩ := hsite
              simp [blk0, alloc.vec.Vec.new] at hins
          | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
        obtain ⟨rfl, rfl⟩ := honly b₁ p₁ h₁
        obtain ⟨rfl, rfl⟩ := honly b₂ p₂ h₂
        exact ⟨rfl, rfl⟩
      defsInBounds := fun v b pos ⟨blk, hblk, hsite⟩ => by
        cases b with
        | zero =>
          simp [f0, alloc.vec.Vec.from_val] at hblk
          subst hblk
          cases pos with
          | none =>
            simp [blk0, alloc.vec.Vec.from_val] at hsite
            subst hsite
            decide
          | some r =>
            obtain ⟨ins, hins, _⟩ := hsite
            simp [blk0, alloc.vec.Vec.new] at hins
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      bsStartMatchTypes := fun b blk _ _ _ _ _ _ hblk hins _ _ => by
        cases b with
        | zero =>
          simp [f0, alloc.vec.Vec.from_val] at hblk
          subst hblk
          simp [blk0, alloc.vec.Vec.new] at hins
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      edgeArgTypes := fun b blk _ _ _ hblk hedge _ => by
        cases b with
        | zero =>
          simp [f0, alloc.vec.Vec.from_val] at hblk
          subst hblk
          cases hedge
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      usesInBounds := fun b blk hblk => by
        cases b with
        | zero =>
          simp [f0, alloc.vec.Vec.from_val] at hblk
          subst hblk
          exact ⟨fun ins hins => by simp [blk0, alloc.vec.Vec.new] at hins,
            alloc.vec.Vec.new ssa.ValId, rfl, fun u hu => by simp [alloc.vec.Vec.new] at hu⟩
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      edgesInBounds := fun b blk hblk => by
        cases b with
        | zero =>
          simp [f0, alloc.vec.Vec.from_val] at hblk
          subst hblk
          exact ⟨fun _ _ h => (by cases h), fun _ _ hins _ => by simp [blk0, alloc.vec.Vec.new] at hins⟩
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      noSwitch := fun b blk hblk => by
        cases b with
        | zero => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; trivial
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
      valTypesBound := by decide
      nonDefInstrsBound := fun b blk hblk => by
        cases b with
        | zero => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk0, alloc.vec.Vec.new]
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
    }
  · refine ⟨{
      blkDef := fun _ _ => False
      entryDef := fun _ _ _ h => False.elim h
      edgeDef := fun _ _ _ _ _ _ _ _ _ h => False.elim h
      failEdgeDef := fun _ _ _ _ _ _ _ _ _ h => False.elim h
      jumpUseDef := fun b blk _ _ hblk htm _ _ => by
        cases b with
        | zero => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk0] at htm
        | succ k => simp [f0, alloc.vec.Vec.from_val] at hblk
    }⟩

/-- Explicit concrete **2-block** `arity = 1` function with a real `.Jump` edge (`blk0 → blk1`)
and a genuinely non-empty `blkDef` witnessing `HoistProgramInitWf`, all 10 fields of
`SsaFuncCoreWf`, and `HoistSsaAvailability` simultaneously (closes #512 `P3-1`; 0 `sorry`,
0 `native_decide`). -/
theorem hoistInitAndCoreWf_arity1_twoBlock_satisfiable_example :
    ∃ (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) (external : Exports),
      p.functions.val[fi.val]? = some f ∧
      f.arity.val = 1 ∧
      f.blocks.val.length = 2 ∧
      HoistProgramInitWf p fi f external ∧
      SsaFuncCoreWf f ∧
      ∃ (avail : HoistSsaAvailability f), avail.blkDef 0 0#u32 ∧ avail.blkDef 1 1#u32 := by
  let blk0 : ssa.SsaBlock := {
    id := 0#u32
    params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    instrs := alloc.vec.Vec.new ssa.SsaInstr
    term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
  }
  let blk1 : ssa.SsaBlock := {
    id := 1#u32
    params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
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
    blocks := alloc.vec.Vec.from [blk0, blk1] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
  }
  let p0 : ssa.SsaProgram := {
    atom_table := alloc.vec.Vec.new String
    functions := alloc.vec.Vec.from [f0] (by scalar_tac)
    exports := alloc.vec.Vec.new (U32 × U32 × U32 × ssa.FuncId)
    literals := alloc.vec.Vec.new ssa.LitNode
    on_load := alloc.vec.Vec.new ssa.FuncId
    records := alloc.vec.Vec.new ssa.SsaRecordDef
  }
  let ext0 : Exports := fun _ _ _ => .undefined
  refine ⟨p0, 0#usize, f0, ext0, by simp [p0, alloc.vec.Vec.from_val], rfl,
    by simp [f0, alloc.vec.Vec.from_val], ?_, ?_, ?_⟩
  · refine {
      idMatchesIndex := fun i g hg => by
        cases i with
        | zero => simp [p0, f0, alloc.vec.Vec.from_val] at hg; subst hg; rfl
        | succ k => simp [p0, alloc.vec.Vec.from_val] at hg
      entryParamLenEq := fun eb heb => by
        simp [f0, alloc.vec.Vec.from_val] at heb
        subst heb
        simp [f0, blk0, alloc.vec.Vec.from_val]
      exportArityFi := fun m n a _ heid _ => by
        have : (CoreToFullSsa.programLink (funIndex := none) p0).exportId m n a = none := rfl
        rw [this] at heid; cases heid
      externalNoMod := fun _ _ _ _ _ hext => by cases hext
    }
  · refine {
      blocksBound := by decide
      uniqueDef := fun v b₁ p₁ b₂ p₂ h₁ h₂ => by
        have honly : ∀ b pos, SsaDefSiteAt f0 v b pos →
            (b = 0 ∧ pos = none ∧ v = 0#u32) ∨ (b = 1 ∧ pos = none ∧ v = 1#u32) := by
          intro b pos ⟨blk, hblk, hsite⟩
          match b with
          | 0 =>
            simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
            cases pos with
            | none => simp [blk0, alloc.vec.Vec.from_val] at hsite; exact Or.inl ⟨rfl, rfl, hsite⟩
            | some r => obtain ⟨ins, hins, _⟩ := hsite; simp [blk0, alloc.vec.Vec.new] at hins
          | 1 =>
            simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
            cases pos with
            | none => simp [blk1, alloc.vec.Vec.from_val] at hsite; exact Or.inr ⟨rfl, rfl, hsite⟩
            | some r => obtain ⟨ins, hins, _⟩ := hsite; simp [blk1, alloc.vec.Vec.new] at hins
          | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
        rcases honly b₁ p₁ h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases honly b₂ p₂ h₂ with ⟨rfl, rfl, hEq⟩ | ⟨rfl, rfl, hEq⟩
        · exact ⟨rfl, rfl⟩
        · cases hEq
        · cases hEq
        · exact ⟨rfl, rfl⟩
      defsInBounds := fun v b pos ⟨blk, hblk, hsite⟩ => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          cases pos with
          | none => simp [blk0, alloc.vec.Vec.from_val] at hsite; subst hsite; decide
          | some r => obtain ⟨ins, hins, _⟩ := hsite; simp [blk0, alloc.vec.Vec.new] at hins
        | 1 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          cases pos with
          | none => simp [blk1, alloc.vec.Vec.from_val] at hsite; subst hsite; decide
          | some r => obtain ⟨ins, hins, _⟩ := hsite; simp [blk1, alloc.vec.Vec.new] at hins
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      bsStartMatchTypes := fun b blk _ _ _ _ _ _ hblk hins _ _ => by
        match b with
        | 0 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk0, alloc.vec.Vec.new] at hins
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk1, alloc.vec.Vec.new] at hins
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      edgeArgTypes := fun b blk dst args dstBlk hblk hedge hdstBlk => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          cases hedge with
          | jump =>
            simp [f0, alloc.vec.Vec.from_val] at hdstBlk; subst hdstBlk
            refine ⟨by simp [blk1, alloc.vec.Vec.from_val], fun k hk hk' => ?_⟩
            have hk0 : k = 0 := by simp [alloc.vec.Vec.from_val] at hk; omega
            subst hk0; simp [f0, blk1, alloc.vec.Vec.from_val]
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; cases hedge
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      usesInBounds := fun b blk hblk => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          refine ⟨fun ins hins => by simp [blk0, alloc.vec.Vec.new] at hins, ?_⟩
          let s0 : Slice ssa.ValId := (alloc.vec.Vec.from [0#u32] (by scalar_tac)).deref
          have hs0Val : s0.val = [0#u32] := by simp [s0, BeamcProofs.Ssa.deref_val, alloc.vec.Vec.from_val]
          have hlt0 : (0#usize : Usize) < s0.len := by change 0 < s0.val.length; rw [hs0Val]; simp
          have hidx0 : Slice.index_usize s0 0#usize = ok 0#u32 := by simp [Slice.index_usize, hs0Val]
          obtain ⟨u1, hu1, hu1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) 0#u32 (by simp [alloc.vec.Vec.new]; scalar_tac))
          obtain ⟨k1, hk1, hk1Val⟩ := usize_add_one_ok 0#usize (by scalar_tac)
          have hnotLt1 : ¬ k1 < s0.len := by
            intro h; have : k1.val < s0.val.length := h; rw [hs0Val] at this; simp at hk1Val this; omega
          refine ⟨u1, ?_, fun u hu => ?_⟩
          · unfold opt.ir.term_uses opt.ir.push_all opt.ir.push_all_loop
            change loop (fun x => opt.ir.push_all_loop.body s0 x.1 x.2) (alloc.vec.Vec.new ssa.ValId, 0#usize) = ok u1
            rw [loop]
            simp only [opt.ir.push_all_loop.body, hlt0, ↓reduceIte, hidx0, bind_ok, hu1, hk1]
            rw [loop]
            simp only [hnotLt1, ↓reduceIte, bind_ok]
          · simp [hu1Val, alloc.vec.Vec.new] at hu; subst hu; decide
        | 1 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          exact ⟨fun ins hins => by simp [blk1, alloc.vec.Vec.new] at hins,
            alloc.vec.Vec.new ssa.ValId, rfl, fun u hu => by simp [alloc.vec.Vec.new] at hu⟩
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      edgesInBounds := fun b blk hblk => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          refine ⟨fun dst args hedge => ?_, fun _ _ hins _ => by simp [blk0, alloc.vec.Vec.new] at hins⟩
          cases hedge; decide
        | 1 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          exact ⟨fun _ _ h => (by cases h), fun _ _ hins _ => by simp [blk1, alloc.vec.Vec.new] at hins⟩
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      noSwitch := fun b blk hblk => by
        match b with
        | 0 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; trivial
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; trivial
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      valTypesBound := by decide
      nonDefInstrsBound := fun b blk hblk => by
        match b with
        | 0 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk0, alloc.vec.Vec.new]
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk1, alloc.vec.Vec.new]
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
    }
  · refine ⟨{
      blkDef := fun b v => (b = 0 ∧ v = 0#u32) ∨ (b = 1 ∧ (v = 0#u32 ∨ v = 1#u32))
      entryDef := fun eb v heb hdef => by
        simp [f0, alloc.vec.Vec.from_val] at heb; subst heb
        rcases hdef with ⟨_, rfl⟩ | ⟨h01, _⟩
        · simp [blk0, alloc.vec.Vec.from_val]
        · omega
      edgeDef := fun b blk dst args dstBlk v hblk hedge hdstBlk hdef => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          cases hedge with
          | jump =>
            simp [f0, alloc.vec.Vec.from_val] at hdstBlk; subst hdstBlk
            rcases hdef with ⟨h10, _⟩ | ⟨_, rfl | rfl⟩
            · simp at h10
            · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inl (by simp [blk1, alloc.vec.Vec.from_val])
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; cases hedge
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      failEdgeDef := fun b blk _ _ _ _ hblk hins _ _ => by
        match b with
        | 0 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk0, alloc.vec.Vec.new] at hins
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk1, alloc.vec.Vec.new] at hins
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
      jumpUseDef := fun b blk dst args hblk htm u hu => by
        match b with
        | 0 =>
          simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk
          simp [blk0] at htm; rcases htm with ⟨_, rfl⟩
          simp [alloc.vec.Vec.from_val] at hu; subst hu
          exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        | 1 => simp [f0, alloc.vec.Vec.from_val] at hblk; subst hblk; simp [blk1] at htm
        | _ + 2 => simp [f0, alloc.vec.Vec.from_val] at hblk
    }, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩

end BeamcProofs.Opt.Extracted.Bsm

