import BeamcProofs.Opt.Extracted.BsmFuncWfChain
import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Ssa.VerifyBuildSegments

/-!
# Front A-19: Constructive `HoistSsaAvailability` Preservation Across `HoistChain` & Verifier Bridge

This module closes the final per-step static assumption (`havail`) on `Pipeline.hoist_function_refines_initWf`
and `ProductionOptStage.ofBsmConcrete`:

1. **Path-Based Availability (`CfgPath`, `DefinedOnPath`, `PathAvail`, `HasPathAvailability`):**
   - For any `f : ssa.SsaFunction`, `PathAvail f b v` ("value `v` is defined along every CFG path from
     entry `0` to block `b`") automatically satisfies `entryDef`, `edgeDef`, and `failEdgeDef`, leaving
     only the `Prop`-valued `HasPathAvailability f` (`jumpUseDef`).
   - Conversely, any `avail : HoistSsaAvailability f` implies `HasPathAvailability f`.
2. **Single-Step & Multi-Step Preservation (`hoist_preserves_pathAvailability`, `hoistChain_pathAvailability`,
   `hoist_preserves_ssaAvailability`, `hoistChain_ssaAvailability`):**
   - Every accepted `edit : Hoist before after facts next fi h` (with `0 < h.val`, `SsaFuncCoreWf before`,
     and `vtBound`) preserves `HasPathAvailability` (and hence `HoistSsaAvailability`), proved via path
     translation from `after` back to `before` combined with `header_start_shape`, `edit.noSideEntries`,
     `block_succs_ok_of_coreWf` + `block_succs_complete_of_ok`, and `hoist_failure_term_no_hdrParam`.
   - Induction on `HoistChain f₀ fi` yields `hoistChain_pathAvailability` and `hoistChain_ssaAvailability`,
     so callers supply `HoistSsaAvailability f₀` **once** on the initial function only.
3. **Verifier Bridge (`SegGraphSound`, `HoistSsaAvailability.ofVerifyCode`):**
   - Connects `BeamcProofs.Ssa.verify_code_def_before_use` (`ssa.verify.verify_code f = ok 0#u8`) to
     `HoistSsaAvailability f` via the minimal segment-graph bridge `SegGraphSound f g`.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (bind_eq_ok)

/-! ### 1. Path-Based SSA Availability (`CfgPath`, `DefinedOnPath`, `PathAvail`, `HasPathAvailability`) -/

/-- A finite CFG execution path in `f` starting at entry block `0` and ending at block `b`. -/
inductive CfgPath (f : ssa.SsaFunction) : Nat → Type where
  | start {entryBlk : ssa.SsaBlock} (h0 : f.blocks.val[0]? = some entryBlk) : CfgPath f 0
  | jumpStep {b : Nat} {blk dstBlk : ssa.SsaBlock} {dst : ssa.BlockId} {args : List ssa.ValId}
      (prev : CfgPath f b)
      (hblk : f.blocks.val[b]? = some blk)
      (hedge : TermJumpEdge blk.term dst args)
      (hdst : f.blocks.val[dst.val]? = some dstBlk) :
      CfgPath f dst.val
  | failStep {b : Nat} {blk : ssa.SsaBlock} {row : Nat} {ins : ssa.SsaInstr} {fb : ssa.BlockId}
      (prev : CfgPath f b)
      (hblk : f.blocks.val[b]? = some blk)
      (hrow : blk.instrs.val[row]? = some ins)
      (hfb : InstrFailBlock ins fb) :
      CfgPath f fb.val

/-- Whether value `v` is guaranteed defined upon arriving at the end of `p : CfgPath f b`. -/
def DefinedOnPath (f : ssa.SsaFunction) : {b : Nat} → CfgPath f b → ssa.ValId → Prop
  | _, @CfgPath.start _ entryBlk _, v =>
      v ∈ entryBlk.params.val
  | _, @CfgPath.jumpStep _ _ blk dstBlk _ _ prev _ _ _, v =>
      DefinedOnPath f prev v ∨
      (∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ v ∈ allInstrDests ins) ∨
      v ∈ dstBlk.params.val
  | _, @CfgPath.failStep _ _ blk row _ _ prev _ _ _, v =>
      DefinedOnPath f prev v ∨
      (∃ k ins', k < row ∧ blk.instrs.val[k]? = some ins' ∧ v ∈ allInstrDests ins')

/-- Value `v` is available on entry to block `b` iff it is defined on every CFG path to `b`. -/
def PathAvail (f : ssa.SsaFunction) (b : Nat) (v : ssa.ValId) : Prop :=
  ∀ p : CfgPath f b, DefinedOnPath f p v

/-- Purely `Prop`-valued SSA availability: every `.Jump` argument is either `PathAvail` on entry
to its block or defined by an instruction in that block. -/
def HasPathAvailability (f : ssa.SsaFunction) : Prop :=
  ∀ (b : Nat) (blk : ssa.SsaBlock) (dst : ssa.BlockId) (args : Specret.Values),
    f.blocks.val[b]? = some blk →
    blk.term = .Jump dst args →
    ∀ u ∈ args.val,
      PathAvail f b u ∨
      ∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ u ∈ allInstrDests ins

/-- Any `HoistSsaAvailability f` certificate implies `PathAvail f`. -/
theorem HoistSsaAvailability.toPathAvail {f : ssa.SsaFunction} (avail : HoistSsaAvailability f)
    {b : Nat} {v : ssa.ValId} (hdef : avail.blkDef b v) :
    PathAvail f b v := by
  intro p
  induction p with
  | start h0 =>
    exact avail.entryDef _ v h0 hdef
  | jumpStep prev hblk hedge hdst ih =>
    rcases avail.edgeDef _ _ _ _ _ v hblk hedge hdst hdef with hparam | hprev | hins
    · exact Or.inr (Or.inr hparam)
    · exact Or.inl (ih hprev)
    · exact Or.inr (Or.inl hins)
  | failStep prev hblk hrow hfb ih =>
    rcases avail.failEdgeDef _ _ _ _ _ v hblk hrow hfb hdef with hprev | hins
    · exact Or.inl (ih hprev)
    · exact Or.inr hins

/-- Any `HoistSsaAvailability f` implies `HasPathAvailability f`. -/
theorem HoistSsaAvailability.toHasPathAvailability {f : ssa.SsaFunction}
    (avail : HoistSsaAvailability f) : HasPathAvailability f := by
  intro b blk dst args hblk htm u hu
  rcases avail.jumpUseDef b blk dst args hblk htm u hu with hdef | hins
  · exact Or.inl (avail.toPathAvail hdef)
  · exact Or.inr hins

/-- Construct `HoistSsaAvailability f` from `HasPathAvailability f`: `entryDef`, `edgeDef`, and
`failEdgeDef` hold unconditionally for `PathAvail f`. -/
def HoistSsaAvailability.ofPathAvail (f : ssa.SsaFunction) (hjump : HasPathAvailability f) :
    HoistSsaAvailability f where
  blkDef := PathAvail f
  entryDef := fun entryBlk v h0 hpa => hpa (.start h0)
  edgeDef := fun b blk dst args dstBlk v hblk hedge hdst hpa => by
    by_cases hparam : v ∈ dstBlk.params.val
    · exact Or.inl hparam
    · by_cases hins : ∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ v ∈ allInstrDests ins
      · exact Or.inr (Or.inr hins)
      · refine Or.inr (Or.inl fun p => ?_)
        rcases hpa (.jumpStep p hblk hedge hdst) with hp | hi | hpr
        · exact hp
        · exact False.elim (hins hi)
        · exact False.elim (hparam hpr)
  failEdgeDef := fun b blk row ins fb v hblk hrow hfb hpa => by
    by_cases hins : ∃ k ins', k < row ∧ blk.instrs.val[k]? = some ins' ∧ v ∈ allInstrDests ins'
    · exact Or.inr hins
    · refine Or.inl fun p => ?_
      rcases hpa (.failStep p hblk hrow hfb) with hp | hi
      · exact hp
      · exact False.elim (hins hi)
  jumpUseDef := hjump

/-! ### 2. Substitution & Hoist Structural Helpers -/

private theorem avail_cast_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

private def avail_usize_of_lt {α : Type} {n : Nat} {v : alloc.vec.Vec α} (h : n < v.val.length) : Usize :=
  UScalar.ofNatCore n (by have := v.property; scalar_tac)

private theorem instr_subst_uses_dests_and_fail {ins ins' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (h : opt.ir.instr_subst_uses ins table = ok ins') :
    allInstrDests ins' = allInstrDests ins ∧
    ∀ fb, InstrFailBlock ins' fb ↔ InstrFailBlock ins fb := by
  cases ins with
  | RecvWait ot _ =>
    unfold opt.ir.instr_subst_uses at h
    cases ot with
    | none => cases Result.ok_injective h; exact ⟨rfl, fun _ => Iff.rfl⟩
    | some _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h; exact ⟨rfl, fun _ => Iff.rfl⟩
  | _ =>
    unfold opt.ir.instr_subst_uses at h
    dsimp only [alloc.vec.Vec.deref_mut] at h
    try simp only [lift] at h
    try simp only [bind_ok] at h
    first
    | (cases Result.ok_injective h; exact ⟨rfl, fun _ => Iff.rfl⟩)
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
       first
       | (cases Result.ok_injective h; exact ⟨rfl, fun _ => by (try cases ‹Option ssa.BlockId›) <;> simp [InstrFailBlock]⟩)
       | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          first
          | (cases Result.ok_injective h; exact ⟨rfl, fun _ => by (try cases ‹Option ssa.BlockId›) <;> simp [InstrFailBlock]⟩)
          | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
             cases Result.ok_injective h; exact ⟨rfl, fun _ => by cases ‹Option ssa.BlockId› <;> simp [InstrFailBlock]⟩)))

private theorem term_subst_uses_edges_and_jump {tm tm' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (hns : match tm with | .Switch _ _ _ _ _ => False | _ => True)
    (h : opt.ir.term_subst_uses tm table = ok tm') :
    (∀ dst args', TermJumpEdge tm' dst args' → ∃ args, TermJumpEdge tm dst args) ∧
    (∀ dst args', tm' = .Jump dst args' →
      ∃ args, tm = .Jump dst args ∧ args'.val.length = args.val.length ∧
        ∀ k (hk : k < args.val.length),
          args'.val[k]? = some (table.val[(args.val[k]'hk).val]?.getD (args.val[k]'hk))) := by
  cases tm with
  | Switch _ _ _ _ _ => exact False.elim hns
  | Unreachable =>
    unfold opt.ir.term_subst_uses at h
    cases Result.ok_injective h
    exact ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
  | Return _ | TailCallDirect _ _ | TailCallBif _ _ _ =>
    unfold opt.ir.term_subst_uses at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
  | Raise _ _ =>
    unfold opt.ir.term_subst_uses at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
  | TailCallFun _ _ =>
    unfold opt.ir.term_subst_uses at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
  | TailCallApply _ _ _ =>
    unfold opt.ir.term_subst_uses at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
  | Jump t args =>
    unfold opt.ir.term_subst_uses at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have hmap : s1.val = args.val.map (fun id => table.val[id.val]?.getD id) :=
      RewriteSubst.operand_rows hs1
    refine ⟨fun dst _ he => ?_, fun dst args' he => ?_⟩
    · cases he; exact ⟨args.val, .jump⟩
    · cases he
      refine ⟨args, rfl, by change s1.val.length = args.val.length; rw [hmap, List.length_map], fun k hk => ?_⟩
      change s1.val[k]? = _
      rw [hmap, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  | Branch c tb ta eb ea =>
    unfold opt.ir.term_subst_uses at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    refine ⟨fun dst _ he => ?_, fun _ _ he => (by cases he)⟩
    cases he with
    | branchYes => exact ⟨ta.val, .branchYes⟩
    | branchNo => exact ⟨ea.val, .branchNo⟩

private theorem term_uses_jump_mem {dst : ssa.BlockId} {args us : Specret.Values}
    (hus : opt.ir.term_uses (.Jump dst args) (alloc.vec.Vec.new ssa.ValId) = ok us)
    {u : ssa.ValId} (hu : u ∈ args.val) : u ∈ us.val := by
  unfold opt.ir.term_uses opt.ir.push_all opt.ir.push_all_loop at hus
  have hgen := loop_partial _
    (fun st : Specret.Values × Usize =>
      ∀ k, k < st.2.val → ∀ (hkA : k < args.val.length), (args.val[k]'hkA) ∈ st.1.val)
    (fun out => ∀ k (hk : k < args.val.length), (args.val[k]'hk) ∈ out.val)
    ?_ (alloc.vec.Vec.new ssa.ValId, 0#usize) (fun _ hk _ => by simp at hk) us hus
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    exact hgen k hk
  · rintro ⟨cur, i⟩ hinv
    dsimp only at hinv
    constructor
    · intro out hstep
      simp only [opt.ir.push_all_loop.body] at hstep
      split at hstep
      · simp [bind_eq_ok] at hstep
      · rename_i hge
        have hlenLe : args.val.length ≤ i.val := by
          by_contra hlt; apply hge; change i.val < args.deref.val.length
          simpa [BeamcProofs.Ssa.deref_val] using hlt
        simp at hstep; subst out
        exact fun k hk => hinv k (by omega) hk
    · rintro ⟨cur', i'⟩ hstep
      simp only [opt.ir.push_all_loop.body] at hstep
      split at hstep
      · rename_i hlt
        have hiLt : i.val < args.val.length := by
          have : i.val < args.deref.val.length := hlt
          simpa [BeamcProofs.Ssa.deref_val] using this
        rw [bind_eq_ok] at hstep; obtain ⟨elem, helem, hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨cur1, hpush, hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨i1, hi1, hstep⟩ := hstep
        simp at hstep; rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨elem', helem', helemEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
          (Slice.index_usize_spec args.deref i (by simpa [BeamcProofs.Ssa.deref_val] using hiLt))
        cases Result.ok_injective (helem.symm.trans helem')
        have helemAt : elem = args.val[i.val]'hiLt := by
          simpa [BeamcProofs.Ssa.deref_val] using helemEq
        have hpushVal : cur1.val = cur.val ++ [elem] := BeamcProofs.Ssa.push_ok cur elem cur1 hpush
        have hi1Val : i1.val = i.val + 1 := BeamcProofs.Ssa.add1_ok i i1 hi1
        dsimp only
        intro k hk hkA
        rw [hpushVal, List.mem_append]
        by_cases hki : k = i.val
        · subst hki; exact Or.inr (by simp [helemAt])
        · exact Or.inl (hinv k (by omega) hkA)
      · simp at hstep

private theorem zipIdx_filter_remove_elem {α : Type} (xs : List α) (idx : Nat) (hidx : idx < xs.length) :
    ((xs.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst).length = xs.length - 1 ∧
    (∀ k, k < idx → ((xs.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst)[k]? = xs[k]?) ∧
    (∀ k, idx ≤ k → ((xs.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst)[k]? = xs[k + 1]?) := by
  have haux : ∀ (l : List α) (off : Nat),
      (off ≤ idx → idx < off + l.length →
        ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst).length = l.length - 1 ∧
        (∀ k, off + k < idx → ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst)[k]? = l[k]?) ∧
        (∀ k, idx ≤ off + k → ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst)[k]? = l[k + 1]?)) ∧
      (idx < off → (l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst = l) := by
    intro l
    induction l with
    | nil =>
      intro off
      refine ⟨fun _ hlt => by simp at hlt; omega, fun _ => rfl⟩
    | cons x rest ih =>
      intro off
      have hneTail : ∀ hgt : idx < off + 1,
          (rest.zipIdx (off + 1) |>.filter (fun p => p.2 != idx)).map Prod.fst = rest := (ih (off + 1)).2
      refine ⟨fun hle hlt => ?_, fun hgt => ?_⟩
      · simp only [List.zipIdx_cons, List.filter_cons]
        by_cases heq : off = idx
        · subst heq
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hneTail (Nat.lt_succ_self _)]
          refine ⟨by simp, fun k hk => by omega, fun k _ => rfl⟩
        · have hneB : (off != idx) = true := bne_iff_ne.mpr heq
          simp only [hneB, ↓reduceIte, List.map_cons, List.length_cons]
          have ⟨hlen, hltR, hgeR⟩ := (ih (off + 1)).1 (by omega) (by simp only [List.length_cons] at hlt; omega)
          refine ⟨by simp only [List.length_cons] at hlt ⊢; omega, fun k hk => ?_, fun k hk => ?_⟩
          · cases k with
            | zero => rfl
            | succ k' => simpa using hltR k' (by omega)
          · cases k with
            | zero => omega
            | succ k' => simpa using hgeR k' (by omega)
      · have hneB : (off != idx) = true := bne_iff_ne.mpr (by omega)
        simp only [List.zipIdx_cons, List.filter_cons, hneB, ↓reduceIte, List.map_cons,
          hneTail (by omega)]
  have := (haux xs 0).1 (Nat.zero_le _) (by simpa using hidx)
  simpa using this

/-! ### 3. Goal 1: Single-Step & Multi-Step Preservation (`hoist_preserves_pathAvailability` / `hoistChain_ssaAvailability`) -/

/-- **Single-Step `Hoist` Preservation of `HasPathAvailability` (`hoist_preserves_pathAvailability`):**
Every accepted production `edit : Hoist before after facts next fi h` (with `0 < h.val`,
`SsaFuncCoreWf before`, and `vtBound`) preserves `HasPathAvailability` with ZERO new semantic
assumptions! -/
theorem hoist_preserves_pathAvailability
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hpos : 0 < h.val)
    (hwf : SsaFuncCoreWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (havail : HasPathAvailability before) :
    HasPathAvailability after := by
  -- 1. Extract static facts on `before`, `edit`, and `edit.rest`
  have hnsAll : ∀ blk ∈ before.blocks.val, Dce.noSwitch blk.term := by
    intro blk hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hns := hwf.noSwitch i _ (List.getElem?_eq_getElem hi)
    cases htm : (before.blocks.val[i]'hi).term with
    | Switch _ _ _ _ _ => rw [htm] at hns; exact False.elim hns
    | _ => simp [Dce.noSwitch]
  have hprod := Dce.production_incoming_edges (Nat.le_of_lt hwf.blocksBound) hnsAll edit.predecessorScan
  have hplainJumpToH : ∀ {b : Nat} {blkB : ssa.SsaBlock} {predU32 : U32},
      before.blocks.val[b]? = some blkB →
      predU32.val = b →
      (predU32, opt.ir.ARM_JUMP) ∈ edit.incoming.val →
      PlainPredecessor before h predU32 →
      ∃ args0, blkB.term = .Jump (UScalar.cast .U32 h) args0 := by
    intro b blkB predU32 hblkB hpredVal hmemInc hplain
    obtain ⟨_, row0, tgt0, args0, hrow0, hterm0⟩ := hplain
    have hblkEq : blkB = row0 := Option.some.inj (hblkB.symm.trans (hpredVal ▸ hrow0))
    have hmemAt : (predU32, opt.ir.ARM_JUMP) ∈ Dce.incomingAt edit.edges h.val := by
      simpa [Dce.incomingAt, edit.atIncoming] using hmemInc
    obtain ⟨_, _, blk', target0, hblk', htgt0, hlist⟩ := (hprod.2.2 h.val (predU32, opt.ir.ARM_JUMP)).mp hmemAt
    cases Option.some.inj (hrow0.symm.trans hblk')
    rw [hterm0] at hlist
    obtain ⟨_, href⟩ := (Dce.lists_reference_arm (by trivial)).mp hlist
    simp only [Dce.referenceArms, List.mem_singleton, Prod.mk.injEq] at href
    have hhCastVal : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
      have hlt32 : h.val < 2 ^ 32 := Nat.lt_trans (List.getElem?_eq_some_iff.mp edit.atHeader).1 hwf.blocksBound
      simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
    have htgtEq : tgt0 = UScalar.cast .U32 h :=
      UScalar.eq_of_val_eq ((href.2.1.symm ▸ htgt0).trans hhCastVal.symm)
    exact ⟨args0, by rw [hblkEq, hterm0, htgtEq]⟩
  have hplainUnique : ∀ (i j : Nat) (p1 a1 p2 a2 : U32),
      edit.incoming.val[i]? = some (p1, a1) →
      edit.incoming.val[j]? = some (p2, a2) →
      p1.val = p2.val → a1 = opt.ir.ARM_JUMP → a2 = opt.ir.ARM_JUMP → i = j := by
    have hnodup : edit.incoming.val.Nodup := by
      have hnd := hprod.2.1 h.val
      simpa [Dce.incomingAt, edit.atIncoming] using hnd
    intro i j p1 a1 p2 a2 hi hj hp ha1 ha2
    have hlti : i < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hi).1
    have hltj : j < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hj).1
    have hpi : edit.incoming.val[i]'hlti = (p1, a1) := Option.some.inj ((List.getElem?_eq_getElem hlti).symm.trans hi)
    have hpj : edit.incoming.val[j]'hltj = (p2, a2) := Option.some.inj ((List.getElem?_eq_getElem hltj).symm.trans hj)
    have hEqPair : (p1, a1) = (p2, a2) := Prod.ext (UScalar.eq_of_val_eq hp) (ha1.trans ha2.symm)
    exact (List.Nodup.getElem_inj_iff hnodup).mp (hpi.trans (hEqPair.trans hpj.symm))
  have hclassify := edgeRewrites_classify edit hplainUnique
  have hhdrStart := header_start_shape edit.selected
  have hstartShape : edit.dsts.val.length = 1 ∧ edit.args.val.length = 1 := by
    obtain ⟨⟨ins0, hins0, d0, a0, f0, hEq, hdLen, haLen⟩, _⟩ := hhdrStart
    have hins0' : edit.block.instrs.val[edit.index.val]? = some ins0 := by
      simpa [BeamcProofs.Ssa.deref_val] using hins0
    have hEq2 : ins0 = .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) :=
      Option.some.inj (hins0'.symm.trans edit.start)
    rw [hEq2] at hEq
    cases hEq
    exact ⟨hdLen, haLen⟩
  have hdstsEq : edit.dsts.val = [edit.result] := by
    cases hd : edit.dsts.val with
    | nil => rw [hd] at hstartShape; simp at hstartShape
    | cons d rest =>
      cases rest with
      | nil =>
        have h0 := edit.dst; rw [hd] at h0; simp at h0; subst h0; rfl
      | cons _ _ => rw [hd] at hstartShape; simp at hstartShape
  have hparamPos : edit.block.params.val[edit.position.val]? = some edit.parameter := by
    obtain ⟨hp, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simpa [BeamcProofs.Ssa.deref_val] using hp
  have hparamMem : edit.parameter ∈ edit.block.params.val := List.mem_of_getElem? hparamPos
  have hresNeParam : edit.parameter ≠ edit.result := by
    intro hEq
    have h1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
      ⟨edit.block, edit.atHeader, _, edit.start,
        by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
    have h2 : SsaDefSiteAt before edit.parameter h.val none :=
      ⟨edit.block, edit.atHeader, hparamMem⟩
    have ⟨_, hpEq⟩ := hwf.uniqueDef edit.result h.val (some edit.index.val) h.val none h1 (hEq ▸ h2)
    cases hpEq
  obtain ⟨hmapRes, hrestOther⟩ := hoist_rest_alias edit hresNeParam (by have := (hoist_val_types_len_le edit).2; omega)
  -- 2. Block-level correspondence between `before`, `edit.inserted`, `edit.prepared`, `after`
  obtain ⟨_, _, hsubstLen, hsubstRows⟩ := RewriteSubst.apply_subst_rows edit.substituted
  have hinsLen : edit.inserted.blocks.val.length = before.blocks.val.length :=
    (edgeRewrites_struct edit.emitted).2.2.2.2.2.2.2.2.2.1
  have hprepLen : edit.prepared.blocks.val.length = before.blocks.val.length := by
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.length_set, edit.clearHeader,
      alloc.vec.Vec.set_val_eq, List.length_set, hinsLen]
  have hafterLen : after.blocks.val.length = before.blocks.val.length := by omega
  have hhdrLt : h.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp edit.atHeader).1
  have hinsHdrEq : edit.insertedHeader = edit.block := hoist_insertedHeader_eq edit hplainUnique
  have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.block with instrs := edit.trimmed } := by
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (by rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.length_set, hinsLen]; exact hhdrLt)]
    have hreop := edit.reopened
    rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by rw [hinsLen]; exact hhdrLt),
      Option.some.injEq] at hreop
    rw [← hreop, hinsHdrEq]
  have hprepOther : ∀ b, b ≠ h.val → edit.prepared.blocks.val[b]? = edit.inserted.blocks.val[b]? := by
    intro b hbh
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh),
      edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh)]
  have hblkBack : ∀ (b : Nat) (blkA : ssa.SsaBlock), after.blocks.val[b]? = some blkA →
      ∃ blkP blkB, edit.prepared.blocks.val[b]? = some blkP ∧
        before.blocks.val[b]? = some blkB ∧
        RewriteSubst.Block edit.rest blkP blkA ∧
        blkA.params = blkB.params := by
    intro b blkA hblkA
    have hbLt : b < before.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp hblkA).1; omega
    have hbLtP : b < edit.prepared.blocks.val.length := by omega
    obtain ⟨blkP, hblkP⟩ : ∃ blkP, edit.prepared.blocks.val[b]? = some blkP :=
      ⟨edit.prepared.blocks.val[b]'hbLtP, List.getElem?_eq_getElem hbLtP⟩
    obtain ⟨blkA', hblkA', hrew⟩ := hsubstRows b blkP hblkP
    have hEqA : blkA' = blkA := Option.some.inj (hblkA'.symm.trans hblkA)
    subst hEqA
    obtain ⟨blkB, hblkB⟩ : ∃ blkB, before.blocks.val[b]? = some blkB :=
      ⟨before.blocks.val[b]'hbLt, List.getElem?_eq_getElem hbLt⟩
    have hparP : blkP.params = blkB.params := by
      by_cases hbh : b = h.val
      · subst hbh
        have hP := Option.some.inj (hblkP.symm.trans hprepH)
        have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
        rw [hP, hB]
      · rw [hprepOther b hbh] at hblkP
        rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, _, _, _, _, horig, _, _, hins⟩
        · rw [Option.some.inj (hblkP.symm.trans hins)]
        · rw [Option.some.inj (hblkP.symm.trans hins)]
    exact ⟨blkP, blkB, hblkP, hblkB, hrew, hrew.2.1.trans hparP⟩
  have hidxLtH : edit.index.val < edit.block.instrs.val.length :=
    (List.getElem?_eq_some_iff.mp edit.start).1
  have htrimSpec := zipIdx_filter_remove_elem edit.block.instrs.val edit.index.val hidxLtH
  have htrimEq : edit.trimmed.val =
      (edit.block.instrs.val.zipIdx.filter (fun p => p.2 != edit.index.val)).map Prod.fst := by
    rw [edit.removed, hinsHdrEq]
  -- 3. `FailureReachable` step helpers & `hparamOnH` (every path to `h.val` in `after` defines `edit.parameter`)
  have hreachStepJump : ∀ {b : Nat} {blkB : ssa.SsaBlock} {dst : ssa.BlockId} {args : List ssa.ValId}
      (hbLt : b < before.blocks.val.length),
      before.blocks.val[b]? = some blkB →
      TermJumpEdge blkB.term dst args →
      dst.val ≠ h.val →
      FailureReachable before h (UScalar.cast .Usize edit.fail) (avail_usize_of_lt hbLt) →
      FailureReachable before h (UScalar.cast .Usize edit.fail) (UScalar.cast .Usize dst) := by
    intro b blkB dst args hbLt hblkB hedge hneH hreach
    let bU : Usize := avail_usize_of_lt hbLt
    obtain ⟨succ, hsucc⟩ := block_succs_ok_of_coreWf hwf (bU := bU) hblkB
    have hmem : dst ∈ succ.val :=
      (block_succs_complete_of_ok hwf.blocksBound (show before.blocks.val[bU.val]? = some blkB from hblkB)
        (hwf.edgesInBounds b blkB hblkB) hsucc).1 dst args hedge
    have hdstNe : (UScalar.cast .Usize dst : Usize) ≠ h := by
      intro hEq; apply hneH
      have := congrArg UScalar.val hEq
      rwa [avail_cast_usize] at this
    exact .next hreach hsucc hmem hdstNe
  have hreachStepFail : ∀ {b : Nat} {blkB : ssa.SsaBlock} {row : Nat} {insB : ssa.SsaInstr} {fb : ssa.BlockId}
      (hbLt : b < before.blocks.val.length),
      before.blocks.val[b]? = some blkB →
      blkB.instrs.val[row]? = some insB →
      InstrFailBlock insB fb →
      FailureReachable before h (UScalar.cast .Usize edit.fail) (avail_usize_of_lt hbLt) →
      FailureReachable before h (UScalar.cast .Usize edit.fail) (UScalar.cast .Usize fb) := by
    intro b blkB row insB fb hbLt hblkB hrowB hfbB hreach
    let bU : Usize := avail_usize_of_lt hbLt
    obtain ⟨succ, hsucc⟩ := block_succs_ok_of_coreWf hwf (bU := bU) hblkB
    have hmem : fb ∈ succ.val :=
      (block_succs_complete_of_ok hwf.blocksBound (show before.blocks.val[bU.val]? = some blkB from hblkB)
        (hwf.edgesInBounds b blkB hblkB) hsucc).2
        insB fb (List.mem_of_getElem? hrowB) hfbB
    have hfbNe : (UScalar.cast .Usize fb : Usize) ≠ h := by
      intro hEq
      have hno := edit.noSideEntries b blkB hblkB row insB fb hrowB (instr_side_exit_of_failBlock hfbB)
      have := congrArg UScalar.val hEq
      rw [avail_cast_usize] at this
      exact hno this
    exact .next hreach hsucc hmem hfbNe
  have hparamOnH : ∀ {b : Nat} (p : CfgPath after b), b = h.val → DefinedOnPath after p edit.parameter := by
    intro b p hbEq
    cases p with
    | start _ => omega
    | @jumpStep _ _ dstBlkA dst _ _ _ _ hdstA =>
      obtain ⟨_, dstBlkB, _, hdstB, _, hpEq⟩ := hblkBack dst.val dstBlkA hdstA
      have hEqB : dstBlkB = edit.block := Option.some.inj ((hbEq ▸ hdstB).symm.trans edit.atHeader)
      exact Or.inr (Or.inr (by rw [hpEq, hEqB]; exact hparamMem))
    | @failStep bF blkAF rowF insAF fbF _ hblkF hrowF hfbF =>
      exfalso
      obtain ⟨blkPF, blkBF, hblkPF, hblkBF, hrewF, _⟩ := hblkBack bF blkAF hblkF
      have hrowLtAF : rowF < blkAF.instrs.val.length := (List.getElem?_eq_some_iff.mp hrowF).1
      have hrowLtPF : rowF < blkPF.instrs.val.length := hrewF.2.2.1.1.symm ▸ hrowLtAF
      let insPF := blkPF.instrs.val[rowF]'hrowLtPF
      have hinsPF : blkPF.instrs.val[rowF]? = some insPF := List.getElem?_eq_getElem hrowLtPF
      obtain ⟨insAF', hinsAF', hsubF⟩ := hrewF.2.2.1.2 rowF insPF hinsPF
      have hEqIns := Option.some.inj (hinsAF'.symm.trans hrowF)
      subst hEqIns
      have hfbPF : InstrFailBlock insPF fbF := (instr_subst_uses_dests_and_fail hsubF).2 fbF |>.mp hfbF
      by_cases hbFh : bF = h.val
      · subst hbFh
        have hP := Option.some.inj (hblkPF.symm.trans hprepH)
        have hB := Option.some.inj (hblkBF.symm.trans edit.atHeader)
        subst hP; subst hB; dsimp only at hinsPF
        by_cases hrLt : rowF < edit.index.val
        · rw [htrimEq, htrimSpec.2.1 rowF hrLt] at hinsPF
          exact edit.noSideEntries h.val edit.block edit.atHeader rowF insPF fbF hinsPF (instr_side_exit_of_failBlock hfbPF) hbEq
        · rw [htrimEq, htrimSpec.2.2 rowF (by omega)] at hinsPF
          exact edit.noSideEntries h.val edit.block edit.atHeader (rowF + 1) insPF fbF hinsPF (instr_side_exit_of_failBlock hfbPF) hbEq
      · rw [hprepOther bF hbFh] at hblkPF
        rcases hclassify bF blkBF hblkBF with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, _, _, _, _, horig, _, _, hins⟩
        · rw [Option.some.inj (hblkPF.symm.trans hins)] at hinsPF
          exact edit.noSideEntries bF blkBF hblkBF rowF insPF fbF hinsPF (instr_side_exit_of_failBlock hfbPF) hbEq
        · rw [Option.some.inj (hblkPF.symm.trans hins)] at hinsPF; dsimp only at hinsPF
          rw [em.appended, horig] at hinsPF
          by_cases hrLt : rowF < blkBF.instrs.val.length
          · rw [List.getElem?_append_left hrLt] at hinsPF
            exact edit.noSideEntries bF blkBF hblkBF rowF insPF fbF hinsPF (instr_side_exit_of_failBlock hfbPF) hbEq
          · rw [List.getElem?_append_right (by omega)] at hinsPF
            cases hdiff : rowF - blkBF.instrs.val.length with
            | zero =>
              rw [hdiff] at hinsPF; simp at hinsPF; rw [← hinsPF] at hfbPF
              simp [InstrFailBlock] at hfbPF
              exact edit.distinct (UScalar.eq_of_val_eq (by rw [avail_cast_usize]; exact (congrArg UScalar.val hfbPF).symm.trans hbEq))
            | succ _ => rw [hdiff] at hinsPF; simp at hinsPF
  -- 4. Helper: every `TermJumpEdge` in `after` comes from a `TermJumpEdge` in `before` with same `dst`
  have hedgeBack : ∀ {b : Nat} {blkA blkB : ssa.SsaBlock} {dst : ssa.BlockId} {argsA : List ssa.ValId},
      after.blocks.val[b]? = some blkA →
      before.blocks.val[b]? = some blkB →
      TermJumpEdge blkA.term dst argsA →
      ∃ argsB, TermJumpEdge blkB.term dst argsB := by
    intro b blkA blkB dst argsA hblkA hblkB hedgeA
    obtain ⟨blkP, blkB', hblkP, hblkB', hrew, _⟩ := hblkBack b blkA hblkA
    have hEqB' := Option.some.inj (hblkB.symm.trans hblkB')
    subst hEqB'
    have hnsP : match blkP.term with | .Switch _ _ _ _ _ => False | _ => True := by
      by_cases hbh : b = h.val
      · subst hbh
        have hP := Option.some.inj (hblkP.symm.trans hprepH)
        have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
        rw [hP, ← hB]; exact hwf.noSwitch h.val blkB hblkB
      · rw [hprepOther b hbh] at hblkP
        rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, hpredVal, hmemInc, _, hplain, horig, _, _, hins⟩
        · rw [Option.some.inj (hblkP.symm.trans hins)]; exact hwf.noSwitch b blkB hblkB
        · rw [Option.some.inj (hblkP.symm.trans hins)]; dsimp only
          obtain ⟨args0, hterm0⟩ := hplainJumpToH hblkB hpredVal hmemInc hplain
          have hupdTerm : em.updated.term = .Jump (UScalar.cast .U32 h) args0 := by
            have hr := em.reopened
            have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
            rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
            rw [← hr, horig]; exact hterm0
          have hje := (ArmEdit.jump (hupdTerm ▸ em.renamed)).1
          rw [hje]; trivial
    obtain ⟨argsP, hedgeP⟩ := (term_subst_uses_edges_and_jump hnsP hrew.2.2.2).1 dst argsA hedgeA
    by_cases hbh : b = h.val
    · subst hbh
      have hP := Option.some.inj (hblkP.symm.trans hprepH)
      have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
      rw [hP, ← hB] at hedgeP; exact ⟨argsP, hedgeP⟩
    · rw [hprepOther b hbh] at hblkP
      rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, hpredVal, hmemInc, _, hplain, horig, _, _, hins⟩
      · rw [Option.some.inj (hblkP.symm.trans hins)] at hedgeP; exact ⟨argsP, hedgeP⟩
      · rw [Option.some.inj (hblkP.symm.trans hins)] at hedgeP; dsimp only at hedgeP
        obtain ⟨args0, hterm0⟩ := hplainJumpToH hblkB hpredVal hmemInc hplain
        have hupdTerm : em.updated.term = .Jump (UScalar.cast .U32 h) args0 := by
          have hr := em.reopened
          have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
          rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
          rw [← hr, horig]; exact hterm0
        have hje := (ArmEdit.jump (hupdTerm ▸ em.renamed)).1
        rw [hje] at hedgeP; cases hedgeP
        rw [hterm0]; exact ⟨args0.val, .jump⟩
  -- 5. Helper: instruction destination preservation from `before` to `after`
  have hdefInBlkToAfter : ∀ {b : Nat} {blkB blkA : ssa.SsaBlock} {k : Nat} {insB : ssa.SsaInstr} {v : ssa.ValId},
      before.blocks.val[b]? = some blkB →
      after.blocks.val[b]? = some blkA →
      k < blkB.instrs.val.length →
      blkB.instrs.val[k]? = some insB →
      v ∈ allInstrDests insB →
      v ≠ edit.result →
      ∃ kA insA, kA < blkA.instrs.val.length ∧ blkA.instrs.val[kA]? = some insA ∧ v ∈ allInstrDests insA := by
    intro b blkB blkA k insB v hblkB hblkA hkLt hinsB hv hvNe
    obtain ⟨blkP, blkB', hblkP, hblkB', hrew, _⟩ := hblkBack b blkA hblkA
    have hEqB' := Option.some.inj (hblkB.symm.trans hblkB')
    subst hEqB'
    have hInP : ∃ kP insP, kP < blkP.instrs.val.length ∧ blkP.instrs.val[kP]? = some insP ∧ v ∈ allInstrDests insP := by
      by_cases hbh : b = h.val
      · subst hbh
        have hP := Option.some.inj (hblkP.symm.trans hprepH)
        have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
        subst hB; subst hP; dsimp only
        have hkNe : k ≠ edit.index.val := by
          intro hEq; subst hEq
          have h1 := Option.some.inj (hinsB.symm.trans edit.start)
          rw [h1] at hv; simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq] at hv
          exact hvNe hv
        by_cases hkLtIdx : k < edit.index.val
        · refine ⟨k, insB, by rw [htrimEq, htrimSpec.1]; omega, ?_, hv⟩
          rw [htrimEq, htrimSpec.2.1 k hkLtIdx]; exact hinsB
        · refine ⟨k - 1, insB, by rw [htrimEq, htrimSpec.1]; omega, ?_, hv⟩
          rw [htrimEq, htrimSpec.2.2 (k - 1) (by omega)]
          have : k - 1 + 1 = k := by omega
          rw [this]; exact hinsB
      · rw [hprepOther b hbh] at hblkP
        rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, _, _, _, _, horig, _, _, hins⟩
        · rw [Option.some.inj (hblkP.symm.trans hins)]
          exact ⟨k, insB, hkLt, hinsB, hv⟩
        · rw [Option.some.inj (hblkP.symm.trans hins)]; dsimp only
          refine ⟨k, insB, by rw [em.appended, horig, List.length_append]; omega, ?_, hv⟩
          rw [em.appended, horig, List.getElem?_append_left hkLt]; exact hinsB
    obtain ⟨kP, insP, hkP, hinsP, hvP⟩ := hInP
    obtain ⟨insA, hinsA, hsub⟩ := hrew.2.2.1.2 kP insP hinsP
    exact ⟨kP, insA, hrew.2.2.1.1 ▸ hkP, hinsA, (instr_subst_uses_dests_and_fail hsub).1.symm ▸ hvP⟩
  -- 6. CORE PATH TRANSLATION LEMMA
  have hpathTrans : ∀ {b : Nat} (pA : CfgPath after b),
      ∃ pB : CfgPath before b,
        (DefinedOnPath before pB edit.result → DefinedOnPath after pA edit.parameter) ∧
        (∀ v, v ≠ edit.result → DefinedOnPath before pB v →
          DefinedOnPath after pA v ∨
          (v ∈ edit.block.params.val ∧
            ∃ (hbLt : b < before.blocks.val.length),
              FailureReachable before h (UScalar.cast .Usize edit.fail) (avail_usize_of_lt hbLt))) := by
    intro b pA
    induction pA with
    | @start entryA h0A =>
      obtain ⟨_, entryB, _, h0B, _, hparEq⟩ := hblkBack 0 entryA h0A
      refine ⟨.start h0B, fun hres => ?_, fun v _ hv => Or.inl (by dsimp [DefinedOnPath]; rw [hparEq]; exact hv)⟩
      exfalso
      have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
        ⟨edit.block, edit.atHeader, _, edit.start,
          by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
      have hs2 : SsaDefSiteAt before edit.result 0 none := ⟨entryB, h0B, hres⟩
      have h0h := (hwf.uniqueDef edit.result h.val (some edit.index.val) 0 none hs1 hs2).1
      omega
    | @jumpStep b1 blkA dstBlkA dst argsA prevA hblkA hedgeA hdstA ih =>
      obtain ⟨pB, ihRes, ihOther⟩ := ih
      obtain ⟨_, blkB, _, hblkB, _, _⟩ := hblkBack b1 blkA hblkA
      obtain ⟨_, dstBlkB, _, hdstB, _, hdstParEq⟩ := hblkBack dst.val dstBlkA hdstA
      obtain ⟨argsB, hedgeB⟩ := hedgeBack hblkA hblkB hedgeA
      have hdstLt : dst.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp hdstB).1
      refine ⟨.jumpStep pB hblkB hedgeB hdstB, fun hres => ?_, fun v hvNe hv => ?_⟩
      · rcases hres with hprev | ⟨k, insB, _, hinsB, hvIn⟩ | hdstPar
        · exact Or.inl (ihRes hprev)
        · have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
            ⟨edit.block, edit.atHeader, _, edit.start,
              by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
          have hs2 : SsaDefSiteAt before edit.result b1 (some k) := ⟨blkB, hblkB, insB, hinsB, hvIn⟩
          have hb1Eq : b1 = h.val := (hwf.uniqueDef edit.result h.val (some edit.index.val) b1 (some k) hs1 hs2).1.symm
          exact Or.inl (hparamOnH prevA hb1Eq)
        · exfalso
          have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
            ⟨edit.block, edit.atHeader, _, edit.start,
              by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
          have hs2 : SsaDefSiteAt before edit.result dst.val none := ⟨dstBlkB, hdstB, hdstPar⟩
          have ⟨_, hpEq⟩ := hwf.uniqueDef edit.result h.val (some edit.index.val) dst.val none hs1 hs2
          cases hpEq
      · rcases hv with hprev | ⟨k, insB, hkLt, hinsB, hvIn⟩ | hdstPar
        · rcases ihOther v hvNe hprev with hpa | ⟨hvPar, hb1Lt', hreach⟩
          · exact Or.inl (Or.inl hpa)
          · by_cases hdstH : dst.val = h.val
            · have hEqH : dstBlkB = edit.block := Option.some.inj ((hdstH ▸ hdstB).symm.trans edit.atHeader)
              exact Or.inl (Or.inr (Or.inr (by rw [hdstParEq, hEqH]; exact hvPar)))
            · have hreach' := hreachStepJump hb1Lt' hblkB hedgeB hdstH hreach
              refine Or.inr ⟨hvPar, hdstLt, ?_⟩
              have hcastEq : UScalar.cast .Usize dst = avail_usize_of_lt hdstLt :=
                UScalar.eq_of_val_eq (avail_cast_usize dst)
              exact hcastEq ▸ hreach'
        · obtain ⟨kA, insA, hkA, hinsA, hvA⟩ := hdefInBlkToAfter hblkB hblkA hkLt hinsB hvIn hvNe
          exact Or.inl (Or.inr (Or.inl ⟨kA, insA, hkA, hinsA, hvA⟩))
        · exact Or.inl (Or.inr (Or.inr (by rw [hdstParEq]; exact hdstPar)))
    | @failStep b1 blkA rowA insA fb prevA hblkA hrowA hfbA ih =>
      obtain ⟨pB, ihRes, ihOther⟩ := ih
      obtain ⟨blkP, blkB, hblkP, hblkB, hrew, _⟩ := hblkBack b1 blkA hblkA
      have hrowLtA : rowA < blkA.instrs.val.length := (List.getElem?_eq_some_iff.mp hrowA).1
      have hrowLtP : rowA < blkP.instrs.val.length := hrew.2.2.1.1.symm ▸ hrowLtA
      let insP := blkP.instrs.val[rowA]'hrowLtP
      have hinsP : blkP.instrs.val[rowA]? = some insP := List.getElem?_eq_getElem hrowLtP
      obtain ⟨insA', hinsA', hsub⟩ := hrew.2.2.1.2 rowA insP hinsP
      have hEqInsA := Option.some.inj (hinsA'.symm.trans hrowA)
      subst hEqInsA
      have hfbP : InstrFailBlock insP fb := (instr_subst_uses_dests_and_fail hsub).2 fb |>.mp hfbA
      by_cases hbh : b1 = h.val
      · subst hbh
        have hP := Option.some.inj (hblkP.symm.trans hprepH)
        have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
        subst hP; subst hB; dsimp only at hinsP
        have hrowBEx : ∃ rowB, edit.block.instrs.val[rowB]? = some insP ∧
            (∀ k, k < rowB → k ≠ edit.index.val → ∃ kA insA0, kA < rowA ∧
              blkA.instrs.val[kA]? = some insA0 ∧
              ∀ insB0, edit.block.instrs.val[k]? = some insB0 → allInstrDests insA0 = allInstrDests insB0) := by
          by_cases hrLt : rowA < edit.index.val
          · rw [htrimEq, htrimSpec.2.1 rowA hrLt] at hinsP
            refine ⟨rowA, hinsP, fun k hk _ => ?_⟩
            have hkP : k < edit.trimmed.val.length := by rw [htrimEq, htrimSpec.1]; omega
            let insP0 := edit.trimmed.val[k]'hkP
            have hinsP0 : edit.trimmed.val[k]? = some insP0 := List.getElem?_eq_getElem hkP
            obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 k insP0 hinsP0
            refine ⟨k, insA0, hk, hinsA0, fun insB0 hinsB0 => ?_⟩
            rw [htrimEq, htrimSpec.2.1 k (by omega)] at hinsP0
            have hEq0 := Option.some.inj (hinsP0.symm.trans hinsB0)
            rw [← hEq0]; exact (instr_subst_uses_dests_and_fail hsub0).1
          · rw [htrimEq, htrimSpec.2.2 rowA (by omega)] at hinsP
            refine ⟨rowA + 1, hinsP, fun k hk hkNe => ?_⟩
            by_cases hkLtIdx : k < edit.index.val
            · have hkP : k < edit.trimmed.val.length := by rw [htrimEq, htrimSpec.1]; omega
              let insP0 := edit.trimmed.val[k]'hkP
              have hinsP0 : edit.trimmed.val[k]? = some insP0 := List.getElem?_eq_getElem hkP
              obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 k insP0 hinsP0
              refine ⟨k, insA0, by omega, hinsA0, fun insB0 hinsB0 => ?_⟩
              rw [htrimEq, htrimSpec.2.1 k hkLtIdx] at hinsP0
              have hEq0 := Option.some.inj (hinsP0.symm.trans hinsB0)
              rw [← hEq0]; exact (instr_subst_uses_dests_and_fail hsub0).1
            · have hkP : k - 1 < edit.trimmed.val.length := by
                have hrowTrim : rowA < edit.trimmed.val.length := hrowLtP
                rw [htrimEq, htrimSpec.1] at hrowTrim ⊢; omega
              let insP0 := edit.trimmed.val[k - 1]'hkP
              have hinsP0 : edit.trimmed.val[k - 1]? = some insP0 := List.getElem?_eq_getElem hkP
              obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 (k - 1) insP0 hinsP0
              refine ⟨k - 1, insA0, by omega, hinsA0, fun insB0 hinsB0 => ?_⟩
              rw [htrimEq, htrimSpec.2.2 (k - 1) (by omega)] at hinsP0
              have : k - 1 + 1 = k := by omega
              rw [this] at hinsP0
              have hEq0 := Option.some.inj (hinsP0.symm.trans hinsB0)
              rw [← hEq0]; exact (instr_subst_uses_dests_and_fail hsub0).1
        obtain ⟨rowB, hrowB, hmapLt⟩ := hrowBEx
        have hfbLt : fb.val < before.blocks.val.length :=
          (hwf.edgesInBounds h.val edit.block edit.atHeader).2 insP fb (List.mem_of_getElem? hrowB) hfbP
        refine ⟨.failStep pB edit.atHeader hrowB hfbP, fun hres => ?_, fun v hvNe hv => ?_⟩
        · rcases hres with hprev | _
          · exact Or.inl (ihRes hprev)
          · exact Or.inl (hparamOnH prevA rfl)
        · rcases hv with hprev | ⟨k, insB0, hkLt, hinsB0, hvIn⟩
          · rcases ihOther v hvNe hprev with hpa | ⟨hvPar, hb1Lt', hreach⟩
            · exact Or.inl (Or.inl hpa)
            · have hreach' := hreachStepFail hb1Lt' edit.atHeader hrowB hfbP hreach
              refine Or.inr ⟨hvPar, hfbLt, ?_⟩
              have hcastEq : UScalar.cast .Usize fb = avail_usize_of_lt hfbLt :=
                UScalar.eq_of_val_eq (avail_cast_usize fb)
              exact hcastEq ▸ hreach'
          · have hkNe : k ≠ edit.index.val := by
              intro hEq; subst hEq
              have h1 := Option.some.inj (hinsB0.symm.trans edit.start)
              rw [h1] at hvIn; simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq] at hvIn
              exact hvNe hvIn
            obtain ⟨kA, insA0, hkA, hinsA0, hdestEq⟩ := hmapLt k hkLt hkNe
            exact Or.inl (Or.inr ⟨kA, insA0, hkA, hinsA0, (hdestEq insB0 hinsB0).symm ▸ hvIn⟩)
      · rw [hprepOther b1 hbh] at hblkP
        rcases hclassify b1 blkB hblkB with ⟨hins, _⟩ | ⟨predU32, input, curB, curA, curFx, curNx, em, hpredVal, hmemInc, _, hplain, horig, _, _, hins⟩
        · have hP : blkP = blkB := Option.some.inj (hblkP.symm.trans hins)
          subst blkP
          have hfbLt : fb.val < before.blocks.val.length :=
            (hwf.edgesInBounds b1 blkB hblkB).2 insP fb (List.mem_of_getElem? hinsP) hfbP
          refine ⟨.failStep pB hblkB hinsP hfbP, fun hres => ?_, fun v hvNe hv => ?_⟩
          · rcases hres with hprev | ⟨k, insB0, _, hinsB0, hvIn⟩
            · exact Or.inl (ihRes hprev)
            · exfalso
              have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
                ⟨edit.block, edit.atHeader, _, edit.start,
                  by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
              have hs2 : SsaDefSiteAt before edit.result b1 (some k) := ⟨blkB, hblkB, insB0, hinsB0, hvIn⟩
              exact hbh (hwf.uniqueDef edit.result h.val (some edit.index.val) b1 (some k) hs1 hs2).1.symm
          · rcases hv with hprev | ⟨k, insB0, hkLt, hinsB0, hvIn⟩
            · rcases ihOther v hvNe hprev with hpa | ⟨hvPar, hb1Lt', hreach⟩
              · exact Or.inl (Or.inl hpa)
              · have hreach' := hreachStepFail hb1Lt' hblkB hinsP hfbP hreach
                refine Or.inr ⟨hvPar, hfbLt, ?_⟩
                have hcastEq : UScalar.cast .Usize fb = avail_usize_of_lt hfbLt :=
                  UScalar.eq_of_val_eq (avail_cast_usize fb)
                exact hcastEq ▸ hreach'
            · obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 k insB0 hinsB0
              exact Or.inl (Or.inr ⟨k, insA0, hkLt, hinsA0, (instr_subst_uses_dests_and_fail hsub0).1.symm ▸ hvIn⟩)
        · have hP : blkP = { blkB with instrs := em.instructions, term := em.term } :=
            Option.some.inj (hblkP.symm.trans hins)
          subst blkP; dsimp only at hinsP
          rw [em.appended, horig] at hinsP
          by_cases hrLt : rowA < blkB.instrs.val.length
          · rw [List.getElem?_append_left hrLt] at hinsP
            have hfbLt : fb.val < before.blocks.val.length :=
              (hwf.edgesInBounds b1 blkB hblkB).2 insP fb (List.mem_of_getElem? hinsP) hfbP
            refine ⟨.failStep pB hblkB hinsP hfbP, fun hres => ?_, fun v hvNe hv => ?_⟩
            · rcases hres with hprev | ⟨k, insB0, _, hinsB0, hvIn⟩
              · exact Or.inl (ihRes hprev)
              · exfalso
                have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
                  ⟨edit.block, edit.atHeader, _, edit.start,
                    by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
                have hs2 : SsaDefSiteAt before edit.result b1 (some k) := ⟨blkB, hblkB, insB0, hinsB0, hvIn⟩
                exact hbh (hwf.uniqueDef edit.result h.val (some edit.index.val) b1 (some k) hs1 hs2).1.symm
            · rcases hv with hprev | ⟨k, insB0, hkLt, hinsB0, hvIn⟩
              · rcases ihOther v hvNe hprev with hpa | ⟨hvPar, hb1Lt', hreach⟩
                · exact Or.inl (Or.inl hpa)
                · have hreach' := hreachStepFail hb1Lt' hblkB hinsP hfbP hreach
                  refine Or.inr ⟨hvPar, hfbLt, ?_⟩
                  have hcastEq : UScalar.cast .Usize fb = avail_usize_of_lt hfbLt :=
                    UScalar.eq_of_val_eq (avail_cast_usize fb)
                  exact hcastEq ▸ hreach'
              · have hinsP0 : ({ blkB with instrs := em.instructions, term := em.term } : ssa.SsaBlock).instrs.val[k]? = some insB0 := by
                  dsimp only; rw [em.appended, horig, List.getElem?_append_left (by omega)]; exact hinsB0
                obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 k insB0 hinsP0
                exact Or.inl (Or.inr ⟨k, insA0, hkLt, hinsA0, (instr_subst_uses_dests_and_fail hsub0).1.symm ▸ hvIn⟩)
          · rw [List.getElem?_append_right (by omega)] at hinsP
            have hrowEq : rowA = blkB.instrs.val.length := by
              cases hdiff : rowA - blkB.instrs.val.length with
              | zero => omega
              | succ _ => rw [hdiff] at hinsP; simp at hinsP
            rw [hrowEq, Nat.sub_self] at hinsP; simp at hinsP
            have hInsPEq : insP = .Prim em.dsts .BsStartMatch em.args (some edit.fail) := hinsP.symm
            rw [hInsPEq] at hfbP; simp [InstrFailBlock] at hfbP
            have hFbEq : fb = edit.fail := hfbP
            subst hFbEq
            obtain ⟨args0, htermB⟩ := hplainJumpToH hblkB hpredVal hmemInc hplain
            have hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
              have hlt32 : h.val < 2 ^ 32 := Nat.lt_trans hhdrLt hwf.blocksBound
              simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
            have hedgeToH : TermJumpEdge blkB.term (UScalar.cast .U32 h) args0.val := by
              rw [htermB]; exact .jump
            have hdstH : before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some edit.block := by
              rw [hhCast]; exact edit.atHeader
            have hfailLt : edit.fail.val < before.blocks.val.length :=
              (hwf.edgesInBounds h.val edit.block edit.atHeader).2 _ edit.fail (List.mem_of_getElem? edit.start) rfl
            let pToH : CfgPath before h.val := hhCast ▸ CfgPath.jumpStep pB hblkB hedgeToH hdstH
            have hpToHDef : ∀ w, DefinedOnPath before pToH w ↔
                DefinedOnPath before pB w ∨
                (∃ k insB0, k < blkB.instrs.val.length ∧ blkB.instrs.val[k]? = some insB0 ∧ w ∈ allInstrDests insB0) ∨
                w ∈ edit.block.params.val := by
              intro w
              have hcast : ∀ (n : Nat) (hn : n = h.val) (p : CfgPath before n),
                  DefinedOnPath before (hn ▸ p) w ↔ DefinedOnPath before p w := by
                intro n hn p; subst hn; rfl
              exact hcast _ hhCast _
            refine ⟨.failStep pToH edit.atHeader edit.start rfl, fun hres => ?_, fun v hvNe hv => ?_⟩
            · rcases hres with hprevH | ⟨k, insH0, hkLt, hinsH0, hvIn⟩
              · rw [hpToHDef] at hprevH
                rcases hprevH with hprev | ⟨k, insB0, _, hinsB0, hvIn⟩ | hparH
                · exact Or.inl (ihRes hprev)
                · exfalso
                  have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
                    ⟨edit.block, edit.atHeader, _, edit.start,
                      by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
                  have hs2 : SsaDefSiteAt before edit.result b1 (some k) := ⟨blkB, hblkB, insB0, hinsB0, hvIn⟩
                  exact hbh (hwf.uniqueDef edit.result h.val (some edit.index.val) b1 (some k) hs1 hs2).1.symm
                · exfalso
                  have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
                    ⟨edit.block, edit.atHeader, _, edit.start,
                      by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
                  have hs2 : SsaDefSiteAt before edit.result h.val none := ⟨edit.block, edit.atHeader, hparH⟩
                  have ⟨_, hpEq⟩ := hwf.uniqueDef edit.result h.val (some edit.index.val) h.val none hs1 hs2
                  cases hpEq
              · exfalso
                have hpre := hhdrStart.2 k insH0 hkLt (by simpa [BeamcProofs.Ssa.deref_val] using hinsH0)
                rcases hpre with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [allInstrDests, CoreToFullSsa.instrDests] at hvIn
            · rcases hv with hprevH | ⟨k, insH0, hkLt, hinsH0, hvIn⟩
              · rw [hpToHDef] at hprevH
                rcases hprevH with hprev | ⟨k, insB0, hkLt, hinsB0, hvIn⟩ | hparH
                · rcases ihOther v hvNe hprev with hpa | ⟨hvPar, _, _⟩
                  · exact Or.inl (Or.inl hpa)
                  · refine Or.inr ⟨hvPar, hfailLt, ?_⟩
                    have hcastEq : UScalar.cast .Usize edit.fail = avail_usize_of_lt hfailLt :=
                      UScalar.eq_of_val_eq (avail_cast_usize edit.fail)
                    exact hcastEq ▸ .start
                · have hinsP0 : ({ blkB with instrs := em.instructions, term := em.term } : ssa.SsaBlock).instrs.val[k]? = some insB0 := by
                    dsimp only; rw [em.appended, horig, List.getElem?_append_left hkLt]; exact hinsB0
                  obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 k insB0 hinsP0
                  exact Or.inl (Or.inr ⟨k, insA0, by omega, hinsA0, (instr_subst_uses_dests_and_fail hsub0).1.symm ▸ hvIn⟩)
                · refine Or.inr ⟨hparH, hfailLt, ?_⟩
                  have hcastEq : UScalar.cast .Usize edit.fail = avail_usize_of_lt hfailLt :=
                    UScalar.eq_of_val_eq (avail_cast_usize edit.fail)
                  exact hcastEq ▸ .start
              · exfalso
                have hpre := hhdrStart.2 k insH0 hkLt (by simpa [BeamcProofs.Ssa.deref_val] using hinsH0)
                rcases hpre with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [allInstrDests, CoreToFullSsa.instrDests] at hvIn
  -- 7. Prove `HasPathAvailability after`!
  intro b blkA dstA argsA hblkA htmA uA huA
  obtain ⟨blkP, blkB, hblkP, hblkB, hrew, _⟩ := hblkBack b blkA hblkA
  have hnsP : match blkP.term with | .Switch _ _ _ _ _ => False | _ => True := by
    by_cases hbh : b = h.val
    · subst hbh
      have hP := Option.some.inj (hblkP.symm.trans hprepH)
      have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
      rw [hP, ← hB]; exact hwf.noSwitch h.val blkB hblkB
    · rw [hprepOther b hbh] at hblkP
      rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨_, _, _, _, _, _, em, hpredVal, hmemInc, _, hplain, horig, _, _, hins⟩
      · rw [Option.some.inj (hblkP.symm.trans hins)]; exact hwf.noSwitch b blkB hblkB
      · rw [Option.some.inj (hblkP.symm.trans hins)]; dsimp only
        obtain ⟨args0, hterm0⟩ := hplainJumpToH hblkB hpredVal hmemInc hplain
        have hupdTerm : em.updated.term = .Jump (UScalar.cast .U32 h) args0 := by
          have hr := em.reopened
          have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
          rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
          rw [← hr, horig]; exact hterm0
        have hje := (ArmEdit.jump (hupdTerm ▸ em.renamed)).1
        rw [hje]; trivial
  obtain ⟨argsP, htmP, hlenAP, hmapAP⟩ := (term_subst_uses_edges_and_jump hnsP hrew.2.2.2).2 dstA argsA htmA
  obtain ⟨k, hkA, rfl⟩ := List.mem_iff_getElem.mp huA
  have hkP : k < argsP.val.length := hlenAP ▸ hkA
  have huAEq : argsA.val[k]'hkA = edit.rest.val[(argsP.val[k]'hkP).val]?.getD (argsP.val[k]'hkP) := by
    have h1 := hmapAP k hkP
    rw [List.getElem?_eq_getElem hkA, Option.some.injEq] at h1
    exact h1
  set uP := argsP.val[k]'hkP
  have hFromBeforeOrFresh :
      (∃ kA insA, kA < blkA.instrs.val.length ∧ blkA.instrs.val[kA]? = some insA ∧
        argsA.val[k]'hkA ∈ allInstrDests insA) ∨
      (∃ argsB, blkB.term = .Jump dstA argsB ∧ uP ∈ argsB.val) := by
    by_cases hbh : b = h.val
    · subst hbh
      have hP := Option.some.inj (hblkP.symm.trans hprepH)
      have hB := Option.some.inj (hblkB.symm.trans edit.atHeader)
      rw [hP, ← hB] at htmP
      exact Or.inr ⟨argsP, htmP, List.getElem_mem hkP⟩
    · rw [hprepOther b hbh] at hblkP
      rcases hclassify b blkB hblkB with ⟨hins, _⟩ | ⟨predU32, input, curB, curA, curFx, curNx, em, hpredVal, hmemInc, _, hplain, horig, hcurGe, hcurLtIns, hins⟩
      · rw [Option.some.inj (hblkP.symm.trans hins)] at htmP
        exact Or.inr ⟨argsP, htmP, List.getElem_mem hkP⟩
      · rw [Option.some.inj (hblkP.symm.trans hins)] at htmP; dsimp only at htmP
        obtain ⟨args0, hterm0⟩ := hplainJumpToH hblkB hpredVal hmemInc hplain
        have hupdTerm : em.updated.term = .Jump (UScalar.cast .U32 h) args0 := by
          have hr := em.reopened
          have hin : em.atPred.val < em.grown.blocks.val.length := (List.getElem?_eq_some_iff.mp em.row).1
          rw [em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin, Option.some.injEq] at hr
          rw [← hr, horig]; exact hterm0
        have hje := (ArmEdit.jump (hupdTerm ▸ em.renamed)).1
        rw [hje] at htmP; cases htmP
        by_cases hkPos : k = edit.position.val
        · have hfreshEq : uP = em.fresh := by
            have hset : (args0.set edit.position em.fresh).val[k]? = some em.fresh := by
              rw [alloc.vec.Vec.set_val_eq, hkPos, List.getElem?_set_self (by
                have := hkP; rw [alloc.vec.Vec.set_val_eq, List.length_set] at this; omega)]
            exact Option.some.inj ((List.getElem?_eq_getElem hkP).symm.trans hset)
          have hfreshNeRes : em.fresh ≠ edit.result := by
            have hresLt : edit.result.val < before.val_types.val.length :=
              hwf.defsInBounds edit.result h.val (some edit.index.val)
                ⟨edit.block, edit.atHeader, _, edit.start, by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
            have hcurLt32 : curB.val_types.val.length < 2 ^ 32 := by
              have hleIns := edgeRewrites_val_types_len_le edit.emitted; omega
            have hfreshVal := (emitted_struct em).2.2.2.2.2.2.2.2.1 hcurLt32
            intro hEq; have := congrArg UScalar.val hEq; omega
          have huAFresh : argsA.val[k]'hkA = em.fresh := by
            rw [huAEq, hfreshEq, hrestOther em.fresh hfreshNeRes]
          have hinsPLast : ({ blkB with instrs := em.instructions, term := em.term } : ssa.SsaBlock).instrs.val[blkB.instrs.val.length]? =
              some (.Prim em.dsts .BsStartMatch em.args (some edit.fail)) := by
            dsimp only; rw [em.appended, horig, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hP : blkP = { blkB with instrs := em.instructions, term := em.term } :=
            Option.some.inj (hblkP.symm.trans hins)
          subst blkP
          obtain ⟨insA0, hinsA0, hsub0⟩ := hrew.2.2.1.2 blkB.instrs.val.length _ hinsPLast
          refine Or.inl ⟨blkB.instrs.val.length, insA0, ?_, hinsA0, ?_⟩
          · rw [← hrew.2.2.1.1]; dsimp only; rw [em.appended, horig, List.length_append]; simp
          · rw [huAFresh, (instr_subst_uses_dests_and_fail hsub0).1]
            simp [allInstrDests, CoreToFullSsa.instrDests, em.destination]
        · have hk0 : k < args0.val.length := by
            have := hkP; rw [alloc.vec.Vec.set_val_eq, List.length_set] at this; exact this
          have huP0 : uP = args0.val[k]'hk0 := by
            have hset : (args0.set edit.position em.fresh).val[k]? = args0.val[k]? := by
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hkPos)]
            exact Option.some.inj ((List.getElem?_eq_getElem hkP).symm.trans (hset.trans (List.getElem?_eq_getElem hk0)))
          exact Or.inr ⟨args0, hterm0, huP0 ▸ List.getElem_mem hk0⟩
  rcases hFromBeforeOrFresh with hdefA | ⟨argsB, htmB, huPB⟩
  · exact Or.inr hdefA
  · rcases havail b blkB dstA argsB hblkB htmB uP huPB with hpaB | ⟨kB, insB, hkB, hinsB, hvB⟩
    · refine Or.inl fun pA => ?_
      obtain ⟨pB, hresTr, hothTr⟩ := hpathTrans pA
      by_cases huRes : uP = edit.result
      · rw [huAEq, huRes, hmapRes]
        exact hresTr (huRes ▸ hpaB pB)
      · rw [huAEq, hrestOther uP huRes]
        rcases hothTr uP huRes (hpaB pB) with hpaA | ⟨huPar, hbLt, hreach⟩
        · exact hpaA
        · exfalso
          obtain ⟨_, us, hus, _⟩ := hwf.usesInBounds b blkB hblkB
          have huInUs : uP ∈ us.val := term_uses_jump_mem (htmB ▸ hus) huPB
          exact hoist_failure_term_no_hdrParam edit hreach hblkB hus uP huInUs huPar
    · by_cases huRes : uP = edit.result
      · rw [huAEq, huRes, hmapRes]
        have hs1 : SsaDefSiteAt before edit.result h.val (some edit.index.val) :=
          ⟨edit.block, edit.atHeader, _, edit.start,
            by simp [allInstrDests, CoreToFullSsa.instrDests, hdstsEq]⟩
        have hs2 : SsaDefSiteAt before edit.result b (some kB) := ⟨blkB, hblkB, insB, hinsB, huRes ▸ hvB⟩
        have hbEqH : b = h.val := (hwf.uniqueDef edit.result h.val (some edit.index.val) b (some kB) hs1 hs2).1.symm
        exact Or.inl fun pA => hparamOnH pA hbEqH
      · rw [huAEq, hrestOther uP huRes]
        exact Or.inr (hdefInBlkToAfter hblkB hblkA hkB hinsB hvB huRes)

/-- **Single-Step `Hoist` Preservation of `HoistSsaAvailability` (`hoist_preserves_ssaAvailability`).** -/
def hoist_preserves_ssaAvailability
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hpos : 0 < h.val)
    (hwf : SsaFuncCoreWf before)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (havail : HoistSsaAvailability before) :
    HoistSsaAvailability after :=
  HoistSsaAvailability.ofPathAvail after
    (hoist_preserves_pathAvailability edit hpos hwf hvtBound havail.toHasPathAvailability)

/-- **Multi-Step `HoistChain` Preservation of `HasPathAvailability` (`hoistChain_pathAvailability`).** -/
theorem hoistChain_pathAvailability {f₀ f : ssa.SsaFunction} {fi : Usize}
    (hcoreWf : SsaFuncCoreWf f₀)
    (hvtAll : ∀ {a b : ssa.SsaFunction} {fx gx : opt.facts.Facts} {h : Usize}
      (edit : Hoist a b fx gx fi h),
      HoistChain f₀ fi a → 0 < h.val →
      SoleUseAtStart a h edit.index edit.parameter →
      HasContextEdge a edit.position edit.marks edit.incoming →
      a.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (havail₀ : HasPathAvailability f₀)
    (hchain : HoistChain f₀ fi f) :
    HasPathAvailability f := by
  induction hchain with
  | refl => exact havail₀
  | step hprev hpos edit hsole hctx ih =>
    exact hoist_preserves_pathAvailability edit hpos
      (hoistChain_ssaFuncCoreWf hcoreWf hvtAll hprev)
      (hvtAll edit hprev hpos hsole hctx) ih

/-- **Multi-Step `HoistChain` Preservation of `HoistSsaAvailability` (`hoistChain_ssaAvailability`):**
If `SsaFuncCoreWf f₀` and `HoistSsaAvailability f₀` hold ONCE on the initial function `f₀` (plus
arena-capacity bound `hvtAll`), then `HoistSsaAvailability f` holds for EVERY reachable function
`f` in `HoistChain f₀ fi`! -/
def hoistChain_ssaAvailability {f₀ f : ssa.SsaFunction} {fi : Usize}
    (hcoreWf : SsaFuncCoreWf f₀)
    (hvtAll : ∀ {a b : ssa.SsaFunction} {fx gx : opt.facts.Facts} {h : Usize}
      (edit : Hoist a b fx gx fi h),
      HoistChain f₀ fi a → 0 < h.val →
      SoleUseAtStart a h edit.index edit.parameter →
      HasContextEdge a edit.position edit.marks edit.incoming →
      a.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (havail₀ : HoistSsaAvailability f₀)
    (hchain : HoistChain f₀ fi f) :
    HoistSsaAvailability f :=
  HoistSsaAvailability.ofPathAvail f
    (hoistChain_pathAvailability hcoreWf hvtAll havail₀.toHasPathAvailability hchain)

/-! ### 4. Goal 2: Verifier Bridge (`build_segments_segGraphSound`, `HoistSsaAvailability.ofVerifyCode'`) -/

/-- Cloning a `List ssa.ValId` via `ValId.Insts.CoreCloneClone` is the identity. -/
private theorem list_clone_valId_eq (xs : List ssa.ValId) :
    List.clone ssa.ValId.Insts.CoreCloneClone.clone xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, bind_tc_eq]
    have ha : ssa.ValId.Insts.CoreCloneClone.clone a = ok a := rfl
    rw [ih, bind_ok, ha, bind_ok]; rfl

/-- `Vec.extend_from_slice` from an empty `Vec ssa.ValId` reproduces `args` verbatim. -/
theorem extend_from_slice_valId_new_eq (args : alloc.vec.Vec ssa.ValId) :
    alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.deref args) = ok args := by
  unfold alloc.vec.Vec.extend_from_slice
  have hle : (alloc.vec.Vec.new ssa.ValId).length + (alloc.vec.Vec.deref args).length ≤ Usize.max := by
    simp [alloc.vec.Vec.new, alloc.vec.Vec.deref]
  simp only [hle, ↓reduceDIte, bind_tc_eq]
  rw [list_clone_valId_eq, bind_ok]
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- Every argument of a `.Jump dst args` terminator is collected by `ssa.verify.term_uses`
(constructively proved directly from `ssa.verify.term_uses`, independent of `SegGraph`). -/
theorem verify_term_uses_jump_mem {dst : ssa.BlockId} {args : Specret.Values} :
    ∃ us, ssa.verify.term_uses (.Jump dst args) (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ args.val, u ∈ us.val := by
  refine ⟨args, ?_, fun _ hu => hu⟩
  unfold ssa.verify.term_uses
  exact extend_from_slice_valId_new_eq args

/-- Every `ValId` reported by `ssa.verify.instr_defs` belongs to `allInstrDests`. -/
theorem instr_defs_subset_allInstrDests {ins : ssa.SsaInstr} {vals : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals) :
    ∀ v ∈ vals.val, v ∈ allInstrDests ins := by
  cases ins with
  | CallDirect dsts _ _ _ =>
    unfold ssa.verify.instr_defs at h; dsimp only at h
    rw [extend_from_slice_valId_new_eq] at h
    cases Result.ok_injective h
    intro v hv; simpa [allInstrDests, CoreToFullSsa.instrDests] using hv
  | Prim dsts _ _ _ =>
    unfold ssa.verify.instr_defs at h; dsimp only at h
    rw [extend_from_slice_valId_new_eq] at h
    cases Result.ok_injective h
    intro v hv; simpa [allInstrDests, CoreToFullSsa.instrDests] using hv
  | RecvPeek d1 d2 =>
    unfold ssa.verify.instr_defs at h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    have h1 := BeamcProofs.Ssa.push_ok _ _ _ ho1
    have h2 := BeamcProofs.Ssa.push_ok _ _ _ h
    intro v hv
    rw [h2, h1] at hv
    simp [allInstrDests, CoreToFullSsa.instrDests, alloc.vec.Vec.new] at hv ⊢
    exact hv
  | RecvWait _ _ | RecvRemove | RedsCheck _ | HeapCheck _ | Line _ =>
    unfold ssa.verify.instr_defs at h
    cases Result.ok_injective h
    intro v hv; simp [alloc.vec.Vec.new] at hv
  | _ =>
    unfold ssa.verify.instr_defs at h
    have h1 := BeamcProofs.Ssa.push_ok _ _ _ h
    intro v hv
    rw [h1] at hv
    simp [allInstrDests, CoreToFullSsa.instrDests, alloc.vec.Vec.new] at hv ⊢
    exact hv

/-- Minimal structural bridge for `ssa.verify.build_segments f = ok g` connecting block-level
`CfgPath f` steps to verifier `SegmentWalk g` paths and `SsaDefSite f g` back to `allInstrDests`.
Constructively discharged for every verified function by `build_segments_segGraphSound`. -/
structure SegGraphSound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) : Prop where
  /-- Entry block `0` starts at segment `0`. -/
  baseZero : g.base.val[0]? = some 0#u32
  /-- Every `CfgPath f b` corresponds to a `SegmentWalk g` ending at `g.base[b]` such that any
  segment `s` visited on the walk that holds an `SsaDefSite f g v s pos` implies `DefinedOnPath f p v`. -/
  pathToWalk : ∀ {b : Nat} (p : CfgPath f b),
    ∃ (base : U32) (walk : List Nat),
      g.base.val[b]? = some base ∧
      BeamcProofs.Ssa.SegmentWalk g base.val walk ∧
      ∀ (v : ssa.ValId) (node : U32) (pos : I64),
        BeamcProofs.Ssa.SsaDefSite f g v.val node pos →
        node.val ∈ walk →
        node ≠ base →
        DefinedOnPath f p v
  /-- Intra-block walk from `g.base[b]` to `term_node g blk b`: any `SsaDefSite` on the intra-block
  segments either belongs to `blk.params` (giving `DefinedOnPath` at `b` when `node = base`), or
  to `blk.instrs` (giving an instruction destination in `blk`). -/
  intraBlockToTerm : ∀ {b : Usize} {hb : b.val < f.blocks.val.length}
      {base termNode : U32} {walk : List Nat},
    g.base.val[b.val]? = some base →
    ssa.verify.term_node g (f.blocks.val[b.val]'hb) b = ok termNode →
    BeamcProofs.Ssa.SegmentWalk g base.val walk →
    ∃ walkT,
      BeamcProofs.Ssa.SegmentWalk g termNode.val walkT ∧
      ∀ (v : ssa.ValId) (node : U32) (pos : I64),
        BeamcProofs.Ssa.SsaDefSite f g v.val node pos →
        node.val ∈ walkT →
        (node.val ∈ walk ∧ node ≠ base) ∨
        (node = base ∧ v ∈ (f.blocks.val[b.val]'hb).params.val) ∨
        ∃ k ins, k < (f.blocks.val[b.val]'hb).instrs.val.length ∧
          (f.blocks.val[b.val]'hb).instrs.val[k]? = some ins ∧ v ∈ allInstrDests ins
  /-- Every `.Jump dst args` terminator's arguments are collected by `ssa.verify.term_uses`. -/
  jumpTermUses : ∀ {b : Nat} {blk : ssa.SsaBlock} {dst : ssa.BlockId} {args : Specret.Values},
    f.blocks.val[b]? = some blk →
    blk.term = .Jump dst args →
    ∃ us, ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ args.val, u ∈ us.val

private theorem termJumpEdge_mem_termTargets {tm : ssa.SsaTerm} {dst : ssa.BlockId} {args : List ssa.ValId}
    (h : TermJumpEdge tm dst args) : dst ∈ BeamcProofs.Ssa.termTargets tm := by
  cases h with
  | jump => simp [BeamcProofs.Ssa.termTargets]
  | branchYes => simp [BeamcProofs.Ssa.termTargets]
  | branchNo => simp [BeamcProofs.Ssa.termTargets]

/-- **Constructive discharge of `SegGraphSound`:**
From `StructOK f` (from `verify_struct`), the single `U32` instruction-index bound matching
`build_segments`'s `as u32` cast on `ibase`, and `ssa.verify.build_segments f = ok g`,
constructs `SegGraphSound f g` with zero manual dominance assumptions. -/
theorem build_segments_segGraphSound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (hstruct : BeamcProofs.Ssa.StructOK f)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hg : ssa.verify.build_segments f = ok g) :
    SegGraphSound f g := by
  have hspec := BeamcProofs.Ssa.build_segments_sound hinstrBound hg
  -- Helper 1: walk intra-block segments from `s1` to `s2` within block `b`
  have hwalkIntra : ∀ (b : Nat) (hb : b < f.blocks.val.length) (s1 s2 : Nat)
      (hle : s1 ≤ s2)
      (hhi : s2 ≤ BeamcProofs.Ssa.segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length)
      (walk : List Nat),
      BeamcProofs.Ssa.SegmentWalk g (BeamcProofs.Ssa.blockBase f b + s1) walk →
      ∃ walk', BeamcProofs.Ssa.SegmentWalk g (BeamcProofs.Ssa.blockBase f b + s2) walk' ∧
        ∀ u ∈ walk', u ∈ walk ∨ (BeamcProofs.Ssa.blockBase f b + s1 < u ∧ u ≤ BeamcProofs.Ssa.blockBase f b + s2) := by
    intro b hb s1 s2 hle
    induction hle with
    | refl =>
      intro _ walk hw; exact ⟨walk, hw, fun _ hu => Or.inl hu⟩
    | @step m hle' ih =>
      intro hhi walk hw
      have hleM : s1 ≤ m := hle'
      obtain ⟨walkM, hwM, hmemM⟩ := ih (by omega) walk hw
      have hedge := hspec.intra_edge b hb m (by omega)
      refine ⟨(BeamcProofs.Ssa.blockBase f b + m + 1) :: walkM, .next hwM hedge, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | huM
      · exact Or.inr ⟨by omega, Nat.le_refl _⟩
      · rcases hmemM u huM with huW | ⟨hlo, hhiM⟩
        · exact Or.inl huW
        · exact Or.inr ⟨hlo, by omega⟩
  -- Helper 2: classify any `SsaDefSite` whose segment lies inside block `b`'s segment interval
  have hsiteInBlk : ∀ {b : Nat} (hb : b < f.blocks.val.length)
      {v : ssa.ValId} {node : U32} {pos : I64},
      BeamcProofs.Ssa.SsaDefSite f g v.val node pos →
      BeamcProofs.Ssa.blockBase f b ≤ node.val →
      node.val < BeamcProofs.Ssa.blockBase f (b + 1) →
      (node.val = BeamcProofs.Ssa.blockBase f b ∧ v ∈ (f.blocks.val[b]'hb).params.val) ∨
      ∃ (k : Nat) (hk : k < (f.blocks.val[b]'hb).instrs.val.length) (ins : ssa.SsaInstr),
        (f.blocks.val[b]'hb).instrs.val[k]? = some ins ∧
        v ∈ allInstrDests ins ∧
        ((BeamcProofs.Ssa.edgeOf ins = none ∧
          node.val = BeamcProofs.Ssa.blockBase f b + BeamcProofs.Ssa.segOffset (f.blocks.val[b]'hb).instrs.val k) ∨
         (∃ t, BeamcProofs.Ssa.edgeOf ins = some t ∧
          node.val = BeamcProofs.Ssa.blockBase f b + BeamcProofs.Ssa.segOffset (f.blocks.val[b]'hb).instrs.val k + 1)) := by
    intro b hb v node pos hsite hlo hhi
    cases hsite with
    | parameter b' blk' hblk' hbase' hval' _ =>
      rw [← alloc.vec.Vec.index_slice_index] at hblk' hbase'
      obtain ⟨hb'Lt, hblk'Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hblk'
      obtain ⟨_, hbase'Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbase'
      have hnodeVal : node.val = BeamcProofs.Ssa.blockBase f b'.val := by
        rw [hbase'Eq, hspec.base_val b'.val hb'Lt]
      have hnodeLtSucc : node.val < BeamcProofs.Ssa.blockBase f (b'.val + 1) := by
        rw [hnodeVal, BeamcProofs.Ssa.blockBase_succ hb'Lt, BeamcProofs.Ssa.blockSegCount]; omega
      have hbEq : b = b'.val :=
        BeamcProofs.Ssa.blockBase_disjoint hb hb'Lt hlo hhi (hnodeVal ▸ Nat.le_refl _) hnodeLtSucc
      subst hbEq
      obtain ⟨val, hvalMem, hvalEq⟩ := hval'
      have hvEq : v = val := UScalar.eq_of_val_eq hvalEq.symm
      exact Or.inl ⟨hnodeVal, by rw [hvEq, ← hblk'Eq]; exact hvalMem⟩
    | destination b' i' blk' ins' base' seg' vals' hblk' hins' hbase' hseg' hdefs' hval' hpos' =>
      rw [← alloc.vec.Vec.index_slice_index] at hblk' hins' hbase'
      obtain ⟨hb'Lt, hblk'Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hblk'
      obtain ⟨hi'Lt, hins'Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins'
      obtain ⟨_, hbase'Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbase'
      have hi'LtF : i'.val < (f.blocks.val[b'.val]'hb'Lt).instrs.val.length := hblk'Eq ▸ hi'Lt
      have hins'At : (f.blocks.val[b'.val]'hb'Lt).instrs.val[i'.val]? = some ins' := by
        rw [← hblk'Eq, hins'Eq, List.getElem?_eq_getElem hi'Lt]
      have hbase'Val : base'.val = BeamcProofs.Ssa.blockBase f b'.val := by
        rw [hbase'Eq, hspec.base_val b'.val hb'Lt]
      have hseg'Val : seg'.val = BeamcProofs.Ssa.segOffset (f.blocks.val[b'.val]'hb'Lt).instrs.val i'.val :=
        hspec.seg_of_val b' i' hb'Lt hi'LtF seg' hseg'
      have haddOk : ∀ (x y z : U32), x + y = ok z → z.val = x.val + y.val := by
        intro x y z h; have := UScalar.add_equiv x y; rw [h] at this; simp at this; simpa using this.2.1
      have hnodeInB' :
          BeamcProofs.Ssa.blockBase f b'.val ≤ node.val ∧
          node.val < BeamcProofs.Ssa.blockBase f (b'.val + 1) ∧
          ((BeamcProofs.Ssa.edgeOf ins' = none ∧
            node.val = BeamcProofs.Ssa.blockBase f b'.val +
              BeamcProofs.Ssa.segOffset (f.blocks.val[b'.val]'hb'Lt).instrs.val i'.val) ∨
           (∃ t, BeamcProofs.Ssa.edgeOf ins' = some t ∧
            node.val = BeamcProofs.Ssa.blockBase f b'.val +
              BeamcProofs.Ssa.segOffset (f.blocks.val[b'.val]'hb'Lt).instrs.val i'.val + 1)) := by
        rcases hpos' with ⟨hedge, hadd, _⟩ | ⟨tgt, cur, hedge, hadd1, hadd2, _⟩
        · rw [BeamcProofs.Ssa.instr_edge_eq] at hedge
          have hedgeNone : BeamcProofs.Ssa.edgeOf ins' = none := Result.ok_injective hedge
          have hnVal : node.val = BeamcProofs.Ssa.blockBase f b'.val +
              BeamcProofs.Ssa.segOffset (f.blocks.val[b'.val]'hb'Lt).instrs.val i'.val := by
            rw [haddOk _ _ _ hadd, hbase'Val, hseg'Val]
          have hmono := BeamcProofs.Ssa.segOffset_mono (instrs := (f.blocks.val[b'.val]'hb'Lt).instrs.val)
            (Nat.le_of_lt hi'LtF)
          refine ⟨by omega, ?_, Or.inl ⟨hedgeNone, hnVal⟩⟩
          rw [BeamcProofs.Ssa.blockBase_succ hb'Lt, BeamcProofs.Ssa.blockSegCount]; omega
        · rw [BeamcProofs.Ssa.instr_edge_eq] at hedge
          have hedgeSome : BeamcProofs.Ssa.edgeOf ins' = some tgt := Result.ok_injective hedge
          have hnVal : node.val = BeamcProofs.Ssa.blockBase f b'.val +
              BeamcProofs.Ssa.segOffset (f.blocks.val[b'.val]'hb'Lt).instrs.val i'.val + 1 := by
            have h1 := haddOk _ _ _ hadd1
            have h2 := haddOk _ _ _ hadd2
            simp at h2; rw [h2, h1, hbase'Val, hseg'Val]
          have hins'EqF : (f.blocks.val[b'.val]'hb'Lt).instrs.val[i'.val]'hi'LtF = ins' :=
            Option.some.inj ((List.getElem?_eq_getElem hi'LtF).symm.trans hins'At)
          have hsucc := BeamcProofs.Ssa.segOffset_succ hi'LtF
          have hmono := BeamcProofs.Ssa.segOffset_mono (instrs := (f.blocks.val[b'.val]'hb'Lt).instrs.val)
            (by omega : i'.val + 1 ≤ (f.blocks.val[b'.val]'hb'Lt).instrs.val.length)
          have hec1 : BeamcProofs.Ssa.segEdgeCount ((f.blocks.val[b'.val]'hb'Lt).instrs.val[i'.val]'hi'LtF) = 1 := by
            rw [hins'EqF]; simp [BeamcProofs.Ssa.segEdgeCount, hedgeSome]
          refine ⟨by omega, ?_, Or.inr ⟨tgt, hedgeSome, hnVal⟩⟩
          rw [BeamcProofs.Ssa.blockBase_succ hb'Lt, BeamcProofs.Ssa.blockSegCount]; omega
      have hbEq : b = b'.val :=
        BeamcProofs.Ssa.blockBase_disjoint hb hb'Lt hlo hhi hnodeInB'.1 hnodeInB'.2.1
      subst hbEq
      obtain ⟨val, hvalMem, hvalEq⟩ := hval'
      have hvEq : v = val := UScalar.eq_of_val_eq hvalEq.symm
      exact Or.inr ⟨i'.val, hi'LtF, ins', hins'At,
        hvEq ▸ instr_defs_subset_allInstrDests hdefs' val hvalMem, hnodeInB'.2.2⟩
  -- Helper 3: `base` lookup from `b < f.blocks.val.length`
  have hbaseAt : ∀ {b : Nat} (hb : b < f.blocks.val.length),
      ∃ base : U32, g.base.val[b]? = some base ∧ base.val = BeamcProofs.Ssa.blockBase f b := by
    intro b hb
    have hlt : b < g.base.val.length := hspec.base_len.symm ▸ hb
    exact ⟨g.base.val[b]'hlt, List.getElem?_eq_getElem hlt, hspec.base_val b hb⟩
  -- Helper 4: if `v ∈ blk.params.val` at the end of `p : CfgPath f b`, then `DefinedOnPath f p v`
  have hparamDefOnPath : ∀ {b : Nat} (p : CfgPath f b) {blk : ssa.SsaBlock} {v : ssa.ValId},
      f.blocks.val[b]? = some blk → v ∈ blk.params.val → DefinedOnPath f p v := by
    intro b p blk v hblk hv
    cases p with
    | start h0 =>
      have hEq := Option.some.inj (h0.symm.trans hblk)
      exact hEq ▸ hv
    | jumpStep _ _ _ hdst =>
      have hEq := Option.some.inj (hdst.symm.trans hblk)
      exact Or.inr (Or.inr (hEq ▸ hv))
    | @failStep bF blkF rowF insF fbF _ hblkF hrowF hfbF =>
      exfalso
      have hbFLt : bF < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkF).1
      have hblkFEq : f.blocks.val[bF]'hbFLt = blkF :=
        Option.some.inj ((List.getElem?_eq_getElem hbFLt).symm.trans hblkF)
      have hrowFLt : rowF < blkF.instrs.val.length := (List.getElem?_eq_some_iff.mp hrowF).1
      have hinsFEq : blkF.instrs.val[rowF]'hrowFLt = insF :=
        Option.some.inj ((List.getElem?_eq_getElem hrowFLt).symm.trans hrowF)
      have hexcF : BeamcProofs.Ssa.ExcOK f insF := by
        have h0 := (hstruct.2 bF hbFLt).2 rowF (hblkFEq.symm ▸ hrowFLt)
        have h1 : (f.blocks.val[bF]'hbFLt).instrs.val[rowF]'(hblkFEq.symm ▸ hrowFLt) = insF := by
          have : ∀ (x : ssa.SsaBlock) (hx : x = blkF) (hr : rowF < x.instrs.val.length),
              x.instrs.val[rowF]'hr = insF := by
            intro x hx hr; subst hx; exact hinsFEq
          exact this _ hblkFEq _
        exact h1 ▸ h0
      have h1 := hexcF fbF (edgeOf_of_instrFailBlock hfbF)
      have hlen0 := h1.2
      have hdstEq : f.blocks.val[fbF.val]'h1.1 = blk :=
        Option.some.inj ((List.getElem?_eq_getElem h1.1).symm.trans hblk)
      rw [hdstEq] at hlen0; rw [hlen0] at hv; cases hv
  -- Construct `SegGraphSound f g`
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- baseZero
    obtain ⟨h0, _⟩ := hstruct.1
    obtain ⟨base0, hbase0, hbase0Val⟩ := hbaseAt h0
    have hEq0 : base0 = 0#u32 := UScalar.eq_of_val_eq (hbase0Val.trans (BeamcProofs.Ssa.blockBase_zero f))
    exact hEq0 ▸ hbase0
  · -- pathToWalk
    intro b p
    induction p with
    | @start entry h0 =>
      have h0Lt : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp h0).1
      obtain ⟨base0, hbase0, hbase0Val⟩ := hbaseAt h0Lt
      have hEq0 : base0.val = 0 := hbase0Val.trans (BeamcProofs.Ssa.blockBase_zero f)
      refine ⟨base0, [0], hbase0, hEq0.symm ▸ .entry, ?_⟩
      intro v node pos _ hmem hne
      simp at hmem
      exact (hne (UScalar.eq_of_val_eq (hmem.trans hEq0.symm))).elim
    | @jumpStep b1 blk1 dstBlk dst args prev hblk1 hedge1 hdst ih =>
      obtain ⟨base1, walk1, hbase1, hwalk1, hsound1⟩ := ih
      have hb1Lt : b1 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk1).1
      have hdstLt : dst.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
      have hblk1Eq : f.blocks.val[b1]'hb1Lt = blk1 :=
        Option.some.inj ((List.getElem?_eq_getElem hb1Lt).symm.trans hblk1)
      obtain ⟨base1', hbase1', hbase1'Val⟩ := hbaseAt hb1Lt
      have hb1Eq : base1 = base1' := Option.some.inj (hbase1.symm.trans hbase1')
      have hbase1Val : base1.val = BeamcProofs.Ssa.blockBase f b1 := hb1Eq ▸ hbase1'Val
      obtain ⟨baseDst, hbaseDst, hbaseDstVal⟩ := hbaseAt hdstLt
      have hw1' : BeamcProofs.Ssa.SegmentWalk g (BeamcProofs.Ssa.blockBase f b1 + 0) walk1 := by
        simpa [hbase1Val] using hwalk1
      obtain ⟨walkEnd, hwalkEnd, hmemEnd⟩ := hwalkIntra b1 hb1Lt 0
        (BeamcProofs.Ssa.segOffset (f.blocks.val[b1]'hb1Lt).instrs.val (f.blocks.val[b1]'hb1Lt).instrs.val.length)
        (Nat.zero_le _) (Nat.le_refl _) walk1 hw1'
      have htermEdge := hspec.term_edge b1 hb1Lt dst
        (hblk1Eq.symm ▸ termJumpEdge_mem_termTargets hedge1) hdstLt
      refine ⟨baseDst, BeamcProofs.Ssa.blockBase f dst.val :: walkEnd, hbaseDst,
        hbaseDstVal.symm ▸ .next hwalkEnd htermEdge, ?_⟩
      intro v node pos hsite hmem hne
      rcases List.mem_cons.mp hmem with hnodeEqDst | hmemE
      · exact (hne (UScalar.eq_of_val_eq (hnodeEqDst.trans hbaseDstVal.symm))).elim
      · rcases hmemEnd node.val hmemE with hmem1 | ⟨hlo, hhi⟩
        · by_cases hnodeB1 : node = base1
          · have hlo1 : BeamcProofs.Ssa.blockBase f b1 ≤ node.val := by rw [hnodeB1, hbase1Val]
            have hhi1 : node.val < BeamcProofs.Ssa.blockBase f (b1 + 1) := by
              rw [hnodeB1, hbase1Val, BeamcProofs.Ssa.blockBase_succ hb1Lt, BeamcProofs.Ssa.blockSegCount]; omega
            rcases hsiteInBlk hb1Lt hsite hlo1 hhi1 with ⟨_, hpar⟩ | ⟨k, hk, ins, hins, hvIn, _⟩
            · exact Or.inl (hparamDefOnPath prev hblk1 (hblk1Eq ▸ hpar))
            · exact Or.inr (Or.inl ⟨k, ins, hblk1Eq ▸ hk, hblk1Eq ▸ hins, hvIn⟩)
          · exact Or.inl (hsound1 v node pos hsite hmem1 hnodeB1)
        · have hhi1 : node.val < BeamcProofs.Ssa.blockBase f (b1 + 1) := by
            rw [BeamcProofs.Ssa.blockBase_succ hb1Lt, BeamcProofs.Ssa.blockSegCount]; omega
          rcases hsiteInBlk hb1Lt hsite (by omega) hhi1 with ⟨hnode0, _⟩ | ⟨k, hk, ins, hins, hvIn, _⟩
          · omega
          · exact Or.inr (Or.inl ⟨k, ins, hblk1Eq ▸ hk, hblk1Eq ▸ hins, hvIn⟩)
    | @failStep b1 blk1 row ins fb prev hblk1 hrow hfb ih =>
      obtain ⟨base1, walk1, hbase1, hwalk1, hsound1⟩ := ih
      have hb1Lt : b1 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk1).1
      have hblk1Eq : f.blocks.val[b1]'hb1Lt = blk1 :=
        Option.some.inj ((List.getElem?_eq_getElem hb1Lt).symm.trans hblk1)
      have hrowLt : row < blk1.instrs.val.length := (List.getElem?_eq_some_iff.mp hrow).1
      have hrowLtF : row < (f.blocks.val[b1]'hb1Lt).instrs.val.length := hblk1Eq.symm ▸ hrowLt
      have hinsAtF : (f.blocks.val[b1]'hb1Lt).instrs.val[row]'hrowLtF = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hrowLtF).symm.trans (hblk1Eq.symm ▸ hrow))
      have hedgeRow : BeamcProofs.Ssa.edgeOf ((f.blocks.val[b1]'hb1Lt).instrs.val[row]'hrowLtF) = some fb :=
        hinsAtF ▸ edgeOf_of_instrFailBlock hfb
      have hfbLt : fb.val < f.blocks.val.length :=
        ((hstruct.2 b1 hb1Lt).2 row hrowLtF fb hedgeRow).1
      obtain ⟨base1', hbase1', hbase1'Val⟩ := hbaseAt hb1Lt
      have hb1Eq : base1 = base1' := Option.some.inj (hbase1.symm.trans hbase1')
      have hbase1Val : base1.val = BeamcProofs.Ssa.blockBase f b1 := hb1Eq ▸ hbase1'Val
      obtain ⟨baseFb, hbaseFb, hbaseFbVal⟩ := hbaseAt hfbLt
      have hw1' : BeamcProofs.Ssa.SegmentWalk g (BeamcProofs.Ssa.blockBase f b1 + 0) walk1 := by
        simpa [hbase1Val] using hwalk1
      obtain ⟨walkRow, hwalkRow, hmemRow⟩ := hwalkIntra b1 hb1Lt 0
        (BeamcProofs.Ssa.segOffset (f.blocks.val[b1]'hb1Lt).instrs.val row)
        (Nat.zero_le _)
        (BeamcProofs.Ssa.segOffset_mono (Nat.le_of_lt hrowLtF)) walk1 hw1'
      have hfailEdge := hspec.fail_edge b1 hb1Lt row hrowLtF fb hedgeRow hfbLt
      refine ⟨baseFb, BeamcProofs.Ssa.blockBase f fb.val :: walkRow, hbaseFb,
        hbaseFbVal.symm ▸ .next hwalkRow hfailEdge, ?_⟩
      intro v node pos hsite hmem hne
      rcases List.mem_cons.mp hmem with hnodeEqFb | hmemR
      · exact (hne (UScalar.eq_of_val_eq (hnodeEqFb.trans hbaseFbVal.symm))).elim
      · have hltRowOfLe : ∀ (k : Nat) (hk : k < (f.blocks.val[b1]'hb1Lt).instrs.val.length) (ins0 : ssa.SsaInstr),
            (f.blocks.val[b1]'hb1Lt).instrs.val[k]? = some ins0 →
            ((BeamcProofs.Ssa.edgeOf ins0 = none ∧
              node.val = BeamcProofs.Ssa.blockBase f b1 + BeamcProofs.Ssa.segOffset (f.blocks.val[b1]'hb1Lt).instrs.val k) ∨
             (∃ t, BeamcProofs.Ssa.edgeOf ins0 = some t ∧
              node.val = BeamcProofs.Ssa.blockBase f b1 + BeamcProofs.Ssa.segOffset (f.blocks.val[b1]'hb1Lt).instrs.val k + 1)) →
            node.val ≤ BeamcProofs.Ssa.blockBase f b1 + BeamcProofs.Ssa.segOffset (f.blocks.val[b1]'hb1Lt).instrs.val row →
            k < row := by
          intro k hk ins0 hins0 hnodeForm hleRow
          by_contra hge
          have hrowLeK : row ≤ k := Nat.le_of_not_lt hge
          rcases Nat.eq_or_lt_of_le hrowLeK with rfl | hrowLtK
          · have hins0Eq : ins0 = (f.blocks.val[b1]'hb1Lt).instrs.val[row]'hrowLtF :=
              Option.some.inj (hins0.symm.trans (List.getElem?_eq_getElem hrowLtF))
            rcases hnodeForm with ⟨hnone, _⟩ | ⟨_, _, hEq1⟩
            · rw [hins0Eq, hedgeRow] at hnone; cases hnone
            · omega
          · have hsucc := BeamcProofs.Ssa.segOffset_succ hrowLtF
            have hec1 : BeamcProofs.Ssa.segEdgeCount ((f.blocks.val[b1]'hb1Lt).instrs.val[row]'hrowLtF) = 1 := by
              simp [BeamcProofs.Ssa.segEdgeCount, hedgeRow]
            have hmono := BeamcProofs.Ssa.segOffset_mono (instrs := (f.blocks.val[b1]'hb1Lt).instrs.val)
              (by omega : row + 1 ≤ k)
            rcases hnodeForm with ⟨_, hEq0⟩ | ⟨_, _, hEq1⟩ <;> omega
        rcases hmemRow node.val hmemR with hmem1 | ⟨hlo, hhi⟩
        · by_cases hnodeB1 : node = base1
          · have hlo1 : BeamcProofs.Ssa.blockBase f b1 ≤ node.val := by rw [hnodeB1, hbase1Val]
            have hhi1 : node.val < BeamcProofs.Ssa.blockBase f (b1 + 1) := by
              rw [hnodeB1, hbase1Val, BeamcProofs.Ssa.blockBase_succ hb1Lt, BeamcProofs.Ssa.blockSegCount]; omega
            rcases hsiteInBlk hb1Lt hsite hlo1 hhi1 with ⟨_, hpar⟩ | ⟨k, hk, ins0, hins0, hvIn, hnodeForm⟩
            · exact Or.inl (hparamDefOnPath prev hblk1 (hblk1Eq ▸ hpar))
            · have hkLtRow := hltRowOfLe k hk ins0 hins0 hnodeForm (by rw [hnodeB1, hbase1Val]; omega)
              exact Or.inr ⟨k, ins0, hkLtRow, hblk1Eq ▸ hins0, hvIn⟩
          · exact Or.inl (hsound1 v node pos hsite hmem1 hnodeB1)
        · have hhi1 : node.val < BeamcProofs.Ssa.blockBase f (b1 + 1) := by
            have hmono := BeamcProofs.Ssa.segOffset_mono (instrs := (f.blocks.val[b1]'hb1Lt).instrs.val)
              (Nat.le_of_lt hrowLtF)
            rw [BeamcProofs.Ssa.blockBase_succ hb1Lt, BeamcProofs.Ssa.blockSegCount]; omega
          rcases hsiteInBlk hb1Lt hsite (by omega) hhi1 with ⟨hnode0, _⟩ | ⟨k, hk, ins0, hins0, hvIn, hnodeForm⟩
          · omega
          · have hkLtRow := hltRowOfLe k hk ins0 hins0 hnodeForm hhi
            exact Or.inr ⟨k, ins0, hkLtRow, hblk1Eq ▸ hins0, hvIn⟩
  · -- intraBlockToTerm
    intro b hb base termNode walk hbase htermNode hwalk
    obtain ⟨base', hbase', hbase'Val⟩ := hbaseAt hb
    have hbEq : base = base' := Option.some.inj (hbase.symm.trans hbase')
    have hbaseVal : base.val = BeamcProofs.Ssa.blockBase f b.val := hbEq ▸ hbase'Val
    have htermVal := hspec.term_node_val b hb termNode htermNode
    have hw' : BeamcProofs.Ssa.SegmentWalk g (BeamcProofs.Ssa.blockBase f b.val + 0) walk := by
      simpa [hbaseVal] using hwalk
    obtain ⟨walkT, hwalkT, hmemT⟩ := hwalkIntra b.val hb 0
      (BeamcProofs.Ssa.segOffset (f.blocks.val[b.val]'hb).instrs.val (f.blocks.val[b.val]'hb).instrs.val.length)
      (Nat.zero_le _) (Nat.le_refl _) walk hw'
    refine ⟨walkT, htermVal.symm ▸ hwalkT, ?_⟩
    intro v node pos hsite hmem
    rcases hmemT node.val hmem with hmemW | ⟨hlo, hhi⟩
    · by_cases hnodeB : node = base
      · have hloB : BeamcProofs.Ssa.blockBase f b.val ≤ node.val := by rw [hnodeB, hbaseVal]
        have hhiB : node.val < BeamcProofs.Ssa.blockBase f (b.val + 1) := by
          rw [hnodeB, hbaseVal, BeamcProofs.Ssa.blockBase_succ hb, BeamcProofs.Ssa.blockSegCount]; omega
        rcases hsiteInBlk hb hsite hloB hhiB with ⟨_, hpar⟩ | ⟨k, hk, ins, hins, hvIn, _⟩
        · exact Or.inr (Or.inl ⟨hnodeB, hpar⟩)
        · exact Or.inr (Or.inr ⟨k, ins, hk, hins, hvIn⟩)
      · exact Or.inl ⟨hmemW, hnodeB⟩
    · have hhiB : node.val < BeamcProofs.Ssa.blockBase f (b.val + 1) := by
        rw [BeamcProofs.Ssa.blockBase_succ hb, BeamcProofs.Ssa.blockSegCount]; omega
      rcases hsiteInBlk hb hsite (by omega) hhiB with ⟨hnode0, _⟩ | ⟨k, hk, ins, hins, hvIn, _⟩
      · omega
      · exact Or.inr (Or.inr ⟨k, ins, hk, hins, hvIn⟩)
  · -- jumpTermUses
    intro b blk dst args _ htm
    rw [htm]
    exact verify_term_uses_jump_mem

/-- **Verifier Bridge (`HoistSsaAvailability.ofVerifyCode`):**
Constructs `HoistSsaAvailability f` directly from `ssa.verify.verify_code f = ok 0#u8` (via
`BeamcProofs.Ssa.verify_code_def_before_use`) plus `SegGraphSound f g` on the verifier's
segment graph `g`. -/
def HoistSsaAvailability.ofVerifyCode {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hseg : ∀ g, ssa.verify.build_segments f = ok g → SegGraphSound f g) :
    HoistSsaAvailability f := by
  refine HoistSsaAvailability.ofPathAvail f fun b blk dst args hblk htm u hu => ?_
  obtain ⟨g, d, hg, hdefBefore⟩ := BeamcProofs.Ssa.verify_code_def_before_use f hverify
  have hsg := hseg g hg
  have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  let bU : Usize := avail_usize_of_lt hbLt
  have hblkEq : f.blocks.val[bU.val]'hbLt = blk :=
    Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
  obtain ⟨us, hus, huInUs⟩ := hsg.jumpTermUses hblk htm
  obtain ⟨termNode, htermNode, hvLt, hpLt, hsite, hpaths, _⟩ :=
    (hdefBefore bU hbLt).1 u us (hblkEq.symm ▸ hus) (huInUs u hu)
  by_cases hinsB : ∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ u ∈ allInstrDests ins
  · exact Or.inr hinsB
  · refine Or.inl fun p => ?_
    obtain ⟨base, walk, hbase, hwalk, hwalkSound⟩ := hsg.pathToWalk p
    obtain ⟨walkT, hwalkT, hwalkTSound⟩ := hsg.intraBlockToTerm (b := bU) hbase htermNode hwalk
    have hmemT : (d.def_node.val[u.val]'hvLt).val ∈ walkT := hpaths walkT hwalkT
    rcases hwalkTSound u (d.def_node.val[u.val]'hvLt) (d.def_pos.val[u.val]'hpLt) hsite hmemT with
      ⟨hmemW, hneBase⟩ | ⟨_, hpar⟩ | hinsB'
    · exact hwalkSound u (d.def_node.val[u.val]'hvLt) (d.def_pos.val[u.val]'hpLt) hsite hmemW hneBase
    · rw [hblkEq] at hpar
      cases p with
      | start h0 =>
        have hEq0 := Option.some.inj (h0.symm.trans hblk)
        exact hEq0 ▸ hpar
      | jumpStep _ _ _ hdst =>
        have hEqD := Option.some.inj (hdst.symm.trans hblk)
        exact Or.inr (Or.inr (hEqD ▸ hpar))
      | @failStep bF blkF rowF insF fbF _ hblkF hrowF hfbF =>
        exfalso
        obtain ⟨_, hblksOk⟩ := BeamcProofs.Ssa.verify_struct f hverify
        have hbFLt : bF < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkF).1
        have hblkFEq : f.blocks.val[bF]'hbFLt = blkF :=
          Option.some.inj ((List.getElem?_eq_getElem hbFLt).symm.trans hblkF)
        have hrowFLt : rowF < blkF.instrs.val.length := (List.getElem?_eq_some_iff.mp hrowF).1
        have hinsFEq : blkF.instrs.val[rowF]'hrowFLt = insF :=
          Option.some.inj ((List.getElem?_eq_getElem hrowFLt).symm.trans hrowF)
        have hexcF : BeamcProofs.Ssa.ExcOK f insF := by
          have h0 := (hblksOk bF hbFLt).2 rowF (hblkFEq.symm ▸ hrowFLt)
          have h1 : (f.blocks.val[bF]'hbFLt).instrs.val[rowF]'(hblkFEq.symm ▸ hrowFLt) = insF := by
            have : ∀ (x : ssa.SsaBlock) (hx : x = blkF) (hr : rowF < x.instrs.val.length),
                x.instrs.val[rowF]'hr = insF := by
              intro x hx hr; subst hx; exact hinsFEq
            exact this _ hblkFEq _
          exact h1 ▸ h0
        have h1 := hexcF fbF (edgeOf_of_instrFailBlock hfbF)
        have hlen0 := h1.2
        have hdstEq : f.blocks.val[fbF.val]'h1.1 = blk :=
          Option.some.inj ((List.getElem?_eq_getElem h1.1).symm.trans hblk)
        rw [hdstEq] at hlen0
        rw [hlen0] at hpar; cases hpar
    · exact False.elim (hinsB (hblkEq ▸ hinsB'))

/-- **Zero-interface Verifier Bridge (`HoistSsaAvailability.ofVerifyCode'`):**
Directly derives `HoistSsaAvailability f` from `ssa.verify.verify_code f = ok 0#u8` and the
single `U32` instruction-index bound, with **zero `SegGraphSound` parameter** and zero manual
dominance assumptions. -/
def HoistSsaAvailability.ofVerifyCode' {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32) :
    HoistSsaAvailability f :=
  HoistSsaAvailability.ofVerifyCode hverify fun _ hg =>
    build_segments_segGraphSound (BeamcProofs.Ssa.verify_struct f hverify) hinstrBound hg

end BeamcProofs.Opt.Extracted.Bsm
