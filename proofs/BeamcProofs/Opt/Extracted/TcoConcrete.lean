import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Opt.Extracted.CoreToFullSsaReplacement
/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 1b (`TcoConcrete.lean`):
  - `TcoProgramWf`: purely static program well-formedness on `p`, `fi`, `external`.
  - `TcoConcreteEdit.trampoline_rewritten`, `TcoConcreteEdit.makeFun_eq`,
    `TcoConcreteEdit.replaceInfo`: `CoreToFullSsa.ProgramReplaceInfo`.
  - `tco_stageBoundary`: zero-callback `StageBoundary source target`.
-/
import BeamcProofs.Opt.Extracted.TcoPrepend
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted (TailRewrite)

/-! ### 1. Purely static program well-formedness for `opt.tco.tco` -/

/-- Extract `(callee_id, capture_count)` from a `MakeFun` instruction. -/
def instrMakeFun : ssa.SsaInstr → Option (Nat × Nat)
  | .MakeFun _ id free => some (id.val, free.val.length)
  | _ => none

/-- Extract `(callee_id, capture_count)` pairs from `MakeFun` instructions in a block. -/
def blockMakeFuns (b : ssa.SsaBlock) : List (Nat × Nat) :=
  b.instrs.val.filterMap instrMakeFun

/-- All operand `ValId`s read by an `SsaInstr` in `CoreToFullSsa.instr`. -/
def tcoInstrOperands : ssa.SsaInstr → List ssa.ValId
  | .BoxI64 _ src | .UnboxI64 _ src _ | .TupleGet _ src _ | .ConsHead _ src | .ConsTail _ src => [src]
  | .Add _ l r _ | .Sub _ l r _ | .Mul _ l r _ | .IntDiv _ l r _ | .IntRem _ l r _
  | .CmpEq _ l r | .CmpLt _ l r | .Send _ l r _ => [l, r]
  | .Prim _ _ args _ | .CallDirect _ _ args _ | .CallBif _ _ _ args _ | .MakeFun _ _ args
  | .MakeTuple _ args _ => args.val
  | .CallFun _ fn args _ => fn :: args.val
  | .CallApply _ m f args _ => m :: f :: args.val
  | _ => []

/-- All operand `ValId`s read by an `SsaTerm` in `CoreToFullSsa.term`. -/
def tcoTermOperands : ssa.SsaTerm → List ssa.ValId
  | .Return vals | .Jump _ vals | .TailCallDirect _ vals | .TailCallBif _ _ vals => vals.val
  | .Branch c _ ys _ ns => c :: ys.val ++ ns.val
  | .TailCallFun fn vals => fn :: vals.val
  | .TailCallApply m f vals => m :: f :: vals.val
  | _ => []

/-- All destination `ValId`s defined by an `SsaInstr` in `CoreToFullSsa.instr`. -/
def tcoInstrDests : ssa.SsaInstr → List ssa.ValId
  | .ConstSmall d _ | .ConstAtom d _ | .ConstNil d | .ConstFloatBits d _ | .ConstLiteral d _
  | .BoxI64 d _ | .UnboxI64 d _ _ | .Add d _ _ _ | .Sub d _ _ _ | .Mul d _ _ _
  | .IntDiv d _ _ _ | .IntRem d _ _ _ | .CmpEq d _ _ | .CmpLt d _ _
  | .MakeTuple d _ _ | .TupleGet d _ _ | .MakeCons d _ _ | .ConsHead d _ | .ConsTail d _
  | .CallBif d _ _ _ _ | .CallApply d _ _ _ _ | .Send d _ _ _
  | .MakeFun d _ _ | .CallFun d _ _ _ => [d]
  | .RecvPeek d h => [d, h]
  | .CallDirect ds _ _ _ | .Prim ds _ _ _ => ds.val
  | _ => []

/-- Purely static well-formedness of `(p, fi, external)` for zero-callback `opt.tco.tco`. -/
structure TcoProgramWf (p : ssa.SsaProgram) (fi : Usize) (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction),
    p.functions.val[i]? = some f → f.id.val = i
  entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
    f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ n a pc, external f.mod_atom.val n a = .function pc → False
  blocksBound : ∀ f, p.functions.val[fi.val]? = some f →
    f.blocks.val.length ≤ U32.max
  valTypesBound : ∀ f eb, p.functions.val[fi.val]? = some f →
    f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max
  entryParamsNodup : ∀ f eb, p.functions.val[fi.val]? = some f →
    f.blocks.val[0]? = some eb → eb.params.val.Nodup
  defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ b ∈ f.blocks.val,
      (∀ v ∈ b.params.val, v.val < f.val_types.val.length) ∧
      (∀ ins ∈ b.instrs.val, ∀ v ∈ tcoInstrDests ins, v.val < f.val_types.val.length)
  usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ b ∈ f.blocks.val,
      (∀ ins ∈ b.instrs.val, ∀ u ∈ tcoInstrOperands ins, u.val < f.val_types.val.length) ∧
      (∀ u ∈ tcoTermOperands b.term, u.val < f.val_types.val.length)
  convBoxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed

/-! ### 2. `MakeFun` preservation, `ProgramReplaceInfo`, and `StageBoundary` -/

private theorem instr_remap_blocks_makeFun {oi ri : ssa.SsaInstr} {map : Slice U32}
    (h : opt.ir.instr_remap_blocks oi map = ok ri) :
    instrMakeFun ri = instrMakeFun oi := by
  unfold opt.ir.instr_remap_blocks at h
  rw [bind_eq_ok] at h; obtain ⟨o, ho, h⟩ := h
  clear ho
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some b =>
    simp only [lift, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨nb, _, hset⟩ := h
    cases oi <;> simp [opt.ir.set_side_exit, core.option.Option.is_some] at hset
    all_goals first
      | (cases hset; rfl)
      | (rename_i e; cases e <;> simp at hset <;> cases hset <;> rfl)

private theorem list_filterMap_eq_of_pointwise {α β : Type} (f g : α → Option β)
    (xs ys : List α) (hlen : xs.length = ys.length)
    (hpt : ∀ k, k < xs.length → ∃ x y, xs[k]? = some x ∧ ys[k]? = some y ∧ f x = g y) :
    xs.filterMap f = ys.filterMap g := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨x', y', hx, hy, hfg⟩ := hpt 0 (by simp)
      cases Option.some.inj hx; cases Option.some.inj hy
      have htail := ih ys (by simpa using hlen) (fun k hk => by
        obtain ⟨a, b, ha, hb, heq⟩ := hpt (k + 1) (by simpa using Nat.succ_lt_succ hk)
        exact ⟨a, b, by simpa using ha, by simpa using hb, heq⟩)
      simp only [List.filterMap_cons, hfg, htail]

theorem TcoConcreteEdit.trampoline_rewritten {p q : ssa.SsaProgram} {fi : Usize}
    (edit : TcoConcreteEdit p q fi) :
    edit.rewritten.blocks.val[0]? =
      some ⟨0#u32, edit.params, alloc.vec.Vec.new _, .Jump edit.header edit.params⟩ := by
  obtain ⟨_, rew0, hrew0, htr⟩ := edit.blockRewrite 0 _ edit.trampolineRel
  unfold TailRewrite at htr
  obtain ⟨_, rfl⟩ := htr
  exact hrew0

theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem TcoConcreteEdit.makeFun_lookup_eq {p q : ssa.SsaProgram} {fi : Usize} {external : Exports}
    {source : Program} (edit : TcoConcreteEdit p q fi)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source) (idx : Nat) :
    (edit.rewritten.blocks.val.flatMap blockMakeFuns).lookup idx =
    (edit.original.blocks.val.flatMap blockMakeFuns).lookup idx := by
  have hblkMF : ∀ b origBlk, edit.original.blocks.val[b]? = some origBlk →
      ∃ rewBlk, edit.rewritten.blocks.val[if b = 0 then edit.original.blocks.val.length else b]? = some rewBlk ∧
        blockMakeFuns rewBlk = blockMakeFuns origBlk := by
    intro b origBlk hbAt
    obtain ⟨relBlk, hrelAt, _, hrelILen, hrelIAt, _⟩ := edit.blockRel b origBlk hbAt
    obtain ⟨_, rewBlk, hrewAt, htr⟩ := edit.blockRewrite _ relBlk hrelAt
    have hrelMF : blockMakeFuns relBlk = blockMakeFuns origBlk := by
      unfold blockMakeFuns
      exact (list_filterMap_eq_of_pointwise _ _ origBlk.instrs.val relBlk.instrs.val hrelILen.symm
        (fun k hk => by
          obtain ⟨oi, ri, hoi, hri, hrm⟩ := hrelIAt k hk
          exact ⟨oi, ri, hoi, hri, (instr_remap_blocks_makeFun hrm).symm⟩)).symm
    have hrewMF : blockMakeFuns rewBlk = blockMakeFuns relBlk := by
      unfold TailRewrite at htr
      unfold blockMakeFuns
      split at htr
      · split at htr
        · rw [htr.2.2.2.2]; split <;> simp [instrMakeFun]
        · rw [htr.2]
      · rw [htr.2]
    exact ⟨rewBlk, hrewAt, hrewMF.trans hrelMF⟩
  cases horig : edit.original.blocks.val with
  | nil =>
    have := edit.origEntryAt; rw [horig] at this; cases this
  | cons b0 rest =>
    have hlenOrig : edit.original.blocks.val.length = rest.length + 1 := by simp [horig]
    have hlenRew : edit.rewritten.blocks.val.length = rest.length + 2 := by
      rw [edit.rewrittenLen, edit.relocatedLen, hlenOrig]
    have htramp := edit.trampoline_rewritten
    obtain ⟨rew0, hrew0At, hrew0MF⟩ := hblkMF 0 b0 (by simp [horig])
    simp only [↓reduceIte, hlenOrig] at hrew0At
    have hrewDecomp : edit.rewritten.blocks.val =
        ⟨0#u32, edit.params, alloc.vec.Vec.new _, .Jump edit.header edit.params⟩ ::
        ((edit.rewritten.blocks.val.drop 1).take rest.length ++ [rew0]) := by
      apply List.ext_getElem?
      intro i
      cases i with
      | zero => simpa using htramp
      | succ k =>
        simp only [List.getElem?_cons_succ]
        by_cases hk : k < rest.length
        · rw [List.getElem?_append_left (by simp [hlenRew]; omega),
            List.getElem?_take_of_lt hk, List.getElem?_drop]; congr 1; omega
        · by_cases hke : k = rest.length
          · subst hke
            rw [List.getElem?_append_right (by simp [hlenRew])]
            have hidx : rest.length - ((edit.rewritten.blocks.val.drop 1).take rest.length).length = 0 := by
              simp [hlenRew]
            rw [hidx]; simpa using hrew0At
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hlenRew]; omega)]
    have hmidMF : ((edit.rewritten.blocks.val.drop 1).take rest.length).flatMap blockMakeFuns =
        rest.flatMap blockMakeFuns := by
      have hmapEq : ((edit.rewritten.blocks.val.drop 1).take rest.length).map blockMakeFuns =
          rest.map blockMakeFuns := by
        apply List.ext_getElem?
        intro k
        simp only [List.getElem?_map]
        by_cases hk : k < rest.length
        · have hbAt : edit.original.blocks.val[k + 1]? = rest[k]? := by simp [horig]
          let rb := rest[k]'hk
          have hrb : rest[k]? = some rb := List.getElem?_eq_getElem hk
          obtain ⟨rewB, hrewBAt, hrewBMF⟩ := hblkMF (k + 1) rb (hbAt.trans hrb)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hrewBAt
          have hmidAt : ((edit.rewritten.blocks.val.drop 1).take rest.length)[k]? = some rewB := by
            rw [List.getElem?_take_of_lt hk, List.getElem?_drop, show 1 + k = k + 1 by omega]
            exact hrewBAt
          rw [hmidAt, hrb]; simp [hrewBMF]
        · rw [List.getElem?_eq_none (by simp [hlenRew]; omega), List.getElem?_eq_none (by omega)]
      simp only [List.flatMap, hmapEq]
    have htrampMF : blockMakeFuns ⟨0#u32, edit.params, alloc.vec.Vec.new _, .Jump edit.header edit.params⟩ = [] := by
      simp [blockMakeFuns, alloc.vec.Vec.new]
    rw [hrewDecomp]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, htrampMF,
      List.nil_append, List.append_nil]
    rw [hmidMF, hrew0MF, List.lookup_append, List.lookup_append]
    cases h1 : (rest.flatMap blockMakeFuns).lookup idx with
    | none =>
      cases (blockMakeFuns b0).lookup idx <;> rfl
    | some n1 =>
      cases h2 : (blockMakeFuns b0).lookup idx with
      | none => simp [Option.or]
      | some n2 =>
        simp only [Option.or, Option.some.injEq]
        have hmem1 := mem_of_lookup_eq_some h1
        have hmem2 := mem_of_lookup_eq_some h2
        rw [List.mem_flatMap] at hmem1
        obtain ⟨b1, hb1Rest, hmf1⟩ := hmem1
        unfold blockMakeFuns at hmf1 hmem2
        rw [List.mem_filterMap] at hmf1 hmem2
        obtain ⟨ins1, hins1, hfn1⟩ := hmf1
        obtain ⟨ins2, hins2, hfn2⟩ := hmem2
        cases ins1 <;> simp [instrMakeFun] at hfn1
        rename_i d1 id1 free1
        cases ins2 <;> simp [instrMakeFun] at hfn2
        rename_i d2 id2 free2
        rcases hfn1 with ⟨hid1, hlen1⟩
        rcases hfn2 with ⟨hid2, hlen2⟩
        have hidEq : id1 = id2 := UScalar.eq_of_val_eq (hid1.trans hid2.symm)
        subst hidEq
        have hcons := CoreToFullSsa.program_makeFun_consistent hsrc
          (List.mem_of_getElem? edit.sourceFn) (by rw [horig]; exact List.mem_cons_of_mem _ hb1Rest) hins1
          (List.mem_of_getElem? edit.sourceFn) (by rw [horig]; exact List.mem_cons_self ..) hins2
        omega

theorem TcoConcreteEdit.replaceInfo {p q : ssa.SsaProgram} {fi : Usize}
    {external : Exports} {source target : Program}
    (edit : TcoConcreteEdit p q fi) (hpwf : TcoProgramWf p fi external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) :
    Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi edit.original edit.rewritten external source target) :=
  CoreToFullSsa.program_replaceFunction_info edit.sourceFn edit.qEq
    edit.metaId edit.metaMod edit.metaConv edit.metaParamTypes
    (CoreToFullSsa.captureCounts_set_lookup_eq edit.sourceFn edit.qEq (edit.makeFun_lookup_eq hsrc))
    hpwf.idMatchesIndex hsrc htgt

/-- **Zero-Callback `StageBoundary` for `opt.tco.tco`**. -/
theorem tco_stageBoundary {p q : ssa.SsaProgram} {fi : Usize}
    {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : TcoProgramWf p fi external) :
    StageBoundary source target := by
  rcases tco_concrete_output hpwf.blocksBound hpwf.valTypesBound run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · cases Option.some.inj (hsrc.symm.trans htgt)
    exact StageBoundary.refl source
  · obtain ⟨info⟩ := edit.replaceInfo hpwf hsrc htgt
    have hatomsEq : target.atomTable = source.atomTable := by
      have h1 := (CoreToFullSsa.program_tables hsrc).1
      have h2 := (CoreToFullSsa.program_tables htgt).1
      have h3 : q.atom_table = p.atom_table := by rw [edit.qEq]
      rw [h1, h2, h3]
    refine ⟨?_, ?_, hatomsEq⟩
    · intro call
      unfold ExportedCall.entry
      cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        obtain ⟨hS, hT⟩ := info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
        rw [hS, hT]
      | some id =>
        obtain ⟨_, _, hfnS, hfnT⟩ := info.exportsInternal call.modAtom call.funAtom call.args.length id heid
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
          obtain ⟨feT, hft', _, _⟩ := info.funsRelS m idx feS hfs; rw [hft] at hft'; cases hft'
      | some feT =>
        obtain ⟨feS, hfs, hsig, _⟩ := info.funsRelT m idx feT hft
        simp [hfs, hsig]

end BeamcProofs.Opt.Extracted.TcoConcrete
