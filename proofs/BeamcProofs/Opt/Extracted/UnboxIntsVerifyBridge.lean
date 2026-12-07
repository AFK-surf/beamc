/-
  Front A-24: Verifier & Facts-Checker Bridge for `opt.unbox.unbox_ints` and `opt.unbox.unbox`:
  1. `IntBoxReuseDom.ofVerifyCode`: constructs `IntBoxReuseDom f` directly from
     `ssa.verify.verify_code f = ok 0#u8` (plus U32 instruction-count bound and `defsUnique`),
     reusing the `VerifyDom` + `VerifyBuildSegments` proof structure of `UnboxFloatsVerifyBridge`.
  2. `IntFactsInductive.ofBlockOK` / `IntFactsInductive.ofCheckFunction` /
     `IntFactsInductive.ofFactsCheck`: zero-callback bridges from production `opt.facts.check`
     and `opt.facts.check_function` directly to `IntFactsInductive` (with `.BoxI64` range
     forwarding and `exec` + `refine_arm`/`edge_arg_fact` parameter narrowing).
  3. `intArithOperandRangeSound_of_runtime_stack`: connects `FactStackRuntime.runtime_stack_sound`
     (`FactRuntime.checked_runtime_history`) directly to `IntArithOperandRangeSound`, covering
     nontrivial `.Branch` interval narrowing (`opt.facts.refine_edge`), dead-edge pruning, narrow
     `.UnboxI64` forwarding, and all `.Term`/call/literal facts with zero `hbranchUnref` / `hi64*`
     residual premises.
  4. `ProductionOptStage.ofUnboxIntsVerified`, `ProductionOptStage.ofUnboxIntsCheckFn`, and
     composed `ProductionOptStage.ofUnboxVerified`.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsDriver
import BeamcProofs.Opt.Extracted.UnboxFloatsVerifyBridge
import BeamcProofs.Opt.Extracted.FactCheckSoundness
import BeamcProofs.Opt.Extracted.FactLiveSoundness
import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.FullPassSound.Fold.Executable
import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Ssa.VerifyBuildSegments

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Ssa (DomIntervalsClosed AllUsesOK DefTableSound SsaDefSite
  SegmentNumbered InDomInterval CheckedUse BuildSegmentsSpec
  blockBase segOffset segEdgeCount edgeOf termTargets
  segOffset_zero segOffset_succ segOffset_mono
  verify_code_dom_sound build_segments_sound verify_struct instr_edge_eq
  bind_eq_ok push_ok cast_usize)
open BeamcCore.Opt.FactsCheckProofs (BlockOK EdgesOK Exec getP valsOf)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun FactLive)

/-! ### 1. `IntBoxReuseDom.ofVerifyCode` -/

section VerifyDomBridge

private theorem edgeOf_of_instrFailBlockI {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : Bsm.InstrFailBlock ins fb) : edgeOf ins = some fb := by
  cases ins with
  | UnboxI64 _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Add _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Sub _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Mul _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntDiv _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntRem _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Prim _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | _ => simp [Bsm.InstrFailBlock] at h

private theorem termTargets_of_jumpOrBranch {tm : ssa.SsaTerm} {target : ssa.BlockId}
    {args : Specret.Values}
    (h : tm = .Jump target args ∨
      (∃ c t1 a1 t2 a2, tm = .Branch c t1 a1 t2 a2 ∧
        ((target = t1 ∧ args = a1) ∨ (target = t2 ∧ args = a2)))) :
    target ∈ termTargets tm := by
  rcases h with rfl | ⟨c, t1, a1, t2, a2, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp [termTargets]
  · simp [termTargets]
  · simp [termTargets]

private theorem termTargets_of_termJumpEdgeI {tm : ssa.SsaTerm} {dst : ssa.BlockId}
    {args : List ssa.ValId} (h : Bsm.TermJumpEdge tm dst args) : dst ∈ termTargets tm := by
  cases h with
  | jump => simp [termTargets]
  | branchYes => simp [termTargets]
  | branchNo => simp [termTargets]

private theorem extend_from_slice_valId_valI {v xs out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v xs.deref = ok out) :
    out.val = v.val ++ xs.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [bind_tc_eq] at h
    have hcl : List.clone ssa.ValId.Insts.CoreCloneClone.clone xs.deref.val = ok ⟨xs.deref.val, rfl⟩ := by
      have hgo : ∀ (l : List ssa.ValId),
          List.clone ssa.ValId.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          unfold List.clone at ih ⊢
          simp only [List.mapM_with_length, bind_tc_eq]
          have ha : ssa.ValId.Insts.CoreCloneClone.clone a = ok a := rfl
          rw [ih, bind_ok, ha, bind_ok]; rfl
      exact hgo _
    rw [hcl, bind_ok] at h
    have houtEq := Result.ok_injective h
    rw [← houtEq]
    simp [alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  · simp at h

private theorem term_uses_mem_of_jumpOrBranch {tm : ssa.SsaTerm} {target : ssa.BlockId}
    {args : Specret.Values} {us : alloc.vec.Vec ssa.ValId}
    (h : tm = .Jump target args ∨
      (∃ c t1 a1 t2 a2, tm = .Branch c t1 a1 t2 a2 ∧
        ((target = t1 ∧ args = a1) ∨ (target = t2 ∧ args = a2))))
    (hus : ssa.verify.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok us) :
    ∀ u ∈ args.val, u ∈ us.val := by
  rcases h with rfl | ⟨c, t1, a1, t2, a2, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · unfold ssa.verify.term_uses at hus
    have hval := extend_from_slice_valId_valI hus
    intro u hu; rw [hval]; simp [alloc.vec.Vec.new, hu]
  · unfold ssa.verify.term_uses at hus
    obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
    obtain ⟨v2, hv2, hus⟩ := (bind_eq_ok _ _ _).mp hus
    have h1 := push_ok _ _ _ hv1
    have h2 := extend_from_slice_valId_valI hv2
    have h3 := extend_from_slice_valId_valI hus
    intro u hu; rw [h3, h2, h1]; simp [hu]
  · unfold ssa.verify.term_uses at hus
    obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
    obtain ⟨v2, hv2, hus⟩ := (bind_eq_ok _ _ _).mp hus
    have h1 := push_ok _ _ _ hv1
    have h2 := extend_from_slice_valId_valI hv2
    have h3 := extend_from_slice_valId_valI hus
    intro u hu; rw [h3, h2, h1]; simp [hu]

private theorem instr_uses_boxI64_val {dst raw : ssa.ValId} {us : alloc.vec.Vec ssa.ValId}
    (hus : ssa.verify.instr_uses (.BoxI64 dst raw) (alloc.vec.Vec.new ssa.ValId) = ok us) :
    raw ∈ us.val := by
  unfold ssa.verify.instr_uses at hus
  rw [push_ok _ _ _ hus]; simp [alloc.vec.Vec.new]

private theorem instr_uses_arithRow_val {op : U8} {d l r : ssa.ValId} {us : alloc.vec.Vec ssa.ValId}
    (hus : ssa.verify.instr_uses (arithmeticRow op d l r) (alloc.vec.Vec.new ssa.ValId) = ok us) :
    l ∈ us.val ∧ r ∈ us.val := by
  unfold arithmeticRow at hus
  split at hus
  · unfold ssa.verify.instr_uses at hus
    obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
    rw [push_ok _ _ _ hus, push_ok _ _ _ hv1]; simp [alloc.vec.Vec.new]
  · split at hus
    · unfold ssa.verify.instr_uses at hus
      obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
      rw [push_ok _ _ _ hus, push_ok _ _ _ hv1]; simp [alloc.vec.Vec.new]
    · unfold ssa.verify.instr_uses at hus
      obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
      rw [push_ok _ _ _ hus, push_ok _ _ _ hv1]; simp [alloc.vec.Vec.new]

private theorem instr_defs_subset_verifierDestinationsI {ins : ssa.SsaInstr}
    {vals : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals) :
    ∀ v ∈ vals.val, v ∈ verifierDestinations ins := by
  intro v hv
  have hmem := Bsm.instr_defs_subset_allInstrDests h v hv
  cases ins <;> simp [Bsm.allInstrDests, CoreToFullSsa.instrDests, verifierDestinations] at hmem ⊢ <;> exact hmem

private theorem defsUnique_param_uniqueI {f : ssa.SsaFunction}
    (hnd : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {b1 b2 : Nat} {blk1 blk2 : ssa.SsaBlock} {v : ssa.ValId}
    (hb1 : f.blocks.val[b1]? = some blk1) (hb2 : f.blocks.val[b2]? = some blk2)
    (hp1 : v ∈ blk1.params.val) :
    (v ∈ blk2.params.val → b1 = b2) ∧
    (∀ ins ∈ blk2.instrs.val, v ∉ verifierDestinations ins) := by
  have hdisj : ∀ {α : Type} {l : List (List α)} {i j : Nat} {a b : List α},
      l.flatten.Nodup → l[i]? = some a → l[j]? = some b → i ≠ j → ∀ x ∈ a, x ∉ b := by
    intro α l; induction l with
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
  have hsub : ∀ {α : Type} {l : List (List α)} {x : List α},
      l.flatten.Nodup → x ∈ l → x.Nodup := by
    intro α l x hn hx; induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatten_cons, List.nodup_append] at hn
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hn.1
      · exact ih hn.2.1 hmem
  constructor
  · intro hp2
    by_contra hne
    have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
      rw [List.getElem?_map, hb1]; rfl
    have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
      rw [List.getElem?_map, hb2]; rfl
    exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hne v
      (by simp [verifierBlockDefinitions, hp1]) (by simp [verifierBlockDefinitions, hp2])
  · intro ins hins hvD
    by_cases hbeq : b1 = b2
    · subst hbeq
      cases Option.some.inj (hb1.symm.trans hb2)
      have hblkNd := hsub (by simpa [List.flatMap] using hnd)
        (List.mem_map.mpr ⟨blk1, List.mem_of_getElem? hb1, rfl⟩)
      simp only [verifierBlockDefinitions, List.nodup_append] at hblkNd
      exact hblkNd.2.2 v hp1 v (List.mem_flatMap.mpr ⟨ins, hins, hvD⟩) rfl
    · have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
        rw [List.getElem?_map, hb1]; rfl
      have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
        rw [List.getElem?_map, hb2]; rfl
      exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hbeq v
        (by simp [verifierBlockDefinitions, hp1])
        (by simp only [verifierBlockDefinitions, List.mem_append]
            exact Or.inr (List.mem_flatMap.mpr ⟨ins, hins, hvD⟩))

private theorem defsUnique_instr_uniqueI {f : ssa.SsaFunction}
    (hnd : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {b1 p1 b2 p2 : Nat} {blk1 blk2 : ssa.SsaBlock} {ins1 ins2 : ssa.SsaInstr} {v : ssa.ValId}
    (hb1 : f.blocks.val[b1]? = some blk1) (hp1 : blk1.instrs.val[p1]? = some ins1)
    (hb2 : f.blocks.val[b2]? = some blk2) (hp2 : blk2.instrs.val[p2]? = some ins2)
    (hv1 : v ∈ verifierDestinations ins1) (hv2 : v ∈ verifierDestinations ins2) :
    b1 = b2 ∧ p1 = p2 := by
  have hdisj : ∀ {α : Type} {l : List (List α)} {i j : Nat} {a b : List α},
      l.flatten.Nodup → l[i]? = some a → l[j]? = some b → i ≠ j → ∀ x ∈ a, x ∉ b := by
    intro α l; induction l with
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
  have hsub : ∀ {α : Type} {l : List (List α)} {x : List α},
      l.flatten.Nodup → x ∈ l → x.Nodup := by
    intro α l x hn hx; induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatten_cons, List.nodup_append] at hn
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hn.1
      · exact ih hn.2.1 hmem
  have hbeq : b1 = b2 := by
    by_contra hne
    have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
      rw [List.getElem?_map, hb1]; rfl
    have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
      rw [List.getElem?_map, hb2]; rfl
    exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hne v
      (by simp only [verifierBlockDefinitions, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨ins1, List.mem_of_getElem? hp1, hv1⟩))
      (by simp only [verifierBlockDefinitions, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨ins2, List.mem_of_getElem? hp2, hv2⟩))
  subst hbeq
  cases Option.some.inj (hb1.symm.trans hb2)
  refine ⟨rfl, ?_⟩
  by_contra hpne
  have hblkNd := hsub (by simpa [List.flatMap] using hnd)
    (List.mem_map.mpr ⟨blk1, List.mem_of_getElem? hb1, rfl⟩)
  simp only [verifierBlockDefinitions, List.nodup_append] at hblkNd
  have hm1 : (blk1.instrs.val.map verifierDestinations)[p1]? = some (verifierDestinations ins1) := by
    rw [List.getElem?_map, hp1]; rfl
  have hm2 : (blk1.instrs.val.map verifierDestinations)[p2]? = some (verifierDestinations ins2) := by
    rw [List.getElem?_map, hp2]; rfl
  exact hdisj (by simpa [List.flatMap] using hblkNd.2.1) hm1 hm2 hpne v hv1 hv2

private theorem index_usize_valI {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold alloc.vec.Vec.index_usize at h
  cases hget : v.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h; rfl

private theorem u32_add_valI {a b c : Std.U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  by_cases hlt : a.val + b.val ≤ UScalar.max UScalarTy.U32
  · obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
    cases Result.ok_injective (h.symm.trans hout)
    exact hval
  · have hfail : a + b = fail .integerOverflow := by
      change UScalar.add a b = fail .integerOverflow
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      split
      · rename_i hok; exact absurd (by scalar_tac) hlt
      · rfl
    rw [hfail] at h; simp at h

private theorem i64_hcast_usize_valI (i : Std.Usize) (hi : i.val < 2 ^ 32) :
    (UScalar.hcast .I64 i : Std.I64).val = (i.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]; omega

private theorem usize_of_lt_blocksI {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) :
    ∃ bU : Std.Usize, bU.val = b := by
  have hmax : f.blocks.val.length ≤ Std.Usize.max := f.blocks.property
  exact ⟨UScalar.ofNatCore b (by scalar_tac), rfl⟩

private theorem usize_of_lt_instrsI {blk : ssa.SsaBlock} {i : Nat} (hi : i < blk.instrs.val.length) :
    ∃ iU : Std.Usize, iU.val = i := by
  have hmax : blk.instrs.val.length ≤ Std.Usize.max := blk.instrs.property
  exact ⟨UScalar.ofNatCore i (by scalar_tac), rfl⟩

private theorem blockBase_add_segOffset_lt_nextI {f : ssa.SsaFunction}
    {b1 b2 : Nat} {blk1 blk2 : ssa.SsaBlock} {k1 k2 : Nat}
    (hb1 : f.blocks.val[b1]? = some blk1) (hb2 : f.blocks.val[b2]? = some blk2)
    (hk1 : k1 ≤ blk1.instrs.val.length) (hk2 : k2 ≤ blk2.instrs.val.length)
    (heq : blockBase f b1 + segOffset blk1.instrs.val k1 =
      blockBase f b2 + segOffset blk2.instrs.val k2) :
    b1 = b2 := by
  have hltBlock : ∀ {b : Nat} {blk : ssa.SsaBlock} {k : Nat},
      f.blocks.val[b]? = some blk → k ≤ blk.instrs.val.length →
      blockBase f b + segOffset blk.instrs.val k < blockBase f (b + 1) := by
    intro b blk k hb hk
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
    have hsucc := BeamcProofs.Ssa.blockBase_succ hblt
    rw [hblkEq, BeamcProofs.Ssa.blockSegCount] at hsucc
    have hmono := segOffset_mono (instrs := blk.instrs.val) hk
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hltBlock hb1 hk1
    have h2 : blockBase f (b1 + 1) ≤ blockBase f b2 :=
      BeamcProofs.Ssa.blockBase_mono (Nat.succ_le_of_lt hlt)
    omega
  · have h1 := hltBlock hb2 hk2
    have h2 : blockBase f (b2 + 1) ≤ blockBase f b1 :=
      BeamcProofs.Ssa.blockBase_mono (Nat.succ_le_of_lt hgt)
    omega

/-- **Zero-interface Verifier Bridge for `IntBoxReuseDom` (`IntBoxReuseDom.ofVerifyCode`):**
Constructs `IntBoxReuseDom f` directly from `ssa.verify.verify_code f = ok 0#u8`, the single U32
instruction-index bound, and `defsUnique`, with ZERO manual dominance or availability proofs. -/
noncomputable def IntBoxReuseDom.ofVerifyCode {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hdefsUnique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) :
    IntBoxReuseDom f := by
  have hdomEx := verify_code_dom_sound f hverify
  let g := Classical.choose hdomEx
  have hdomEx1 := Classical.choose_spec hdomEx
  let defs := Classical.choose hdomEx1
  have hdomEx2 := Classical.choose_spec hdomEx1
  let d := Classical.choose hdomEx2
  have hdomEx3 := Classical.choose_spec hdomEx2
  let idom := Classical.choose hdomEx3
  have hdomEx4 := Classical.choose_spec hdomEx3
  let s := Classical.choose hdomEx4
  have hdomEx5 := Classical.choose_spec hdomEx4
  let limit := Classical.choose hdomEx5
  have hdom := Classical.choose_spec hdomEx5
  have hg : ssa.verify.build_segments f = ok g := hdom.1
  have hclosed : DomIntervalsClosed g d := hdom.2.2.2.2.2.2.1
  have hall : AllUsesOK f g d := hdom.2.2.2.2.2.2.2.1
  have hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g) :=
    hdom.2.2.2.2.2.2.2.2
  have hbs : BuildSegmentsSpec f g := build_segments_sound hinstrBound hg
  have hstruct := verify_struct f hverify
  have hblkInstrLt32 : ∀ {b : Nat} {blk : ssa.SsaBlock}, f.blocks.val[b]? = some blk →
      blk.instrs.val.length < 2 ^ 32 := by
    intro b blk hblk
    have hle : blk.instrs.val.length ≤ (f.blocks.val.map (fun bl => bl.instrs.val.length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨blk, List.mem_of_getElem? hblk, rfl⟩)
    omega
  have hboxSitePin : ∀ {v raw : ssa.ValId} {bv pv : Nat} {blkv : ssa.SsaBlock}
      {dn : Std.U32} {dp : Std.I64},
      f.blocks.val[bv]? = some blkv →
      blkv.instrs.val[pv]? = some (.BoxI64 v raw) →
      SsaDefSite f g v.val dn dp →
      dn.val = blockBase f bv + segOffset blkv.instrs.val pv ∧ dp.val = (pv : Int) := by
    intro v raw bv pv blkv dn dp hblkv hinsv hsite
    have hvDest : v ∈ verifierDestinations (.BoxI64 v raw) := by simp [verifierDestinations]
    cases hsite with
    | parameter b blk hblock _ hval _ =>
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      subst hvEq
      exact False.elim ((defsUnique_param_uniqueI hdefsUnique (index_usize_valI hblock) hblkv hvalMem).2
        _ (List.mem_of_getElem? hinsv) hvDest)
    | destination b i blk ins base segment values hblock hinstr hbase hseg hdefsI hval hpos =>
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      subst hvEq
      have hvDest2 := instr_defs_subset_verifierDestinationsI hdefsI val hvalMem
      have hbAt := index_usize_valI hblock
      have hiAt := index_usize_valI hinstr
      obtain ⟨hbeq, hpeq⟩ := defsUnique_instr_uniqueI hdefsUnique hbAt hiAt hblkv hinsv hvDest2 hvDest
      have hblt : b.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hbAt).1
      have hilt : i.val < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hiAt).1
      cases Option.some.inj ((hbeq ▸ hbAt).symm.trans hblkv)
      cases Option.some.inj ((hpeq ▸ hiAt).symm.trans hinsv)
      have hbaseVal : base.val = blockBase f b.val := by
        have h1 := index_usize_valI hbase
        have h2 := hbs.base_val b.val hblt
        have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hblt : b.val < g.base.val.length)
        rw [h1] at h3; cases Option.some.inj h3; exact h2
      have hsegVal : segment.val = segOffset blkv.instrs.val i.val := by
        have hblkEq : f.blocks.val[b.val]'hblt = blkv :=
          Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hbAt)
        simpa [hblkEq] using hbs.seg_of_val b i hblt (by simpa [hblkEq] using hilt) segment hseg
      rcases hpos with ⟨_, hadd, rfl⟩ | ⟨_, _, hedge, _, _, _⟩
      · have hdnVal := u32_add_valI hadd
        have hiLt32 : i.val < 2 ^ 32 := by have := hblkInstrLt32 hbAt; omega
        refine ⟨by rw [hdnVal, hbaseVal, hsegVal, hbeq, hpeq], ?_⟩
        rw [i64_hcast_usize_valI i hiLt32, hpeq]
      · rw [instr_edge_eq] at hedge
        simp [edgeOf] at hedge
  have hboxRawUse : ∀ {v raw : ssa.ValId} {bv pv : Nat} {blkv : ssa.SsaBlock},
      f.blocks.val[bv]? = some blkv →
      blkv.instrs.val[pv]? = some (.BoxI64 v raw) →
      ∃ (nodeV : Std.U32) (pvU : Std.Usize),
        nodeV.val = blockBase f bv + segOffset blkv.instrs.val pv ∧
        pvU.val = pv ∧
        CheckedUse d raw nodeV (UScalar.hcast .I64 pvU) := by
    intro v raw bv pv blkv hblkv hinsv
    have hbvLt : bv < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkv).1
    have hpvLt : pv < blkv.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsv).1
    obtain ⟨bvU, hbvU⟩ := usize_of_lt_blocksI hbvLt
    obtain ⟨pvU, hpvU⟩ := usize_of_lt_instrsI hpvLt
    have hblkEq : f.blocks.val[bvU.val]'(hbvU ▸ hbvLt) = blkv :=
      Option.some.inj ((List.getElem?_eq_getElem (hbvU ▸ hbvLt)).symm.trans (hbvU ▸ hblkv))
    have hinsEq : (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val[pvU.val]'(by rw [hblkEq, hpvU]; exact hpvLt) =
        .BoxI64 v raw := by
      have h1 := List.getElem?_eq_getElem (by rw [hblkEq, hpvU]; exact hpvLt : pvU.val < (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val.length)
      have h2 : (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val[pvU.val]? = some (.BoxI64 v raw) := by
        rw [hblkEq, hpvU]; exact hinsv
      exact Option.some.inj (h1.symm.trans h2)
    obtain ⟨uses, base, segment, node, hused, hbase, hseg, hnode, hchecks⟩ :=
      (hall bvU (hbvU ▸ hbvLt)).2 pvU (by rw [hblkEq, hpvU]; exact hpvLt)
    rw [hinsEq] at hused
    have hrawIn : raw ∈ uses.val := instr_uses_boxI64_val hused
    have hbaseVal : base.val = blockBase f bv := by
      have h1 := index_usize_valI hbase
      have h2 := hbs.base_val bv hbvLt
      have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbvLt : bv < g.base.val.length)
      rw [hbvU] at h1; rw [h1] at h3; cases Option.some.inj h3; exact h2
    have hsegVal : segment.val = segOffset blkv.instrs.val pv := by
      have h1 := hbs.seg_of_val bvU pvU (hbvU ▸ hbvLt) (by rw [hblkEq, hpvU]; exact hpvLt) segment hseg
      simpa [hblkEq, hpvU] using h1
    exact ⟨node, pvU, by rw [u32_add_valI hnode, hbaseVal, hsegVal], hpvU, hchecks raw hrawIn⟩
  have hdomStrictCycle : ∀ {a b : Nat}, a ≠ b → InDomInterval d a b → InDomInterval d b a → False := by
    intro a b hne hab hba
    rcases hab with rfl | ⟨_, _, _, _, _, _, hpre1, _⟩
    · exact hne rfl
    · rcases hba with rfl | ⟨_, _, _, _, _, _, hpre2, _⟩
      · exact hne rfl
      · omega
  let availP : Nat → Nat → ssa.ValId → Prop := fun b pos v =>
    ∃ blk, f.blocks.val[b]? = some blk ∧ pos ≤ blk.instrs.val.length ∧
      ∃ (hv : v.val < d.def_node.val.length),
        let dn := d.def_node.val[v.val]
        dn ≠ ssa.verify.NONE ∧
        ((dn.val = blockBase f b + segOffset blk.instrs.val pos ∧
            ∃ hp : v.val < d.def_pos.val.length, d.def_pos.val[v.val].val < (pos : Int)) ∨
         (dn.val ≠ blockBase f b + segOffset blk.instrs.val pos ∧
            InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val pos)))
  have hstepKill : ∀ (b pos : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr) (v raw : ssa.ValId),
      f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
      (∃ blk', f.blocks.val[b]? = some blk' ∧ pos ≤ blk'.instrs.val.length ∧
        SegmentNumbered d (blockBase f b + segOffset blk'.instrs.val pos)) →
      IsIntBoxDef f v raw → ins ≠ .BoxI64 v raw → availP b (pos + 1) v →
      availP b pos v ∧ raw ∉ verifierDestinations ins := by
    intro b pos blk ins v raw hblk hins ⟨blkR, hblkR, _, hnumCur⟩
      ⟨bv, pv, blkv, hblkv, hinsv⟩ hneBox ⟨blkA, hblkA, hpos1Le, hvLt, hmarked, hcaseA⟩
    cases Option.some.inj (hblkR.symm.trans hblk)
    cases Option.some.inj (hblkA.symm.trans hblk)
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
    have hinsEq : blk.instrs.val[pos]'hplt = ins :=
      Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
    have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
    have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
    obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hsiteV
    have hvIn : v ∉ verifierDestinations ins := by
      intro hvD
      obtain ⟨hbEq, hpEq⟩ := defsUnique_instr_uniqueI hdefsUnique hblk hins hblkv hinsv hvD
        (by simp [verifierDestinations])
      subst hbEq; subst hpEq
      cases Option.some.inj (hblk.symm.trans hblkv)
      exact hneBox (Option.some.inj (hins.symm.trans hinsv))
    have havPrev : availP b pos v := by
      refine ⟨blk, hblk, Nat.le_of_lt hplt, hvLt, hmarked, ?_⟩
      rw [segOffset_succ hplt, hinsEq] at hcaseA
      unfold segEdgeCount at hcaseA
      cases hedge : (edgeOf ins).isSome with
      | false =>
        simp only [hedge, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcaseA
        rcases hcaseA with ⟨hdnEq, hp', hltPos1⟩ | hcross
        · left
          refine ⟨hdnEq, hp', ?_⟩
          have hnePos : pv ≠ pos := by
            intro hpEq; subst hpEq
            have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt)
              (hdnV.symm.trans hdnEq)
            subst hbEq
            cases Option.some.inj (hblkv.symm.trans hblk)
            cases Option.some.inj (hinsv.symm.trans hins)
            exact hvIn (by simp [verifierDestinations])
          omega
        · exact Or.inr hcross
      | true =>
        simp only [hedge, ↓reduceIte] at hcaseA
        have hdnNeNext : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f b + (segOffset blk.instrs.val pos + 1) := by
          intro hEq
          have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) hpos1Le
            (by rw [segOffset_succ hplt, hinsEq]; unfold segEdgeCount; rw [hedge]; simp; exact hdnV.symm.trans hEq)
          subst hbEq
          cases Option.some.inj (hblkv.symm.trans hblk)
          have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos + 1 := by omega
          rcases hcaseA with ⟨_, _, hltPos1⟩ | ⟨hne, _⟩
          · have hpvLe : pv ≤ pos := by omega
            have hmono := segOffset_mono (instrs := blk.instrs.val) hpvLe
            omega
          · exact hne hEq
        have hinNext : InDomInterval d (d.def_node.val[v.val]'hvLt).val
            (blockBase f b + (segOffset blk.instrs.val pos + 1)) := by
          rcases hcaseA with ⟨hEq, _⟩ | ⟨_, hin⟩
          · exact False.elim (hdnNeNext hEq)
          · exact hin
        have hltOff : segOffset blk.instrs.val pos < segOffset blk.instrs.val blk.instrs.val.length := by
          have h1 := segOffset_succ hplt
          have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ blk.instrs.val.length)
          rw [hinsEq] at h1; simp only [segEdgeCount, hedge, ↓reduceIte] at h1; omega
        have hse := hbs.intra_edge b hblt (segOffset blk.instrs.val pos) (by simpa [hblkEq] using hltOff)
        have hinCur : InDomInterval d (d.def_node.val[v.val]'hvLt).val
            (blockBase f b + segOffset blk.instrs.val pos) :=
          hclosed.predecessor (by simpa [Nat.add_assoc] using hse) hnumCur hdnNeNext hinNext
        by_cases hcurEq : (d.def_node.val[v.val]'hvLt).val = blockBase f b + segOffset blk.instrs.val pos
        · left
          refine ⟨hcurEq, hpLt, ?_⟩
          have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt)
            (hdnV.symm.trans hcurEq)
          subst hbEq
          cases Option.some.inj (hblkv.symm.trans hblk)
          have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos := by omega
          have hpvLtPos : pv < pos := by
            by_contra hge
            have hposLe : pos ≤ pv := Nat.le_of_not_lt hge
            rcases Nat.eq_or_lt_of_le hposLe with rfl | hgt
            · cases Option.some.inj (hinsv.symm.trans hins)
              exact hvIn (by simp [verifierDestinations])
            · have h1 := segOffset_succ hplt
              have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ pv)
              rw [hinsEq] at h1; unfold segEdgeCount at h1; rw [hedge] at h1; simp at h1; omega
          omega
        · exact Or.inr ⟨hcurEq, hinCur⟩
    refine ⟨havPrev, ?_⟩
    intro hrawIn
    obtain ⟨nodeV, pvU, hnodeV, hpvU, hrawLt, hrawMarked, hrawCase⟩ := hboxRawUse hblkv hinsv
    have hrawPLt : raw.val < d.def_pos.val.length := hdefs.1 ▸ hrawLt
    have hsiteRaw := hdefs.2 raw.val _ _ (List.getElem?_eq_getElem hrawLt) (List.getElem?_eq_getElem hrawPLt) hrawMarked
    have hnodeEq : nodeV.val = (d.def_node.val[v.val]'hvLt).val := hnodeV.trans hdnV.symm
    cases hsiteRaw with
    | parameter bR blkR hblkR _ hvalR _ =>
      obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
      have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
      subst valR
      exact (defsUnique_param_uniqueI hdefsUnique (index_usize_valI hblkR) hblk hvalRMem).2
        ins (List.mem_of_getElem? hins) hrawIn
    | destination bR iR blkR insR baseR segR valuesR hblkR hinstrR hbaseR hsegR hdefsR hvalR hposR =>
      obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
      have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
      subst valR
      have hbRAt := index_usize_valI hblkR
      have hiRAt := index_usize_valI hinstrR
      obtain ⟨hbREq, hiREq⟩ := defsUnique_instr_uniqueI hdefsUnique hbRAt hiRAt hblk hins
        (instr_defs_subset_verifierDestinationsI hdefsR raw hvalRMem) hrawIn
      have hbRLt : bR.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hbRAt).1
      have hiRLt : iR.val < blkR.instrs.val.length := (List.getElem?_eq_some_iff.mp hiRAt).1
      cases Option.some.inj ((hbREq ▸ hbRAt).symm.trans hblk)
      cases Option.some.inj ((hiREq ▸ hiRAt).symm.trans hins)
      have hbaseRVal : baseR.val = blockBase f b := by
        have h1 := index_usize_valI hbaseR
        have h2 := hbs.base_val bR.val hbRLt
        have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbRLt : bR.val < g.base.val.length)
        rw [h1] at h3; cases Option.some.inj h3; rw [h2, hbREq]
      have hsegRVal : segR.val = segOffset blk.instrs.val pos := by
        have hblkREq : f.blocks.val[bR.val]'hbRLt = blk :=
          Option.some.inj ((List.getElem?_eq_getElem hbRLt).symm.trans hbRAt)
        have h1 := hbs.seg_of_val bR iR hbRLt (by simpa [hblkREq] using hiRLt) segR hsegR
        simpa [hblkREq, hiREq] using h1
      rcases hposR with ⟨_, haddR, hdpEq⟩ | ⟨tgtR, curR, heSome, haddR, haddR1, _⟩
      · have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val = blockBase f b + segOffset blk.instrs.val pos := by
          rw [u32_add_valI haddR, hbaseRVal, hsegRVal]
        have hdpRaw : (d.def_pos.val[raw.val]'hrawPLt).val = (pos : Int) := by
          have hlt32 : iR.val < 2 ^ 32 := by have := hblkInstrLt32 hblk; omega
          rw [hdpEq, i64_hcast_usize_valI iR hlt32, hiREq]
        obtain ⟨blkP, hblkP, _, hvLtP, _, hcaseP⟩ := havPrev
        cases Option.some.inj (hblkP.symm.trans hblk)
        rcases hcaseP with ⟨hEqP, _, hltP⟩ | ⟨hNeP, hInP⟩
        · rcases hrawCase with ⟨hEqR, _, hltR⟩ | ⟨hNeR, _⟩
          · have hpvLt32 : pv < 2 ^ 32 := by
              have := hblkInstrLt32 hblkv; have := (List.getElem?_eq_some_iff.mp hinsv).1; omega
            rw [i64_hcast_usize_valI pvU (hpvU ▸ hpvLt32), hpvU, hdpRaw] at hltR
            omega
          · exact hNeR (UScalar.eq_of_val_eq (hdnRaw.trans (hEqP.symm.trans hnodeEq.symm)))
        · rcases hrawCase with ⟨hEqR, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
          · exact hNeP (hnodeEq.symm.trans ((congrArg UScalar.val hEqR).symm.trans hdnRaw))
          · exact hdomStrictCycle hNeP hInP
              (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
                by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
                by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
                by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
      · have hedgeT : (edgeOf ins).isSome = true := by
          rw [instr_edge_eq] at heSome
          have hEq := Result.ok_injective heSome
          rw [hEq]; rfl
        have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val =
            blockBase f b + segOffset blk.instrs.val (pos + 1) := by
          rw [u32_add_valI haddR1, u32_add_valI haddR, hbaseRVal, hsegRVal, segOffset_succ hplt, hinsEq]
          unfold segEdgeCount; rw [hedgeT]; simp [Nat.add_assoc]
        have hdnVNeNext : (d.def_node.val[v.val]'hvLt).val ≠
            blockBase f b + segOffset blk.instrs.val (pos + 1) := by
          intro hEq
          have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) hpos1Le (hdnV.symm.trans hEq)
          subst hbEq
          cases Option.some.inj (hblkv.symm.trans hblk)
          rcases hcaseA with ⟨_, _, hltPos1⟩ | ⟨hne, _⟩
          · have h1 := segOffset_succ hplt
            have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pv ≤ pos)
            rw [hinsEq] at h1; unfold segEdgeCount at h1; rw [hedgeT] at h1; simp at h1; omega
          · exact hne hEq
        have hInNext : InDomInterval d (d.def_node.val[v.val]'hvLt).val
            (blockBase f b + segOffset blk.instrs.val (pos + 1)) := by
          rcases hcaseA with ⟨hEq, _⟩ | ⟨_, hin⟩
          · exact False.elim (hdnVNeNext hEq)
          · exact hin
        rcases hrawCase with ⟨hEqR, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
        · exact hdnVNeNext (hnodeEq.symm.trans ((congrArg UScalar.val hEqR).symm.trans hdnRaw))
        · exact hdomStrictCycle hdnVNeNext hInNext
            (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
              by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
              by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
              by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
  refine {
    reach := fun b pos =>
      ∃ blk, f.blocks.val[b]? = some blk ∧ pos ≤ blk.instrs.val.length ∧
        SegmentNumbered d (blockBase f b + segOffset blk.instrs.val pos)
    avail := availP
    reach_entry := by
      have h0Lt : 0 < f.blocks.val.length := hstruct.1.1
      refine ⟨f.blocks.val[0]'h0Lt, List.getElem?_eq_getElem h0Lt, Nat.zero_le _, ?_⟩
      simpa [BeamcProofs.Ssa.blockBase_zero, segOffset_zero] using hclosed.entry_numbered
    reach_step_instr := by
      intro b pos blk ins hblk hins ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      refine ⟨blk, hblk, Nat.succ_le_of_lt hplt, ?_⟩
      rw [segOffset_succ hplt]
      unfold segEdgeCount
      cases hedge : (edgeOf (blk.instrs.val[pos]'hplt)).isSome with
      | false => simpa using hnum
      | true =>
        have hltOff : segOffset blk.instrs.val pos < segOffset blk.instrs.val blk.instrs.val.length := by
          have h1 := segOffset_succ hplt
          have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ blk.instrs.val.length)
          simp only [segEdgeCount, hedge, ↓reduceIte] at h1; omega
        have hse := hbs.intra_edge b hblt (segOffset blk.instrs.val pos) (by simpa [hblkEq] using hltOff)
        simpa [Nat.add_assoc] using hclosed.edge_numbered hse hnum
    reach_step_jump := by
      intro b blk dst dstBlk args hblk hedge hdst ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hdstLt : dst.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hse := hbs.term_edge b hblt dst (by rw [hblkEq]; exact termTargets_of_termJumpEdgeI hedge) hdstLt
      refine ⟨dstBlk, hdst, Nat.zero_le _, ?_⟩
      rw [segOffset_zero, Nat.add_zero]
      exact hclosed.edge_numbered (by simpa [hblkEq] using hse) hnum
    reach_step_fail := by
      intro b pos blk ins fb fbBlk hblk hins hfail hfb ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hfbLt : fb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hinsEq : blk.instrs.val[pos]'hplt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
      have hse := hbs.fail_edge b hblt pos (by simpa [hblkEq] using hplt) fb
        (by simpa [hblkEq, hinsEq] using edgeOf_of_instrFailBlockI hfail) hfbLt
      refine ⟨fbBlk, hfb, Nat.zero_le _, ?_⟩
      rw [segOffset_zero, Nat.add_zero]
      exact hclosed.edge_numbered (by simpa [hblkEq] using hse) hnum
    entry_init := by
      intro v raw ⟨bv, pv, blkv, hblkv, hinsv⟩ ⟨_, _, _, hvLt, hmarked, hcase⟩
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨_, hdpVal⟩ := hboxSitePin hblkv hinsv hsite
      rw [BeamcProofs.Ssa.blockBase_zero, segOffset_zero, Nat.add_zero] at hcase
      rcases hcase with ⟨_, _, hlt0⟩ | ⟨hne0, hin0⟩
      · omega
      · exact hne0 (hclosed.entry _ hin0)
    step_instr := by
      intro b pos blk ins v raw hblk hins hreach hbd hav
      by_cases hEq : ins = .BoxI64 v raw
      · exact Or.inr hEq
      · exact Or.inl (hstepKill b pos blk ins v raw hblk hins hreach hbd hEq hav)
    step_nonbox_kill := hstepKill
    step_jump := by
      intro b blk target tblk args v raw hblk hedge hdst ⟨blkR, hblkR, _, hnumB⟩
        ⟨bv, pv, blkv, hblkv, hinsv⟩ ⟨dstBlk', hdst', _, hvLt, hmarked, hcaseDst⟩
      cases Option.some.inj (hblkR.symm.trans hblk)
      cases Option.some.inj (hdst'.symm.trans hdst)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hdstLt : target.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcaseDst
      have ⟨hneDst, hinDst⟩ : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f target.val ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f target.val) := by
        rcases hcaseDst with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      have hse := hbs.term_edge b hblt target (by rw [hblkEq]; exact termTargets_of_jumpOrBranch hedge) hdstLt
      have hinB : InDomInterval d (d.def_node.val[v.val]'hvLt).val
          (blockBase f b + segOffset blk.instrs.val blk.instrs.val.length) :=
        hclosed.predecessor (by simpa [hblkEq] using hse) hnumB hneDst hinDst
      refine ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked, ?_⟩
      by_cases hEqB : (d.def_node.val[v.val]'hvLt).val =
          blockBase f b + segOffset blk.instrs.val blk.instrs.val.length
      · left
        refine ⟨hEqB, hpLt, ?_⟩
        have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_refl _) (hdnV.symm.trans hEqB)
        subst hbEq
        cases Option.some.inj (hblkv.symm.trans hblk)
        have hpvLt : pv < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsv).1
        omega
      · exact Or.inr ⟨hEqB, hinB⟩
    box_raw_not_param_at_avail := by
      intro b blk v raw hblk _ ⟨bv, pv, blkv, hblkv, hinsv⟩
        ⟨blk', hblk', _, hvLt, hmarked, hcase⟩ hrawPar
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcase
      have hdomVtoB : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f b ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f b) := by
        rcases hcase with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      obtain ⟨nodeV, _, hnodeV, _, hrawLt, hrawMarked, hrawCase⟩ := hboxRawUse hblkv hinsv
      have hrawPLt : raw.val < d.def_pos.val.length := hdefs.1 ▸ hrawLt
      have hsiteRaw := hdefs.2 raw.val _ _ (List.getElem?_eq_getElem hrawLt) (List.getElem?_eq_getElem hrawPLt) hrawMarked
      have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val = blockBase f b := by
        cases hsiteRaw with
        | parameter bR blkR hblkR hbaseR hvalR _ =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          have hbEq := (defsUnique_param_uniqueI hdefsUnique hblk (index_usize_valI hblkR) hrawPar).1 hvalRMem
          have hbRLt : bR.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp (index_usize_valI hblkR)).1
          have h1 := index_usize_valI hbaseR
          have h2 := hbs.base_val bR.val hbRLt
          have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbRLt : bR.val < g.base.val.length)
          rw [h1] at h3
          have h4 := Option.some.inj h3
          rw [h4, h2, ← hbEq]
        | destination bR _ blkR insR _ _ valuesR hblkR hinstrR _ _ hdefsR hvalR _ =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          exact False.elim ((defsUnique_param_uniqueI hdefsUnique hblk (index_usize_valI hblkR) hrawPar).2
            insR (List.mem_of_getElem? (index_usize_valI hinstrR))
            (instr_defs_subset_verifierDestinationsI hdefsR raw hvalRMem))
      have hnodeEq : nodeV.val = (d.def_node.val[v.val]'hvLt).val := hnodeV.trans hdnV.symm
      rcases hrawCase with ⟨hsame, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact hdomVtoB.1 (hnodeEq.symm.trans ((congrArg UScalar.val hsame).symm.trans hdnRaw))
      · exact hdomStrictCycle hdomVtoB.1 hdomVtoB.2
          (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
            by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
            by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
            by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
    box_not_self := by
      intro v raw ⟨bv, pv, blkv, hblkv, hinsv⟩ heq
      subst heq
      obtain ⟨nodeV, pvU, hnodeV, hpvU, hvLt, hmarked, hlocal | hcross⟩ := hboxRawUse hblkv hinsv
      · have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
        have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
        obtain ⟨_, hdpVal⟩ := hboxSitePin hblkv hinsv hsite
        obtain ⟨_, _, hltPos⟩ := hlocal
        have hpvLt32 : pv < 2 ^ 32 := by
          have := hblkInstrLt32 hblkv
          have := (List.getElem?_eq_some_iff.mp hinsv).1; omega
        rw [i64_hcast_usize_valI pvU (hpvU ▸ hpvLt32), hpvU, hdpVal] at hltPos
        omega
      · have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
        have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
        obtain ⟨hdnVal, _⟩ := hboxSitePin hblkv hinsv hsite
        exact hcross.1 (UScalar.eq_of_val_eq (hdnVal.trans hnodeV.symm))
    arith_arg_avail := by
      intro b pos blk op dst l r _ hblk hins _
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      obtain ⟨bU, hbU⟩ := usize_of_lt_blocksI hblt
      obtain ⟨pU, hpU⟩ := usize_of_lt_instrsI hplt
      have hblkEq : f.blocks.val[bU.val]'(hbU ▸ hblt) = blk :=
        Option.some.inj ((List.getElem?_eq_getElem (hbU ▸ hblt)).symm.trans (hbU ▸ hblk))
      have hinsEq : (f.blocks.val[bU.val]'(hbU ▸ hblt)).instrs.val[pU.val]'(by rw [hblkEq, hpU]; exact hplt) =
          arithmeticRow op dst l r := by
        have h1 := List.getElem?_eq_getElem (by rw [hblkEq, hpU]; exact hplt : pU.val < (f.blocks.val[bU.val]'(hbU ▸ hblt)).instrs.val.length)
        have h2 : (f.blocks.val[bU.val]'(hbU ▸ hblt)).instrs.val[pU.val]? = some (arithmeticRow op dst l r) := by
          rw [hblkEq, hpU]; exact hins
        exact Option.some.inj (h1.symm.trans h2)
      obtain ⟨uses, base, segment, node, hused, hbase, hseg, hnode, hchecks⟩ :=
        (hall bU (hbU ▸ hblt)).2 pU (by rw [hblkEq, hpU]; exact hplt)
      rw [hinsEq] at hused
      have ⟨hlMem, hrMem⟩ := instr_uses_arithRow_val hused
      have hbaseVal : base.val = blockBase f b := by
        have h1 := index_usize_valI hbase
        have h2 := hbs.base_val b hblt
        have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hblt : b < g.base.val.length)
        rw [hbU] at h1; rw [h1] at h3; cases Option.some.inj h3; exact h2
      have hsegVal : segment.val = segOffset blk.instrs.val pos := by
        have h1 := hbs.seg_of_val bU pU (hbU ▸ hblt) (by rw [hblkEq, hpU]; exact hplt) segment hseg
        simpa [hblkEq, hpU] using h1
      have hnodeVal : node.val = blockBase f b + segOffset blk.instrs.val pos := by
        rw [u32_add_valI hnode, hbaseVal, hsegVal]
      have hposLt32 : pos < 2 ^ 32 := by have := hblkInstrLt32 hblk; omega
      have hposCast : (UScalar.hcast .I64 pU : Std.I64).val = (pos : Int) := by
        rw [i64_hcast_usize_valI pU (hpU ▸ hposLt32), hpU]
      have hmk : ∀ u, u ∈ uses.val → availP b pos u := by
        intro u hu
        obtain ⟨huLt, hmarked, hlocal | hcross⟩ := hchecks u hu
        · obtain ⟨hsame, hpLt, hltPos⟩ := hlocal
          rw [hposCast] at hltPos
          exact ⟨blk, hblk, Nat.le_of_lt hplt, huLt, hmarked,
            Or.inl ⟨(congrArg UScalar.val hsame).trans hnodeVal, hpLt, hltPos⟩⟩
        · obtain ⟨hne, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcross
          have hneVal : (d.def_node.val[u.val]'huLt).val ≠
              blockBase f b + segOffset blk.instrs.val pos := fun h =>
            hne (UScalar.eq_of_val_eq (h.trans hnodeVal.symm))
          exact ⟨blk, hblk, Nat.le_of_lt hplt, huLt, hmarked,
            Or.inr ⟨hneVal, Or.inr ⟨h1, h2, by simpa [hnodeVal] using h3, by simpa [hnodeVal] using h4,
              h5, by simpa [hnodeVal] using h6, by simpa [hnodeVal] using h7, by simpa [hnodeVal] using h8⟩⟩⟩
      exact ⟨fun _ => hmk l hlMem, fun _ => hmk r hrMem⟩
    term_arg_avail := by
      intro b blk target args k arg _ hblk hedge _ hargAt _
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      obtain ⟨bU, hbU⟩ := usize_of_lt_blocksI hblt
      have hblkEq : f.blocks.val[bU.val]'(hbU ▸ hblt) = blk :=
        Option.some.inj ((List.getElem?_eq_getElem (hbU ▸ hblt)).symm.trans (hbU ▸ hblk))
      obtain ⟨uses, node, hused, hnode, hchecks⟩ := (hall bU (hbU ▸ hblt)).1
      have hnodeVal : node.val = blockBase f b + segOffset blk.instrs.val blk.instrs.val.length := by
        have h1 := hbs.term_node_val bU (hbU ▸ hblt) node hnode
        rw [hblkEq, hbU] at h1; exact h1
      have hvMem : arg ∈ uses.val := term_uses_mem_of_jumpOrBranch hedge (hblkEq ▸ hused) arg (List.mem_of_getElem? hargAt)
      obtain ⟨hvLt, hmarked, hlocal | hcross⟩ := hchecks arg hvMem
      · obtain ⟨hsame, hpLt, hltLen⟩ := hlocal
        have hlenLt32 : blk.instrs.val.length < 2 ^ 32 := hblkInstrLt32 hblk
        have hlenCast : (UScalar.hcast .I64 (alloc.vec.Vec.len (f.blocks.val[bU.val]'(hbU ▸ hblt)).instrs) : Std.I64).val =
            (blk.instrs.val.length : Int) := by
          rw [hblkEq]
          exact i64_hcast_usize_valI blk.instrs.len (by simpa using hlenLt32)
        rw [hlenCast] at hltLen
        exact ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked,
          Or.inl ⟨(congrArg UScalar.val hsame).trans hnodeVal, hpLt, hltLen⟩⟩
      · obtain ⟨hne, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcross
        have hneVal : (d.def_node.val[arg.val]'hvLt).val ≠
            blockBase f b + segOffset blk.instrs.val blk.instrs.val.length := fun h =>
          hne (UScalar.eq_of_val_eq (h.trans hnodeVal.symm))
        exact ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked,
          Or.inr ⟨hneVal, Or.inr ⟨h1, h2, by simpa [hnodeVal] using h3, by simpa [hnodeVal] using h4,
            h5, by simpa [hnodeVal] using h6, by simpa [hnodeVal] using h7, by simpa [hnodeVal] using h8⟩⟩⟩
    step_fail := by
      intro b pos blk ins fb fbBlk v raw hblk hins hfail hfb ⟨blkR, hblkR, _, hnumB⟩
        ⟨bv, pv, blkv, hblkv, hinsv⟩ ⟨fbBlk', hfb', _, hvLt, hmarked, hcaseFb⟩
      cases Option.some.inj (hblkR.symm.trans hblk)
      cases Option.some.inj (hfb'.symm.trans hfb)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hfbLt : fb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hinsEq : blk.instrs.val[pos]'hplt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcaseFb
      have ⟨hneFb, hinFb⟩ : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f fb.val ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f fb.val) := by
        rcases hcaseFb with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      have hedgeFb := edgeOf_of_instrFailBlockI hfail
      have hse := hbs.fail_edge b hblt pos (by simpa [hblkEq] using hplt) fb
        (by simpa [hblkEq, hinsEq] using hedgeFb) hfbLt
      have hinB : InDomInterval d (d.def_node.val[v.val]'hvLt).val
          (blockBase f b + segOffset blk.instrs.val pos) :=
        hclosed.predecessor (by simpa [hblkEq] using hse) hnumB hneFb hinFb
      refine ⟨blk, hblk, Nat.le_of_lt hplt, hvLt, hmarked, ?_⟩
      by_cases hEqB : (d.def_node.val[v.val]'hvLt).val = blockBase f b + segOffset blk.instrs.val pos
      · left
        refine ⟨hEqB, hpLt, ?_⟩
        have hbEq : bv = b := blockBase_add_segOffset_lt_nextI hblkv hblk
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt) (hdnV.symm.trans hEqB)
        subst hbEq
        cases Option.some.inj (hblkv.symm.trans hblk)
        have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos := by omega
        have hpvLtPos : pv < pos := by
          by_contra hge
          have hposLe : pos ≤ pv := Nat.le_of_not_lt hge
          rcases Nat.eq_or_lt_of_le hposLe with rfl | hgt
          · cases Option.some.inj (hinsv.symm.trans hins)
            simp [Bsm.InstrFailBlock] at hfail
          · have h1 := segOffset_succ hplt
            have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ pv)
            rw [hinsEq] at h1; simp only [segEdgeCount, hedgeFb, Option.isSome_some, ↓reduceIte] at h1; omega
        omega
      · exact Or.inr ⟨hEqB, hinB⟩
  }

end VerifyDomBridge

/-! ### 2. `IntFactsInductive` Zero-Callback Bridges from `opt.facts.check` / `opt.facts.check_function` -/

section FactsCheckBridge

private theorem facts_val_eq_getP {facts : opt.facts.Facts} {fi : Usize}
    {vals : alloc.vec.Vec witness.ValFact} {v : ssa.ValId} {vf : witness.ValFact}
    (hvals : facts.vals.val[fi.val]? = some vals)
    (hvf : opt.facts.Facts.val facts fi v = ok vf) :
    vf = getP vals.val v := by
  unfold opt.facts.Facts.val at hvf
  have hlt : fi.val < facts.vals.val.length := (List.getElem?_eq_some_iff.mp hvals).1
  have hspec := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.index_usize_spec facts.vals fi hlt)
  obtain ⟨r, hr, hrEq⟩ := hspec
  have hrv : vals = r := (Option.some.inj (hvals.symm.trans (List.getElem?_eq_getElem hlt))).trans hrEq.symm
  subst hrv
  rw [alloc.vec.Vec.index_slice_index, hr, bind_ok] at hvf
  have hget := BeamcCore.Opt.FactsCheckProofs.get_eq vals.deref v
  rw [hget] at hvf
  have heq := Result.ok_injective hvf
  simpa [BeamcProofs.Ssa.deref_val] using heq.symm

private theorem facts_val_of_getP {facts : opt.facts.Facts} {fi : Usize}
    {vals : alloc.vec.Vec witness.ValFact} (hvals : facts.vals.val[fi.val]? = some vals)
    (v : ssa.ValId) :
    opt.facts.Facts.val facts fi v = ok (getP vals.val v) := by
  unfold opt.facts.Facts.val
  have hlt : fi.val < facts.vals.val.length := (List.getElem?_eq_some_iff.mp hvals).1
  have hspec := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.index_usize_spec facts.vals fi hlt)
  obtain ⟨r, hr, hrEq⟩ := hspec
  have hrv : vals = r := (Option.some.inj (hvals.symm.trans (List.getElem?_eq_getElem hlt))).trans hrEq.symm
  subst hrv
  rw [alloc.vec.Vec.index_slice_index, hr, bind_ok]
  simpa [BeamcProofs.Ssa.deref_val] using BeamcCore.Opt.FactsCheckProofs.get_eq vals.deref v

private theorem int_range_eq_some_iff {vf : witness.ValFact} {lo hi : I64} :
    opt.facts.int_range vf = ok (some (lo, hi)) ↔ vf = .SmallInt lo hi := by
  cases vf <;> simp [opt.facts.int_range]

private theorem leqP_smallInt_dest {a : witness.ValFact} {lo hi : I64}
    (hle : BeamcCore.Opt.FactsProofs.leqP a (.SmallInt lo hi) = true) :
    ∃ loA hiA, a = .SmallInt loA hiA ∧ lo.val ≤ loA.val ∧ hiA.val ≤ hi.val := by
  cases a with
  | SmallInt loA hiA =>
    simp only [BeamcCore.Opt.FactsProofs.leqP, decide_eq_true_eq] at hle
    exact ⟨loA, hiA, rfl, hle.1, hle.2⟩
  | Any | Atom _ | Boolean | Nil | Tuple _ | Float =>
    simp [BeamcCore.Opt.FactsProofs.leqP] at hle

private theorem instr_side_exit_of_failBlock {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : Bsm.InstrFailBlock ins fb) : opt.ir.instr_side_exit ins = ok (some fb) := by
  cases ins with
  | UnboxI64 _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Add _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Sub _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Mul _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntDiv _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntRem _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Prim _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | _ => simp [Bsm.InstrFailBlock] at h

private theorem instr_defs_singleton {ins : ssa.SsaInstr} {d : ssa.ValId} {ds : alloc.vec.Vec ssa.ValId}
    (h : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds)
    (hform : (∃ n, ins = .ConstSmall d n) ∨ (∃ raw, ins = .BoxI64 d raw) ∨
      (∃ op l r, ins = arithmeticRow op d l r)) :
    ds.val = [d] := by
  rcases hform with ⟨n, rfl⟩ | ⟨raw, rfl⟩ | ⟨op, l, r, rfl⟩
  · unfold opt.ir.instr_defs at h; rw [push_ok _ _ _ h]; rfl
  · unfold opt.ir.instr_defs at h; rw [push_ok _ _ _ h]; rfl
  · unfold arithmeticRow at h
    split at h
    · unfold opt.ir.instr_defs at h; rw [push_ok _ _ _ h]; rfl
    · split at h
      · unfold opt.ir.instr_defs at h; rw [push_ok _ _ _ h]; rfl
      · unfold opt.ir.instr_defs at h; rw [push_ok _ _ _ h]; rfl

/-- **Zero-Callback Core Bridge (`IntFactsInductive.ofBlockOK`):**
Derives `IntFactsInductive f facts fi` directly from `BlockOK` on all executable blocks
(reachable via `ExecutableEdge` from entry block `0`), with `.BoxI64` range forwarding and
`refine_arm`/`edge_arg_fact` parameter narrowing. -/
def IntFactsInductive.ofBlockOK {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {vals : alloc.vec.Vec witness.ValFact}
    (hf : p.functions.val[fi.val]? = some f)
    (hdefs : opt.cfg.def_sites f = ok defs)
    (hvals : facts.vals.val[fi.val]? = some vals)
    (hacc : bmem facts.accepted fi.val = true)
    (hfailInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock) (pos : Nat) ins fb, f.blocks.val[b]? = some blk →
      blk.instrs.val[pos]? = some ins → Bsm.InstrFailBlock ins fb → fb.val < f.blocks.val.length)
    (hblockOK : ∀ b (hb : b < f.blocks.val.length),
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      BlockOK p fi.val (f.blocks.val[b]'hb) defs.deref facts)
    (hi64Entry : ∀ eb p, f.blocks.val[0]? = some eb → p ∈ eb.params.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi p = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hi64Unbox : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) →
        lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val)
    (hi64Other : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
      f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      ins ∈ blk.instrs.val →
      (∀ d n, ins ≠ .ConstSmall d n) →
      (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
      (∀ d s, ins ≠ .BoxI64 d s) →
      (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
      ∀ d ∈ verifierDestinations ins,
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hbranchUnref : ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
        (t1 : ssa.BlockId) (a1 : Specret.Values) (t2 : ssa.BlockId) (a2 : Specret.Values)
        (arm : U32) (target : ssa.BlockId) (args : Specret.Values) (rf : opt.facts.EdgeRefine),
      f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      blk.term = .Branch c t1 a1 t2 a2 →
      ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
       (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
      opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
      rf.feasible = true ∧
      ∀ arg ∈ args.val, ∀ af loR hiR,
        opt.facts.edge_arg_fact rf vals.deref arg = ok af →
        opt.facts.int_range af = ok (some (loR, hiR)) →
        ∃ vfA loA hiA,
          opt.facts.Facts.val facts fi arg = ok vfA ∧
          opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
          loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val) :
    IntFactsInductive f facts fi where
  exec := Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0
  defs := defs
  vals := vals
  defsEq := hdefs
  valsEq := hvals
  execEntry _ := Relation.ReflTransGen.refl
  execFail b pos blk ins fb hblk hexec hins hfail :=
    Relation.ReflTransGen.tail hexec
      ⟨hfailInBounds b blk pos ins fb hblk hins hfail, blk, hblk,
        Or.inl ⟨ins, List.mem_of_getElem? hins, fb, rfl, instr_side_exit_of_failBlock hfail⟩⟩
  constRange b blk hblk hexec dst n hmem vf lo hi hvf hrg := by
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
    obtain ⟨pos, hposLt, hposEq⟩ := List.getElem_of_mem hmem
    have hok := (hblockOK b hblt hexec).1 pos (by rw [hblkEq]; exact hposLt)
    simp only [hblkEq, hposEq] at hok
    obtain ⟨f', vals', out, ds, hf', hvals', htr, hds, hleq, _⟩ := hok
    cases Option.some.inj (hf.symm.trans hf')
    cases Option.some.inj (hvals.symm.trans hvals')
    have hdsEq := instr_defs_singleton hds (Or.inl ⟨n, rfl⟩)
    have htrEq : out.val = [.SmallInt n n] := by
      unfold opt.facts.transfer at htr; rw [push_ok _ _ _ htr]; rfl
    have hle0 := hleq hacc 0 (by rw [hdsEq]; simp)
    have hvEq : vf = .SmallInt lo hi := int_range_eq_some_iff.mp hrg
    have hvfGet : getP vals.val dst = .SmallInt lo hi := hvEq ▸ (facts_val_eq_getP hvals hvf).symm
    simp only [hdsEq, htrEq, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, List.getElem_cons_zero, hvfGet] at hle0
    obtain ⟨_, _, heqS, hlo, hhi⟩ := leqP_smallInt_dest hle0
    cases heqS
    exact ⟨hlo, hhi⟩
  boxRange b blk hblk hexec dst raw hmem vf lo hi hvf hrg := by
    right
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
    obtain ⟨pos, hposLt, hposEq⟩ := List.getElem_of_mem hmem
    have hok := (hblockOK b hblt hexec).1 pos (by rw [hblkEq]; exact hposLt)
    simp only [hblkEq, hposEq] at hok
    obtain ⟨f', vals', out, ds, hf', hvals', htr, hds, hleq, _⟩ := hok
    cases Option.some.inj (hf.symm.trans hf')
    cases Option.some.inj (hvals.symm.trans hvals')
    have hdsEq := instr_defs_singleton hds (Or.inr (Or.inl ⟨raw, rfl⟩))
    have hle0 := hleq hacc 0 (by rw [hdsEq]; simp)
    have hvEq : vf = .SmallInt lo hi := int_range_eq_some_iff.mp hrg
    have hvfGet : getP vals.val dst = .SmallInt lo hi := hvEq ▸ (facts_val_eq_getP hvals hvf).symm
    simp only [hdsEq, List.getElem_cons_zero, hvfGet] at hle0
    simp only [opt.facts.transfer] at htr
    rw [BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok] at htr
    simp only [BeamcProofs.Ssa.deref_val] at htr
    cases hsr : getP vals.val raw with
    | SmallInt loR hiR =>
      rw [hsr] at htr
      simp only [opt.facts.int_range, bind_ok, core.option.Option.is_some] at htr
      have hout : out.val = [.SmallInt loR hiR] := by rw [push_ok _ _ _ htr]; rfl
      simp only [hout, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hle0
      obtain ⟨_, _, heqS, hlo, hhi⟩ := leqP_smallInt_dest hle0
      cases heqS
      exact ⟨.SmallInt loR hiR, loR, hiR, hsr ▸ facts_val_of_getP hvals raw, rfl, hlo, hhi⟩
    | Any | Atom _ | Boolean | Nil | Tuple _ | Float =>
      rw [hsr] at htr
      simp only [opt.facts.int_range, bind_ok, core.option.Option.is_some] at htr
      have hout : out.val = [.Any] := by rw [push_ok _ _ _ htr]; rfl
      simp only [hout, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        BeamcCore.Opt.FactsProofs.leqP] at hle0
      cases hle0
  arithRange b blk hblk hexec op dst l r hmem af vf lo hi hvf hrg := by
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
    obtain ⟨pos, hposLt, hposEq⟩ := List.getElem_of_mem hmem
    have hok := (hblockOK b hblt hexec).1 pos (by rw [hblkEq]; exact hposLt)
    simp only [hblkEq, hposEq] at hok
    obtain ⟨f', vals', out, ds, hf', hvals', htr, hds, hleq, _⟩ := hok
    cases Option.some.inj (hf.symm.trans hf')
    cases Option.some.inj (hvals.symm.trans hvals')
    have hdsEq := instr_defs_singleton hds (Or.inr (Or.inr ⟨op, l, r, rfl⟩))
    have hle0 := hleq hacc 0 (by rw [hdsEq]; simp)
    have hvEq : vf = .SmallInt lo hi := int_range_eq_some_iff.mp hrg
    have hvfGet : getP vals.val dst = .SmallInt lo hi := hvEq ▸ (facts_val_eq_getP hvals hvf).symm
    simp only [hdsEq, List.getElem_cons_zero, hvfGet] at hle0
    have hlEq : getP vals.val l = af.leftFact := (facts_val_eq_getP hvals af.leftValue).symm
    have hrEq : getP vals.val r = af.rightFact := (facts_val_eq_getP hvals af.rightValue).symm
    have hcheckArith : ∀ (opC : U8),
        (opt.facts.arith_fact opC af.leftFact af.rightFact false >>= fun vf2 =>
          alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) vf2) = ok out →
        opC = (if op = 0#u8 then 0#u8 else if op = 1#u8 then 1#u8 else 2#u8) →
        lo.val ≤ af.resultRange.1.val ∧ af.resultRange.2.val ≤ hi.val := by
      intro opC htrC hopC
      obtain ⟨vf2, hvf2, hpush⟩ := (bind_eq_ok _ _ _).mp htrC
      have hout : out.val = [vf2] := by rw [push_ok _ _ _ hpush]; rfl
      simp only [hout, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hle0
      unfold opt.facts.arith_fact at hvf2
      obtain ⟨o, ho, hvf2⟩ := (bind_eq_ok _ _ _).mp hvf2
      cases o with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hvf2
        subst hvf2
        simp [BeamcCore.Opt.FactsProofs.leqP] at hle0
      | some fRes =>
        cases Result.ok_injective hvf2
        obtain ⟨loA, hiA, rfl, hloLe, hhiLe⟩ := leqP_smallInt_dest hle0
        unfold opt.facts.arith_proven_small at ho
        rw [af.leftInterval, bind_ok, af.rightInterval, bind_ok] at ho
        have hsmall : ∀ (p1 : I64 × I64), opt.facts.small p1.1 p1.2 = ok (some (.SmallInt loA hiA)) →
            p1.1 = loA ∧ p1.2 = hiA := by
          intro p1 hsm
          unfold opt.facts.small at hsm
          obtain ⟨_, _, hsm⟩ := (bind_eq_ok _ _ _).mp hsm
          split at hsm
          · obtain ⟨_, _, hsm⟩ := (bind_eq_ok _ _ _).mp hsm
            split at hsm
            · split at hsm
              · cases Option.some.inj (Result.ok_injective hsm); exact ⟨rfl, rfl⟩
              · simp at hsm
            · simp at hsm
          · simp at hsm
        -- Note: `op` in `arithmeticRow` is `0`, `1`, or `2` (for `op ∉ {0, 1}` both `arith_interval` and `arithmeticRow` treat it as `mul`!)
        have hIntvEq : opt.facts.arith_interval opC af.leftRange af.rightRange = ok (some af.resultRange) := by
          have hci : ∀ (a b : I64 × I64),
              opt.facts.arith_interval opC a b = opt.facts.arith_interval op a b := by
            intro a b
            by_cases h0 : op = 0#u8
            · subst h0; simp [hopC]
            · by_cases h1 : op = 1#u8
              · subst h1; simp [hopC]
              · have h2 : opC = 2#u8 := by simp [hopC, h0, h1]
                subst h2
                unfold opt.facts.arith_interval
                simp [h0, h1]
          rw [hci]; exact af.resultInterval
        simp only [hIntvEq, bind_ok] at ho
        obtain ⟨rfl, rfl⟩ := hsmall af.resultRange ho
        exact ⟨hloLe, hhiLe⟩
    unfold arithmeticRow at htr
    split at htr
    · rename_i h0
      simp only [opt.facts.transfer] at htr
      rw [BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok,
          BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok] at htr
      simp only [BeamcProofs.Ssa.deref_val, hlEq, hrEq, core.option.Option.is_some] at htr
      exact hcheckArith 0#u8 htr (by simp [h0])
    · rename_i h0
      split at htr
      · rename_i h1
        simp only [opt.facts.transfer] at htr
        rw [BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok,
            BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok] at htr
        simp only [BeamcProofs.Ssa.deref_val, hlEq, hrEq, core.option.Option.is_some] at htr
        exact hcheckArith 1#u8 htr (by simp [h1])
      · rename_i h1
        simp only [opt.facts.transfer] at htr
        rw [BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok,
            BeamcCore.Opt.FactsCheckProofs.get_eq, bind_ok] at htr
        simp only [BeamcProofs.Ssa.deref_val, hlEq, hrEq, core.option.Option.is_some] at htr
        exact hcheckArith 2#u8 htr (by simp [h0, h1])
  paramRange b blk arm target args tblk hblk hexec hedge hdst := by
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hdstLt : target.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
    obtain ⟨f', vals', hf', hvals', arms, harms, hcheckArms⟩ := (hblockOK b hblt hexec).2.1 hacc
    cases Option.some.inj (hf.symm.trans hf')
    cases Option.some.inj (hvals.symm.trans hvals')
    rw [hblkEq] at harms hcheckArms
    have hArmIdx : ∃ (idx : Nat) (hidx : idx < arms.val.length),
        arms.val[idx]'hidx = (arm, target) ∧
        BeamcCore.Opt.FactsCheckProofs.armArgs blk.term arm = args.val := by
      rcases hedge with ⟨hjump, rfl⟩ | ⟨c, t1, a1, t2, a2, hbr, hArm⟩
      · rw [hjump] at harms ⊢
        unfold opt.ir.term_arms at harms
        have har : arms.val = [(opt.ir.ARM_JUMP, target)] := by rw [push_ok _ _ _ harms]; rfl
        refine ⟨0, by rw [har]; simp, by simp [har], by simp [BeamcCore.Opt.FactsCheckProofs.armArgs]⟩
      · rw [hbr] at harms ⊢
        unfold opt.ir.term_arms at harms
        obtain ⟨v1, hv1, harms⟩ := (bind_eq_ok _ _ _).mp harms
        have har : arms.val = [(opt.ir.ARM_THEN, t1), (opt.ir.ARM_ELSE, t2)] := by
          rw [push_ok _ _ _ harms, push_ok _ _ _ hv1]; rfl
        rcases hArm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨0, by rw [har]; simp, by simp [har], by simp [BeamcCore.Opt.FactsCheckProofs.armArgs]⟩
        · refine ⟨1, by rw [har]; simp, by simp [har], ?_⟩
          have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
            unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN; decide
          simp [BeamcCore.Opt.FactsCheckProofs.armArgs, hne]
    obtain ⟨idx, hidx, harmAt, harmArgsEq⟩ := hArmIdx
    obtain ⟨rf, hrf, hedgeOK⟩ := hcheckArms idx hidx
    rw [harmAt] at hrf hedgeOK
    refine ⟨rf, hrf, fun hfeas => ?_⟩
    have hexecTgt : Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 target.val :=
      Relation.ReflTransGen.tail hexec
        ⟨hdstLt, blk, hblk, Or.inr ⟨arm, target, arms, rf, rfl, harms,
          harmAt ▸ List.getElem_mem hidx, hrf, hfeas⟩⟩
    refine ⟨hexecTgt, fun k p arg hp harg vfP loP hiP hvfP hrgP => ?_⟩
    obtain ⟨tblk', htblk', hlenEq, hargLeq⟩ := hedgeOK hfeas
    cases Option.some.inj (hdst.symm.trans htblk')
    rw [harmArgsEq] at hlenEq hargLeq
    have hkArg : k < args.val.length := (List.getElem?_eq_some_iff.mp harg).1
    have hkPar : k < tblk.params.val.length := (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨af, haf, hle⟩ := hargLeq k hkArg hkPar
    have hargEq : args.val[k]'hkArg = arg := Option.some.inj ((List.getElem?_eq_getElem hkArg).symm.trans harg)
    have hpEq : tblk.params.val[k]'hkPar = p := Option.some.inj ((List.getElem?_eq_getElem hkPar).symm.trans hp)
    rw [hargEq] at haf
    rw [hpEq] at hle
    simp only [BeamcCore.Opt.FactsCheckProofs.argFact, BeamcProofs.Ssa.deref_val] at haf hle
    have hvEq : vfP = .SmallInt loP hiP := int_range_eq_some_iff.mp hrgP
    have hvfGet : getP vals.val p = .SmallInt loP hiP := hvEq ▸ (facts_val_eq_getP hvals hvfP).symm
    rw [hvfGet] at hle
    obtain ⟨loA, hiA, rfl, hloLe, hhiLe⟩ := leqP_smallInt_dest hle
    exact ⟨.SmallInt loA hiA, loA, hiA, haf, rfl, hloLe, hhiLe⟩
  i64EntryNoRange := hi64Entry
  i64UnboxRange := hi64Unbox
  i64OtherNoRange := hi64Other
  branchEdgeUnrefined := hbranchUnref

/-- **Direct Local Checker Bridge (`IntFactsInductive.ofCheckFunction`):**
Constructs `IntFactsInductive f facts fi` directly from a single-function `opt.facts.check_function`
run and `ExecutableRun` on `facts.exec[fi]`. -/
def IntFactsInductive.ofCheckFunction {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {vals : alloc.vec.Vec witness.ValFact} {bits : opt.util.BitSet}
    {bad bad' : opt.facts.Marks}
    (hf : p.functions.val[fi.val]? = some f)
    (hdefs : opt.cfg.def_sites f = ok defs)
    (hvals : facts.vals.val[fi.val]? = some vals)
    (hbits : facts.exec.val[fi.val]? = some bits)
    (hacc : bmem facts.accepted fi.val = true)
    (hrun : ExecutableRun f defs.deref vals.deref (fun b => bmem bits b = true) [])
    (hcheck : opt.facts.check_function p fi defs.deref facts bad = ok (false, bad'))
    (hfailInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock) (pos : Nat) ins fb, f.blocks.val[b]? = some blk →
      blk.instrs.val[pos]? = some ins → Bsm.InstrFailBlock ins fb → fb.val < f.blocks.val.length)
    (hi64Entry : ∀ eb p, f.blocks.val[0]? = some eb → p ∈ eb.params.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi p = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hi64Unbox : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) →
        lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val)
    (hi64Other : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
      f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      ins ∈ blk.instrs.val →
      (∀ d n, ins ≠ .ConstSmall d n) →
      (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
      (∀ d s, ins ≠ .BoxI64 d s) →
      (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
      ∀ d ∈ verifierDestinations ins,
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hbranchUnref : ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
        (t1 : ssa.BlockId) (a1 : Specret.Values) (t2 : ssa.BlockId) (a2 : Specret.Values)
        (arm : U32) (target : ssa.BlockId) (args : Specret.Values) (rf : opt.facts.EdgeRefine),
      f.blocks.val[b]? = some blk →
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      blk.term = .Branch c t1 a1 t2 a2 →
      ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
       (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
      opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
      rf.feasible = true ∧
      ∀ arg ∈ args.val, ∀ af loR hiR,
        opt.facts.edge_arg_fact rf vals.deref arg = ok af →
        opt.facts.int_range af = ok (some (loR, hiR)) →
        ∃ vfA loA hiA,
          opt.facts.Facts.val facts fi arg = ok vfA ∧
          opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
          loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val) :
    IntFactsInductive f facts fi := by
  refine IntFactsInductive.ofBlockOK hf hdefs hvals hacc hfailInBounds ?_
    hi64Entry hi64Unbox hi64Other hbranchUnref
  intro b hb hpath
  obtain ⟨f', hf', hblocks⟩ := BeamcCore.Opt.FactsCheckProofs.check_function_sound p fi defs.deref facts bad bad' hcheck hacc
  cases Option.some.inj (hf.symm.trans hf')
  have hnonempty : 0 < f.blocks.val.length := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have hseen : bmem bits b = true := hrun.covers hnonempty hpath
  exact hblocks b hb ⟨bits, hbits, hseen⟩

/-- **Full Production `opt.facts.check` Zero-Callback Bridge (`IntFactsInductive.ofFactsCheck`):**
Constructs `IntFactsInductive f facts fi` directly from `opt.wf.check_program p = ok (.Ok ())`
and `opt.facts.check p w = ok facts` (for any live, accepted function `fi`). -/
theorem IntFactsInductive.ofFactsCheck {p : ssa.SsaProgram}
    {w : Slice witness.FuncFactsWitness} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction}
    (bounds : FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hf : p.functions.val[fi.val]? = some f)
    (hlive : FactLive p facts fi.val)
    (hacc : bmem facts.accepted fi.val = true)
    (hfailInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock) (pos : Nat) ins fb, f.blocks.val[b]? = some blk →
      blk.instrs.val[pos]? = some ins → Bsm.InstrFailBlock ins fb → fb.val < f.blocks.val.length)
    (hi64Entry : ∀ eb p, f.blocks.val[0]? = some eb → p ∈ eb.params.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi p = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hi64Unbox : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
      ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) →
        lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val)
    (hi64Other : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
      f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val →
      (∀ d n, ins ≠ .ConstSmall d n) →
      (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
      (∀ d s, ins ≠ .BoxI64 d s) →
      (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
      ∀ d ∈ verifierDestinations ins,
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hbranchUnref : ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
        (t1 : ssa.BlockId) (a1 : Specret.Values) (t2 : ssa.BlockId) (a2 : Specret.Values)
        (arm : U32) (target : ssa.BlockId) (args : Specret.Values)
        (defs : alloc.vec.Vec opt.cfg.DefSite) (vals : alloc.vec.Vec witness.ValFact)
        (rf : opt.facts.EdgeRefine),
      opt.cfg.def_sites f = ok defs →
      facts.vals.val[fi.val]? = some vals →
      f.blocks.val[b]? = some blk →
      blk.term = .Branch c t1 a1 t2 a2 →
      ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
       (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
      opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
      rf.feasible = true ∧
      ∀ arg ∈ args.val, ∀ af loR hiR,
        opt.facts.edge_arg_fact rf vals.deref arg = ok af →
        opt.facts.int_range af = ok (some (loR, hiR)) →
        ∃ vfA loA hiA,
          opt.facts.Facts.val facts fi arg = ok vfA ∧
          opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
          loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val) :
    Nonempty (IntFactsInductive f facts fi) := by
  obtain ⟨run, trace, hsound⟩ := FactSoundness.check_sound bounds hwf hcheck
  obtain ⟨run2, trace2, _, hdefRows, _, hexecRows, haccEq, hexecEq, _, hweak, hpres⟩ :=
    FactSoundness.before_cleanup bounds.functions hcheck
  have hfiLt : fi.val < p.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  let id : U32 := UScalar.cast .U32 fi
  have hidVal : id.val = fi.val := BeamcCore.Opt.NothrowProofs.cast_val .U32 fi (hfiLt.le.trans bounds.functions)
  have hliveRun : bmem run.live id.val = true := by
    rw [hidVal]
    exact FactSoundness.live_sound bounds hwf trace fi.val hlive
  obtain ⟨defs, hdefsAt, hdefsOk⟩ := hdefRows fi f hfiLt hf
  have haccRun : bmem run2.facts.accepted fi.val = true := haccEq ▸ hacc
  obtain ⟨sites, hsAt, bits, hbitsAt, hwalked⟩ := hexecRows fi.val f hfiLt hf haccRun
  cases Option.some.inj (hsAt.symm.trans hdefsAt)
  have hnonempty : 0 < f.blocks.val.length := by
    obtain ⟨entry, hstart, _⟩ := (WellFormed.program_function_checks hwf hf).entry
    exact (List.getElem?_eq_some_iff.mp hstart).1
  rcases hwalked with ⟨hempty, _⟩ | ⟨valsRun, hvalsRunAt, hexecRun⟩
  · omega
  -- `facts.vals[fi]` exists because `WeakenedValues run2.facts facts` preserves row length
  have hvalsLen : facts.vals.val.length = run2.facts.vals.val.length := hweak.1
  have hfiLtV : fi.val < facts.vals.val.length := by
    rw [hvalsLen]; exact (List.getElem?_eq_some_iff.mp hvalsRunAt).1
  let vals := facts.vals.val[fi.val]'hfiLtV
  have hvalsAt : facts.vals.val[fi.val]? = some vals := List.getElem?_eq_getElem hfiLtV
  have hbitsFinal : facts.exec.val[fi.val]? = some bits := hexecEq ▸ hbitsAt
  -- Executable blocks under `facts` coincide with `bmem bits b = true`
  have hblockOK_of_bits : ∀ b (hb : b < f.blocks.val.length), bmem bits b = true →
      BlockOK p fi.val (f.blocks.val[b]'hb) defs.deref facts := by
    intro b hb hseen
    have hbltU : b < 2 ^ UScalarTy.Usize.numBits := by
      have := f.blocks.property; scalar_tac
    let row : Usize := UScalar.ofNatCore b hbltU
    have hrowVal : row.val = b := rfl
    have hfnId : p.functions.val[id.val]? = some f := by rw [hidVal]; exact hf
    have hblkRow : f.blocks.val[row.val]? = some (f.blocks.val[b]'hb) := by
      rw [hrowVal]; exact List.getElem?_eq_getElem hb
    have hexecId : Exec facts id.val row.val := ⟨bits, by rw [hidVal]; exact hbitsFinal, hrowVal ▸ hseen⟩
    obtain ⟨_, haccOK⟩ := hsound id row f (f.blocks.val[b]'hb) hliveRun hfnId hblkRow hexecId
    obtain ⟨defs', hdefs'Ok, hbok⟩ := haccOK (by rw [hidVal]; exact hacc)
    cases Result.ok_injective (hdefsOk.symm.trans hdefs'Ok)
    simpa only [hidVal] using hbok
  have hscope : FactReadScope.Reads f defs.deref run2.facts fi.val := by
    exact FactReadScope.checked_reads bounds hwf hf hdefsAt hdefsOk
      ⟨defs, hdefsAt, bits, hbitsAt, Or.inr ⟨valsRun, hvalsRunAt, hexecRun⟩⟩
  have hkept : ∀ v, FactValidation.ExecutableDefinition run2.facts fi.val defs.deref v.val →
      getP vals.val v = getP valsRun.val v := by
    intro v hdef
    have hp := hpres fi.val v.val defs hdefsAt hdef
    simp only [FactValidation.valueClaim, hvalsAt, hvalsRunAt, Option.bind_some] at hp
    simp only [getP, List.getD_eq_getElem?_getD, hp]
  have hpathTransfer : ∀ b,
      Relation.ReflTransGen (ExecutableEdge f defs.deref vals.deref) 0 b →
      Relation.ReflTransGen (ExecutableEdge f defs.deref valsRun.deref) 0 b ∧ bmem bits b = true := by
    intro b hpath
    induction hpath with
    | refl => exact ⟨.refl, hexecRun.covers hnonempty .refl⟩
    | @tail b1 b2 _ hedge ih =>
      obtain ⟨hpath1, hseen1⟩ := ih
      rcases hedge with ⟨hb2Lt, blk, hblk, hcase⟩
      have hEdgeRun : ExecutableEdge f defs.deref valsRun.deref b1 b2 := by
        refine ⟨hb2Lt, blk, hblk, ?_⟩
        rcases hcase with hside | ⟨arm, dest, arms, rf, hdestEq, harms, harmMem, hrf, hfeas⟩
        · exact Or.inl hside
        · right
          have hb1LtU : b1 < 2 ^ UScalarTy.Usize.numBits := by
            have := (List.getElem?_eq_some_iff.mp hblk).1
            have := f.blocks.property; scalar_tac
          let row1 : Usize := UScalar.ofNatCore b1 hb1LtU
          obtain ⟨uses, hcollected, htermReads⟩ := hscope.terminator row1 blk hblk ⟨bits, hbitsAt, hseen1⟩
          have hsame : ∀ v : ssa.ValId, FactValidation.ExecutableDefinition run2.facts fi.val defs.deref v.val →
              getP valsRun.deref.val v = getP vals.deref.val v := fun v hv => by
            simpa only [BeamcProofs.Ssa.deref_val] using (hkept v hv).symm
          have hrfRun := FactRefineReads.refine_arm_reads hcollected htermReads hscope hsame hrf
          exact ⟨arm, dest, arms, rf, hdestEq, harms, harmMem, hrfRun, hfeas⟩
      have hpath2 := Relation.ReflTransGen.tail hpath1 hEdgeRun
      exact ⟨hpath2, hexecRun.covers hnonempty hpath2⟩
  exact ⟨IntFactsInductive.ofBlockOK hf hdefsOk hvalsAt hacc hfailInBounds
    (fun b hb hpath => hblockOK_of_bits b hb (hpathTransfer b hpath).2)
    hi64Entry
    (fun b blk hblk _ => hi64Unbox b blk hblk)
    (fun b blk ins hblk _ => hi64Other b blk ins hblk)
    (fun b blk c t1 a1 t2 a2 arm target args rf hblk _ =>
      hbranchUnref b blk c t1 a1 t2 a2 arm target args defs vals rf hdefsOk hvalsAt hblk)⟩

end FactsCheckBridge

/-! ### 2b. `FactRuntime` / `FactStackRuntime` → `IntArithOperandRangeSound` (Zero `hbranchUnref` / `hi64*`) -/

section FactRuntimeBridge

open BeamcProofs.Opt.FullPassSound.Fold (FoldExternalEntries InstalledCodePlacement fold_direct_code)

private theorem arithRow_operand_mem_blockOperands {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {op : U8} {dst l r arg : ssa.ValId} {actual : Block}
    (harg : arg = l ∨ arg = r)
    (hlow : CoreToFullSsa.instr f base entry (arithmeticRow op dst l r) link = some actual) :
    CoreToFullSsa.operand entry arg ∈ FullPassSound.Compaction.blockOperands actual := by
  have hcheckPrim : ∀ (opB : Prim),
      actual = Block.prim ⟨opB, [CoreToFullSsa.operand entry l, CoreToFullSsa.operand entry r],
        [CoreToFullSsa.slot entry dst], none⟩ →
      CoreToFullSsa.operand entry arg ∈ FullPassSound.Compaction.blockOperands actual := by
    intro opB hEq
    subst hEq
    rcases harg with rfl | rfl <;> simp [FullPassSound.Compaction.blockOperands]
  unfold arithmeticRow at hlow
  split at hlow
  · exact hcheckPrim _ (Option.some.inj hlow).symm
  · split at hlow
    · exact hcheckPrim _ (Option.some.inj hlow).symm
    · exact hcheckPrim _ (Option.some.inj hlow).symm

private theorem blockPc_add_lt_end {f : ssa.SsaFunction} {base b pos : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk)
    (hpos : pos < blk.instrs.val.length) :
    base ≤ CoreToFullSsa.blockPc f base b + pos ∧
    CoreToFullSsa.blockPc f base b + pos < CoreToFullSsa.blockPc f base f.blocks.val.length := by
  have hfold_ge : ∀ (xs : List ssa.SsaBlock) (acc : Nat),
      acc ≤ xs.foldl (fun p b => p + b.instrs.val.length + 1) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact Nat.le_refl acc
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      exact Nat.le_trans (by omega) (ih _)
  have hbaseLe : base ≤ CoreToFullSsa.blockPc f base b := hfold_ge _ _
  have hstep : CoreToFullSsa.blockPc f base b + blk.instrs.val.length + 1 =
      CoreToFullSsa.blockPc f base (b + 1) := by
    unfold CoreToFullSsa.blockPc
    rw [List.take_add_one, hblk, Option.toList_some, List.foldl_append]; rfl
  have hmono : CoreToFullSsa.blockPc f base (b + 1) ≤ CoreToFullSsa.blockPc f base f.blocks.val.length := by
    unfold CoreToFullSsa.blockPc
    have hsplit : f.blocks.val.take f.blocks.val.length =
        f.blocks.val.take (b + 1) ++ f.blocks.val.drop (b + 1) := by
      rw [List.take_length, List.take_append_drop]
    rw [hsplit, List.foldl_append]
    exact hfold_ge _ _
  omega

/-- **Direct bridge from `FactStackRuntime.runtime_stack_sound` (`FactRuntime.checked_runtime_history`)
to `IntArithOperandRangeSound`**:
Covers nontrivial `.Branch` interval narrowing (`opt.facts.refine_edge`), dead-edge pruning
(`rf.feasible = false`), narrow `.UnboxI64` forwarding, and all `.Term`/call/literal facts
with ZERO `hbranchUnref` / `hi64Entry` / `hi64Unbox` / `hi64Other` premises. -/
theorem intArithOperandRangeSound_of_runtime_stack {World : Type}
    {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness} {facts : opt.facts.Facts}
    {external : Exports} {source : FullSsa.Program} {runtime : Runtime World}
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {eb : ssa.SsaBlock}
    (bounds : FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hsrc : CoreToFullSsa.program p external = some source)
    (hclosed : FoldExternalEntries p external)
    (hchecks : FactSoundness.RuntimeReplayInputs p w facts runtime source)
    (hf : p.functions.val[fi.val]? = some f)
    (hentry : f.blocks.val.head? = some eb)
    (hcal : (CoreToFullSsa.programLink p).callee f.id = some (f, base)) :
    IntArithOperandRangeSound runtime source f base eb.params.val facts fi := by
  have hindexed : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i :=
    fun _ _ hg => FactSoundness.program_function_indices bounds hwf hg
  obtain ⟨_, _, _, hplaced⟩ := fold_direct_code hsrc (fun hg => hindexed _ _ hg) hcal
  obtain ⟨run, _, _, _, _, _, weak, stack⟩ :=
    FactSoundness.runtime_stack_sound bounds hwf hcheck hsrc hclosed hchecks
  intro s b pos blk op dst l r sReach hmodS hblk hins hpc arg harg z hread vf lo hi hvf hrg
  obtain ⟨execution⟩ := stack sReach
  let active := execution.active
  have hposLt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hselfPc : base ≤ s.frame.point.pc ∧
      s.frame.point.pc < CoreToFullSsa.blockPc f base f.blocks.val.length := by
    rw [hpc]; exact blockPc_add_lt_end hblk hposLt
  have hactivePc : active.base ≤ s.frame.point.pc ∧
      s.frame.point.pc < CoreToFullSsa.blockPc active.fn active.base active.fn.blocks.val.length := by
    have hpc0 := active.history.run.functionRun.inFunction active.code.closed
    change active.base ≤ s.frame.point.pc ∧ s.frame.point.pc < active.base + active.code.compiled.size at hpc0
    rw [← active.code.end_pc] at hpc0
    exact hpc0
  have hmodEq : active.fn.mod_atom.val = f.mod_atom.val :=
    active.history.run.functionRun.inModule.symm.trans hmodS
  obtain ⟨hfnEq, hbaseEq⟩ := active.placed.unique_at_pc hplaced hmodEq hactivePc hselfPc
  have hfiEq : active.fi.val = fi.val := by
    have h1 := hindexed active.fi.val active.fn active.source
    have h2 := hindexed fi.val f hf
    rw [hfnEq] at h1
    exact h1.symm.trans h2
  have hblkA : active.fn.blocks.val[b]? = some blk := by rw [hfnEq]; exact hblk
  obtain ⟨actual, _, hlow⟩ := active.code.instruction_at hblkA hins
  have hmem : CoreToFullSsa.operand active.code.entry.params.val arg ∈ FullPassSound.Compaction.blockOperands actual :=
    arithRow_operand_mem_blockOperands harg hlow
  have hscope : FullPassSound.Gvn.ReferenceValueInScope active.code arg s.frame.point.pc := by
    have hsc0 := active.code.instruction_reads_scope (hchecks.verified active.source)
      (bounds.instructions active.fn (List.mem_of_getElem? active.source))
      (hchecks.edges active.source) hblkA hins hlow hmem
    have hpcA : s.frame.point.pc = CoreToFullSsa.blockPc active.fn active.base b + pos := by
      rw [hpc, hfnEq, hbaseEq]
    rw [hpcA]
    exact hsc0
  have hentryEq : active.code.entry = eb := by
    have h1 : f.blocks.val.head? = some active.code.entry :=
      (congrArg (fun g : ssa.SsaFunction => g.blocks.val.head?) hfnEq).symm.trans active.code.entryRead
    exact Option.some.inj (h1.symm.trans hentry)
  have hreadA : (CoreToFullSsa.operand active.code.entry.params.val arg).read s.frame.regs = some (.int z) := by
    simpa only [CoreToFullSsa.operand, Operand.read, hentryEq] using hread
  have hgamRun : BeamcCore.Opt.FactsProofs.gamma
      (getP active.table.deref.val arg) (FullPassSound.Fold.factValue (.int z)) :=
    active.known hscope hreadA
  -- Transfer `gamma` through `WeakenedValues run.facts facts`
  have hvfSmall : vf = .SmallInt lo hi := by
    cases vf <;> simp [opt.facts.int_range] at hrg
    obtain ⟨rfl, rfl⟩ := hrg; rfl
  subst hvfSmall
  -- Read `facts.vals[fi]` from `hvf : opt.facts.Facts.val facts fi arg = ok (.SmallInt lo hi)`
  unfold opt.facts.Facts.val at hvf
  obtain ⟨rowF, hrowIdx, hgetF⟩ := (bind_eq_ok _ _ _).mp hvf
  have hrowAt : facts.vals.val[fi.val]? = some rowF := by
    rw [alloc.vec.Vec.index_slice_index] at hrowIdx
    by_cases hlt : fi.val < facts.vals.val.length
    · have hspec := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (alloc.vec.Vec.index_usize_spec facts.vals fi hlt)
      obtain ⟨r, hr, hrEq⟩ := hspec
      cases Result.ok_injective (hrowIdx.symm.trans hr)
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some hrEq.symm
    · simp [alloc.vec.Vec.index_usize, hlt] at hrowIdx
  rw [BeamcCore.Opt.FactsCheckProofs.get_eq] at hgetF
  have hgetEq : getP rowF.val arg = .SmallInt lo hi := by
    simpa only [BeamcProofs.Ssa.deref_val] using Result.ok_injective hgetF
  have hargAtF : rowF.val[arg.val]? = some (.SmallInt lo hi) := by
    unfold getP at hgetEq
    rw [List.getD_eq_getElem?_getD] at hgetEq
    cases h : rowF.val[arg.val]? with
    | none => rw [h] at hgetEq; simp at hgetEq
    | some x => rw [h] at hgetEq; simp at hgetEq; rw [hgetEq]
  have hclaimF : FactValidation.valueClaim facts.vals fi.val arg.val = some (.SmallInt lo hi) := by
    simp only [FactValidation.valueClaim, hrowAt, Option.bind_some, hargAtF]
  rcases weak.2 fi.val arg.val with hsame | hany
  · rw [hclaimF] at hsame
    unfold FactValidation.valueClaim at hsame
    have hstoredFi : run.facts.vals.val[fi.val]? = some active.table := by
      rw [← hfiEq]; exact active.stored
    rw [hstoredFi, Option.bind_some] at hsame
    have hgam' : BeamcCore.Opt.FactsProofs.gamma (.SmallInt lo hi) (.int z) := by
      simpa only [getP, BeamcProofs.Ssa.deref_val, List.getD_eq_getElem?_getD, hsame.symm,
        Option.getD_some, FullPassSound.Fold.factValue] using hgamRun
    exact hgam'
  · rw [hclaimF] at hany; cases hany

end FactRuntimeBridge

end BeamcProofs.Opt.Extracted.UnboxScalar

/-! ### 3. `ProductionOptStage.ofUnboxIntsVerified` & `ProductionOptStage.ofUnboxVerified` -/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands BoxReuseDom)
open BeamcProofs.Opt.Extracted.UnboxScalar
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun FactLive)

/-- **Verified-Entry `opt.unbox.unbox_ints` Production Stage (from `verify_code` + `opt.facts.check`
via `FactStackRuntime.runtime_stack_sound` / `FactRuntime.checked_runtime_history`):**
Directly covers nontrivial `.Branch` interval narrowing (`opt.facts.refine_edge`), dead-edge pruning,
narrow `.UnboxI64` forwarding, and all `.Term`/call/literal facts — with ZERO `hbranchUnref`,
ZERO `hi64Entry`, ZERO `hi64Unbox`, and ZERO `hi64Other` residual premises. -/
theorem ProductionOptStage.ofUnboxIntsVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, updated))
    (hsrc : BeamcProofs.Opt.Extracted.CoreToFullSsa.program p external = some source)
    (htgt : BeamcProofs.Opt.Extracted.CoreToFullSsa.program q external = some target)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
      f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length)
    (usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ b ∈ f.blocks.val,
        (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
        (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length))
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bounds : BeamcProofs.Opt.Extracted.FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hclosed : Fold.FoldExternalEntries p external)
    (hchecks : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      FactSoundness.RuntimeReplayInputs p w facts runtime source) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofUnboxIntsRuntime run hsrc htgt {
    idMatchesIndex := fun _ _ hf => FactSoundness.program_function_indices bounds hwf hf,
    entryParamLenEq, exportArityFi, externalNoMod,
    blocksBound := fun f hf => BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf),
    instrsBound := fun f hf _b hb =>
      Nat.lt_of_le_of_lt
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun blk : ssa.SsaBlock => blk.instrs.val.length) hb))
        (hinstrSumBound f hf),
    valTypesBound, defsUnique, defsInBounds, usesInBounds,
    boxReuseDom := fun f hf =>
      ⟨IntBoxReuseDom.ofVerifyCode (hverify f hf) (hinstrSumBound f hf) (defsUnique f hf)⟩
  } (fun runtime hc edit env => by
    have hfid : edit.analysis.original.id.val = fi.val :=
      FactSoundness.program_function_indices bounds hwf edit.analysis.originalAt
    obtain ⟨pc, hcal⟩ := CoreToFullSsa.programLink_callee_of_function
      (id := edit.analysis.original.id) (by rw [hfid]; exact edit.analysis.originalAt) rfl
    have hpcEq : pc = env.base := by
      rcases env.info.calleeRel edit.analysis.original.id edit.analysis.original pc hcal with
        ⟨_, _, hpc, _⟩ | ⟨hne, _, _⟩
      · exact hpc
      · exact absurd hfid hne
    subst hpcEq
    exact intArithOperandRangeSound_of_runtime_stack bounds hwf hcheck hsrc hclosed
      (hchecks runtime hc) edit.analysis.originalAt env.entryS hcal)

/-- **Verified-Entry `opt.unbox.unbox_ints` Production Stage (from `verify_code` + `opt.facts.check_function`):**
Single-function verified-entry lift from `ssa.verify.verify_code` and `opt.facts.check_function`
(no whole-program worklist required for single-function witnesses). -/
theorem ProductionOptStage.ofUnboxIntsCheckFn {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, updated))
    (hsrc : BeamcProofs.Opt.Extracted.CoreToFullSsa.program p external = some source)
    (htgt : BeamcProofs.Opt.Extracted.CoreToFullSsa.program q external = some target)
    (idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
      f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length)
    (usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ b ∈ f.blocks.val,
        (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
        (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length))
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hcheckFn : ∀ f, p.functions.val[fi.val]? = some f →
      ∃ (defs : alloc.vec.Vec opt.cfg.DefSite) (vals : alloc.vec.Vec witness.ValFact)
        (bits : opt.util.BitSet) (bad bad' : opt.facts.Marks),
        opt.cfg.def_sites f = ok defs ∧
        facts.vals.val[fi.val]? = some vals ∧
        facts.exec.val[fi.val]? = some bits ∧
        bmem facts.accepted fi.val = true ∧
        ExecutableRun f defs.deref vals.deref (fun b => bmem bits b = true) [] ∧
        opt.facts.check_function p fi defs.deref facts bad = ok (false, bad'))
    (hfailInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (pos : Nat) ins fb, f.blocks.val[b]? = some blk →
        blk.instrs.val[pos]? = some ins → BeamcProofs.Opt.Extracted.Bsm.InstrFailBlock ins fb →
        fb.val < f.blocks.val.length)
    (hi64Entry : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ eb pV, f.blocks.val[0]? = some eb → pV ∈ eb.params.val →
        ∀ vf lo hi, opt.facts.Facts.val facts fi pV = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hi64Unbox : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
        ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
        ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) →
          lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val)
    (hi64Other : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
        f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val →
        (∀ d n, ins ≠ .ConstSmall d n) →
        (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
        (∀ d s, ins ≠ .BoxI64 d s) →
        (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
        ∀ d ∈ verifierDestinations ins,
          ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
            opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hbranchUnref : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
        (t1 : ssa.BlockId) (a1 : Specret.Values) (t2 : ssa.BlockId) (a2 : Specret.Values)
        (arm : U32) (target : ssa.BlockId) (args : Specret.Values)
        (defs : alloc.vec.Vec opt.cfg.DefSite) (vals : alloc.vec.Vec witness.ValFact)
        (rf : opt.facts.EdgeRefine),
        opt.cfg.def_sites f = ok defs →
        facts.vals.val[fi.val]? = some vals →
        f.blocks.val[b]? = some blk →
        blk.term = .Branch c t1 a1 t2 a2 →
        ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
         (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
        opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
        rf.feasible = true ∧
        ∀ arg ∈ args.val, ∀ af loR hiR,
          opt.facts.edge_arg_fact rf vals.deref arg = ok af →
          opt.facts.int_range af = ok (some (loR, hiR)) →
          ∃ vfA loA hiA,
            opt.facts.Facts.val facts fi arg = ok vfA ∧
            opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
            loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofUnboxIntsConcrete run hsrc htgt {
    idMatchesIndex, entryParamLenEq, exportArityFi, externalNoMod,
    blocksBound := fun f hf => BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf),
    instrsBound := fun f hf _b hb =>
      Nat.lt_of_le_of_lt
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun blk : ssa.SsaBlock => blk.instrs.val.length) hb))
        (hinstrSumBound f hf),
    valTypesBound, defsUnique, defsInBounds, usesInBounds,
    boxReuseDom := fun f hf =>
      ⟨IntBoxReuseDom.ofVerifyCode (hverify f hf) (hinstrSumBound f hf) (defsUnique f hf)⟩,
    factsInductive := fun f hf => by
      obtain ⟨defs, vals, bits, bad, bad', hdefs, hvals, hbits, hacc, hrun, hcf⟩ := hcheckFn f hf
      exact ⟨IntFactsInductive.ofCheckFunction hf hdefs hvals hbits hacc hrun hcf
        (hfailInBounds f hf) (hi64Entry f hf)
        (fun b blk hblk _ => hi64Unbox f hf b blk hblk)
        (fun b blk ins hblk _ => hi64Other f hf b blk ins hblk)
        (fun b blk c t1 a1 t2 a2 arm target args rf hblk _ =>
          hbranchUnref f hf b blk c t1 a1 t2 a2 arm target args defs vals rf hdefs hvals hblk)⟩
  }

/-- **Verified-Entry Full `opt.unbox.unbox` Production Stage (`ProductionOptStage.ofUnboxVerified`):**
Composes `ProductionOptStage.ofUnboxIntsVerified` (`verify_code` + `opt.facts.check` via
`FactStackRuntime.runtime_stack_sound` — zero `hbranchUnref` / `hi64*` premises) with
`ProductionOptStage.ofUnboxFloatsVerified` (`verify_code` on the post-`unbox_ints` program). -/
theorem ProductionOptStage.ofUnboxVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (sourceLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program p external = some source)
    (targetLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program q external = some target)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f → f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length)
    (usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ b ∈ f.blocks.val,
        (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
        (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length))
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bounds : BeamcProofs.Opt.Extracted.FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hclosed : Fold.FoldExternalEntries p external)
    (hchecks : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      FactSoundness.RuntimeReplayInputs p w facts runtime source)
    (hmid : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∃ mid : FullSsa.Program,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.program stages.ints external = some mid ∧
        UnboxScalar.NoConversion stages.ints fi stages.intFacts ∧
        UnboxScalar.NoSqrt stages.ints fi stages.intFacts ∧
        UnboxScalar.NoTrunc stages.ints fi stages.intFacts ∧
        (∀ (i : Nat) (f : ssa.SsaFunction), stages.ints.functions.val[i]? = some f → f.id.val = i) ∧
        (∀ f eb, stages.ints.functions.val[fi.val]? = some f →
          f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length) ∧
        (∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink stages.ints).exportId m n a = some id →
          id.val = fi.val → ∀ f, stages.ints.functions.val[fi.val]? = some f → a = f.param_types.val.length) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          ∀ n a pc, external f.mod_atom.val n a = .function pc → False) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f → f.val_types.val.length < 2 ^ 31) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          ∀ b ∈ f.blocks.val,
            (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
            (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length)) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)) :
    ProductionOptStage contract source target := by
  obtain ⟨stages⟩ := UnboxScalar.production run
  obtain ⟨mid, hmidLink, hconv, hsqrt, htrunc,
    midId, midEntry, midExport, midExt, midVt, midUniq, midDefB, midUseB, midVer, midSum⟩ := hmid stages
  obtain ⟨_, h1, hf1⟩ := UnboxScalar.float_conv_unchanged hconv stages.conversionRun
  obtain ⟨_, h2, hf2⟩ := UnboxScalar.sqrt_unchanged (by rw [h1, hf1]; exact hsqrt) stages.squareRootRun
  obtain ⟨_, h3, hf3⟩ := UnboxScalar.trunc_unchanged (by rw [h2, hf2, h1, hf1]; exact htrunc) stages.truncRun
  have htrLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program stages.truncated external = some mid := by
    rw [h3, h2, h1]; exact hmidLink
  have hcmp := UnboxScalar.no_comparison_of_projection (fi := fi) (facts := stages.truncFacts) htrLink
  have h4 := (UnboxScalar.float_cmp_unchanged hcmp stages.comparisonRun).2.1
  have heq : stages.compared = stages.ints := h4.trans (h3.trans (h2.trans h1))
  have s1 : ProductionOptStage contract source mid :=
    .ofUnboxIntsVerified stages.intRun sourceLink hmidLink
      entryParamLenEq exportArityFi externalNoMod
      valTypesBound defsUnique defsInBounds usesInBounds hverify hinstrSumBound
      bounds hwf hcheck hclosed hchecks
  have s2 : ProductionOptStage contract mid target :=
    .ofUnboxFloatsVerified stages.floatRun (by rw [heq]; exact hmidLink) targetLink
      (by rw [heq]; exact midId) (by rw [heq]; exact midEntry)
      (by rw [heq]; exact midExport) (by rw [heq]; exact midExt)
      (by rw [heq]; exact midVt) (by rw [heq]; exact midUniq)
      (by rw [heq]; exact midDefB) (by rw [heq]; exact midUseB)
      (by rw [heq]; exact midVer) (by rw [heq]; exact midSum)
  exact ⟨fun runtime hc => (ProductionPipeline.single s1 |>.append (ProductionPipeline.single s2)).sound runtime hc⟩

end BeamcProofs.Opt.FullPassSound
