/-
  End-to-end non-vacuous kernel witness (`0 native_decide`, `0 cbv`, `0 sorry`) for
  `ProductionOptStage.ofUnboxFloatsConcrete`:

  Constructs a concrete 2-block float-phi CoreSSA program `floatPhiProg`:
  - `blk0`: `params = []`, `instrs = [.ConstFloatBits 0#u32 4607182418800017408#u64]`,
            `term = .Jump 1#u32 [0#u32]`
  - `blk1`: `params = [1#u32]`, `instrs = []`, `term = .Return [1#u32]`
  - `val_types = [.Term, .Term]`

  Proves purely in the Lean kernel (zero `cbv`, zero `native_decide`, zero `sorry`) that:
  1. `opt.unbox.unbox_floats floatPhiProg 0#usize emptyFacts = ok (1#u32, floatPhiTargetProg, emptyFacts)`
     (a nontrivial rewrite with `count = 1#u32`: `blk0` emits `.ConstFloatBits 2#u32 ...` and
      jumps with `[2#u32]`; `blk1` receives raw `.F64` parameter `3#u32` and boxes it into `1#u32`);
  2. `CoreToFullSsa.program floatPhiProg noExternal = some floatPhiSource` and
     `CoreToFullSsa.program floatPhiTargetProg noExternal = some floatPhiTarget`;
  3. `UnboxFloatsProgramWf floatPhiProg 0#usize noExternal`;
  4. `ProductionOptStage.ofUnboxFloatsConcrete` produces a full `ProductionOptStage contract
     floatPhiSource floatPhiTarget` (finite `Refines` + `InfiniteTraceRefinesAt` +
     `PreemptionCertificate` + `StageBoundary`) with ZERO manual callbacks.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsDriver

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

/-! ### 1. Concrete 2-block float-phi source and target programs -/

def oneFloatBits : U64 := 4607182418800017408#u64

def floatPhiBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstFloatBits 0#u32 oneFloatBits] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
}

def floatPhiBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def floatPhiFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatPhiBlk0, floatPhiBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
}

def floatPhiProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [floatPhiFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

def floatPhiTargetBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstFloatBits 0#u32 oneFloatBits, .ConstFloatBits 2#u32 oneFloatBits] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [2#u32] (by scalar_tac))
}

def floatPhiTargetBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from [
    .Prim (alloc.vec.Vec.from [1#u32] (by scalar_tac)) .FloatBox
      (alloc.vec.Vec.from [3#u32] (by scalar_tac)) none
  ] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def floatPhiTargetFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatPhiTargetBlk0, floatPhiTargetBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term, .F64, .F64] (by scalar_tac)
}

def floatPhiTargetProg : ssa.SsaProgram :=
  { floatPhiProg with functions := alloc.vec.Vec.from [floatPhiTargetFn] (by scalar_tac) }

def initFacts : opt.facts.Facts := {
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any] (by scalar_tac)] (by scalar_tac)
  rets := alloc.vec.Vec.from ([] : List (alloc.vec.Vec witness.ValFact)) (by scalar_tac)
  exec := alloc.vec.Vec.from ([] : List opt.util.BitSet) (by scalar_tac)
  accepted := { words := alloc.vec.Vec.from ([] : List U64) (by scalar_tac) }
}

def nextFacts : opt.facts.Facts := {
  initFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float, .Float] (by scalar_tac)] (by scalar_tac)
}

def noExternal : Exports := fun _ _ _ => .undefined

/-! ### 2. Small pure-Lean kernel evaluation lemmas (zero `cbv`, zero `native_decide`) -/

private theorem k_vec_deref_mut {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.deref_mut (alloc.vec.Vec.from l h) =
      (Slice.from l h, fun s => alloc.vec.Vec.from s.val s.property) := by
  apply Prod.ext
  · simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.from]
  · funext s; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.deref_mut]; rfl

private theorem k_vec_clone {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (hcl : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

private theorem k_defsite_eq_undef :
    opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
  unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq opt.cfg.DefSite.read_discriminant
  simp

private theorem k_slice_val_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by simp

private theorem k_vec_val_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).val = l := by simp

private theorem k_fkind_ne_lit_no :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      (.Lit oneFloatBits) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (2#isize = 0#isize) by scalar_tac]

private theorem k_fkind_ne_param_no :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      .Param .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (3#isize = 0#isize) by scalar_tac]

private theorem k_fkind_eq_lit_param :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq (.Lit oneFloatBits) .Param = ok false := by
  unfold opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (2#isize = 3#isize) by scalar_tac]

private theorem k_fkind_eq_param_param :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq .Param .Param = ok true := by
  unfold opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp

private theorem k_vec_is_empty_cons {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.is_empty (alloc.vec.Vec.from (a :: l) h) = ok false := by
  simp [alloc.vec.Vec.is_empty]
private theorem k_vec_len0 {α : Type} (h : ([] : List α).length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from ([] : List α) h) = 0#usize := by
  apply UScalar.eq_of_val_eq; rfl
private theorem k_vec_len1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a] h) = 1#usize := by
  apply UScalar.eq_of_val_eq; rfl
private theorem k_vec_len2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b] h) = 2#usize := by
  apply UScalar.eq_of_val_eq; rfl
private theorem k_vec_len3 {α : Type} (a b c : α) (h : [a, b, c].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c] h) = 3#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_push {α : Type} (l : List α) (h : l.length ≤ Usize.max) (x : α)
    (h' : (l ++ [x]).length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from l h) x = ok (alloc.vec.Vec.from (l ++ [x]) h') := by
  have hlt : l.length < Usize.max := by simp at h'; omega
  have hs := alloc.vec.Vec.push_spec (alloc.vec.Vec.from l h) x (by simpa using hlt)
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa using hval

private theorem k_prod_cases {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    uncurry f (a, b) = f a b := rfl

private theorem k_let_pair {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem k_vec_idx_mut {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (n : Nat) (hn : i.val = n) (hi : n < l.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.from l h) i =
      ok (l[n]'hi, fun x => alloc.vec.Vec.from (l.set n x) (by simpa using h)) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have hget : (alloc.vec.Vec.from l h)[i.val]? = some (l[n]'hi) := by
    simp [hn, List.getElem?_eq_getElem hi]
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hget]
  funext x; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.set_val_eq, hn]
private theorem h_len0 {α : Type} : ([] : List α).length ≤ Usize.max := by scalar_tac
private theorem h_len1 {α : Type} (a : α) : [a].length ≤ Usize.max := by scalar_tac
private theorem h_len2 {α : Type} (a b : α) : [a, b].length ≤ Usize.max := by scalar_tac
private theorem h_len3 {α : Type} (a b c : α) : [a, b, c].length ≤ Usize.max := by scalar_tac
private theorem h_len4 {α : Type} (a b c d : α) : [a, b, c, d].length ≤ Usize.max := by scalar_tac
private theorem k_vec_push0 {α : Type} (h : ([] : List α).length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from ([] : List α) h) x =
      ok (alloc.vec.Vec.from [x] (h_len1 x)) :=
  k_vec_push [] h x (h_len1 x)
private theorem k_vec_push1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a] h) x =
      ok (alloc.vec.Vec.from [a, x] (h_len2 a x)) :=
  k_vec_push [a] h x (h_len2 a x)
private theorem k_vec_push2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b] h) x =
      ok (alloc.vec.Vec.from [a, b, x] (h_len3 a b x)) :=
  k_vec_push [a, b] h x (h_len3 a b x)
private theorem k_vec_push3 {α : Type} (a b c : α) (h : [a, b, c].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b, c] h) x =
      ok (alloc.vec.Vec.from [a, b, c, x] (h_len4 a b c x)) :=
  k_vec_push [a, b, c] h x (h_len4 a b c x)

private theorem k_vec_idx0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: l) h) 0#usize = ok a := by
  rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize]

private theorem k_vec_idx1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: l) h) 1#usize = ok b := by
  rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize]

private theorem k_vec_idx2 {α : Type} (a b c : α) (l : List α) (h : (a :: b :: c :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: l) h) 2#usize = ok c := by
  rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize]

private theorem k_vec_idx_mut0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: l) h) 0#usize =
      ok (a, fun x => alloc.vec.Vec.from (x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: l) h 0#usize 0 rfl (by simp)

private theorem k_vec_idx_mut1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: l) h) 1#usize =
      ok (b, fun x => alloc.vec.Vec.from (a :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: b :: l) h 1#usize 1 rfl (by simp)

private theorem k_vec_idx_mut2 {α : Type} (a b c : α) (l : List α) (h : (a :: b :: c :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: l) h) 2#usize =
      ok (c, fun x => alloc.vec.Vec.from (a :: b :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: b :: c :: l) h 2#usize 2 rfl (by simp)

private theorem k_vec_resize {α : Type} (inst : core.clone.Clone α) (n : Usize) (v : α)
    (hclone : inst.clone v = ok v)
    (h : (List.replicate n.val v).length ≤ Usize.max) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) h) := by
  have hs := alloc.vec.Vec.resize_spec inst (alloc.vec.Vec.new α) n v hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval

private theorem k_vec_resize_zero {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α) (x : α)
    (hclone : inst.clone x = ok x) :
    alloc.vec.Vec.resize inst v 0#usize x =
      ok (alloc.vec.Vec.from ([] : List α) h_len0) := by
  have hs := alloc.vec.Vec.resize_spec inst v 0#usize x hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval
private theorem k_vec_resize_one {α : Type} (inst : core.clone.Clone α) (h : ([] : List α).length ≤ Usize.max) (x : α)
    (hclone : inst.clone x = ok x) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.from ([] : List α) h) 1#usize x =
      ok (alloc.vec.Vec.from [x] (h_len1 x)) := by
  have hs := alloc.vec.Vec.resize_spec inst (alloc.vec.Vec.from ([] : List α) h) 1#usize x hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval

private theorem k_vec_resize0 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 0#usize v =
      ok (alloc.vec.Vec.from ([] : List α) h_len0) :=
  k_vec_resize inst 0#usize v hclone h_len0

private theorem k_vec_resize1 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 1#usize v =
      ok (alloc.vec.Vec.from [v] (h_len1 v)) :=
  k_vec_resize inst 1#usize v hclone (h_len1 v)

private theorem k_vec_resize2 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 2#usize v =
      ok (alloc.vec.Vec.from [v, v] (h_len2 v v)) :=
  k_vec_resize inst 2#usize v hclone (h_len2 v v)

private theorem k_vec_resize3 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 3#usize v =
      ok (alloc.vec.Vec.from [v, v, v] (h_len3 v v v)) :=
  k_vec_resize inst 3#usize v hclone (h_len3 v v v)

private theorem k_add_usize (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  have hlt : a.val + b.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

private theorem k_add_u32 (a b c : U32) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  have hlt : a.val + b.val ≤ UScalar.max UScalarTy.U32 := by scalar_tac
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

private theorem k_sub_u32 (a b c : U32) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.sub_spec (x := a) (y := b) h)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

private theorem k_vec_new {α : Type} :
    alloc.vec.Vec.new α = alloc.vec.Vec.from ([] : List α) h_len0 := by
  apply alloc.vec.Vec.ext; rfl

private theorem k_vec_with_capacity {α : Type} (n : Usize) :
    alloc.vec.Vec.with_capacity α n = alloc.vec.Vec.from ([] : List α) h_len0 := by
  apply alloc.vec.Vec.ext; rfl

private theorem k_cast_u32_usize (a : U32) (b : Usize) (h : a.val = b.val) :
    UScalar.cast .Usize a = b := by
  apply UScalar.eq_of_val_eq; simpa [BeamcProofs.Ssa.cast_usize] using h

private theorem k_cast_usize_u32 (a : Usize) (b : U32) (h : a.val = b.val) :
    UScalar.cast .U32 a = b := by
  apply UScalar.eq_of_val_eq
  simp [h]

private theorem k_slice_get0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: l) h)) 0#usize = ok (some a) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    BeamcProofs.Ssa.deref_val]

/-! ### 3. Pure-Lean kernel evaluation of `opt.unbox.unbox_floats floatPhiProg 0#usize emptyFacts` -/

private def expectedDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from [.Instr 0#u32 0#u32, .Param 1#u32 0#u32] (by scalar_tac)

private theorem k_def_sites :
    opt.cfg.def_sites floatPhiFn = ok expectedDefs := by
  unfold opt.cfg.def_sites
  simp only [floatPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatPhiBlk0]
  -- params loop (0 params)
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- instrs loop (1 instr: ConstFloatBits 0)
  unfold opt.cfg.def_sites_loop0_loop1
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_defs, k_vec_new, k_vec_resize_zero ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0]
  unfold opt.cfg.def_sites_loop0_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.cfg.set_def, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len2,
    show ¬ (0#usize ≥ 2#usize) by decide, k_vec_idx_mut0, k_defsite_eq_undef, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases, lift]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatPhiBlk1]
  -- params loop (1 param: 1#u32)
  rw [loop.eq_1]
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2,
    show ¬ (1#usize ≥ 2#usize) by decide, k_vec_idx_mut1, k_defsite_eq_undef, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- instrs loop (0 instrs)
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  -- done (b = 2)
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def expectedInEdges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  alloc.vec.Vec.from [
    alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac),
    alloc.vec.Vec.from [(0#u32, opt.ir.ARM_JUMP)] (by scalar_tac)
  ] (by scalar_tac)

private theorem k_in_edges :
    opt.rewrite.in_edges floatPhiFn = ok expectedInEdges := by
  unfold opt.rewrite.in_edges
  simp only [floatPhiFn, k_vec_len2, k_vec_with_capacity]
  -- loop0: 2 empty vecs
  unfold opt.rewrite.in_edges_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_new, k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop1: b = 0, b = 1
  unfold opt.rewrite.in_edges_loop1
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatPhiBlk0, opt.ir.term_arms, k_vec_new,
    k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl, k_vec_push0]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2, show (1#usize < 2#usize) by decide,
    k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatPhiBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def expectedKinds : Kinds :=
  alloc.vec.Vec.from [.Lit oneFloatBits, .Param] (by scalar_tac)

private theorem k_sub_usize (a b c : Usize) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.sub_spec (x := a) (y := b) h)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

private theorem k_div_usize (a b c : Usize) (hb : b.val ≠ 0) (heq : a.val / b.val = c.val) :
    a / b = ok c := by
  obtain ⟨out, hout, hval⟩ := UScalar.div_spec (x := a) (y := b) hb
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

private def expectedSuccs : alloc.vec.Vec (alloc.vec.Vec U32) :=
  alloc.vec.Vec.from [
    alloc.vec.Vec.from [1#u32] (by scalar_tac),
    alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
  ] (by scalar_tac)

private theorem k_all_succs : opt.cfg.all_succs floatPhiFn = ok expectedSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [floatPhiFn, k_vec_len2, k_vec_with_capacity]
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.all_succs_loop.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list, k_add_u32 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len2, k_cast_usize_u32 2#usize 2#u32 rfl,
    k_vec_idx0, floatPhiBlk0, k_vec_new, k_vec_push0]
  unfold opt.cfg.push_block_succs_loop
  rw [loop.eq_1]
  simp only [opt.cfg.push_block_succs_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_side_exit, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, opt.cfg.push_term_succs, opt.cfg.Dedup.push, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (1#u32 < 2#u32) by decide, k_vec_idx1,
    show (opt.cfg.NONE != 1#u32) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_vec_push0]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_add_u32 1#u32 1#u32 2#u32 rfl, bind_ok,
    show ¬ (2#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx1, floatPhiBlk1, k_vec_new]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, k_vec_push1, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_stack_new {T : Type} (inst : core.marker.Copy T) :
    opt.util.Stack.new inst = ok { items := alloc.vec.Vec.from ([] : List T) h_len0, len := 0#usize } := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push0 {T : Type} (inst : core.marker.Copy T) (x : T) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from ([] : List T) h_len0, len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (h_len1 x), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_vec_push0, bind_ok,
    k_add_usize 0#usize 1#usize 1#usize rfl]

private theorem k_stack_push1 {T : Type} (inst : core.marker.Copy T) (a x : T) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from [a] (h_len1 a), len := 1#usize } x =
      ok { items := alloc.vec.Vec.from [a, x] (h_len2 a x), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, k_vec_push1, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]

private theorem k_slice_idx0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    Slice.index_usize (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: l) h)) 0#usize = ok a := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val]

private theorem k_slice_idx1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    Slice.index_usize (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: b :: l) h)) 1#usize = ok b := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val]
private theorem k_slice_len1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) :
    Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.from [a] h)) = 1#usize := by
  apply UScalar.eq_of_val_eq; simp [BeamcProofs.Ssa.deref_val]
private theorem k_slice_len2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) :
    Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.from [a, b] h)) = 2#usize := by
  apply UScalar.eq_of_val_eq; simp [BeamcProofs.Ssa.deref_val]

private theorem k_post_order :
    opt.cfg.post_order expectedSuccs.deref = ok (alloc.vec.Vec.from [1#u32, 0#u32] (h_len2 _ _)) := by
  obtain ⟨v0, hv0, hv0Mem⟩ := BeamcCore.Opt.InterfProofs.new_spec 2#usize
  obtain ⟨v1, hv1, hv1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec v0 0#usize
  obtain ⟨v2, hv2, hv2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec v1 1#usize
  have hv0_0 : BeamcCore.Opt.InterfProofs.bmem v0 0 = false := hv0Mem 0
  have hv1_1 : BeamcCore.Opt.InterfProofs.bmem v1 1 = false := by rw [hv1Mem]; simp [hv0Mem 1]
  unfold opt.cfg.post_order expectedSuccs
  simp only [k_slice_len2, k_vec_with_capacity, hv0, bind_ok, show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_stack_new]
  -- BitSet.insert v0 0 = ok (true, v1)
  have hins0 : opt.util.BitSet.insert v0 0#usize = ok (true, v1) := by
    simpa [hv0_0] using hv1
  rw [hins0, bind_ok]
  simp only [k_prod_cases, k_stack_push0, bind_ok]
  unfold opt.cfg.post_order_loop
  -- iter 1: top = (0, 0), succ 0 = 1 -> push (1, 0), update top to (0, 1)
  rw [loop.eq_1]
  simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty, show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, opt.util.Stack.top_mut,
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, k_vec_len1,
    show (0#usize < 1#usize) by decide, k_add_u32 0#u32 1#u32 1#u32 rfl, k_vec_idx0,
    k_cast_u32_usize 1#u32 1#usize rfl]
  have hins1 : opt.util.BitSet.insert v1 1#usize = ok (true, v2) := by
    simpa [hv1_1] using hv2
  rw [hins1, bind_ok]
  simp only [k_prod_cases, ↓reduceIte, k_stack_push1, bind_ok]
  -- iter 2: top = (1, 0), succs[1] = [] -> push 1 to post, pop
  rw [loop.eq_1]
  simp only [show ¬ (2#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx1, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, k_vec_push0, opt.util.Stack.take, k_vec_idx1]
  -- iter 3: top = (0, 1), len succs[0] = 1 -> push 0 to post, pop
  rw [loop.eq_1]
  simp only [show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx0, k_vec_len1, show ¬ (1#usize < 1#usize) by decide, k_vec_push1, k_vec_idx0]
  -- iter 4: empty -> done [1, 0]
  rw [loop.eq_1]
  simp only [
    decide_true, ↓reduceIte, bind_ok]

private def expectedCfg : opt.cfg.Cfg := {
  succs := expectedSuccs
  preds := alloc.vec.Vec.from [
    alloc.vec.Vec.from ([] : List U32) h_len0,
    alloc.vec.Vec.from [0#u32] (h_len1 _)
  ] (h_len2 _ _)
  rpo := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  rpo_index := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  idom := alloc.vec.Vec.from [0#u32, 0#u32] (h_len2 _ _)
  dom_pre := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  dom_last := alloc.vec.Vec.from [1#u32, 1#u32] (h_len2 _ _)
}

private theorem k_cfg_build_eq : opt.cfg.build floatPhiFn = ok expectedCfg := by
  unfold opt.cfg.build
  rw [k_all_succs, bind_ok]
  unfold opt.cfg.build_graph expectedSuccs
  simp only [k_vec_len2]
  rw [k_vec_resize2 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop0: indeg = [0, 1]
  unfold opt.cfg.build_graph_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop0_loop0.body, k_vec_idx0, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [k_vec_idx1, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_with_capacity]
  -- loop1: preds = [[], []]
  unfold opt.cfg.build_graph_loop1
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_vec_with_capacity, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_push1,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop2: preds = [[], [0]]
  unfold opt.cfg.build_graph_loop2
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop2.body, show (0#usize < 2#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop2_loop0.body, k_vec_idx0, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [k_vec_idx1, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- post_order + reverse_in_place
  have hpo : opt.cfg.post_order (alloc.vec.Vec.from [
      alloc.vec.Vec.from [1#u32] (h_len1 _),
      alloc.vec.Vec.from ([] : List U32) h_len0] (h_len2 _ _)).deref =
      ok (alloc.vec.Vec.from [1#u32, 0#u32] (h_len2 _ _)) := k_post_order
  rw [hpo, bind_ok]
  -- reverse_in_place [1, 0] -> [0, 1]
  have hrev : opt.cfg.reverse_in_place (Slice.from [1#u32, 0#u32] (h_len2 _ _)) =
      ok (Slice.from [0#u32, 1#u32] (h_len2 _ _)) := by
    unfold opt.cfg.reverse_in_place
    have hlen : Slice.len (Slice.from [1#u32, 0#u32] (h_len2 _ _)) = 2#usize := by
      apply UScalar.eq_of_val_eq; rfl
    simp only [hlen]
    unfold opt.cfg.reverse_in_place_loop
    rw [loop.eq_1]
    simp only [opt.cfg.reverse_in_place_loop.body, k_div_usize 2#usize 2#usize 1#usize (by decide) rfl,
      bind_ok, show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
      k_sub_usize 1#usize 0#usize 1#usize (by decide) rfl]
    have hsw : core.slice.Slice.swap (Slice.from [1#u32, 0#u32] (h_len2 _ _)) 0#usize 1#usize =
        ok (Slice.from [0#u32, 1#u32] (h_len2 _ _)) := by
      unfold core.slice.Slice.swap
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.update]
    rw [hsw, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
    simp only [bind_ok]
    rw [loop.eq_1]
    simp only [
      bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  simp only [k_vec_deref_mut, bind_ok, k_prod_cases, hrev, k_slice_val_from]
  -- rpo_index resize
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  -- loop3: rpo_index = [0, 1]
  unfold opt.cfg.build_graph_loop3
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop3.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_prod_cases,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- idom already resized & initialized above
  -- loop4: idom = [0, 0]
  unfold opt.cfg.build_graph_loop4
  -- pass 1 (changed = true)
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4.body, ↓reduceIte]
  unfold opt.cfg.build_graph_loop4_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4_loop0.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl]
  unfold opt.cfg.build_graph_loop4_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, k_vec_idx1, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- pass 2 (changed = true, converges to changed = false)
  rw [loop.eq_1]
  simp only [↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show (0#u32 != 0#u32) = false by decide, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- pass 3 (changed = false -> done)
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  -- kid_start resize (3)
  rw [k_vec_resize3 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop5: kid_start = [0, 1, 0]
  unfold opt.cfg.build_graph_loop5
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop5.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_add_usize 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop6: kid_start = [0, 1, 1]
  unfold opt.cfg.build_graph_loop6
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop6.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_add_u32 1#u32 0#u32 1#u32 rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_add_u32 0#u32 1#u32 1#u32 rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop7: indeg2 = [0, 1]
  unfold opt.cfg.build_graph_loop7
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop7.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_idx_mut0, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx2, k_cast_u32_usize 1#u32 1#usize rfl]
  -- kids resize (1)
  rw [k_vec_resize1 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop8: kids = [1]
  unfold opt.cfg.build_graph_loop8
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop8.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0, k_vec_idx_mut0, k_prod_cases,
    k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- dom_pre already resized above; n > 0
  simp only [k_stack_new, bind_ok, 
    k_stack_push0]
  -- loop9: DFS Euler tour of dom tree (0 -> 1)
  unfold opt.cfg.build_graph_loop9
  -- iter 1: (0, 0), lo=0, hi=1 -> push (1, 0), dom_pre[1]=1, counter=2
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty, show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, opt.util.Stack.top_mut,
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx1, k_add_u32 0#u32 0#u32 0#u32 rfl,
    show (0#u32 < 1#u32) by decide, k_add_u32 0#u32 1#u32 1#u32 rfl,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_add_u32 1#u32 1#u32 2#u32 rfl, k_stack_push1]
  -- iter 2: (1, 0), lo=1, hi=1 -> dom_last[1]=1, pop
  rw [loop.eq_1]
  simp only [show ¬ (2#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_vec_idx2, k_add_u32 1#u32 0#u32 1#u32 rfl,
    show ¬ (1#u32 < 1#u32) by decide, k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl,
    opt.util.Stack.take]
  -- iter 3: (0, 1), lo=0, hi=1 -> dom_last[0]=1, pop
  rw [loop.eq_1]
  simp only [show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx1, k_add_u32 0#u32 1#u32 1#u32 rfl,
    show ¬ (1#u32 < 1#u32) by decide, k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl]
  -- iter 4: empty -> done
  rw [loop.eq_1]
  simp only [
    decide_true, ↓reduceIte, bind_ok, k_prod_cases]
  rfl

private theorem k_cfg_build : ∃ cfg, opt.cfg.build floatPhiFn = ok cfg :=
  ⟨expectedCfg, k_cfg_build_eq⟩

private theorem k_float_kinds_exists :
    ∃ cf, opt.unbox.float_kinds floatPhiFn floatPhiProg.literals.deref = ok (expectedKinds, cf) ∧
      opt.util.BitSet.contains cf 0#usize = ok true ∧
      opt.util.BitSet.contains cf 1#usize = ok true := by
  obtain ⟨blank, hblank, _⟩ := BeamcCore.Opt.InterfProofs.new_spec 2#usize
  obtain ⟨cf1, hcf1, hcf1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec blank 0#usize
  obtain ⟨cf2, hcf2, hcf2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec cf1 1#usize
  have hc0 : opt.util.BitSet.contains cf2 0#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : BeamcCore.Opt.InterfProofs.bmem cf1 0 = true := by rw [hcf1Mem]; simp
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 0 = true := by rw [hcf2Mem]; simp [h1]
    simpa using congrArg Result.ok h2
  have hc1 : opt.util.BitSet.contains cf2 1#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 1 = true := by rw [hcf2Mem]; simp
    simpa using congrArg Result.ok h2
  refine ⟨cf2, ?_, hc0, hc1⟩
  unfold opt.unbox.float_kinds
  rw [k_def_sites, bind_ok, k_in_edges, bind_ok, k_cfg_build_eq, bind_ok]
  simp only [floatPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.unbox.FKind.Insts.CoreCloneClone .No rfl, bind_ok]
  -- loop0: classify 0 (.Lit oneFloatBits) and 1 (.Param)
  unfold opt.unbox.float_kinds_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, ssa.ValType.Insts.CoreCmpPartialEqValType.eq, decide_true, expectedDefs,
    k_cast_u32_usize 0#u32 0#usize rfl, floatPhiBlk0, lift,
    k_vec_idx_mut0, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [↓reduceIte,
    k_vec_idx1, bind_ok, decide_true, expectedInEdges,
    opt.cfg.Cfg.reachable, expectedCfg, k_vec_len2, show (1#usize < 2#usize) by decide,
    show (1#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show (1#u32 != 0#u32) by decide, 
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_is_empty_cons, Bool.false_eq_true,
    k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new + loop1
  rw [hblank, bind_ok]
  unfold opt.unbox.float_kinds_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_fkind_ne_lit_no, hcf1, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_fkind_ne_param_no, hcf2, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: 1 fixpoint pass, nothing removed!
  unfold opt.unbox.float_kinds_loop2
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2.body, ↓reduceIte]
  unfold opt.unbox.float_kinds_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_fkind_eq_lit_param, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_prod_cases]
  unfold opt.unbox.float_kinds_loop2_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, opt.rewrite.edge_arg, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    opt.ir.arm_args, hc0, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rfl

private theorem k_push_val_2 :
    opt.facts.Facts.push_val initFacts 0#usize .Float =
      ok { initFacts with vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float] (h_len3 _ _ _)] (h_len1 _) } := by
  unfold opt.facts.Facts.push_val initFacts
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_push2]

private theorem k_push_val_3 :
    opt.facts.Facts.push_val
      { initFacts with vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float] (h_len3 _ _ _)] (h_len1 _) }
      0#usize .Float = ok nextFacts := by
  unfold opt.facts.Facts.push_val nextFacts initFacts
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_push3]

theorem floatPhi_unbox_run :
    opt.unbox.unbox_floats floatPhiProg 0#usize initFacts =
      ok (1#u32, floatPhiTargetProg, nextFacts) := by
  obtain ⟨cf, hfk, hc0, hc1⟩ := k_float_kinds_exists
  unfold opt.unbox.unbox_floats
  simp only [floatPhiProg, k_vec_idx0, bind_ok]
  rw [k_def_sites, bind_ok]
  have hfk' : opt.unbox.float_kinds floatPhiFn (alloc.vec.Vec.from ([] : List ssa.LitNode) h_len0).deref =
      ok (expectedKinds, cf) := hfk
  rw [hfk', bind_ok]
  simp only [k_prod_cases, floatPhiFn, k_vec_len2]
  -- loop0: finds val 1 is .Param -> true
  unfold opt.unbox.unbox_floats_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, expectedKinds, k_vec_idx0, k_fkind_eq_lit_param,
    Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- shadow resize
  rw [k_vec_resize2 ssa.ValId.Insts.CoreCloneClone core.num.U32.MAX rfl, bind_ok]
  -- loop1: allocate shadows 2#u32 and 3#u32
  unfold opt.unbox.unbox_floats_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_vec_idx_mut0, opt.rewrite.new_val, k_vec_len2,
    lift, k_cast_usize_u32 2#usize 2#u32 rfl, k_vec_push2, k_push_val_2, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_vec_idx_mut0, k_vec_len3,
    k_cast_usize_u32 3#usize 3#u32 rfl, k_vec_push3, k_push_val_3, k_prod_cases,
    k_vec_idx_mut1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len2]
  -- loop2: rewrite blk0 and blk1
  unfold opt.unbox.unbox_floats_loop2
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, k_vec_idx0, bind_ok, k_prod_cases, floatPhiBlk0, core.mem.replace, k_vec_len1,
    k_add_usize 1#usize 2#usize 3#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_floats_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_floats_loop2_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop1.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.ValId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, opt.ir.instr_defs,
    k_vec_new, k_vec_push0, k_vec_push1,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 2#usize) by decide, hc0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, k_vec_idx1, bind_ok, floatPhiBlk1, k_vec_len0, k_vec_len1,
    k_add_usize 0#usize 2#usize 2#usize rfl, k_vec_new, k_prod_cases,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  rw [loop.eq_1]
  simp only [show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide,
    hc1, k_vec_idx1, k_fkind_eq_param_param, opt.unbox.singleton, k_vec_with_capacity,
    k_vec_resize_one ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0, 
    k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- loop2 done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  -- loop3: blankMasks = [[], [false]]
  unfold opt.unbox.unbox_floats_loop3
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop3.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: masks = [[], [true]]
  unfold opt.unbox.unbox_floats_loop4
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop4.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_fkind_eq_lit_param, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param, expectedDefs, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut1, k_vec_idx_mut0,
    k_vec_len1, show (0#usize < 1#usize) by decide, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop5: remap blk0's .Jump 1 [0] -> .Jump 1 [2]
  unfold opt.unbox.unbox_floats_loop5
  -- b = 0: .Jump 1 [0] -> .Jump 1 [2]
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop5.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, bind_ok, k_prod_cases, opt.unbox.remap_terminator, opt.ir.term_arms,
    k_vec_new, k_vec_push0]
  unfold opt.unbox.remap_terminator_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_terminator_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.ir.arm_args_mut, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_slice_idx1, opt.unbox.remap_args, 
    k_vec_with_capacity]
  unfold opt.unbox.remap_args_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_args_loop.body, k_slice_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_push0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  -- b = 1: .Return [1] unchanged
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 4. Concrete `CoreToFullSsa.program` lowerings & `UnboxFloatsProgramWf` -/

theorem floatPhi_source_isSome :
    (CoreToFullSsa.program floatPhiProg noExternal).isSome = true := by rfl

theorem floatPhi_source_lower_exists :
    ∃ source, CoreToFullSsa.program floatPhiProg noExternal = some source :=
  Option.isSome_iff_exists.mp floatPhi_source_isSome

def floatPhiSource : Program :=
  (CoreToFullSsa.program floatPhiProg noExternal).get floatPhi_source_isSome

theorem floatPhi_source_lower :
    CoreToFullSsa.program floatPhiProg noExternal = some floatPhiSource := by
  simp [floatPhiSource]

theorem floatPhi_target_isSome :
    (CoreToFullSsa.program floatPhiTargetProg noExternal).isSome = true := by rfl

theorem floatPhi_target_lower_exists :
    ∃ target, CoreToFullSsa.program floatPhiTargetProg noExternal = some target :=
  Option.isSome_iff_exists.mp floatPhi_target_isSome

def floatPhiTarget : Program :=
  (CoreToFullSsa.program floatPhiTargetProg noExternal).get floatPhi_target_isSome

theorem floatPhi_target_lower :
    CoreToFullSsa.program floatPhiTargetProg noExternal = some floatPhiTarget := by
  simp [floatPhiTarget]

theorem floatPhi_wf : UnboxFloatsProgramWf floatPhiProg 0#usize noExternal where
  idMatchesIndex := by
    intro i f hf
    cases i with
    | zero => simp [floatPhiProg] at hf; subst hf; rfl
    | succ i' => simp [floatPhiProg] at hf
  entryParamLenEq := by
    intro f eb hf heb
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at heb; subst heb
    rfl
  exportArityFi := by
    intro m n a id heid _ f hf
    simp [floatPhiProg] at hf; subst hf
    rw [CoreToFullSsa.programLink_exportId] at heid
    simp [floatPhiProg] at heid
    exact heid.2.2.1
  externalNoMod := by
    intro f _ n a pc h
    cases h
  blocksBound := by
    intro f hf; simp [floatPhiProg] at hf; subst hf; decide
  instrsBound := by
    intro f hf b hb
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at hb
    rcases hb with rfl | rfl <;> decide
  valTypesBound := by
    intro f hf; simp [floatPhiProg] at hf; subst hf; decide
  defsUnique := by
    intro f hf; simp [floatPhiProg] at hf; subst hf
    decide
  defsInBounds := by
    intro f hf v hv
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn, floatPhiBlk0, floatPhiBlk1, verifierBlockDefinitions, verifierDestinations] at hv
    rcases hv with rfl | rfl <;> decide
  usesInBounds := by
    intro f hf blk hblk
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at hblk
    rcases hblk with rfl | rfl
    · constructor
      · intro ins hins u hu
        simp [floatPhiBlk0, allInstrOperands] at hins hu
        subst hins; cases hu
      · intro u hu
        simp [floatPhiBlk0, allTermOperands] at hu
        subst hu; decide
    · constructor
      · intro ins hins; simp [floatPhiBlk1] at hins
      · intro u hu
        simp [floatPhiBlk1, allTermOperands] at hu
        subst hu; decide
  noExistingFloatBox := by
    intro f hf blk hblk ins hins
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at hblk
    rcases hblk with rfl | rfl
    · simp [floatPhiBlk0] at hins; subst hins; trivial
    · simp [floatPhiBlk1] at hins

/-! ### 5. End-to-end zero-callback `ProductionOptStage` instantiation -/

/-- Non-vacuous end-to-end `ProductionOptStage` instantiation of `opt.unbox.unbox_floats`
on `floatPhiProg` (`count = 1#u32`), using ZERO manual callbacks, ZERO `cbv`, ZERO `native_decide`. -/
theorem floatPhi_productionOptStage (contract : ProgramPassContract) :
    ProductionOptStage contract floatPhiSource floatPhiTarget :=
  ProductionOptStage.ofUnboxFloatsConcrete
    floatPhi_unbox_run floatPhi_source_lower floatPhi_target_lower floatPhi_wf

end BeamcProofs.Opt.Extracted.Unbox
