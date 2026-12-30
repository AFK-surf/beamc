import BeamcProofs.CertCheck.SegprodLinkWalk

/-!
# The whole-program check's propagation block is the producer's (CALL-PROP-CHECK, P4)

`check_program_cut` reads the block a call's exception check jumps to with `prop_at`, the producer folds the check when
`prop_block` accepts it. `propBlock_of_propAt`: what the first accepts the second does, where the two read one label
table and no label from `nblocks` on is a cut (`cut`).

`prop_block` is a loop over a state (`0` before the `MovRI`, `1` after it in a function with a frame, `2` after the
`FrameExit`, `3` accepted); `Acc s i`: from op `i` in state `s` it accepts. `prop_at` steps over labels with
`past_labels`, which keeps the state (`acc_past`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.PropAtBlock

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind sidx_ok add1_ok spec_iff_ok)

private theorem u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

private theorem sget {α : Type} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  obtain ⟨hl, e⟩ := sidx_ok _ _ _ h
  rw [List.getElem?_eq_getElem hl, e]

private theorem dget {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : Slice.index_usize (alloc.vec.Vec.deref v) i = ok x) : v.val[i.val]? = some x := by
  have hd : (alloc.vec.Vec.deref v).val = v.val := by
    show (Slice.from v.val v.property).val = v.val
    rw [Slice.from_val]
  have h1 := sget h
  rw [hd] at h1
  exact h1

private theorem index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h]

section Block
variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}

/-- One iteration of `prop_block`'s loop. -/
def body (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (x : U8 × Usize × Bool) :
    Result (ControlFlow (U8 × Usize × Bool) U8) :=
  mach_verify.segprod.prop_from_loop.body p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1 p.ri.sp p.ri.ctx
    p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps p.ends p.resolved
    p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret x.1 x.2.1 x.2.2

/-- **From op `i` in state `s` (with `hopped` flag `hp`) the producer accepts the block.** -/
def Acc (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (s : U8) (i : Usize)
    (hp : Bool := false) : Prop :=
  loop (body p mf) (s, i, hp) = ok 3#u8

theorem acc_done {i : Usize} {hp : Bool} : Acc p mf 3#u8 i hp := by
  unfold Acc
  rw [loop.eq_1]
  have : body p mf (3#u8, i, hp) = ok (done 3#u8) := by
    unfold body mach_verify.segprod.prop_from_loop.body
    exact if_neg (by simp)
  rw [this]
  simp only [bind_ok]

/-- An iteration that goes on. -/
theorem acc_cont {s s' : U8} {i i' : Usize} {hp hp' : Bool}
    (h : body p mf (s, i, hp) = ok (cont (s', i', hp'))) (a : Acc p mf s' i' hp') :
    Acc p mf s i hp := by
  unfold Acc at a ⊢
  rw [loop.eq_1, h]
  simp only [bind_ok]
  exact a

private theorem let_step {s : U8} {i i' : Usize} {hp : Bool} (hi : i + 1#usize = ok i') :
    (match (s, i, hp) with
     | (state1, i12, hopped1) => do
       let i13 ← i12 + 1#usize
       ok (cont (state1, i13, hopped1) : ControlFlow (U8 × Usize × Bool) U8)) =
    ok (cont (s, i', hp) : ControlFlow (U8 × Usize × Bool) U8) := by
  show (i + 1#usize >>= fun i13 => ok (cont (s, i13, hp) : ControlFlow (U8 × Usize × Bool) U8)) =
    ok (cont (s, i', hp) : ControlFlow (U8 × Usize × Bool) U8)
  rw [hi]
  simp only [bind_tc_ok]

/-- **A label that is no cut's keeps the state.** -/
theorem acc_label {s : U8} (hs : s < 3#u8) {i i' : Usize} {hp : Bool} (hi : i + 1#usize = ok i') {l : U32}
    (hop : mf.ops.val[i.val]? = some (.Label l)) (hc : mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (a : Acc p mf s i' hp) : Acc p mf s i hp := by
  refine acc_cont ?_ a
  have hlt : i < alloc.vec.Vec.len mf.ops := by
    have := (List.getElem?_eq_some_iff.mp hop).1
    scalar_tac
  have hc' : mach_verify.segprod.cut_of ⟨⟨p.ri.pool, p.ri.falloc, p.ri.args, p.ri.rets, p.ri.s0, p.ri.s1, p.ri.sp,
      p.ri.ctx, p.ri.reds, p.ri.heap, p.ri.cret, p.ri.fs0, p.ri.fs1⟩, p.label_pos, p.cut_of, p.frame, p.steps, p.ends,
      p.resolved, p.resolver_pos, p.last_callind, p.exc_branches⟩ l = ok opt_verify.seg.NONE := hc
  unfold body mach_verify.segprod.prop_from_loop.body
  dsimp only
  rw [if_pos hs, if_pos hlt, index_of hop]
  simp only [bind_ok, hc', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact let_step hi

/-- **The non-value goes into the return register**: next the `FrameExit`, or the `Ret` where there is no frame. -/
theorem acc_mov {i i' : Usize} {hp : Bool} (hi : i + 1#usize = ok i')
    (hop : mf.ops.val[i.val]? = some (.MovRI p.ri.cret abi.TERM_THE_NON_VALUE))
    (a : Acc p mf (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) i' hp) : Acc p mf 0#u8 i hp := by
  refine acc_cont ?_ a
  have hlt : i < alloc.vec.Vec.len mf.ops := by
    have := (List.getElem?_eq_some_iff.mp hop).1
    scalar_tac
  unfold body mach_verify.segprod.prop_from_loop.body
  dsimp only
  rw [if_pos (by simp), if_pos hlt, index_of hop]
  simp only [bind_ok, ↓reduceIte]
  split <;> (simp only [bind_ok]; exact let_step hi)

/-- **A single tail-merged `Jmp`** after `MovRI` follows the label table once. -/
theorem acc_jmp {s : U8} (hs0 : 0#u8 < s) (hs3 : s < 3#u8) {i tgt tgt' : Usize} {l : U32}
    (hop : mf.ops.val[i.val]? = some (.Jmp l))
    (hlp : p.label_pos.val[l.val]? = some tgt)
    (hnp : tgt ≠ mach_verify.segprod.NOPOS) (hne : tgt ≠ i)
    (htlt : tgt < alloc.vec.Vec.len mf.ops) (htgt' : tgt + 1#usize = ok tgt')
    (a : Acc p mf s tgt' true) : Acc p mf s i false := by
  refine acc_cont ?_ a
  have hlt : i < alloc.vec.Vec.len mf.ops := by
    have := (List.getElem?_eq_some_iff.mp hop).1
    scalar_tac
  have hl_lt : (UScalar.cast .Usize l) < alloc.vec.Vec.len p.label_pos := by
    have := (List.getElem?_eq_some_iff.mp hlp).1
    show (UScalar.cast .Usize l : Usize).val < _
    rw [u32_usize]; scalar_tac
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) p.label_pos
      (UScalar.cast .Usize l) = ok tgt := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      u32_usize, hlp]
  unfold body mach_verify.segprod.prop_from_loop.body
  dsimp only
  rw [if_pos hs3, if_pos hlt, index_of hop]
  simp only [bind_ok, lift, hl_lt, ↓reduceIte, hidx, Bool.false_eq_true, hs0,
    bne_iff_ne, ne_eq, hnp, not_false_eq_true, hne, htlt]
  exact let_step htgt'

theorem acc_exit {i i' : Usize} {hp : Bool} (hi : i + 1#usize = ok i') {f : U32} (hf : p.frame = some f)
    (hop : mf.ops.val[i.val]? = some (.FrameExit f)) (a : Acc p mf 2#u8 i' hp) : Acc p mf 1#u8 i hp := by
  refine acc_cont ?_ a
  have hlt : i < alloc.vec.Vec.len mf.ops := by
    have := (List.getElem?_eq_some_iff.mp hop).1
    scalar_tac
  have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 (some f) p.frame = ok true := by
    rw [hf]
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU32,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
  unfold body mach_verify.segprod.prop_from_loop.body
  dsimp only
  rw [if_pos (by simp), if_pos hlt, index_of hop]
  simp only [bind_ok, ↓reduceIte, he]
  exact let_step hi

theorem acc_ret {i i' : Usize} {hp : Bool} (hi : i + 1#usize = ok i') (hop : mf.ops.val[i.val]? = some .Ret) :
    Acc p mf 2#u8 i hp := by
  refine acc_cont (i' := i') (hp' := hp) ?_ acc_done
  have hlt : i < alloc.vec.Vec.len mf.ops := by
    have := (List.getElem?_eq_some_iff.mp hop).1
    scalar_tac
  unfold body mach_verify.segprod.prop_from_loop.body
  dsimp only
  rw [if_pos (by simp), if_pos hlt, index_of hop]
  simp only [bind_ok, ↓reduceIte]
  exact let_step hi

/-- An op's successor is a position: a function's length is one. -/
theorem succ_ok {i : Usize} {op : beamc_core.mach.MachOp} (hop : mf.ops.val[i.val]? = some op) :
    ∃ i', i + 1#usize = ok i' := by
  have h1 := (List.getElem?_eq_some_iff.mp hop).1
  have h2 := mf.ops.property
  have h3 : (1#usize : Usize).val = 1 := by scalar_tac
  have h4 : i.val + (1#usize : Usize).val ≤ Usize.max := by omega
  obtain ⟨i', hi, -⟩ := (spec_iff_ok _ _).1 (Usize.add_spec (x := i) (y := 1#usize) h4)
  exact ⟨i', hi⟩

/-- **`past_labels` keeps the state.** -/
theorem acc_past {nb : Usize}
    (cut : ∀ l : U32, nb.val ≤ l.val → mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE) {s : U8}
    (hs : s < 3#u8) {hp : Bool} {k m : Usize}
    (h : mach_verify.segprod.past_labels (alloc.vec.Vec.deref mf.ops) nb k = ok m) (a : Acc p mf s m hp) :
    Acc p mf s k hp := by
  unfold mach_verify.segprod.past_labels mach_verify.segprod.past_labels_loop at h
  refine loop_ind _ (fun x : Usize => mf.ops.val.length - x.val) (fun x => Acc p mf s x hp → Acc p mf s k hp)
    (fun y => Acc p mf s y hp → Acc p mf s k hp) ?_ k m id h a
  intro x hI
  constructor
  · intro y hy
    unfold mach_verify.segprod.past_labels_loop.body at hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · cases Result.ok_injective hy
        exact hI
    · cases Result.ok_injective hy
      exact hI
  · intro x' hx
    unfold mach_verify.segprod.past_labels_loop.body at hx
    dsimp only at hx
    split at hx
    · obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      split at hx
      · rename_i hbt
        subst hbt
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hop : mf.ops.val[x.val]? = some mo := dget hmo
        have hlt := (List.getElem?_eq_some_iff.mp hop).1
        have ek := add1_ok _ _ hk1
        refine ⟨fun a => ?_, by omega⟩
        unfold mach_verify.segprod.is_plain_label at hb
        cases mo with
        | Label l =>
          dsimp only at hb
          obtain ⟨i, hi, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have hi : UScalar.cast .Usize l = i := Result.ok_injective hi
          have hge : nb.val ≤ l.val := by
            have h1 : i ≥ nb := by simpa using hb
            have h2 : nb.val ≤ i.val := h1
            rw [← hi, u32_usize] at h2
            exact h2
          exact hI (acc_label hs hk1 hop (cut l hge) a)
        | _ => simp at hb
      · simp at hx
    · simp at hx

private theorem isRet {op : beamc_core.mach.MachOp} (h : mach_verify.segprod.is_ret op = ok true) : op = .Ret := by
  unfold mach_verify.segprod.is_ret at h
  cases op <;> simp at h ⊢

private theorem isExit {op : beamc_core.mach.MachOp} {f : U32} (h : mach_verify.segprod.is_exit_of op f = ok true) :
    op = .FrameExit f := by
  unfold mach_verify.segprod.is_exit_of at h
  cases op <;> simp at h ⊢
  exact h

private theorem isMov {op : beamc_core.mach.MachOp} {r : U8} {k : U64}
    (h : mach_verify.segprod.is_mov_value op r k = ok true) : op = .MovRI r k := by
  unfold mach_verify.segprod.is_mov_value at h
  cases op
  case MovRI a imm =>
    dsimp only at h
    split at h
    · rename_i e
      rw [e, of_decide_eq_true (Result.ok_injective h)]
    · cases Result.ok_injective h
  all_goals cases Result.ok_injective h

private theorem jmpTarget_ne {op : beamc_core.mach.MachOp} {jl : U32}
    (h : mach_verify.segprod.jmp_target op = ok jl) (hne : jl ≠ opt_verify.seg.NONE) :
    op = .Jmp jl := by
  unfold mach_verify.segprod.jmp_target at h
  cases op
  case Jmp l =>
    dsimp only at h
    rw [Result.ok_injective h]
  all_goals
    dsimp only at h
    exact absurd (Result.ok_injective h).symm hne

/-- **From an op the whole-program check accepts the block, the producer does too** (`prop_ops`, `prop_from`'s loop).
`frame`: the producer's frame is the function's. -/
theorem acc_of_propOps {labels : Slice Usize} {nb : Usize} {frame : U32} {i7 : Usize}
    (h : mach_verify.segprod.prop_ops (alloc.vec.Vec.deref mf.ops) labels nb p.ri.cret frame i7 = ok true)
    (cut : ∀ l : U32, nb.val ≤ l.val → mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (pos : ∀ (l' : U32) (x : Usize), labels.val[l'.val]? = some x → x.val < mf.ops.val.length →
      p.label_pos.val[l'.val]? = some x)
    (fr : p.frame = if frame = 0#u32 then none else some frame) : Acc p mf 0#u8 i7 false := by
  have tail_ok : ∀ {e : Usize} {hp : Bool},
      (if frame = 0#u32 then
        let i7' := Slice.len (alloc.vec.Vec.deref mf.ops)
        if e < i7' then do let mo2 ← Slice.index_usize (alloc.vec.Vec.deref mf.ops) e; mach_verify.segprod.is_ret mo2
        else ok false
      else
        let i7' := Slice.len (alloc.vec.Vec.deref mf.ops)
        if e >= i7' then ok false
        else do
          let mo2 ← Slice.index_usize (alloc.vec.Vec.deref mf.ops) e
          let b1 ← mach_verify.segprod.is_exit_of mo2 frame
          if b1 then do
            let i8 ← e + 1#usize
            let r ← mach_verify.segprod.past_labels (alloc.vec.Vec.deref mf.ops) nb i8
            let i9 := Slice.len (alloc.vec.Vec.deref mf.ops)
            if r < i9 then do let mo3 ← Slice.index_usize (alloc.vec.Vec.deref mf.ops) r; mach_verify.segprod.is_ret mo3
            else ok false
          else ok false) = ok true →
      Acc p mf (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) e hp := by
    intro e hp htail
    split at htail
    · rename_i h0
      have f0 : p.frame = none := fr.trans (if_pos h0)
      rw [show (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) = 2#u8 by
        simp [f0, core.option.Option.is_some]]
      by_cases he_lt : e < Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos he_lt] at htail
        obtain ⟨mo1, hmo1, htail⟩ := (bind_eq_ok _ _ _).mp htail
        have hope : mf.ops.val[e.val]? = some mo1 := dget hmo1
        rw [isRet htail] at hope
        obtain ⟨e', he'⟩ := succ_ok hope
        exact acc_ret he' hope
      · rw [if_neg he_lt] at htail; cases Result.ok_injective htail
    · rename_i h0
      have f0 : p.frame = some frame := fr.trans (if_neg h0)
      rw [show (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) = 1#u8 by
        simp [f0, core.option.Option.is_some]]
      by_cases he_ge : e >= Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos he_ge] at htail; cases Result.ok_injective htail
      rw [if_neg he_ge] at htail
      obtain ⟨mo1, hmo1, htail⟩ := (bind_eq_ok _ _ _).mp htail
      obtain ⟨b1, hb1, htail⟩ := (bind_eq_ok _ _ _).mp htail
      cases b1
      · rw [if_neg (by simp)] at htail; cases Result.ok_injective htail
      rw [if_pos rfl] at htail
      have hope : mf.ops.val[e.val]? = some mo1 := dget hmo1
      rw [isExit hb1] at hope
      obtain ⟨i11, hi11, htail⟩ := (bind_eq_ok _ _ _).mp htail
      obtain ⟨r, hr, htail⟩ := (bind_eq_ok _ _ _).mp htail
      by_cases hr_lt : r < Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos hr_lt] at htail
        obtain ⟨mo2, hmo2, htail⟩ := (bind_eq_ok _ _ _).mp htail
        have hopr : mf.ops.val[r.val]? = some mo2 := dget hmo2
        rw [isRet htail] at hopr
        obtain ⟨r', hr'⟩ := succ_ok hopr
        exact acc_exit hi11 f0 hope (acc_past cut (by simp) hr (acc_ret hr' hopr))
      · rw [if_neg hr_lt] at htail; cases Result.ok_injective htail
  unfold mach_verify.segprod.prop_ops at h
  obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm_ge : m >= Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos hm_ge] at h; cases Result.ok_injective h
  rw [if_neg hm_ge] at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · rw [if_neg (by simp)] at h; cases Result.ok_injective h
  rw [if_pos rfl] at h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hopm : mf.ops.val[m.val]? = some mo := dget hmo
  rw [isMov hb] at hopm
  refine acc_past cut (by simp) hm (acc_mov hi9 hopm ?_)
  by_cases he0_ge : e0 >= Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos he0_ge] at h; cases Result.ok_injective h
  rw [if_neg he0_ge] at h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jl, hjl, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hne
    have hne' : jl ≠ opt_verify.seg.NONE := by simpa using hne
    have hope0 : mf.ops.val[e0.val]? = some (.Jmp jl) := by rw [dget hmo1, jmpTarget_ne hjl hne']
    obtain ⟨jli, hjli, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨tgt, htgt, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hnp : tgt = mach_verify.segprod.NOPOS
    · rw [if_pos hnp] at h; cases Result.ok_injective h
    rw [if_neg hnp] at h
    by_cases hnetgt : tgt = e0
    · rw [if_pos hnetgt] at h; cases Result.ok_injective h
    rw [if_neg hnetgt] at h
    by_cases htlt : tgt >= Slice.len (alloc.vec.Vec.deref mf.ops)
    · rw [if_pos htlt] at h; cases Result.ok_injective h
    rw [if_neg htlt] at h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
    have hnp' : tgt ≠ mach_verify.segprod.NOPOS := hnp
    have hnetgt' : tgt ≠ e0 := hnetgt
    have htlt' : tgt.val < mf.ops.val.length := by simpa [Slice.len, alloc.vec.Vec.deref] using (Nat.lt_of_not_le htlt)
    have hlbl : labels.val[jl.val]? = some tgt := by
      split at htgt
      · rename_i hlt_l
        obtain ⟨jli2, hjli2, htgt⟩ := (bind_eq_ok _ _ _).mp htgt
        have e1 : UScalar.cast .Usize jl = jli2 := Result.ok_injective hjli2
        have := sget htgt
        rw [← e1, u32_usize] at this
        exact this
      · have e1 := Result.ok_injective htgt
        exact absurd e1.symm hnp'
    have hlp : p.label_pos.val[jl.val]? = some tgt := pos jl tgt hlbl htlt'
    have hs0 : 0#u8 < (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) := by
      split <;> decide
    have hs3 : (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) < 3#u8 := by
      split <;> decide
    have htgt_len : tgt < alloc.vec.Vec.len mf.ops := by scalar_tac
    exact acc_past cut hs3 he0 (acc_jmp hs0 hs3 hope0 hlp hnp' hnetgt' htgt_len hi6 (acc_past cut hs3 he (tail_ok h)))
  · refine acc_past cut (by split <;> decide) he0 ?_
    by_cases h0 : frame = 0#u32
    · rw [if_pos h0] at h
      have f0 : p.frame = none := fr.trans (if_pos h0)
      rw [show (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) = 2#u8 by
        simp [f0, core.option.Option.is_some]]
      by_cases he0_lt : e0 < Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos he0_lt] at h
        have hope0 : mf.ops.val[e0.val]? = some mo1 := dget hmo1
        rw [isRet h] at hope0
        obtain ⟨e', he'⟩ := succ_ok hope0
        exact acc_ret he' hope0
      · rw [if_neg he0_lt] at h; cases Result.ok_injective h
    · rw [if_neg h0] at h
      have f0 : p.frame = some frame := fr.trans (if_neg h0)
      rw [show (if core.option.Option.is_some p.frame = true then 1#u8 else 2#u8) = 1#u8 by
        simp [f0, core.option.Option.is_some]]
      by_cases he0_ge' : e0 >= Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos he0_ge'] at h; cases Result.ok_injective h
      rw [if_neg he0_ge'] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1
      · rw [if_neg (by simp)] at h; cases Result.ok_injective h
      rw [if_pos rfl] at h
      have hope0 : mf.ops.val[e0.val]? = some mo1 := dget hmo1
      rw [isExit hb1] at hope0
      obtain ⟨i11, hi11, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hr_lt : r < Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos hr_lt] at h
        obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
        have hopr : mf.ops.val[r.val]? = some mo2 := dget hmo2
        rw [isRet h] at hopr
        obtain ⟨r', hr'⟩ := succ_ok hopr
        exact acc_exit hi11 f0 hope0 (acc_past cut (by simp) hr (acc_ret hr' hopr))
      · rw [if_neg hr_lt] at h; cases Result.ok_injective h

/-- **The block the whole-program check accepts leaves the frame**, if the function has one. -/
theorem exit_of_propAt {labels : Slice Usize} {nb : Usize} {cret : U8} {frame l : U32}
    (h : mach_verify.segprod.prop_at (alloc.vec.Vec.deref mf.ops) labels nb cret frame l = ok true)
    (h0 : frame ≠ 0#u32) : ∃ k : Nat, mf.ops.val[k]? = some (.FrameExit frame) := by
  unfold mach_verify.segprod.prop_at at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach_verify.segprod.prop_ops at h
  obtain ⟨m, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm_ge : m >= Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos hm_ge] at h; cases Result.ok_injective h
  rw [if_neg hm_ge] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b0
  · rw [if_neg (by simp)] at h; cases Result.ok_injective h
  rw [if_pos rfl] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases he0_ge : e0 >= Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos he0_ge] at h; cases Result.ok_injective h
  rw [if_neg he0_ge] at h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hjl : jl != opt_verify.seg.NONE
  · rw [if_pos hjl] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨tgt, -, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hnp : tgt = mach_verify.segprod.NOPOS
    · rw [if_pos hnp] at h; cases Result.ok_injective h
    rw [if_neg hnp] at h
    by_cases hnetgt : tgt = e0
    · rw [if_pos hnetgt] at h; cases Result.ok_injective h
    rw [if_neg hnetgt] at h
    by_cases htlt : tgt >= Slice.len (alloc.vec.Vec.deref mf.ops)
    · rw [if_pos htlt] at h; cases Result.ok_injective h
    rw [if_neg htlt] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, -, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [if_neg h0] at h
    by_cases he_ge : e >= Slice.len (alloc.vec.Vec.deref mf.ops)
    · rw [if_pos he_ge] at h; cases Result.ok_injective h
    rw [if_neg he_ge] at h
    obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => rw [if_neg (by simp)] at h; cases Result.ok_injective h
    | true => exact ⟨e.val, by rw [dget hmo2, isExit hb]⟩
  · rw [if_neg hjl, if_neg h0] at h
    by_cases he0_ge' : e0 >= Slice.len (alloc.vec.Vec.deref mf.ops)
    · rw [if_pos he0_ge'] at h; cases Result.ok_injective h
    rw [if_neg he0_ge'] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => rw [if_neg (by simp)] at h; cases Result.ok_injective h
    | true => exact ⟨e0.val, by rw [dget hmo1, isExit hb]⟩

/-- **The producer accepts the block the whole-program check accepts.** `pos`: both read the label at one op. `frame`:
the producer's frame is the function's. -/
theorem propBlock_of_propAt {labels : Slice Usize} {nb : Usize} {frame l : U32}
    (h : mach_verify.segprod.prop_at (alloc.vec.Vec.deref mf.ops) labels nb p.ri.cret frame l = ok true)
    (cut : ∀ l : U32, nb.val ≤ l.val → mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (pos : ∀ (l' : U32) (x : Usize), labels.val[l'.val]? = some x → x.val < mf.ops.val.length →
      p.label_pos.val[l'.val]? = some x)
    (fr : p.frame = if frame = 0#u32 then none else some frame) :
    mach_verify.segprod.prop_block p mf l = ok true := by
  unfold mach_verify.segprod.prop_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  rename_i hxl
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨x', hx', h⟩ := (bind_eq_ok _ _ _).mp h
  have e2 : UScalar.cast .Usize l = i2 := Result.ok_injective hi2
  have e5 : UScalar.cast .Usize l = i5 := Result.ok_injective hi5
  rw [← e5, e2, hx] at hx'
  cases Result.ok_injective hx'
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  have acc : Acc p mf 0#u8 i7 false := acc_of_propOps h cut pos fr
  -- `prop_block` reads the label at the same op
  have hxv : labels.val[l.val]? = some x := by
    have := sget hx
    rw [← e2, u32_usize] at this
    exact this
  have hxl' : x.val < mf.ops.val.length := by simpa [Slice.len, alloc.vec.Vec.deref] using hxl
  have hp := pos l x hxv hxl'
  have hlt : (UScalar.cast .Usize l : Usize) < alloc.vec.Vec.len p.label_pos := by
    have h1 := (List.getElem?_eq_some_iff.mp hp).1
    show (UScalar.cast .Usize l : Usize).val < _
    rw [u32_usize]
    simpa using h1
  have hne : x ≠ mach_verify.segprod.NOPOS := by
    rintro rfl
    have h1 := mf.ops.property
    have h2 : mach_verify.segprod.NOPOS.val = Usize.max := by
      unfold mach_verify.segprod.NOPOS core.num.Usize.MAX
      simp
    omega
  have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) p.label_pos
      (UScalar.cast .Usize l) = ok x := index_of (by rw [u32_usize]; exact hp)
  have hl : mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1 p.ri.sp
      p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps p.ends p.resolved
      p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret 0#u8 i7 false = ok 3#u8 := acc
  unfold mach_verify.segprod.prop_block
  simp only [lift, bind_ok]
  rw [if_pos hlt, hget]
  simp only [bind_ok]
  rw [if_neg hne, hi7]
  unfold mach_verify.segprod.prop_from
  simp only [bind_ok, hl, decide_true]

end Block

end BeamcProofs.RouteB.Checker.PropAtBlock
