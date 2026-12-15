/-
L1 (stage 101, Route B): what the certified split's row check `split_chunks_ok` guarantees.

`split_wide_ops_checked` splits each wide instruction into its own rows and accepts the split
only when `split_chunks_ok` holds for them. This file reads that check off the extracted code
(`BeamcCore/LowerRt/StackMap.lean`): on `ok true` the rows are, as SSA rows, exactly a chain of
the original's kind whose operands, read in order, are the original's, with fresh `Term`
temporaries numbered from `n0` and the original's failure edge.
-/
import BeamcCore.LowerRt.StackMap
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Check

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-! ### Small checks -/

theorem same_fail_ok {a b : Option ssa.BlockId} (h : lower_rt.same_fail a b = ok true) : a = b := by
  unfold lower_rt.same_fail at h
  cases a <;> cases b <;> simp_all

theorem valType_ne_term {t : ssa.ValType} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType t ssa.ValType.Term =
      ok r) : r = false → t = .Term := by
  intro hr
  subst hr
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ssa.ValType.Insts.CoreCmpPartialEqValType, ssa.ValType.Insts.CoreCmpPartialEqValType.eq] at h
  cases t <;> simp_all [read_discriminant, ssa.ValType.read_discriminant]

/-- `fresh_terms types n0 count`: exactly `count` entries past `n0`, all `Term`. -/
theorem fresh_terms_ok {types : Slice ssa.ValType} {n0 count : Usize}
    (h : lower_rt.fresh_terms types n0 count = ok true) :
    types.val.length = n0.val + count.val ∧ ∀ i (hi : i < types.val.length), n0.val ≤ i →
      types.val[i] = .Term := by
  unfold lower_rt.fresh_terms at h
  rw [bind_eq_ok] at h
  obtain ⟨n1, hn1, h⟩ := h
  have n1v : n1.val = n0.val + count.val := by
    have := UScalar.add_equiv n0 count; rw [hn1] at this; simp at this; exact this.2.1
  unfold lower_rt.fresh_terms_loop at h
  suffices key : types.val.length = n1.val ∧ ∀ i (hi : i < types.val.length), n0.val ≤ i →
      types.val[i] = .Term from ⟨key.1.trans n1v, key.2⟩
  refine loop_success _
    (fun (p : Bool × Usize) => n0.val ≤ p.2.val ∧
      (p.1 = true → types.val.length = n1.val ∧ ∀ i (hi : i < types.val.length), n0.val ≤ i →
        i < p.2.val → types.val[i] = .Term))
    (fun r => r = true → types.val.length = n1.val ∧ ∀ i (hi : i < types.val.length),
      n0.val ≤ i → types.val[i] = .Term)
    ?_ ?_ _ _ ⟨le_refl _, fun hl => ⟨by simp at hl; scalar_tac, fun i _ lo hi => absurd (lt_of_le_of_lt lo hi) (lt_irrefl _)⟩⟩ h rfl
  · rintro ⟨okc, i⟩ ⟨okn, i'⟩ ⟨lo, inv⟩ step
    dsimp only at lo inv ⊢
    simp only [lower_rt.fresh_terms_loop.body] at step
    split at step
    · rename_i hok
      split at step
      · rename_i inside
        rw [bind_eq_ok] at step
        obtain ⟨vt, read, step⟩ := step
        obtain ⟨insideI, rfl⟩ := sidx_ok _ _ _ read
        rw [bind_eq_ok] at step
        obtain ⟨b, hb, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨ok2, hok2, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨i2, add, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        have := add1_ok _ _ add
        refine ⟨by omega, fun ok2t => ?_⟩
        have bf : b = false := by
          cases b
          · rfl
          · simp at hok2; simp_all
        obtain ⟨len, prev⟩ := inv hok
        refine ⟨len, fun j hj lo' hj' => ?_⟩
        by_cases e : j = i.val
        · subst e; exact valType_ne_term hb bf
        · exact prev j hj lo' (by omega)
      · simp at step
    · simp at step
  · rintro ⟨okc, i⟩ r ⟨lo, inv⟩ step
    dsimp only at lo inv ⊢
    simp only [lower_rt.fresh_terms_loop.body] at step
    split at step
    · rename_i hok
      split at step
      · rename_i inside
        repeat (rw [bind_eq_ok] at step; obtain ⟨_, _, step⟩ := step)
        simp at step
      · rename_i outside
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro _
        obtain ⟨len, prev⟩ := inv hok
        replace outside : ¬ i.val < types.val.length := by scalar_tac
        exact ⟨len, fun j hj lo' => prev j hj lo' (by omega)⟩
    · simp only [ok.injEq, done.injEq] at step
      subst step
      intro h; simp_all

/-! ### Map update chains -/

theorem map_put_kind_ok {op : ssa.PrimOp} {k : U8} (h : lower_rt.map_put_kind op = ok k) :
    (k.val = 1 ∧ op = .MapPutAssoc) ∨ (k.val = 2 ∧ op = .MapPutExact) ∨ k.val = 0 := by
  unfold lower_rt.map_put_kind at h
  cases op <;> simp at h <;> subst h <;> simp

theorem map_put_kind_same {op rop : ssa.PrimOp} {k : U8} (hk : lower_rt.map_put_kind op = ok k)
    (hr : lower_rt.map_put_kind rop = ok k) (nz : k.val ≠ 0) : rop = op := by
  rcases map_put_kind_ok hk with ⟨a, rfl⟩ | ⟨a, rfl⟩ | a
  · rcases map_put_kind_ok hr with ⟨_, rfl⟩ | ⟨b, _⟩ | b <;> first | rfl | omega
  · rcases map_put_kind_ok hr with ⟨b, _⟩ | ⟨_, rfl⟩ | b <;> first | rfl | omega
  · omega

theorem chain_dst_ok_spec {dst last : ssa.ValId} {c count n0 : Usize}
    (h : lower_rt.chain_dst_ok dst c count n0 last = ok true) :
    (c.val + 1 = count.val → dst = last) ∧ (c.val + 1 ≠ count.val → dst.val = n0.val + c.val) := by
  unfold lower_rt.chain_dst_ok at h
  rw [bind_eq_ok] at h
  obtain ⟨i, hi, h⟩ := h
  have iv := add1_ok _ _ hi
  split at h
  · rename_i e
    simp at h
    exact ⟨fun _ => h, fun ne => absurd (by rw [← iv, e]) ne⟩
  · rename_i e
    simp only [lift, bind_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨i2, hi2, h⟩ := h
    simp at h
    have i2v : i2.val = n0.val + c.val := by
      have := UScalar.add_equiv n0 c; rw [hi2] at this; simp at this; exact this.2.1
    refine ⟨fun e' => absurd (by scalar_tac) e, fun _ => ?_⟩
    have := congrArg UScalar.val h
    simp at this
    rw [← i2v, ← this]

/-- The inner comparison loop: the row's operands past the first are `args[pos - 1 + i]`. -/
theorem put_args_ok {args : Slice ssa.ValId} {okc : Bool} {pos : Usize} {ra : alloc.vec.Vec ssa.ValId}
    (h : lower_rt.map_put_chain_ok_loop0_loop0 args okc pos ra 1#usize = ok true)
    (fits : pos.val + (ra.val.length - 1) ≤ args.val.length + 1) (pos1 : 1 ≤ pos.val) :
    okc = true ∧ ∀ i (hi : 1 ≤ i) (h1 : i < ra.val.length) (h2 : pos.val + i - 1 < args.val.length),
      ra.val[i] = args.val[pos.val + i - 1] := by
  unfold lower_rt.map_put_chain_ok_loop0_loop0 at h
  refine loop_success _
    (fun (p : Bool × Usize) => 1 ≤ p.2.val ∧ (p.1 = true → okc = true ∧ ∀ i (hi : 1 ≤ i) (h1 : i < ra.val.length)
      (h2 : pos.val + i - 1 < args.val.length), i < p.2.val → ra.val[i] = args.val[pos.val + i - 1]))
    (fun r => r = true → okc = true ∧ ∀ i (hi : 1 ≤ i) (h1 : i < ra.val.length)
      (h2 : pos.val + i - 1 < args.val.length), ra.val[i] = args.val[pos.val + i - 1])
    ?_ ?_ _ _ ⟨by simp, fun hk => ⟨hk, fun i hi _ _ lt => absurd lt (by simp; omega)⟩⟩ h rfl
  · rintro ⟨okk, i⟩ ⟨okn, i'⟩ ⟨lo, inv⟩ step
    dsimp only at lo inv ⊢
    simp only [lower_rt.map_put_chain_ok_loop0_loop0.body] at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨vi, read, step⟩ := step
      obtain ⟨insideI, rfl⟩ := vidx_ok _ _ _ read
      rw [bind_eq_ok] at step
      obtain ⟨i2, add2, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i3, sub3, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨vi1, read1, step⟩ := step
      obtain ⟨inside1, rfl⟩ := sidx_ok _ _ _ read1
      rw [bind_eq_ok] at step
      obtain ⟨ok2, hok2, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i4, add4, step⟩ := step
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      have i4v := add1_ok _ _ add4
      have i2v : i2.val = pos.val + i.val := by
        have := UScalar.add_equiv pos i; rw [add2] at this; simp at this; exact this.2.1
      have i3v : i3.val = i2.val - 1 := by
        have := UScalar.sub_equiv i2 1#usize; rw [sub3] at this; simp at this; omega
      refine ⟨by omega, fun t => ?_⟩
      split at hok2
      · simp at hok2; subst hok2; cases t
      · rename_i eq
        simp at hok2; subst hok2
        obtain ⟨okt, prev⟩ := inv t
        refine ⟨okt, fun j hj h1 h2 lt => ?_⟩
        by_cases e : j = i.val
        · subst e
          have : ra.val[i.val] = args.val[i3.val] := UScalar.eq_of_val_eq (by simpa using eq)
          rw [this]; congr 1; omega
        · exact prev j hj h1 h2 (by omega)
    · simp at step
  · rintro ⟨okk, i⟩ r ⟨lo, inv⟩ step
    dsimp only at lo inv ⊢
    simp only [lower_rt.map_put_chain_ok_loop0_loop0.body] at step
    split at step
    · repeat (rw [bind_eq_ok] at step; obtain ⟨_, _, step⟩ := step)
      simp at step
    · rename_i outside
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t
      obtain ⟨okt, prev⟩ := inv t
      replace outside : ¬ i.val < ra.val.length := by scalar_tac
      exact ⟨okt, fun j hj h1 h2 => prev j hj h1 h2 (by omega)⟩

/-- Row `c` of a chain: one destination `d`, first operand `cur`, then `args[p ..< p']`. -/
def ChainRow (op : ssa.PrimOp) (fail : Option ssa.BlockId) (row : ssa.SsaInstr) (d cur : Nat)
    (args : List ssa.ValId) (p p' : Nat) : Prop :=
  ∃ rd ra, row = .Prim rd op ra fail ∧ rd.val.map (·.val) = [d] ∧ ra.val.length = p' - p + 1 ∧
    (∃ h : 0 < ra.val.length, ra.val[0].val = cur) ∧ p ≤ p' ∧ p' ≤ args.length ∧
    ∀ i (h1 : i + 1 < ra.val.length) (h2 : p + i < args.length), ra.val[i + 1] = args[p + i]

/-- The destination of chain row `c` of `n`: the original's for the last, else `n0 + c`. -/
def chainDst (n n0 dst c : Nat) : Nat := if c + 1 = n then dst else n0 + c

/-- A chain: row `c` reads the previous row's result (`args[0]` for the first) and the operands
`args[P c ..< P (c + 1)]`, which tile `args[1 ..]`. -/
def Chain (op : ssa.PrimOp) (fail : Option ssa.BlockId) (rows : List ssa.SsaInstr) (dst n0 : Nat)
    (args : List ssa.ValId) (even : Bool) : Prop :=
  0 < rows.length ∧ ∃ (h : 0 < args.length) (P : Nat → Nat), P 0 = 1 ∧ P rows.length = args.length ∧
    ∀ c (hc : c < rows.length), ChainRow op fail rows[c] (chainDst rows.length n0 dst c)
      (if c = 0 then args[0].val else chainDst rows.length n0 dst (c - 1)) args (P c) (P (c + 1)) ∧
      (even = true → (P (c + 1) - P c) % 2 = 0)

set_option hygiene false in
local macro "false_step" : tactic => `(tactic| (
  first | rw [bind_eq_ok] at step | erw [bind_eq_ok] at step
  obtain ⟨c1, hc1, step⟩ := step
  simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, rfl, rfl, rfl⟩ := step
  have := add1_ok _ _ hc1
  exact ⟨by omega, lo, hi, fun t => by cases t⟩))

set_option hygiene false in
local macro "else_done" : tactic => `(tactic| (
  first | rw [bind_eq_ok] at step | erw [bind_eq_ok] at step
  obtain ⟨c1, hc1, step⟩ := step
  simp at step))

/-- The loop of `map_put_chain_ok` started with `ok = false` returns `false`. -/
theorem map_put_loop_false {rows : Slice ssa.SsaInstr} {kind : U8} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {cur : U32} {pos c : Usize} {r : Bool × Usize}
    (h : lower_rt.map_put_chain_ok_loop0 rows kind dsts args fail n0 false cur pos c = ok r) :
    r.1 = false := by
  unfold lower_rt.map_put_chain_ok_loop0 at h
  refine loop_success _ (fun p : Bool × U32 × Usize × Usize => p.1 = false) (fun r => r.1 = false)
    ?_ ?_ _ _ rfl h
  · rintro ⟨okk, cr, ps, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.map_put_chain_ok_loop0.body] at step
  · rintro ⟨okk, cr, ps, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.map_put_chain_ok_loop0.body] at step
    rw [← step]

/-- The current value a chain row reads first. -/
def chainCur (n n0 dst a0 c : Nat) : Nat := if c = 0 then a0 else chainDst n n0 dst (c - 1)

theorem map_put_loop_spec {rows : Slice ssa.SsaInstr} {kind : U8} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {op : ssa.PrimOp}
    (hk : lower_rt.map_put_kind op = ok kind) (nz : kind.val ≠ 0)
    (hd : 0 < dsts.val.length) (ha : 0 < args.val.length)
    {r : Bool × Usize}
    (h : lower_rt.map_put_chain_ok_loop0 rows kind dsts args fail n0 true args.val[0] 1#usize 0#usize = ok r) :
    r.1 = true → ∃ P : Nat → Nat, P 0 = 1 ∧ P rows.val.length = r.2.val ∧
      ∀ c (hc : c < rows.val.length), ChainRow op fail rows.val[c]
        (chainDst rows.val.length n0.val dsts.val[0].val c)
        (chainCur rows.val.length n0.val dsts.val[0].val args.val[0].val c) args.val (P c) (P (c + 1)) ∧
        (P (c + 1) - P c) % 2 = 0 := by
  unfold lower_rt.map_put_chain_ok_loop0 at h
  let n := rows.val.length
  let dv := dsts.val[0].val
  refine loop_success _
    (fun (q : Bool × U32 × Usize × Usize) => q.2.2.2.val ≤ n ∧ 1 ≤ q.2.2.1.val ∧
      q.2.2.1.val ≤ args.val.length ∧
      (q.1 = true → ∃ P : Nat → Nat, P 0 = 1 ∧ P q.2.2.2.val = q.2.2.1.val ∧
        q.2.1.val = chainCur n n0.val dv args.val[0].val q.2.2.2.val ∧
        ∀ c (hc : c < q.2.2.2.val) (hc' : c < n), ChainRow op fail rows.val[c] (chainDst n n0.val dv c)
          (chainCur n n0.val dv args.val[0].val c) args.val (P c) (P (c + 1)) ∧ (P (c + 1) - P c) % 2 = 0))
    (fun r : Bool × Usize => r.1 = true → ∃ P : Nat → Nat, P 0 = 1 ∧ P n = r.2.val ∧
      ∀ c (hc : c < n), ChainRow op fail rows.val[c] (chainDst n n0.val dv c)
        (chainCur n n0.val dv args.val[0].val c) args.val (P c) (P (c + 1)) ∧ (P (c + 1) - P c) % 2 = 0)
    ?_ ?_ _ _ ⟨by simp, by simp, by simp; omega, fun _ => ⟨fun _ => 1, rfl, by simp, by simp [chainCur],
      fun c hc => absurd hc (by simp)⟩⟩ h
  · rintro ⟨okk, cur, pos, c⟩ ⟨okn, cur', pos', c'⟩ ⟨cle, lo, hi, inv⟩ step
    dsimp only at cle lo hi inv ⊢
    unfold lower_rt.map_put_chain_ok_loop0.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < Slice.len rows
      · rw [if_pos inside0] at step
        have inside : c.val < n := by scalar_tac
        rw [bind_eq_ok] at step
        obtain ⟨si, read, step⟩ := step
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ read
        cases hsi : rows.val[c.val] <;> rw [hsi] at step <;> dsimp only at step
        all_goals first | false_step | skip
        -- the `Prim` row
        rename_i rd rop ra rf
        rw [bind_eq_ok] at step
        obtain ⟨i1, hi1, step⟩ := step
        split at step
        · rename_i e1
          subst e1
          have ropEq := map_put_kind_same hk hi1 nz
          subst ropEq
          split at step
          · rename_i rdLen
            rw [bind_eq_ok] at step
            obtain ⟨vi, rvi, step⟩ := step
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
            rw [bind_eq_ok] at step
            obtain ⟨vi1, rvi1, step⟩ := step
            obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvi1
            rw [bind_eq_ok] at step
            obtain ⟨b, hb, step⟩ := step
            split at step
            · rename_i bt
              subst bt
              have dstOk := chain_dst_ok_spec hb
              rw [bind_eq_ok] at step
              obtain ⟨b1, hb1, step⟩ := step
              split at step
              · false_step
              · rename_i raNe
                rw [bind_eq_ok] at step
                obtain ⟨i5, hi5, step⟩ := step
                rw [bind_eq_ok] at step
                obtain ⟨i6, hi6, step⟩ := step
                split at step
                · rename_i evenE
                  rw [bind_eq_ok] at step
                  obtain ⟨vi2, rvi2, step⟩ := step
                  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi2
                  split at step
                  · rename_i curE
                    rw [bind_eq_ok] at step
                    obtain ⟨b2, hb2, step⟩ := step
                    split at step
                    · rename_i b2t
                      subst b2t
                      have rfE := same_fail_ok hb2
                      subst rfE
                      rw [bind_eq_ok] at step
                      obtain ⟨i8, hi8, step⟩ := step
                      rw [bind_eq_ok] at step
                      obtain ⟨i9, hi9, step⟩ := step
                      split at step
                      · rename_i fits
                        rw [bind_eq_ok] at step
                        obtain ⟨ok2, hok2, step⟩ := step
                        rw [bind_eq_ok] at step
                        obtain ⟨i12, hi12, step⟩ := step
                        rw [bind_eq_ok] at step
                        obtain ⟨pos1, hpos1, step⟩ := step
                        rw [bind_eq_ok] at step
                        obtain ⟨vi3, rvi3, step⟩ := step
                        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi3
                        rw [bind_eq_ok] at step
                        obtain ⟨c1, hc1, step⟩ := step
                        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := step
                        have c1v := add1_ok _ _ hc1
                        have raNe' : 0 < ra.val.length := by
                          simp [alloc.vec.Vec.is_empty] at hb1; scalar_tac
                        have i5v : i5.val = ra.val.length - 1 := by
                          have := UScalar.sub_equiv (alloc.vec.Vec.len ra) 1#usize; rw [hi5] at this
                          simp at this; omega
                        have i8v : i8.val = ra.val.length - 1 := by
                          have := UScalar.sub_equiv (alloc.vec.Vec.len ra) 1#usize; rw [hi8] at this
                          simp at this; omega
                        have i12v : i12.val = ra.val.length - 1 := by
                          have := UScalar.sub_equiv (alloc.vec.Vec.len ra) 1#usize; rw [hi12] at this
                          simp at this; omega
                        have i9v : i9.val = pos.val + i8.val := by
                          have := UScalar.add_equiv pos i8; rw [hi9] at this; simp at this; exact this.2.1
                        have pos1v : pos1.val = pos.val + i12.val := by
                          have := UScalar.add_equiv pos i12; rw [hpos1] at this; simp at this; exact this.2.1
                        have fits' : i9.val ≤ args.val.length := by scalar_tac
                        have even : (ra.val.length - 1) % 2 = 0 := by
                          have h6 : i6.val = i5.val % 2 := by
                            have := UScalar.rem_spec i5 (y := 2#usize) (by decide)
                            rw [hi6] at this; simpa using this
                          have : i6.val = 0 := by rw [evenE]; rfl
                          omega
                        have rdLen' : rd.val.length = 1 := by scalar_tac
                        refine ⟨by omega, by omega, by omega, fun t => ?_⟩
                        subst t
                        have argsFits : pos.val + (ra.val.length - 1) ≤ args.val.length + 1 := by omega
                        obtain ⟨okkT, argsEq⟩ := put_args_ok hok2 argsFits lo
                        obtain ⟨P, P0, Pc, curv, rowsOk⟩ := inv okkT
                        refine ⟨fun k => if k ≤ c.val then P k else pos1.val, by simp [P0],
                          by simp [c1v], ?_, fun k hk hk' => ?_⟩
                        · -- the new current value is this row's destination
                          rw [c1v]
                          simp only [chainCur, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
                          have lenEq : (Slice.len rows).val = n := by simp [n]
                          by_cases last : c.val + 1 = n
                          · have e := dstOk.1 (by rw [lenEq]; exact last)
                            simp only [chainDst, last, if_true, dv]
                            simpa using congrArg UScalar.val e
                          · have e := dstOk.2 (by rw [lenEq]; exact last)
                            simp only [chainDst, last, if_false]
                            simpa using e
                        · by_cases e : k = c.val
                          · subst e
                            simp only [le_refl, if_true, show ¬ c.val + 1 ≤ c.val by omega, if_false]
                            refine ⟨⟨rd, ra, ?_, ?_, ?_, ⟨raNe', ?_⟩, ?_, ?_, fun i h1 h2 => ?_⟩, ?_⟩
                            · rw [← hsi]
                            · match hrd : rd.val, rdLen' with
                              | [x], _ =>
                                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                                have this0 : rd.val[0] = x := by simp [hrd]
                                have lenEq : (Slice.len rows).val = n := by simp [n]
                                rw [← this0]
                                by_cases last : c.val + 1 = n
                                · have e := dstOk.1 (by rw [lenEq]; exact last)
                                  simp only [chainDst, last, if_true, dv]
                                  simpa using congrArg UScalar.val e
                                · have e := dstOk.2 (by rw [lenEq]; exact last)
                                  simp only [chainDst, last, if_false]
                                  simpa using e
                            · rw [Pc]; omega
                            · rw [← curv]; exact congrArg UScalar.val curE
                            · rw [Pc]; omega
                            · omega
                            · have := argsEq (i + 1) (by omega) h1 (by rw [Pc] at h2; omega)
                              rw [this]; congr 1; omega
                            · rw [Pc]; omega
                          · have hk2 : k < c.val := by omega
                            simp only [show k ≤ c.val by omega, show k + 1 ≤ c.val by omega, if_true]
                            exact rowsOk k hk2 hk'
                      · false_step
                    · false_step
                  · false_step
                · false_step
            · false_step
          · false_step
        · false_step
      · rw [if_neg inside0] at step; simp at step
    · rw [if_neg okt] at step; simp at step
  · rintro ⟨okk, cur, pos, c⟩ r ⟨cle, lo, hi, inv⟩ step
    dsimp only at cle lo hi inv ⊢
    unfold lower_rt.map_put_chain_ok_loop0.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < Slice.len rows
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step
        obtain ⟨si, read, step⟩ := step
        cases si <;> (try dsimp only at step)
        all_goals first | (else_done; done) | skip
        rename_i rd rop ra rf
        rw [bind_eq_ok] at step; obtain ⟨i1, hi1, step⟩ := step
        split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨vi, rvi, step⟩ := step
            rw [bind_eq_ok] at step; obtain ⟨vi1, rvi1, step⟩ := step
            rw [bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨b1, hb1, step⟩ := step
              split at step
              · else_done
              · rw [bind_eq_ok] at step; obtain ⟨i5, hi5, step⟩ := step
                rw [bind_eq_ok] at step; obtain ⟨i6, hi6, step⟩ := step
                split at step
                · rw [bind_eq_ok] at step; obtain ⟨vi2, rvi2, step⟩ := step
                  split at step
                  · rw [bind_eq_ok] at step; obtain ⟨b2, hb2, step⟩ := step
                    split at step
                    · rw [bind_eq_ok] at step; obtain ⟨i8, hi8, step⟩ := step
                      rw [bind_eq_ok] at step; obtain ⟨i9, hi9, step⟩ := step
                      split at step
                      · rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
                        rw [bind_eq_ok] at step; obtain ⟨i12, hi12, step⟩ := step
                        rw [bind_eq_ok] at step; obtain ⟨pos1, hpos1, step⟩ := step
                        rw [bind_eq_ok] at step; obtain ⟨vi3, rvi3, step⟩ := step
                        else_done
                      · else_done
                    · else_done
                  · else_done
                · else_done
            · else_done
          · else_done
        · else_done
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro t
        obtain ⟨P, P0, Pc, _, rowsOk⟩ := inv t
        have outside : ¬ c.val < n := by scalar_tac
        have : c.val = n := by omega
        exact ⟨P, P0, by rw [← this]; exact Pc, fun k hk => rowsOk k (by omega) hk⟩
    · rw [if_neg okt] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t; simp at t; simp_all

/-- **`map_put_chain_ok` is sound**: on `true` the rows are a map-update chain of the original's
kind over its operands, with fresh `Term` temporaries numbered from `n0`. -/
theorem map_put_chain_ok_spec {rows : Slice ssa.SsaInstr} {kind : U8} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType} {op : ssa.PrimOp}
    (hk : lower_rt.map_put_kind op = ok kind) (nz : kind.val ≠ 0)
    (h : lower_rt.map_put_chain_ok rows kind dsts args fail n0 types = ok true) :
    ∃ (hd : 0 < dsts.val.length) (ha : 0 < args.val.length), dsts.val.length = 1 ∧ 0 < rows.val.length ∧
      (∃ P : Nat → Nat, P 0 = 1 ∧ P rows.val.length = args.val.length ∧
        ∀ c (hc : c < rows.val.length), ChainRow op fail rows.val[c]
          (chainDst rows.val.length n0.val dsts.val[0].val c)
          (chainCur rows.val.length n0.val dsts.val[0].val args.val[0].val c) args.val (P c) (P (c + 1)) ∧
          (P (c + 1) - P c) % 2 = 0) ∧
      types.val.length = n0.val + (rows.val.length - 1) ∧
      ∀ i (hi : i < types.val.length), n0.val ≤ i → types.val[i] = .Term := by
  unfold lower_rt.map_put_chain_ok at h
  rw [bind_eq_ok] at h
  obtain ⟨b, hb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ok1, hok1, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨cur, hcur, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨⟨ok2, pos⟩, hloop, h⟩ := h
  have ok2t : ok2 = true := by
    cases ok2
    · simp at h
    · rfl
  subst ok2t
  simp only [if_true, ok.injEq, decide_eq_true_eq] at h
  cases ok1
  · have := map_put_loop_false hloop; simp at this
  · -- the header checks passed
    have bF : b = false := by
      cases b
      · rfl
      · simp at hok1
    subst bF
    simp only [Bool.false_eq_true, if_false] at hok1
    split at hok1
    · rename_i dlen
      rw [bind_eq_ok] at hok1
      obtain ⟨b1, hb1, hok1⟩ := hok1
      split at hok1
      · simp at hok1
      · rename_i argsNe
        rw [bind_eq_ok] at hok1
        obtain ⟨i2, hi2, hok1⟩ := hok1
        obtain ⟨tlen, tterm⟩ := fresh_terms_ok hok1
        have rowsNe : 0 < rows.val.length := by
          cases hr : rows.val with
          | nil => simp [core.slice.Slice.is_empty, Slice.len, hr] at hb
          | cons _ _ => simp
        have argsNe' : 0 < args.val.length := by
          cases hr : args.val with
          | nil => simp_all [core.slice.Slice.is_empty, Slice.len]
          | cons _ _ => simp
        have dlen' : dsts.val.length = 1 := by scalar_tac
        have i2v : i2.val = rows.val.length - 1 := by
          have := UScalar.sub_equiv (Slice.len rows) 1#usize; rw [hi2] at this; simp at this; omega
        simp only [if_true] at hcur
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hcur
        obtain ⟨P, P0, Pn, rows'⟩ := map_put_loop_spec (rows := rows) (dsts := dsts) (args := args)
          (fail := fail) (n0 := n0) hk nz (by omega) argsNe' (r := (true, pos))
          (by simpa using hloop) rfl
        refine ⟨by omega, argsNe', dlen', rowsNe, ⟨P, P0, ?_, rows'⟩, by rw [tlen, i2v], tterm⟩
        rw [Pn]; simp at h; simp [h]
    · simp at hok1

set_option hygiene false in
local macro "upd_false_step" : tactic => `(tactic| (
  first | rw [bind_eq_ok] at step | erw [bind_eq_ok] at step
  obtain ⟨c1, hc1, step⟩ := step
  simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, rfl, rfl, rfl⟩ := step
  have := add1_ok _ _ hc1
  exact ⟨by omega, hi, fun t => by cases t⟩))

/-! ### Record update chains -/

/-- Row `c` of a record-update chain: one destination `d`, first operand `cur`, then the indices
`idxs[p ..< p']` with their values `args[p + 1 ..< p' + 1]`. -/
def RecRow (size : U32) (fail : Option ssa.BlockId) (row : ssa.SsaInstr) (d cur : Nat)
    (idxs : List U32) (args : List ssa.ValId) (p p' : Nat) : Prop :=
  ∃ rd ri inplace ra, row = .Prim rd (.UpdateRecord size ri inplace) ra fail ∧ rd.val.map (·.val) = [d] ∧
    ri.val.length = p' - p ∧ ra.val.length = ri.val.length + 1 ∧
    (∃ h : 0 < ra.val.length, ra.val[0].val = cur) ∧ p ≤ p' ∧ p' ≤ idxs.length ∧
    ∀ i (h1 : i < ri.val.length) (h2 : p + i < idxs.length) (h3 : i + 1 < ra.val.length)
      (h4 : p + i + 1 < args.length), ri.val[i] = idxs[p + i] ∧ ra.val[i + 1] = args[p + i + 1]

theorem upd_args_ok {idxs : Slice U32} {args : Slice ssa.ValId} {okc : Bool} {pos : Usize}
    {ri : alloc.vec.Vec U32} {ra : alloc.vec.Vec ssa.ValId}
    (h : lower_rt.update_record_chain_ok_loop0_loop0 idxs args okc pos ri ra 0#usize = ok true) :
    okc = true ∧ ∀ i (h1 : i < ri.val.length) (h2 : pos.val + i < idxs.val.length)
      (h3 : i + 1 < ra.val.length) (h4 : pos.val + i + 1 < args.val.length),
      ri.val[i] = idxs.val[pos.val + i] ∧ ra.val[i + 1] = args.val[pos.val + i + 1] := by
  unfold lower_rt.update_record_chain_ok_loop0_loop0 at h
  refine loop_success _
    (fun (p : Bool × Usize) => p.1 = true → okc = true ∧ ∀ i (h1 : i < ri.val.length)
      (h2 : pos.val + i < idxs.val.length) (h3 : i + 1 < ra.val.length) (h4 : pos.val + i + 1 < args.val.length),
      i < p.2.val → ri.val[i] = idxs.val[pos.val + i] ∧ ra.val[i + 1] = args.val[pos.val + i + 1])
    (fun r => r = true → okc = true ∧ ∀ i (h1 : i < ri.val.length)
      (h2 : pos.val + i < idxs.val.length) (h3 : i + 1 < ra.val.length) (h4 : pos.val + i + 1 < args.val.length),
      ri.val[i] = idxs.val[pos.val + i] ∧ ra.val[i + 1] = args.val[pos.val + i + 1])
    ?_ ?_ _ _ (fun hk => ⟨hk, fun i _ _ _ _ lt => absurd lt (by simp)⟩) h rfl
  · rintro ⟨okk, i⟩ ⟨okn, i'⟩ inv step
    dsimp only at inv ⊢
    unfold lower_rt.update_record_chain_ok_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : i < alloc.vec.Vec.len ri
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨i2, ri2, step⟩ := step
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ ri2
      rw [bind_eq_ok] at step; obtain ⟨i3, hi3, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i4, ri4, step⟩ := step
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ ri4
      rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i5, hi5, step⟩ := step
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
      obtain ⟨h1, h2⟩ := step
      subst h1 h2
      have i5v := add1_ok _ _ hi5
      have i3v : i3.val = pos.val + i.val := by
        have := UScalar.add_equiv pos i; rw [hi3] at this; simp at this; exact this.2.1
      intro t
      split at hok2
      · simp at hok2; subst hok2; cases t
      · rename_i eqI
        rw [bind_eq_ok] at hok2; obtain ⟨j5, hj5, hok2⟩ := hok2
        rw [bind_eq_ok] at hok2; obtain ⟨vi, rvi, hok2⟩ := hok2
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
        rw [bind_eq_ok] at hok2; obtain ⟨i6, hi6, hok2⟩ := hok2
        rw [bind_eq_ok] at hok2; obtain ⟨vi1, rvi1, hok2⟩ := hok2
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvi1
        have j5v := add1_ok _ _ hj5
        have i6v := add1_ok _ _ hi6
        split at hok2
        · simp at hok2; subst hok2; cases t
        · rename_i eqA
          simp at hok2; subst hok2
          obtain ⟨okt, prev⟩ := inv t
          refine ⟨okt, fun k h1 h2 h3 h4 lt => ?_⟩
          by_cases e : k = i.val
          · subst e
            refine ⟨?_, ?_⟩
            · have : ri.val[i.val] = idxs.val[i3.val] := UScalar.eq_of_val_eq (by simpa using eqI)
              rw [this]; congr 1
            · have : ra.val[j5.val] = args.val[i6.val] := UScalar.eq_of_val_eq (by simpa using eqA)
              have e1 : ra.val[i.val + 1] = ra.val[j5.val] := by congr 1; omega
              rw [e1, this]; congr 1; omega
          · exact prev k h1 h2 h3 h4 (by omega)
    · rw [if_neg inside0] at step; simp at step
  · rintro ⟨okk, i⟩ r inv step
    dsimp only at inv ⊢
    unfold lower_rt.update_record_chain_ok_loop0_loop0.body at step
    dsimp only at step
    by_cases inside0 : i < alloc.vec.Vec.len ri
    · rw [if_pos inside0] at step
      repeat (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step)
      simp at step
    · rw [if_neg inside0] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t
      obtain ⟨okt, prev⟩ := inv t
      have outside : ¬ i.val < ri.val.length := by scalar_tac
      exact ⟨okt, fun k h1 h2 h3 h4 => prev k h1 h2 h3 h4 (by omega)⟩

theorem upd_loop_false {rows : Slice ssa.SsaInstr} {size : U32} {idxs : Slice U32} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {cur : U32} {pos c : Usize} {r : Bool × Usize}
    (h : lower_rt.update_record_chain_ok_loop0 rows size idxs dsts args fail n0 false cur pos c = ok r) :
    r.1 = false := by
  unfold lower_rt.update_record_chain_ok_loop0 at h
  refine loop_success _ (fun p : Bool × U32 × Usize × Usize => p.1 = false) (fun r => r.1 = false)
    ?_ ?_ _ _ rfl h
  · rintro ⟨okk, cr, ps, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.update_record_chain_ok_loop0.body] at step
  · rintro ⟨okk, cr, ps, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.update_record_chain_ok_loop0.body] at step
    rw [← step]

theorem upd_loop_spec {rows : Slice ssa.SsaInstr} {size : U32} {idxs : Slice U32} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize}
    (hd : 0 < dsts.val.length) (ha : args.val.length = idxs.val.length + 1)
    {r : Bool × Usize}
    (h : lower_rt.update_record_chain_ok_loop0 rows size idxs dsts args fail n0 true
      (args.val[0]'(by omega)) 0#usize 0#usize = ok r) :
    r.1 = true → ∃ P : Nat → Nat, P 0 = 0 ∧ P rows.val.length = r.2.val ∧
      ∀ c (hc : c < rows.val.length), RecRow size fail rows.val[c]
        (chainDst rows.val.length n0.val dsts.val[0].val c)
        (chainCur rows.val.length n0.val dsts.val[0].val (args.val[0]'(by omega)).val c) idxs.val args.val
        (P c) (P (c + 1)) := by
  unfold lower_rt.update_record_chain_ok_loop0 at h
  let n := rows.val.length
  let dv := dsts.val[0].val
  have a0 : 0 < args.val.length := by omega
  refine loop_success _
    (fun (q : Bool × U32 × Usize × Usize) => q.2.2.2.val ≤ n ∧ q.2.2.1.val ≤ idxs.val.length ∧
      (q.1 = true → ∃ P : Nat → Nat, P 0 = 0 ∧ P q.2.2.2.val = q.2.2.1.val ∧
        q.2.1.val = chainCur n n0.val dv (args.val[0]'a0).val q.2.2.2.val ∧
        ∀ c (hc : c < q.2.2.2.val) (hc' : c < n), RecRow size fail rows.val[c] (chainDst n n0.val dv c)
          (chainCur n n0.val dv (args.val[0]'a0).val c) idxs.val args.val (P c) (P (c + 1))))
    (fun r : Bool × Usize => r.1 = true → ∃ P : Nat → Nat, P 0 = 0 ∧ P n = r.2.val ∧
      ∀ c (hc : c < n), RecRow size fail rows.val[c] (chainDst n n0.val dv c)
        (chainCur n n0.val dv (args.val[0]'a0).val c) idxs.val args.val (P c) (P (c + 1)))
    ?_ ?_ _ _ ⟨by simp, by simp, fun _ => ⟨fun _ => 0, rfl, by simp, by simp [chainCur],
      fun c hc => absurd hc (by simp)⟩⟩ h
  · rintro ⟨okk, cur, pos, c⟩ ⟨okn, cur', pos', c'⟩ ⟨cle, hi, inv⟩ step
    dsimp only at cle hi inv ⊢
    unfold lower_rt.update_record_chain_ok_loop0.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < Slice.len rows
      · rw [if_pos inside0] at step
        have inside : c.val < n := by scalar_tac
        rw [bind_eq_ok] at step
        obtain ⟨si, read, step⟩ := step
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ read
        cases hsi : rows.val[c.val] <;> rw [hsi] at step <;> dsimp only at step
        all_goals first | upd_false_step | skip
        rename_i rd po ra rf
        cases po <;> (try dsimp only at step)
        all_goals first | upd_false_step | skip
        rename_i rs ri inplace
        split at step
        · rename_i rsE
          subst rsE
          split at step
          · rename_i rdLen
            rw [bind_eq_ok] at step; obtain ⟨vi, rvi, step⟩ := step
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
            rw [bind_eq_ok] at step; obtain ⟨vi1, rvi1, step⟩ := step
            obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvi1
            rw [bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
            split at step
            · rename_i bt
              subst bt
              have dstOk := chain_dst_ok_spec hb
              rw [bind_eq_ok] at step; obtain ⟨i5, hi5, step⟩ := step
              split at step
              · rename_i raLen
                rw [bind_eq_ok] at step; obtain ⟨vi2, rvi2, step⟩ := step
                obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi2
                split at step
                · rename_i curE
                  rw [bind_eq_ok] at step; obtain ⟨b1, hb1, step⟩ := step
                  split at step
                  · rename_i b1t
                    subst b1t
                    have rfE := same_fail_ok hb1
                    subst rfE
                    rw [bind_eq_ok] at step; obtain ⟨i7, hi7, step⟩ := step
                    split at step
                    · rename_i fits
                      rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
                      rw [bind_eq_ok] at step; obtain ⟨pos1, hpos1, step⟩ := step
                      rw [bind_eq_ok] at step; obtain ⟨vi3, rvi3, step⟩ := step
                      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi3
                      rw [bind_eq_ok] at step; obtain ⟨c1, hc1, step⟩ := step
                      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
                      have c1v := add1_ok _ _ hc1
                      have i5v := add1_ok _ _ hi5
                      have raLen' : ra.val.length = ri.val.length + 1 := by scalar_tac
                      have i7v : i7.val = pos.val + ri.val.length := by
                        have := UScalar.add_equiv pos (alloc.vec.Vec.len ri); rw [hi7] at this
                        simp at this; exact this.2.1
                      have pos1v : pos1.val = pos.val + ri.val.length := by
                        have := UScalar.add_equiv pos (alloc.vec.Vec.len ri); rw [hpos1] at this
                        simp at this; exact this.2.1
                      have fits' : i7.val ≤ idxs.val.length := by scalar_tac
                      have rdLen' : rd.val.length = 1 := by scalar_tac
                      have lenEq : (Slice.len rows).val = n := by simp [n]
                      refine ⟨by omega, by omega, fun t => ?_⟩
                      subst t
                      obtain ⟨okkT, argsEq⟩ := upd_args_ok hok2
                      obtain ⟨P, P0, Pc, curv, rowsOk⟩ := inv okkT
                      refine ⟨fun k => if k ≤ c.val then P k else pos1.val, by simp [P0],
                        by simp [c1v], ?_, fun k hk hk' => ?_⟩
                      · rw [c1v]
                        simp only [chainCur, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
                        by_cases last : c.val + 1 = n
                        · have e := dstOk.1 (by rw [lenEq]; exact last)
                          simp only [chainDst, last, if_true, dv]
                          simpa using congrArg UScalar.val e
                        · have e := dstOk.2 (by rw [lenEq]; exact last)
                          simp only [chainDst, last, if_false]
                          simpa using e
                      · by_cases e : k = c.val
                        · subst e
                          simp only [le_refl, if_true, show ¬ c.val + 1 ≤ c.val by omega, if_false]
                          refine ⟨rd, ri, inplace, ra, ?_, ?_, ?_, raLen', ⟨by omega, ?_⟩, ?_, ?_,
                            fun i h1 h2 h3 h4 => ?_⟩
                          · rw [← hsi]
                          · match hrd : rd.val, rdLen' with
                            | [x], _ =>
                              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                              have this0 : rd.val[0] = x := by simp [hrd]
                              rw [← this0]
                              by_cases last : c.val + 1 = n
                              · have e := dstOk.1 (by rw [lenEq]; exact last)
                                simp only [chainDst, last, if_true, dv]
                                simpa using congrArg UScalar.val e
                              · have e := dstOk.2 (by rw [lenEq]; exact last)
                                simp only [chainDst, last, if_false]
                                simpa using e
                          · rw [Pc]; omega
                          · rw [← curv]; exact congrArg UScalar.val curE
                          · rw [Pc]; omega
                          · omega
                          · rw [Pc] at h2 h4
                            obtain ⟨a, b⟩ := argsEq i h1 h2 h3 h4
                            exact ⟨by rw [a]; congr 1; omega, by rw [b]; congr 1; omega⟩
                        · have hk2 : k < c.val := by omega
                          simp only [show k ≤ c.val by omega, show k + 1 ≤ c.val by omega, if_true]
                          exact rowsOk k hk2 hk'
                    · upd_false_step
                  · upd_false_step
                · upd_false_step
              · upd_false_step
            · upd_false_step
          · upd_false_step
        · upd_false_step
      · rw [if_neg inside0] at step; simp at step
    · rw [if_neg okt] at step; simp at step
  · rintro ⟨okk, cur, pos, c⟩ r ⟨cle, hi, inv⟩ step
    dsimp only at cle hi inv ⊢
    unfold lower_rt.update_record_chain_ok_loop0.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < Slice.len rows
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step
        obtain ⟨si, read, step⟩ := step
        cases si <;> (try dsimp only at step)
        all_goals first | (else_done; done) | skip
        rename_i rd po ra rf
        cases po <;> (try dsimp only at step)
        all_goals first | (else_done; done) | skip
        all_goals (repeat' (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (split at step)))
        all_goals first | (simp at step; done) | skip
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro t
        obtain ⟨P, P0, Pc, _, rowsOk⟩ := inv t
        have outside : ¬ c.val < n := by scalar_tac
        have : c.val = n := by omega
        exact ⟨P, P0, by rw [← this]; exact Pc, fun k hk => rowsOk k (by omega) hk⟩
    · rw [if_neg okt] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t; simp at t; simp_all

/-- **`update_record_chain_ok` is sound**: on `true` the rows are a record-update chain over the
original's indices and values, with fresh `Term` temporaries numbered from `n0`. -/
theorem update_record_chain_ok_spec {rows : Slice ssa.SsaInstr} {size : U32} {idxs : Slice U32}
    {dsts args : Slice ssa.ValId} {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType}
    (h : lower_rt.update_record_chain_ok rows size idxs dsts args fail n0 types = ok true) :
    ∃ (hd : 0 < dsts.val.length) (ha : args.val.length = idxs.val.length + 1),
      dsts.val.length = 1 ∧ 0 < rows.val.length ∧
      (∃ P : Nat → Nat, P 0 = 0 ∧ P rows.val.length = idxs.val.length ∧
        ∀ c (hc : c < rows.val.length), RecRow size fail rows.val[c]
          (chainDst rows.val.length n0.val dsts.val[0].val c)
          (chainCur rows.val.length n0.val dsts.val[0].val (args.val[0]'(by omega)).val c) idxs.val args.val
          (P c) (P (c + 1))) ∧
      types.val.length = n0.val + (rows.val.length - 1) ∧
      ∀ i (hi : i < types.val.length), n0.val ≤ i → types.val[i] = .Term := by
  unfold lower_rt.update_record_chain_ok at h
  rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ok1, hok1, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨cur, hcur, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨ok2, pos⟩, hloop, h⟩ := h
  have ok2t : ok2 = true := by
    cases ok2
    · simp at h
    · rfl
  subst ok2t
  simp only [if_true, ok.injEq, decide_eq_true_eq] at h
  cases ok1
  · have := upd_loop_false hloop; simp at this
  · have bF : b = false := by
      cases b
      · rfl
      · simp at hok1
    subst bF
    simp only [Bool.false_eq_true, if_false] at hok1
    split at hok1
    · rename_i dlen
      rw [bind_eq_ok] at hok1; obtain ⟨i3, hi3, hok1⟩ := hok1
      split at hok1
      · rename_i alen
        rw [bind_eq_ok] at hok1; obtain ⟨i5, hi5, hok1⟩ := hok1
        obtain ⟨tlen, tterm⟩ := fresh_terms_ok hok1
        have rowsNe : 0 < rows.val.length := by
          cases hr : rows.val with
          | nil => simp [core.slice.Slice.is_empty, Slice.len, hr] at hb
          | cons _ _ => simp
        have i3v := add1_ok _ _ hi3
        have alen' : args.val.length = idxs.val.length + 1 := by scalar_tac
        have dlen' : dsts.val.length = 1 := by scalar_tac
        have i5v : i5.val = rows.val.length - 1 := by
          have := UScalar.sub_equiv (Slice.len rows) 1#usize; rw [hi5] at this; simp at this; omega
        simp only [if_true] at hcur
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hcur
        obtain ⟨P, P0, Pn, rows'⟩ := upd_loop_spec (rows := rows) (size := size) (dsts := dsts)
          (fail := fail) (n0 := n0) (by omega) alen' (r := (true, pos))
          (by simpa using hloop) rfl
        refine ⟨by omega, alen', dlen', rowsNe, ⟨P, P0, ?_, rows'⟩, by rw [tlen, i5v], tterm⟩
        rw [Pn]; simp at h; simp [h]
      · simp at hok1
    · simp at hok1

/-! ### Map lookup chunks -/

/-- A lookup row reading the map `map` and the keys `args[1 + q ..< 1 + q + len]`. -/
def MGRow (fail : Option ssa.BlockId) (row : ssa.SsaInstr) (map : ssa.ValId) (args : List ssa.ValId)
    (q len : Nat) : Prop :=
  ∃ rd ra, row = .Prim rd .MapGetElements ra fail ∧ rd.val.length = len ∧ ra.val.length = len + 1 ∧
    (∃ h : 0 < ra.val.length, ra.val[0] = map) ∧ 1 + q + len ≤ args.length ∧
    ∀ i (h1 : i + 1 < ra.val.length) (h2 : 1 + q + i < args.length), ra.val[i + 1] = args[1 + q + i]

theorem mg_row_loop_ok {rd ra : alloc.vec.Vec ssa.ValId} {args : Slice ssa.ValId} {q : Usize}
    (h : lower_rt.map_get_row_loop rd ra args q true 0#usize = ok true) :
    ∀ i (h0 : i < rd.val.length) (h1 : i + 1 < ra.val.length) (h2 : 1 + q.val + i < args.val.length),
      ra.val[i + 1] = args.val[1 + q.val + i] := by
  unfold lower_rt.map_get_row_loop at h
  refine loop_success _
    (fun (p : Bool × Usize) => p.1 = true → ∀ i (h0 : i < rd.val.length) (h1 : i + 1 < ra.val.length)
      (h2 : 1 + q.val + i < args.val.length), i < p.2.val → ra.val[i + 1] = args.val[1 + q.val + i])
    (fun r => r = true → ∀ i (h0 : i < rd.val.length) (h1 : i + 1 < ra.val.length)
      (h2 : 1 + q.val + i < args.val.length), ra.val[i + 1] = args.val[1 + q.val + i])
    ?_ ?_ _ _ (fun _ i _ _ _ lt => absurd lt (by simp)) h rfl
  · rintro ⟨sm, i⟩ ⟨sm', i'⟩ inv step
    dsimp only at inv ⊢
    unfold lower_rt.map_get_row_loop.body at step
    dsimp only at step
    by_cases inside0 : i < alloc.vec.Vec.len rd
    · rw [if_pos inside0] at step
      rw [bind_eq_ok] at step; obtain ⟨i2, hi2, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨vi, rvi, step⟩ := step
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
      rw [bind_eq_ok] at step; obtain ⟨i3, hi3, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i4, hi4, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨vi1, rvi1, step⟩ := step
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvi1
      rw [bind_eq_ok] at step; obtain ⟨sm2, hsm2, step⟩ := step
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
      obtain ⟨h1, h2⟩ := step
      subst h1 h2
      have i2v := add1_ok _ _ hi2
      have i3v : i3.val = 1 + q.val := by
        have := UScalar.add_equiv 1#usize q; rw [hi3] at this; simp at this; omega
      have i4v : i4.val = i3.val + i.val := by
        have := UScalar.add_equiv i3 i; rw [hi4] at this; simp at this; exact this.2.1
      intro t
      split at hsm2
      · simp at hsm2; subst hsm2; cases t
      · rename_i eqA
        simp at hsm2; subst hsm2
        refine fun k h0 h1 h2 lt => ?_
        by_cases e : k = i.val
        · subst e
          have : ra.val[i2.val] = args.val[i4.val] := UScalar.eq_of_val_eq (by simpa using eqA)
          have e1 : ra.val[i.val + 1] = ra.val[i2.val] := by congr 1; omega
          rw [e1, this]; congr 1; omega
        · exact inv t k h0 h1 h2 (by omega)
    · rw [if_neg inside0] at step; simp at step
  · rintro ⟨sm, i⟩ r inv step
    dsimp only at inv ⊢
    unfold lower_rt.map_get_row_loop.body at step
    dsimp only at step
    by_cases inside0 : i < alloc.vec.Vec.len rd
    · rw [if_pos inside0] at step
      repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
      simp at step
    · rw [if_neg inside0] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t k h0 h1 h2
      have outside : ¬ i.val < rd.val.length := by scalar_tac
      exact inv t k h0 h1 h2 (by omega)

theorem map_get_row_some {row : ssa.SsaInstr} {map : ssa.ValId} {args : Slice ssa.ValId} {q : Usize}
    {fail : Option ssa.BlockId} {len : Usize}
    (h : lower_rt.map_get_row row map args q fail = ok (some len)) :
    MGRow fail row map args.val q.val len.val := by
  unfold lower_rt.map_get_row at h
  cases row <;> (try simp at h)
  rename_i rd po ra rf
  cases po <;> (try simp at h)
  rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
  split at h
  · simp at h
  · rename_i bF
    rw [bind_eq_ok] at h; obtain ⟨i2, hi2, h⟩ := h
    split at h
    · rename_i lenE
      rw [bind_eq_ok] at h; obtain ⟨vi, rvi, h⟩ := h
      obtain ⟨raNe, rfl⟩ := vidx_ok _ _ _ rvi
      split at h
      · rename_i mapE
        rw [bind_eq_ok] at h; obtain ⟨b1, hb1, h⟩ := h
        split at h
        · rename_i b1t
          subst b1t
          have rfE := same_fail_ok hb1
          subst rfE
          rw [bind_eq_ok] at h; obtain ⟨i3, hi3, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i5, hi5, h⟩ := h
          split at h
          · rename_i fits
            rw [bind_eq_ok] at h; obtain ⟨sm, hsm, h⟩ := h
            split at h
            · rename_i smt
              subst smt
              simp only [ok.injEq, Option.some.injEq] at h
              subst h
              have i2v : i2.val = ra.val.length - 1 := by
                have := UScalar.sub_equiv (alloc.vec.Vec.len ra) 1#usize; rw [hi2] at this
                simp at this; omega
              have i3v : i3.val = 1 + q.val := by
                have := UScalar.add_equiv 1#usize q; rw [hi3] at this; simp at this; omega
              have i5v : i5.val = i3.val + rd.val.length := by
                have := UScalar.add_equiv i3 (alloc.vec.Vec.len rd); rw [hi5] at this; simp at this
                exact this.2.1
              have fits' : i5.val ≤ args.val.length := by scalar_tac
              have lenE' : rd.val.length = ra.val.length - 1 := by scalar_tac
              have eqs := mg_row_loop_ok hsm
              refine ⟨rd, ra, rfl, by simp, by simp; omega, ⟨raNe, mapE⟩, by simp; omega,
                fun i h1 h2 => eqs i (by omega) h1 h2⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- `map_get_dsts_ok`: the row's destinations are `dsts[q ..]` (`temp = false`) or the temporaries
`n0 + q ..` (`temp = true`), within the original's destinations. -/
theorem map_get_dsts_ok_spec {rd ra : alloc.vec.Vec ssa.ValId} {po : ssa.PrimOp} {rf : Option ssa.BlockId}
    {dsts : Slice ssa.ValId} {q : Usize} {temp : Bool} {n0 : Usize}
    (h : lower_rt.map_get_dsts_ok (.Prim rd po ra rf) dsts q temp n0 = ok true) :
    q.val + rd.val.length ≤ dsts.val.length ∧
      ∀ i (h1 : i < rd.val.length) (h2 : q.val + i < dsts.val.length),
        (temp = true → rd.val[i].val = n0.val + q.val + i) ∧ (temp = false → rd.val[i] = dsts.val[q.val + i]) := by
  unfold lower_rt.map_get_dsts_ok at h
  dsimp only at h
  rw [bind_eq_ok] at h; obtain ⟨i1, hi1, h⟩ := h
  have i1v : i1.val = q.val + rd.val.length := by
    have := UScalar.add_equiv q (alloc.vec.Vec.len rd); rw [hi1] at this; simp at this; exact this.2.1
  unfold lower_rt.map_get_dsts_ok_loop at h
  refine loop_success _
    (fun (p : Bool × Usize) => p.1 = true → q.val + rd.val.length ≤ dsts.val.length ∧
      ∀ i (h1 : i < rd.val.length) (h2 : q.val + i < dsts.val.length), i < p.2.val →
        (temp = true → rd.val[i].val = n0.val + q.val + i) ∧ (temp = false → rd.val[i] = dsts.val[q.val + i]))
    (fun r => r = true → q.val + rd.val.length ≤ dsts.val.length ∧
      ∀ i (h1 : i < rd.val.length) (h2 : q.val + i < dsts.val.length),
        (temp = true → rd.val[i].val = n0.val + q.val + i) ∧ (temp = false → rd.val[i] = dsts.val[q.val + i]))
    ?_ ?_ _ _ (fun hk => ⟨by simp at hk; scalar_tac, fun i _ _ lt => absurd lt (by simp)⟩) h rfl
  · rintro ⟨okk, i⟩ ⟨okn, i'⟩ inv step
    dsimp only at inv ⊢
    unfold lower_rt.map_get_dsts_ok_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : i < alloc.vec.Vec.len rd
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step; obtain ⟨ok2, hok2, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨i2, hi2, step⟩ := step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2⟩ := step
        subst h1 h2
        have i2v := add1_ok _ _ hi2
        intro t
        obtain ⟨fitsQ, prev⟩ := inv okt
        refine ⟨fitsQ, fun k k1 k2 lt => ?_⟩
        by_cases e : k = i.val
        · subst e
          cases temp
          · simp only [Bool.false_eq_true, if_false] at hok2
            rw [bind_eq_ok] at hok2; obtain ⟨vi, rvi, hok2⟩ := hok2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
            rw [bind_eq_ok] at hok2; obtain ⟨j2, hj2, hok2⟩ := hok2
            rw [bind_eq_ok] at hok2; obtain ⟨vi1, rvi1, hok2⟩ := hok2
            obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rvi1
            have j2v : j2.val = q.val + i.val := by
              have := UScalar.add_equiv q i; rw [hj2] at this; simp at this; exact this.2.1
            split at hok2
            · simp at hok2; subst hok2; cases t
            · rename_i eqD
              refine ⟨(fun h => by cases h), fun _ => ?_⟩
              have : rd.val[i.val] = dsts.val[j2.val] := UScalar.eq_of_val_eq (by simpa using eqD)
              rw [this]; congr 1
          · simp only [if_true] at hok2
            rw [bind_eq_ok] at hok2; obtain ⟨vi, rvi, hok2⟩ := hok2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ rvi
            simp only [lift, bind_ok] at hok2
            rw [bind_eq_ok] at hok2; obtain ⟨j3, hj3, hok2⟩ := hok2
            rw [bind_eq_ok] at hok2; obtain ⟨j4, hj4, hok2⟩ := hok2
            have j3v : j3.val = n0.val + q.val := by
              have := UScalar.add_equiv n0 q; rw [hj3] at this; simp at this; exact this.2.1
            have j4v : j4.val = j3.val + i.val := by
              have := UScalar.add_equiv j3 i; rw [hj4] at this; simp at this; exact this.2.1
            split at hok2
            · simp at hok2; subst hok2; cases t
            · rename_i eqT
              refine ⟨fun _ => ?_, fun h => by cases h⟩
              have hv : rd.val[i.val].val = j4.val := by simpa using eqT
              omega
        · exact prev k k1 k2 (by omega)
      · rw [if_neg inside0] at step; simp at step
    · rw [if_neg okt] at step; simp at step
  · rintro ⟨okk, i⟩ r inv step
    dsimp only at inv ⊢
    unfold lower_rt.map_get_dsts_ok_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : i < alloc.vec.Vec.len rd
      · rw [if_pos inside0] at step
        repeat (first | (rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step) | (erw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step))
        simp at step
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro t
        obtain ⟨fitsQ, prev⟩ := inv t
        have outside : ¬ i.val < rd.val.length := by scalar_tac
        exact ⟨fitsQ, fun k k1 k2 => prev k k1 k2 (by omega)⟩
    · rw [if_neg okt] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t; simp_all

/-- The destinations of a row are `dsts[q ..]` (`temp = false`) or the temporaries `n0 + q ..`. -/
def MGDsts (row : ssa.SsaInstr) (dsts : List ssa.ValId) (q : Nat) (temp : Bool) (n0 : Nat) : Prop :=
  ∃ rd po ra rf, row = .Prim rd po ra rf ∧ q + rd.val.length ≤ dsts.length ∧
    ∀ i (h1 : i < rd.val.length) (h2 : q + i < dsts.length),
      (temp = true → rd.val[i].val = n0 + q + i) ∧ (temp = false → rd.val[i] = dsts[q + i])

theorem mgdsts_of {row : ssa.SsaInstr} {dsts : Slice ssa.ValId} {q : Usize} {temp : Bool} {n0 : Usize}
    {map : ssa.ValId} {args : Slice ssa.ValId} {fail : Option ssa.BlockId} {len : Nat}
    (hrow : MGRow fail row map args.val q.val len)
    (h : lower_rt.map_get_dsts_ok row dsts q temp n0 = ok true) :
    MGDsts row dsts.val q.val temp n0.val := by
  obtain ⟨rd, ra, rfl, -⟩ := hrow
  obtain ⟨fits, each⟩ := map_get_dsts_ok_spec h
  exact ⟨rd, _, ra, fail, rfl, fits, each⟩

/-- What one leading chunk `c` of the lookup split satisfies, at key offset `q`, `len` keys. -/
def MGLead (fail : Option ssa.BlockId) (rows : List ssa.SsaInstr) (L : Nat) (map : ssa.ValId)
    (args dsts : List ssa.ValId) (n0 c q len : Nat) : Prop :=
  ∃ (h1 : c < rows.length) (h2 : L + 1 + c < rows.length),
    MGRow fail rows[c] map args q len ∧ MGRow fail rows[L + 1 + c] map args q len ∧
    MGDsts rows[c] dsts q true n0 ∧ MGDsts rows[L + 1 + c] dsts q false n0

theorem mg_loop_spec {rows : Slice ssa.SsaInstr} {dsts args : Slice ssa.ValId} {fail : Option ssa.BlockId}
    {n0 lead : Usize} {map : ssa.ValId} {r : Bool × Usize}
    (h : lower_rt.map_get_chunks_ok_loop rows dsts args fail n0 true lead map 0#usize 0#usize = ok r) :
    r.1 = true → ∃ Q : Nat → Nat, Q 0 = 0 ∧ Q lead.val = r.2.val ∧
      ∀ c < lead.val, MGLead fail rows.val lead.val map args.val dsts.val n0.val c (Q c) (Q (c + 1) - Q c) ∧
        Q c ≤ Q (c + 1) := by
  unfold lower_rt.map_get_chunks_ok_loop at h
  refine loop_success _
    (fun (p : Bool × Usize × Usize) => p.2.2.val ≤ lead.val ∧ (p.1 = true → ∃ Q : Nat → Nat, Q 0 = 0 ∧
      Q p.2.2.val = p.2.1.val ∧ ∀ c < p.2.2.val, MGLead fail rows.val lead.val map args.val dsts.val n0.val c
        (Q c) (Q (c + 1) - Q c) ∧ Q c ≤ Q (c + 1)))
    (fun r : Bool × Usize => r.1 = true → ∃ Q : Nat → Nat, Q 0 = 0 ∧ Q lead.val = r.2.val ∧
      ∀ c < lead.val, MGLead fail rows.val lead.val map args.val dsts.val n0.val c (Q c) (Q (c + 1) - Q c) ∧
        Q c ≤ Q (c + 1))
    ?_ ?_ _ _ ⟨by simp, fun _ => ⟨fun _ => 0, rfl, by simp, fun c hc => absurd hc (by simp)⟩⟩ h
  · rintro ⟨okk, q, c⟩ ⟨okn, q', c'⟩ ⟨cle, inv⟩ step
    dsimp only at cle inv ⊢
    unfold lower_rt.map_get_chunks_ok_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < lead
      · rw [if_pos inside0] at step
        have inside : c.val < lead.val := by scalar_tac
        rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rsi
        rw [bind_eq_ok] at step; obtain ⟨o, ho, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨⟨ok2, q1⟩, hpair, step⟩ := step
        obtain ⟨c1, hc1, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at step
        obtain ⟨h1, h2, h3⟩ := step
        subst h1 h2 h3
        have c1v := add1_ok _ _ hc1
        refine ⟨by omega, fun t => ?_⟩
        cases o with
        | none => simp at hpair; obtain ⟨h, -⟩ := hpair; subst h; cases t
        | some len =>
          dsimp only at hpair
          rw [bind_eq_ok] at hpair; obtain ⟨i, hi, hpair⟩ := hpair
          rw [bind_eq_ok] at hpair; obtain ⟨i1, hi1, hpair⟩ := hpair
          rw [bind_eq_ok] at hpair; obtain ⟨si1, rsi1, hpair⟩ := hpair
          obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rsi1
          rw [bind_eq_ok] at hpair; obtain ⟨o1, ho1, hpair⟩ := hpair
          rw [bind_eq_ok] at hpair; obtain ⟨again, hagain, hpair⟩ := hpair
          have iv := add1_ok _ _ hi
          have i1v : i1.val = i.val + c.val := by
            have := UScalar.add_equiv i c; rw [hi1] at this; simp at this; exact this.2.1
          split at hpair
          · rename_i againT
            subst againT
            rw [bind_eq_ok] at hpair; obtain ⟨b, hb, hpair⟩ := hpair
            split at hpair
            · rename_i bT
              subst bT
              rw [bind_eq_ok] at hpair; obtain ⟨i2, hi2, hpair⟩ := hpair
              rw [bind_eq_ok] at hpair; obtain ⟨si2, rsi2, hpair⟩ := hpair
              obtain ⟨_, rfl⟩ := sidx_ok _ _ _ rsi2
              rw [bind_eq_ok] at hpair; obtain ⟨b1, hb1, hpair⟩ := hpair
              split at hpair
              · rename_i b1T
                subst b1T
                rw [bind_eq_ok] at hpair; obtain ⟨q2, hq2, hpair⟩ := hpair
                simp only [ok.injEq, Prod.mk.injEq] at hpair
                obtain ⟨hk1, hk2⟩ := hpair
                subst hk1 hk2
                have q2v : q2.val = q.val + len.val := by
                  have := UScalar.add_equiv q len; rw [hq2] at this; simp at this; exact this.2.1
                have i2v : i2.val = i.val + c.val := by
                  have := UScalar.add_equiv i c; rw [hi2] at this; simp at this; exact this.2.1
                cases o1 with
                | none => simp at hagain
                | some len2 =>
                  simp at hagain
                  rw [hagain] at ho1
                  have r0 := map_get_row_some ho
                  have r1 := map_get_row_some ho1
                  obtain ⟨Q, Q0, Qc, prev⟩ := inv okt
                  refine ⟨fun k => if k ≤ c.val then Q k else q2.val, by simp [Q0], by simp [c1v], fun k hk => ?_⟩
                  by_cases e : k = c.val
                  · subst e
                    simp only [le_refl, if_true, show ¬ c.val + 1 ≤ c.val by omega, if_false]
                    have hL : lead.val + 1 + c.val = i1.val := by omega
                    have hL2 : lead.val + 1 + c.val = i2.val := by omega
                    rw [Qc]
                    refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
                    · simpa [q2v] using r0
                    · have : rows.val[lead.val + 1 + c.val] = rows.val[i1.val] := by congr 1
                      rw [this]; simpa [q2v] using r1
                    · simpa using mgdsts_of r0 hb
                    · have : rows.val[lead.val + 1 + c.val] = rows.val[i2.val] := by congr 1
                      rw [this]
                      have r1' : MGRow fail rows.val[i2.val] map args.val q.val len.val := by
                        have : rows.val[i2.val] = rows.val[i1.val] := by congr 1; omega
                        rw [this]; exact r1
                      simpa using mgdsts_of r1' hb1
                  · have hk2 : k < c.val := by omega
                    simp only [show k ≤ c.val by omega, show k + 1 ≤ c.val by omega, if_true]
                    exact prev k hk2
              · simp at hpair; obtain ⟨h, -⟩ := hpair; subst h; cases t
            · simp at hpair; obtain ⟨h, -⟩ := hpair; subst h; cases t
          · simp at hpair; obtain ⟨h, -⟩ := hpair; subst h; cases t
      · rw [if_neg inside0] at step; simp at step
    · rw [if_neg okt] at step; simp at step
  · rintro ⟨okk, q, c⟩ r ⟨cle, inv⟩ step
    dsimp only at cle inv ⊢
    unfold lower_rt.map_get_chunks_ok_loop.body at step
    dsimp only at step
    by_cases okt : okk = true
    · rw [if_pos okt] at step
      by_cases inside0 : c < lead
      · rw [if_pos inside0] at step
        rw [bind_eq_ok] at step; obtain ⟨si, rsi, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨o, ho, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨⟨a2, b2⟩, hpair, step⟩ := step
        obtain ⟨c1, hc1, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rw [if_neg inside0] at step
        simp only [ok.injEq, done.injEq] at step
        subst step
        intro t
        obtain ⟨Q, Q0, Qc, prev⟩ := inv t
        have outside : ¬ c.val < lead.val := by scalar_tac
        have : c.val = lead.val := by omega
        exact ⟨Q, Q0, by rw [← this]; exact Qc, fun k hk => prev k (by omega)⟩
    · rw [if_neg okt] at step
      simp only [ok.injEq, done.injEq] at step
      subst step
      intro t; simp_all

theorem mg_loop_false {rows : Slice ssa.SsaInstr} {dsts args : Slice ssa.ValId} {fail : Option ssa.BlockId}
    {n0 lead : Usize} {map : ssa.ValId} {q c : Usize} {r : Bool × Usize}
    (h : lower_rt.map_get_chunks_ok_loop rows dsts args fail n0 false lead map q c = ok r) : r.1 = false := by
  unfold lower_rt.map_get_chunks_ok_loop at h
  refine loop_success _ (fun p : Bool × Usize × Usize => p.1 = false) (fun r => r.1 = false)
    ?_ ?_ _ _ rfl h
  · rintro ⟨okk, qq, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.map_get_chunks_ok_loop.body] at step
  · rintro ⟨okk, qq, cc⟩ x hx step
    dsimp only at hx; subst hx
    simp [lower_rt.map_get_chunks_ok_loop.body] at step
    rw [← step]

/-- **`map_get_chunks_ok` is sound**: on `true` the rows are the two-pass lookup split of the
original over its keys and destinations, with fresh `Term` temporaries numbered from `n0`. -/
theorem map_get_chunks_ok_spec {rows : Slice ssa.SsaInstr} {dsts args : Slice ssa.ValId}
    {fail : Option ssa.BlockId} {n0 : Usize} {types : Slice ssa.ValType}
    (h : lower_rt.map_get_chunks_ok rows dsts args fail n0 types = ok true) :
    rows.val.length % 2 = 1 ∧ ∃ (ha : 0 < args.val.length), args.val.length = dsts.val.length + 1 ∧
      ∃ Q : Nat → Nat, Q 0 = 0 ∧
        (∀ c < rows.val.length / 2, MGLead fail rows.val (rows.val.length / 2) args.val[0] args.val dsts.val
          n0.val c (Q c) (Q (c + 1) - Q c) ∧ Q c ≤ Q (c + 1)) ∧
        ∃ (hL : rows.val.length / 2 < rows.val.length),
          MGRow fail rows.val[rows.val.length / 2] args.val[0] args.val (Q (rows.val.length / 2))
            (dsts.val.length - Q (rows.val.length / 2)) ∧
          MGDsts rows.val[rows.val.length / 2] dsts.val (Q (rows.val.length / 2)) false n0.val ∧
          Q (rows.val.length / 2) ≤ dsts.val.length ∧
          types.val.length = n0.val + Q (rows.val.length / 2) ∧
          ∀ i (hi : i < types.val.length), n0.val ≤ i → types.val[i] = .Term := by
  unfold lower_rt.map_get_chunks_ok at h
  rw [bind_eq_ok] at h; obtain ⟨i, hi, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ok1, hok1, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨lead, hlead, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨map, hmap, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨ok2, q⟩, hloop, h⟩ := h
  obtain ⟨ok3, hok3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i ok3T
    subst ok3T
    obtain ⟨tlen, tterm⟩ := fresh_terms_ok h
    cases ok2
    · simp at hok3
    · simp only [if_true] at hok3
      cases ok1
      · have := mg_loop_false hloop; simp at this
      · split at hok1
        · rename_i odd
          rw [bind_eq_ok] at hok1; obtain ⟨b, hb, hok1⟩ := hok1
          split at hok1
          · simp at hok1
          · rename_i bF
            rw [bind_eq_ok] at hok1; obtain ⟨i3, hi3, hok1⟩ := hok1
            simp at hok1
            have i3v := add1_ok _ _ hi3
            have argsNe : 0 < args.val.length := by
              cases hr : args.val with
              | nil => simp_all [core.slice.Slice.is_empty, Slice.len]
              | cons _ _ => simp
            have alen : args.val.length = dsts.val.length + 1 := by scalar_tac
            have iv : i.val = rows.val.length % 2 := by
              have := UScalar.rem_spec (Slice.len rows) (y := 2#usize) (by decide)
              rw [hi] at this; simpa using this
            have oddv : rows.val.length % 2 = 1 := by
              have : i.val = 1 := by rw [odd]; rfl
              omega
            have leadv : lead.val = rows.val.length / 2 := by
              have := UScalar.div_spec (Slice.len rows) (y := 2#usize) (by decide)
              rw [hlead] at this; simpa using this
            simp only [if_true] at hmap
            obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hmap
            obtain ⟨Q, Q0, QL, leads⟩ := mg_loop_spec (by simpa using hloop) rfl
            rw [bind_eq_ok] at hok3; obtain ⟨si, rsi, hok3⟩ := hok3
            obtain ⟨hL, rfl⟩ := sidx_ok _ _ _ rsi
            rw [bind_eq_ok] at hok3; obtain ⟨o, ho, hok3⟩ := hok3
            cases o with
            | none => simp at hok3
            | some len =>
              dsimp only at hok3
              rw [bind_eq_ok] at hok3; obtain ⟨i1, hi1, hok3⟩ := hok3
              split at hok3
              · rename_i endE
                have rowL := map_get_row_some ho
                have dstL := mgdsts_of rowL hok3
                have i1v : i1.val = q.val + len.val := by
                  have := UScalar.add_equiv q len; rw [hi1] at this; simp at this; exact this.2.1
                have endv : i1.val = dsts.val.length := by scalar_tac
                refine ⟨oddv, argsNe, alen, Q, Q0, fun c hc => by rw [← leadv] at hc ⊢; exact leads c hc, by omega, ?_, ?_, ?_,
                  by rw [tlen, ← leadv, QL], tterm⟩
                · simp only [← leadv, QL]
                  rw [show dsts.val.length - q.val = len.val by omega]
                  exact rowL
                · simp only [← leadv, QL]
                  exact dstL
                · simp only [← leadv, QL]; omega
              · simp at hok3
        · simp at hok1
  · simp at h

/-! ### The dispatch -/

/-- `split_chunks_ok` on `true` ran one of the three checks on a `Prim` of its kind. -/
theorem split_chunks_ok_cases {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    ∃ dsts op args fail, ins = .Prim dsts op args fail ∧
      ((∃ kind, lower_rt.map_put_kind op = ok kind ∧ kind.val ≠ 0 ∧
          lower_rt.map_put_chain_ok rows kind (alloc.vec.Vec.deref dsts) (alloc.vec.Vec.deref args) fail n0 types =
            ok true) ∨
        (∃ size idxs inplace, op = .UpdateRecord size idxs inplace ∧
          lower_rt.update_record_chain_ok rows size (alloc.vec.Vec.deref idxs) (alloc.vec.Vec.deref dsts)
            (alloc.vec.Vec.deref args) fail n0 types = ok true) ∨
        (op = .MapGetElements ∧
          lower_rt.map_get_chunks_ok rows (alloc.vec.Vec.deref dsts) (alloc.vec.Vec.deref args) fail n0 types =
            ok true)) := by
  unfold lower_rt.split_chunks_ok at h
  cases ins <;> (try simp at h)
  rename_i dsts op args fail
  refine ⟨dsts, op, args, fail, rfl, ?_⟩
  cases op <;> simp only [lower_rt.map_put_kind, bind_ok] at h <;> (try (simp at h; done))
  case MapPutAssoc => exact .inl ⟨1#u8, rfl, by decide, by simpa using h⟩
  case MapPutExact => exact .inl ⟨2#u8, rfl, by decide, by simpa using h⟩
  case UpdateRecord size idxs inplace => exact .inr (.inl ⟨size, idxs, inplace, rfl, by simpa using h⟩)
  case MapGetElements => exact .inr (.inr ⟨rfl, by simpa using h⟩)

/-- Checked rows are not empty. -/
theorem split_chunks_ok_pos {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    0 < rows.val.length := by
  obtain ⟨dsts, op, args, fail, rfl, c⟩ := split_chunks_ok_cases h
  rcases c with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨_, _, _, pos, _⟩ := map_put_chain_ok_spec hk nz hc; exact pos
  · obtain ⟨_, _, _, pos, _⟩ := update_record_chain_ok_spec hc; exact pos
  · obtain ⟨odd, _⟩ := map_get_chunks_ok_spec hc; omega

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Check
