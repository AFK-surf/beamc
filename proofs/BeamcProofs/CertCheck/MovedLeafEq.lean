import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.RouteB.Checker.AllocWord
import BeamcProofs.CertCheck.MemReadSem

/-!
# Leaf-determined word equality for `wexpand_from` and `alloc_word`

Under two path valuations `(E1, ρ1)` and `(E2, ρ2)` of the same final arena `a`:
- `alloc_word` on a record `ps` produces a node whose word is uniquely determined by
  `ρ ps.heap0.val` (`alloc_word_eval_eq`).
- `wexpand_from` (with empty seed) at epoch `ep` produces a node whose word is uniquely determined
  by `ρ` on `alive`, `E.memAt ep.val`, and `E.literal` (`wexpand_from_eval_eq`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.MovedLeafEq

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Wexpand (Grows memo_get_mem RowSound wexpand_from_of alive_leaf_mem
  wArena_get not_overflow_of_grows intern_grows add_grows imm_grows' shift_grows eq_lit_grows row_grows
  is_small_grows no_ovf_grows no_ovf_mul_grows)
open BeamcProofs.RouteB.Checker.AllocWord (Found awl0_found awl1_found awl2_found)
open BeamcProofs.RouteB.Checker.AllocAt (base_off_prefix addrVal_of_sumVal alloc_at_reads)
open BeamcProofs.CertCheck.AddSound (SumVal imm_node imm_grow add_sound alu_sound intern_node)
open BeamcProofs.CertCheck.PathValBridge (SumVal.ofPathVal w_of)
open BeamcProofs.CertCheck.MemReadSem (base_off_sound)
open BeamcProofs.Sim (cmpCond)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev P := certcheck_mach.path_check.P

/-! ## `alloc_word` determinism from `ps.heap0` -/

private theorem base_off_eq {a arP : Arena} {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    {x h : U32} {off : I64}
    (pre : arP.nodes.val <+: a.nodes.val) (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hbo : certcheck_mach.base_off arP x = ok (h, off)) :
    ρ1 x.val = ρ1 h.val + off.bv ∧ ρ2 x.val = ρ2 h.val + off.bv := by
  have hbo' := base_off_prefix hbo pre
  have av1 := addrVal_of_sumVal (SumVal.ofPathVal pv1 small) List.prefix_rfl
  have av2 := addrVal_of_sumVal (SumVal.ofPathVal pv2 small) List.prefix_rfl
  exact ⟨base_off_sound av1 hbo', base_off_sound av2 hbo'⟩

private theorem found_eval_eq {a ar3 arW : Arena} {ps : P} {ws : alloc.vec.Vec U32} {size : I64}
    {found : U32} {tag : U64} {t r : U32} {ar4 ar5 : Arena}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (hF : Found ps ws size found ar3)
    (mem8 : ∀ x : BeamcProofs.RouteB.Checker.AllocAt.Write, x ∈ ps.mem.val → x.2.1 = 8#u8)
    (hwl : ws.val.length < 2 ^ 59)
    (ht : ssa_sym.sym.Arena.imm ar3 tag = ok (t, ar4))
    (hr : ssa_sym.sym.Arena.add ar4 found t false = ok (r, ar5))
    (heq5 : ar5 = arW)
    (pre : arW.nodes.val <+: a.nodes.val) (nov : arW.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hheap0 : ρ1 ps.heap0.val = ρ2 ps.heap0.val) :
    ρ1 r.val = ρ2 r.val := by
  subst heq5
  obtain ⟨arP, hbase, off, t0, tf, hbf, hbt0, -, -, -, -, -, hat⟩ := hF
  have hwl' : (alloc.vec.Vec.deref ws).val.length < 2 ^ 59 := by simpa [alloc.vec.Vec.deref] using hwl
  have pP3 : arP.nodes.val <+: ar3.nodes.val := (alloc_at_reads (ρ := ρ1) hat mem8 hwl').1
  have p34 : ar3.nodes.val <+: ar4.nodes.val := (imm_grow ht).1
  have ha := add_sound (ρ := ρ1) hr
  have p45 : ar4.nodes.val <+: ar5.nodes.val := ha.1
  have pPa : arP.nodes.val <+: a.nodes.val := (pP3.trans (p34.trans p45)).trans pre
  have p4a : ar4.nodes.val <+: a.nodes.val := p45.trans pre
  have nov4 : ar4.overflow = false := not_overflow_of_grows ⟨ha.1, ha.2.1⟩ nov
  obtain ⟨hfound1, hfound2⟩ := base_off_eq pPa small pv1 pv2 hbf
  obtain ⟨ht01, ht02⟩ := base_off_eq pPa small pv1 pv2 hbt0
  have hh_eq : ρ1 hbase.val = ρ2 hbase.val := by
    have e1 : ρ1 hbase.val = ρ1 ps.heap0.val - t0.bv := by rw [ht01]; simp
    have e2 : ρ2 hbase.val = ρ2 ps.heap0.val - t0.bv := by rw [ht02]; simp
    rw [e1, e2, hheap0]
  have hfeq : ρ1 found.val = ρ2 found.val := by rw [hfound1, hfound2, hh_eq]
  have hteq1 := (imm_node ht p4a nov4 (SumVal.ofPathVal pv1 small)).1
  have hteq2 := (imm_node ht p4a nov4 (SumVal.ofPathVal pv2 small)).1
  have hteq : ρ1 t.val = ρ2 t.val := by rw [hteq1, hteq2]
  have hadd1 := (add_sound (ρ := ρ1) hr).2.2 a (SumVal.ofPathVal pv1 small) pre nov
  have hadd2 := (add_sound (ρ := ρ2) hr).2.2 a (SumVal.ofPathVal pv2 small) pre nov
  rw [hadd1, hadd2, hfeq, hteq]

private theorem alloc_word_tail_eq {a ar2 arW : Arena} {ps : P} {ws : alloc.vec.Vec U32}
    {tag : U64} {work1 workOut : U64} {w : U32} {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (run : (do
      let i8 := alloc.vec.Vec.len ws
      let i9 ← lift (UScalar.hcast .I64 i8)
      let size ← 8#i64 * i9
      let (ar3, work2, found) ←
        certcheck_mach.path_check.alloc_word_loop0 ar2 ps.env ps.readable ps.lits ps.lit_at ps.lits_ep
          ps.bars ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0
          ps.room ps.bar_res ps.decided ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive
          ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words work1 ws size ssa_sym.sym.NONE 0#usize
      if found = ssa_sym.sym.NONE
      then ok (ssa_sym.sym.NONE, ar3, work2)
      else do
        let (t, ar4) ← ssa_sym.sym.Arena.imm ar3 tag
        let (r, ar5) ← ssa_sym.sym.Arena.add ar4 found t false
        ok (r, ar5, work2)) = ok (w, arW, workOut))
    (ne : w ≠ ssa_sym.sym.NONE)
    (mem8 : ∀ x : BeamcProofs.RouteB.Checker.AllocAt.Write, x ∈ ps.mem.val → x.2.1 = 8#u8)
    (hwl : ws.val.length < 2 ^ 59)
    (pre : arW.nodes.val <+: a.nodes.val) (nov : arW.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hheap0 : ρ1 ps.heap0.val = ρ2 ps.heap0.val) :
    ρ1 w.val = ρ2 w.val := by
  obtain ⟨i9, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨size, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨ar3, work2, found⟩, hl0, run⟩ := (bind_eq_ok _ _ _).mp run
  change (if found = ssa_sym.sym.NONE then _ else _) = _ at run
  split at run
  · exact absurd (congrArg Prod.fst (Result.ok_injective run)).symm ne
  rename_i hf
  obtain ⟨⟨t, ar4⟩, ht, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, ar5⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
  have hok := Result.ok_injective run
  have hrw : r = w := congrArg Prod.fst hok
  have ha5 : ar5 = arW := congrArg (fun x => x.2.1) hok
  subst hrw
  exact found_eval_eq ((awl0_found hl0).2 hf) mem8 hwl ht hr ha5 pre nov small pv1 pv2 hheap0

private theorem field_words_len {ar ar' : Arena} {ps : P} {items : Slice U32} {depth : U32}
    {work work' : U64} {want out : alloc.vec.Vec U32} :
    ∀ (n : Nat) (i : Usize), items.val.length - i.val ≤ n →
    certcheck_mach.path_check.field_words ar ps items i depth work want = ok (some out, ar', work') →
    out.val.length = want.val.length + (items.val.length - i.val) := by
  intro n
  induction n generalizing ar work want with
  | zero =>
    intro i hi h
    unfold certcheck_mach.path_check.field_words at h
    by_cases hge : i >= Slice.len items
    · rw [if_pos hge] at h
      have ho := congrArg (fun x => x.1) (Result.ok_injective h)
      cases ho
      have : i.val ≥ items.val.length := by simpa [Slice.len] using hge
      omega
    · have : i.val < items.val.length := by
        simpa [Slice.len, not_le] using hge
      omega
  | succ k ih =>
    intro i hi h
    unfold certcheck_mach.path_check.field_words at h
    by_cases hge : i >= Slice.len items
    · rw [if_pos hge] at h
      have ho := congrArg (fun x => x.1) (Result.ok_injective h)
      cases ho
      have : i.val ≥ items.val.length := by simpa [Slice.len] using hge
      omega
    · rw [if_neg hge] at h
      obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨w, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · cases Result.ok_injective h
      · obtain ⟨want1, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hlt : i.val < items.val.length := by
          simpa [Slice.len, not_le] using hge
        have hi1v : i1.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi1] at this; simpa using this.2.1
        have hp : want1.val.length = want.val.length + 1 := by
          have := BeamcProofs.Ssa.push_ok _ _ _ hpush
          simp [this]
        have := ih i1 (by omega) h
        omega

/-- **`alloc_word` returns a word determined solely by `ρ ps.heap0.val`.** -/
theorem alloc_word_eval_eq {a ar arW : Arena} {ps : P} {v d w : U32} {work work1 : U64}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (run : certcheck_mach.path_check.alloc_word ar ps v d work = ok (w, arW, work1))
    (ne : w ≠ ssa_sym.sym.NONE)
    (mem8 : ∀ x : BeamcProofs.RouteB.Checker.AllocAt.Write, x ∈ ps.mem.val → x.2.1 = 8#u8)
    (pre : arW.nodes.val <+: a.nodes.val) (nov : arW.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hheap0 : ρ1 ps.heap0.val = ρ2 ps.heap0.val) :
    ρ1 w.val = ρ2 w.val := by
  have none_of : ∀ {b : Arena} {c : U64}, ok (ssa_sym.sym.NONE, b, c) = ok (w, arW, work1) → False :=
    fun h => ne (congrArg Prod.fst (Result.ok_injective h)).symm
  unfold certcheck_mach.path_check.alloc_word at run
  by_cases h1 : d > 64#u32
  · rw [if_pos h1] at run; exact (none_of run).elim
  rw [if_neg h1] at run
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos h2] at run; exact (none_of run).elim
  rw [if_neg h2] at run
  by_cases h3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos h3] at run; exact (none_of run).elim
  rw [if_neg h3] at run
  by_cases h4 : ps.room <= 0#i64
  · rw [if_pos h4] at run; exact (none_of run).elim
  rw [if_neg h4] at run
  obtain ⟨nd, -, run⟩ := (bind_eq_ok _ _ _).mp run
  cases nd with
  | Op op l n1 =>
    dsimp only at run
    by_cases htup : op = ssa_sym.ssa.OP_MAKE_TUPLE
    · rw [if_pos htup] at run
      obtain ⟨n2, -, run⟩ := (bind_eq_ok _ _ _).mp run
      cases n2 with
      | Int k =>
        dsimp only at run
        by_cases hk0 : k >= 0#i64
        · rw [if_pos hk0] at run
          obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          by_cases hlt : i < i1
          · rw [if_pos hlt] at run
            obtain ⟨arity, -, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨b, items⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
            cases b with
            | false => exact (none_of run).elim
            | true =>
              obtain ⟨i3, -, run⟩ := (bind_eq_ok _ _ _).mp run
              by_cases hne : i3 != arity
              · rw [if_pos hne] at run; exact (none_of run).elim
              rw [if_neg hne] at run
              by_cases hmax : alloc.vec.Vec.len items > certcheck_mach.path_check.MAX_ALLOC_FIELDS
              · rw [if_pos hmax] at run; exact (none_of run).elim
              rw [if_neg hmax] at run
              obtain ⟨i5, -, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨i6, -, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨i7, ar1⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨want, hwant, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨o, ar2, work1'⟩, hfw, run⟩ := (bind_eq_ok _ _ _).mp run
              cases o with
              | none => exact (none_of run).elim
              | some ws =>
                have hwl : ws.val.length < 2 ^ 59 := by
                  have hmax' : items.val.length ≤ certcheck_mach.path_check.MAX_ALLOC_FIELDS.val := by
                    simpa [not_lt] using hmax
                  have hfw' := field_words_len (alloc.vec.Vec.deref items).val.length 0#usize (by omega) hfw
                  have hwl0 : want.val.length = 1 := by
                    have hp := BeamcProofs.Ssa.push_ok _ _ _ hwant
                    simp [hp, alloc.vec.Vec.new]
                  have hd : (alloc.vec.Vec.deref items).val.length = items.val.length := by
                    simp [alloc.vec.Vec.deref]
                  have hm : certcheck_mach.path_check.MAX_ALLOC_FIELDS.val < 2 ^ 58 := by
                    unfold certcheck_mach.path_check.MAX_ALLOC_FIELDS; decide
                  omega
                exact alloc_word_tail_eq run ne mem8 hwl pre nov small pv1 pv2 hheap0
          · rw [if_neg hlt] at run; exact (none_of run).elim
        · rw [if_neg hk0] at run; exact (none_of run).elim
      | _ => exact (none_of run).elim
    · rw [if_neg htup] at run
      by_cases hcons : op = ssa_sym.ssa.OP_MAKE_CONS
      · rw [if_pos hcons] at run
        obtain ⟨⟨a0, ar1, work1'⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨b0, ar2, work2'⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
        change (if a0 = ssa_sym.sym.NONE then _ else _) = _ at run
        split at run
        · exact (none_of run).elim
        change (if b0 = ssa_sym.sym.NONE then _ else _) = _ at run
        split at run
        · exact (none_of run).elim
        obtain ⟨want, hw0, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨want1, hw1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨size, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨ar3, work3', found⟩, hl1, run⟩ := (bind_eq_ok _ _ _).mp run
        change (if found = ssa_sym.sym.NONE then _ else _) = _ at run
        split at run
        · exact (none_of run).elim
        rename_i hf
        obtain ⟨⟨t, ar4⟩, ht, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨r, ar5⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
        have hok := Result.ok_injective run
        have hrw : r = w := congrArg Prod.fst hok
        have ha5 : ar5 = arW := congrArg (fun x => x.2.1) hok
        subst hrw
        have hwl1 : want1.val.length < 2 ^ 59 := by
          have h0 := BeamcProofs.Ssa.push_ok _ _ _ hw0
          have h1 := BeamcProofs.Ssa.push_ok _ _ _ hw1
          rw [h1, h0]; simp [alloc.vec.Vec.new]
        exact found_eval_eq ((awl1_found hl1).2 hf) mem8 hwl1 ht hr ha5 pre nov small pv1 pv2 hheap0
      · rw [if_neg hcons] at run
        by_cases hfb : op = ssa_sym.ssa.OP_FLOAT_BOX
        · rw [if_pos hfb] at run
          obtain ⟨⟨fa_w, ar1, work1'⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
          change (if fa_w = ssa_sym.sym.NONE then _ else _) = _ at run
          split at run
          · exact (none_of run).elim
          obtain ⟨i0, -, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨i2, ar2⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
          try dsimp only at run
          obtain ⟨want, hw0, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨want1, hw1, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨i4, -, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨size, -, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨ar3, work2', found⟩, hl2, run⟩ := (bind_eq_ok _ _ _).mp run
          change (if found = ssa_sym.sym.NONE then _ else _) = _ at run
          split at run
          · exact (none_of run).elim
          rename_i hf
          obtain ⟨⟨t, ar4⟩, ht, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r, ar5⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hok := Result.ok_injective run
          have hrw : r = w := congrArg Prod.fst hok
          have ha5 : ar5 = arW := congrArg (fun x => x.2.1) hok
          subst hrw
          have hwl1 : want1.val.length < 2 ^ 59 := by
            have h0 := BeamcProofs.Ssa.push_ok _ _ _ hw0
            have h1 := BeamcProofs.Ssa.push_ok _ _ _ hw1
            rw [h1, h0]; simp [alloc.vec.Vec.new]
          exact found_eval_eq ((awl2_found hl2).2 hf) mem8 hwl1 ht hr ha5 pre nov small pv1 pv2 hheap0
        · rw [if_neg hfb] at run; exact (none_of run).elim
  | _ => exact (none_of run).elim

/-! ## `wexpand_from` determinism from `alive`, `E.memAt`, and `E.literal` -/

private theorem imm_same {ar ar' a : Arena} {c : U64} {r : U32} {E1 E2 : WEnv}
    {ρ1 ρ2 : Nat → BitVec 64} (h : ssa_sym.sym.Arena.imm ar c = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2) :
    ρ1 r.val = ρ2 r.val := by
  rw [(imm_node h pre nov' (SumVal.ofPathVal pv1 small)).1,
      (imm_node h pre nov' (SumVal.ofPathVal pv2 small)).1]

private theorem add_same {ar ar' a : Arena} {x y : U32} {neg : Bool} {r : U32}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (h : ssa_sym.sym.Arena.add ar x y neg = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hx : ρ1 x.val = ρ2 x.val) (hy : ρ1 y.val = ρ2 y.val) :
    ρ1 r.val = ρ2 r.val := by
  rw [(add_sound (ρ := ρ1) h).2.2 a (SumVal.ofPathVal pv1 small) pre nov',
      (add_sound (ρ := ρ2) h).2.2 a (SumVal.ofPathVal pv2 small) pre nov', hx, hy]

private theorem alu_same {ar ar' a : Arena} {op : beamc_core.mach.AluOp} {x y : U32} {r : U32}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (h : ssa_sym.sym.Arena.alu ar op x y = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hx : ρ1 x.val = ρ2 x.val) (hy : ρ1 y.val = ρ2 y.val) :
    ρ1 r.val = ρ2 r.val := by
  rw [(alu_sound (ρ := ρ1) h).2 a (SumVal.ofPathVal pv1 small) pre nov',
      (alu_sound (ρ := ρ2) h).2 a (SumVal.ofPathVal pv2 small) pre nov', hx, hy]

private theorem shift_same {ar ar' a : Arena} {op : beamc_core.mach.ShiftOp} {x : U32} {amt : U8}
    {r : U32} {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (h : ssa_sym.sym.Arena.shift ar op x amt = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hx : ρ1 x.val = ρ2 x.val) :
    ρ1 r.val = ρ2 r.val := by
  unfold ssa_sym.sym.Arena.shift at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn0 : n = 0#u32
  · rw [if_pos hn0] at h
    have hr : r = x := (congrArg Prod.fst (Result.ok_injective h)).symm
    rw [hr]; exact hx
  rw [if_neg hn0] at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hn, -, -⟩ := intern_node h pre nov'
    have hw : (wArena a)[r.val]? = some (.Shift i1 x i2) := by
      rw [w_of hn]; rfl
    have hcode : shiftOfCode i1.val = some op := by
      cases op <;> simp [ssa_sym.sym.shift_code] at hi1 <;> subst hi1 <;> rfl
    have s1 := pv1.shift r.val i1 x i2 op hw hcode
    have s2 := pv2.shift r.val i1 x i2 op hw hcode
    simp only [u] at s1 s2
    rw [s1, s2, hx]
  | some c =>
    dsimp only at h
    obtain ⟨rv, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact imm_same h pre nov' small pv1 pv2

private theorem setCC_same {ar ar' a : Arena} {cc : U8} {x y : U32} {r : U32}
    {cond : beamc_core.mach.Cond} {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64}
    (h : ssa_sym.sym.Arena.intern ar (.SetCC cc x y) = ok (r, ar'))
    (hcode : condOfCode cc.val = some cond)
    (htot : ∀ u v : BitVec 64, ∃ b, cmpCond cond u v = some b)
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hx : ρ1 x.val = ρ2 x.val) (hy : ρ1 y.val = ρ2 y.val) :
    ρ1 r.val = ρ2 r.val := by
  obtain ⟨hn, -, -⟩ := intern_node h pre nov'
  have hw : (wArena a)[r.val]? = some (.SetCC cc x y) := by
    rw [w_of hn]; rfl
  obtain ⟨b, hb⟩ := htot (ρ1 x.val) (ρ1 y.val)
  have hb2 : cmpCond cond (ρ2 x.val) (ρ2 y.val) = some b := by simpa only [hx, hy] using hb
  have s1 := pv1.setCC r.val cc x y cond b hw hcode (by simpa only [u] using hb)
  have s2 := pv2.setCC r.val cc x y cond b hw hcode (by simpa only [u] using hb2)
  rw [s1, s2]

private theorem load_same {ar ar' a : Arena} {addr ep : U32} {r : U32}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64} {m : BeamcProofs.Sim.Memory}
    (h : ssa_sym.sym.Arena.intern ar (.Load addr ep) = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hm1 : E1.memAt ep.val = some m) (hm2 : E2.memAt ep.val = some m)
    (haddr : ρ1 addr.val = ρ2 addr.val) :
    ρ1 r.val = ρ2 r.val := by
  obtain ⟨hn, -, -⟩ := intern_node h pre nov'
  have hw : (wArena a)[r.val]? = some (.Load addr ep) := by
    rw [w_of hn]; rfl
  have s1 := pv1.load r.val addr ep m hw hm1
  have s2 := pv2.load r.val addr ep m hw hm2
  simp only [u] at s1 s2
  rw [s1, s2, haddr]

private theorem cons_load_same {ar ar1 ar2 ar' a : Arena}
    {d : U64} {a0 addr dd r ep' : U32}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64} {m : BeamcProofs.Sim.Memory}
    (hdd : ssa_sym.sym.Arena.imm ar d = ok (dd, ar1))
    (haddr : ssa_sym.sym.Arena.add ar1 a0 dd false = ok (addr, ar2))
    (hload : ssa_sym.sym.Arena.intern ar2 (.Load addr ep') = ok (r, ar'))
    (pre : ar'.nodes.val <+: a.nodes.val) (nov' : ar'.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hm1 : E1.memAt ep'.val = some m) (hm2 : E2.memAt ep'.val = some m)
    (ha0 : ρ1 a0.val = ρ2 a0.val) :
    ρ1 r.val = ρ2 r.val := by
  have nov2 : ar2.overflow = false := not_overflow_of_grows (intern_grows hload) nov'
  have nov1 : ar1.overflow = false := not_overflow_of_grows (add_grows haddr) nov2
  have p2a : ar2.nodes.val <+: a.nodes.val := (intern_grows hload).1.trans pre
  have p1a : ar1.nodes.val <+: a.nodes.val := (add_grows haddr).1.trans p2a
  have hdeq := imm_same hdd p1a nov1 small pv1 pv2
  have haeq := add_same haddr p2a nov2 small pv1 pv2 ha0 hdeq
  exact load_same hload pre nov' pv1 pv2 hm1 hm2 haeq

/-- **`wexpand_from` (with empty seed) returns a word determined solely by `ρ` on `alive`,
`E.memAt ep.val`, and `E.literal`.** -/
theorem wexpand_from_eval_eq {a ar arW : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {seed : Slice (U32 × U32)} {n ep w : U32} {work work1 : U64}
    {E1 E2 : WEnv} {ρ1 ρ2 : Nat → BitVec 64} {m : BeamcProofs.Sim.Memory}
    (h : certcheck_word.wexpand_from ar lits alive seed n ep work = ok (w, arW, work1))
    (hs : seed.val = []) (ne : w ≠ ssa_sym.sym.NONE)
    (pre : arW.nodes.val <+: a.nodes.val) (nov : arW.overflow = false)
    (small : a.nodes.val.length ≤ 4294967295)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena a))
    (pv1 : PathVal (wArena a) E1 ρ1) (pv2 : PathVal (wArena a) E2 ρ2)
    (hm1 : E1.memAt ep.val = some m) (hm2 : E2.memAt ep.val = some m)
    (hl : E1.literal = E2.literal)
    (ha : ∀ z ∈ alive.val, ρ1 z.val = ρ2 z.val) :
    ρ1 w.val = ρ2 w.val := by
  have none_val : (ssa_sym.sym.NONE : U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  have get_ne_none : ∀ {ar0 : Arena} {id : U32} {nd : BeamcCore.Opt.ssa_sym.sym.Node},
      ar0.nodes.val.length ≤ 4294967295 →
      ssa_sym.sym.Arena.get ar0 id = ok nd →
      id ≠ ssa_sym.sym.NONE := by
    intro ar0 id nd hlen hg hnone
    subst hnone
    unfold ssa_sym.sym.Arena.get alloc.vec.Vec.index at hg
    simp only [Slice.index_usize] at hg
    obtain ⟨i, hi, hg⟩ := (bind_eq_ok _ _ _).mp hg
    have hiv : i.val = 4294967295 := by
      have h' := Result.ok_injective hi
      subst h'
      have hnb : 32 ≤ UScalarTy.Usize.numBits := by
        show 32 ≤ System.Platform.numBits
        cases System.Platform.numBits_eq <;> omega
      rw [UScalar.cast_val_eq, none_val]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 4294967295 < 2 ^ 32) (Nat.pow_le_pow_right (by omega) hnb))
    split at hg
    · simp at hg
    · rename_i x hx
      have hlt : i.val < ar0.nodes.val.length := (List.getElem?_eq_some_iff.mp hx).1
      omega
  have flatten_ne_none : ∀ {ar0 : Arena} {id : U32} {sign : Bool}
      {terms terms' : alloc.vec.Vec (U32 × Bool)} {k k' : U64},
      ar0.nodes.val.length ≤ 4294967295 →
      ssa_sym.sym.Arena.flatten ar0 id sign terms k = ok (true, terms', k') →
      id ≠ ssa_sym.sym.NONE := by
    intro ar0 id sign terms terms' k k' hlen hf
    unfold ssa_sym.sym.Arena.flatten at hf
    dsimp only at hf
    by_cases hgt : alloc.vec.Vec.len terms > ssa_sym.sym.MAX_TERMS
    · rw [if_pos hgt] at hf; cases Result.ok_injective hf
    · rw [if_neg hgt] at hf
      obtain ⟨nd, hnd, -⟩ := (bind_eq_ok _ _ _).mp hf
      exact get_ne_none hlen hnd
  have add_ne_none : ∀ {ar0 ar1 a' : Arena} {x y r : U32} {neg : Bool},
      ar0.nodes.val.length ≤ 4294967295 →
      a'.nodes.val.length ≤ 4294967295 →
      ar1.nodes.val <+: a'.nodes.val → ar1.overflow = false →
      BeamcProofs.SsaSym.W.Arena.WF (wArena a') →
      ssa_sym.sym.Arena.add ar0 x y neg = ok (r, ar1) →
      x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE := by
    intro ar0 ar1 a' x y r neg hlen hsm' p1a nov1 wf'' hadd
    unfold ssa_sym.sym.Arena.add at hadd
    obtain ⟨⟨ok1, terms1, k1⟩, hfx, hadd⟩ := (bind_eq_ok _ _ _).mp hadd
    obtain ⟨⟨terms2, k2, ok2⟩, hfy, hadd⟩ := (bind_eq_ok _ _ _).mp hadd
    cases ok1 with
    | true =>
      obtain ⟨⟨ok3, terms3, k3⟩, hfy', hfy⟩ := (bind_eq_ok _ _ _).mp hfy
      cases ok3 with
      | true =>
        exact ⟨flatten_ne_none hlen hfx, flatten_ne_none hlen hfy'⟩
      | false =>
        have hok := Result.ok_injective hfy
        have ho2 : ok2 = false := (congrArg (fun z => z.2.2) hok).symm
        subst ho2
        change (do let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub x y) else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add x y)
                   ssa_sym.sym.Arena.intern ar0 n) = ok (r, ar1) at hadd
        have ⟨hrl, hlt⟩ : r.val < a'.nodes.val.length ∧ x.val < r.val ∧ y.val < r.val := by
          cases neg with
          | true =>
            obtain ⟨hn, -, -⟩ := intern_node (by simpa using hadd) p1a nov1
            have hw : (wArena a')[r.val]? = some (.Sub x y) := by rw [w_of hn]; rfl
            have h1 : r.val < a'.nodes.val.length := by have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
            have h2 := wf'' r.val _ hw; simp only [u] at h2
            exact ⟨h1, h2⟩
          | false =>
            obtain ⟨hn, -, -⟩ := intern_node (by simpa using hadd) p1a nov1
            have hw : (wArena a')[r.val]? = some (.Add x y) := by rw [w_of hn]; rfl
            have h1 : r.val < a'.nodes.val.length := by have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
            have h2 := wf'' r.val _ hw; simp only [u] at h2
            exact ⟨h1, h2⟩
        exact ⟨fun hx => by rw [hx, none_val] at hlt; omega,
               fun hy => by rw [hy, none_val] at hlt; omega⟩
    | false =>
      have hok := Result.ok_injective hfy
      have ho2 : ok2 = false := (congrArg (fun z => z.2.2) hok).symm
      subst ho2
      change (do let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub x y) else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add x y)
                 ssa_sym.sym.Arena.intern ar0 n) = ok (r, ar1) at hadd
      have ⟨hrl, hlt⟩ : r.val < a'.nodes.val.length ∧ x.val < r.val ∧ y.val < r.val := by
        cases neg with
        | true =>
          obtain ⟨hn, -, -⟩ := intern_node (by simpa using hadd) p1a nov1
          have hw : (wArena a')[r.val]? = some (.Sub x y) := by rw [w_of hn]; rfl
          have h1 : r.val < a'.nodes.val.length := by have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
          have h2 := wf'' r.val _ hw; simp only [u] at h2
          exact ⟨h1, h2⟩
        | false =>
          obtain ⟨hn, -, -⟩ := intern_node (by simpa using hadd) p1a nov1
          have hw : (wArena a')[r.val]? = some (.Add x y) := by rw [w_of hn]; rfl
          have h1 : r.val < a'.nodes.val.length := by have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
          have h2 := wf'' r.val _ hw; simp only [u] at h2
          exact ⟨h1, h2⟩
      exact ⟨fun hx => by rw [hx, none_val] at hlt; omega,
             fun hy => by rw [hy, none_val] at hlt; omega⟩
  have is_small_ne_none : ∀ {ar0 ar1 : Arena} {x : U32} {b : Bool},
      ar0.nodes.val.length ≤ 4294967295 →
      certcheck_word.is_small ar0 lits x = ok (b, ar1) → x ≠ ssa_sym.sym.NONE := by
    intro ar0 ar1 x b hlen hs
    unfold certcheck_word.is_small at hs
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp hs
    unfold ssa_sym.sym.Arena.imm_of at ho
    obtain ⟨nd, hnd, -⟩ := (bind_eq_ok _ _ _).mp ho
    exact get_ne_none hlen hnd
  have mul_same_of : ∀ {arX arY a' : Arena} {E1' E2' : WEnv} {x y r0 : U32},
      arY.nodes.val <+: a'.nodes.val → arY.overflow = false →
      a'.nodes.val.length ≤ 4294967295 →
      BeamcProofs.SsaSym.W.Arena.WF (wArena a') →
      PathVal (wArena a') E1' ρ1 → PathVal (wArena a') E2' ρ2 →
      ssa_sym.sym.Arena.alu arX beamc_core.mach.AluOp.Mul x y = ok (r0, arY) →
      (x ≠ ssa_sym.sym.NONE → ρ1 x.val = ρ2 x.val) →
      (y ≠ ssa_sym.sym.NONE → ρ1 y.val = ρ2 y.val) →
      ρ1 r0.val = ρ2 r0.val := by
    intro arX arY a' E1' E2' x y r0 p1a nov1' sm' wf'' pv1' pv2' hmul hxeq hyeq
    have hmul0 := hmul
    unfold ssa_sym.sym.Arena.alu at hmul
    obtain ⟨ca, -, hmul⟩ := (bind_eq_ok _ _ _).mp hmul
    obtain ⟨cb, -, hmul⟩ := (bind_eq_ok _ _ _).mp hmul
    dsimp only at hmul
    cases ca with
    | none =>
      obtain ⟨⟨u1, v1⟩, huv, hmul⟩ := (bind_eq_ok _ _ _).mp hmul
      obtain ⟨hn, -, -⟩ := intern_node hmul p1a nov1'
      have hw : (wArena a')[r0.val]? = some (.Mul u1 v1) := by rw [w_of hn]; rfl
      have h1 : r0.val < a'.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
      have hlt := wf'' r0.val _ hw; simp only [u] at hlt
      have hne_u : u1 ≠ ssa_sym.sym.NONE := fun h => by rw [h, none_val] at hlt; omega
      have hne_v : v1 ≠ ssa_sym.sym.NONE := fun h => by rw [h, none_val] at hlt; omega
      have hna_nb : x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE := by
        split at huv <;> cases Result.ok_injective huv
        · exact ⟨hne_u, hne_v⟩
        · exact ⟨hne_v, hne_u⟩
      exact alu_same hmul0 p1a nov1' sm' pv1' pv2' (hxeq hna_nb.1) (hyeq hna_nb.2)
    | some _ =>
      cases cb with
      | none =>
        obtain ⟨⟨u1, v1⟩, huv, hmul⟩ := (bind_eq_ok _ _ _).mp hmul
        obtain ⟨hn, -, -⟩ := intern_node hmul p1a nov1'
        have hw : (wArena a')[r0.val]? = some (.Mul u1 v1) := by rw [w_of hn]; rfl
        have h1 : r0.val < a'.nodes.val.length := by
          have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
        have hlt := wf'' r0.val _ hw; simp only [u] at hlt
        have hne_u : u1 ≠ ssa_sym.sym.NONE := fun h => by rw [h, none_val] at hlt; omega
        have hne_v : v1 ≠ ssa_sym.sym.NONE := fun h => by rw [h, none_val] at hlt; omega
        have hna_nb : x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE := by
          split at huv <;> cases Result.ok_injective huv
          · exact ⟨hne_u, hne_v⟩
          · exact ⟨hne_v, hne_u⟩
        exact alu_same hmul0 p1a nov1' sm' pv1' pv2' (hxeq hna_nb.1) (hyeq hna_nb.2)
      | some _ =>
        obtain ⟨_, -, hmul⟩ := (bind_eq_ok _ _ _).mp hmul
        exact imm_same hmul p1a nov1' sm' pv1' pv2'
  let G : Arena → U32 → U32 → Prop := fun ar0 _x r =>
    ∀ (a' : Arena) (E1' E2' : WEnv),
      ar0.nodes.val <+: a'.nodes.val → ar0.overflow = false →
      a'.nodes.val.length ≤ 4294967295 →
      BeamcProofs.SsaSym.W.Arena.WF (wArena a') →
      PathVal (wArena a') E1' ρ1 → PathVal (wArena a') E2' ρ2 →
      E1'.memAt ep.val = some m → E2'.memAt ep.val = some m →
      E1'.literal = E2'.literal →
      (∀ z ∈ alive.val, ρ1 z.val = ρ2 z.val) → ρ1 r.val = ρ2 r.val
  have mono : ∀ ar0 ar1 x r, Grows ar0 ar1 → G ar0 x r → G ar1 x r := fun ar0 _ _ _ g hg =>
    fun a' E1' E2' p o sm wf' pv1' pv2' hm1' hm2' hl' ha' =>
      hg a' E1' E2' (g.1.trans p) (not_overflow_of_grows g o) sm wf' pv1' pv2' hm1' hm2' hl' ha'
  have reb : RowSound lits alive ep G := by
    intro ar0 memo top r ar1 hr
    have hgr := row_grows hr
    refine ⟨hgr, fun hne hmemo _ a' E1' E2' pre' nov1 sm wf' pv1' pv2' hm1' hm2' hl' ha' => ?_⟩
    have setCC_ne_none : ∀ {arX arY : Arena} {cc : U8} {x y r0 : U32},
        arY.nodes.val <+: a'.nodes.val → arY.overflow = false →
        ssa_sym.sym.Arena.intern arX (.SetCC cc x y) = ok (r0, arY) →
        x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE := by
      intro arX arY cc x y r0 p1a nov1' hi
      obtain ⟨hn, -, -⟩ := intern_node hi p1a nov1'
      have hw : (wArena a')[r0.val]? = some (.SetCC cc x y) := by rw [w_of hn]; rfl
      have hlt := wf' r0.val _ hw
      simp only [u] at hlt
      have hrl : r0.val < a'.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
      exact ⟨fun hx => by rw [hx, none_val] at hlt; omega,
             fun hy => by rw [hy, none_val] at hlt; omega⟩
    have shift4_same_ne : ∀ {arX arY : Arena} {op : beamc_core.mach.ShiftOp} {x r0 : U32},
        ssa_sym.sym.Arena.shift arX op x 4#u8 = ok (r0, arY) →
        arY.nodes.val <+: a'.nodes.val → arY.overflow = false →
        (x ≠ ssa_sym.sym.NONE → ρ1 x.val = ρ2 x.val) →
        ρ1 r0.val = ρ2 r0.val := by
      intro arX arY op x r0 hs p1a nov1' hx
      unfold ssa_sym.sym.Arena.shift at hs
      obtain ⟨i, hi, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨n, hn, hs⟩ := (bind_eq_ok _ _ _).mp hs
      have hnn : n ≠ 0#u32 := by
        intro h0
        have hi' : i = 4#u8 := (Result.ok_injective hi).symm
        subst hi'
        have hn' : n = (4#u8 &&& 63#u8).cast .U32 := (Result.ok_injective hn).symm
        rw [hn'] at h0
        have : (4#u8 &&& 63#u8).val = 0 := by
          have := congrArg UScalar.val h0
          simpa [UScalar.cast_val_eq] using this
        revert this; decide
      rw [if_neg hnn] at hs
      obtain ⟨o, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
      cases o with
      | none =>
        dsimp only at hs
        obtain ⟨i1, hi1, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨i2, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨hn', -, -⟩ := intern_node hs p1a nov1'
        have hw : (wArena a')[r0.val]? = some (.Shift i1 x i2) := by rw [w_of hn']; rfl
        have hlt : x.val < r0.val := wf' r0.val _ hw
        have hrl : r0.val < a'.nodes.val.length := by
          have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
        have hxn : x ≠ ssa_sym.sym.NONE := fun h => by rw [h, none_val] at hlt; omega
        have hcode : shiftOfCode i1.val = some op := by
          cases op <;> simp [ssa_sym.sym.shift_code] at hi1 <;> subst hi1 <;> rfl
        have s1 := pv1'.shift r0.val i1 x i2 op hw hcode
        have s2 := pv2'.shift r0.val i1 x i2 op hw hcode
        simp only [u] at s1 s2
        rw [s1, s2, hx hxn]
      | some c =>
        dsimp only at hs
        obtain ⟨rv, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        exact imm_same hs p1a nov1' sm pv1' pv2'
    have nov0 : ar0.overflow = false := not_overflow_of_grows hgr nov1
    unfold certcheck_word.row at hr
    obtain ⟨nd, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
    cases nd with
    | Val _ =>
      obtain ⟨i, hi, hr⟩ := (bind_eq_ok _ _ _).mp hr
      have hok := Result.ok_injective hr
      have hir : i = r := congrArg Prod.fst hok
      subst hir
      have ⟨heq, hmem⟩ := (by
        unfold certcheck_word.alive_leaf at hi
        obtain ⟨found, -, hi⟩ := (bind_eq_ok _ _ _).mp hi
        split at hi
        · cases Result.ok_injective hi
          exact ⟨rfl, BeamcProofs.RouteB.Cut.Wexpand.alive_leaf_mem (by unfold certcheck_word.alive_leaf; simp [*]) hne⟩
        · cases Result.ok_injective hi; exact absurd rfl hne : i = top ∧ top ∈ alive.val)
      rw [heq]; exact ha' _ hmem
    | Fresh _ =>
      obtain ⟨i, hi, hr⟩ := (bind_eq_ok _ _ _).mp hr
      have hok := Result.ok_injective hr
      have hir : i = r := congrArg Prod.fst hok
      subst hir
      have ⟨heq, hmem⟩ := (by
        unfold certcheck_word.alive_leaf at hi
        obtain ⟨found, -, hi⟩ := (bind_eq_ok _ _ _).mp hi
        split at hi
        · cases Result.ok_injective hi
          exact ⟨rfl, BeamcProofs.RouteB.Cut.Wexpand.alive_leaf_mem (by unfold certcheck_word.alive_leaf; simp [*]) hne⟩
        · cases Result.ok_injective hi; exact absurd rfl hne : i = top ∧ top ∈ alive.val)
      rw [heq]; exact ha' _ hmem
    | Int c =>
      dsimp only at hr
      obtain ⟨i, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨i1, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      split at hr
      · split at hr
        · obtain ⟨i2, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
          obtain ⟨i3, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
          obtain ⟨i4, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
          exact imm_same hr pre' nov1 sm pv1' pv2'
        · cases Result.ok_injective hr; exact absurd rfl hne
      · cases Result.ok_injective hr; exact absurd rfl hne
    | AtomC _ =>
      dsimp only at hr
      obtain ⟨i, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨i1, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨i2, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      exact imm_same hr pre' nov1 sm pv1' pv2'
    | NilC => exact imm_same hr pre' nov1 sm pv1' pv2'
    | I64C _ =>
      dsimp only at hr
      obtain ⟨i, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
      exact imm_same hr pre' nov1 sm pv1' pv2'
    | BoolC _ =>
      dsimp only at hr
      split at hr <;> exact imm_same hr pre' nov1 sm pv1' pv2'
    | F64C _ => exact imm_same hr pre' nov1 sm pv1' pv2'
    | LitC k =>
      dsimp only at hr
      obtain ⟨hn, -, -⟩ := intern_node hr pre' nov1
      have h1' := pv1'.literal r.val k (by rw [wArena_get, hn]; rfl)
      have h2' := pv2'.literal r.val k (by rw [wArena_get, hn]; rfl)
      rw [hl'] at h1'
      exact Option.some.inj (h1'.symm.trans h2')
    | Op op a0 b0 =>
      dsimp only at hr
      obtain ⟨av, hav, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨bv, hbv, hr⟩ := (bind_eq_ok _ _ _).mp hr
      have hameq : av ≠ ssa_sym.sym.NONE → ρ1 av.val = ρ2 av.val := by
        intro hx
        have hm0 : (a0, av) ∈ memo.val := by
          by_cases ha0 : a0 = ssa_sym.sym.NONE
          · rw [if_pos ha0] at hav; cases Result.ok_injective hav; exact absurd rfl hx
          · rw [if_neg ha0] at hav; exact memo_get_mem hav hx
        exact hmemo _ hm0 a' E1' E2' (hgr.1.trans pre') nov0 sm wf' pv1' pv2' hm1' hm2' hl' ha'
      have hbmeq : bv ≠ ssa_sym.sym.NONE → ρ1 bv.val = ρ2 bv.val := by
        intro hy
        have hm0 : (b0, bv) ∈ memo.val := by
          by_cases hb0 : b0 = ssa_sym.sym.NONE
          · rw [if_pos hb0] at hbv; cases Result.ok_injective hbv; exact absurd rfl hy
          · rw [if_neg hb0] at hbv
            by_cases htg : op = ssa_sym.ssa.OP_TUPLE_GET
            · rw [if_pos htg] at hbv; cases Result.ok_injective hbv; exact absurd rfl hy
            · rw [if_neg htg] at hbv; exact memo_get_mem hbv hy
        exact hmemo _ hm0 a' E1' E2' (hgr.1.trans pre') nov0 sm wf' pv1' pv2' hm1' hm2' hl' ha'
      have hlen0 : ar0.nodes.val.length ≤ 4294967295 :=
        le_trans (hgr.1.trans pre').length_le sm
      by_cases h1 : op = ssa_sym.ssa.OP_ADD_I64
      · rw [if_pos h1] at hr
        obtain ⟨hna, hnb⟩ := add_ne_none hlen0 sm pre' nov1 wf' hr
        exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h1] at hr
      by_cases h1b : op = ssa_sym.ssa.OP_ADD_I64_WRAP
      · rw [if_pos h1b] at hr
        obtain ⟨hna, hnb⟩ := add_ne_none hlen0 sm pre' nov1 wf' hr
        exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h1b] at hr
      by_cases h2 : op = ssa_sym.ssa.OP_SUB_I64
      · rw [if_pos h2] at hr
        obtain ⟨hna, hnb⟩ := add_ne_none hlen0 sm pre' nov1 wf' hr
        exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h2] at hr
      by_cases h2b : op = ssa_sym.ssa.OP_SUB_I64_WRAP
      · rw [if_pos h2b] at hr
        obtain ⟨hna, hnb⟩ := add_ne_none hlen0 sm pre' nov1 wf' hr
        exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h2b] at hr
      by_cases h2c : op = ssa_sym.ssa.OP_MUL_I64
      · rw [if_pos h2c] at hr
        exact mul_same_of pre' nov1 sm wf' pv1' pv2' hr hameq hbmeq
      rw [if_neg h2c] at hr
      by_cases h2d : op = ssa_sym.ssa.OP_MUL_I64_WRAP
      · rw [if_pos h2d] at hr
        exact mul_same_of pre' nov1 sm wf' pv1' pv2' hr hameq hbmeq
      rw [if_neg h2d] at hr
      by_cases h3 : op = ssa_sym.ssa.OP_ADD_TERM
      · rw [if_pos h3] at hr
        obtain ⟨⟨f, arF⟩, hf, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨b15, arB⟩, hb15, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨s1, arS1⟩, hs1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases s1 with
        | false => cases Result.ok_injective hr; exact absurd rfl hne
        | true =>
          obtain ⟨⟨s2, arS2⟩, hs2, hr⟩ := (bind_eq_ok _ _ _).mp hr
          cases s2 with
          | false => cases Result.ok_injective hr; exact absurd rfl hne
          | true =>
            try simp only [h3, ↓reduceIte] at hr
            obtain ⟨⟨s3, arS3⟩, hs3, hr⟩ := (bind_eq_ok _ _ _).mp hr
            cases s3 with
            | false => cases Result.ok_injective hr; exact absurd rfl hne
            | true =>
              have hnovS3 : arS3.overflow = false := not_overflow_of_grows (add_grows hr) nov1
              have hnovS2 : arS2.overflow = false := not_overflow_of_grows (no_ovf_grows hs3) hnovS3
              have hnovS1 : arS1.overflow = false := not_overflow_of_grows (is_small_grows hs2) hnovS2
              have hnovB : arB.overflow = false := not_overflow_of_grows (is_small_grows hs1) hnovS1
              have hnovF : arF.overflow = false := not_overflow_of_grows (add_grows hb15) hnovB
              have pBa : arB.nodes.val <+: a'.nodes.val :=
                ((is_small_grows hs1).1.trans
                  ((is_small_grows hs2).1.trans
                    ((no_ovf_grows hs3).1.trans (add_grows hr).1))).trans pre'
              have pFa : arF.nodes.val <+: a'.nodes.val := (add_grows hb15).1.trans pBa
              have hfeq := imm_same hf pFa hnovF sm pv1' pv2'
              have pS1a : arS1.nodes.val <+: a'.nodes.val :=
                ((is_small_grows hs2).1.trans ((no_ovf_grows hs3).1.trans (add_grows hr).1)).trans pre'
              have hna := is_small_ne_none (le_trans pBa.length_le sm) hs1
              have hnb := is_small_ne_none (le_trans pS1a.length_le sm) hs2
              have hb15eq := add_same hb15 pBa hnovB sm pv1' pv2' (hbmeq hnb) hfeq
              exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) hb15eq
      rw [if_neg h3] at hr
      by_cases h3b : op = ssa_sym.ssa.OP_SUB_TERM
      · rw [if_pos h3b] at hr
        obtain ⟨⟨f, arF⟩, hf, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨b15, arB⟩, hb15, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨s1, arS1⟩, hs1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases s1 with
        | false => cases Result.ok_injective hr; exact absurd rfl hne
        | true =>
          obtain ⟨⟨s2, arS2⟩, hs2, hr⟩ := (bind_eq_ok _ _ _).mp hr
          cases s2 with
          | false => cases Result.ok_injective hr; exact absurd rfl hne
          | true =>
            try simp only [if_neg h3, if_pos h3b, ↓reduceIte] at hr
            obtain ⟨⟨s3, arS3⟩, hs3, hr⟩ := (bind_eq_ok _ _ _).mp hr
            cases s3 with
            | false => cases Result.ok_injective hr; exact absurd rfl hne
            | true =>
              have hnovS3 : arS3.overflow = false := not_overflow_of_grows (add_grows hr) nov1
              have hnovS2 : arS2.overflow = false := not_overflow_of_grows (no_ovf_grows hs3) hnovS3
              have hnovS1 : arS1.overflow = false := not_overflow_of_grows (is_small_grows hs2) hnovS2
              have hnovB : arB.overflow = false := not_overflow_of_grows (is_small_grows hs1) hnovS1
              have hnovF : arF.overflow = false := not_overflow_of_grows (add_grows hb15) hnovB
              have pBa : arB.nodes.val <+: a'.nodes.val :=
                ((is_small_grows hs1).1.trans
                  ((is_small_grows hs2).1.trans
                    ((no_ovf_grows hs3).1.trans (add_grows hr).1))).trans pre'
              have pFa : arF.nodes.val <+: a'.nodes.val := (add_grows hb15).1.trans pBa
              have hfeq := imm_same hf pFa hnovF sm pv1' pv2'
              have pS1a : arS1.nodes.val <+: a'.nodes.val :=
                ((is_small_grows hs2).1.trans ((no_ovf_grows hs3).1.trans (add_grows hr).1)).trans pre'
              have hna := is_small_ne_none (le_trans pBa.length_le sm) hs1
              have hnb := is_small_ne_none (le_trans pS1a.length_le sm) hs2
              have hb15eq := add_same hb15 pBa hnovB sm pv1' pv2' (hbmeq hnb) hfeq
              exact add_same hr pre' nov1 sm pv1' pv2' (hameq hna) hb15eq
      rw [if_neg h3b] at hr
      by_cases h3c : op = ssa_sym.ssa.OP_MUL_TERM
      · rw [if_pos h3c] at hr
        obtain ⟨⟨f, arF⟩, hf, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨b15, arB⟩, hb15, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨s1, arS1⟩, hs1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases s1 with
        | false => cases Result.ok_injective hr; exact absurd rfl hne
        | true =>
          obtain ⟨⟨s2, arS2⟩, hs2, hr⟩ := (bind_eq_ok _ _ _).mp hr
          cases s2 with
          | false => cases Result.ok_injective hr; exact absurd rfl hne
          | true =>
            try simp only [h3, h3b, ↓reduceIte] at hr
            obtain ⟨⟨a4, arA4⟩, ha4, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨s3, arS3⟩, hs3, hr⟩ := (bind_eq_ok _ _ _).mp hr
            cases s3 with
            | false => cases Result.ok_injective hr; exact absurd rfl hne
            | true =>
              obtain ⟨⟨p, arP⟩, hp, hr⟩ := (bind_eq_ok _ _ _).mp hr
              change ssa_sym.sym.Arena.alu arP beamc_core.mach.AluOp.Or p f = ok (r, ar1) at hr
              have hgru := (alu_sound (ρ := ρ1) hr).1
              have hgrp := (alu_sound (ρ := ρ1) hp).1
              have hgrs3 := no_ovf_mul_grows hs3
              have hgra4 := shift_grows ha4
              have hgrs2 := is_small_grows hs2
              have hgrs1 := is_small_grows hs1
              have hgrb := add_grows hb15
              have hnovP : arP.overflow = false := not_overflow_of_grows hgru nov1
              have hnovS3 : arS3.overflow = false := not_overflow_of_grows hgrp hnovP
              have hnovA4 : arA4.overflow = false := not_overflow_of_grows hgrs3 hnovS3
              have hnovS2 : arS2.overflow = false := not_overflow_of_grows hgra4 hnovA4
              have hnovS1 : arS1.overflow = false := not_overflow_of_grows hgrs2 hnovS2
              have hnovB : arB.overflow = false := not_overflow_of_grows hgrs1 hnovS1
              have hnovF : arF.overflow = false := not_overflow_of_grows hgrb hnovB
              have pPa : arP.nodes.val <+: a'.nodes.val := hgru.1.trans pre'
              have pS3a : arS3.nodes.val <+: a'.nodes.val := hgrp.1.trans pPa
              have pA4a : arA4.nodes.val <+: a'.nodes.val := hgrs3.1.trans pS3a
              have pS2a : arS2.nodes.val <+: a'.nodes.val := hgra4.1.trans pA4a
              have pS1a : arS1.nodes.val <+: a'.nodes.val := hgrs2.1.trans pS2a
              have pBa : arB.nodes.val <+: a'.nodes.val := hgrs1.1.trans pS1a
              have pFa : arF.nodes.val <+: a'.nodes.val := hgrb.1.trans pBa
              have hfeq := imm_same hf pFa hnovF sm pv1' pv2'
              have hna := is_small_ne_none (le_trans pBa.length_le sm) hs1
              have hnb := is_small_ne_none (le_trans pS1a.length_le sm) hs2
              have hb15eq := add_same hb15 pBa hnovB sm pv1' pv2' (hbmeq hnb) hfeq
              have ha4eq := shift_same ha4 pA4a hnovA4 sm pv1' pv2' (hameq hna)
              have hpeq := mul_same_of pPa hnovP sm wf' pv1' pv2' hp (fun _ => ha4eq) (fun _ => hb15eq)
              exact alu_same hr pre' nov1 sm pv1' pv2' hpeq hfeq
      rw [if_neg h3c] at hr
      by_cases h4 : op = ssa_sym.ssa.OP_EQ_I64
      · rw [if_pos h4] at hr
        obtain ⟨c, hc, hr⟩ := (bind_eq_ok _ _ _).mp hr
        rw [if_pos h4] at hc
        cases Result.ok_injective hc
        obtain ⟨cc, hcc, hr⟩ := (bind_eq_ok _ _ _).mp hr
        simp [ssa_sym.sym.cond_code] at hcc
        subst hcc
        obtain ⟨hna, hnb⟩ := setCC_ne_none pre' nov1 hr
        exact setCC_same hr (cond := .Eq) rfl (fun u v => ⟨decide (u = v), rfl⟩) pre' nov1 pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h4] at hr
      by_cases h4b : op = ssa_sym.ssa.OP_LT_I64
      · rw [if_pos h4b] at hr
        obtain ⟨c, hc, hr⟩ := (bind_eq_ok _ _ _).mp hr
        rw [if_neg h4] at hc
        cases Result.ok_injective hc
        obtain ⟨cc, hcc, hr⟩ := (bind_eq_ok _ _ _).mp hr
        simp [ssa_sym.sym.cond_code] at hcc
        subst hcc
        obtain ⟨hna, hnb⟩ := setCC_ne_none pre' nov1 hr
        exact setCC_same hr (cond := .Lt) rfl (fun u v => ⟨u.slt v, rfl⟩) pre' nov1 pv1' pv2' (hameq hna) (hbmeq hnb)
      rw [if_neg h4b] at hr
      by_cases h5 : op = ssa_sym.ssa.OP_TUPLE_GET
      · rw [if_pos h5] at hr
        obtain ⟨n2, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases n2 with
        | Int idx =>
          dsimp only at hr
          by_cases hidx : idx >= 0#i64
          · rw [if_pos hidx] at hr
            obtain ⟨i1, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨i2, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨i3, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨i4, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨d, arD⟩, hd, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨addr, arA⟩, haddr, hr⟩ := (bind_eq_ok _ _ _).mp hr
            have hlenD : arD.nodes.val.length ≤ 4294967295 :=
              le_trans (((add_grows haddr).1.trans (intern_grows hr).1).trans pre').length_le sm
            have pAa : arA.nodes.val <+: a'.nodes.val := (intern_grows hr).1.trans pre'
            have novA : arA.overflow = false := not_overflow_of_grows (intern_grows hr) nov1
            have hna := (add_ne_none hlenD sm pAa novA wf' haddr).1
            exact cons_load_same hd haddr hr pre' nov1 sm pv1' pv2' hm1' hm2' (hameq hna)
          · rw [if_neg hidx] at hr; cases Result.ok_injective hr; exact absurd rfl hne
        | _ => cases Result.ok_injective hr; exact absurd rfl hne
      rw [if_neg h5] at hr
      by_cases h6a : op = ssa_sym.ssa.OP_CONS_HEAD
      · rw [if_pos h6a] at hr
        obtain ⟨d, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨dd, arD⟩, hdd, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨addr, arA⟩, haddr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        have hlenD : arD.nodes.val.length ≤ 4294967295 :=
          le_trans (((add_grows haddr).1.trans (intern_grows hr).1).trans pre').length_le sm
        have pAa : arA.nodes.val <+: a'.nodes.val := (intern_grows hr).1.trans pre'
        have novA : arA.overflow = false := not_overflow_of_grows (intern_grows hr) nov1
        have hna := (add_ne_none hlenD sm pAa novA wf' haddr).1
        exact cons_load_same hdd haddr hr pre' nov1 sm pv1' pv2' hm1' hm2' (hameq hna)
      rw [if_neg h6a] at hr
      by_cases h6b : op = ssa_sym.ssa.OP_CONS_TAIL
      · rw [if_pos h6b] at hr
        obtain ⟨d, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨dd, arD⟩, hdd, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨addr, arA⟩, haddr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        have hlenD : arD.nodes.val.length ≤ 4294967295 :=
          le_trans (((add_grows haddr).1.trans (intern_grows hr).1).trans pre').length_le sm
        have pAa : arA.nodes.val <+: a'.nodes.val := (intern_grows hr).1.trans pre'
        have novA : arA.overflow = false := not_overflow_of_grows (intern_grows hr) nov1
        have hna := (add_ne_none hlenD sm pAa novA wf' haddr).1
        exact cons_load_same hdd haddr hr pre' nov1 sm pv1' pv2' hm1' hm2' (hameq hna)
      rw [if_neg h6b] at hr
      by_cases h7 : op = ssa_sym.ssa.OP_UNBOX_I64
      · rw [if_pos h7] at hr
        obtain ⟨⟨b1, ar1'⟩, hb1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases b1 with
        | false => cases Result.ok_injective hr; exact absurd rfl hne
        | true =>
          have hna := is_small_ne_none hlen0 hb1
          exact shift_same hr pre' nov1 sm pv1' pv2' (hameq hna)
      rw [if_neg h7] at hr
      by_cases h8 : op = ssa_sym.ssa.OP_BOX_I64
      · rw [if_pos h8] at hr
        obtain ⟨⟨shl, ar1'⟩, hshl, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨back, ar2'⟩, hback, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨o, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨fits, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases fits with
        | true =>
          obtain ⟨⟨f, ar3'⟩, hf, hr⟩ := (bind_eq_ok _ _ _).mp hr
          change ssa_sym.sym.Arena.alu ar3' beamc_core.mach.AluOp.Or shl f = ok (r, ar1) at hr
          have halu := alu_sound (ρ := ρ1) hr
          have hnov3 : ar3'.overflow = false := not_overflow_of_grows halu.1 nov1
          have hnov2 : ar2'.overflow = false := not_overflow_of_grows (imm_grows' hf) hnov3
          have hnov1' : ar1'.overflow = false := not_overflow_of_grows (shift_grows hback) hnov2
          have p3a : ar3'.nodes.val <+: a'.nodes.val := halu.1.1.trans pre'
          have p1a : ar1'.nodes.val <+: a'.nodes.val :=
            ((shift_grows hback).1.trans (imm_grows' hf).1).trans p3a
          have hfeq := imm_same hf p3a hnov3 sm pv1' pv2'
          have hshleq := shift4_same_ne hshl p1a hnov1' hameq
          exact alu_same hr pre' nov1 sm pv1' pv2' hshleq hfeq
        | false =>
          obtain ⟨⟨b1, ar3'⟩, hb1, hr⟩ := (bind_eq_ok _ _ _).mp hr
          cases b1 with
          | false => cases Result.ok_injective hr; exact absurd rfl hne
          | true =>
            obtain ⟨⟨f, ar4'⟩, hf, hr⟩ := (bind_eq_ok _ _ _).mp hr
            change ssa_sym.sym.Arena.alu ar4' beamc_core.mach.AluOp.Or shl f = ok (r, ar1) at hr
            have halu := alu_sound (ρ := ρ1) hr
            have hnov4 : ar4'.overflow = false := not_overflow_of_grows halu.1 nov1
            have hnov3 : ar3'.overflow = false := not_overflow_of_grows (imm_grows' hf) hnov4
            have hnov2 : ar2'.overflow = false := not_overflow_of_grows (eq_lit_grows hb1) hnov3
            have hnov1' : ar1'.overflow = false := not_overflow_of_grows (shift_grows hback) hnov2
            have p4a : ar4'.nodes.val <+: a'.nodes.val := halu.1.1.trans pre'
            have p1a : ar1'.nodes.val <+: a'.nodes.val :=
              ((shift_grows hback).1.trans ((eq_lit_grows hb1).1.trans (imm_grows' hf).1)).trans p4a
            have hfeq := imm_same hf p4a hnov4 sm pv1' pv2'
            have hshleq := shift4_same_ne hshl p1a hnov1' hameq
            exact alu_same hr pre' nov1 sm pv1' pv2' hshleq hfeq
      · rw [if_neg h8] at hr; cases Result.ok_injective hr; exact absurd rfl hne
    | _ => cases Result.ok_injective hr; exact absurd rfl hne
  have hres := wexpand_from_of mono reb (fun p hp => by rw [hs] at hp; cases hp) h
  exact hres.2 ne a E1 E2 pre nov small wf pv1 pv2 hm1 hm2 hl ha

end BeamcProofs.CertCheck.MovedLeafEq
