import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.Spec.ValueAbi
import BeamcProofs.ScalarEval
import BeamcProofs.Opt.Interf.Base

/-! # `hdr_arity_rule` (rule 9, `W_HDR_ARITY`, B3)

The header rules: `TEST_ARITY` (the header word, or the header shifted right by 6, against the
arity), `TYPE_TEST + 12` (`is_tuple`: a boxed word whose header subtag is 0) and
`IS_TAGGED_TUPLE` (the header and the first element). Every header / field read is a current-epoch
`Load` (`word_at`, V1b #1665), read through the agreeing view (`ViewAgreesYoung` / `Old`).
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section HdrArity


variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `word_at` found a `Load` of the given epoch at `base_off = (w, off)`. -/
theorem word_at_load {ar : Arena} {x w ep : U32} {off : I64}
    (h : certcheck_mach.path_check.word_at ar x w off ep = ok true) :
    ∃ a1, ar.nodes.val[x.val]? = some (.Load a1 ep) ∧ certcheck_mach.base_off ar a1 = ok (w, off) := by
  unfold certcheck_mach.path_check.word_at at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg0 := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h; done)
  case Load a e =>
    dsimp only at h
    by_cases he : e = ep
    · subst he
      rw [if_pos rfl] at h
      obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      have := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h
      subst this
      exact ⟨a, hg0, hq⟩
    · rw [if_neg he] at h; simp at h

theorem hcast_i64_bv (c : U64) : (UScalar.hcast .I64 c).bv = c.bv := by
  apply BitVec.eq_of_toInt_eq
  have := hcast_i64_val' c
  simpa [IScalar.val] using this

set_option maxHeartbeats 2000000 in
/-- `base_off` with a non-zero offset: an `Add` / `Sub` of an immediate to the base. -/
theorem base_off_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T) {a w : U32}
    {off : I64} (h : certcheck_mach.base_off ar a = ok (w, off)) (hoff : off ≠ 0#i64) :
    ρ a.val = ρ w.val + off.bv ∧ ∃ k, ar.nodes.val[a.val]? = some (.Add w k) ∨
      ar.nodes.val[a.val]? = some (.Sub w k) := by
  unfold certcheck_mach.base_off at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
  case Add b k =>
    dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hgk := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
    cases n1 <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
    case Imm c =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi; ok_inj hi; subst hi
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, k, .inl hgn⟩
      rw [hp.add _ _ _ (word_node hgn hg rfl)]
      simp only [u]
      rw [hp.imm _ _ (word_node hgk hg rfl), ofNat_val_u64]
      all_goals (try congr 1)
      all_goals (try exact (hcast_i64_bv c).symm)
  case Sub b k =>
    dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hgk := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
    cases n1 <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
    case Imm c =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi; ok_inj hi; subst hi
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [core.num.I64.wrapping_neg] at hi1; ok_inj hi1; subst hi1
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, k, .inr hgn⟩
      rw [hp.sub _ _ _ (word_node hgn hg rfl)]
      simp only [u]
      rw [hp.imm _ _ (word_node hgk hg rfl), ofNat_val_u64, BitVec.sub_eq_add_neg]
      all_goals (try congr 1)
      all_goals (try congr 1)
      all_goals (try exact (hcast_i64_bv c).symm)

/-- A current-epoch `Load` reads the agreeing view's stable word. -/
theorem load_view (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {x a1 e : U32}
    (hx : (wArena T)[x.val]? = some (.Load a1 e)) (he : e.val = E.epoch) {hd : UInt64}
    (hs : E.view.stable (ρ a1.val).toNat = some hd) : ρ x.val = BitVec.ofNat 64 hd.toNat := by
  obtain ⟨m, hm, hagr⟩ := hva
  have hm' : E.memAt (u e) = some m := by simp only [u]; rw [he]; exact hm
  have hl := hp.load _ _ _ _ hx hm'
  simp only [u] at hl
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    have hb : BitVec.ofNat 64 (ρ a1.val).toNat = ρ a1.val :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [hl, ← hw, hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · cases hw

/-- A tuple's word: the boxed pointer, its `hdrTuple` header and its elements. -/
theorem fullRepr_tuple_inv {h : HeapView} {w : BitVec 64} {es : List FullVal}
    (r : FullRepr h w (.tuple es)) :
    ∃ p, w = BitVec.ofNat 64 (p + 2) ∧ p % 8 = 0 ∧ p < 2 ^ 64 ∧ es.length < 2 ^ 58 ∧
      h.stable p = some (makeHeader hdrTuple es.length) ∧ FullReprElems h (p + 8) es := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | tuple a b c d e => exact ⟨_, rfl, a, b, c, d, e⟩

theorem tuple_addr_m2 {p : Nat} (h8 : p % 8 = 0) (hp : p < 2 ^ 64) :
    BitVec.ofNat 64 (p + 2) - 2#64 = BitVec.ofNat 64 p ∧ (BitVec.ofNat 64 p).toNat = p := by
  have hp2 : p + 2 < 2 ^ 64 := by omega
  refine ⟨?_, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hp⟩
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp2]
  omega

theorem tuple_addr_6 {p : Nat} (hp : p + 8 < 2 ^ 64) :
    (BitVec.ofNat 64 (p + 2) + 6#64).toNat = p + 8 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [h64] at hp ⊢
  omega

/-- A stable word of an agreeing view lies below `2 ^ 64`. -/
theorem stable_lt (hva : ViewAgreesAll E) {a : Nat} {x : UInt64} (hs : E.view.stable a = some x) :
    a < 2 ^ 64 := by
  obtain ⟨m, -, hagr⟩ := hva
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · rename_i hc; exact hc.2
  · cases hw

theorem makeHeader_tuple_toNat {n : Nat} (hn : n < 2 ^ 58) : (makeHeader hdrTuple n).toNat = n * 64 := by
  unfold makeHeader hdrTuple
  simp [UInt64.toNat_ofNat]
  omega

/-- A `Load` of epoch `ep` at the word `w` plus `d`. -/
def LoadAt (T : Arena) (ρ : Nat → BitVec 64) (ep x w : U32) (d : BitVec 64) : Prop :=
  ∃ a1, (wArena T)[x.val]? = some (.Load a1 ep) ∧ ρ a1.val = ρ w.val + d

/-- **`word_at` is sound**: the node is a `Load` of `ep` at `w + off`, and its liveness reaches
`w` (a `Load` and an `Add` / `Sub` are machine nodes). -/
theorem word_at_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {x w ep : U32} {off : I64} (hoff : off ≠ 0#i64)
    (h : certcheck_mach.path_check.word_at ar x w off ep = ok true) :
    LoadAt T ρ ep x w off.bv ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T x → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
  obtain ⟨a1, hx, hb⟩ := word_at_load h
  obtain ⟨hv, k, hk⟩ := base_off_sound hp hg hb hoff
  have hxT := word_node hx hg rfl
  refine ⟨⟨a1, hxT, hv⟩, fun hl => ?_⟩
  have la : BeamcProofs.RouteB.Cut.Word.LiveSub E T a1 :=
    BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a1) hl hxT rfl (by show _ ∈ [_]; simp)
  rcases hk with hk | hk
  · exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := w) la (word_node hk hg rfl) rfl
      (by show _ ∈ [_, _]; simp)
  · exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := w) la (word_node hk hg rfl) rfl
      (by show _ ∈ [_, _]; simp)

set_option maxHeartbeats 2000000 in
/-- **`pre_header_is` is sound**: a path literal equates `w`'s current header word with `hdr`. -/
theorem pre_header_is_sound {ar ar1 : Arena} {pre : certcheck_word.Lits} {w : U32} {hdr : U64}
    {ep : U32} (h : certcheck_mach.path_check.pre_header_is ar pre w hdr ep = ok (true, ar1)) :
    ∃ k x, ssa_sym.sym.Arena.imm ar hdr = ok (k, ar1) ∧
      certcheck_mach.path_check.word_at ar1 x w (-2)#i64 ep = ok true ∧
      certcheck_word.says_eq ar1 pre x k = ok true := by
  unfold certcheck_mach.path_check.pre_header_is at h
  obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨found, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  have key : ∃ x, certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧
      certcheck_word.says_eq ar2 pre x k = ok true := by
    unfold certcheck_mach.path_check.pre_header_is_loop at hf
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : Bool × Usize) => st.1 = true → ∃ x,
        certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧
        certcheck_word.says_eq ar2 pre x k = ok true)
      (fun r => r = true → ∃ x,
        certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧
        certcheck_word.says_eq ar2 pre x k = ok true) ?_ ?_ _ _ (by intro e; cases e) hf rfl
    · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
      unfold certcheck_mach.path_check.pre_header_is_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · simp at step
        · rename_i hfd
          obtain ⟨⟨n, pol⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨n1, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
          obtain ⟨rfl, -⟩ := step
          intro hfound
          have hfd' : fd = false := by simpa using hfd
          subst hfd'
          cases n1 <;> try (dsimp only at hf1; simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound)
          case SetCC c x q =>
            dsimp only at hf1
            split at hf1
            · obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
              split at hf1
              · rename_i hbt
                subst hbt
                have hf1' : certcheck_word.says_eq ar2 pre x k = ok true := by
                  rw [hf1]; simpa using hfound
                exact ⟨x, hb, hf1'⟩
              · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
            · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
      · simp at step
    · rintro ⟨fd, i⟩ y inv step
      unfold certcheck_mach.path_check.pre_header_is_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
  obtain ⟨x, h1, h2⟩ := key
  exact ⟨k, x, hk, h1, h2⟩

theorem lit_says_grows {ar ar1 : Arena} {lit : U32} {pol : Bool} {c : U8} {a b : U32}
    {holds r : Bool}
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (r, ar1)) : Grows ar ar1 := by
  unfold certcheck_mach.path_check.lit_says at h
  obtain ⟨⟨x, arx⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nc, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨px, -, ox⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hx
  have g1 : Grows ar arx := ⟨px, ox⟩
  have tail : ∀ y ary, ssa_sym.sym.Arena.intern arx (.SetCC nc a b) = ok (y, ary) →
      Grows ar ary := fun y ary hy => by
    obtain ⟨py, -, oy⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hy
    exact g1.trans ⟨py, oy⟩
  split at h
  · split at h
    · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g1
    · split at h
      · obtain ⟨⟨y, ary⟩, hy, h⟩ := (bind_eq_ok _ _ _).mp h
        change (ite _ _ _) = _ at h
        split at h <;> (ok_inj h; obtain ⟨-, rfl⟩ := h; exact tail _ _ hy)
      · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g1
  · split at h
    · obtain ⟨⟨y, ary⟩, hy, h⟩ := (bind_eq_ok _ _ _).mp h
      change (ite _ _ _) = _ at h
      split at h <;> (ok_inj h; obtain ⟨-, rfl⟩ := h; exact tail _ _ hy)
    · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g1

/-- An accepted `lit_says` under `Eq`: the literal states the word equality `holds`. -/
theorem says_x (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false) {arA arB : Arena}
    {lit x kn : U32} {pol hv : Bool}
    (h : certcheck_mach.path_check.lit_says arA lit pol 0#u8 x kn hv = ok (true, arB))
    (hgB : Grows arB T) (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol) :
    cmpCond .Eq (ρ x.val) (ρ kn.val) = some hv ∧ Grows arA arB ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit → BeamcProofs.RouteB.Cut.Word.LiveSub E T x) := by
  have hov := not_overflow_of_grows hgB hovT
  obtain ⟨-, c', hn, -⟩ := BeamcProofs.RouteB.Cut.Word.lit_says_spec h hov
  refine ⟨BeamcProofs.RouteB.Cut.Word.lit_says_true h hov hgB.1 hp (by decide) rfl hlit,
    lit_says_grows h, fun hl => ?_⟩
  have hnT : (wArena T)[lit.val]? = some (.SetCC c' x kn) := by
    rw [wArena_get, prefix_get hgB.1 hn]; rfl
  exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := x) hl hnT rfl (by show _ ∈ [_, _]; simp)

theorem hcast_u64_val {n : I64} : (IScalar.hcast .U64 n).val = (n.val % 2 ^ 64).toNat :=
  IScalar.hcast_val_eq .U64 n

theorem hcast_u64_nonneg {n : I64} (h0 : 0 ≤ n.val) (h1 : n.val < 2 ^ 63) :
    (IScalar.hcast .U64 n).val = n.val.toNat := by
  rw [hcast_u64_val, Int.emod_eq_of_lt h0 (by omega)]

theorem cmp_eq_iff {a b : BitVec 64} {hv : Bool} (h : cmpCond .Eq a b = some hv) :
    (a = b ↔ hv = true) := by
  simp only [cmpCond, Option.some.injEq] at h
  rw [← h]; simp

/-- What `hdr_arity_rule` accepting says at the word level, per operation. -/
def HdrWords (T : Arena) (E : WEnv) (ρ : Nat → BitVec 64) (op : U16) (w b lit : U32)
    (pre : certcheck_word.Lits) (holds : Bool) (ep : U32) : Prop :=
  (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit → BeamcProofs.RouteB.Cut.Word.LitsLive E T pre →
    BeamcProofs.RouteB.Cut.Word.LiveSub E T w) ∧
  (op.val = 10 → ∃ n1 : I64, T.nodes.val[b.val]? = some (.Int n1) ∧ 0 ≤ n1.val ∧ n1.val < 2 ^ 30 ∧
    ∃ (x : U32) (kv : BitVec 64), (ρ x.val = kv ↔ holds = true) ∧
      ((LoadAt T ρ ep x w (-2#64) ∧ kv = BitVec.ofNat 64 (n1.val.toNat * 64)) ∨
       (∃ hh : U32, LoadAt T ρ ep hh w (-2#64) ∧ ρ x.val = ρ hh.val >>> 6 ∧
          kv = BitVec.ofNat 64 n1.val.toNat))) ∧
  (op.val = 112 → holds = true ∧ ρ w.val &&& 3#64 = 2#64 ∧
    ∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧ ρ x.val &&& 63#64 = 0#64) ∧
  (op.val = 11 → ∃ p1 : I64, T.nodes.val[b.val]? = some (.Int p1) ∧
    0 < (p1.val % 2 ^ 64).toNat / 2 ^ 32 ∧ (p1.val % 2 ^ 64).toNat / 2 ^ 32 < 2 ^ 24 ∧
    (p1.val % 2 ^ 64).toNat % 2 ^ 32 < 2 ^ 24 ∧
    (holds = true → ρ w.val &&& 3#64 = 2#64 ∧
      (∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧
        ρ x.val = BitVec.ofNat 64 ((p1.val % 2 ^ 64).toNat / 2 ^ 32 * 64)) ∧
      (∃ x : U32, LoadAt T ρ ep x w 6#64 ∧
        ρ x.val = BitVec.ofNat 64 ((p1.val % 2 ^ 64).toNat % 2 ^ 32 * 64 + 11))) ∧
    (holds = false → ρ w.val &&& 3#64 ≠ 2#64 ∨
      (∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧
        ρ x.val ≠ BitVec.ofNat 64 ((p1.val % 2 ^ 64).toNat / 2 ^ 32 * 64)) ∨
      (∃ x : U32, LoadAt T ρ ep x w 6#64 ∧
        ρ x.val ≠ BitVec.ofNat 64 ((p1.val % 2 ^ 64).toNat % 2 ^ 32 * 64 + 11)))) ∧
  (op.val ≠ 10 → op.val ≠ 112 → op.val ≠ 11 → False)

theorem i64_nonneg {n : I64} (h : ¬ n < 0#i64) : 0 ≤ n.val := by
  by_contra hc; exact h (by scalar_tac)

theorem i64_lt30 {n : I64} (h : ¬ n ≥ 1073741824#i64) : n.val < 2 ^ 30 := by
  by_contra hc; exact h (by scalar_tac)

theorem u64_lt_of_not_ge {n k : U64} (h : ¬ n ≥ k) : n.val < k.val := by
  by_contra hh; exact h (by scalar_tac)

/-- The header word `make_header(HDR_TUPLE, a)`: `a * 64` (the `CertCheck` slice's `abi`). -/
theorem make_header_tuple {i1 a h : U64} (hi1 : abi.HDR_TUPLE = ok i1)
    (hh : abi.make_header i1 a = ok h) (ha : a.val < 2 ^ 58) : h.val = a.val * 64 := by
  have e0 : abi.HDR_TUPLE = ok ⟨0#64⟩ := by
    unfold abi.HDR_TUPLE
    first | rfl | decide | (simp; rfl) | simp
  rw [e0] at hi1; ok_inj hi1; subst hi1
  have e : abi.make_header ⟨0#64⟩ a = ok ⟨((a.bv <<< 6) ||| (0#64 &&& 60#64)) ||| 0#64⟩ := by
    unfold abi.make_header
    simp (disch := decide) only [abi.HDR_ARITY_SHIFT, abi.HDR_SUBTAG_MASK,
      abi.TAG_PRIMARY_HEADER, BeamcProofs.ushl_u_ok, lift, bind_ok]
    rfl
  rw [e] at hh; ok_inj hh; subst hh
  show (((a.bv <<< 6) ||| (0#64 &&& 60#64)) ||| 0#64).toNat = _
  rw [BitVec.zero_and, BitVec.or_zero, BitVec.or_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have ha' : a.val = a.bv.toNat := rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `encode_atom` (the `CertCheck` slice's `abi`): `id * 64 + 11`. -/
theorem encode_atom_val {id : U32} {t : U64} (h : abi.encode_atom id = ok t) :
    t.val = id.val * 64 + 11 := by
  have e : abi.encode_atom id = ok ⟨(id.bv.setWidth 64 <<< 6) ||| 11#64⟩ := by
    unfold abi.encode_atom
    simp (disch := decide) only [abi.IMMED2_SHIFT, abi.TAG_ATOM, BeamcProofs.ushl_u_ok, lift, bind_ok]
    rfl
  rw [e] at h; ok_inj h; subst h
  show ((id.bv.setWidth 64 <<< 6) ||| 11#64).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have hid : id.bv.toNat < 2 ^ 32 := id.bv.isLt
  have hid' : id.val = id.bv.toNat := rfl
  have : id.bv.toNat % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = 2 ^ 6 * id.bv.toNat := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  rw [this, ← Nat.two_pow_add_eq_or_of_lt (by decide : (11#64).toNat < 2 ^ 6)]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 8000000 in
/-- **`hdr_arity_rule`, the word level.** -/
theorem hdr_words (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {ar ar' : Arena} {pre : certcheck_word.Lits} {op : U16}
    {w b lit : U32} {holds pol : Bool} {ep : U32}
    (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ pre)
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : certcheck_mach.path_check.hdr_arity_rule ar pre op w b holds lit pol ep = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧ HdrWords T E ρ op w b lit pre holds ep := by
  have c10 : (ssa_sym.ssa.OP_TEST_ARITY : U16).val = 10 := by unfold ssa_sym.ssa.OP_TEST_ARITY; rfl
  have c11 : (ssa_sym.ssa.OP_IS_TAGGED_TUPLE : U16).val = 11 := by
    unfold ssa_sym.ssa.OP_IS_TAGGED_TUPLE; rfl
  have e112 : (ssa_sym.ssa.OP_TYPE_TEST + 12#u16 : Result U16) = ok 112#u16 := by
    unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  unfold certcheck_mach.path_check.hdr_arity_rule at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
  | some pr =>
  obtain ⟨x, k⟩ := pr
  obtain ⟨⟨kn, ar1⟩, hkn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨eqc, heqc, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 : eqc = 0#u8 := by simp only [ssa_sym.sym.cond_code] at heqc; ok_inj heqc; exact heqc.symm
  subst e0
  obtain ⟨⟨k3, ar2⟩, hk3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨tag, ar3⟩, htag, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨boxed, ar4⟩, hbx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bp, hbp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨g01, hknv⟩ := imm_val hp hovT hkn
  obtain ⟨g12, hk3v⟩ := imm_val hp hovT hk3
  obtain ⟨g23', htagv⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) htag
  have g23 : Grows ar2 ar3 := g23'
  obtain ⟨g34, hbxv⟩ := imm_val hp hovT hbx
  have g04 : Grows ar ar4 := g01.trans (g12.trans (g23.trans g34))
  have tagv : Grows ar3 T → ρ tag.val = ρ w.val &&& 3#64 := fun g3T => by
    rw [htagv T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) g3T.1
      (not_overflow_of_grows g3T hovT), hk3v (g23.trans g3T), ofNat_val_u64]
    have m3 : (abi.TAG_PRIMARY_MASK : U64).bv = 3#64 := by unfold abi.TAG_PRIMARY_MASK; rfl
    rw [m3]; rfl
  have bxv : Grows ar4 T → ρ boxed.val = 2#64 := fun g4T => by
    rw [hbxv g4T, ofNat_val_u64]
    unfold abi.TAG_PRIMARY_BOXED; rfl
  have taglive : Grows ar4 T → BeamcProofs.RouteB.Cut.Word.LiveSub E T tag →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T w := fun g4T => alu_and_live hovT htag (g34.trans g4T)
  have bps : bp = true → Grows ar4 T → ρ w.val &&& 3#64 = 2#64 ∧
      (BeamcProofs.RouteB.Cut.Word.LitsLive E T pre → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
    intro e g4T
    obtain ⟨heq, hlv'⟩ := says_eq_sound hp g4T hl (hbp.trans (by rw [e]))
    exact ⟨by rw [← tagv (g34.trans g4T), heq, bxv g4T], fun hL => taglive g4T (hlv' hL).1⟩
  have knv : Grows ar4 T → ρ kn.val = BitVec.ofNat 64 k.val := fun g4T =>
    hknv (g12.trans (g23.trans g34) |>.trans g4T)
  -- the operation
  by_cases hop : op = ssa_sym.ssa.OP_TEST_ARITY
  · ------------------------------------------------------------------ TEST_ARITY
    rw [if_pos hop] at h
    have hopv : op.val = 10 := by rw [hop, c10]
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    have hnb := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    cases n <;> try (dsimp only at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done)))
    case Int n1 =>
    dsimp only at h
    split at h
    · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
    rename_i hneg
    split at h
    · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
    rename_i hbig
    have h0 := i64_nonneg hneg
    have h1 := i64_lt30 hbig
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨whole, hwhole, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hx2 := BeamcProofs.CertCheck.ArenaOk.get_ok hn2
    obtain ⟨sh, hsh, h⟩ := (bind_eq_ok _ _ _).mp h
    have hwv : whole = true → b1 = true ∧ k.val = n1.val.toNat * 64 := by
      intro e; subst e
      split at hwhole
      · rename_i hb1t
        refine ⟨hb1t, ?_⟩
        obtain ⟨i, hi, hwhole⟩ := (bind_eq_ok _ _ _).mp hwhole
        simp only [lift] at hi; ok_inj hi
        obtain ⟨i1, hi1, hwhole⟩ := (bind_eq_ok _ _ _).mp hwhole
        obtain ⟨i2, hi2, hwhole⟩ := (bind_eq_ok _ _ _).mp hwhole
        ok_inj hwhole
        have hiv : i.val = n1.val.toNat := by rw [← hi, hcast_u64_nonneg h0 (by omega)]
        have := make_header_tuple hi1 hi2 (by omega)
        try simp only [decide_eq_true_eq] at hwhole
        rw [hwhole, this, hiv]
      · ok_inj hwhole; try cases hwhole
    have hsv : sh = true → ∃ (hh : U32) (c : U8), ar4.nodes.val[x.val]? = some (.Shift c hh 6#u8) ∧
        c.val = 2 ∧ certcheck_mach.path_check.word_at ar4 hh w (-2)#i64 ep = ok true ∧
        k.val = n1.val.toNat := by
      intro e; subst e
      cases n2 <;> try (dsimp only at hsh; simp at hsh; done)
      case Shift c hh i =>
        dsimp only at hsh
        split at hsh
        all_goals (try (first | (simp at hsh; done) | (ok_inj hsh; done)))
        all_goals (
          obtain ⟨i1, hi1, hsh⟩ := (bind_eq_ok _ _ _).mp hsh
          simp only [ssa_sym.sym.shift_code] at hi1; ok_inj hi1; subst hi1
          by_cases hc : c = 2#u8
          · subst hc
            rw [if_pos rfl] at hsh
            obtain ⟨b2, hb2, hsh⟩ := (bind_eq_ok _ _ _).mp hsh
            by_cases hb2t : b2 = true
            · rw [hb2t] at hsh hb2
              rw [if_pos rfl] at hsh
              obtain ⟨i2, hi2, hsh⟩ := (bind_eq_ok _ _ _).mp hsh
              (try simp only [lift] at hi2); (try ok_inj hi2)
              have hsh2 := Result.ok_injective hsh
              have hsh : k = i2 := of_decide_eq_true hsh2
              refine ⟨hh, 2#u8, ?_, rfl, hb2, ?_⟩
              · first | exact hx2 | simpa using hx2 | (rename_i h6; subst h6; exact hx2) | simp_all
              · rw [hsh, ← hi2, hcast_u64_nonneg h0 (by omega)]
            · rw [if_neg hb2t] at hsh; simp at hsh
          · rw [if_neg hc] at hsh; simp at hsh)
    -- the literal: `x == kn` is `holds`
    have fin : ∀ (arB : Arena), certcheck_mach.path_check.lit_says ar4 lit pol 0#u8 x kn holds = ok (true, arB) →
        arB = ar' → Grows ar ar' ∧ HdrWords T E ρ op w b lit pre holds ep := by
      intro arB hls e; subst e
      obtain ⟨hcmp, g4', lx⟩ := says_x hp hovT hls hg hlit
      have g4T : Grows ar4 T := g4'.trans hg
      have hiff := cmp_eq_iff hcmp
      rw [knv g4T] at hiff
      have nT : T.nodes.val[b.val]? = some (.Int n1) := node_in_T hnb g4T
      by_cases hwt : whole = true
      · obtain ⟨hb1t, hkv⟩ := hwv hwt
        rw [hb1t] at hb1
        obtain ⟨la, lw⟩ := word_at_sound (E := E) hp g4T (by decide) hb1
        refine ⟨g04.trans g4', fun hL _ => lw (lx hL), fun _ => ⟨n1, nT, h0, h1, x, _, hiff, .inl ⟨la, ?_⟩⟩,
          fun e => by omega, fun e => by omega, fun e => absurd hopv e⟩
        rw [hkv]
      · have hst : sh = true := by
          by_contra hs
          simp only [Bool.not_eq_true] at hwt hs
          rw [hwt, hs] at h; simp at h
        obtain ⟨hh, c, hxs, hc, hb2, hkv⟩ := hsv hst
        obtain ⟨la, lw⟩ := word_at_sound (E := E) hp g4T (by decide) hb2
        have hxT := word_node hxs g4T rfl
        have hshv := hp.shift _ _ _ _ _ hxT (by rw [hc]; rfl)
        simp only [u, shiftVal] at hshv
        refine ⟨g04.trans g4', fun hL _ => lw (BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := hh) (lx hL) hxT rfl
            (by show _ ∈ [_]; simp)),
          fun _ => ⟨n1, nT, h0, h1, x, _, hiff, .inr ⟨hh, la, ?_, by rw [hkv]⟩⟩,
          fun e => by omega, fun e => by omega, fun e => absurd hopv e⟩
        rw [hshv]; rfl
    split at h
    · exact fin _ h rfl
    · split at h
      · exact fin _ h rfl
      · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
  · rw [if_neg hop] at h
    have hop10 := hop
    have hopn10 : op.val ≠ 10 := fun e => hop10 (UScalar.eq_of_val_eq (by rw [e, c10]))
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [e112] at hi; ok_inj hi; subst hi
    by_cases hop : op = 112#u16
    · ---------------------------------------------------------------- TYPE_TEST + 12
      rw [if_pos hop] at h
      have hopv : op.val = 112 := by rw [hop]; rfl
      split at h
      · rename_i hh1
        split at h
        · rename_i hbp1
          obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · rename_i hb1t
            rw [hb1t] at hb1
            obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [lift] at hi1; ok_inj hi1
            split at h
            · rename_i hz
              obtain ⟨hcmp, g4', lx⟩ := says_x hp hovT h hg hlit
              have g4T : Grows ar4 T := g4'.trans hg
              have hiff := cmp_eq_iff hcmp
              rw [knv g4T] at hiff
              obtain ⟨la, lw⟩ := word_at_sound (E := E) hp g4T (by decide) hb1
              obtain ⟨hbox, lbox⟩ := bps hbp1 g4T
              refine ⟨g04.trans g4', fun _ hL => lbox hL, fun e => by omega,
                fun _ => ⟨hh1, hbox, x, la, ?_⟩, fun e => by omega, fun _ e => absurd hopv e⟩
              rw [hiff.mpr rfl]
              have hz' : (k &&& 63#u64).bv = 0#64 := by
                first | (rw [hi1, hz]; rfl) | (rw [← hi1, hz]; rfl)
              rw [ofNat_val_u64]
              exact hz'
            · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
          · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
        · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
      · (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
    · rw [if_neg hop] at h
      have hop112 := hop
      have hopn112 : op.val ≠ 112 := fun e => hop112 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      by_cases hop : op = ssa_sym.ssa.OP_IS_TAGGED_TUPLE
      · -------------------------------------------------------------- IS_TAGGED_TUPLE
        rw [if_pos hop] at h
        have hopv : op.val = 11 := by rw [hop, c11]
        obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
        have hnb := BeamcProofs.CertCheck.ArenaOk.get_ok hn
        cases n <;> try (dsimp only at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done)))
        case Int p1 =>
        dsimp only at h
        obtain ⟨p2, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hp2; ok_inj hp2
        obtain ⟨arity, har, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨atom, hat, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hat; ok_inj hat
        have p2v : p2.val = (p1.val % 2 ^ 64).toNat := by rw [← hp2, hcast_u64_val]
        have arv : arity.val = p2.val / 2 ^ 32 := by
          obtain ⟨z, hz, hzv, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (UScalar.ShiftRight_IScalar_spec p2 (32#i32) (by decide) (by decide))
          rw [har] at hz; ok_inj hz; subst hz
          rw [hzv, Nat.shiftRight_eq_div_pow]; rfl
        have atv : atom.val = p2.val % 2 ^ 32 := by
          rw [← hat, UScalar.val_and]
          have : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]
        by_cases ha0 : arity = 0#u64
        · rw [if_pos ha0] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
        rw [if_neg ha0] at h
        by_cases ha1 : arity ≥ 16777216#u64
        · rw [if_pos ha1] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
        rw [if_neg ha1] at h
        by_cases ha2 : atom ≥ 16777216#u64
        · rw [if_pos ha2] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
        rw [if_neg ha2] at h
        have ha0' : 0 < arity.val := by
          by_contra hc; exact ha0 (UScalar.eq_of_val_eq (by simp; omega))
        have ha1' : arity.val < 2 ^ 24 := by
          have := u64_lt_of_not_ge ha1; have e : (16777216#u64 : U64).val = 2 ^ 24 := rfl; omega
        have ha2' : atom.val < 2 ^ 24 := by
          have := u64_lt_of_not_ge ha2; have e : (16777216#u64 : U64).val = 2 ^ 24 := rfl; omega
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hdr, hhdr, h⟩ := (bind_eq_ok _ _ _).mp h
        have hdrv : hdr.val = arity.val * 64 := make_header_tuple hi1 hhdr (by omega)
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨field, hfield, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨header, hheader, h⟩ := (bind_eq_ok _ _ _).mp h
        have hfv : field = true → b1 = true ∧ k.val = atom.val * 64 + 11 := by
          intro e; subst e
          split at hfield
          · rename_i hb1t
            refine ⟨hb1t, ?_⟩
            obtain ⟨i2, hi2, hfield⟩ := (bind_eq_ok _ _ _).mp hfield
            (try simp only [lift] at hi2); (try ok_inj hi2)
            obtain ⟨i3, hi3, hfield⟩ := (bind_eq_ok _ _ _).mp hfield
            ok_inj hfield
            try simp only [decide_eq_true_eq] at hfield
            have i2v : i2.val = atom.val := by
              rw [← hi2]; simp [UScalar.cast_val_eq]; omega
            rw [hfield, encode_atom_val hi3, i2v]
          · ok_inj hfield; try cases hfield
        have hhv : header = true → b2 = true ∧ k.val = arity.val * 64 := by
          intro e; subst e
          split at hheader
          · rename_i hb2t
            ok_inj hheader
            try simp only [decide_eq_true_eq] at hheader
            exact ⟨hb2t, by rw [hheader, hdrv]⟩
          · ok_inj hheader; try cases hheader
        have kvv : ∀ v : Nat, k.val = v → BitVec.ofNat 64 k.val = BitVec.ofNat 64 v := fun v e => by rw [e]
        -- the facts for each acceptance
        have base : ∀ (g4T : Grows ar4 T), T.nodes.val[b.val]? = some (.Int p1) := fun g4T =>
          node_in_T hnb g4T
        have prf : ∀ (arA arB : Arena), Grows arA T →
            certcheck_mach.path_check.pre_header_is ar4 pre w hdr ep = ok (true, arA) →
            ∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧
              ρ x.val = BitVec.ofNat 64 ((p1.val % 2 ^ 64).toNat / 2 ^ 32 * 64) := by
          intro arA _ gAT hpre
          obtain ⟨kk, x', himm, hwa, hse⟩ := pre_header_is_sound hpre
          obtain ⟨gA, hkkv⟩ := imm_val hp hovT himm
          obtain ⟨la, -⟩ := word_at_sound (E := E) hp gAT (by decide) hwa
          refine ⟨x', la, ?_⟩
          rw [(says_eq_sound (E := E) hp gAT hl hse).1, hkkv gAT, hdrv, arv, p2v]
        have m2 : ((-2)#i64 : I64).bv = -2#64 := by decide
        have m6 : (6#i64 : I64).bv = 6#64 := by decide
        have says_k : ∀ (arA : Arena) (hv : Bool), Grows ar4 arA →
            certcheck_mach.path_check.lit_says arA lit pol 0#u8 x kn hv = ok (true, ar') →
            Grows ar4 ar' ∧ (ρ x.val = BitVec.ofNat 64 k.val ↔ hv = true) ∧
            (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit → BeamcProofs.RouteB.Cut.Word.LiveSub E T x) := by
          intro arA hv g4A hls
          obtain ⟨hcmp, gA', lx⟩ := says_x hp hovT hls hg hlit
          have g4' := g4A.trans gA'
          have hiff := cmp_eq_iff hcmp
          rw [knv (g4'.trans hg)] at hiff
          exact ⟨g4', hiff, lx⟩
        have pfield : ∀ (arA : Arena) (hv : Bool), Grows ar4 arA → field = true →
            certcheck_mach.path_check.lit_says arA lit pol 0#u8 x kn hv = ok (true, ar') →
            Grows ar4 ar' ∧ ∃ x' : U32, LoadAt T ρ ep x' w 6#64 ∧
              (ρ x'.val = BitVec.ofNat 64 (atom.val * 64 + 11) ↔ hv = true) := by
          intro arA hv g4A hft hls
          obtain ⟨g4', hiff, -⟩ := says_k arA hv g4A hls
          obtain ⟨hb1t, hkv⟩ := hfv hft
          rw [hb1t] at hb1
          obtain ⟨la, -⟩ := word_at_sound (E := E) hp (g4'.trans hg) (by decide) hb1
          replace la : LoadAt T ρ ep x w 6#64 := la
          refine ⟨g4', x, la, ?_⟩
          rw [← hkv]; exact hiff
        have pheader : ∀ (arA : Arena) (hv : Bool), Grows ar4 arA → header = true →
            certcheck_mach.path_check.lit_says arA lit pol 0#u8 x kn hv = ok (true, ar') →
            Grows ar4 ar' ∧ ∃ x' : U32, LoadAt T ρ ep x' w (-2#64) ∧
              (ρ x'.val = BitVec.ofNat 64 (arity.val * 64) ↔ hv = true) := by
          intro arA hv g4A hht hls
          obtain ⟨g4', hiff, -⟩ := says_k arA hv g4A hls
          obtain ⟨hb2t, hkv⟩ := hhv hht
          rw [hb2t] at hb2
          obtain ⟨la, -⟩ := word_at_sound (E := E) hp (g4'.trans hg) (by decide) hb2
          replace la : LoadAt T ρ ep _ w (-2#64) := la
          refine ⟨g4', x, la, ?_⟩
          rw [← hkv]; exact hiff
        have preg : ∀ (arA : Arena), certcheck_mach.path_check.pre_header_is ar4 pre w hdr ep = ok (true, arA) →
            Grows ar4 arA := fun arA hpre => by
          obtain ⟨kk, x', himm, -, -⟩ := pre_header_is_sound hpre
          exact (imm_val hp hovT himm).1
        have preg' : ∀ (arB arA : Arena), certcheck_mach.path_check.pre_header_is arB pre w hdr ep = ok (true, arA) →
            Grows arB arA := fun arB arA hpre => by
          obtain ⟨kk, x', himm, -, -⟩ := pre_header_is_sound hpre
          exact (imm_val hp hovT himm).1
        have prf' : ∀ (arB arA : Arena), Grows arA T →
            certcheck_mach.path_check.pre_header_is arB pre w hdr ep = ok (true, arA) →
            ∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧ ρ x.val = BitVec.ofNat 64 (arity.val * 64) := by
          intro arB arA gAT hpre
          obtain ⟨kk, x', himm, hwa, hse⟩ := pre_header_is_sound hpre
          obtain ⟨-, hkkv⟩ := imm_val hp hovT himm
          obtain ⟨la, -⟩ := word_at_sound (E := E) hp gAT (by decide) hwa
          replace la : LoadAt T ρ ep _ w (-2#64) := la
          refine ⟨x', la, ?_⟩
          rw [(says_eq_sound (E := E) hp gAT hl hse).1, hkkv gAT, hdrv]
        -- the paths
        have main : Grows ar4 ar' ∧
            (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit → BeamcProofs.RouteB.Cut.Word.LitsLive E T pre →
              BeamcProofs.RouteB.Cut.Word.LiveSub E T w) ∧
            (holds = true → ρ w.val &&& 3#64 = 2#64 ∧
              (∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧ ρ x.val = BitVec.ofNat 64 (arity.val * 64)) ∧
              (∃ x : U32, LoadAt T ρ ep x w 6#64 ∧ ρ x.val = BitVec.ofNat 64 (atom.val * 64 + 11))) ∧
            (holds = false → ρ w.val &&& 3#64 ≠ 2#64 ∨
              (∃ x : U32, LoadAt T ρ ep x w (-2#64) ∧ ρ x.val ≠ BitVec.ofNat 64 (arity.val * 64)) ∨
              (∃ x : U32, LoadAt T ρ ep x w 6#64 ∧ ρ x.val ≠ BitVec.ofNat 64 (atom.val * 64 + 11))) := by
          cases holds
          · rw [if_neg Bool.false_ne_true] at h
            obtain ⟨⟨b3, ar5⟩, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
            change (if _ then _ else _) = _ at h
            by_cases hb3t : b3 = true
            · rw [hb3t] at h hb3
              rw [if_pos rfl] at h
              ok_inj h
              obtain ⟨-, rfl⟩ := h
              obtain ⟨hcmp, g4', lx⟩ := says_x hp hovT hb3 hg hlit
              have g4T := g4'.trans hg
              have hiff := cmp_eq_iff hcmp
              refine ⟨g4', fun hL _ => taglive g4T (lx hL), fun e => absurd e (by decide), fun _ => .inl ?_⟩
              intro hw3
              have : ρ tag.val = ρ boxed.val := by rw [tagv (g34.trans g4T), bxv g4T, hw3]
              exact absurd (hiff.mp this) (by decide)
            · rw [if_neg hb3t] at h
              have g45 : Grows ar4 ar5 := lit_says_grows hb3
              by_cases hbpt : bp = true
              · rw [if_pos hbpt] at h
                by_cases hht : header = true
                · rw [if_pos hht] at h
                  obtain ⟨⟨b4, ar6⟩, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
                  change (if _ then _ else _) = _ at h
                  by_cases hb4t : b4 = true
                  · rw [hb4t] at h hb4
                    rw [if_pos rfl] at h
                    ok_inj h
                    obtain ⟨-, rfl⟩ := h
                    obtain ⟨g4', x', la, hiff⟩ := pheader ar5 false g45 hht hb4
                    obtain ⟨-, lbox⟩ := bps hbpt (g4'.trans hg)
                    exact ⟨g4', fun _ hL => lbox hL, fun e => absurd e (by decide),
                      fun _ => .inr (.inl ⟨x', la, fun e => absurd (hiff.mp e) (by decide)⟩)⟩
                  · rw [if_neg hb4t] at h
                    have g56 : Grows ar5 ar6 := lit_says_grows hb4
                    rw [if_pos hbpt] at h
                    obtain ⟨⟨b5, ar7⟩, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
                    change (if _ then _ else _) = _ at h
                    by_cases hb5t : b5 = true
                    · rw [hb5t] at h hb5
                      rw [if_pos rfl] at h
                      have g67 := preg' _ _ hb5
                      by_cases hft : field = true
                      · rw [if_pos hft] at h
                        obtain ⟨g4', x', la, hiff⟩ :=
                          pfield ar7 false (g45.trans (g56.trans g67)) hft h
                        obtain ⟨-, lbox⟩ := bps hbpt (g4'.trans hg)
                        exact ⟨g4', fun _ hL => lbox hL, fun e => absurd e (by decide),
                          fun _ => .inr (.inr ⟨x', la, fun e => absurd (hiff.mp e) (by decide)⟩)⟩
                      · rw [if_neg hft] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
                    · rw [if_neg hb5t] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
                · rw [if_neg hht] at h
                  rw [if_pos hbpt] at h
                  obtain ⟨⟨b4, ar6⟩, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
                  change (if _ then _ else _) = _ at h
                  by_cases hb4t : b4 = true
                  · rw [hb4t] at h hb4
                    rw [if_pos rfl] at h
                    have g56 := preg' _ _ hb4
                    by_cases hft : field = true
                    · rw [if_pos hft] at h
                      obtain ⟨g4', x', la, hiff⟩ := pfield ar6 false (g45.trans g56) hft h
                      obtain ⟨-, lbox⟩ := bps hbpt (g4'.trans hg)
                      exact ⟨g4', fun _ hL => lbox hL, fun e => absurd e (by decide),
                        fun _ => .inr (.inr ⟨x', la, fun e => absurd (hiff.mp e) (by decide)⟩)⟩
                    · rw [if_neg hft] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
                  · rw [if_neg hb4t] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
              · simp only [hbpt, Bool.false_eq_true, ite_false, if_false, ↓reduceIte] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
          · rw [if_pos rfl] at h
            by_cases hbpt : bp = true
            · rw [if_pos hbpt] at h
              obtain ⟨⟨b3, ar5⟩, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
              change (if _ then _ else _) = _ at h
              by_cases hb3t : b3 = true
              · rw [hb3t] at h hb3
                rw [if_pos rfl] at h
                have g45 := preg _ hb3
                by_cases hft : field = true
                · rw [if_pos hft] at h
                  obtain ⟨g4', x', la, hiff⟩ := pfield ar5 true g45 hft h
                  have g4T := g4'.trans hg
                  obtain ⟨hbox, lbox⟩ := bps hbpt g4T
                  have g5T : Grows ar5 T := (lit_says_grows h).trans hg
                  exact ⟨g4', fun _ hL => lbox hL, fun _ => ⟨hbox, prf' ar4 ar5 g5T hb3, x', la, hiff.mpr rfl⟩,
                    fun e => absurd e (by decide)⟩
                · rw [if_neg hft] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
              · rw [if_neg hb3t] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
            · rw [if_neg hbpt] at h; (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))
        obtain ⟨g4', live, ht, hf⟩ := main
        have g4T := g4'.trans hg
        have av : arity.val = (p1.val % 2 ^ 64).toNat / 2 ^ 32 := by rw [arv, p2v]
        have tv : atom.val = (p1.val % 2 ^ 64).toNat % 2 ^ 32 := by rw [atv, p2v]
        rw [av, tv] at ht hf
        refine ⟨g04.trans g4', live, fun e => by omega, fun e => by omega,
          fun _ => ⟨p1, base g4T, by rw [← av]; exact ha0', by rw [← av]; exact ha1',
            by rw [← tv]; exact ha2', ht, hf⟩, fun _ _ e => absurd hopv e⟩
      · rw [if_neg hop] at h
        (first | (ok_inj h; exact h.1.elim) | (ok_inj h; exact h.elim) | (ok_inj h; simp_all) | (simp at h; done))

end HdrArity

end BeamcProofs.RouteB.Cut.Wexpand

/-! ## The value level -/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section HdrValue

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro e; rw [e]

/-- A `Load` at `w - 2` of a tuple's word reads its header. -/
theorem tuple_header_load (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {ep x w : U32}
    (hep : E.epoch = ep.val) (hl : LoadAt T ρ ep x w (-2#64)) {es : List FullVal}
    (r : FullRepr E.view (ρ w.val) (.tuple es)) :
    ρ x.val = BitVec.ofNat 64 (es.length * 64) ∧ ∃ p, ρ w.val = BitVec.ofNat 64 (p + 2) ∧
      p % 8 = 0 ∧ p < 2 ^ 64 ∧ es.length < 2 ^ 58 ∧ FullReprElems E.view (p + 8) es := by
  obtain ⟨p, hw, h8, hp64, hlen, hs, hel⟩ := fullRepr_tuple_inv r
  obtain ⟨a1, hx, ha1⟩ := hl
  obtain ⟨hm2, hpn⟩ := tuple_addr_m2 h8 hp64
  have ha1' : ρ a1.val = BitVec.ofNat 64 p := by rw [ha1, hw, ← BitVec.sub_eq_add_neg, hm2]
  have hs' : E.view.stable (ρ a1.val).toNat = some (makeHeader hdrTuple es.length) := by
    rw [ha1', hpn]; exact hs
  refine ⟨?_, p, hw, h8, hp64, hlen, hel⟩
  rw [load_view hp hva hx hep.symm hs', makeHeader_tuple_toNat hlen]

/-- A boxed word's header through a `Load` at `w - 2`. -/
theorem boxed_header_load (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {ep x w : U32}
    (hep : E.epoch = ep.val) (hl : LoadAt T ρ ep x w (-2#64)) {st ar : Nat}
    (hs : E.view.stable (ρ w.val - 2#64).toNat = some (makeHeader st ar)) :
    ρ x.val = BitVec.ofNat 64 (makeHeader st ar).toNat := by
  obtain ⟨a1, hx, ha1⟩ := hl
  have hs' : E.view.stable (ρ a1.val).toNat = some (makeHeader st ar) := by
    rw [ha1, ← BitVec.sub_eq_add_neg]; exact hs
  exact load_view hp hva hx hep.symm hs'

theorem boxedKind_lt {st : Nat} {v : FullVal} (h : BeamcProofs.Sim.ReprRules.TypeShape.BoxedKind st v) : st < 64 := by
  rcases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e | e, -⟩ | ⟨e | e | e, -⟩ <;> subst e <;> decide

theorem word_mod4_of {w : BitVec 64} {v : FullVal} {h : HeapView} (r : FullRepr h w v)
    (hw : w &&& 3#64 = 2#64) :
    ∃ st ar, ar < 2 ^ 58 ∧ h.stable (w - 2#64).toNat = some (makeHeader st ar) ∧
      BeamcProofs.Sim.ReprRules.TypeShape.BoxedKind st v := by
  have h3 : w.toNat % 4 = 2 := by
    have := congrArg BitVec.toNat hw
    simp only [BitVec.toNat_and] at this
    have e3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := rfl
    rw [e3, Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  rcases BeamcProofs.Sim.ReprRules.TypeShape.classify r with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ |
    ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, st, ar, hlt, hs, hk⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨st, ar, hlt, hs, hk⟩

theorem tuple_mod4 {w : BitVec 64} {es : List FullVal} {h : HeapView} (r : FullRepr h w (.tuple es)) :
    w &&& 3#64 = 2#64 := by
  obtain ⟨p, hw, h8, hp64, -, -, -⟩ := fullRepr_tuple_inv r
  subst hw
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at hp64 ⊢
  rw [Nat.mod_eq_of_lt (by omega : p + 2 < 18446744073709551616),
    Nat.mod_eq_of_lt (by norm_num : (3 : Nat) < 18446744073709551616),
    Nat.mod_eq_of_lt (by norm_num : (2 : Nat) < 18446744073709551616),
    show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem tagged_nontuple {a t : Nat} {v : FullVal} {b : Bool}
    (h : TypeTest.check (.taggedTuple a t) [v] = some b) (hv : ∀ fs, v ≠ .tuple fs) : b = false := by
  cases v with
  | tuple fs => exact absurd rfl (hv fs)
  | _ =>
    simp [TypeTest.check] at h
    first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)

theorem tagged_len_ne {a t : Nat} {es : List FullVal} {b : Bool} (hne : es.length ≠ a)
    (h : TypeTest.check (.taggedTuple a t) [.tuple es] = some b) : b = false := by
  simp [TypeTest.check, hne] at h
  first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)

theorem tagged_head_ne {a t : Nat} {es : List FullVal} {b : Bool}
    (hne : ∀ id rest, es = .atom id :: rest → id ≠ t)
    (h : TypeTest.check (.taggedTuple a t) [.tuple es] = some b) : b = false := by
  cases es with
  | nil =>
    simp [TypeTest.check] at h
    first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)
  | cons e rest =>
    cases e with
    | atom id =>
      have := hne id rest rfl
      simp [TypeTest.check, this] at h
      first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)
    | _ =>
      simp [TypeTest.check] at h
      first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)

theorem tagged_true {a t : Nat} {rest : List FullVal} {b : Bool}
    (hl : rest.length + 1 = a)
    (h : TypeTest.check (.taggedTuple a t) [.tuple (.atom t :: rest)] = some b) : b = true := by
  subst hl
  simp [TypeTest.check] at h
  first | exact h.symm | exact h.2.symm | (cases b <;> simp_all)

end HdrValue

end BeamcProofs.RouteB.Cut.Wexpand
