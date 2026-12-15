import BeamcProofs.RouteB.Checker.TypeSet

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
    split at h
    · rename_i he
      subst he
      obtain ⟨p, hp', h⟩ := (bind_eq_ok _ _ _).mp h
      have := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h
      subst this
      exact ⟨a, hg0, hp'⟩
    · simp at h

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
      rw [hp.imm _ _ (word_node hgk hg rfl), ofNat_val_u64, hcast_i64_bv]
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
      show _ = ρ b.val + -(UScalar.hcast .I64 c).bv
      rw [hcast_i64_bv]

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
  refine ⟨?_, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]⟩
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp2]
  omega

theorem tuple_addr_6 {p : Nat} (h8 : p % 8 = 0) (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 (p + 2) + 6#64).toNat = p + 8 := by
  have hp2 : p + 8 < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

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
                rw [hfound] at hf1
                exact ⟨x, hb, hf1⟩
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

end HdrArity

end BeamcProofs.RouteB.Cut.Wexpand
