import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.Sim.ReprRules.BinaryShape
import BeamcProofs.Spec.ValueAbi

/-! # `binary_rule` (rule 9, `W_TYPE_SET` codes 8 / 9: `is_binary` / `is_bitstring`), F-A

`type_set_rule` hands the two binary tests to `binary_rule`: the boxed tag, the `REFC` / `HEAP` /
`SUB` header subtags (`hdr_says`, `hdr_none_of`), the sub-binary's match-context flag (bit 62 of
`[w + 14]`) and the low 3 bits of the bit size at `[w + 6]` (`masked_word_says`). This file proves
the named premise `Wexpand.BinaryRuleSound` (BINARY-RULE-SOUND, `AX_BINARY`): the checker's
plumbing here, the representation facts in `Sim/ReprRules/BinaryShape.lean`.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section BinaryRule

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-! ## Addresses and loads -/

/-- `base_off`'s address shapes hold of every arena the path's arena grows from. -/
theorem addrVal_of (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T) :
    BeamcProofs.CertCheck.MemReadSem.AddrVal (fun i : U32 => ρ i.val) ar where
  add i b k c hi hk := by
    show ρ i.val = ρ b.val + c.bv
    rw [hp.add _ _ _ (word_node hi hg rfl)]
    simp only [u]
    rw [hp.imm _ _ (word_node hk hg rfl), ofNat_val_u64]
  sub i b k c hi hk := by
    show ρ i.val = ρ b.val - c.bv
    rw [hp.sub _ _ _ (word_node hi hg rfl)]
    simp only [u]
    rw [hp.imm _ _ (word_node hk hg rfl), ofNat_val_u64]

/-- **`word_at`**: a `true` answer is a `Load` of the current epoch at `w + off`. -/
theorem word_at_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {x w ep : U32} {off : I64}
    (h : certcheck_mach.path_check.word_at ar x w off ep = ok true) :
    ∃ a : U32, (wArena T)[x.val]? = some (.Load a ep) ∧ ρ a.val = ρ w.val + off.bv := by
  unfold certcheck_mach.path_check.word_at at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h)
  case Load a e =>
    by_cases he : e = ep
    · subst he
      rw [if_pos rfl] at h
      obtain ⟨pr, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
      have hpq := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h
      subst hpq
      exact ⟨a, word_node hgn hg rfl,
        BeamcProofs.CertCheck.MemReadSem.base_off_sound (addrVal_of hp hg) hpr⟩
    · rw [if_neg he] at h; simp at h

/-- `>>>` is the right shift `shift_code Shr` names. -/
theorem shr_code : ssa_sym.sym.shift_code beamc_core.mach.ShiftOp.Shr = ok 2#u8 := rfl

set_option maxHeartbeats 3000000 in
/-- **`masked_word`**: a `true` answer is `(Load(w + off) >>> shr) & mask` of the current epoch
(the `And` either way round, the shift only when `shr ≠ 0`). -/
theorem masked_word_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {p w ep : U32} {off : I64} {shr : U8} {mask : U64}
    (h : certcheck_mach.path_check.masked_word ar p w off shr mask ep = ok true) :
    ∃ x a : U32, (wArena T)[x.val]? = some (.Load a ep) ∧ ρ a.val = ρ w.val + off.bv ∧
      ρ p.val = (ρ x.val >>> (shr.val % 64)) &&& mask.bv := by
  unfold certcheck_mach.path_check.masked_word at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h)
  case And a b =>
    have hand := hp.band _ _ _ (word_node hgn hg rfl)
    simp only [u] at hand
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      · simp only [↓reduceIte] at h
        have hob := eq_some_true_u64 hb2 rfl
        rw [hob] at ho1
        have hk := imm_of_some ho1
        have hkv : ρ a.val = mask.bv := by
          rw [hp.imm _ _ (word_node hk hg rfl), ofNat_val_u64]
        have hpy : ρ p.val = ρ b.val &&& mask.bv := by rw [hand, hkv, BitVec.and_comm]
        split at h
        · rename_i hs0
          obtain ⟨a1, hx, ha⟩ := word_at_sound hp hg h
          refine ⟨b, a1, hx, ha, ?_⟩
          rw [hpy, hs0]; rfl
        · obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
          have hg1 := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
          cases n1 <;> try (simp at h)
          case Shift c y1 k1 =>
            rw [shr_code] at h
            simp only [bind_ok] at h
            by_cases hc : c = 2#u8
            · rw [if_pos hc] at h
              by_cases hk : k1 = shr
              · rw [if_pos hk] at h
                obtain ⟨a1, hx, ha⟩ := word_at_sound hp hg h
                refine ⟨y1, a1, hx, ha, ?_⟩
                have hsh := hp.shift _ _ _ _ .Shr (word_node hg1 hg rfl) (by rw [hc]; rfl)
                simp only [u] at hsh
                rw [hpy, hsh, hk]; rfl
              · rw [if_neg hk] at h; simp at h
            · rw [if_neg hc] at h; simp at h
    · simp only [↓reduceIte] at h
      have hob := eq_some_true_u64 hb1 rfl
      rw [hob] at ho
      have hk := imm_of_some ho
      have hkv : ρ b.val = mask.bv := by
        rw [hp.imm _ _ (word_node hk hg rfl), ofNat_val_u64]
      have hpy : ρ p.val = ρ a.val &&& mask.bv := by rw [hand, hkv]
      split at h
      · rename_i hs0
        obtain ⟨a1, hx, ha⟩ := word_at_sound hp hg h
        refine ⟨a, a1, hx, ha, ?_⟩
        rw [hpy, hs0]; rfl
      · obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hg1 := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
        cases n1 <;> try (simp at h)
        case Shift c y1 k1 =>
          rw [shr_code] at h
          simp only [bind_ok] at h
          by_cases hc : c = 2#u8
          · rw [if_pos hc] at h
            by_cases hk : k1 = shr
            · rw [if_pos hk] at h
              obtain ⟨a1, hx, ha⟩ := word_at_sound hp hg h
              refine ⟨y1, a1, hx, ha, ?_⟩
              have hsh := hp.shift _ _ _ _ .Shr (word_node hg1 hg rfl) (by rw [hc]; rfl)
              simp only [u] at hsh
              rw [hpy, hsh, hk]; rfl
            · rw [if_neg hk] at h; simp at h
          · rw [if_neg hc] at h; simp at h

/-- What a `masked_word_says` hit says: `(Load(w + off) >>> shr) & mask` of the current epoch is
zero (`zero`) or not. -/
def MaskedSays (ρ : Nat → BitVec 64) (T : Arena) (w ep : U32) (off : I64) (shr : U8) (mask : U64)
    (zero : Bool) : Prop :=
  ∃ x a : U32, (wArena T)[x.val]? = some (.Load a ep) ∧ ρ a.val = ρ w.val + off.bv ∧
    (if zero then (ρ x.val >>> (shr.val % 64)) &&& mask.bv = 0#64
     else (ρ x.val >>> (shr.val % 64)) &&& mask.bv ≠ 0#64)

set_option maxHeartbeats 3000000 in
/-- **`masked_word_says`**: a `true` answer is a `MaskedSays`; the arena grows by the zero
immediate only. -/
theorem masked_word_says_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar1 : Arena} {l : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    {w ep : U32} {off : I64} {shr : U8} {mask : U64} {zero found : Bool}
    (h : certcheck_mach.path_check.masked_word_says ar l w off shr mask ep zero = ok (found, ar1)) :
    Grows ar ar1 ∧ (Grows ar1 T → found = true → MaskedSays ρ T w ep off shr mask zero) := by
  unfold certcheck_mach.path_check.masked_word_says at h
  obtain ⟨⟨z, ar2⟩, hz, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨g1, hzv⟩ := imm_val hp hovT hz
  refine ⟨g1, fun hg => ?_⟩
  have hz0 : ρ z.val = 0#64 := by rw [hzv hg]; rfl
  unfold certcheck_mach.path_check.masked_word_says_loop at hf
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → MaskedSays ρ T w ep off shr mask zero)
    (fun r => r = true → MaskedSays ρ T w ep off shr mask zero) ?_ ?_ _ _ (by intro e; cases e) hf
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_mach.path_check.masked_word_says_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp at step
      · obtain ⟨⟨n, pol⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨n1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        change found1 = true at hfound
        cases n1 <;> try (dsimp only at hf1; ok_inj hf1; subst hf1; exact inv hfound)
        case SetCC c p0 q0 =>
          dsimp only at hf1
          obtain ⟨x, hx, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          -- the hit: `masked_word x` and `says_eq` / `says_ne` of `x` and the zero
          have hit : ∀ (hm : certcheck_mach.path_check.masked_word ar2 x w off shr mask ep = ok true)
              (hs : (if zero then certcheck_word.says_eq ar2 l x z
                else certcheck_mach.path_check.says_ne ar2 l x z) = ok true),
              MaskedSays ρ T w ep off shr mask zero := by
            intro hm hs
            obtain ⟨y, a, hy, ha, hxv⟩ := masked_word_sound hp hg hm
            refine ⟨y, a, hy, ha, ?_⟩
            cases zero
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
              obtain ⟨hne, -⟩ := says_ne_sound hp hg hl hs
              rw [← hxv]; rw [hz0] at hne; exact hne
            · simp only [↓reduceIte] at hs ⊢
              obtain ⟨heq, -⟩ := says_eq_sound hp hg hl hs
              rw [← hxv, heq, hz0]
          split at hf1
          · obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hf1; ok_inj hf1; subst hf1; exact inv hfound
            · simp only [↓reduceIte] at hf1
              exact hit hb (hf1.trans (by rw [hfound]))
          · split at hf1
            · obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at hf1; ok_inj hf1; subst hf1; exact inv hfound
              · simp only [↓reduceIte] at hf1
                exact hit hb (hf1.trans (by rw [hfound]))
            · ok_inj hf1; subst hf1; exact inv hfound
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_mach.path_check.masked_word_says_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · ok_inj step; subst step; exact inv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · ok_inj step; subst step; exact inv

/-- What a `hdr_says` hit says: some collected header node equals (`eq`) or differs from `sub`. -/
def HdrHit (ρ : Nat → BitVec 64) (hdrs : Slice U32) (sub : U64) (eq : Bool) : Prop :=
  ∃ p ∈ hdrs.val, if eq then ρ p.val = sub.bv else ρ p.val ≠ sub.bv

set_option maxHeartbeats 2000000 in
/-- **`hdr_says`**: a `true` answer is a `HdrHit`; the arena grows by the subtag immediate. -/
theorem hdr_says_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar1 : Arena} {l : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    {hdrs : Slice U32} {sub : U64} {eq found : Bool}
    (h : certcheck_mach.path_check.hdr_says ar l hdrs sub eq = ok (found, ar1)) :
    Grows ar ar1 ∧ (Grows ar1 T → found = true → HdrHit ρ hdrs sub eq) := by
  unfold certcheck_mach.path_check.hdr_says at h
  obtain ⟨⟨sv, ar2⟩, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨g1, hsvv⟩ := imm_val hp hovT hsv
  refine ⟨g1, fun hg => ?_⟩
  have hs : ρ sv.val = sub.bv := by rw [hsvv hg, ofNat_val_u64]
  unfold certcheck_mach.path_check.hdr_says_loop at hf
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → HdrHit ρ hdrs sub eq)
    (fun r => r = true → HdrHit ρ hdrs sub eq) ?_ ?_ _ _ (by intro e; cases e) hf
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_mach.path_check.hdr_says_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp at step
      · obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        change found1 = true at hfound
        subst hfound
        split at hf1
        · rename_i heq
          obtain ⟨q, hq, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          obtain ⟨hlt, hqe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hq
          obtain ⟨e, -⟩ := says_eq_sound hp hg hl hf1
          refine ⟨q, hqe ▸ List.getElem_mem hlt, ?_⟩
          rw [if_pos heq, e, hs]
        · rename_i heq
          obtain ⟨q, hq, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          obtain ⟨hlt, hqe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hq
          obtain ⟨e, -⟩ := says_ne_sound hp hg hl hf1
          refine ⟨q, hqe ▸ List.getElem_mem hlt, ?_⟩
          rw [if_neg heq, ← hs]; exact e
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_mach.path_check.hdr_says_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · ok_inj step; subst step; exact inv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 2000000 in
/-- `hdr_none_of`'s inner loop: header `h` differs from every subtag it has passed. -/
theorem hdr_none_inner (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {l : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    {hdrs : Slice U32} {subs : Slice U64} {h : Usize} {ar ar' : Arena} {all' : Bool}
    (hr : certcheck_mach.path_check.hdr_none_of_loop0_loop0 ar l hdrs subs h true 0#usize = ok (ar', all')) :
    Grows ar ar' ∧ (Grows ar' T → all' = true → ∀ q, hdrs.val[h.val]? = some q →
      ∀ s ∈ subs.val, ρ q.val ≠ s.bv) := by
  unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0 at hr
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Usize) => Grows ar st.1 ∧ (Grows st.1 T → st.2.1 = true →
      ∀ q, hdrs.val[h.val]? = some q → ∀ k (hk : k < subs.val.length), k < st.2.2.val →
        ρ q.val ≠ subs.val[k].bv))
    (fun (r : Arena × Bool) => Grows ar r.1 ∧ (Grows r.1 T → r.2 = true →
      ∀ q, hdrs.val[h.val]? = some q → ∀ s ∈ subs.val, ρ q.val ≠ s.bv))
    ?_ ?_ _ _ ?_ hr
  · rintro ⟨a1, al, t⟩ ⟨a2, al2, t2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨sv, ar1⟩, hsv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, rfl⟩ := step
      obtain ⟨hlt1, he1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
      obtain ⟨hlt2, he2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi2
      have ht1v := BeamcProofs.Ssa.add1_ok _ _ ht1
      obtain ⟨g1, hsvv⟩ := imm_val hp hovT hsv
      refine ⟨g0.trans g1, fun hg e q hq k hk hkt => ?_⟩
      split at hal1
      · rename_i hbt
        ok_inj hal1; subst hal1
        by_cases hkt' : k < t.val
        · exact (inv (g1.trans hg) e q hq k hk hkt')
        · have hkeq : k = t.val := by dsimp only at hkt; omega
          subst hkeq
          obtain ⟨hne, -⟩ := says_ne_sound hp hg hl (hb.trans (by rw [hbt]))
          have hq2 : i2 = q := by
            rw [he2]; rw [List.getElem?_eq_getElem hlt2] at hq; exact Option.some.inj hq
          subst hq2
          have hs1 : subs.val[t.val] = i1 := by rw [he1]
          rw [hs1, ← ofNat_val_u64, ← hsvv hg]
          exact hne
      · ok_inj hal1; subst hal1; cases e
    · simp at step
  · rintro ⟨a1, al, t⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.hdr_none_of_loop0_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i ht
      ok_inj step; subst step
      refine ⟨g0, fun hg e q hq s hs => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      exact inv hg e q hq k hk (by simp only [Slice.len, not_lt] at ht; dsimp only; scalar_tac)
  · exact ⟨Grows.refl _, fun _ _ _ _ k _ hk => by simp at hk⟩

set_option maxHeartbeats 2000000 in
/-- **`hdr_none_of`**: a `true` answer is a collected header node differing from every subtag. -/
theorem hdr_none_of_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar1 : Arena} {l : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    {hdrs : Slice U32} {subs : Slice U64} {found : Bool}
    (h : certcheck_mach.path_check.hdr_none_of ar l hdrs subs = ok (found, ar1)) :
    Grows ar ar1 ∧ (Grows ar1 T → found = true → ∃ q ∈ hdrs.val, ∀ s ∈ subs.val, ρ q.val ≠ s.bv) := by
  unfold certcheck_mach.path_check.hdr_none_of certcheck_mach.path_check.hdr_none_of_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Usize) => Grows ar st.1 ∧ (Grows st.1 T → st.2.1 = true →
      ∃ q ∈ hdrs.val, ∀ s ∈ subs.val, ρ q.val ≠ s.bv))
    (fun (r : Bool × Arena) => Grows ar r.2 ∧ (Grows r.2 T → r.1 = true →
      ∃ q ∈ hdrs.val, ∀ s ∈ subs.val, ρ q.val ≠ s.bv))
    ?_ ?_ _ _ ⟨Grows.refl _, fun _ e => by cases e⟩ h
  · rintro ⟨a1, fd, hh⟩ ⟨a2, fd2, hh2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.hdr_none_of_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · simp at step
      · obtain ⟨⟨ar3, al⟩, hin, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨h1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, rfl, -⟩ := step
        obtain ⟨g1, hin'⟩ := hdr_none_inner hp hovT hl hin
        refine ⟨g0.trans g1, fun hg e => ?_⟩
        have hlt' : hh.val < hdrs.val.length := by simp only [Slice.len] at hlt; scalar_tac
        refine ⟨hdrs.val[hh.val], List.getElem_mem hlt', ?_⟩
        exact hin' hg e _ (List.getElem?_eq_getElem hlt')
    · simp at step
  · rintro ⟨a1, fd, hh⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.hdr_none_of_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · ok_inj step; subst step; exact ⟨g0, inv⟩
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · ok_inj step; subst step; exact ⟨g0, inv⟩

/-! ## The rule, word level -/

/-- A collected header node of `w` (`header_subtag_of` found it) whose word is `sub`. -/
def BinHdr (ρ : Nat → BitVec 64) (ar : Arena) (w ep : U32) (P : BitVec 64 → Prop) : Prop :=
  ∃ p : U32, (∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar)) ∧ P (ρ p.val)

theorem hdr_refc_val : abi.HDR_REFC_BIN = ok 32#u64 := by
  first
    | (simp (disch := decide) only [abi.HDR_REFC_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; done)
    | (simp (disch := decide) only [abi.HDR_REFC_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; rfl)
    | (unfold abi.HDR_REFC_BIN; rfl)
theorem hdr_heap_val : abi.HDR_HEAP_BIN = ok 36#u64 := by
  first
    | (simp (disch := decide) only [abi.HDR_HEAP_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; done)
    | (simp (disch := decide) only [abi.HDR_HEAP_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; rfl)
    | (unfold abi.HDR_HEAP_BIN; rfl)
theorem hdr_sub_val : abi.HDR_SUB_BIN = ok 40#u64 := by
  first
    | (simp (disch := decide) only [abi.HDR_SUB_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; done)
    | (simp (disch := decide) only [abi.HDR_SUB_BIN, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok]; rfl)
    | (unfold abi.HDR_SUB_BIN; rfl)

set_option maxHeartbeats 3000000 in
/-- **`binary_rule`, the word level**: what an accepted rule says about `w`'s word (the tag, the
header subtag and the masked words at `w + 6` / `w + 14`), the arena growing, and `w`'s subgraph
live when the literals' are. -/
theorem binary_words (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {ar ar' : Arena} {l : certcheck_word.Lits} {bytes : Bool}
    {w ep : U32} {holds : Bool} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    (h : certcheck_mach.path_check.binary_rule ar l bytes w holds ep = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧
      (BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) ∧
      let IB := ρ w.val &&& 3#64 = 2#64
      let HIT := fun (c : Nat) => BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 c)
      let OTH := BinHdr ρ ar w ep (fun x => x ≠ BitVec.ofNat 64 32 ∧ x ≠ BitVec.ofNat 64 36 ∧
        x ≠ BitVec.ofNat 64 40)
      let WHOLE := MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.SIZE_OFF 0#u8 7#u64 true
      let ODD := MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.SIZE_OFF 0#u8 7#u64 false
      let FSET := MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.FLAG_OFF 62#u8 1#u64 false
      (holds = true → bytes = true → IB ∧ (HIT 32 ∨ (HIT 36 ∧ WHOLE) ∨ (HIT 40 ∧ WHOLE))) ∧
      (holds = true → bytes = false → IB ∧ (HIT 32 ∨ HIT 36 ∨ HIT 40)) ∧
      (holds = false → bytes = true → ¬ IB ∨ (IB ∧ (OTH ∨ (HIT 40 ∧ FSET))) ∨
        (IB ∧ (HIT 36 ∨ HIT 40) ∧ ODD)) ∧
      (holds = false → bytes = false → ¬ IB ∨ (IB ∧ (OTH ∨ (HIT 40 ∧ FSET)))) := by
  unfold certcheck_mach.path_check.binary_rule at h
  obtain ⟨⟨hdrs, ar1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨k3, ar2⟩, hk3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨tag, ar3⟩, htag, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bx, ar4⟩, hbx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ib, hib, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nb, hnb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c_refc, hc_refc, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hdr_refc_val] at hc_refc; ok_inj hc_refc; subst hc_refc
  obtain ⟨⟨refc, ar5⟩, hrefc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c_heap, hc_heap, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hdr_heap_val] at hc_heap; ok_inj hc_heap; subst hc_heap
  obtain ⟨⟨heap, ar6⟩, hheap, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c_sub, hc_sub, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hdr_sub_val] at hc_sub; ok_inj hc_sub; subst hc_sub
  obtain ⟨⟨sub, ar7⟩, hsub, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s4, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨other, ar8⟩, hother, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fclear, ar9⟩, hfclear, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fset, ar10⟩, hfset, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨whole, ar11⟩, hwhole, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨odd, ar12⟩, hodd, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar13, nbits⟩, hnbits, h⟩ := (bind_eq_ok _ _ _).mp h
  -- `not_bits`
  have hnb' : ar13 = ar12 ∧ (nbits = true → nb = true ∨ (ib = true ∧ (other = true ∨
      (sub = true ∧ fset = true)))) := by
    by_cases e1 : nb = true
    · simp only [e1, ↓reduceIte] at hnbits; ok_inj hnbits
      obtain ⟨rfl, rfl⟩ := hnbits; exact ⟨rfl, fun _ => .inl e1⟩
    · simp only [e1, Bool.false_eq_true, ↓reduceIte] at hnbits
      by_cases e2 : ib = true
      · simp only [e2, ↓reduceIte] at hnbits
        by_cases e3 : other = true
        · simp only [e3, ↓reduceIte] at hnbits; ok_inj hnbits
          obtain ⟨rfl, rfl⟩ := hnbits; exact ⟨rfl, fun _ => .inr ⟨e2, .inl e3⟩⟩
        · simp only [e3, Bool.false_eq_true, ↓reduceIte] at hnbits
          obtain ⟨b, hb, hnbits⟩ := (bind_eq_ok _ _ _).mp hnbits
          ok_inj hnbits
          obtain ⟨rfl, rfl⟩ := hnbits
          refine ⟨rfl, fun e => .inr ⟨e2, .inr ?_⟩⟩
          by_cases e4 : sub = true
          · simp only [e4, ↓reduceIte] at hb; ok_inj hb; exact ⟨e4, by rw [hb]; exact e⟩
          · simp only [e4, Bool.false_eq_true, ↓reduceIte] at hb; ok_inj hb; subst hb; cases e
      · simp only [e2, Bool.false_eq_true, ↓reduceIte] at hnbits; ok_inj hnbits
        obtain ⟨rfl, rfl⟩ := hnbits; exact ⟨rfl, fun e => by cases e⟩
  obtain ⟨e13, hnbits'⟩ := hnb'
  -- the decision
  have dec : ar13 = ar' ∧
      (holds = true → bytes = true → ib = true ∧ (refc = true ∨ (heap = true ∧ whole = true) ∨
        (sub = true ∧ whole = true))) ∧
      (holds = true → bytes = false → ib = true ∧ (refc = true ∨ heap = true ∨ sub = true)) ∧
      (holds = false → bytes = true → nbits = true ∨ (ib = true ∧ (heap = true ∨ sub = true) ∧
        odd = true)) ∧
      (holds = false → bytes = false → nbits = true) := by
    replace h : (if holds = true then
        if bytes = true then
          if ib = true then
            if refc = true then ok (true, ar13)
            else
              if heap = true then
                if whole = true then ok (true, ar13)
                else
                  if sub = true then if fclear = true then ok (whole, ar13) else ok (false, ar13) else ok (false, ar13)
              else if sub = true then if fclear = true then ok (whole, ar13) else ok (false, ar13) else ok (false, ar13)
          else ok (false, ar13)
        else
          if ib = true then
            if refc = true then ok (true, ar13)
            else if heap = true then ok (true, ar13) else if sub = true then ok (fclear, ar13) else ok (false, ar13)
          else ok (false, ar13)
      else
        if bytes = true then
          if nbits = true then ok (true, ar13)
          else
            if ib = true then
              if heap = true then ok (odd, ar13) else if sub = true then ok (odd, ar13) else ok (false, ar13)
            else ok (false, ar13)
        else ok (nbits, ar13) : Result (Bool × Arena)) = ok (true, ar') := h
    cases holds <;> cases bytes <;>
      simp only [Bool.false_eq_true, ↓reduceIte, if_true, if_false] at h <;>
      (repeat' (split at h)) <;>
      simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and, reduceCtorEq] at h <;>
      simp_all
  obtain ⟨e13', dtt, dtf, dft, dff⟩ := dec
  have e12 : ar12 = ar' := e13.symm.trans e13'
  subst e12
  -- the arenas, in order
  obtain ⟨e1, hhd⟩ := ts_hdrs hp h0
  subst e1
  obtain ⟨g12, hk3v⟩ := imm_val hp hovT hk3
  obtain ⟨g23', htagv⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) htag
  have g23 : Grows ar2 ar3 := g23'
  obtain ⟨g34, hbxv⟩ := imm_val hp hovT hbx
  obtain ⟨g45, hrefc'⟩ := hdr_says_sound hp hovT hl hrefc
  obtain ⟨g56, hheap'⟩ := hdr_says_sound hp hovT hl hheap
  obtain ⟨g67, hsub'⟩ := hdr_says_sound hp hovT hl hsub
  obtain ⟨g78, hother'⟩ := hdr_none_of_sound hp hovT hl hother
  obtain ⟨g89, -⟩ := masked_word_says_sound hp hovT hl hfclear
  obtain ⟨g910, hfset'⟩ := masked_word_says_sound hp hovT hl hfset
  obtain ⟨g1011, hwhole'⟩ := masked_word_says_sound hp hovT hl hwhole
  obtain ⟨g1112, hodd'⟩ := masked_word_says_sound hp hovT hl hodd
  have g12T : Grows ar12 T := hg
  have g11T : Grows ar11 T := g1112.trans g12T
  have g10T : Grows ar10 T := g1011.trans g11T
  have g9T : Grows ar9 T := g910.trans g10T
  have g8T : Grows ar8 T := g89.trans g9T
  have g7T : Grows ar7 T := g78.trans g8T
  have g6T : Grows ar6 T := g67.trans g7T
  have g5T : Grows ar5 T := g56.trans g6T
  have g4T : Grows ar4 T := g45.trans g5T
  have g3T : Grows ar3 T := g34.trans g4T
  have g2T : Grows ar2 T := g23.trans g3T
  have g1T : Grows ar1 T := g12.trans g2T
  have gAll : Grows ar1 ar12 := g12.trans (g23.trans (g34.trans (g45.trans (g56.trans (g67.trans
    (g78.trans (g89.trans (g910.trans (g1011.trans g1112)))))))))
  -- the tag
  have tagv : ρ tag.val = ρ w.val &&& 3#64 := by
    rw [htagv T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) g3T.1
      (not_overflow_of_grows g3T hovT), hk3v g2T, ofNat_val_u64]
    have m3 : (abi.TAG_PRIMARY_MASK : U64).bv = 3#64 := by unfold abi.TAG_PRIMARY_MASK; rfl
    rw [m3]; rfl
  have bxv : ρ bx.val = 2#64 := by
    rw [hbxv g4T, ofNat_val_u64]
    unfold abi.TAG_PRIMARY_BOXED; rfl
  have taglive : BeamcProofs.RouteB.Cut.Word.LiveSub E T tag →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T w := alu_and_live hovT htag g3T
  have ibs : ib = true → ρ w.val &&& 3#64 = 2#64 ∧
      (BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
    intro e
    obtain ⟨heq, hlv'⟩ := says_eq_sound hp g4T hl (hib.trans (by rw [e]))
    exact ⟨by rw [← tagv, heq, bxv], fun hL => taglive (hlv' hL).1⟩
  have nbs : nb = true → ρ w.val &&& 3#64 ≠ 2#64 ∧
      (BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
    intro e
    obtain ⟨hne, hlv'⟩ := says_ne_sound hp g4T hl (hnb.trans (by rw [e]))
    exact ⟨by rw [← tagv, ← bxv]; exact hne, fun hL => taglive (hlv' hL).1⟩
  -- the headers
  have hhd' := hhd g1T
  have toBin : ∀ P : BitVec 64 → Prop, (∃ p ∈ hdrs.val, P (ρ p.val)) → BinHdr ρ ar1 w ep P := by
    rintro P ⟨p, hp', hP⟩
    exact ⟨p, (hhd' p hp').2, hP⟩
  have hit : ∀ (b : Bool) (c : U64) (ar0 : Arena), Grows ar0 T →
      (Grows ar0 T → b = true → HdrHit ρ hdrs.deref c true) → b = true →
      BinHdr ρ ar1 w ep (fun x => x = BitVec.ofNat 64 c.val) := by
    intro b c ar0 hg0 hh e
    obtain ⟨p, hp', hpe⟩ := hh hg0 e
    simp only [↓reduceIte] at hpe
    exact toBin _ ⟨p, by simpa [alloc.vec.Vec.deref] using hp', by rw [hpe, ofNat_val_u64]⟩
  have s4v : s4.val = [32#u64, 36#u64, 40#u64] := by
    first
      | (simp only [lift] at hs4; ok_inj hs4; rw [← hs4]; rfl)
      | (simp only [lift] at hs4; ok_inj hs4; subst hs4; rfl)
      | (simp [lift, Array.to_slice] at hs4; rw [← hs4]; rfl)
  have oth : other = true → BinHdr ρ ar1 w ep (fun x => x ≠ BitVec.ofNat 64 32 ∧
      x ≠ BitVec.ofNat 64 36 ∧ x ≠ BitVec.ofNat 64 40) := by
    intro e
    obtain ⟨p, hp', hne⟩ := hother' g8T e
    rw [s4v] at hne
    refine toBin _ ⟨p, by simpa [alloc.vec.Vec.deref] using hp', fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact hne 32#u64 (by simp) (by rw [e]; rfl)
    · exact hne 36#u64 (by simp) (by rw [e]; rfl)
    · exact hne 40#u64 (by simp) (by rw [e]; rfl)
  have live : BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w := by
    intro hL
    have : ib = true ∨ nb = true := by
      cases holds <;> cases bytes
      · rcases hnbits' (dff rfl rfl) with e | ⟨e, -⟩
        · exact .inr e
        · exact .inl e
      · rcases dft rfl rfl with e | ⟨e, -⟩
        · rcases hnbits' e with e | ⟨e, -⟩
          · exact .inr e
          · exact .inl e
        · exact .inl e
      · exact .inl (dtf rfl rfl).1
      · exact .inl (dtt rfl rfl).1
    rcases this with e | e
    · exact (ibs e).2 hL
    · exact (nbs e).2 hL
  refine ⟨gAll, live, ?_⟩
  dsimp only
  have h32 : ∀ b, (Grows ar5 T → b = true → HdrHit ρ hdrs.deref 32#u64 true) → b = true →
      BinHdr ρ ar1 w ep (fun x => x = BitVec.ofNat 64 32) := fun b hh e => hit b 32#u64 ar5 g5T hh e
  have h36 : ∀ b, (Grows ar6 T → b = true → HdrHit ρ hdrs.deref 36#u64 true) → b = true →
      BinHdr ρ ar1 w ep (fun x => x = BitVec.ofNat 64 36) := fun b hh e => hit b 36#u64 ar6 g6T hh e
  have h40 : ∀ b, (Grows ar7 T → b = true → HdrHit ρ hdrs.deref 40#u64 true) → b = true →
      BinHdr ρ ar1 w ep (fun x => x = BitVec.ofNat 64 40) := fun b hh e => hit b 40#u64 ar7 g7T hh e
  have nbits_cases : nbits = true → ρ w.val &&& 3#64 ≠ 2#64 ∨ (ρ w.val &&& 3#64 = 2#64 ∧
      (BinHdr ρ ar1 w ep (fun x => x ≠ BitVec.ofNat 64 32 ∧ x ≠ BitVec.ofNat 64 36 ∧
        x ≠ BitVec.ofNat 64 40) ∨ (BinHdr ρ ar1 w ep (fun x => x = BitVec.ofNat 64 40) ∧
        MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.FLAG_OFF 62#u8 1#u64 false))) := by
    intro e
    rcases hnbits' e with e1 | ⟨e2, e3 | ⟨e4, e5⟩⟩
    · exact .inl (nbs e1).1
    · exact .inr ⟨(ibs e2).1, .inl (oth e3)⟩
    · exact .inr ⟨(ibs e2).1, .inr ⟨h40 _ hsub' e4, hfset' g10T e5⟩⟩
  refine ⟨fun ht hb => ?_, fun ht hb => ?_, fun ht hb => ?_, fun ht hb => ?_⟩
  · obtain ⟨e1, e2 | ⟨e3, e4⟩ | ⟨e3, e4⟩⟩ := dtt ht hb
    · exact ⟨(ibs e1).1, .inl (h32 _ hrefc' e2)⟩
    · exact ⟨(ibs e1).1, .inr (.inl ⟨h36 _ hheap' e3, hwhole' g11T e4⟩)⟩
    · exact ⟨(ibs e1).1, .inr (.inr ⟨h40 _ hsub' e3, hwhole' g11T e4⟩)⟩
  · obtain ⟨e1, e2 | e2 | e2⟩ := dtf ht hb
    · exact ⟨(ibs e1).1, .inl (h32 _ hrefc' e2)⟩
    · exact ⟨(ibs e1).1, .inr (.inl (h36 _ hheap' e2))⟩
    · exact ⟨(ibs e1).1, .inr (.inr (h40 _ hsub' e2))⟩
  · rcases dft ht hb with e | ⟨e1, e2 | e2, e3⟩
    · rcases nbits_cases e with x | x
      · exact .inl x
      · exact .inr (.inl x)
    · exact .inr (.inr ⟨(ibs e1).1, .inl (h36 _ hheap' e2), hodd' g12T e3⟩)
    · exact .inr (.inr ⟨(ibs e1).1, .inr (h40 _ hsub' e2), hodd' g12T e3⟩)
  · exact nbits_cases (dff ht hb)

/-! ## The rule, value level -/

/-- `is_binary` on a non-bitstring is `false`, on a bitstring its byte alignment. -/
theorem check_binary (v : FullVal) :
    BeamcProofs.SsaSym.typeTestVal 8 v =
      some (match v with | .bitstring s => s.bits.length % 8 == 0 | _ => false) := by
  cases v <;> rfl

/-- `is_bitstring`: whether the value is a bitstring. -/
theorem check_bitstring (v : FullVal) :
    BeamcProofs.SsaSym.typeTestVal 9 v =
      some (match v with | .bitstring _ => true | _ => false) := by
  cases v <;> rfl

/-- A word the agreeing view holds is below `2 ^ 64`. -/
theorem stable_lt (hva : ViewAgreesAll E) {n : Nat} {y : UInt64} (hs : E.view.stable n = some y) :
    n < 2 ^ 64 := by
  obtain ⟨m, -, hagr⟩ := hva
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · rename_i hc; exact hc.2
  · cases hw

/-- **A current-epoch `Load` reads the agreeing view**: the stable word at its address. -/
theorem load_view (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {x a ep : U32}
    (hx : (wArena T)[x.val]? = some (.Load a ep)) (hep : E.epoch = ep.val) {y : UInt64}
    (hs : E.view.stable (ρ a.val).toNat = some y) : ρ x.val = BitVec.ofNat 64 y.toNat := by
  obtain ⟨m, hm, hagr⟩ := hva
  have hm' : E.memAt (u ep) = some m := by simp only [u]; rw [← hep]; exact hm
  have hl := hp.load _ _ _ _ hx hm'
  simp only [u] at hl
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    have hb : BitVec.ofNat 64 (ρ a.val).toNat = ρ a.val :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [hl, ← hw, hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · cases hw

theorem size_off_bv : (certcheck_mach.path_check.binary_rule.SIZE_OFF : I64).bv = 6#64 := by
  unfold certcheck_mach.path_check.binary_rule.SIZE_OFF; rfl
theorem flag_off_bv : (certcheck_mach.path_check.binary_rule.FLAG_OFF : I64).bv = 14#64 := by
  unfold certcheck_mach.path_check.binary_rule.FLAG_OFF; rfl

/-- The masked word of a `MaskedSays` at `w + k`, read through the view: the stable word there. -/
theorem masked_view (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {w ep : U32}
    {off : I64} {k : Nat} (hk : off.bv = BitVec.ofNat 64 k) {shr : U8} {mask : U64} {zero : Bool}
    (hm : MaskedSays ρ T w ep off shr mask zero) (hep : E.epoch = ep.val) {y : UInt64}
    (hs : E.view.stable ((ρ w.val).toNat + k) = some y) :
    if zero then (BitVec.ofNat 64 y.toNat >>> (shr.val % 64)) &&& mask.bv = 0#64
    else (BitVec.ofNat 64 y.toNat >>> (shr.val % 64)) &&& mask.bv ≠ 0#64 := by
  obtain ⟨x, a, hx, ha, hv⟩ := hm
  have hlt := stable_lt hva hs
  have hat : (ρ a.val).toNat = (ρ w.val).toNat + k := by
    rw [ha, hk]; exact BeamcProofs.Sim.ReprRules.BinaryShape.add_toNat_of_lt (by omega)
  rw [← hat] at hs
  rw [← load_view hp hva hx hep hs]
  exact hv

/-- The low 3 bits of a stable size word: zero iff the size is a multiple of 8. -/
theorem and7 (x : Nat) : x &&& (2 ^ 3 - 1) % 2 ^ 64 = x % 8 := by
  rw [show (2 ^ 3 - 1) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem low3_iff (n : Nat) {mask : U64} (hm : mask = 7#u64) :
    (BitVec.ofNat 64 (UInt64.ofNat n).toNat >>> ((0#u8 : U8).val % 64)) &&& mask.bv = 0#64 ↔
      n % 8 = 0 := by
  subst hm
  show (BitVec.ofNat 64 (UInt64.ofNat n).toNat >>> 0) &&& BitVec.ofNat 64 (2 ^ 3 - 1) = 0#64 ↔ n % 8 = 0
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt64.toNat_ofNat',
      Nat.shiftRight_zero, and7] at this
    omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt64.toNat_ofNat',
      Nat.shiftRight_zero, and7]
    omega

/-- Bit 62 of a stable word, as `FSET` reads it. -/
theorem bit62 (y : UInt64) (h0 : (y.toNat >>> 62) % 2 = 0) {mask : U64} (hm : mask = 1#u64) :
    (BitVec.ofNat 64 y.toNat >>> ((62#u8 : U8).val % 64)) &&& mask.bv = 0#64 := by
  subst hm
  show (BitVec.ofNat 64 y.toNat >>> 62) &&& BitVec.ofNat 64 1 = 0#64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt y.toNat_lt, show 1 % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]
  rw [h0]

/-- The header subtag a header node's word names, as a natural number. -/
theorem sub_val_iff (hd : UInt64) (c : Nat) (hc : c < 64) :
    BitVec.ofNat 64 hd.toNat &&& 60#64 = BitVec.ofNat 64 c ↔ hd.toNat &&& 60 = c := by
  have hl : hd.toNat &&& 60 < 64 := lt_of_le_of_lt Nat.and_le_right (by decide)
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt] at this
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)] at this
    exact this
  · intro e
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact e

set_option maxHeartbeats 3000000 in
/-- **BINARY-RULE-SOUND** (`AX_BINARY`, F-A): `type_set_rule` on `is_binary` / `is_bitstring`
accepted grows the arena, keeps `w` live when the literals are, and its verdict is the type
test's on every value `w` represents in an agreeing view. -/
theorem binary_rule_sound : BinaryRuleSound := by
  intro T ar ar' E ρ l code w holds ep hcode h hg hovT hawf hp hep hl
  have small : T.nodes.val.length ≤ 4294967295 := hawf.2
  obtain ⟨bytes, hb, hbytes⟩ : ∃ bytes,
      certcheck_mach.path_check.binary_rule ar l bytes w holds ep = ok (true, ar') ∧
        (bytes = true ↔ code = 8#u16) := by
    unfold certcheck_mach.path_check.type_set_rule at h
    rcases hcode with rfl | rfl
    · rw [if_pos rfl] at h; exact ⟨_, h, decide_eq_true_iff⟩
    · rw [if_neg (by decide), if_pos rfl] at h; exact ⟨_, h, decide_eq_true_iff⟩
  have hw := binary_words hp small hovT hl hb hg
  dsimp only at hw
  obtain ⟨gr, live, dtt, dtf, dft, dff⟩ := hw
  refine ⟨gr, live, fun hva v b hr htt => ?_⟩
  have gT : Grows ar T := gr.trans hg
  have hIB := BeamcProofs.Sim.ReprRules.TypeShape.and3_iff (ρ w.val)
  have notbs : ¬ (ρ w.val &&& 3#64 = 2#64) → ∀ s, v ≠ .bitstring s := fun hn s =>
    BeamcProofs.Sim.ReprRules.BinaryShape.binary_not_boxed hr (fun e => hn (hIB.mpr e)) s
  -- the header word, read through the agreeing view
  have hdr : ∀ (P : BitVec 64 → Prop), BinHdr ρ ar w ep P → ∀ hd,
      E.view.stable (ρ w.val - 2#64).toNat = some hd → P (BitVec.ofNat 64 hd.toNat &&& 60#64) := by
    rintro P ⟨p, ⟨lit, hf⟩, hP⟩ hd hs
    obtain ⟨-, x, a1, hx, ha1, hh⟩ := header_subtag_of_sound hp gT hf
    rw [hdr_val hp hva ⟨x, a1, ep, hx, hep.symm, ha1, hh⟩ hs] at hP
    exact hP
  have hit : ∀ c, c < 64 → BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 c) → ∀ hd,
      E.view.stable (ρ w.val - 2#64).toNat = some hd → hd.toNat &&& 60 = c :=
    fun c hc hb hd hs => (sub_val_iff hd c hc).mp (hdr _ hb hd hs)
  have oth : BinHdr ρ ar w ep (fun x => x ≠ BitVec.ofNat 64 32 ∧ x ≠ BitVec.ofNat 64 36 ∧
      x ≠ BitVec.ofNat 64 40) → ∀ hd, E.view.stable (ρ w.val - 2#64).toNat = some hd →
      hd.toNat &&& 60 ≠ hdrRefcBin ∧ hd.toNat &&& 60 ≠ hdrHeapBin ∧ hd.toNat &&& 60 ≠ hdrSubBin := by
    intro hb hd hs
    obtain ⟨n1, n2, n3⟩ := hdr _ hb hd hs
    exact ⟨fun e => n1 ((sub_val_iff hd 32 (by decide)).mpr e),
      fun e => n2 ((sub_val_iff hd 36 (by decide)).mpr e),
      fun e => n3 ((sub_val_iff hd 40 (by decide)).mpr e)⟩
  -- a bitstring found by a header hit
  have refcB : ρ w.val &&& 3#64 = 2#64 → BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 32) →
      ∃ s, v = .bitstring s ∧ s.bits.length % 8 = 0 := by
    intro h3 hb
    obtain ⟨hd, hs⟩ := BeamcProofs.Sim.ReprRules.TypeShape.fullRepr_boxed_header hr h3
    exact BeamcProofs.Sim.ReprRules.BinaryShape.binary_refc hr (hIB.mp h3) hs (hit 32 (by decide) hb hd hs)
  have heapB : ρ w.val &&& 3#64 = 2#64 → BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 36) →
      ∃ s, v = .bitstring s ∧ E.view.stable ((ρ w.val).toNat + 6) = some (UInt64.ofNat s.bits.length) := by
    intro h3 hb
    obtain ⟨hd, hs⟩ := BeamcProofs.Sim.ReprRules.TypeShape.fullRepr_boxed_header hr h3
    exact BeamcProofs.Sim.ReprRules.BinaryShape.binary_heap hr (hIB.mp h3) hs (hit 36 (by decide) hb hd hs)
  have subB : ρ w.val &&& 3#64 = 2#64 → BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 40) →
      ∃ s, v = .bitstring s ∧
        (∃ x : UInt64, E.view.stable ((ρ w.val).toNat + 14) = some x ∧ (x.toNat >>> 62) % 2 = 0) ∧
        E.view.stable ((ρ w.val).toNat + 6) = some (UInt64.ofNat s.bits.length) := by
    intro h3 hb
    obtain ⟨hd, hs⟩ := BeamcProofs.Sim.ReprRules.TypeShape.fullRepr_boxed_header hr h3
    exact BeamcProofs.Sim.ReprRules.BinaryShape.binary_sub hr (hIB.mp h3) hs (hit 40 (by decide) hb hd hs)
  -- what is not a bitstring
  have notBits : (¬ (ρ w.val &&& 3#64 = 2#64) ∨ (ρ w.val &&& 3#64 = 2#64 ∧
      (BinHdr ρ ar w ep (fun x => x ≠ BitVec.ofNat 64 32 ∧ x ≠ BitVec.ofNat 64 36 ∧
        x ≠ BitVec.ofNat 64 40) ∨ (BinHdr ρ ar w ep (fun x => x = BitVec.ofNat 64 40) ∧
        MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.FLAG_OFF 62#u8 1#u64 false)))) →
      ∀ s, v ≠ .bitstring s := by
    rintro (hn | ⟨h3, ho | ⟨h40, hf⟩⟩) s
    · exact notbs hn s
    · obtain ⟨hd, hs⟩ := BeamcProofs.Sim.ReprRules.TypeShape.fullRepr_boxed_header hr h3
      exact BeamcProofs.Sim.ReprRules.BinaryShape.binary_other hr (hIB.mp h3) hs (oth ho hd hs) s
    · intro _
      obtain ⟨_, _, ⟨y, hy, hc⟩, _⟩ := subB h3 h40
      have hm := masked_view hp hva (k := 14) flag_off_bv hf hep hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      exact hm (bit62 y hc rfl)
  -- the size word's low bits
  have sizeB : ∀ (s : BitSlice) (zero : Bool),
      E.view.stable ((ρ w.val).toNat + 6) = some (UInt64.ofNat s.bits.length) →
      MaskedSays ρ T w ep certcheck_mach.path_check.binary_rule.SIZE_OFF 0#u8 7#u64 zero →
      (zero = true → s.bits.length % 8 = 0) ∧ (zero = false → s.bits.length % 8 ≠ 0) := by
    intro s zero hs hm
    have hv := masked_view hp hva (k := 6) size_off_bv hm hep hs
    cases zero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv
      exact ⟨fun e => (by cases e), fun _ e => hv ((low3_iff _ rfl).mpr e)⟩
    · simp only [↓reduceIte] at hv
      exact ⟨fun _ => (low3_iff _ rfl).mp hv, fun e => (by cases e)⟩
  have codeOf : (bytes = true → code = 8#u16) ∧ (bytes = false → code = 9#u16) := by
    refine ⟨hbytes.mp, fun e => ?_⟩
    rcases hcode with h8 | h9
    · rw [hbytes.mpr h8] at e; cases e
    · exact h9
  cases holds <;> cases bytes
  · -- `is_bitstring` false
    rw [codeOf.2 rfl] at htt
    have := htt.symm.trans (check_bitstring v)
    simp only [Option.some.injEq] at this
    rw [this]
    have nb := notBits (dff rfl rfl)
    cases v <;> first | rfl | exact absurd rfl (nb _)
  · -- `is_binary` false
    rw [codeOf.1 rfl] at htt
    have := htt.symm.trans (check_binary v)
    simp only [Option.some.injEq] at this
    rw [this]
    rcases dft rfl rfl with hn | hn2 | ⟨h3, h36 | h40, ho⟩
    · have nb := notBits (.inl hn)
      cases v <;> first | rfl | exact absurd rfl (nb _)
    · have nb := notBits (.inr hn2)
      cases v <;> first | rfl | exact absurd rfl (nb _)
    · obtain ⟨s, rfl, hs⟩ := heapB h3 h36
      have := (sizeB s false hs ho).2 rfl
      simpa using this
    · obtain ⟨s, rfl, -, hs⟩ := subB h3 h40
      have := (sizeB s false hs ho).2 rfl
      simpa using this
  · -- `is_bitstring` true
    rw [codeOf.2 rfl] at htt
    have := htt.symm.trans (check_bitstring v)
    simp only [Option.some.injEq] at this
    rw [this]
    obtain ⟨h3, h32 | h36 | h40⟩ := dtf rfl rfl
    · obtain ⟨s, rfl, -⟩ := refcB h3 h32; rfl
    · obtain ⟨s, rfl, -⟩ := heapB h3 h36; rfl
    · obtain ⟨s, rfl, -⟩ := subB h3 h40; rfl
  · -- `is_binary` true
    rw [codeOf.1 rfl] at htt
    have := htt.symm.trans (check_binary v)
    simp only [Option.some.injEq] at this
    rw [this]
    obtain ⟨h3, h32 | ⟨h36, hw⟩ | ⟨h40, hw⟩⟩ := dtt rfl rfl
    · obtain ⟨s, rfl, hs⟩ := refcB h3 h32; simpa using hs
    · obtain ⟨s, rfl, hs⟩ := heapB h3 h36
      simpa using (sizeB s true hs hw).1 rfl
    · obtain ⟨s, rfl, -, hs⟩ := subB h3 h40
      simpa using (sizeB s true hs hw).1 rfl

end BinaryRule

end BeamcProofs.RouteB.Cut.Wexpand

namespace BeamcProofs.RouteB.Cut.Word
open BeamcCore.CertCheck

/-- **`W_TYPE_SET` without the binary premise**: `rule_sound_W_TYPE_SET` with codes 8 / 9 discharged
by `Wexpand.binary_rule_sound` (AX_BINARY, F-A). -/
theorem rule_sound_W_TYPE_SET_bin {Side : SideT} (hwx : BeamcProofs.RouteB.Cut.Word.WexpandSoundThm Side) :
    RuleSoundIf Side certcheck_word.W_TYPE_SET TypeSetRun :=
  rule_sound_W_TYPE_SET hwx Wexpand.binary_rule_sound

end BeamcProofs.RouteB.Cut.Word
