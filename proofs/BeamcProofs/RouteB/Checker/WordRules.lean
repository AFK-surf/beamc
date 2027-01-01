import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.RouteB.Checker.VlkLive

/-! # Rule 9: the word rules `W_UNBOX`, `W_I64_ARITH`, `W_TERM_ORDER` (B3)

Each rule's `RuleSound`, from `WexpandSoundThm` / `WexpandFrameThm` (`WexpandRows`).
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

theorem codes18 :
    ((18#u16 = 1#u16) = False) ∧ ((18#u16 = 6#u16) = False) ∧ ((18#u16 = 11#u16) = False) ∧
    ((18#u16 = 20#u16) = False) ∧ ((18#u16 = 23#u16) = False) ∧ ((18#u16 = 26#u16) = False) ∧
    ((18#u16 = 27#u16) = False) ∧ ((18#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

/-! ## Shared facts -/

theorem opSig_lt {o : Nat} {r : List (Option BeamcCore.Opt.ssa.ValType) × BeamcCore.Opt.ssa.ValType}
    (h : BeamcProofs.SsaSym.opSig o = some r) : o < 32768 := by
  by_contra hc
  unfold BeamcProofs.SsaSym.opSig at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  split at h <;> first | omega | cases h

theorem or_hi_val {x : Std.U16} (hx : x.val < 32768) : (x ||| 32768#u16).val = x.val + 32768 := by
  rw [UScalar.val_or]
  have e : (32768#u16).val = 1 <<< 15 := rfl
  rw [e, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hx)]
  simp [Nat.shiftLeft_eq]; omega

theorem absArena_fails {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {o : Std.U16} {a b : Std.U32}
    (hn : ar.nodes.val[i]? = some (.Fails o a b)) :
    (BeamcProofs.SsaSym.Ext.absArena ar)[i]? = some (.fails o.val a.val b.val) := by
  rw [BeamcProofs.SsaSym.Ext.absArena_get, hn]; rfl

theorem denoteFails_some {arA : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {i o a b : Nat}
    {r : Bool} (hn : arA[i]? = some (.fails o a b))
    (h : BeamcProofs.SsaSym.denoteFails arA V i = some r) :
    ∃ va, BeamcProofs.SsaSym.denote arA V a = some va ∧
      ((b = BeamcProofs.SsaSym.NONE ∧ BeamcProofs.SsaSym.failsOpX V.names o va none = some r) ∨
       (b ≠ BeamcProofs.SsaSym.NONE ∧ ∃ vb, BeamcProofs.SsaSym.denote arA V b = some vb ∧
          BeamcProofs.SsaSym.failsOpX V.names o va (some vb) = some r)) := by
  rw [BeamcProofs.SsaSym.denoteFails.eq_def, hn] at h
  dsimp only at h
  split at h
  · split at h
    · simp at h
    · rename_i va hva
      refine ⟨va, hva, ?_⟩
      split at h
      · exact .inl ⟨‹_›, h⟩
      · rename_i hb
        split at h
        · split at h
          · simp at h
          · rename_i vb hvb
            exact .inr ⟨hb, vb, hvb, h⟩
        · simp at h
  · simp at h

/-- An operand of a lane-`Term` position has a term value (`TypedOps`, `denoteTyped`). -/
theorem term_lane_of {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} (vs : ValSem f V T E) {x : Nat}
    (hx : BeamcProofs.SsaSym.LaneFits (some .Term)
      (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x)) {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x = some v) :
    BeamcProofs.SsaSym.valLane v = .Term := by
  unfold BeamcProofs.SsaSym.LaneFits at hx
  cases hl : BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x with
  | none => rw [hl] at hx; cases hx
  | some t =>
    rw [hl] at hx
    have : t = .Term := by
      cases t <;> simp [BeamcProofs.SsaSym.valTypeCode] at hx ⊢
    subst this
    exact vs.denoteTyped _ _ _ hl hv

theorem evalOpX_hi (names : List String) (va : FullVal) (x : Option FullVal) :
    BeamcProofs.SsaSym.evalOpX names 32786 va x = none := by
  unfold BeamcProofs.SsaSym.evalOpX
  have : BeamcProofs.SsaSym.opRow 32786 va x = none := by cases x <;> rfl
  rw [this]
  dsimp only
  unfold BeamcProofs.SsaSym.extEval
  rw [if_neg (by omega), if_neg (by omega)]
  cases x <;> cases va <;> rfl

theorem failsOpX_unbox_small (names : List String) {n : Int} (hn : IsFixnum n) :
    BeamcProofs.SsaSym.failsOpX names 18 (.int n) none = some false := by
  unfold BeamcProofs.SsaSym.failsOpX
  have : BeamcProofs.SsaSym.opRow 18 (.int n) none = none := rfl
  rw [this]
  unfold BeamcProofs.SsaSym.extFails
  have e : BeamcProofs.SsaSym.extEval names 18 (.int n) none = some (.i64 (Int64.ofInt n)) := by
    unfold BeamcProofs.SsaSym.extEval
    rw [if_neg (by omega), if_neg (by omega)]
    unfold IsFixnum at hn
    try (show BeamcProofs.SsaSym.ext18 _ _ = _; unfold BeamcProofs.SsaSym.ext18)
    simp only [hn, and_self, ite_true]
  rw [e]

/-- The tail of the `W_UNBOX` (`!holds`) body: the operand is `UNBOX_I64` failing and `is_small`
accepted the operand word. -/
theorem unbox_tail {op' : Std.U16} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {wa : Std.U32} {work2 work' : Std.U64}
    (h : (do
      let i ← lift (ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16)
      if op' = i then
        do
          let (b1, ar3) ← certcheck_word.is_small ar2 pre wa
          ok (b1, ar3, work2)
      else ok (false, ar2, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
      = ok (true, ar', work')) :
    op' = ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16 ∧ certcheck_word.is_small ar2 pre wa = ok (true, ar') := by
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi; ok_inj hi; subst hi
  split at h
  · rename_i hop
    obtain ⟨⟨b1, ar3⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    change ok (b1, ar3, work2) = ok (true, ar', work') at h
    ok_inj h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨hop, hs⟩
  · ok_inj h; exact h.1.elim

theorem c_unbox_hi : (ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16).val = 32786 := by
  unfold ssa_sym.ssa.OP_UNBOX_I64; rfl

/-- The second operand's expansion (absent, or one `wexpand` run). -/
theorem second_opnd {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits}
    {al : Slice Std.U32}
    {b ep wb : Std.U32} {work1 work2 : Std.U64}
    (h : (if b = ssa_sym.sym.NONE then ok (ar1, work1, ssa_sym.sym.NONE) else do
        let (wb1, ar3, work3) ← certcheck_word.wexpand ar1 lits al b ep work1
        ok (ar3, work3, wb1) : Result (BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Std.U32))
      = ok (ar2, work2, wb)) :
    (b = ssa_sym.sym.NONE ∧ ar2 = ar1 ∧ wb = ssa_sym.sym.NONE) ∨
      (b ≠ ssa_sym.sym.NONE ∧ ∃ w3, certcheck_word.wexpand ar1 lits al b ep work1 = ok (wb, ar2, w3)) := by
  split at h
  · ok_inj h; exact .inl ⟨‹_›, h.1.symm, h.2.2.symm⟩
  · rename_i hb
    obtain ⟨⟨wb1, ar3, work3⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
    change ok (ar3, work3, wb1) = ok (ar2, work2, wb) at h
    ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inr ⟨hb, _, he⟩

theorem second_grows {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits}
    {al : Slice Std.U32}
    {b ep wb : Std.U32} {work1 : Std.U64}
    (h : (b = ssa_sym.sym.NONE ∧ ar2 = ar1 ∧ wb = ssa_sym.sym.NONE) ∨
      (b ≠ ssa_sym.sym.NONE ∧ ∃ w3, certcheck_word.wexpand ar1 lits al b ep work1 = ok (wb, ar2, w3))) :
    ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, w3, he⟩
  · exact ⟨List.prefix_refl _, id⟩
  · exact Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ he

theorem wb_none {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits}
    {al : Slice Std.U32} {b ep wb : Std.U32} {work1 : Std.U64}
    (h : (b = ssa_sym.sym.NONE ∧ ar2 = ar1 ∧ wb = ssa_sym.sym.NONE) ∨
      (b ≠ ssa_sym.sym.NONE ∧ ∃ w3, certcheck_word.wexpand ar1 lits al b ep work1 = ok (wb, ar2, w3)))
    (hb : b.val = BeamcProofs.SsaSym.NONE) : wb = ssa_sym.sym.NONE := by
  rcases h with ⟨-, -, e⟩ | ⟨hne, -⟩
  · exact e
  · exact absurd (UScalar.eq_of_val_eq (by rw [hb, BeamcProofs.SsaSym.Ext.none_val])) hne

theorem no_ovf_back {x y : BeamcCore.Opt.ssa_sym.sym.Arena} (g : x.overflow = true → y.overflow = true)
    (hy : y.overflow = false) : x.overflow = false := by
  cases e : x.overflow
  · rfl
  · have := g e; rw [hy] at this; cases this

/-! ## `W_UNBOX` -/

set_option maxHeartbeats 2000000 in
/-- **`W_UNBOX`** (`!holds` only): `Fails(UNBOX_I64, a)` is false when `is_small` reads `a`'s word
as a small: the word represents a term (`TypedOps`), a small-tagged term is a fixnum, and
`UNBOX_I64` of a fixnum does not fail. -/
theorem rule_sound_W_UNBOX {Side : SideT} (hwx : WexpandSoundThm Side) :
    RuleSound Side certcheck_word.W_UNBOX := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hsP hsQ
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n20, n23, n26, n27, n28⟩ := codes18
  rw [c18] at h
  unfold certcheck_mach.path_check.word_rule at h
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n1, n6, n11, n20, n23, n26, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((18#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((18#u16 : Std.U16) = 30#u16) = False),
    (eq_false (by decide) : ((18#u16 : Std.U16) = 31#u16) = False),
    if_false, ite_false, ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  -- the common shape after the operand expansions
  have common : ∀ (op' : Std.U16) (a b : Std.U32) (wa wb : Std.U32) (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (work2 : Std.U64),
      (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then
            do
              let i ← lift (ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16)
              if op' = i then
                do
                  let (b1, ar3) ← certcheck_word.is_small ar2 pre wa
                  ok (b1, ar3, work2)
              else ok (false, ar2, work2)
          else ok (false, ar2, work2))
       else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then
            do
              let i ← lift (ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16)
              if op' = i then
                do
                  let (b1, ar3) ← certcheck_word.is_small ar2 pre wa
                  ok (b1, ar3, work2)
              else ok (false, ar2, work2)
          else ok (false, ar2, work2)) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      certcheck_word.value_leaves_kept ar2 a b wa wb = ok true ∧
      wa ≠ ssa_sym.sym.NONE ∧ op' = ssa_sym.ssa.OP_UNBOX_I64 ||| 32768#u16 ∧
        certcheck_word.is_small ar2 pre wa = ok (true, ar') := by
    intro op' a b wa wb ar1 ar2 work2 h
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hwa
    split at h
    · obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, unbox_tail h⟩
      · ok_inj h; exact h.1.elim
    split at h
    · ok_inj h; exact h.1.elim
    · obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, unbox_tail h⟩
      · ok_inj h; exact h.1.elim
  cases n with
  | Op op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, hop, -⟩ := common op a b wa wb ar1 ar2 work2 h
      -- an `Op` with code `UNBOX_I64 | 0x8000` has no value
      exfalso
      have hov' := hop
      have h14 : op.val ≠ 14 := by rw [hop, c_unbox_hi]; omega
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨-, -, hden⟩ := vs.sem _ _ _ hv
      obtain ⟨-, -, -, hs⟩ := common op a b wa wb ar1 ar2 work2 h
      have p1 := (hfr _ _ _ _ _ _ _ _ _ hwa).1
      have g12 := second_grows (second_opnd hwb)
      have p3 := (Wexpand.is_small_grows hs).1
      have hget' := prefix_get (p1.trans (g12.1.trans p3)) hget
      have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)).resolve_right
        fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget'] at e; cases e)
      obtain ⟨va, -, hcase⟩ := denote_op_some (absArena_op hget' h14) hd
      have hop' : op.val = 32786 := by rw [hop, c_unbox_hi]
      rw [hop'] at hcase
      rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩ <;> rw [evalOpX_hi] at he <;> cases he
    · try simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | Fails op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hop1; ok_inj hop1; subst hop1
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hvk, hwa0, hop, hs⟩ := common _ a b wa wb ar1 ar2 work2 h
      have p1 := hfr _ _ _ _ _ _ _ _ _ hwa
      have g12 := second_grows (second_opnd hwb)
      have g3 := Wexpand.is_small_grows hs
      have hget' := prefix_get (p1.1.trans (g12.1.trans g3.1)) hget
      have hT := absArena_fails hget'
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ht, hfl, -⟩ := vs.sem _ _ _ hv
      obtain ⟨bb, rfl, hdf⟩ := hfl ⟨op, a, b, hget'⟩
      obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inr hT)
      have hlt := opSig_lt hsig
      have h18 : op.val = 18 := by
        have := congrArg UScalar.val hop
        rw [or_hi_val (by omega), c_unbox_hi] at this; omega
      rw [h18] at hsig
      have e18 : BeamcProofs.SsaSym.opSig 18 = some ([some .Term], .I64) := rfl
      rw [e18] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, hbN⟩ := hm
      obtain ⟨va, hva, hcase⟩ := denoteFails_some hT hdf
      rcases hcase with ⟨hb0, hfo⟩ | ⟨hbn, -⟩
      swap
      · exact absurd hbN hbn
      have la := term_lane_of vs fa hva
      have o2 := no_ovf_back g3.2 hov
      have o1 := no_ovf_back g12.2 o2
      have WX := hwx f V E ρ ar' now (alloc.vec.Vec.deref alv) ep hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      have ts := (Wexpand.is_small_sound hp hov hs).2 rfl (Wexpand.Grows.refl _) hwa0 hpre
      have lv := vlkLive E ar' ar2 a b wa wb cond.val hvk g3.1 hawf
        (vkid_fails hget (p1.1.trans g12.1)).1 (vkid_fails hget (p1.1.trans g12.1)).2 (ts.2 hpl)
        (fun e => absurd (wb_none (second_opnd hwb) hb0) e)
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g3.1) o1 lv.1 va hva
      rw [la] at ra
      simp only [LaneRepr] at ra
      obtain ⟨m, rfl, fx⟩ := Wexpand.fullRepr_tag15 ra (Wexpand.tag15_toNat ts.1)
      rw [h18, failsOpX_unbox_small _ fx] at hfo
      simp only [Option.some.injEq] at hfo
      subst hfo
      simp only [BeamcProofs.SsaSym.valLane] at ht
      subst ht
      exact hv
    · try simp at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | _ => simp at h

/-! ## `W_I64_ARITH` -/

theorem codes23 :
    ((23#u16 = 1#u16) = False) ∧ ((23#u16 = 6#u16) = False) ∧ ((23#u16 = 11#u16) = False) ∧
    ((23#u16 = 18#u16) = False) ∧ ((23#u16 = 20#u16) = False) ∧ ((23#u16 = 26#u16) = False) ∧
    ((23#u16 = 27#u16) = False) ∧ ((23#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem opRow_big {o : Nat} (ho : 300 ≤ o) (va : FullVal) (x : Option FullVal) :
    BeamcProofs.SsaSym.opRow o va x = none := by
  unfold BeamcProofs.SsaSym.opRow
  split <;> first | omega | rfl

theorem extEval_big (names : List String) {o : Nat} (ho : 300 ≤ o) (hne : o ≠ 28673) (va : FullVal)
    (x : Option FullVal) : BeamcProofs.SsaSym.extEval names o va x = none := by
  unfold BeamcProofs.SsaSym.extEval
  rw [if_neg (by omega), if_neg (by omega)]
  split <;> first | omega | rfl

theorem evalOpX_big (names : List String) {o : Nat} (ho : 300 ≤ o) (hne : o ≠ 28673) (va : FullVal)
    (x : Option FullVal) : BeamcProofs.SsaSym.evalOpX names o va x = none := by
  unfold BeamcProofs.SsaSym.evalOpX
  rw [opRow_big ho]
  exact extEval_big names ho hne va x

/-- A lane-`t` operand has a lane-`t` value. -/
theorem lane_of {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} (vs : ValSem f V T E) {x : Nat}
    {t : BeamcCore.Opt.ssa.ValType}
    (hx : BeamcProofs.SsaSym.LaneFits (some t)
      (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x)) {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x = some v) :
    BeamcProofs.SsaSym.valLane v = t := by
  unfold BeamcProofs.SsaSym.LaneFits at hx
  cases hl : BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x with
  | none => rw [hl] at hx; cases hx
  | some t' =>
    rw [hl] at hx
    have : t' = t := by
      cases t' <;> cases t <;> simp [BeamcProofs.SsaSym.valTypeCode] at hx ⊢
    subst this
    exact vs.denoteTyped _ _ _ hl hv

set_option maxHeartbeats 800000 in
theorem failsOpX_checked {names : List String} {o : Nat} {neg : Bool}
    (ho : (o = 3 ∧ neg = false) ∨ (o = 4 ∧ neg = true)) (x y : Int64) {r : Bool}
    (h : BeamcProofs.SsaSym.failsOpX names o (.i64 x) (some (.i64 y)) = some r)
    (hno : (if neg then x.toBitVec.ssubOverflow y.toBitVec else x.toBitVec.saddOverflow y.toBitVec)
      = false) : r = false := by
  have ex : x.toInt = x.toBitVec.toInt := rfl
  have ey : y.toInt = y.toBitVec.toInt := rfl
  have emin : Int64.minValue.toInt = -9223372036854775808 := by decide
  have emax : Int64.maxValue.toInt = 9223372036854775807 := by decide
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.i64 x, .i64 y])) rfl] at h
    simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
    simp only [Bool.false_eq_true, ite_false, BitVec.saddOverflow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hno
    norm_num at hno
    have hc : Int64.minValue.toInt ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ Int64.maxValue.toInt := by
      rw [emin, emax]; omega
    simp only [hc.1, hc.2, and_self, ↓reduceIte] at h
    simp at h; first | exact h | exact h.symm
  · rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.i64 x, .i64 y])) rfl] at h
    simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
    simp only [ite_true, BitVec.ssubOverflow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hno
    norm_num at hno
    have hc : Int64.minValue.toInt ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ Int64.maxValue.toInt := by
      rw [emin, emax]; omega
    simp only [hc.1, hc.2, and_self, ↓reduceIte] at h
    simp at h; first | exact h | exact h.symm

theorem failsOpX_checked_mul {names : List String} (x y : Int64) {r : Bool}
    (h : BeamcProofs.SsaSym.failsOpX names 12 (.i64 x) (some (.i64 y)) = some r)
    (hno : BeamcProofs.Sim.mulOverflow64 x.toBitVec y.toBitVec = false) : r = false := by
  have emin : Int64.minValue.toInt = -(2 ^ 63) := by decide
  have emax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.i64 x, .i64 y])) rfl] at h
  simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
    I64Op.eval] at h
  simp only [BeamcProofs.Sim.mulOverflow64, decide_eq_false_iff_not, not_not] at hno
  have h1 := BitVec.le_toInt (x.toBitVec * y.toBitVec)
  have h2 := BitVec.toInt_lt (x := x.toBitVec * y.toBitVec)
  norm_num at h1 h2
  have hc : Int64.minValue.toInt ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ Int64.maxValue.toInt := by
    rw [emin, emax]
    have hx : x.toBitVec.toInt = x.toInt := rfl
    have hy : y.toBitVec.toInt = y.toInt := rfl
    rw [BitVec.toInt_mul] at hno
    rw [hx, hy] at hno
    rw [hno] at h1 h2
    omega
  simp only [hc.1, hc.2, and_self, ↓reduceIte] at h
  simp at h; first | exact h | exact h.symm

theorem failsOpX_arith_none {names : List String} {o : Nat} (ho : o = 3 ∨ o = 4 ∨ o = 12) (va : FullVal) :
    BeamcProofs.SsaSym.failsOpX names o va none = none := by
  rcases ho with rfl | rfl | rfl <;> cases va <;> rfl

theorem c_add_hi : (ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16).val = 32771 := by
  unfold ssa_sym.ssa.OP_ADD_I64; rfl

theorem c_sub_hi : (ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16).val = 32772 := by
  unfold ssa_sym.ssa.OP_SUB_I64; rfl

theorem c_mul_hi : (ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16).val = 32780 := by
  unfold ssa_sym.ssa.OP_MUL_I64; rfl

theorem arith_tail {op' : Std.U16} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {wa wb : Std.U32} {work2 work' : Std.U64}
    (h : (do
      let i ← lift (ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16)
      let i1 ← lift (ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16)
      let i2 ← lift (ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16)
      if op' = i then
        do
          let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
          if b2 then ok (true, ar3, work2)
          else if op' = i2 then
            do
              let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
              ok (b3, ar4, work2)
          else ok (false, ar3, work2)
      else if op' = i1 then
        do
          let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
          if b2 then ok (true, ar3, work2)
          else if op' = i2 then
            do
              let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
              ok (b3, ar4, work2)
          else ok (false, ar3, work2)
      else if op' = i2 then
        do
          let (b3, ar4) ← certcheck_word.no_ovf_mul ar2 pre wa wb
          ok (b3, ar4, work2)
      else ok (false, ar2, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
      = ok (true, ar', work')) :
    ((op' = ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16 ∨ op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16) ∧
      certcheck_word.no_ovf ar2 pre wa wb (decide (op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16))
        = ok (true, ar')) ∨
    (op' = ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16 ∧
      certcheck_word.no_ovf_mul ar2 pre wa wb = ok (true, ar')) := by
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi; ok_inj hi; subst hi
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi1; ok_inj hi1; subst hi1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi2; ok_inj hi2; subst hi2
  have fin : ∀ (hadd : op' = ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16 ∨
      op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16),
      (do
          let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb
            (decide (op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16))
          if b2 then ok (true, ar3, work2)
          else if op' = ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16 then
            do
              let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
              ok (b3, ar4, work2)
          else ok (false, ar3, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      (op' = ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16 ∨ op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16) ∧
      certcheck_word.no_ovf ar2 pre wa wb (decide (op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16))
        = ok (true, ar') := by
    intro hadd h
    obtain ⟨⟨b2, ar3⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    · rename_i hb2
      ok_inj h
      exact ⟨hadd, by rw [← h.2.1]; exact by simpa [hb2] using hs⟩
    · have hnm : op' ≠ ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16 := by
        intro e; have := congrArg UScalar.val e
        rcases hadd with e1 | e1
        · have := congrArg UScalar.val e1; rw [c_add_hi] at this; rw [c_mul_hi] at *; omega
        · have := congrArg UScalar.val e1; rw [c_sub_hi] at this; rw [c_mul_hi] at *; omega
      rw [if_neg hnm] at h; ok_inj h; exact h.1.elim
  split at h
  · exact .inl (fin (.inl ‹_›) h)
  split at h
  · exact .inl (fin (.inr ‹_›) h)
  split at h
  · obtain ⟨⟨b3, ar4⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    change ok (b3, ar4, work2) = ok (true, ar', work') at h
    ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
    exact .inr ⟨‹_›, hs⟩
  · ok_inj h; exact h.1.elim

set_option maxHeartbeats 2000000 in
/-- **`W_I64_ARITH`** (`!holds` only): `Fails(ADD_I64 / SUB_I64, a, b)` is false when the flag
literal says the word add / sub of the operands does not overflow (`NoOvfSem`, a named premise
of the run's side facts `Side`, instantiated by `Wexpand.WexpandSideAt`), given `WexpandSoundThm Side`
(`Wexpand.wexpandSoundThm`). -/
theorem rule_sound_W_I64_ARITH {Side : SideT} (hwx : WexpandSoundThm Side)
    (hnovf : ∀ {f V E ρ T lits al ep}, Side f V E ρ T lits al ep → @Wexpand.NoOvfSem T E ρ lits) :
    RuleSound Side certcheck_word.W_I64_ARITH := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hsP hsQ
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n18, n20, n26, n27, n28⟩ := codes23
  rw [c23] at h
  unfold certcheck_mach.path_check.word_rule at h
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n1, n6, n11, n18, n20, n26, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((23#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((23#u16 : Std.U16) = 30#u16) = False),
    (eq_false (by decide) : ((23#u16 : Std.U16) = 31#u16) = False),
    if_false, ite_false, ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  have common : ∀ (op' : Std.U16) (a b : Std.U32) (wa wb : Std.U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (work2 : Std.U64),
      (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then
            do
              let i ← lift (ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16)
              let i1 ← lift (ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16)
              let i2 ← lift (ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16)
              if op' = i then
                do
                  let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
                  if b2 then ok (true, ar3, work2)
                  else if op' = i2 then
                    do
                      let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
                      ok (b3, ar4, work2)
                  else ok (false, ar3, work2)
              else if op' = i1 then
                do
                  let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
                  if b2 then ok (true, ar3, work2)
                  else if op' = i2 then
                    do
                      let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
                      ok (b3, ar4, work2)
                  else ok (false, ar3, work2)
              else if op' = i2 then
                do
                  let (b3, ar4) ← certcheck_word.no_ovf_mul ar2 pre wa wb
                  ok (b3, ar4, work2)
              else ok (false, ar2, work2)
          else ok (false, ar2, work2))
       else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then
            do
              let i ← lift (ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16)
              let i1 ← lift (ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16)
              let i2 ← lift (ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16)
              if op' = i then
                do
                  let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
                  if b2 then ok (true, ar3, work2)
                  else if op' = i2 then
                    do
                      let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
                      ok (b3, ar4, work2)
                  else ok (false, ar3, work2)
              else if op' = i1 then
                do
                  let (b2, ar3) ← certcheck_word.no_ovf ar2 pre wa wb (op' = i1)
                  if b2 then ok (true, ar3, work2)
                  else if op' = i2 then
                    do
                      let (b3, ar4) ← certcheck_word.no_ovf_mul ar3 pre wa wb
                      ok (b3, ar4, work2)
                  else ok (false, ar3, work2)
              else if op' = i2 then
                do
                  let (b3, ar4) ← certcheck_word.no_ovf_mul ar2 pre wa wb
                  ok (b3, ar4, work2)
              else ok (false, ar2, work2)
          else ok (false, ar2, work2)) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      certcheck_word.value_leaves_kept ar2 a b wa wb = ok true ∧
      wa ≠ ssa_sym.sym.NONE ∧ (b.val ≠ (ssa_sym.sym.NONE : Std.U32).val → wb ≠ ssa_sym.sym.NONE) ∧
        (((op' = ssa_sym.ssa.OP_ADD_I64 ||| 32768#u16 ∨ op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16) ∧
          certcheck_word.no_ovf ar2 pre wa wb (decide (op' = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16))
            = ok (true, ar')) ∨
        (op' = ssa_sym.ssa.OP_MUL_I64 ||| 32768#u16 ∧
          certcheck_word.no_ovf_mul ar2 pre wa wb = ok (true, ar'))) := by
    intro op' a b wa wb ar2 work2 h
    by_cases hwa : wa = ssa_sym.sym.NONE
    · rw [if_pos hwa] at h; ok_inj h; exact h.1.elim
    rw [if_neg hwa] at h
    split at h
    · rename_i hb
      obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, fun e => absurd hb e, arith_tail h⟩
      · ok_inj h; exact h.1.elim
    split at h
    · ok_inj h; exact h.1.elim
    · rename_i hwb
      obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, fun _ => hwb, arith_tail h⟩
      · ok_inj h; exact h.1.elim
  cases n with
  | Op op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, -, hres⟩ := common op a b wa wb ar2 work2 h
      exfalso
      have hbig : 300 ≤ op.val := by
        rcases hres with ⟨e | e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp only [c_add_hi, c_sub_hi, c_mul_hi] <;> omega
      have h14 : op.val ≠ 14 := by omega
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨-, -, hden⟩ := vs.sem _ _ _ hv
      have p1 := (hfr _ _ _ _ _ _ _ _ _ hwa).1
      have g12 := second_grows (second_opnd hwb)
      have p3 : ar2.nodes.val <+: ar'.nodes.val := by
        rcases hres with ⟨-, hs⟩ | ⟨-, hs⟩
        · exact (Wexpand.no_ovf_grows hs).1
        · exact (Wexpand.no_ovf_mul_grows hs).1
      have hget' := prefix_get (p1.trans (g12.1.trans p3)) hget
      have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)).resolve_right
        fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget'] at e; cases e)
      obtain ⟨va, -, hcase⟩ := denote_op_some (absArena_op hget' h14) hd
      rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩ <;> rw [evalOpX_big _ hbig (by
        rcases hres with ⟨e | e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp only [c_add_hi, c_sub_hi, c_mul_hi] <;> omega)] at he <;> cases he
    · try simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | Fails op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hop1; ok_inj hop1; subst hop1
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hvk, hwa0, hwb0, hres⟩ := common _ a b wa wb ar2 work2 h
      have p1 := hfr _ _ _ _ _ _ _ _ _ hwa
      have hb2 := second_opnd hwb
      have g12 := second_grows hb2
      have g3 : Wexpand.Grows ar2 ar' := by
        rcases hres with ⟨-, hs⟩ | ⟨-, hs⟩
        · exact Wexpand.no_ovf_grows hs
        · exact Wexpand.no_ovf_mul_grows hs
      have hget' := prefix_get (p1.1.trans (g12.1.trans g3.1)) hget
      have hT := absArena_fails hget'
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ht, hfl, -⟩ := vs.sem _ _ _ hv
      obtain ⟨bb, rfl, hdf⟩ := hfl ⟨op, a, b, hget'⟩
      obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inr hT)
      have hlt := opSig_lt hsig
      have h34 : (op.val = 3 ∧ certcheck_word.no_ovf ar2 pre wa wb false = ok (true, ar')) ∨
          (op.val = 4 ∧ certcheck_word.no_ovf ar2 pre wa wb true = ok (true, ar')) ∨
          (op.val = 12 ∧ certcheck_word.no_ovf_mul ar2 pre wa wb = ok (true, ar')) := by
        rcases hres with ⟨e | e, hs⟩ | ⟨e, hs⟩
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_add_hi] at this
          have hf' : decide (op ||| 32768#u16 = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16) = false := by
            rw [e]; apply decide_eq_false
            intro e2; have := congrArg UScalar.val e2; rw [c_add_hi, c_sub_hi] at this; omega
          rw [hf'] at hs; exact .inl ⟨by omega, hs⟩
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_sub_hi] at this
          have ht' : decide (op ||| 32768#u16 = ssa_sym.ssa.OP_SUB_I64 ||| 32768#u16) = true := by
            rw [e]; exact decide_eq_true rfl
          rw [ht'] at hs; exact .inr (.inl ⟨by omega, hs⟩)
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_mul_hi] at this
          exact .inr (.inr ⟨by omega, hs⟩)
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .I64, some .I64], .I64) := by
        rcases h34 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, fb⟩ := hm
      obtain ⟨va, hva, hcase⟩ := denoteFails_some hT hdf
      rcases hcase with ⟨-, hfo⟩ | ⟨hbn, vb, hvb, hfo⟩
      · exfalso
        rw [failsOpX_arith_none (by
          rcases h34 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact .inl e
          · exact .inr (.inl e)
          · exact .inr (.inr e)) va] at hfo
        cases hfo
      have hbne : b ≠ ssa_sym.sym.NONE := by
        intro e; apply hbn; rw [e, BeamcProofs.SsaSym.Ext.none_val]
      obtain ⟨-, w3, hwbx⟩ := hb2.resolve_left (fun hh => hbne hh.1)
      have hwbn := hwb0 (fun e => hbne (UScalar.eq_of_val_eq e))
      have la := lane_of vs fa hva
      have lb := lane_of vs (fb.resolve_left hbn) hvb
      have o2 := no_ovf_back g3.2 hov
      have o1 := no_ovf_back g12.2 o2
      have WX := hwx f V E ρ ar' now (alloc.vec.Vec.deref alv) ep hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      have novf := hnovf (hsQ alv halv)
      have hlv : BeamcProofs.RouteB.Cut.Word.LiveSub E ar' wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E ar' wb := by
        rcases h34 with ⟨-, hs⟩ | ⟨-, hs⟩ | ⟨-, hs⟩
        · exact (novf.1 _ _ _ _ _ hs (Wexpand.Grows.refl _) hpre).2 hpl
        · exact (novf.1 _ _ _ _ _ hs (Wexpand.Grows.refl _) hpre).2 hpl
        · exact (novf.2 _ _ _ _ hs (Wexpand.Grows.refl _) hpre).2 hpl
      have lv := vlkLive E ar' ar2 a b wa wb cond.val hvk g3.1 hawf
        (vkid_fails hget (p1.1.trans g12.1)).1 (vkid_fails hget (p1.1.trans g12.1)).2 hlv.1
        (fun _ => hlv.2)
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g3.1) o1 lv.1 va hva
      have rb := WX ar1 b work1 wb ar2 w3 hwbx hwbn g3.1 o2 lv.2 vb hvb
      rw [la] at ra; rw [lb] at rb
      simp only [LaneRepr] at ra rb
      subst ra; subst rb
      have bbf : bb = false := by
        rcases h34 with ⟨e, hs⟩ | ⟨e, hs⟩ | ⟨e, hs⟩
        · have hno := (novf.1 _ _ _ _ _ hs (Wexpand.Grows.refl _) hpre).1
          rw [e] at hfo
          exact failsOpX_checked (.inl ⟨rfl, rfl⟩) _ _ hfo
            (by simpa only [i64_toBitVec, Bool.false_eq_true, ite_false] using hno)
        · have hno := (novf.1 _ _ _ _ _ hs (Wexpand.Grows.refl _) hpre).1
          rw [e] at hfo
          exact failsOpX_checked (.inr ⟨rfl, rfl⟩) _ _ hfo
            (by simpa only [i64_toBitVec, ite_true] using hno)
        · have hno := (novf.2 _ _ _ _ hs (Wexpand.Grows.refl _) hpre).1
          rw [e] at hfo
          exact failsOpX_checked_mul _ _ hfo (by simpa only [i64_toBitVec] using hno)
      subst bbf
      simp only [BeamcProofs.SsaSym.valLane] at ht
      subst ht
      exact hv
    · try simp at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | _ => simp at h

/-! ## `W_TERM_ORDER` -/

theorem codes20 :
    ((20#u16 = 1#u16) = False) ∧ ((20#u16 = 6#u16) = False) ∧ ((20#u16 = 11#u16) = False) ∧
    ((20#u16 = 18#u16) = False) ∧ ((20#u16 = 23#u16) = False) ∧ ((20#u16 = 26#u16) = False) ∧
    ((20#u16 = 27#u16) = False) ∧ ((20#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem cmp4 : (ssa_sym.ssa.OP_CMP + 4#u16 : Result Std.U16) = ok 204#u16 := by
  unfold ssa_sym.ssa.OP_CMP; rfl

theorem cmp5 : (ssa_sym.ssa.OP_CMP + 5#u16 : Result Std.U16) = ok 205#u16 := by
  unfold ssa_sym.ssa.OP_CMP; rfl

/-- What an accepted `term_order_rule` checked: `op` is the term `<` (`OP_CMP + 4`) or `>=`
(`OP_CMP + 5`), both words are smalls, and the literal states their word `Lt` with the polarity
`holds` (`<`) or `!holds` (`>=`). -/
theorem term_order_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits}
    {op : Std.U16} {wa wb lit : Std.U32} {pol holds : Bool}
    (h : certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds = ok (true, ar')) :
    wb ≠ ssa_sym.sym.NONE ∧ ∃ (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (h' : Bool),
      ((op.val = 204 ∧ h' = holds) ∨ (op.val = 205 ∧ h' = !holds)) ∧
      certcheck_word.is_small ar pre wa = ok (true, ar1) ∧
      certcheck_word.is_small ar1 pre wb = ok (true, ar2) ∧
      certcheck_mach.path_check.lit_says ar2 lit pol 2#u8 wa wb h' = ok (true, ar') := by
  unfold certcheck_mach.path_check.term_order_rule at h
  rw [cmp4, bind_ok, cmp5, bind_ok] at h
  have body : ∀ (hb : Bool), ((op.val = 204 ∧ hb = holds) ∨ (op.val = 205 ∧ hb = !holds)) →
      (if wb != ssa_sym.sym.NONE then do
        let (b, ar1) ← certcheck_word.is_small ar pre wa
        if b then do
          let (b1, ar2) ← certcheck_word.is_small ar1 pre wb
          if b1 then do
            let i2 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Lt
            certcheck_mach.path_check.lit_says ar2 lit pol i2 wa wb hb
          else ok (false, ar2)
        else ok (false, ar1)
      else ok (false, ar) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)) = ok (true, ar') →
      wb ≠ ssa_sym.sym.NONE ∧ ∃ (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (h' : Bool),
        ((op.val = 204 ∧ h' = holds) ∨ (op.val = 205 ∧ h' = !holds)) ∧
        certcheck_word.is_small ar pre wa = ok (true, ar1) ∧
        certcheck_word.is_small ar1 pre wb = ok (true, ar2) ∧
        certcheck_mach.path_check.lit_says ar2 lit pol 2#u8 wa wb h' = ok (true, ar') := by
    intro hb hcase h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i hwb
    obtain ⟨⟨b, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i hb1
    obtain ⟨⟨b1, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i hb2
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : i2 = 2#u8 := by simp only [ssa_sym.sym.cond_code] at hi2; ok_inj hi2; exact hi2.symm
    subst e2
    refine ⟨by simpa using hwb, ar1, ar2, hb, hcase, ?_, ?_, h⟩
    · rw [h1, hb1]
    · rw [h2, hb2]
  split at h
  · rename_i e
    exact body holds (.inl ⟨by rw [e]; rfl, rfl⟩) h
  · rename_i e
    split at h
    · rename_i e5
      exact body _ (.inr ⟨by rw [e5]; rfl, by cases holds <;> rfl⟩) h
    · ok_inj h; exact h.1.elim

theorem compareTerm_int (names : List String) (x y : Int) :
    FullVal.compareTerm names (.int x) (.int y) = some (compare x y) := rfl

theorem evalOpX_term_order (names : List String) (x y : Int) :
    BeamcProofs.SsaSym.evalOpX names 204 (.int x) (some (.int y)) = some (.bool (decide (x < y))) ∧
    BeamcProofs.SsaSym.evalOpX names 205 (.int x) (some (.int y)) = some (.bool (!decide (x < y))) := by
  have hlt : (compare x y == Ordering.lt) = decide (x < y) := by
    by_cases h : x < y
    · simp [h, compare_lt_iff_lt]
    · simp [h, compare_lt_iff_lt]
  have hge : (compare x y != Ordering.lt) = !decide (x < y) := by
    by_cases h : x < y
    · simp [h, compare_lt_iff_lt]
    · simp [h, compare_lt_iff_lt]
  constructor
  · unfold BeamcProofs.SsaSym.evalOpX
    rw [show BeamcProofs.SsaSym.opRow 204 (.int x) (some (.int y)) = none from rfl]
    unfold BeamcProofs.SsaSym.extEval
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [show (204 : Nat) - 200 = 4 from rfl, BeamcProofs.SsaSym.cmpOfCode,
      FullSsa.ExtCmp.result, Comparison.test, compareTerm_int]
    simp [hlt]
  · unfold BeamcProofs.SsaSym.evalOpX
    rw [show BeamcProofs.SsaSym.opRow 205 (.int x) (some (.int y)) = none from rfl]
    unfold BeamcProofs.SsaSym.extEval
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [show (205 : Nat) - 200 = 5 from rfl, BeamcProofs.SsaSym.cmpOfCode,
      FullSsa.ExtCmp.result, Comparison.test, compareTerm_int]
    simp [hge]

set_option maxHeartbeats 2000000 in
/-- **`W_TERM_ORDER`**: the term `<` / `>=` of two smalls is the signed word `Lt` the literal
states (`rule_term_order`). -/
theorem rule_sound_W_TERM_ORDER {Side : SideT} (hwx : WexpandSoundThm Side) :
    RuleSound Side certcheck_word.W_TERM_ORDER := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hsP hsQ
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n18, n23, n26, n27, n28⟩ := codes20
  rw [c20] at h
  unfold certcheck_mach.path_check.word_rule at h
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n1, n6, n11, n18, n23, n26, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((20#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((20#u16 : Std.U16) = 30#u16) = False),
    (eq_false (by decide) : ((20#u16 : Std.U16) = 31#u16) = False),
    if_false, ite_false, ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  have common : ∀ (op' : Std.U16) (a b : Std.U32) (wa wb : Std.U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (work2 : Std.U64),
      (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else if (b != ssa_sym.sym.NONE) = true then
         (if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
          else do
            let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
            if k = true then do
              let (b1, ar3) ← certcheck_mach.path_check.term_order_rule ar2 pre op' wa wb lit pol holds
              ok (b1, ar3, work2)
            else ok (false, ar2, work2))
       else do
         let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
         if k = true then do
           let (b1, ar3) ← certcheck_mach.path_check.term_order_rule ar2 pre op' wa wb lit pol holds
           ok (b1, ar3, work2)
         else ok (false, ar2, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      certcheck_word.value_leaves_kept ar2 a b wa wb = ok true ∧
      wa ≠ ssa_sym.sym.NONE ∧
        certcheck_mach.path_check.term_order_rule ar2 pre op' wa wb lit pol holds = ok (true, ar') := by
    intro op' a b wa wb ar2 work2 h
    have fin : (do
          let (b1, ar3) ← certcheck_mach.path_check.term_order_rule ar2 pre op' wa wb lit pol holds
          ok (b1, ar3, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
        certcheck_mach.path_check.term_order_rule ar2 pre op' wa wb lit pol holds = ok (true, ar') := by
      intro h
      obtain ⟨⟨b1, ar3⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok (b1, ar3, work2) = ok (true, ar', work') at h
      ok_inj h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hs
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hwa
    split at h
    · split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i hkt; subst hkt; exact ⟨hk, hwa, fin h⟩
        · ok_inj h; exact h.1.elim
    · obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, fin h⟩
      · ok_inj h; exact h.1.elim
  cases n with
  | Op op a b =>
    simp only at h
    obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hvk, hwa0, hto⟩ := common op a b wa wb ar2 work2 h
    obtain ⟨hwbn, ar3, ar4, h', hcase, hs1, hs2, hls⟩ := term_order_spec hto
    have hb2 := second_opnd hwb
    have hbne : b ≠ ssa_sym.sym.NONE := by
      intro e
      rcases hb2 with ⟨-, -, e2⟩ | ⟨e2, -⟩
      · exact hwbn e2
      · exact e2 e
    obtain ⟨-, w3, hwbx⟩ := hb2.resolve_left (fun hh => hbne hh.1)
    have p1 := hfr _ _ _ _ _ _ _ _ _ hwa
    have g12 := second_grows hb2
    have g3 := Wexpand.is_small_grows hs1
    have g4 := Wexpand.is_small_grows hs2
    have p5 := (lit_says_spec hls hov).1
    have s5 : ar4.overflow = true → ar'.overflow = true := lit_says_sticky hls
    have hget' := prefix_get (p1.1.trans (g12.1.trans (g3.1.trans (g4.1.trans p5)))) hget
    have hopv : op.val = 204 ∨ op.val = 205 := by
      rcases hcase with ⟨e, -⟩ | ⟨e, -⟩
      · exact .inl e
      · exact .inr e
    have h14 : op.val ≠ 14 := by omega
    have hT := absArena_op hget' h14
    obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
    have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)).resolve_right
      fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget'] at e; cases e)
    obtain ⟨va, hva, hcase2⟩ := denote_op_some hT hd
    rcases hcase2 with ⟨hbn, -⟩ | ⟨hbn, vb, hvb, he⟩
    · exfalso
      exact hbne (UScalar.eq_of_val_eq (by rw [hbn, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
    have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
      rcases hopv with e | e <;> rw [e] <;> rfl
    rw [hsig'] at hsig
    simp only [Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    obtain ⟨fa, fb⟩ := hm
    have la := lane_of vs fa hva
    have lb := lane_of vs (fb.resolve_left hbn) hvb
    have o4 := no_ovf_back s5 hov
    have o3 := no_ovf_back g4.2 o4
    have o2 := no_ovf_back g3.2 o3
    have o1 := no_ovf_back g12.2 o2
    have WX := hwx f V E ρ ar' now (alloc.vec.Vec.deref alv) ep hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
    obtain ⟨-, c', hlitn, -⟩ := lit_says_spec hls hov
    have hlitw : (wArena ar')[lit.val]? = some (.SetCC c' wa wb) := by
      rw [wArena_get, hlitn]; rfl
    have lva : LiveSub E ar' wa :=
      LiveSub.kid hll hlitw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
    have lvb : LiveSub E ar' wb :=
      LiveSub.kid hll hlitw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
    have lv := vlkLive E ar' ar2 a b wa wb cond.val hvk (g3.1.trans (g4.1.trans p5)) hawf
      (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 lva (fun _ => lvb)
    have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans (g3.1.trans (g4.1.trans p5))) o1 lv.1 va hva
    have rb := WX ar1 b work1 wb ar2 w3 hwbx hwbn (g3.1.trans (g4.1.trans p5)) o2 lv.2 vb hvb
    rw [la] at ra; rw [lb] at rb
    simp only [LaneRepr] at ra rb
    have ta := ((Wexpand.is_small_sound hp hov hs1).2 rfl
      ⟨g4.1.trans p5, fun e => s5 (g4.2 e)⟩ hwa0 hpre).1
    have tb := ((Wexpand.is_small_sound hp hov hs2).2 rfl ⟨p5, s5⟩ hwbn hpre).1
    obtain ⟨x, rfl, fx⟩ := Wexpand.fullRepr_tag15 ra (Wexpand.tag15_toNat ta)
    obtain ⟨y, rfl, fy⟩ := Wexpand.fullRepr_tag15 rb (Wexpand.tag15_toNat tb)
    have wa_eq := Wexpand.fullRepr_int_small ra fx
    have wb_eq := Wexpand.fullRepr_int_small rb fy
    have clt : condOfCode (2#u8).val = some .Lt := rfl
    have hcmp := lit_says_true hls hov (List.prefix_refl _) hp (by decide) clt hlit
    simp only [cmpCond, Option.some.injEq] at hcmp
    rw [wa_eq, wb_eq, BeamcProofs.Sim.ReprRules.rule_term_order fx fy] at hcmp
    have hvv : v = .bool holds := by
      rcases hcase with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [e, (evalOpX_term_order _ x y).1] at he
        simp only [Option.some.injEq] at he
        rw [← he, hcmp]
      · rw [e, (evalOpX_term_order _ x y).2] at he
        simp only [Option.some.injEq] at he
        rw [← he, hcmp, Bool.not_not]
    subst hvv
    simp only [BeamcProofs.SsaSym.valLane] at ht
    subst ht
    exact hv
  | Fails op a b =>
    simp only at h
    obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨-, -, hto⟩ := common (op ||| 32768#u16) a b wa wb ar2 work2 h
    obtain ⟨_, _, _, _, hcase, _⟩ := term_order_spec hto
    exfalso
    rcases hcase with ⟨e, -⟩ | ⟨e, -⟩
    · exact or_hi_ne (k := 204#u16) (by decide) (UScalar.eq_of_val_eq e)
    · exact or_hi_ne (k := 205#u16) (by decide) (UScalar.eq_of_val_eq e)
  | _ => simp at h

/-! ## `W_TERM_ADD` -/

theorem codes1 :
    ((1#u16 = 6#u16) = False) ∧ ((1#u16 = 11#u16) = False) ∧ ((1#u16 = 18#u16) = False) ∧
    ((1#u16 = 20#u16) = False) ∧ ((1#u16 = 23#u16) = False) ∧ ((1#u16 = 26#u16) = False) ∧
    ((1#u16 = 27#u16) = False) ∧ ((1#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem intFits_of_fixnum {n : Int} (h : IsFixnum n) : intFits n = true := by
  rw [intFits_iff]
  unfold IsFixnum fixMin fixMax at h
  have h1 : n.natAbs < 2 ^ 64 := by omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by unfold bigArityMax; omega))

set_option maxHeartbeats 800000 in
theorem failsOpX_term {names : List String} {o : Nat} {neg : Bool}
    (ho : (o = 1 ∧ neg = false) ∨ (o = 2 ∧ neg = true)) {x y : Int} {r : Bool}
    (h : BeamcProofs.SsaSym.failsOpX names o (.int x) (some (.int y)) = some r)
    (hf : IsFixnum (if neg then x - y else x + y)) : r = false := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
    simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
    simp only [Bool.false_eq_true, ite_false] at hf
    rw [intFits_of_fixnum hf] at h
    simp at h; first | exact h | exact h.symm
  · rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
    simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
    simp only [ite_true] at hf
    rw [intFits_of_fixnum hf] at h
    simp at h; first | exact h | exact h.symm

set_option maxHeartbeats 800000 in
theorem failsOpX_term_mul {names : List String} {x y : Int} {r : Bool}
    (h : BeamcProofs.SsaSym.failsOpX names 13 (.int x) (some (.int y)) = some r)
    (hf : IsFixnum (x * y)) : r = false := by
  rw [BeamcProofs.SsaSym.failsOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
  simp only [BeamcProofs.SsaSym.failsOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
    BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
  rw [intFits_of_fixnum hf] at h
  simp at h; first | exact h | exact h.symm

theorem c_addt_hi : (ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16).val = 32769 := by
  unfold ssa_sym.ssa.OP_ADD_TERM; rfl

theorem c_subt_hi : (ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16).val = 32770 := by
  unfold ssa_sym.ssa.OP_SUB_TERM; rfl

theorem c_mult_hi : (ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16).val = 32781 := by
  unfold ssa_sym.ssa.OP_MUL_TERM; rfl

/-- What the `W_TERM_ADD` (`!holds`) body checked. -/
theorem term_add_tail {op' : Std.U16} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {wa wb : Std.U32} {work2 work' : Std.U64}
    (h : (do
      let i ← lift (ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16)
      let i1 ← lift (ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16)
      let i2 ← lift (ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16)
      if op' = i then
        do
          let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
          if b2 then
            do
              let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
              if b3 then
                do
                  let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                  let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                  if op' = i2 then
                    do
                      let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                      let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                      ok (b4, ar8, work2)
                  else
                    do
                      let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                      ok (b4, ar7, work2)
              else ok (false, ar4, work2)
          else ok (false, ar3, work2)
      else if op' = i1 then
        do
          let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
          if b2 then
            do
              let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
              if b3 then
                do
                  let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                  let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                  if op' = i2 then
                    do
                      let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                      let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                      ok (b4, ar8, work2)
                  else
                    do
                      let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                      ok (b4, ar7, work2)
              else ok (false, ar4, work2)
          else ok (false, ar3, work2)
      else if op' = i2 then
        do
          let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
          if b2 then
            do
              let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
              if b3 then
                do
                  let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                  let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                  if op' = i2 then
                    do
                      let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                      let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                      ok (b4, ar8, work2)
                  else
                    do
                      let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                      ok (b4, ar7, work2)
              else ok (false, ar4, work2)
          else ok (false, ar3, work2)
      else ok (false, ar2, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
      = ok (true, ar', work')) :
    (op' = ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16 ∨ op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16 ∨
      op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16) ∧
      ∃ ar3 ar4 fif ar5 b15 ar6,
        certcheck_word.is_small ar2 pre wa = ok (true, ar3) ∧
        certcheck_word.is_small ar3 pre wb = ok (true, ar4) ∧
        ssa_sym.sym.Arena.imm ar4 15#u64 = ok (fif, ar5) ∧
        ssa_sym.sym.Arena.add ar5 wb fif true = ok (b15, ar6) ∧
        ((op' ≠ ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
          certcheck_word.no_ovf ar6 pre wa b15 (decide (op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16))
            = ok (true, ar')) ∨
        (op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
          ∃ a4 ar7, ssa_sym.sym.Arena.shift ar6 .Sar wa 4#u8 = ok (a4, ar7) ∧
            certcheck_word.no_ovf_mul ar7 pre a4 b15 = ok (true, ar'))) := by
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi; ok_inj hi; subst hi
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi1; ok_inj hi1; subst hi1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi2; ok_inj hi2; subst hi2
  have body : ∀ (op' : Std.U16),
      (do
          let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
          if b2 then
            do
              let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
              if b3 then
                do
                  let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                  let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                  if op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 then
                    do
                      let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                      let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                      ok (b4, ar8, work2)
                  else
                    do
                      let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15
                        (decide (op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16))
                      ok (b4, ar7, work2)
              else ok (false, ar4, work2)
          else ok (false, ar3, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      ∃ ar3 ar4 fif ar5 b15 ar6,
        certcheck_word.is_small ar2 pre wa = ok (true, ar3) ∧
        certcheck_word.is_small ar3 pre wb = ok (true, ar4) ∧
        ssa_sym.sym.Arena.imm ar4 15#u64 = ok (fif, ar5) ∧
        ssa_sym.sym.Arena.add ar5 wb fif true = ok (b15, ar6) ∧
        ((op' ≠ ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
          certcheck_word.no_ovf ar6 pre wa b15 (decide (op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16))
            = ok (true, ar')) ∨
        (op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
          ∃ a4 ar7, ssa_sym.sym.Arena.shift ar6 .Sar wa 4#u8 = ok (a4, ar7) ∧
            certcheck_word.no_ovf_mul ar7 pre a4 b15 = ok (true, ar'))) := by
    intro op' h
    obtain ⟨⟨b1, ar3⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i e1; subst e1
    obtain ⟨⟨b2, ar4⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i e2; subst e2
    obtain ⟨⟨fif, ar5⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b15, ar6⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨⟨a4, ar7⟩, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b4, ar8⟩, h5, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok (b4, ar8, work2) = ok (true, ar', work') at h
      ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨ar3, ar4, fif, ar5, b15, ar6, h1, h2, h3, h4, .inr ⟨‹_›, a4, ar7, hs4, h5⟩⟩
    · obtain ⟨⟨b4, ar7⟩, h5, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok (b4, ar7, work2) = ok (true, ar', work') at h
      ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨ar3, ar4, fif, ar5, b15, ar6, h1, h2, h3, h4, .inl ⟨‹_›, h5⟩⟩
  split at h
  · exact ⟨.inl ‹_›, body op' h⟩
  split at h
  · exact ⟨.inr (.inl ‹_›), body op' h⟩
  split at h
  · rename_i hm
    refine ⟨.inr (.inr hm), ?_⟩
    obtain ⟨⟨b1, ar3⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i e1; subst e1
    obtain ⟨⟨b2, ar4⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if _ then _ else _) = _ at h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i e2; subst e2
    obtain ⟨⟨fif, ar5⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b15, ar6⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a4, ar7⟩, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b4, ar8⟩, h5, h⟩ := (bind_eq_ok _ _ _).mp h
    change ok (b4, ar8, work2) = ok (true, ar', work') at h
    ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨ar3, ar4, fif, ar5, b15, ar6, h1, h2, h3, h4, .inr ⟨hm, a4, ar7, hs4, h5⟩⟩
  · ok_inj h; exact h.1.elim

set_option maxHeartbeats 3000000 in
/-- **`W_TERM_ADD`** (`!holds` only): `Fails(ADD_TERM / SUB_TERM, a, b)` is false when both words
are smalls and the flag literal says the word add / sub of `a` and `b - 15` does not overflow
(`small_add_noOvf`): the sum is a fixnum, so it fits. Given `WexpandSoundThm` (`Wexpand.wexpandSoundThm`). -/
theorem rule_sound_W_TERM_ADD {Side : SideT} (hwx : WexpandSoundThm Side)
    (hnovf : ∀ {f V E ρ T lits al ep}, Side f V E ρ T lits al ep → @Wexpand.NoOvfSem T E ρ lits) :
    RuleSound Side certcheck_word.W_TERM_ADD := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hsP hsQ
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n6, n11, n18, n20, n23, n26, n27, n28⟩ := codes1
  rw [c1] at h
  unfold certcheck_mach.path_check.word_rule at h
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n6, n11, n18, n20, n23, n26, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((1#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((1#u16 : Std.U16) = 30#u16) = False),
    (eq_false (by decide) : ((1#u16 : Std.U16) = 31#u16) = False),
    if_false, ite_false, ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  have common : ∀ (op' : Std.U16) (a b : Std.U32) (wa wb : Std.U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (work2 : Std.U64),
      (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then do
            let i ← lift (ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16)
            let i1 ← lift (ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16)
            let i2 ← lift (ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16)
            if op' = i then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else if op' = i1 then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else if op' = i2 then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else ok (false, ar2, work2)
          else ok (false, ar2, work2))
       else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
       else
         (do
          let k ← certcheck_word.value_leaves_kept ar2 a b wa wb
          if k = true then do
            let i ← lift (ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16)
            let i1 ← lift (ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16)
            let i2 ← lift (ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16)
            if op' = i then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else if op' = i1 then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else if op' = i2 then
              do
                let (b2, ar3) ← certcheck_word.is_small ar2 pre wa
                if b2 then
                  do
                    let (b3, ar4) ← certcheck_word.is_small ar3 pre wb
                    if b3 then
                      do
                        let (fif, ar5) ← ssa_sym.sym.Arena.imm ar4 15#u64
                        let (b15, ar6) ← ssa_sym.sym.Arena.add ar5 wb fif true
                        if op' = i2 then
                          do
                            let (a4, ar7) ← ssa_sym.sym.Arena.shift ar6 beamc_core.mach.ShiftOp.Sar wa 4#u8
                            let (b4, ar8) ← certcheck_word.no_ovf_mul ar7 pre a4 b15
                            ok (b4, ar8, work2)
                        else
                          do
                            let (b4, ar7) ← certcheck_word.no_ovf ar6 pre wa b15 (op' = i1)
                            ok (b4, ar7, work2)
                    else ok (false, ar4, work2)
                else ok (false, ar3, work2)
            else ok (false, ar2, work2)
          else ok (false, ar2, work2)) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work') →
      certcheck_word.value_leaves_kept ar2 a b wa wb = ok true ∧
      wa ≠ ssa_sym.sym.NONE ∧ (b.val ≠ (ssa_sym.sym.NONE : Std.U32).val → wb ≠ ssa_sym.sym.NONE) ∧
        (op' = ssa_sym.ssa.OP_ADD_TERM ||| 32768#u16 ∨ op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16 ∨
          op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16) ∧
        ∃ ar3 ar4 fif ar5 b15 ar6,
          certcheck_word.is_small ar2 pre wa = ok (true, ar3) ∧
          certcheck_word.is_small ar3 pre wb = ok (true, ar4) ∧
          ssa_sym.sym.Arena.imm ar4 15#u64 = ok (fif, ar5) ∧
          ssa_sym.sym.Arena.add ar5 wb fif true = ok (b15, ar6) ∧
          ((op' ≠ ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
            certcheck_word.no_ovf ar6 pre wa b15 (decide (op' = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16))
              = ok (true, ar')) ∨
          (op' = ssa_sym.ssa.OP_MUL_TERM ||| 32768#u16 ∧
            ∃ a4 ar7, ssa_sym.sym.Arena.shift ar6 .Sar wa 4#u8 = ok (a4, ar7) ∧
              certcheck_word.no_ovf_mul ar7 pre a4 b15 = ok (true, ar'))) := by
    intro op' a b wa wb ar2 work2 h
    by_cases hwa : wa = ssa_sym.sym.NONE
    · rw [if_pos hwa] at h; ok_inj h; exact h.1.elim
    rw [if_neg hwa] at h
    split at h
    · rename_i hb
      obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, fun e => absurd hb e, term_add_tail h⟩
      · ok_inj h; exact h.1.elim
    split at h
    · ok_inj h; exact h.1.elim
    · rename_i hwb
      obtain ⟨_k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hkt; subst hkt; exact ⟨hk, hwa, fun _ => hwb, term_add_tail h⟩
      · ok_inj h; exact h.1.elim
  cases n with
  | Op op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, -, hop, ar3, ar4, fif, ar5, b15, ar6, hs1, hs2, hf, h15, hno⟩ :=
        common op a b wa wb ar2 work2 h
      exfalso
      have hbig : 300 ≤ op.val := by
        rcases hop with e | e | e <;> rw [e] <;> simp only [c_addt_hi, c_subt_hi, c_mult_hi] <;> omega
      have h14 : op.val ≠ 14 := by omega
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨-, -, hden⟩ := vs.sem _ _ _ hv
      have p1 := (hfr _ _ _ _ _ _ _ _ _ hwa).1
      have g12 := second_grows (second_opnd hwb)
      have g7 : Wexpand.Grows ar6 ar' := by
        rcases hno with ⟨-, hn⟩ | ⟨-, a4, ar7, hs4, hn⟩
        · exact Wexpand.no_ovf_grows hn
        · exact (Wexpand.shift_grows hs4).trans (Wexpand.no_ovf_mul_grows hn)
      have g := (Wexpand.is_small_grows hs1).trans ((Wexpand.is_small_grows hs2).trans
        ((Wexpand.imm_grows' hf).trans ((Wexpand.add_grows h15).trans g7)))
      have hget' := prefix_get (p1.trans (g12.1.trans g.1)) hget
      have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)).resolve_right
        fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget'] at e; cases e)
      obtain ⟨va, -, hcase⟩ := denote_op_some (absArena_op hget' h14) hd
      rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩ <;> rw [evalOpX_big _ hbig (by
        rcases hop with e | e | e <;> rw [e] <;> simp only [c_addt_hi, c_subt_hi, c_mult_hi] <;> omega)] at he <;> cases he
    · try simp at h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | Fails op a b =>
    simp only at h
    cases holds
    · simp at h
      obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hop1; ok_inj hop1; subst hop1
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hvk, hwa0, hwb0, hop, ar3, ar4, fif, ar5, b15, ar6, hs1, hs2, hf, h15, hno⟩ :=
        common (op ||| 32768#u16) a b wa wb ar2 work2 h
      have p1 := hfr _ _ _ _ _ _ _ _ _ hwa
      have hb2 := second_opnd hwb
      have g12 := second_grows hb2
      have g3 := Wexpand.is_small_grows hs1
      have g4 := Wexpand.is_small_grows hs2
      have g5 := Wexpand.imm_grows' hf
      have g6 := Wexpand.add_grows h15
      have g7 : Wexpand.Grows ar6 ar' := by
        rcases hno with ⟨-, hn⟩ | ⟨-, a4, ar7, hs4, hn⟩
        · exact Wexpand.no_ovf_grows hn
        · exact (Wexpand.shift_grows hs4).trans (Wexpand.no_ovf_mul_grows hn)
      have g37 : Wexpand.Grows ar3 ar' := g4.trans (g5.trans (g6.trans g7))
      have g27 : Wexpand.Grows ar2 ar' := g3.trans g37
      have hget' := prefix_get (p1.1.trans (g12.1.trans g27.1)) hget
      have hT := absArena_fails hget'
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ht, hfl, -⟩ := vs.sem _ _ _ hv
      obtain ⟨bb, rfl, hdf⟩ := hfl ⟨op, a, b, hget'⟩
      obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inr hT)
      have hlt := opSig_lt hsig
      have h12 : (op.val = 1 ∧ certcheck_word.no_ovf ar6 pre wa b15 false = ok (true, ar')) ∨
          (op.val = 2 ∧ certcheck_word.no_ovf ar6 pre wa b15 true = ok (true, ar')) ∨
          (op.val = 13 ∧ ∃ a4 ar7, ssa_sym.sym.Arena.shift ar6 .Sar wa 4#u8 = ok (a4, ar7) ∧
            certcheck_word.no_ovf_mul ar7 pre a4 b15 = ok (true, ar')) := by
        rcases hop with e | e | e
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_addt_hi] at this
          rcases hno with ⟨-, hn⟩ | ⟨em, -⟩
          · have hf' : decide (op ||| 32768#u16 = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16) = false := by
              rw [e]; apply decide_eq_false
              intro e2; have := congrArg UScalar.val e2; rw [c_addt_hi, c_subt_hi] at this; omega
            rw [hf'] at hn; exact .inl ⟨by omega, hn⟩
          · have := congrArg UScalar.val em; rw [e, c_addt_hi, c_mult_hi] at this; omega
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_subt_hi] at this
          rcases hno with ⟨-, hn⟩ | ⟨em, -⟩
          · have ht' : decide (op ||| 32768#u16 = ssa_sym.ssa.OP_SUB_TERM ||| 32768#u16) = true := by
              rw [e]; exact decide_eq_true rfl
            rw [ht'] at hn; exact .inr (.inl ⟨by omega, hn⟩)
          · have := congrArg UScalar.val em; rw [e, c_subt_hi, c_mult_hi] at this; omega
        · have := congrArg UScalar.val e
          rw [or_hi_val (by omega), c_mult_hi] at this
          rcases hno with ⟨enm, -⟩ | ⟨-, hm'⟩
          · exact absurd e enm
          · exact .inr (.inr ⟨by omega, hm'⟩)
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Term) := by
        rcases h12 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, fb⟩ := hm
      obtain ⟨va, hva, hcase⟩ := denoteFails_some hT hdf
      rcases hcase with ⟨-, hfo⟩ | ⟨hbn, vb, hvb, hfo⟩
      · exfalso
        have hn12 : op.val = 1 ∨ op.val = 2 ∨ op.val = 13 := by
          rcases h12 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact .inl e
          · exact .inr (.inl e)
          · exact .inr (.inr e)
        have : BeamcProofs.SsaSym.failsOpX V.names op.val va none = none := by
          rcases hn12 with e | e | e <;> rw [e] <;> cases va <;> rfl
        rw [this] at hfo; cases hfo
      have hbne : b ≠ ssa_sym.sym.NONE := by
        intro e; apply hbn; rw [e, BeamcProofs.SsaSym.Ext.none_val]
      obtain ⟨-, w3, hwbx⟩ := hb2.resolve_left (fun hh => hbne hh.1)
      have hwbn := hwb0 (fun e => hbne (UScalar.eq_of_val_eq e))
      have la := lane_of vs fa hva
      have lb := lane_of vs (fb.resolve_left hbn) hvb
      have o2 := no_ovf_back g27.2 hov
      have o1 := no_ovf_back g12.2 o2
      have WX := hwx f V E ρ ar' now (alloc.vec.Vec.deref alv) ep hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      have ta := (Wexpand.is_small_sound hp hov hs1).2 rfl g37 hwa0 hpre
      have tb := (Wexpand.is_small_sound hp hov hs2).2 rfl (g5.trans (g6.trans g7)) hwbn hpre
      have lv := vlkLive E ar' ar2 a b wa wb cond.val hvk g27.1 hawf
        (vkid_fails hget (p1.1.trans g12.1)).1 (vkid_fails hget (p1.1.trans g12.1)).2 (ta.2 hpl)
        (fun _ => tb.2 hpl)
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g27.1) o1 lv.1 va hva
      have rb := WX ar1 b work1 wb ar2 w3 hwbx hwbn g27.1 o2 lv.2 vb hvb
      rw [la] at ra; rw [lb] at rb
      simp only [LaneRepr] at ra rb
      obtain ⟨x, rfl, fx⟩ := Wexpand.fullRepr_tag15 ra (Wexpand.tag15_toNat ta.1)
      obtain ⟨y, rfl, fy⟩ := Wexpand.fullRepr_tag15 rb (Wexpand.tag15_toNat tb.1)
      have wa_eq := Wexpand.fullRepr_int_small ra fx
      have wb_eq := Wexpand.fullRepr_int_small rb fy
      have small := hawf.2
      have novf := hnovf (hsQ alv halv)
      have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small
      have hf15 := (Wexpand.imm_val hp hov hf).2 (g6.trans g7)
      have s15 := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) h15).2.2 ar' sv g7.1
        (no_ovf_back g7.2 hov)
      have e15 : ρ b15.val = BeamcProofs.Sim.ReprRules.smallWord y - 15#64 := by
        rw [s15, hf15, wb_eq]
        simp only [BeamcProofs.CertCheck.AddSound.sgn, ite_true]
        rw [BitVec.sub_eq_add_neg]; rfl
      have bbf : bb = false := by
        rcases h12 with ⟨e, hn⟩ | ⟨e, hn⟩ | ⟨e, a4, ar7, hs4, hn⟩
        · have hnov := (novf.1 _ _ _ _ _ hn (Wexpand.Grows.refl _) hpre).1
          rw [e15, wa_eq] at hnov
          simp only [Bool.false_eq_true, ite_false] at hnov
          rw [e] at hfo
          exact failsOpX_term (.inl ⟨rfl, rfl⟩) hfo
            (by simpa using (BeamcProofs.Sim.ReprRules.small_add_noOvf fx fy hnov).1)
        · have hnov := (novf.1 _ _ _ _ _ hn (Wexpand.Grows.refl _) hpre).1
          rw [e15, wa_eq] at hnov
          simp only [ite_true] at hnov
          rw [e] at hfo
          exact failsOpX_term (.inr ⟨rfl, rfl⟩) hfo
            (by simpa using (BeamcProofs.Sim.ReprRules.small_sub_noOvf fx fy hnov).1)
        · have hnov := (novf.2 _ _ _ _ hn (Wexpand.Grows.refl _) hpre).1
          have ea4 := (Wexpand.shift4_sound hp hov (.inl rfl) hs4).2 (Wexpand.no_ovf_mul_grows hn)
          rw [ea4, wa_eq, e15] at hnov
          rw [e] at hfo
          exact failsOpX_term_mul hfo
            (BeamcProofs.Sim.ReprRules.small_mul_noOvf fx fy hnov).1
      subst bbf
      simp only [BeamcProofs.SsaSym.valLane] at ht
      subst ht
      exact hv
    · try simp at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if wa = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else if (b : Std.U32).val = (ssa_sym.sym.NONE : Std.U32).val then
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))
        else if wb = ssa_sym.sym.NONE then ok (false, ar2, work2)
        else (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2)) :
          Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)) = ok (true, ar', work') at h
      split at h
      · ok_inj h; exact h.1.elim
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
      split at h
      · ok_inj h; exact h.1.elim
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; exact h.1.elim
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
