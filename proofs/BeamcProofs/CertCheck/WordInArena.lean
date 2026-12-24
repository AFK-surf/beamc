import BeamcProofs.CertCheck.AddReach
import BeamcProofs.RouteB.Checker.EndLoc
import BeamcProofs.RouteB.Checker.WexpandRows

/-!
# A word node lies in the arena it was made in (CUT-P-ENDS; LV)

`want_word` makes the node `end_loc` compares a location's node with. When the location is a register the state does
not hold, `reg_get` answers with a `Fresh` node one past the arena, so the comparison tells something only because the
wanted node is older: `want_word_in`. It holds with no premise on the arena: `Arena.flatten` reads (`get`) every term
it collects, so a rebuilt sum starts from nodes of the arena, and every other row interns its result.
Consumer: `EdgeEnd` (the words at an accepted path's end cut).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.WordInArena

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ArenaFacts
open BeamcProofs.CertCheck.AddReach

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-- `x` is a node of `ar`, unless `ar` overflowed. -/
def In (ar : Arena) (x : Std.U32) : Prop := ar.overflow = false → x.val < ar.nodes.val.length

theorem in_get {ar : Arena} {x : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) : x.val < ar.nodes.val.length :=
  (List.getElem?_eq_some_iff.mp (get_ok h)).1

theorem in_intern {ar ar' : Arena} {x : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.intern ar n = ok (x, ar')) : In ar' x :=
  fun no => (List.getElem?_eq_some_iff.mp ((intern_ok h).2.2 no)).1

theorem in_imm {ar ar' : Arena} {x : Std.U32} {c : Std.U64}
    (h : ssa_sym.sym.Arena.imm ar c = ok (x, ar')) : In ar' x := by
  unfold ssa_sym.sym.Arena.imm at h; exact in_intern h

theorem In.mono {ar ar' : Arena} {x : Std.U32} (h : In ar x) (p : ar.nodes.val <+: ar'.nodes.val)
    (o : ar.overflow = true → ar'.overflow = true) : In ar' x := fun no =>
  lt_of_lt_of_le (h (by cases e : ar.overflow; · rfl
                        · rw [o e] at no; cases no)) p.length_le

/-- Every collected term is an input term or a node of the arena. -/
def FlatIn (ar : Arena) (terms : alloc.vec.Vec (Std.U32 × Bool))
    (out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64) : Prop :=
  ∀ t ∈ out.2.1.val, t ∈ terms.val ∨ t.1.val < ar.nodes.val.length

unseal Result in
/-- **`flatten` reads every term it collects.** -/
theorem flatten_in (ar : Arena) : ∀ (id : Std.U32) (sign : Bool)
    (terms : alloc.vec.Vec (Std.U32 × Bool)) (k : Std.U64) out,
    ssa_sym.sym.Arena.flatten ar id sign terms k = ok out → FlatIn ar terms out := by
  refine ssa_sym.sym.Arena.flatten.fixpoint_induct ar
    (fun f => ∀ id sign terms k out, f id sign terms k = ok out → FlatIn ar terms out) ?_ ?_
  · apply Lean.Order.admissible_pi; intro id
    apply Lean.Order.admissible_pi; intro sign
    apply Lean.Order.admissible_pi; intro terms
    apply Lean.Order.admissible_pi; intro k
    apply Lean.Order.admissible_pi; intro out
    apply Lean.Order.admissible_apply (fun _ (g : Bool → alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g sign terms k = ok out → FlatIn ar terms out) id
    apply Lean.Order.admissible_apply (fun _ (g : alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g terms k = ok out → FlatIn ar terms out) sign
    apply Lean.Order.admissible_apply (fun _ (g : Std.U64 →
      Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g k = ok out → FlatIn ar terms out) terms
    apply Lean.Order.admissible_apply
      (fun _ (r : Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
        r = ok out → FlatIn ar terms out) k
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · intro f fHeld id sign terms k out run
    dsimp only at run
    split at run
    · have e := (Result.ok_injective run).symm
      intro t ht; rw [e] at ht; exact .inl ht
    · obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
      have hlt := in_get hn
      have two : ∀ {a b : Std.U32} {s1 s2 : Bool},
          (do
            let (b1, t1, k1) ← f a s1 terms k
            if b1 then f b s2 t1 k1 else ok (false, t1, k1)) = ok out → FlatIn ar terms out := by
        intro a b s1 s2 run
        obtain ⟨⟨b1, t1, k1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        have i1 := fHeld _ _ _ _ _ h1
        cases b1
        · have e := (Result.ok_injective run).symm
          intro t ht; rw [e] at ht; exact i1 t ht
        · have i2 := fHeld _ _ _ _ _ run
          intro t ht
          rcases i2 t ht with h | h
          · exact i1 t h
          · exact .inr h
      cases n
      case Imm c =>
        replace run : (if sign then (do
            let k1 ← lift (core.num.U64.wrapping_sub k c)
            ok (true, terms, k1)) else (do
            let k1 ← lift (core.num.U64.wrapping_add k c)
            ok (true, terms, k1))) = ok out := run
        split at run
        · obtain ⟨k1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          have e := (Result.ok_injective run).symm
          intro t ht; rw [e] at ht; exact .inl ht
        · obtain ⟨k1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          have e := (Result.ok_injective run).symm
          intro t ht; rw [e] at ht; exact .inl ht
      case Add a b => exact two run
      case Sub a b => exact two run
      all_goals
        obtain ⟨t1, ht1, run⟩ := (bind_eq_ok _ _ _).mp run
        have e := (Result.ok_injective run).symm
        intro t ht
        rw [e] at ht
        simp only at ht
        rw [BeamcProofs.Ssa.push_ok _ _ _ ht1] at ht
        rcases List.mem_append.mp ht with h | h
        · exact .inl h
        · simp at h; subst h; exact .inr hlt

/-- Being a node of the arena, as `AddReach`'s goodness. -/
theorem in_closed : Closed (fun _ => True) (fun T x => x.val < T.nodes.val.length) where
  add _ _ _ _ _ h _ _ := (List.getElem?_eq_some_iff.mp h).1
  sub _ _ _ _ _ h _ _ := (List.getElem?_eq_some_iff.mp h).1
  imm _ _ _ _ h := (List.getElem?_eq_some_iff.mp h).1

/-- **`Arena::add` answers with a node of its arena**, whatever its operands. -/
theorem in_add {ar ar' : Arena} {a b r : Std.U32} {neg : Bool}
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) : In ar' r := by
  unfold ssa_sym.sym.Arena.add at h
  obtain ⟨⟨b1, terms, k⟩, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨terms1, k1, ok1⟩, hfb, h⟩ := (bind_eq_ok _ _ _).mp h
  have fa : ∀ t ∈ terms.val, t.1.val < ar.nodes.val.length := fun t ht =>
    (flatten_in ar a false _ _ _ hfa t ht).resolve_left (by simp [alloc.vec.Vec.new])
  replace h : (if ok1 then (do
        let (i, self1, _) ← ssa_sym.sym.Arena.rebuild ar terms1 k1
        ok (i, self1))
      else (do
        let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub a b)
          else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add a b)
        ssa_sym.sym.Arena.intern ar n)) = ok (r, ar') := h
  split at h
  · obtain ⟨⟨i, self1, t'⟩, hreb, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    have hall : ∀ t ∈ terms1.val, t.1.val < ar.nodes.val.length := by
      intro t ht
      split at hfb
      · obtain ⟨⟨ok2, terms2, k2⟩, hf2, hfb⟩ := (bind_eq_ok _ _ _).mp hfb
        okc hfb
        rcases flatten_in ar b neg _ _ _ hf2 t ht with m | m
        · exact fa t m
        · exact m
      · okc hfb
        exact fa t ht
    obtain ⟨-, lt⟩ := rebuild_reach in_closed
      (fun t ht => .inr fun T _ p _ => lt_of_lt_of_le (hall t ht) p.length_le) hreb
    exact fun no => lt _ trivial (List.prefix_refl _) no
  · obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact in_intern h

/-- A shift by 4 bits (the small-integer tag) answers with an interned node. -/
theorem in_shift4 {ar ar' : Arena} {op : beamc_core.mach.ShiftOp} {a r : Std.U32}
    (h : ssa_sym.sym.Arena.shift ar op a 4#u8 = ok (r, ar')) : In ar' r := by
  unfold ssa_sym.sym.Arena.shift at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have i4 : i = 4#u8 := by
    have e : (4#u8 % 64#u8 : Result Std.U8) = ok 4#u8 := by first | rfl | (simp [HMod.hMod, UScalar.rem]; done)
    rw [e] at hi; exact (Result.ok_injective hi).symm
  have hn' : n = UScalar.cast .U32 i := (Result.ok_injective hn).symm
  have n0 : ¬ n = 0#u32 := by rw [hn', i4]; decide
  rw [if_neg n0] at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact in_intern h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact in_imm h

/-- `Or` answers with a node of its arena when its operands are. -/
theorem in_or {ar ar' : Arena} {a b r : Std.U32} (ha : In ar a) (hb : In ar b)
    (h : ssa_sym.sym.Arena.alu ar .Or a b = ok (r, ar')) : In ar' r := by
  have idem : ∀ x y : Std.U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
      (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (.Or x y)) = ok (r, ar') → In ar' r := by
    intro x y hxy h
    split at h
    · okc h
      rcases BeamcProofs.CertCheck.AddSound.order_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact hb
    · exact in_intern h
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ca
  · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
    exact idem x y hxy h
  · cases cb
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact idem x y hxy h
    · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact in_imm h

/-! ## `wexpand` -/

set_option maxHeartbeats 1600000 in
/-- **Every row of `wexpand` answers with a node of the arena.** -/
theorem row_in {ar ar' : Arena} {lits : certcheck_word.Lits} {alive : Slice Std.U32}
    {memo : Slice (Std.U32 × Std.U32)} {top r epoch : Std.U32}
    (h : certcheck_word.row ar lits alive memo top epoch = ok (r, ar')) (hr : r ≠ ssa_sym.sym.NONE) : In ar' r := by
  have none_ne : ∀ {a : Arena}, (ok (ssa_sym.sym.NONE, a) : Result (Std.U32 × Arena)) = ok (r, ar') → False := by
    intro a h
    have e := Result.ok_injective h
    exact hr (congrArg Prod.fst e).symm
  have leaf : ∀ {i : Std.U32}, certcheck_word.alive_leaf alive top = ok i → top.val < ar.nodes.val.length →
      ok (i, ar) = ok (r, ar') → In ar' r := by
    intro i hi lt h
    okc h
    rcases BeamcProofs.RouteB.Cut.Wexpand.alive_leaf_cases hi with rfl | e
    · exact fun _ => lt
    · exact absurd e hr
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hlt := in_get hn1
  cases n1 <;> try (dsimp only at h; exact (none_ne h).elim)
  case Val k =>
    dsimp only at h; obtain ⟨_, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    exact leaf hi hlt h
  case Fresh k =>
    dsimp only at h; obtain ⟨_, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    exact leaf hi hlt h
  case LitC k => dsimp only at h; exact in_intern h
  case NilC => dsimp only at h; exact in_imm h
  case F64C b => dsimp only at h; exact in_imm h
  case I64C c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact in_imm h
  case BoolC b =>
    dsimp only at h
    cases b <;> exact in_imm h
  case AtomC a =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact in_imm h
  case Int c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact in_imm h
      · exact (none_ne h).elim
    · exact (none_ne h).elim
  case Op o a0 b0 =>
    dsimp only at h
    obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases e1 : o = ssa_sym.ssa.OP_ADD_I64
    · rw [if_pos e1] at h
      exact in_add h
    rw [if_neg e1] at h
    by_cases e2 : o = ssa_sym.ssa.OP_ADD_I64_WRAP
    · rw [if_pos e2] at h
      exact in_add h
    rw [if_neg e2] at h
    by_cases e3 : o = ssa_sym.ssa.OP_SUB_I64
    · rw [if_pos e3] at h
      exact in_add h
    rw [if_neg e3] at h
    by_cases e4 : o = ssa_sym.ssa.OP_SUB_I64_WRAP
    · rw [if_pos e4] at h
      exact in_add h
    rw [if_neg e4] at h
    have termG : ∀ (P : Prop) [Decidable P],
        (do
          let (f, ar1) ← ssa_sym.sym.Arena.imm ar 15#u64
          let (b15, ar2) ← ssa_sym.sym.Arena.add ar1 b f true
          let (b1, ar3) ← certcheck_word.is_small ar2 lits a
          if b1 then
            let (b2, ar4) ← certcheck_word.is_small ar3 lits b
            if b2 then
              if P then
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 false
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 false
                else ok (ssa_sym.sym.NONE, ar5)
              else
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 true
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 true
                else ok (ssa_sym.sym.NONE, ar5)
            else ok (ssa_sym.sym.NONE, ar4)
          else ok (ssa_sym.sym.NONE, ar3) : Result (Std.U32 × Arena)) = ok (r, ar') → In ar' r := by
      intro P _ h
      obtain ⟨⟨f, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b15, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b1, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      split at h
      case isFalse => exact (none_ne h).elim
      obtain ⟨⟨b2, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      split at h
      case isFalse => exact (none_ne h).elim
      have fin : ∀ neg, (do
          let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 neg
          if b3 then ssa_sym.sym.Arena.add ar5 a b15 neg
          else ok (ssa_sym.sym.NONE, ar5) : Result (Std.U32 × Arena)) = ok (r, ar') → In ar' r := by
        intro neg h
        obtain ⟨⟨b3, ar5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        split at h
        · exact in_add h
        · exact (none_ne h).elim
      split at h
      · exact fin false h
      · exact fin true h
    by_cases e5 : o = ssa_sym.ssa.OP_ADD_TERM
    · rw [if_pos e5] at h
      exact termG _ h
    rw [if_neg e5] at h
    by_cases e6 : o = ssa_sym.ssa.OP_SUB_TERM
    · rw [if_pos e6] at h
      exact termG _ h
    rw [if_neg e6] at h
    by_cases e7 : o = ssa_sym.ssa.OP_EQ_I64
    · rw [if_pos e7] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact in_intern h
    rw [if_neg e7] at h
    by_cases e8 : o = ssa_sym.ssa.OP_LT_I64
    · rw [if_pos e8] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact in_intern h
    rw [if_neg e8] at h
    have loadG : ∀ (dd : Result Std.U64),
        (do
          let d ← dd
          let (dd, ar1) ← ssa_sym.sym.Arena.imm ar d
          let (addr, ar2) ← ssa_sym.sym.Arena.add ar1 a dd false
          ssa_sym.sym.Arena.intern ar2 (BeamcCore.Opt.ssa_sym.sym.Node.Load addr epoch)
          : Result (Std.U32 × Arena)) = ok (r, ar') → In ar' r := by
      intro dd h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨d, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨addr, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ssa_sym.sym.Arena.intern _ _ = _ at h
      exact in_intern h
    by_cases e9 : o = ssa_sym.ssa.OP_TUPLE_GET
    · rw [if_pos e9] at h
      obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases n2 <;> try (dsimp only at h; exact (none_ne h).elim)
      case Int i =>
        dsimp only at h
        split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨d, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨addr, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          change ssa_sym.sym.Arena.intern _ _ = _ at h
          exact in_intern h
        · exact (none_ne h).elim
    rw [if_neg e9] at h
    by_cases e10 : o = ssa_sym.ssa.OP_CONS_HEAD
    · rw [if_pos e10] at h
      exact loadG _ h
    rw [if_neg e10] at h
    by_cases e11 : o = ssa_sym.ssa.OP_CONS_TAIL
    · rw [if_pos e11] at h
      exact loadG _ h
    rw [if_neg e11] at h
    by_cases e12 : o = ssa_sym.ssa.OP_UNBOX_I64
    · rw [if_pos e12] at h
      obtain ⟨⟨b1, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      split at h
      · exact in_shift4 h
      · exact (none_ne h).elim
    rw [if_neg e12] at h
    by_cases e13 : o = ssa_sym.ssa.OP_BOX_I64
    · rw [if_pos e13] at h
      obtain ⟨⟨shl, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨back, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨oc, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fits, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g2 := BeamcProofs.RouteB.Cut.Wexpand.shift_grows h2
      have i2 : In ar2 shl := (in_shift4 h1).mono g2.1 g2.2
      split at h
      · obtain ⟨⟨f, ar3⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        change ssa_sym.sym.Arena.alu ar3 .Or shl f = ok (r, ar') at h
        have g := BeamcProofs.CertCheck.AddSound.imm_grows hf
        exact in_or (i2.mono g.1 g.2) (in_imm hf) h
      · obtain ⟨⟨b1, ar3⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        have g3 := BeamcProofs.RouteB.Cut.Wexpand.eq_lit_grows he
        split at h
        · obtain ⟨⟨f, ar4⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
          change ssa_sym.sym.Arena.alu ar4 .Or shl f = ok (r, ar') at h
          have g := BeamcProofs.CertCheck.AddSound.imm_grows hf
          exact in_or ((i2.mono g3.1 g3.2).mono g.1 g.2) (in_imm hf) h
        · exact (none_ne h).elim
    rw [if_neg e13] at h
    exact (none_ne h).elim

/-- **`wexpand` answers with a node of the arena.** -/
theorem wexpand_in {ar ar1 : Arena} {lits : certcheck_word.Lits} {alive : Slice Std.U32} {n r ep : Std.U32}
    {work work1 : Std.U64} (h : certcheck_word.wexpand ar lits alive n ep work = ok (r, ar1, work1))
    (hr : r ≠ ssa_sym.sym.NONE) : In ar1 r :=
  (BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of (lits := lits) (alive := alive) (epoch := ep)
    (Good := fun ar _ r => In ar r) (fun _ _ _ _ g i => i.mono g.1 g.2)
    (fun _ _ _ _ _ h => ⟨BeamcProofs.RouteB.Cut.Wexpand.row_grows h, fun hr _ _ => row_in h hr⟩) h).2 hr

/-! ## `vword` and `want_word` -/

/-- **`alloc_word` answers with a node of the arena**: the tagged address of the cell it found. -/
theorem alloc_word_in {ar a1 : Arena} {ps : certcheck_mach.path_check.P} {v d w : Std.U32}
    {work work1 : Std.U64} (run : certcheck_mach.path_check.alloc_word ar ps v d work = ok (w, a1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) : In a1 w := by
  have none_of : ∀ {b : Arena} {c : Std.U64}, ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, work1) → False :=
    fun h => ne (by have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.1.symm)
  unfold certcheck_mach.path_check.alloc_word at run
  by_cases h1 : d > 8#u32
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
  cases nd <;> try exact (none_of run).elim
  rename_i op l n1
  try dsimp only at run
  by_cases ht : op = ssa_sym.ssa.OP_MAKE_TUPLE
  · rw [if_pos ht] at run
    obtain ⟨nd2, -, run⟩ := (bind_eq_ok _ _ _).mp run
    cases nd2 <;> try exact (none_of run).elim
    rename_i k
    try dsimp only at run
    by_cases hk : k >= 0#i64
    swap
    · rw [if_neg hk] at run; exact (none_of run).elim
    rw [if_pos hk] at run
    obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
    by_cases hi1 : i < i1
    swap
    · rw [if_neg hi1] at run; exact (none_of run).elim
    rw [if_pos hi1] at run
    obtain ⟨arity, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨b, items⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if b then _ else _) = ok (w, a1, work1) := run
    cases b
    · rw [if_neg (by decide)] at run; exact (none_of run).elim
    rw [if_pos rfl] at run
    obtain ⟨i3, -, run⟩ := (bind_eq_ok _ _ _).mp run
    by_cases hne : (i3 != arity) = true
    · rw [if_pos hne] at run; exact (none_of run).elim
    rw [if_neg hne] at run
    by_cases hm : alloc.vec.Vec.len items > certcheck_mach.path_check.MAX_ALLOC_FIELDS
    · rw [if_pos hm] at run; exact (none_of run).elim
    rw [if_neg hm] at run
    obtain ⟨i5, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i6, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨i7, ar1⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨want, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨o, ar2, wk1⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    cases o
    · exact (none_of run).elim
    rename_i ws
    try dsimp only at run
    obtain ⟨i9, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨size, -, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨ar3, wk2, found⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : (if found = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
    by_cases hf : found = ssa_sym.sym.NONE
    · rw [if_pos hf] at run; exact (none_of run).elim
    rw [if_neg hf] at run
    obtain ⟨⟨t, ar4⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
    try dsimp only at run
    obtain ⟨⟨i10, ar5⟩, hadd, run⟩ := (bind_eq_ok _ _ _).mp run
    replace run : ok (i10, ar5, wk2) = ok (w, a1, work1) := run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact in_add hadd
  rw [if_neg ht] at run
  by_cases hc : op = ssa_sym.ssa.OP_MAKE_CONS
  swap
  · rw [if_neg hc] at run; exact (none_of run).elim
  rw [if_pos hc] at run
  obtain ⟨⟨a, ar1, wk1⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
  try dsimp only at run
  obtain ⟨⟨b, ar2, wk2⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if a = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  by_cases hna : a = ssa_sym.sym.NONE
  · rw [if_pos hna] at run; exact (none_of run).elim
  rw [if_neg hna] at run
  by_cases hnb : b = ssa_sym.sym.NONE
  · rw [if_pos hnb] at run; exact (none_of run).elim
  rw [if_neg hnb] at run
  obtain ⟨want, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨want1, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i1, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨size, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨ar3, wk3, found⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : (if found = ssa_sym.sym.NONE then _ else _) = ok (w, a1, work1) := run
  by_cases hf : found = ssa_sym.sym.NONE
  · rw [if_pos hf] at run; exact (none_of run).elim
  rw [if_neg hf] at run
  obtain ⟨⟨t, ar4⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
  try dsimp only at run
  obtain ⟨⟨i2, ar5⟩, hadd, run⟩ := (bind_eq_ok _ _ _).mp run
  replace run : ok (i2, ar5, wk3) = ok (w, a1, work1) := run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact in_add hadd

theorem vword_at_in {ar ar1 : Arena} {ps : certcheck_mach.path_check.P} {v w ep : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.vword_at ar ps v ep work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) : In ar1 w := by
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if (w0 != ssa_sym.sym.NONE) = true then ok (w0, arW, workW)
    else if ep = ps.epoch then certcheck_mach.path_check.alloc_word arW ps v 0#u32 workW
      else ok (ssa_sym.sym.NONE, arW, workW)) = ok (w, ar1, work1) := h
  split at h
  · cases Result.ok_injective h; exact wexpand_in hw ne
  · split at h
    · exact alloc_word_in h ne
    · exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm ne

/-- **The node an end contract's location is compared with lies in the arena it was made in.** -/
theorem want_word_in {ar ar1 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {m : BeamcCore.Opt.certfmt.LocMeaning} {ep w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.want_word ar f ps m ep work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) : In ar1 w := by
  cases m with
  | EntryWord reg =>
    obtain ⟨k, -, hi⟩ := BeamcProofs.RouteB.Checker.EndLoc.want_entry_run h
    exact in_intern hi
  | Val lane e =>
    unfold certcheck_mach.path_check.want_word at h
    dsimp only at h
    obtain ⟨⟨arV, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    replace h : (if v = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, arV, work)
      else if ep = ps.epoch then certcheck_mach.path_check.vword arV ps v work
        else do
          let alive ← certcheck_mach.path_check.alive_at ps ep
          certcheck_word.wexpand arV ps.lits (alloc.vec.Vec.deref alive) v ep work) = ok (w, ar1, work1) := h
    split at h
    · exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm ne
    split at h
    · exact vword_at_in h ne
    · obtain ⟨alive, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact wexpand_in h ne

end BeamcProofs.CertCheck.WordInArena
