import BeamcProofs.RouteB.Checker.FreshRow
import BeamcProofs.RouteB.Checker.EpochFacts
import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.CertCheck.Rebuild

/-!
# `Side` from what the run invariant carries (B3; used by DECIDE-SOUND (c))

`wexpandSideAt_of`: at any arena `T` with a path valuation, `WexpandSideAt … lits alive ep` holds for
every `alive` and every `lits` whose literals have `LitFlag`, from `EnvSide S V E`, `SrcFreshNone V`
and `LitsIn S T` (every `Literal n` node of `T` is a linked literal). Its four parts:

* LITC (`rowSem_litC`): the interned `Literal n` node's word is `E.literal n`, which represents
  `V.literal n` (`EnvSide.lit`);
* FRESH: `rowSem_fresh_of_run`;
* LOAD (`rowSem_loadOp`; V2's LOAD-VIEW proof, #1991, over `Arena::add`'s address word: `Good` now
  asks the operand's `LiveVals`, so no atom base is needed): from `ViewMem`;
* NOOVF (`noOvfSem_of`): `no_ovf`'s literal is a compare (`PathVal.setCC`) or a flags condition over
  the addition (`LitFlag`).

`EpochOk.run` (`JustifiesSound.lean`) uses it for the epoch's literals and for a rule's premises.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal optWord)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Cut.Word (ViewMem EnvSide LitFlag LitsTrue LitTrue LitsLive LiveSub EpochOk LitsIn)

/-! ### The view, the memory and a `Load` -/

/-- A word of `Memory.words` is the 64-bit read at its address. -/
theorem read64_of_words {m : Memory} {n : Nat} {x : UInt64} (h : Memory.words m n = some x) :
    n < 2 ^ 64 ∧ m.read64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 x.toNat := by
  unfold Memory.words at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hn.2, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · cases h

/-- **A current-epoch `Load` at a view word**: under `ViewMem`, the `Load`'s word is the view's
stable word at its address. -/
theorem load_word {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64} (hp : PathVal (wArena T) E ρ)
    (vm : ViewMem E) {epoch r addr : U32} (hep : E.epoch = epoch.val)
    (hT : T.nodes.val[r.val]? = some (.Load addr epoch)) {n : Nat} {x : UInt64}
    (ha : ρ addr.val = BitVec.ofNat 64 n) (hs : E.view.stable n = some x) :
    ρ r.val = BitVec.ofNat 64 x.toNat := by
  obtain ⟨m, hm, hw⟩ := vm
  have hw' := BeamcProofs.CertCheck.Rebuild.w_plain hT (by simp [decodeLeaf])
  have hm' : E.memAt (u epoch) = some m := by simp only [u]; rw [← hep]; exact hm
  have hl := hp.load _ _ _ _ hw' hm'
  simp only [u] at hl
  rw [hl, ha]
  exact (read64_of_words (hw n x hs)).2

/-! ### Representation inversions -/

theorem fullRepr_not_i64 {h : HeapView} {w : BitVec 64} {x : Int64} :
    ¬ FullRepr h w (.i64 x) := by
  intro r
  cases r with
  | legacy r _ =>
    obtain ⟨old, _, eq⟩ := r
    cases old <;> simp [FullVal.ofVal] at eq
  | entity _ _ e => cases e

theorem fullRepr_not_f64 {h : HeapView} {w : BitVec 64} {x : UInt64} :
    ¬ FullRepr h w (.f64 x) := by
  intro r
  cases r with
  | legacy r _ =>
    obtain ⟨old, _, eq⟩ := r
    cases old <;> simp [FullVal.ofVal] at eq
  | entity _ _ e => cases e

/-- A term word represents its value in the value's own lane. -/
theorem fullRepr_lane {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    LaneRepr h (BeamcProofs.SsaSym.valLane v) w v := by
  cases v <;> simp only [BeamcProofs.SsaSym.valLane, LaneRepr] <;>
    first
    | exact r
    | exact absurd r fullRepr_not_bool
    | exact absurd r fullRepr_not_i64
    | exact absurd r fullRepr_not_f64

theorem fullRepr_tuple_inv {h : HeapView} {w : BitVec 64} {es : List FullVal}
    (r : FullRepr h w (.tuple es)) :
    ∃ p, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w = BitVec.ofNat 64 (p + 2) ∧ FullReprElems h (p + 8) es := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | tuple hp hlt _ _ he => exact ⟨_, hp, hlt, rfl, he⟩
  | entity _ _ e => cases e

theorem fullRepr_cons_inv {h : HeapView} {w : BitVec 64} {hv tv : FullVal}
    (r : FullRepr h w (.cons hv tv)) :
    ∃ p hw tw, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w = BitVec.ofNat 64 (p + 1) ∧
      h.stable p = some hw ∧ h.stable (p + 8) = some tw ∧
      FullRepr h (BitVec.ofNat 64 hw.toNat) hv ∧ FullRepr h (BitVec.ofNat 64 tw.toNat) tv := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | cons hp hlt hh ht rh rt => exact ⟨_, _, _, hp, hlt, rfl, hh, ht, rh, rt⟩
  | entity _ _ e => cases e

/-- Element `i` of a tuple's elements is the stable word `8 i` bytes after the first. -/
theorem elems_get {h : HeapView} :
    ∀ {es : List FullVal} {a i : Nat} {e : FullVal}, FullReprElems h a es → es[i]? = some e →
      ∃ x, h.stable (a + 8 * i) = some x ∧ FullRepr h (BitVec.ofNat 64 x.toNat) e := by
  intro es
  induction es with
  | nil => intro a i e _ he; simp at he
  | cons e0 es ih =>
    intro a i e hr he
    cases hr with
    | cons hw r rs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact ⟨_, by simpa using hw, r⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at he
        obtain ⟨x, hx, rx⟩ := ih rs he
        exact ⟨x, by rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact hx, rx⟩

/-! ### The load rows -/

section Rows

variable {T : Arena} {E : WEnv} {V : BeamcProofs.SsaSym.Env} {ρ : Nat → BitVec 64} {L : Nat → Prop}

/-- The word part of a load row: `imm d`, `Arena::add a d`, `Load(addr, epoch)`. In every later
arena the result is that `Load` and its address word is `ρ a + d`. -/
theorem load_row_word (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false)
    {ar ar1 ar2 ar' : Arena} {a dd addr r epoch : U32} {k : U64}
    (hd : ssa_sym.sym.Arena.imm ar k = ok (dd, ar1))
    (hadd : ssa_sym.sym.Arena.add ar1 a dd false = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ (Grows ar' T →
      T.nodes.val[r.val]? = some (.Load addr epoch) ∧
      ρ addr.val = ρ a.val + BitVec.ofNat 64 k.val) := by
  obtain ⟨g01, hdv⟩ := imm_val hp hovT hd
  have g12 := add_grows hadd
  have g2' := intern_grows hl
  refine ⟨g01.trans (g12.trans g2'), fun hg => ?_⟩
  have ho2 : ar2.overflow = false := not_overflow_of_grows (g2'.trans hg) hovT
  have ho' : ar'.overflow = false := not_overflow_of_grows hg hovT
  obtain ⟨hnode, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hl hg.1 ho'
  obtain ⟨-, -, s⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd
  refine ⟨hnode, ?_⟩
  rw [s T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) (g2'.trans hg).1 ho2,
    hdv (g12.trans (g2'.trans hg))]
  simp [BeamcProofs.CertCheck.AddSound.sgn]

/-- The tuple-element offset the row computes: `8 (i + 1) - 2`. -/
theorem tg_offset {i : I64} {i2 i3 : U64} (h0 : i ≥ 0#i64)
    (h2 : IScalar.hcast .U64 i + 1#u64 = ok i2) (h3 : 8#u64 * i2 = ok i3) :
    (core.num.U64.wrapping_sub i3 2#u64).val = 8 * i.val.toNat + 6 := by
  have e2 : i2.val = (IScalar.hcast .U64 i).val + 1 := by
    have a := UScalar.add_equiv (IScalar.hcast .U64 i) 1#u64
    rw [h2] at a
    simpa using a.2.1
  have e3 : i3.val = 8 * i2.val := by
    have a := UScalar.mul_equiv 8#u64 i2
    first
      | (rw [h3] at a; simpa using a.2.1)
      | (change UScalar.mul 8#u64 i2 = ok i3 at h3; rw [h3] at a; simpa using a.2.1)
  have hi : 0 ≤ i.val := by scalar_tac
  have hlt : i.val < 2 ^ 63 := by scalar_tac
  have ec : (IScalar.hcast .U64 i).val = i.val.toNat := by
    rw [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hb : i3.val < 2 ^ 64 := by scalar_tac
  rw [core.num.U64.wrapping_sub_val_eq]
  have width : UScalar.size .U64 = (2 : Nat) ^ 64 := by
    rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  have h2 : (2#u64 : U64).val = 2 := rfl
  rw [width, h2]
  rw [e3, e2, ec] at hb ⊢
  omega

/-- **The `TUPLE_GET` row** under `ViewMem`: the `Load` at element `i`'s address represents the
element, given the operand's `Good`. -/
theorem tupleGet_good (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (vm : ViewMem E) {epoch : U32} (hep : E.epoch = epoch.val)
    {ar ar1 ar2 ar' : Arena} {top a0 b0 a d addr r : U32} {o : U16} {i : I64} {k : U64}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0)) (ho : o.val = 7)
    (hb : ar.nodes.val[b0.val]? = some (.Int i)) (hk : k.val = 8 * i.val.toNat + 6)
    (hi0 : 0 ≤ i.val)
    (ga : Good T E V ρ L ar a0 a)
    (hd : ssa_sym.sym.Arena.imm ar k = ok (d, ar1))
    (hadd : ssa_sym.sym.Arena.add ar1 a d false = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g, wd⟩ := load_row_word hp small hovT hd hadd hl
  refine ⟨g, fun hg hlv v hv => ?_⟩
  obtain ⟨hT, hadr⟩ := wd hg
  have g0 : Grows ar T := g.trans hg
  have hTn := node_in_T hn g0
  have hTb := node_in_T hb g0
  obtain ⟨va, hva, hcase⟩ :=
    BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hTn (by omega)) hv
  have hbnone : b0.val ≠ BeamcProofs.SsaSym.NONE := by
    have := (List.getElem?_eq_some_iff.mp hTb).1
    unfold BeamcProofs.SsaSym.NONE; omega
  rcases hcase with ⟨hb', -⟩ | ⟨-, vb, hvb, he⟩
  · exact absurd hb' hbnone
  have hvb' : vb = .int i.val := by
    rw [BeamcProofs.SsaSym.denote.eq_def, BeamcProofs.SsaSym.Ext.absArena_get, hTb] at hvb
    simp [BeamcProofs.SsaSym.Ext.absNode] at hvb
    exact hvb.symm
  subst hvb'
  rw [ho] at he
  -- the value layer: `va` is a tuple whose element `i` is `v`
  have hev : ∃ es, va = .tuple es ∧ es[i.val.toNat]? = some v := by
    have hrow : BeamcProofs.SsaSym.opRow 7 va (some (.int i.val)) =
        some (.tupleGet i.val.toNat, [va]) := by
      rw [show BeamcProofs.SsaSym.opRow 7 va (some (.int i.val)) =
        (if 0 ≤ i.val then some (Prim.tupleGet i.val.toNat, [va]) else none) from rfl, if_pos hi0]
    rw [BeamcProofs.SsaSym.evalOpX_of_opRow hrow] at he
    unfold BeamcProofs.SsaSym.evalOp at he
    rw [hrow] at he
    dsimp only at he
    cases va <;> simp only [BeamcProofs.SsaSym.pureEval] at he <;> try cases he
    rename_i es
    refine ⟨es, rfl, ?_⟩
    cases hx : es[i.val.toNat]? with
    | none => rw [hx] at he; cases he
    | some x => rw [hx] at he; simp only [Option.some.injEq] at he; rw [he]
  obtain ⟨es, rfl, hel⟩ := hev
  have ra := ga g0 (hlv.op2 hTn).1 _ hva
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr] at ra
  obtain ⟨p, -, -, hw, hes⟩ := fullRepr_tuple_inv ra
  obtain ⟨x, hx, rx⟩ := elems_get hes hel
  have haddr : ρ addr.val = BitVec.ofNat 64 (p + 8 + 8 * i.val.toNat) := by
    rw [hadr, hw, hk, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [load_word hp vm hep hT haddr hx]
  exact fullRepr_lane rx

set_option maxRecDepth 8000 in
/-- **The `CONS_HEAD` / `CONS_TAIL` rows** under `ViewMem`: the `Load` at the head / tail word
represents the head / tail, given the operand's `Good`. -/
theorem cons_good (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (vm : ViewMem E) {epoch : U32} (hep : E.epoch = epoch.val)
    {ar ar1 ar2 ar' : Arena} {top a0 b0 a d addr r : U32} {o : U16} {k : U64}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (ho : (o.val = 8 ∧ k.val = 18446744073709551615) ∨ (o.val = 9 ∧ k.val = 7))
    (ga : Good T E V ρ L ar a0 a)
    (hd : ssa_sym.sym.Arena.imm ar k = ok (d, ar1))
    (hadd : ssa_sym.sym.Arena.add ar1 a d false = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g, wd⟩ := load_row_word hp small hovT hd hadd hl
  refine ⟨g, fun hg hlv v hv => ?_⟩
  obtain ⟨hT, hadr⟩ := wd hg
  have g0 : Grows ar T := g.trans hg
  have hTn := node_in_T hn g0
  obtain ⟨va, hva, hcase⟩ :=
    BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hTn (by omega)) hv
  -- the value layer: `va` is a cons cell and `v` its head / tail
  have hev : ∃ hv tv, va = .cons hv tv ∧ ((o.val = 8 ∧ v = hv) ∨ (o.val = 9 ∧ v = tv)) := by
    rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
    · rcases ho with ⟨ho, -⟩ | ⟨ho, -⟩
      · rw [ho, BeamcProofs.SsaSym.evalOpX_of_opRow (r := (.consHead, [va])) rfl] at he
        cases va <;> simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow,
          BeamcProofs.SsaSym.pureEval] at he
        rename_i hv tv
        exact ⟨hv, tv, rfl, .inl ⟨ho, he.symm⟩⟩
      · rw [ho, BeamcProofs.SsaSym.evalOpX_of_opRow (r := (.consTail, [va])) rfl] at he
        cases va <;> simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow,
          BeamcProofs.SsaSym.pureEval] at he
        rename_i hv tv
        exact ⟨hv, tv, rfl, .inr ⟨ho, he.symm⟩⟩
    · exfalso
      rcases ho with ⟨ho, -⟩ | ⟨ho, -⟩ <;> rw [ho] at he <;>
        simp [BeamcProofs.SsaSym.evalOpX, BeamcProofs.SsaSym.opRow,
          BeamcProofs.SsaSym.extEval] at he
  obtain ⟨hv0, tv0, rfl, hsel⟩ := hev
  have ra := ga g0 (hlv.op2 hTn).1 _ hva
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr] at ra
  obtain ⟨p, hw0, tw0, -, hlt, hw, hh, ht, rh, rt⟩ := fullRepr_cons_inv ra
  rcases ho with ⟨ho8, hk⟩ | ⟨ho9, hk⟩
  · have hvv : v = hv0 := by
      rcases hsel with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · omega
    subst hvv
    have haddr : ρ addr.val = BitVec.ofNat 64 p := by
      rw [hadr, hw, hk, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [load_word hp vm hep hT haddr hh]
    exact fullRepr_lane rh
  · have hvv : v = tv0 := by
      rcases hsel with ⟨e, -⟩ | ⟨-, e⟩
      · omega
      · exact e
    subst hvv
    have haddr : ρ addr.val = BitVec.ofNat 64 (p + 8) := by
      rw [hadr, hw, hk, ← BitVec.ofNat_add]
    rw [load_word hp vm hep hT haddr ht]
    exact fullRepr_lane rt

/-- **LOAD-VIEW: every load row is sound** (`RowSem IsLoadOp`), for a run whose view agrees with the
current epoch's entry memory (`ViewMem E`, `E.epoch = epoch`). No other premise: the operand's
`LiveVals` is the load node's. -/
theorem rowSem_loadOp (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (vm : ViewMem E) {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32}
    (hep : E.epoch = epoch.val) : @RowSem T E V ρ L lits alive epoch IsLoadOp := by
  intro ar memo top r ar' n hn hP h hr hm hkd
  cases n <;> (try simp only [IsLoadOp] at hP) <;> (try exact hP.elim)
  rename_i o a0 b0
  change o.val = 7 ∨ o.val = 8 ∨ o.val = 9 at hP
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1' := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  rw [hn] at hn1'
  cases hn1'
  dsimp only at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have ga := (opnd_a (T := T) (E := E) (V := V) (ρ := ρ) small hm hkd hn1 ha).1
  have nk : ∀ {c : U16} {k : Nat}, c.val = k → k ≠ 7 → k ≠ 8 → k ≠ 9 → ¬ o = c := by
    intro c k hc h7 h8 h9 e
    rw [(op_iff hc).1 e] at hP; omega
  rw [if_neg (nk c3 (by decide) (by decide) (by decide)), if_neg (nk c19 (by decide) (by decide) (by decide)),
    if_neg (nk c4 (by decide) (by decide) (by decide)), if_neg (nk c20 (by decide) (by decide) (by decide)),
    if_neg (nk c12 (by decide) (by decide) (by decide)), if_neg (nk c21 (by decide) (by decide) (by decide)),
    if_neg (nk c1 (by decide) (by decide) (by decide)), if_neg (nk c2 (by decide) (by decide) (by decide)),
    if_neg (nk c13 (by decide) (by decide) (by decide)),
    if_neg (nk c5 (by decide) (by decide) (by decide)), if_neg (nk c6 (by decide) (by decide) (by decide))] at h
  rcases hP with h7 | h8 | h9
  · rw [if_pos ((op_iff c7).2 h7)] at h
    obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hb2 := BeamcProofs.CertCheck.ArenaOk.get_ok hn2
    cases n2 <;> try (dsimp only at h; ok_inj h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hr)
    rename_i i
    dsimp only at h
    split at h
    · rename_i hge
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi1 hi4
      ok_inj hi1; ok_inj hi4
      subst hi1; subst hi4
      have hk := tg_offset hge hi2 hi3
      have hi0 : 0 ≤ i.val := by scalar_tac
      obtain ⟨⟨dd, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨addr, ar2⟩, hadd, hl⟩ := (bind_eq_ok _ _ _).mp h
      exact (tupleGet_good hp small hovT vm hep hn h7 hb2 hk hi0 ga hd hadd hl).2
    · ok_inj h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hr
  all_goals
    have n7 : ¬ o = ssa_sym.ssa.OP_TUPLE_GET := fun e => by have := (op_iff c7).1 e; omega
    rw [if_neg n7] at h
  · rw [if_pos ((op_iff c8).2 h8)] at h
    obtain ⟨d, hd0, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [if_pos ((op_iff c8).2 h8)] at hd0
    replace hd0 : (ok ⟨-(1#u64 : U64).bv⟩ : Result U64) = ok d := hd0
    ok_inj hd0; subst hd0
    obtain ⟨⟨dd, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨addr, ar2⟩, hadd, hl⟩ := (bind_eq_ok _ _ _).mp h
    exact (cons_good hp small hovT vm hep hn (.inl ⟨h8, by first | rfl | decide⟩) ga hd hadd hl).2
  · have n8 : ¬ o = ssa_sym.ssa.OP_CONS_HEAD := fun e => by have := (op_iff c8).1 e; omega
    rw [if_neg n8, if_pos ((op_iff c9).2 h9)] at h
    obtain ⟨d, hd0, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [if_neg n8] at hd0
    ok_inj hd0; subst hd0
    obtain ⟨⟨dd, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨addr, ar2⟩, hadd, hl⟩ := (bind_eq_ok _ _ _).mp h
    exact (cons_good hp small hovT vm hep hn (.inr ⟨h9, rfl⟩) ga hd hadd hl).2

/-! ### The literal row -/

/-- **LITC**: the `LitC` row. -/
theorem rowSem_litC {S : Nat → Prop} (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    (es : EnvSide S V E) (lin : LitsIn S T) {lits : certcheck_word.Lits} {alive : Slice U32}
    {epoch : U32} : @RowSem T E V ρ L lits alive epoch IsLitC := by
  intro ar memo top r ar' n hn hP h _ _ _
  cases n <;> simp only [IsLitC] at hP
  rename_i k
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1' := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  rw [hn] at hn1'
  cases hn1'
  dsimp only at h
  intro hg _ v hv
  have g0 : Grows ar T := (intern_grows h).trans hg
  have hT := node_in_T hn g0
  obtain ⟨hr, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h hg.1 (not_overflow_of_grows hg hovT)
  have hw : (wArena T)[r.val]? = some (.Literal k) := by rw [wArena_get, hr]; rfl
  have hd : V.literal k.val = some v := by
    simpa [BeamcProofs.SsaSym.denote, BeamcProofs.SsaSym.Ext.absArena, hT,
      BeamcProofs.SsaSym.Ext.absNode] using hv
  obtain ⟨w, hlw, rep⟩ := es.lit _ _ (lin _ _ hr) hd
  have e := hp.literal _ _ hw
  simp only [u] at e
  rw [hlw] at e
  cases e
  exact rep

/-! ### The overflow literal -/

theorem cond_noOvf {i : U8} (h : ssa_sym.sym.cond_code beamc_core.mach.Cond.NoOvf = ok i) :
    i = 11#u8 := by simp only [ssa_sym.sym.cond_code] at h; ok_inj h; exact h.symm

theorem cond_ovf {i : U8} (h : ssa_sym.sym.cond_code beamc_core.mach.Cond.Ovf = ok i) :
    i = 10#u8 := by simp only [ssa_sym.sym.cond_code] at h; ok_inj h; exact h.symm

theorem boolWord_inj {a b : Bool} (h : boolWord a = boolWord b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem sadd_of_toInt {a b : BitVec 64} (h : (a + b).toInt = a.toInt + b.toInt) :
    a.saddOverflow b = false := by
  have l := BitVec.le_toInt (a + b)
  have r := BitVec.toInt_lt (x := a + b)
  simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem ssub_of_toInt {a b : BitVec 64} (h : (a - b).toInt = a.toInt - b.toInt) :
    a.ssubOverflow b = false := by
  have l := BitVec.le_toInt (a - b)
  have r := BitVec.toInt_lt (x := a - b)
  simp only [BitVec.ssubOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A true compare literal `NoOvf` / false `Ovf` of `a`, `b`: no signed overflow of `a - b`. -/
theorem setCC_noOvf (hp : PathVal (wArena T) E ρ) {n a b : U32} {i : U8} {pol : Bool}
    (hn : (wArena T)[n.val]? = some (.SetCC i a b)) (ht : LitTrue ρ n.val pol)
    (hi : (i.val = 11 ∧ pol = true) ∨ (i.val = 10 ∧ pol = false)) :
    (ρ a.val).ssubOverflow (ρ b.val) = false := by
  unfold LitTrue at ht
  rcases hi with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · have e := hp.setCC _ i a b .NoOvf _ hn (by rw [hi]; rfl) rfl
    rw [ht] at e
    exact ssub_of_toInt (of_decide_eq_true (boolWord_inj e).symm)
  · have e := hp.setCC _ i a b .Ovf _ hn (by rw [hi]; rfl) rfl
    rw [ht] at e
    exact ssub_of_toInt (not_not.mp (of_decide_eq_false (boolWord_inj e).symm))

/-- A true flags condition `NoOvf` / false `Ovf` over `Add(a, b)`: no signed overflow. -/
theorem flags_noOvf {n ci fl a b k : U32} {c : U64} {pol : Bool} (hf : LitFlag (wArena T) ρ n.val)
    (hn : (wArena T)[n.val]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena T)[ci.val]? = some (.Imm c)) (hfl : (wArena T)[fl.val]? = some (.Add a b))
    (ht : LitTrue ρ n.val pol) (hc : (c.val = 11 ∧ pol = true) ∨ (c.val = 10 ∧ pol = false)) :
    (ρ a.val).saddOverflow (ρ b.val) = false := by
  unfold LitTrue at ht
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have e := hf.1 k ci fl a b c .NoOvf hn hk hci (by omega) (by rw [hc]; rfl) hfl
    rw [ht] at e
    exact sadd_of_toInt (of_decide_eq_true (boolWord_inj e).symm)
  · have e := hf.1 k ci fl a b c .Ovf hn hk hci (by omega) (by rw [hc]; rfl) hfl
    rw [ht] at e
    exact sadd_of_toInt (not_not.mp (of_decide_eq_false (boolWord_inj e).symm))

/-- A false flags condition `MulOvf` over `Mul(a, b)`: no signed overflow of `a * b`. -/
theorem flags_noOvfMul {n ci fl a b k : U32} {c : U64} (hf : LitFlag (wArena T) ρ n.val)
    (hn : (wArena T)[n.val]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena T)[ci.val]? = some (.Imm c)) (hfl : (wArena T)[fl.val]? = some (.Mul a b))
    (ht : LitTrue ρ n.val false) (hc : c.val = 12) :
    BeamcProofs.Sim.mulOverflow64 (ρ a.val) (ρ b.val) = false := by
  unfold LitTrue at ht
  have e := hf.2 k ci fl a b c .MulOvf hn hk hci hc (by rw [hc]; rfl) hfl
  rw [ht] at e
  simp only [BeamcProofs.Sim.FlagSrc.condition, optWord, boolWord] at e
  exact boolWord_inj e.symm

theorem mulOverflow64_comm (a b : BitVec 64) :
    BeamcProofs.Sim.mulOverflow64 a b = BeamcProofs.Sim.mulOverflow64 b a := by
  simp only [BeamcProofs.Sim.mulOverflow64, BitVec.mul_comm, Int.mul_comm]

theorem saddOverflow_comm (a b : BitVec 64) : a.saddOverflow b = b.saddOverflow a := by
  simp only [BitVec.saddOverflow, Int.add_comm]

/-- What `no_ovf`'s loop over the two sums finds: a literal of one of them. -/
theorem no_ovf_loop_found {ar ar' : Arena} {lits : certcheck_word.Lits} {kn ko s1 s2 : U32}
    (hovT : T.overflow = false)
    (h : certcheck_word.no_ovf_loop ar lits kn ko false (Array.make 2#usize [s1, s2]) 0#usize =
      ok (true, ar')) (hg : Grows ar' T) :
    ∃ (n s ci : U32) (pol : Bool), (n, pol) ∈ lits.v.val ∧ (s = s1 ∨ s = s2) ∧
      ((ci = kn ∧ pol = true) ∨ (ci = ko ∧ pol = false)) ∧
      T.nodes.val[n.val]? = some (.Opaque certcheck_mach.OPQ_FLAGS_COND ci s) := by
  let Q : Prop := ∃ (n s ci : U32) (pol : Bool), (n, pol) ∈ lits.v.val ∧ (s = s1 ∨ s = s2) ∧
      ((ci = kn ∧ pol = true) ∨ (ci = ko ∧ pol = false)) ∧
      T.nodes.val[n.val]? = some (.Opaque certcheck_mach.OPQ_FLAGS_COND ci s)
  unfold certcheck_word.no_ovf_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Usize) => Grows st.1 T → st.2.1 = true → Q)
    (fun (res : Bool × Arena) => Grows res.2 T → res.1 = true → Q) ?_ ?_ _ _
    (fun _ e => by cases e) h hg rfl
  · rintro ⟨a1, o1, i1⟩ ⟨a2, o2, i2⟩ inv step
    unfold certcheck_word.no_ovf_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨s, hs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨p, ar1⟩, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨⟨q, ar2⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar3, ok2⟩, h3, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, -⟩ := step
      have hs' : s = s1 ∨ s = s2 := by
        have hm : s ∈ [s1, s2] := by
          unfold Array.index_usize at hs
          split at hs
          · simp at hs
          · rename_i y hy
            simp at hs; subst hs
            exact List.mem_of_getElem? (l := [s1, s2]) hy
        simpa using hm
      intro g3 e
      split at h3
      · rename_i hbt
        ok_inj h3
        obtain ⟨rfl, -⟩ := h3
        have g1 : Grows ar1 T := (intern_grows h2).trans g3
        obtain ⟨hpn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h1 g1.1
          (not_overflow_of_grows g1 hovT)
        exact ⟨p, s, kn, true, lits_has_mem hb hbt, hs', .inl ⟨rfl, rfl⟩, hpn⟩
      · obtain ⟨b1, hb1, h3⟩ := (bind_eq_ok _ _ _).mp h3
        obtain ⟨b2, hb2, h3⟩ := (bind_eq_ok _ _ _).mp h3
        ok_inj h3
        obtain ⟨rfl, rfl⟩ := h3
        split at hb2
        · rename_i hbt
          obtain ⟨hqn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h2 g3.1
            (not_overflow_of_grows g3 hovT)
          exact ⟨q, s, ko, false, lits_has_mem hb1 hbt, hs', .inr ⟨rfl, rfl⟩, hqn⟩
        · ok_inj hb2
          exact inv ((intern_grows h1).trans ((intern_grows h2).trans g3)) (hb2.trans e)
    · ok_inj step
  · rintro ⟨a1, o1, i1⟩ y inv step
    unfold certcheck_word.no_ovf_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **NOOVF**: the `no_ovf` and `no_ovf_mul` literals' meaning, for literals with `LitFlag`. -/
theorem noOvfSem_of (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {lits : certcheck_word.Lits} (hf : ∀ p ∈ lits.v.val, LitFlag (wArena T) ρ p.1.val) :
    @NoOvfSem T E ρ lits := by
  refine ⟨?_, ?_⟩
  · intro ar ar' a b neg h hg hl
    unfold certcheck_word.no_ovf at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨no, hno, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ov, hov, h⟩ := (bind_eq_ok _ _ _).mp h
    -- no `subst` of the codes: it would reorder the shadowed `h`s
    simp only [lift, cond_noOvf hi] at hno
    simp only [lift, cond_ovf hi1] at hov
    replace hno := Result.ok_injective hno
    replace hov := Result.ok_injective hov
    have hnov : no.val = 11 := by rw [← hno]; rfl
    have hovv : ov.val = 10 := by rw [← hov]; rfl
    split at h
    · -- `a - b`: a compare literal
      rename_i hneg
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨n1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨n2, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi2 hi3
      replace hi2 := Result.ok_injective hi2
      replace hi3 := Result.ok_injective hi3
      have hi2v : i2.val = 11 := by rw [← hi2, ← hno]; rfl
      have hi3v : i3.val = 10 := by rw [← hi3, ← hov]; rfl
      have key : ∃ (n : U32) (i : U8) (pol : Bool), (n, pol) ∈ lits.v.val ∧
          T.nodes.val[n.val]? = some (.SetCC i a b) ∧
          ((i.val = 11 ∧ pol = true) ∨ (i.val = 10 ∧ pol = false)) := by
        split at h
        · rename_i hbt
          ok_inj h
          obtain ⟨-, rfl⟩ := h
          have g1 : Grows ar1 T := (intern_grows h2).trans hg
          obtain ⟨hn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h1 g1.1
            (not_overflow_of_grows g1 hovT)
          exact ⟨n1, i2, true, lits_has_mem hb1 hbt, hn, .inl ⟨hi2v, rfl⟩⟩
        · obtain ⟨ok1, hok, h⟩ := (bind_eq_ok _ _ _).mp h
          ok_inj h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h2 hg.1
            (not_overflow_of_grows hg hovT)
          exact ⟨n2, i3, false, lits_has_mem hok rfl, hn, .inr ⟨hi3v, rfl⟩⟩
      obtain ⟨n, i, pol, hm, hn, hc⟩ := key
      have hw : (wArena T)[n.val]? = some (.SetCC i a b) := by rw [wArena_get, hn]; rfl
      refine ⟨?_, fun ll => ?_⟩
      · rw [if_pos hneg]; exact setCC_noOvf hp hw (hl _ hm) hc
      · have l := ll _ hm
        exact ⟨l.kid hw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          l.kid hw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])⟩
    · -- `a + b`: a flags condition over `Add(a, b)` or `Add(b, a)`
      rename_i hneg
      obtain ⟨⟨s1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨s2, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨kn, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨ko, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have g4 : Grows ar4 T := (no_ovf_loop_grows h).trans hg
      have g3 : Grows ar3 T := (imm_grows' h4).trans g4
      have g2 : Grows ar2 T := (imm_grows' h3).trans g3
      have g1 : Grows ar1 T := (intern_grows h2).trans g2
      obtain ⟨hs1, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h1 g1.1
        (not_overflow_of_grows g1 hovT)
      obtain ⟨hs2, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h2 g2.1
        (not_overflow_of_grows g2 hovT)
      have hkn : T.nodes.val[kn.val]? = some (.Imm no) :=
        (BeamcProofs.CertCheck.AddSound.intern_node (n := .Imm no) h3 g3.1
          (not_overflow_of_grows g3 hovT)).1
      have hko : T.nodes.val[ko.val]? = some (.Imm ov) :=
        (BeamcProofs.CertCheck.AddSound.intern_node (n := .Imm ov) h4 g4.1
          (not_overflow_of_grows g4 hovT)).1
      obtain ⟨n, s, ci, pol, hm, hs, hc, hn⟩ := no_ovf_loop_found hovT h hg
      have opq : certcheck_mach.OPQ_FLAGS_COND.val = 61862 := by
        unfold certcheck_mach.OPQ_FLAGS_COND; rfl
      have hw : (wArena T)[n.val]? = some (.Opaque certcheck_mach.OPQ_FLAGS_COND ci s) := by
        rw [wArena_get, hn]
        simp [ofExtractedLeaf, decodeLeaf, opq, ofExtracted]
      have hci : ∃ c : U64, (wArena T)[ci.val]? = some (.Imm c) ∧
          ((c.val = 11 ∧ pol = true) ∨ (c.val = 10 ∧ pol = false)) := by
        rcases hc with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
        · exact ⟨no, by rw [wArena_get, hkn]; rfl, .inl ⟨hnov, hp⟩⟩
        · exact ⟨ov, by rw [wArena_get, hko]; rfl, .inr ⟨hovv, hp⟩⟩
      obtain ⟨c, hci, hcv⟩ := hci
      have hadd : ∃ x y : U32, (wArena T)[s.val]? = some (.Add x y) ∧
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
        rcases hs with rfl | rfl
        · exact ⟨a, b, by rw [wArena_get, hs1]; rfl, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨b, a, by rw [wArena_get, hs2]; rfl, .inr ⟨rfl, rfl⟩⟩
      obtain ⟨x, y, hxy, hab⟩ := hadd
      have nov := flags_noOvf (hf _ hm) hw opq hci hxy (hl _ hm) hcv
      refine ⟨?_, fun ll => ?_⟩
      · rw [if_neg hneg]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nov
        · rw [saddOverflow_comm]; exact nov
      · have l := (ll _ hm).kid hw rfl (c := s) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
        have lx := l.kid hxy rfl (c := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
        have ly := l.kid hxy rfl (c := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨lx, ly⟩
        · exact ⟨ly, lx⟩
  · intro ar ar' a b h hg hl
    unfold certcheck_word.no_ovf_mul at h
    obtain ⟨i, hi, ha1⟩ := (bind_eq_ok _ _ _).mp h
    simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; subst hi
    obtain ⟨cm, hcm, ha2⟩ := (bind_eq_ok _ _ _).mp ha1
    simp only [lift] at hcm; ok_inj hcm; subst hcm
    obtain ⟨⟨km, ar1⟩, h0, ha3⟩ := (bind_eq_ok _ _ _).mp ha2
    obtain ⟨⟨m1, ar2⟩, h1, ha4⟩ := (bind_eq_ok _ _ _).mp ha3
    obtain ⟨⟨m2, ar3⟩, h2, ha5⟩ := (bind_eq_ok _ _ _).mp ha4
    obtain ⟨⟨p1, ar4⟩, h3, ha6⟩ := (bind_eq_ok _ _ _).mp ha5
    obtain ⟨⟨p2, ar5⟩, h4, ha7⟩ := (bind_eq_ok _ _ _).mp ha6
    obtain ⟨b1, hb1, h8⟩ := (bind_eq_ok _ _ _).mp ha7
    have g4 : Grows ar4 T := (intern_grows h4).trans (by
      split at h8
      · ok_inj h8; exact h8.2 ▸ hg
      · obtain ⟨_, -, h9⟩ := (bind_eq_ok _ _ _).mp h8
        ok_inj h9; exact h9.2 ▸ hg)
    have g3 : Grows ar3 T := (intern_grows h3).trans g4
    have g2 : Grows ar2 T := (intern_grows h2).trans g3
    have g1 : Grows ar1 T := (intern_grows h1).trans g2
    have hkm : T.nodes.val[km.val]? = some (.Imm 12#u64) := by
      unfold ssa_sym.sym.Arena.imm at h0
      have hn := (BeamcProofs.CertCheck.AddSound.intern_node h0 g1.1
        (not_overflow_of_grows g1 hovT)).1
      have : UScalar.cast .U64 12#u8 = 12#u64 := by apply UScalar.eq_of_val_eq; decide
      rwa [this] at hn
    obtain ⟨hm1, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h1 g2.1
      (not_overflow_of_grows g2 hovT)
    obtain ⟨hm2, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h2 g3.1
      (not_overflow_of_grows g3 hovT)
    have key : ∃ (n s : U32), (n, false) ∈ lits.v.val ∧ (s = m1 ∨ s = m2) ∧
        T.nodes.val[n.val]? = some (.Opaque certcheck_mach.OPQ_FLAGS_COND km s) := by
      split at h8
      · rename_i hbt
        ok_inj h8; obtain ⟨-, rfl⟩ := h8
        obtain ⟨hn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h3 g4.1
          (not_overflow_of_grows g4 hovT)
        exact ⟨p1, m1, lits_has_mem hb1 hbt, .inl rfl, hn⟩
      · obtain ⟨b2, hb2, h9⟩ := (bind_eq_ok _ _ _).mp h8
        ok_inj h9; obtain ⟨rfl, rfl⟩ := h9
        obtain ⟨hn, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node h4 hg.1
          (not_overflow_of_grows hg hovT)
        exact ⟨p2, m2, lits_has_mem hb2 rfl, .inr rfl, hn⟩
    obtain ⟨n, s, hm, hs, hn⟩ := key
    have opq : certcheck_mach.OPQ_FLAGS_COND.val = 61862 := by
      unfold certcheck_mach.OPQ_FLAGS_COND; rfl
    have hw : (wArena T)[n.val]? = some (.Opaque certcheck_mach.OPQ_FLAGS_COND km s) := by
      rw [wArena_get, hn]; simp [ofExtractedLeaf, decodeLeaf, opq, ofExtracted]
    have hkm' : (wArena T)[km.val]? = some (.Imm 12#u64) := by rw [wArena_get, hkm]; rfl
    have hmul : ∃ x y : U32, (wArena T)[s.val]? = some (.Mul x y) ∧
        ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rcases hs with rfl | rfl
      · exact ⟨a, b, by rw [wArena_get, hm1]; rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, by rw [wArena_get, hm2]; rfl, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨x, y, hxy, hab⟩ := hmul
    have nov := flags_noOvfMul (hf _ hm) hw opq hkm' hxy (hl _ hm) rfl
    refine ⟨?_, fun ll => ?_⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact nov
      · rw [mulOverflow64_comm]; exact nov
    · have l := (ll _ hm).kid hw rfl (c := s) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
      have lx := l.kid hxy rfl (c := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
      have ly := l.kid hxy rfl (c := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨lx, ly⟩
      · exact ⟨ly, lx⟩

/-! ### `Side` -/

/-- **`WexpandSideAt` at any arena, for any alive list and any literals with `LitFlag`.** -/
theorem wexpandSideAt_of {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (es : EnvSide S V E) (lin : LitsIn S T) (src : SrcFreshNone V)
    {ep : U32} (hep : E.epoch = ep.val) {lits : certcheck_word.Lits}
    (hf : ∀ p ∈ lits.v.val, LitFlag (wArena T) ρ p.1.val) (alive : Slice U32) :
    WexpandSideAt f V E ρ T lits alive ep :=
  wexpandSideAt_of_run hp src (rowSem_litC hp hovT es lin)
    (rowSem_loadOp hp small hovT es.view hep) (noOvfSem_of hp hovT hf)

/-- **An accepted `wexpand_from`** gives a word representing the node's value, in any arena with a path valuation: the
seed's words do for their nodes, and the alive value nodes are live. -/
theorem wexpand_from_at {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (vs : BeamcProofs.RouteB.Cut.Word.ValSem f V T E) (es : EnvSide S V E)
    (lin : LitsIn S T) (src : SrcFreshNone V) {ep : U32} (hep : E.epoch = ep.val) {lits : certcheck_word.Lits}
    (ht : LitsTrue ρ lits) (hf : ∀ p ∈ lits.v.val, LitFlag (wArena T) ρ p.1.val) {alive : Slice U32}
    {seed : Slice (U32 × U32)}
    (hseed : ∀ p ∈ seed.val, ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V p.1.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ p.2.val) v)
    (al : ∀ y ∈ alive.val, ∀ k, T.nodes.val[y.val]? = some (.Val k) → E.live y.val)
    {ar0 ar1 : Arena} {n wn : U32} {work work1 : U64}
    (h : certcheck_word.wexpand_from ar0 lits alive seed n ep work = ok (wn, ar1, work1))
    (hwn : wn ≠ ssa_sym.sym.NONE) (pre : ar1.nodes.val <+: T.nodes.val) (nov1 : ar1.overflow = false) {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V n.val = some v) :
    LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ wn.val) v :=
  wexpand_from_sound hp small hovT vs ht (rowSem_litC hp hovT es lin) (rowSem_fresh_of_run hp src)
    (rowSem_loadOp hp small hovT es.view hep) (noOvfSem_of hp hovT hf) hseed al h hwn
    ⟨pre, fun h => absurd (nov1.symm.trans h) Bool.false_ne_true⟩ hv

end Rows

end BeamcProofs.RouteB.Cut.Wexpand
