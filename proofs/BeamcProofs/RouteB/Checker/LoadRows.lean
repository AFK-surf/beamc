import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.RouteB.Checker.TypeSetRunOf
import BeamcProofs.CertCheck.Rebuild

/-!
# `wexpand`'s load rows (`TUPLE_GET`, `CONS_HEAD`, `CONS_TAIL`): LOAD-VIEW (V2)

A load row expands a tuple element / list head / list tail to `Load(a + d, epoch)`: the word of
the current epoch's entry memory (`WEnv.memAt`, LV 12-19: the memory after the step that opened the
epoch) at the operand word `a` plus the field offset `d` (`8 (i + 1) - 2` for element `i` of a
boxed tuple at `p + 2`; `-1` / `7` for the head / tail of a cons cell at `p + 1`).

The word represents the field's value when the view agrees with that memory, which is LV's
`ViewMem E` (`ViewMem.lean`; on every run by `TypeSetRunOf.viewMem_of_envSteps`): the operand
word represents a tuple / cons cell in the view (`Good` of the operand), so the field word is a
stable word of the view (`FullRepr.tuple` / `.cons`), hence of the entry memory, hence the
`Load`'s word (`PathVal.load`).

Here: the view / memory facts (`read64_of_words`, `load_word`), the representation inversions
(`fullRepr_tuple_inv`, `fullRepr_cons_inv`, `elems_get`, `fullRepr_lane`), and the rows
(`tupleGet_good`, `cons_good`) from the operand's `Good` and the operand's `LiveSub`.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Cut.Word (ViewMem)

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

theorem fullRepr_not_f64 {h : HeapView} {w : BitVec 64} {x : UInt64} :
    ¬ FullRepr h w (.f64 x) := by
  intro r
  cases r with
  | legacy r _ =>
    obtain ⟨old, _, eq⟩ := r
    cases old <;> simp [FullVal.ofVal] at eq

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

theorem fullRepr_cons_inv {h : HeapView} {w : BitVec 64} {hv tv : FullVal}
    (r : FullRepr h w (.cons hv tv)) :
    ∃ p hw tw, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w = BitVec.ofNat 64 (p + 1) ∧
      h.stable p = some hw ∧ h.stable (p + 8) = some tw ∧
      FullRepr h (BitVec.ofNat 64 hw.toNat) hv ∧ FullRepr h (BitVec.ofNat 64 tw.toNat) tv := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | cons hp hlt hh ht rh rt => exact ⟨_, _, _, hp, hlt, rfl, hh, ht, rh, rt⟩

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

/-! ### The rows -/

section Rows

variable {T : Arena} {E : WEnv} {V : BeamcProofs.SsaSym.Env} {ρ : Nat → BitVec 64}

/-- The word part of a load row (`certcheck_word::load_at`): `imm d`, the raw `Add(a, d)`, then
`Load(addr, epoch)`. In every later arena the result is that `Load`, its address word is
`ρ a + d`, and the operand `a` inherits the result's `LiveSub` (through `Load` and `Add`, neither
a value node). -/
theorem load_row_word (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar1 ar2 ar' : Arena} {a dd addr r epoch : U32} {k : U64}
    (hd : ssa_sym.sym.Arena.imm ar k = ok (dd, ar1))
    (hadd : ssa_sym.sym.Arena.intern ar1 (.Add a dd) = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ (Grows ar' T →
      T.nodes.val[r.val]? = some (.Load addr epoch) ∧
      ρ addr.val = ρ a.val + BitVec.ofNat 64 k.val ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T r → BeamcProofs.RouteB.Cut.Word.LiveSub E T a)) := by
  obtain ⟨g01, hdv⟩ := imm_val hp hovT hd
  have g12 := intern_grows hadd
  have g2' := intern_grows hl
  refine ⟨g01.trans (g12.trans g2'), fun hg => ?_⟩
  have ho2 : ar2.overflow = false := not_overflow_of_grows (g2'.trans hg) hovT
  have ho' : ar'.overflow = false := not_overflow_of_grows hg hovT
  obtain ⟨hnode, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hl hg.1 ho'
  obtain ⟨hanode, -, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hadd (g2'.trans hg).1 ho2
  have hwr := BeamcProofs.CertCheck.Rebuild.w_plain hnode (by simp [decodeLeaf])
  have hwa := BeamcProofs.CertCheck.Rebuild.w_plain hanode (by simp [decodeLeaf])
  have hwr' : (wArena T)[r.val]? = some (.Load addr epoch) := hwr
  have hwa' : (wArena T)[addr.val]? = some (.Add a dd) := hwa
  refine ⟨hnode, ?_, fun hlv => ?_⟩
  · rw [hp.add _ _ _ hwa']
    simp only [u]
    rw [hdv (g12.trans (g2'.trans hg))]
  · have l1 := BeamcProofs.RouteB.Cut.Word.LiveSub.kid hlv hwr' rfl
      (show addr ∈ [addr] from List.mem_singleton_self _)
    exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid l1 hwa' rfl
      (show a ∈ [a, dd] from List.mem_cons_self)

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
    (ga : Good T E V ρ ar a0 a)
    (hd : ssa_sym.sym.Arena.imm ar k = ok (d, ar1))
    (hadd : ssa_sym.sym.Arena.intern ar1 (.Add a d) = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ ar' top r := by
  obtain ⟨g, wd⟩ := load_row_word hp hovT hd hadd hl
  refine ⟨g, fun hg hlv v hv => ?_⟩
  obtain ⟨hT, hadr, bl⟩ := wd hg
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
  have ra := ga g0 (bl hlv) _ hva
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
    (ga : Good T E V ρ ar a0 a)
    (hd : ssa_sym.sym.Arena.imm ar k = ok (d, ar1))
    (hadd : ssa_sym.sym.Arena.intern ar1 (.Add a d) = ok (addr, ar2))
    (hl : ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ ar' top r := by
  obtain ⟨g, wd⟩ := load_row_word hp hovT hd hadd hl
  refine ⟨g, fun hg hlv v hv => ?_⟩
  obtain ⟨hT, hadr, bl⟩ := wd hg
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
  have ra := ga g0 (bl hlv) _ hva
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

/-- `certcheck_word::load_at` with a result: an atom base, a nonzero offset, and the three interns. -/
theorem load_at_some {ar ar' : Arena} {a r epoch : U32} {k : U64}
    (h : certcheck_word.load_at ar a k epoch = ok (r, ar')) (hr : r ≠ ssa_sym.sym.NONE) :
    ∃ dd addr ar1 ar2, ssa_sym.sym.Arena.imm ar k = ok (dd, ar1) ∧
      ssa_sym.sym.Arena.intern ar1 (.Add a dd) = ok (addr, ar2) ∧
      ssa_sym.sym.Arena.intern ar2 (.Load addr epoch) = ok (r, ar') := by
  unfold certcheck_word.load_at at h
  split at h
  · ok_inj h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hr
  split at h
  · ok_inj h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hr
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨⟨dd, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨addr, ar2⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨dd, addr, ar1, ar2, hd, ha, h⟩
  · ok_inj h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hr

/-- **LOAD-VIEW: every load row is sound** (`RowSem IsLoadOp`), for a run whose view agrees with the
current epoch's entry memory (`ViewMem E`, `E.epoch = epoch`). No other premise: the operand's
`LiveSub` comes from the load's (`load_at` builds the raw `Add(a, d)`, LOAD-VIEW). -/
theorem rowSem_loadOp (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) (vm : ViewMem E) {lits : certcheck_word.Lits} {epoch : U32}
    (hep : E.epoch = epoch.val) : @RowSem T E V ρ lits epoch IsLoadOp := by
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
    if_neg (nk c1 (by decide) (by decide) (by decide)), if_neg (nk c2 (by decide) (by decide) (by decide)),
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
      obtain ⟨dd, addr, ar1, ar2, hd, hadd, hl⟩ := load_at_some h hr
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
    obtain ⟨dd, addr, ar1, ar2, hd, hadd, hl⟩ := load_at_some h hr
    exact (cons_good hp small hovT vm hep hn (.inl ⟨h8, by first | rfl | decide⟩) ga hd hadd hl).2
  · have n8 : ¬ o = ssa_sym.ssa.OP_CONS_HEAD := fun e => by have := (op_iff c8).1 e; omega
    rw [if_neg n8, if_pos ((op_iff c9).2 h9)] at h
    obtain ⟨d, hd0, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [if_neg n8] at hd0
    ok_inj hd0; subst hd0
    obtain ⟨dd, addr, ar1, ar2, hd, hadd, hl⟩ := load_at_some h hr
    exact (cons_good hp small hovT vm hep hn (.inr ⟨h9, rfl⟩) ga hd hadd hl).2


end Rows

end BeamcProofs.RouteB.Cut.Wexpand
