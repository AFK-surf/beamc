import BeamcProofs.RouteB.Checker.WordOpnds
import BeamcProofs.RouteB.Checker.WordRuleCmp
import BeamcProofs.RouteB.Checker.WordSays
import BeamcProofs.RouteB.Checker.BinaryRule
import BeamcProofs.RouteB.Checker.SideOf
import BeamcProofs.RouteB.Checker.AllocWord

/-!
# `W_HDR_ARITY` (DECIDE-SOUND (a); B3)

`hdr_arity_rule` decides three tests of one term operand from its header word:

* `test_arity` (`OP_TEST_ARITY`): the header is `make_header HDR_TUPLE n`, or its arity field is `n`.
  Without a tag check: the source test has a result on tuples only (S-ARITY).
* `is_tuple` (`OP_TYPE_TEST + 12`), the true side: a boxed word whose header has no subtag.
* `is_tagged_tuple` (`OP_IS_TAGGED_TUPLE`): the boxed tag, the header, and the first field's atom.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.Sim.ReprRules.TypeShape (BoxedKind classify and3_iff sub2_toNat)

/-! ## Words of the represented values -/

theorem add_m2 (w : BitVec 64) : w + Std.I64.bv (-2)#i64 = w - 2#64 := by
  have e : Std.I64.bv (-2)#i64 = -2#64 := by first | rfl | decide
  rw [e, BitVec.sub_eq_add_neg]

/-- A boxed kind's subtag is a header subtag, and a tuple's is the only zero one. -/
theorem boxedKind_zero {st : Nat} {v : FullVal} (h : BoxedKind st v) :
    st < 64 ∧ (st = 0 → ∃ es, v = .tuple es) := by
  simp only [BoxedKind, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin,
    hdrSubBin, hdrFun, hdrExport, hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid,
    hdrExtPort] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact ⟨by have := h.1; omega, fun _ => h.2⟩
  all_goals
    have h1 := h.1
    exact ⟨by omega, fun e => absurd e (by omega)⟩

/-- **A tuple's words**: boxed, its header its size, its first field its first element. -/
theorem tuple_words {h : HeapView} {w : BitVec 64} {es : List FullVal}
    (r : FullRepr h w (.tuple es)) (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64) :
    w.toNat % 4 = 2 ∧ es.length < 2 ^ 58 ∧
      (∃ y, h.stable (w - 2#64).toNat = some y ∧ y.toNat = es.length * 64) ∧
      ∀ e rest, es = e :: rest → ∃ y, h.stable (w + Std.I64.bv 6#i64).toNat = some y ∧
        FullRepr h (BitVec.ofNat 64 y.toNat) e := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | entity _ _ e => cases e
  | @tuple p _ hp hlt hlen hs he =>
    have hw : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, hlen, ⟨_, by rw [sub2_toNat hw]; exact hs, ?_⟩, ?_⟩
    · rw [makeHeader_toNat _ _ (by decide) hlen]; simp only [hdrTuple]; omega
    · rintro e rest rfl
      obtain ⟨y, hy, ry⟩ := Wexpand.elems_get (i := 0) (e := e) he (by simp)
      have hy' : h.stable (p + 8) = some y := by simpa using hy
      have l := lt _ _ hy'
      refine ⟨y, ?_, ry⟩
      have e6 : (Std.I64.bv 6#i64).toNat = 6 := by first | rfl | decide
      rw [BitVec.toNat_add, hw, e6, Nat.mod_eq_of_lt (by omega)]
      exact hy'

/-- **A boxed word whose header has no subtag is a tuple of the header's size.** -/
theorem tuple_of_header {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64) (hb : w.toNat % 4 = 2) :
    ∃ y, h.stable (w - 2#64).toNat = some y ∧
      (y.toNat % 64 = 0 → ∃ es, v = .tuple es ∧ y.toNat = es.length * 64) := by
  rcases classify r with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
    ⟨_, st, ar, har, hd, hk⟩ | ⟨_, _, _, _, e⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨_, hd, fun hz => ?_⟩
    obtain ⟨hst, h0⟩ := boxedKind_zero hk
    rw [makeHeader_toNat _ _ hst har] at hz
    obtain ⟨es, rfl⟩ := h0 (by omega)
    obtain ⟨-, -, ⟨y, hy, hyv⟩, -⟩ := tuple_words r lt
    rw [hd] at hy
    exact ⟨es, rfl, by rw [Option.some.inj hy]; exact hyv⟩
  · omega

/-- **An atom's word determines it.** -/
theorem atom_word_iff {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) (t : Nat) :
    v = .atom t ↔ w.toNat = t * 64 + 11 := by
  rcases classify r with ⟨n, rfl, e⟩ | ⟨id, _, rfl, e⟩ | ⟨rfl, e⟩ | ⟨p, n, _, rfl, e⟩ |
    ⟨a, b, rfl, e⟩ | ⟨e, st, ar, _, _, hk⟩ | ⟨p, n, _, rfl, e⟩
  · exact ⟨fun x => by (cases x), fun x => by omega⟩
  · constructor
    · intro x; cases x; exact e
    · intro x; rw [show id = t by omega]
  · exact ⟨fun x => by (cases x), fun x => by omega⟩
  · exact ⟨fun x => by (cases x), fun x => by omega⟩
  · exact ⟨fun x => by (cases x), fun x => by omega⟩
  · constructor
    · rintro rfl; simp [BoxedKind] at hk
    · intro x; omega
  · exact ⟨fun x => by (cases x), fun x => by omega⟩

/-- `is_tagged_tuple`'s verdict. -/
theorem check_tagged {a t : Nat} {va : FullVal} {r : Bool}
    (h : TypeTest.check (.taggedTuple a t) [va] = some r) :
    r = true ↔ ∃ rest, va = .tuple (.atom t :: rest) ∧ rest.length + 1 = a := by
  cases va with
  | tuple fs =>
    cases fs with
    | nil =>
      have h' : r = false := by simpa [TypeTest.check, FullVal.typeTestOperand] using h.symm
      simp [h']
    | cons f rest =>
      cases f with
      | atom id =>
        have h' : ((rest.length + 1 == a) && (id == t)) = r := by
          simpa [TypeTest.check, FullVal.typeTestOperand] using h
        subst h'
        constructor
        · intro e
          simp only [Bool.and_eq_true, beq_iff_eq] at e
          exact ⟨rest, by rw [e.2], e.1⟩
        · rintro ⟨rest', e, e1⟩
          cases e
          simp [e1]
      | _ =>
        have h' : r = false := by simpa [TypeTest.check, FullVal.typeTestOperand] using h.symm
        simp [h']
  | _ =>
    have h' : r = false := by
      simpa [TypeTest.check, FullVal.typeTestOperand, TypeTest.nonTermAnswer] using h.symm
    simp [h']

/-! ## The rule's constants -/

/-- The checker's extraction of `abi::encode_atom` is the ABI crate's. -/
theorem encode_atom_val {a : Std.U32} {t : Std.U64} (h : abi.encode_atom a = ok t) :
    t.val = a.val * 64 + 11 := by
  have br : BeamcCore.CertCheck.abi.encode_atom a = beamc_core.abi.encode_atom a := by
    simp only [BeamcCore.CertCheck.abi.encode_atom, beamc_core.abi.encode_atom,
      BeamcCore.CertCheck.abi.IMMED2_SHIFT, beamc_core.abi.IMMED2_SHIFT,
      BeamcCore.CertCheck.abi.TAG_ATOM, beamc_core.abi.TAG_ATOM]
  obtain ⟨t', e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec a
  rw [br, e] at h
  rw [← Result.ok_injective h]; exact hv

/-- `make_header(HDR_TUPLE, n)`. -/
theorem tuple_header_val {i n k : Std.U64} (h1 : abi.HDR_TUPLE = ok i)
    (h2 : abi.make_header i n = ok k) (hn : n.val < 2 ^ 58) : k.val = n.val * 64 := by
  rw [BeamcProofs.RouteB.Checker.AllocWord.hdr_tuple_abi] at h1
  rw [← Result.ok_injective h1, BeamcProofs.RouteB.Checker.AllocWord.make_header_bridge] at h2
  obtain ⟨k', e, hv⟩ := makeHeader_eq_abi 0 (by decide) n hn
  rw [e] at h2
  rw [← Result.ok_injective h2, ← hv, makeHeader_toNat _ _ (by decide) hn]
  omega

/-- The packed operand of `is_tagged_tuple`, as the rule unpacks it. -/
theorem hcast_unpack (p : Std.I64) : (IScalar.hcast .U64 p).val = (p.val % 2 ^ 64).toNat := by
  have hb : (IScalar.hcast .U64 p).bv = p.bv := (IScalar.hcast_bv_eq .U64 p).trans (by simp)
  show (IScalar.hcast .U64 p).bv.toNat = _
  rw [hb]
  have hl := p.bv.isLt
  rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat p with ⟨_, _, ht⟩ | ⟨_, _, ht⟩ <;> omega

theorem ushr32_val {x y : Std.U64} (h : x >>> 32#i32 = ok y) : y.val = x.val / 2 ^ 32 := by
  rw [ushr_lit x 32 _ (by decide) (by decide)] at h
  rw [← Result.ok_injective h]
  show (x.bv >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem and32_val (x : Std.U64) : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by
  rw [UScalar.val_and, show (4294967295#u64 : Std.U64).val = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-! ## The rule's reads -/

section Reads

variable {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- A `word_at` read, through the agreeing view. -/
theorem word_at_view (hp : PathVal (wArena T) E ρ) (hva : Wexpand.ViewAgreesAll E)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (g : Wexpand.Grows ar T) {x w ep : Std.U32} {off : Std.I64}
    (hep : E.epoch = ep.val) (h : certcheck_mach.path_check.word_at ar x w off ep = ok true)
    {y : UInt64} (hs : E.view.stable (ρ w.val + off.bv).toNat = some y) :
    (ρ x.val).toNat = y.toNat := by
  obtain ⟨a, hx, ha⟩ := Wexpand.word_at_sound hp g h
  rw [Wexpand.load_view hp hva hx hep (by rw [ha]; exact hs), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt y.toNat_lt]

set_option maxHeartbeats 1000000 in
/-- **`pre_header_is`**: some literal of the set makes the operand's header word `hdr`. -/
theorem pre_header_sound (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits} (hl : LitsTrue ρ pre)
    {w ep : Std.U32} {hdr : Std.U64}
    (h : certcheck_mach.path_check.pre_header_is ar pre w hdr ep = ok (true, ar1))
    (g : Wexpand.Grows ar1 T) :
    ∃ x : Std.U32, certcheck_mach.path_check.word_at ar1 x w (-2)#i64 ep = ok true ∧
      ρ x.val = BitVec.ofNat 64 hdr.val := by
  unfold certcheck_mach.path_check.pre_header_is at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨k, ar2⟩, hk, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨fd, hfd, h⟩ := h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  have hkv := (Wexpand.imm_val hp hov hk).2 g
  rw [← hkv]
  unfold certcheck_mach.path_check.pre_header_is_loop at hfd
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → ∃ x : Std.U32,
      certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧ ρ x.val = ρ k.val)
    (fun r => r = true → ∃ x : Std.U32,
      certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧ ρ x.val = ρ k.val)
    ?_ ?_ _ _ (by intro e; cases e) hfd rfl
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_mach.path_check.pre_header_is_loop.body at step
    first | simp only [uncurry_apply_pair] at step | dsimp only at step | skip
    split at step
    · split at step
      · simp at step
      · rename_i hfd0
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨⟨n, pol⟩, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨n1, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨found1, hf1, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨i2, -, step⟩ := step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        have hfd' : fd = false := by simpa using hfd0
        subst hfd'
        have hfound' : found1 = true := hfound
        subst hfound'
        cases n1 <;> try (simp at hf1; done)
        case SetCC c x q =>
          first | simp only [uncurry_apply_pair] at hf1 | dsimp only at hf1 | skip
          split at hf1
          · rename_i hq
            subst hq
            replace hf1 := (bind_eq_ok _ _ _).mp hf1; obtain ⟨b, hb, hf1⟩ := hf1
            split at hf1
            · rename_i hbt
              subst hbt
              exact ⟨x, hb, (Wexpand.says_eq_sound hp g hl hf1).1⟩
            · simp at hf1
          · simp at hf1
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_mach.path_check.pre_header_is_loop.body at step
    first | simp only [uncurry_apply_pair] at step | dsimp only at step | skip
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
      · replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

end Reads

/-! ## `hdr_arity_rule` -/

/-- What an accepted `hdr_arity_rule` decides: `is_tuple` of the operand, or one of the two tests
with a constant second operand, whose node is the `Int` read. -/
def HdrDecides (names : List String) (view : HeapView) (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (op : Std.U16) (b : Std.U32) (w : BitVec 64) (holds : Bool) : Prop :=
  (op.val = 112 ∧ ∀ va v, FullRepr view w va →
    BeamcProofs.SsaSym.evalOpX names 112 va none = some v → v = .bool holds) ∨
  ((op.val = 10 ∨ op.val = 11) ∧ ∃ n : Std.I64, T.nodes.val[b.val]? = some (.Int n) ∧
    ∀ va v, FullRepr view w va →
      BeamcProofs.SsaSym.evalOpX names op.val va (some (.int n.val)) = some v → v = .bool holds)

/-- The header test's false side of `is_tagged_tuple`, with the field: what the rule's last `&&`
chain needs. -/
theorem tagged_field_false {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits}
    {w ep lit x kn : Std.U32} {hdr : Std.U64} {pol bp field : Bool} {eq : Std.U8}
    (h : (if bp = true then do
        let (b, ar1) ← certcheck_mach.path_check.pre_header_is ar pre w hdr ep
        if b = true then
          if field = true then certcheck_mach.path_check.lit_says ar1 lit pol eq x kn false
          else ok (false, ar1)
        else ok (false, ar1)
      else ok (false, ar)) = ok (true, ar')) :
    Wexpand.Grows ar ar' ∧ field = true ∧
      ∃ a0, certcheck_mach.path_check.lit_says a0 lit pol eq x kn false = ok (true, ar') := by
  split at h
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, h1, h⟩ := h
    first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
    split at h
    · split at h
      · rename_i hf
        exact ⟨(grows_of_gtw (g := fun x => x.2) gtw_pre_header_is h1).trans
          (grows_of_gtw (g := fun x => x.2) gtw_lit_says h), hf, ar1, h⟩
      · simp at h
    · simp at h
  · simp at h

/-- The two cases of an `if` in a rule's body. `split` simplifies the whole body, past the step limit
on `hdr_arity_rule`; this only unifies. -/
theorem ite_eq_cases {α : Sort _} {c : Prop} {_ : Decidable c} {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬c ∧ b = r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [if_pos hc] at h; exact h⟩
  · exact .inr ⟨hc, by rw [if_neg hc] at h; exact h⟩

set_option maxHeartbeats 3000000 in
theorem hdr_arity_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits}
    {op : Std.U16} {w b lit ep : Std.U32} {pol holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.hdr_arity_rule ar pre op w b holds lit pol ep = ok (true, ar'))
    (hov : T.overflow = false) (small : T.nodes.val.length ≤ 4294967295)
    (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ) (hep : E.epoch = ep.val)
    (hva : Wexpand.ViewAgreesAll E) (hpre : LitsTrue ρ pre) (hlit : LitTrue ρ lit.val pol)
    (names : List String) : HdrDecides names E.view T op b (ρ w.val) holds := by
  have lt : ∀ n y, E.view.stable n = some y → n < 2 ^ 64 := fun n y => Wexpand.stable_lt hva
  unfold certcheck_mach.path_check.hdr_arity_rule at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
  cases o with
  | none => simp at h
  | some p =>
  obtain ⟨x, k⟩ := p
  first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨kn, ar1⟩, hkn, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eq, heq, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨k3, ar2⟩, hk3, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tag, ar3⟩, htag, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨boxed, ar4⟩, hbx, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bp, hbp, h⟩ := h
  first | simp only [uncurry_apply_pair] at hk3 htag hbx hbp h | dsimp only at hk3 htag hbx hbp h | skip
  -- growth of the rule's last steps, and what a passed literal test says
  have gl : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' b : Bool},
      certcheck_mach.path_check.lit_says a0 lit pol eq p q h' = ok (b, a1) →
      Wexpand.Grows a0 a1 := fun hl => grows_of_gtw (g := fun x => x.2) gtw_lit_says hl
  have litSays : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' : Bool},
      certcheck_mach.path_check.lit_says a0 lit pol eq p q h' = ok (true, a1) →
      Wexpand.Grows a1 T → ((ρ p.val = ρ q.val) ↔ h' = true) :=
    fun hl hg => lit_says_eq heq hl hov hg hp hlit
  -- the words the rule interned
  have words : Wexpand.Grows ar4 T → ρ kn.val = BitVec.ofNat 64 k.val ∧
      ρ boxed.val = 2#64 ∧ ρ tag.val = ρ w.val &&& 3#64 := by
    intro g4
    obtain ⟨gb, vb⟩ := Wexpand.imm_val hp hov hbx
    have g3 := gb.trans g4
    obtain ⟨gt, vt⟩ := and_word htag hp hov small
    have g2 := gt.trans g3
    obtain ⟨g3', v3⟩ := Wexpand.imm_val hp hov hk3
    have g1 := g3'.trans g2
    obtain ⟨-, vk⟩ := Wexpand.imm_val hp hov hkn
    have m3 : (abi.TAG_PRIMARY_MASK : Std.U64).val = 3 := by unfold abi.TAG_PRIMARY_MASK; rfl
    have m2 : (abi.TAG_PRIMARY_BOXED : Std.U64).val = 2 := by unfold abi.TAG_PRIMARY_BOXED; rfl
    refine ⟨vk g1, by rw [vb g4, m2], ?_⟩
    have := vt g3
    simp only [BeamcProofs.CertCheck.AddSound.aluW] at this
    rw [this, v3 g2, m3]
  have isBoxed : Wexpand.Grows ar4 T → bp = true → (ρ w.val).toNat % 4 = 2 := by
    rintro g4 rfl
    obtain ⟨-, hb, ht⟩ := words g4
    have e := (Wexpand.says_eq_sound hp g4 hpre hbp).1
    rw [ht, hb] at e
    exact (and3_iff _).mp e
  -- the two loads of the operand's object
  have rdHdr : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena} {z : Std.U32}, Wexpand.Grows a0 T →
      certcheck_mach.path_check.word_at a0 z w (-2)#i64 ep = ok true → ∀ {y : UInt64},
      E.view.stable (ρ w.val - 2#64).toNat = some y → (ρ z.val).toNat = y.toNat := by
    intro a0 z g0 hz y hy
    exact word_at_view hp hva g0 hep hz (by rw [add_m2]; exact hy)
  have kb : k.val < 2 ^ 64 := by have := k.hBounds; simpa using this
  have knat : ρ kn.val = BitVec.ofNat 64 k.val → ∀ {z : Std.U32},
      (ρ z.val = ρ kn.val ↔ (ρ z.val).toNat = k.val) := by
    intro e z
    rw [e, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt kb]
  replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · -- `test_arity`
    rename_i hop
    have hopv : op.val = 10 := by rw [hop]; unfold ssa_sym.ssa.OP_TEST_ARITY; rfl
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
    cases n <;> try (simp at h; done)
    case Int n1 =>
    first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
    replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · simp at h
    rename_i h0
    replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · simp at h
    rename_i h1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨whole, hwh, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n2, hn2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨shifted, hsh, h⟩ := h
    have n0 : 0 ≤ n1.val := by
      have z : (0#i64 : Std.I64).val = 0 := rfl
      have : ¬ n1.val < (0#i64 : Std.I64).val := fun e => h0 ((IScalar.lt_equiv _ _).mpr e)
      omega
    have nlt : n1.val < 2 ^ 30 := by
      have z : (1073741824#i64 : Std.I64).val = 1073741824 := by first | rfl | simp
      have : ¬ (1073741824#i64 : Std.I64).val ≤ n1.val := fun e => h1 ((IScalar.le_equiv _ _).mpr e)
      omega
    have hc := BeamcProofs.RouteB.Checker.AllocWord.i64_u64_val n1 n0
    obtain ⟨hor, L⟩ : (whole = true ∨ shifted = true) ∧
        certcheck_mach.path_check.lit_says ar4 lit pol eq x kn holds = ok (true, ar') := by
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · rename_i e; exact ⟨.inl e, h⟩
      · replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · rename_i e; exact ⟨.inr e, h⟩
        · simp at h
    have g4 := (gl L).trans g
    obtain ⟨vk, -, -⟩ := words g4
    have eqv := litSays L g
    rw [knat vk] at eqv
    refine .inr ⟨.inl hopv, n1,
      Wexpand.prefix_get g4.1 (BeamcProofs.CertCheck.ArenaOk.get_ok hn), ?_⟩
    intro va v ra hev
    rw [hopv, show BeamcProofs.SsaSym.evalOpX names 10 va (some (.int n1.val)) =
      BeamcProofs.SsaSym.ext10 va (some (.int n1.val)) from rfl] at hev
    cases va with
    | tuple es =>
      simp only [BeamcProofs.SsaSym.ext10, if_pos n0, Option.some.injEq] at hev
      subst hev
      obtain ⟨-, hlen, ⟨y, hy, hyv⟩, -⟩ := tuple_words ra lt
      have key : ((ρ x.val).toNat = k.val) ↔ es.length = n1.val.toNat := by
        rcases hor with rfl | rfl
        · split at hwh
          · rename_i hbt
            subst hbt
            replace hwh := (bind_eq_ok _ _ _).mp hwh; obtain ⟨i, hi, hwh⟩ := hwh
            replace hwh := (bind_eq_ok _ _ _).mp hwh; obtain ⟨i1, hi1, hwh⟩ := hwh
            replace hwh := (bind_eq_ok _ _ _).mp hwh; obtain ⟨i2, hi2, hwh⟩ := hwh
            simp only [lift] at hi; ok_inj hi; subst hi
            have ek : k = i2 := of_decide_eq_true (Result.ok_injective hwh)
            have hv := tuple_header_val hi1 hi2 (by rw [hc]; omega)
            rw [rdHdr g4 hb1 hy, hyv, ek, hv, hc]
            omega
          · simp at hwh
        · cases n2 <;> try (simp at hsh; done)
          case Shift c hw i =>
          first | simp only [uncurry_apply_pair] at hsh | dsimp only at hsh | skip
          split at hsh
          · rw [Wexpand.shr_code] at hsh
            simp only [bind_ok] at hsh
            split at hsh
            · rename_i hcc
              replace hsh := (bind_eq_ok _ _ _).mp hsh; obtain ⟨b2, hb2, hsh⟩ := hsh
              split at hsh
              · rename_i hbt
                subst hbt
                replace hsh := (bind_eq_ok _ _ _).mp hsh; obtain ⟨i2, hi2, hsh⟩ := hsh
                simp only [lift] at hi2; ok_inj hi2; subst hi2
                have ek := of_decide_eq_true (Result.ok_injective hsh)
                have hs := hp.shift _ _ _ _ .Shr
                  (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn2) g4 rfl)
                  (by rw [hcc]; rfl)
                simp only [u, shiftVal] at hs
                have hs' : (ρ x.val).toNat = (ρ hw.val).toNat / 2 ^ 6 := by
                  rw [hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
                rw [hs', rdHdr g4 hb2 hy, hyv, ek, hc]
                omega
              · simp at hsh
            · simp at hsh
          · simp at hsh
      have fin : es.length = n1.val.toNat ↔ holds = true := key.symm.trans eqv
      congr 1
      cases holds
      · simpa using fin
      · simpa using fin
    | _ => simp [BeamcProofs.SsaSym.ext10] at hev
  · rename_i hop10
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
    have hiv : i.val = 112 := by
      have c : (ssa_sym.ssa.OP_TYPE_TEST : Std.U16).val = 100 := by
        unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
      rw [add16_val hi, c]; rfl
    replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · -- `is_tuple`, true
      rename_i hop
      have hopv : op.val = 112 := by rw [hop, hiv]
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      swap
      · simp at h
      rename_i hh
      subst hh
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      swap
      · simp at h
      rename_i hb
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      swap
      · simp at h
      rename_i hbt
      subst hbt
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
      simp only [lift] at hi1; ok_inj hi1; subst hi1
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      swap
      · simp at h
      rename_i h63
      have g4 := (gl h).trans g
      obtain ⟨vk, -, -⟩ := words g4
      have exk := (knat vk).mp ((litSays h g).mpr rfl)
      have hk0 : k.val % 64 = 0 := by
        have := congrArg UScalar.val h63
        rw [UScalar.val_and, show (63#u64 : Std.U64).val = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod] at this
        simpa using this
      refine .inl ⟨hopv, fun va v ra hev => ?_⟩
      obtain ⟨y, hy, ht⟩ := tuple_of_header ra lt (isBoxed g4 hb)
      obtain ⟨es, rfl, -⟩ := ht (by rw [← rdHdr g4 hb1 hy, exk]; exact hk0)
      obtain ⟨-, r, htt, rfl⟩ := evalOpX_tt (by omega) (by omega) hev
      have : some true = some r := htt
      rw [← Option.some.inj this]
    · rename_i hop112
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      swap
      · simp at h
      -- `is_tagged_tuple`
      rename_i hop
      have hopv : op.val = 11 := by rw [hop]; unfold ssa_sym.ssa.OP_IS_TAGGED_TUPLE; rfl
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
      cases n <;> try (simp at h; done)
      case Int p1 =>
      first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨p2, hp2, h⟩ := h
      simp only [lift] at hp2; ok_inj hp2; subst hp2
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨arity, harity, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨atom, hatom, h⟩ := h
      simp only [lift] at hatom; ok_inj hatom
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · simp at h
      rename_i hne
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · simp at h
      rename_i hal
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · simp at h
      rename_i hatl
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨hdr, hhdr, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨field, hfield, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨header, hheader, h⟩ := h
      -- the operand's arity and atom
      have av : arity.val = (BeamcProofs.SsaSym.unpackTag p1.val).1 := by
        rw [ushr32_val harity, hcast_unpack]; rfl
      have tv : atom.val = (BeamcProofs.SsaSym.unpackTag p1.val).2 := by
        rw [← hatom, and32_val, hcast_unpack]; rfl
      have a0 : arity.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e)
      have alt : arity.val < 2 ^ 24 := by
        have z : (16777216#u64 : Std.U64).val = 16777216 := rfl
        have : ¬ (16777216#u64 : Std.U64).val ≤ arity.val :=
          fun e => hal ((UScalar.le_equiv _ _).mpr e)
        omega
      have tlt : atom.val < 2 ^ 24 := by
        have z : (16777216#u64 : Std.U64).val = 16777216 := rfl
        have : ¬ (16777216#u64 : Std.U64).val ≤ atom.val :=
          fun e => hatl ((UScalar.le_equiv _ _).mpr e)
        omega
      have hhv := tuple_header_val hi1 hhdr (by omega)
      have fieldIs : field = true → certcheck_mach.path_check.word_at ar4 x w 6#i64 ep = ok true ∧
          k.val = atom.val * 64 + 11 := by
        rintro rfl
        split at hfield
        · rename_i hbt
          subst hbt
          replace hfield := (bind_eq_ok _ _ _).mp hfield; obtain ⟨i2, hi2, hfield⟩ := hfield
          replace hfield := (bind_eq_ok _ _ _).mp hfield; obtain ⟨i3, hi3, hfield⟩ := hfield
          simp only [lift] at hi2; ok_inj hi2; subst hi2
          have ek : k = i3 := of_decide_eq_true (Result.ok_injective hfield)
          have c32 : (UScalar.cast .U32 atom).val = atom.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
          exact ⟨hb1, by rw [ek, encode_atom_val hi3, c32]⟩
        · simp at hfield
      have headerIs : header = true → certcheck_mach.path_check.word_at ar4 x w (-2)#i64 ep = ok true ∧
          k.val = arity.val * 64 := by
        rintro rfl
        split at hheader
        · rename_i hbt
          subst hbt
          have ek : k = hdr := of_decide_eq_true (Result.ok_injective hheader)
          exact ⟨hb2, by rw [ek, hhv]⟩
        · simp at hheader
      -- what a tagged tuple of this shape has at the two words
      have shape : ∀ rest, FullRepr E.view (ρ w.val) (.tuple (.atom atom.val :: rest)) →
          rest.length + 1 = arity.val → (ρ w.val).toNat % 4 = 2 ∧
          (∃ y, E.view.stable (ρ w.val - 2#64).toNat = some y ∧ y.toNat = arity.val * 64) ∧
          ∃ y, E.view.stable (ρ w.val + Std.I64.bv 6#i64).toNat = some y ∧
            y.toNat = atom.val * 64 + 11 := by
        intro rest ra hl
        obtain ⟨hb, -, ⟨y, hy, hyv⟩, hf⟩ := tuple_words ra lt
        obtain ⟨z, hz, rz⟩ := hf _ _ rfl
        have ez := (atom_word_iff rz atom.val).mp rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.toNat_lt] at ez
        exact ⟨hb, ⟨y, hy, by rw [hyv, List.length_cons, hl]⟩, z, hz, ez⟩
      -- the source test, from the verdict on such a tuple
      have done : Wexpand.Grows ar4 T →
          (∀ va r, FullRepr E.view (ρ w.val) va →
            (r = true ↔ ∃ rest, va = .tuple (.atom atom.val :: rest) ∧ rest.length + 1 = arity.val) →
            r = holds) → HdrDecides names E.view T op b (ρ w.val) holds := by
        intro g4 verdict
        refine .inr ⟨.inr hopv, p1,
          Wexpand.prefix_get g4.1 (BeamcProofs.CertCheck.ArenaOk.get_ok hn), ?_⟩
        intro va v ra hev
        rw [hopv, show BeamcProofs.SsaSym.evalOpX names 11 va (some (.int p1.val)) =
          BeamcProofs.SsaSym.ext11 va (some (.int p1.val)) from rfl] at hev
        simp only [BeamcProofs.SsaSym.ext11, Option.map_eq_some_iff] at hev
        obtain ⟨r, hr, rfl⟩ := hev
        rw [← av, ← tv] at hr
        rw [verdict va r ra (check_tagged hr)]
      have fieldF : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena}, Wexpand.Grows ar4 T → field = true →
          certcheck_mach.path_check.lit_says a0 lit pol eq x kn false = ok (true, ar') →
          ∀ rest, FullRepr E.view (ρ w.val) (.tuple (.atom atom.val :: rest)) →
            rest.length + 1 = arity.val → False := by
        intro a0 g4 hf L rest ra hl
        obtain ⟨-, -, z, hz, ez⟩ := shape rest ra hl
        obtain ⟨hw6, hk⟩ := fieldIs hf
        have e := (knat (words g4).1 (z := x)).mpr
          (by rw [word_at_view hp hva g4 hep hw6 hz, ez, hk])
        cases (litSays L g).mp e
      replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · -- true
        rename_i hh
        subst hh
        replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        swap
        · simp at h
        rename_i hb
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar5⟩, h3, h⟩ := h
        first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
        replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        swap
        · simp at h
        rename_i hb3
        subst hb3
        replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        swap
        · simp at h
        rename_i hf
        have g5 := (gl h).trans g
        have g4 := (grows_of_gtw (g := fun x => x.2) gtw_pre_header_is h3).trans g5
        obtain ⟨hw6, hk⟩ := fieldIs hf
        have exk := (knat (words g4).1).mp ((litSays h g).mpr rfl)
        obtain ⟨z, hz, ez⟩ := pre_header_sound hp hov hpre h3 g5
        have ezn : (ρ z.val).toNat = arity.val * 64 := by
          rw [ez, BitVec.toNat_ofNat, hhv]; exact Nat.mod_eq_of_lt (by omega)
        refine done g4 fun va r ra hr => hr.mpr ?_
        obtain ⟨y, hy, ht⟩ := tuple_of_header ra lt (isBoxed g4 hb)
        have ey : y.toNat = arity.val * 64 := by rw [← rdHdr g5 hz hy, ezn]
        obtain ⟨es, rfl, hes⟩ := ht (by omega)
        cases es with
        | nil => simp only [List.length_nil] at hes; omega
        | cons e rest =>
          obtain ⟨-, -, -, hfe⟩ := tuple_words ra lt
          obtain ⟨q, hq, rq⟩ := hfe _ _ rfl
          have eq6 := word_at_view hp hva g4 hep hw6 hq
          have ea : e = .atom atom.val := (atom_word_iff rq _).mpr (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q.toNat_lt, ← eq6, exk, hk])
          rw [List.length_cons] at hes
          exact ⟨rest, by rw [ea], by omega⟩
      · -- false
        rename_i hh
        have hh' : holds = false := by simpa using hh
        subst hh'
        have close : Wexpand.Grows ar4 T →
            (∀ rest, FullRepr E.view (ρ w.val) (.tuple (.atom atom.val :: rest)) →
              rest.length + 1 = arity.val → False) →
            HdrDecides names E.view T op b (ρ w.val) false := fun g4 no =>
          done g4 fun va r ra hr => by
            cases r
            · rfl
            · obtain ⟨rest, rfl, hl⟩ := hr.mp rfl
              exact (no rest ra hl).elim
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar5⟩, h3, h⟩ := h
        first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
        have g45 := gl h3
        replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · -- not boxed
          rename_i hb3
          subst hb3
          ok_inj h
          obtain ⟨-, rfl⟩ := h
          have g4 := g45.trans g
          refine close g4 fun rest ra hl => ?_
          obtain ⟨-, vb, vt⟩ := words g4
          have e : ρ tag.val = ρ boxed.val := by
            rw [vb, vt]; exact (and3_iff _).mpr (shape rest ra hl).1
          cases (litSays h3 g).mp e
        replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
          · -- the header differs
            rename_i hhd
            replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b4, ar6⟩, h4, h⟩ := h
            first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
            have g56 := gl h4
            replace h := ite_eq_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
            · rename_i hb4
              subst hb4
              ok_inj h
              obtain ⟨-, rfl⟩ := h
              have g4 := g45.trans (g56.trans g)
              refine close g4 fun rest ra hl => ?_
              obtain ⟨-, ⟨y, hy, hyv⟩, -⟩ := shape rest ra hl
              obtain ⟨hw2, hk⟩ := headerIs hhd
              have e := (knat (words g4).1 (z := x)).mpr (by rw [rdHdr g4 hw2 hy, hyv, hk])
              cases (litSays h4 g).mp e
            · obtain ⟨g6, hf, _, L⟩ := tagged_field_false h
              have g4 := g45.trans (g56.trans (g6.trans g))
              exact close g4 (fieldF g4 hf L)
          · obtain ⟨g6, hf, _, L⟩ := tagged_field_false h
            have g4 := g45.trans (g6.trans g)
            exact close g4 (fieldF g4 hf L)
        · obtain ⟨g6, hf, _, L⟩ := tagged_field_false h
          have g4 := g45.trans (g6.trans g)
          exact close g4 (fieldF g4 hf L)

/-! ## The rule -/

theorem codes26 :
    ((26#u16 = 1#u16) = False) ∧ ((26#u16 = 6#u16) = False) ∧ ((26#u16 = 11#u16) = False) ∧
    ((26#u16 = 18#u16) = False) ∧ ((26#u16 = 20#u16) = False) ∧ ((26#u16 = 23#u16) = False) ∧
    ((26#u16 = 27#u16) = False) ∧ ((26#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

/-- **A type-test decision node**: its value is the test's on the operand's. -/
theorem cond_op1 {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} {E : WEnv}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (vs : ValSem f V T E) {cond a b : Std.U32} {op : Std.U16}
    (hget : T.nodes.val[cond.val]? = some (.Op op a b)) (h1 : 100 ≤ op.val) (h2 : op.val < 200)
    (hsome : (E.valNode cond.val).isSome) :
    ∃ va v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V a.val = some va ∧
      BeamcProofs.SsaSym.evalOpX V.names op.val va none = some v ∧
      E.valNode cond.val = some (BeamcProofs.SsaSym.valLane v, v) ∧
      BeamcProofs.SsaSym.LaneFits (some .Term)
        (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) a.val) := by
  have hT := absArena_op hget (by omega)
  obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
  have hd := (hden (by rintro ⟨o, a', b', e⟩; rw [hget] at e; cases e)).resolve_right fun ⟨_, _, h⟩ => by
    rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget] at e; cases e)
  obtain ⟨va, hva, hcase⟩ := denote_op_some hT hd
  have hev : BeamcProofs.SsaSym.evalOpX V.names op.val va none = some v := by
    rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
    · exact he
    · exact absurd (evalOpX_tt h1 h2 he).1 (by simp)
  obtain ⟨ins, out, hs, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
  have hsig : BeamcProofs.SsaSym.opSig op.val = some ([some .Term], .Bool) := by
    unfold BeamcProofs.SsaSym.opSig; rw [if_pos ⟨h1, h2⟩]
  rw [hsig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨va, v, hva, hev, by rw [hv, ht], hm.1⟩

/-- An operation code with the `Fails` bit is none of the rule's. -/
theorem hdrDecides_fails {names : List String} {view : HeapView}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {op : Std.U16} {b : Std.U32} {w : BitVec 64} {holds : Bool}
    (h : HdrDecides names view T (op ||| 32768#u16) b w holds) : False := by
  have hlt : (op ||| 32768#u16).val < 32768 := by
    rcases h with ⟨e, -⟩ | ⟨e | e, -⟩ <;> omega
  exact or_hi_ne (x := op) (k := op ||| 32768#u16) hlt rfl

set_option maxHeartbeats 2000000 in
/-- **`W_HDR_ARITY`**: a tuple test from the operand's header word, its boxed tag and its first
field. -/
theorem rule_sound_W_HDR_ARITY {Side : SideT} (hwx : WexpandSoundThm Side) :
    RuleSoundRun Side certcheck_word.W_HDR_ARITY RunFacts := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hin hp hep vs hpre hlits hlit
    hsome hll hpl hsl hawf hsP hsQ facts
  obtain ⟨lo, top, hyo, hol⟩ := facts.view
  have hview := Wexpand.viewAgreesAll_of hyo hol
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  obtain ⟨n1, n6, n11, n18, n20, n23, n27, n28⟩ := codes26
  rw [c26] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n1, n6, n11, n18, n20, n23, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((26#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((26#u16 : Std.U16) = 30#u16) = False),
    (eq_false (by decide) : ((26#u16 : Std.U16) = 31#u16) = False),
    if_false, ite_false, ↓reduceIte] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n with
  | Op op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, -, h⟩ := rule_gate h
    have hr := rule_ret h
    have g2 : Wexpand.Grows ar2 ar' := grows_of_gtw (g := fun x => x.2) gtw_hdr_arity_rule hr
    have g1 : Wexpand.Grows ar1 ar' :=
      Wexpand.Grows.trans (second_grows (second_opnd hwb)) g2
    have g0 : Wexpand.Grows ar ar' :=
      Wexpand.Grows.trans (Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwa) g1
    have hget' := prefix_get g0.1 hget
    have repr := fun {va} fa (hva : BeamcProofs.SsaSym.denote _ V a.val = some va) =>
      opnd_repr hwx hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
        (alive_deref (facts.alive alv halv)) hwa hwa0 g1 fa hva
    rcases hdr_arity_decides hr hov hawf.2 (Wexpand.Grows.refl _) hp hep hview hpre hlit V.names with
      ⟨hop, dec⟩ | ⟨hop, n, hnb, dec⟩
    · obtain ⟨va, v, hva, hev, hcv, fa⟩ := cond_op1 vs hget' (by omega) (by omega) hsome
      rw [hop] at hev
      exact condIs_of hcv (dec va v (repr fa hva) hev)
    · have hbne : b ≠ ssa_sym.sym.NONE := by
        rintro rfl
        have := (List.getElem?_eq_some_iff.mp hnb).1
        have e : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by
          unfold ssa_sym.sym.NONE; first | rfl | decide
        have := hawf.2
        omega
      have hsig : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
        rcases hop with e | e <;> rw [e] <;> rfl
      obtain ⟨va, vb, v, hva, hvb, hev, hcv, fa, -⟩ :=
        cond_op2 vs hget' (by omega) hsig hbne hsome
      have hb : vb = .int n.val := by
        have hA : (BeamcProofs.SsaSym.Ext.absArena ar')[b.val]? = some (.int n.val) := by
          rw [BeamcProofs.SsaSym.Ext.absArena_get, hnb]; rfl
        rw [BeamcProofs.SsaSym.denote.eq_def, hA] at hvb
        exact (Option.some.inj hvb).symm
      subst hb
      exact condIs_of hcv (dec va v (repr fa hva) hev)
  | Fails op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨op1, hop1, h⟩ := h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨-, -, h⟩ := rule_gate h
    exact (hdrDecides_fails (hdr_arity_decides (rule_ret h) hov hawf.2 (Wexpand.Grows.refl _) hp hep
      hview hpre hlit V.names)).elim
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
