import BeamcProofs.RouteB.Checker.HdrArity

/-! # `W_HDR_ARITY` (rule 9, B3): the rule

`hdr_words` (the word level) plus the tuple representation: an accepted `hdr_arity_rule` makes the
literal's verdict the value of `TEST_ARITY` / `is_tuple` / `IS_TAGGED_TUPLE`.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section IntRow

variable {T : Arena}

set_option maxHeartbeats 2000000 in
/-- `wexpand` of an `Int` node gives an `Imm` (its fixnum word) or `NONE`. -/
theorem wexpand_int (hovT : T.overflow = false) {ar ar1 : Arena} {lits : certcheck_word.Lits}
    {n ep wn : U32} {work work1 : U64}
    (h : certcheck_word.wexpand ar lits n ep work = ok (wn, ar1, work1))
    (hwn : wn ≠ ssa_sym.sym.NONE) (hg : Grows ar1 T) {c : I64}
    (hn : T.nodes.val[n.val]? = some (.Int c)) : ∃ k, T.nodes.val[wn.val]? = some (.Imm k) := by
  have := (wexpand_sound_of (lits := lits) (epoch := ep)
    (Good := fun ar x r => Grows ar T → ∀ c, T.nodes.val[x.val]? = some (.Int c) →
      ∃ k, T.nodes.val[r.val]? = some (.Imm k))
    (fun _ _ _ _ g G hg' => G (g.trans hg')) ?_ h).2 hwn hg c hn
  · exact this
  intro ar memo top r ar' hrow
  refine ⟨row_grows hrow, fun hr _ _ hg c hc => ?_⟩
  have g0 : Grows ar T := (row_grows hrow).trans hg
  unfold certcheck_word.row at hrow
  obtain ⟨n1, hn1, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
  have hnn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  rw [node_in_T hnn g0] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  dsimp only at hrow
  have imm_node : ∀ {k : U64}, ssa_sym.sym.Arena.imm ar k = ok (r, ar') →
      ∃ k, T.nodes.val[r.val]? = some (.Imm k) := by
    intro k hk
    unfold ssa_sym.sym.Arena.imm at hk
    obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hk
    rcases gr with gr | gr
    · rw [not_overflow_of_grows hg hovT] at gr; cases gr
    · exact ⟨k, node_in_T gr hg⟩
  obtain ⟨i, hi, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
  obtain ⟨i1, hi1, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
  split at hrow
  · split at hrow
    · obtain ⟨i2, hi2, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
      obtain ⟨i3, hi3, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
      obtain ⟨i4, hi4, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
      exact imm_node hrow
    · ok_inj hrow; exact absurd hrow.1.symm hr
  · ok_inj hrow; exact absurd hrow.1.symm hr

end IntRow

end BeamcProofs.RouteB.Cut.Wexpand

namespace BeamcProofs.RouteB.Cut.Word
open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

theorem codes26 :
    ((26#u16 = 1#u16) = False) ∧ ((26#u16 = 6#u16) = False) ∧ ((26#u16 = 11#u16) = False) ∧
    ((26#u16 = 18#u16) = False) ∧ ((26#u16 = 20#u16) = False) ∧ ((26#u16 = 23#u16) = False) ∧
    ((26#u16 = 27#u16) = False) ∧ ((26#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem ev10 {names : List String} {va : FullVal} {x : Option FullVal} {v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 10 va x = some v) :
    ∃ fs n, va = .tuple fs ∧ x = some (.int n) ∧ 0 ≤ n ∧ v = .bool (fs.length == n.toNat) := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  have e : BeamcProofs.SsaSym.opRow 10 va x = none := by cases x <;> rfl
  rw [e] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  change BeamcProofs.SsaSym.ext10 va x = some v at h
  unfold BeamcProofs.SsaSym.ext10 at h
  split at h
  · rename_i fs n
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      exact ⟨fs, n, rfl, rfl, hn, h.symm⟩
    · cases h
  · cases h

theorem ev11 {names : List String} {va : FullVal} {x : Option FullVal} {v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 11 va x = some v) :
    ∃ w b, x = some (.int w) ∧
      TypeTest.check (.taggedTuple (BeamcProofs.SsaSym.unpackTag w).1
        (BeamcProofs.SsaSym.unpackTag w).2) [va] = some b ∧ v = .bool b := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  have e : BeamcProofs.SsaSym.opRow 11 va x = none := by cases x <;> rfl
  rw [e] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  change BeamcProofs.SsaSym.ext11 va x = some v at h
  unfold BeamcProofs.SsaSym.ext11 at h
  split at h
  · rename_i w
    cases hc : TypeTest.check (.taggedTuple (BeamcProofs.SsaSym.unpackTag w).1
        (BeamcProofs.SsaSym.unpackTag w).2) [va] with
    | none => rw [hc] at h; cases h
    | some b =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨w, b, rfl, hc, h.symm⟩
  · cases h

theorem hdr_fin {R : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work2 work' : Std.U64}
    (h : (do
          let (b1, ar3) ← R
          ok (b1, ar3, work2) : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64))
        = ok (true, ar', work')) : R = ok (true, ar') := by
  obtain ⟨⟨b1, ar3⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (b1, ar3, work2) = ok (true, ar', work') at h
  ok_inj h
  obtain ⟨rfl, rfl, -⟩ := h
  exact hs

theorem denote_int {T : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env} {b : Std.U32}
    {c : Std.I64} (h : T.nodes.val[b.val]? = some (.Int c)) :
    BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V b.val = some (.int c.val) := by
  rw [BeamcProofs.SsaSym.denote.eq_def, BeamcProofs.SsaSym.Ext.absArena_get, h]
  rfl

theorem ne_none_of_node {T : BeamcCore.Opt.ssa_sym.sym.Arena}
    (small : T.nodes.val.length ≤ 4294967295) {b : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : T.nodes.val[b.val]? = some n) : b ≠ ssa_sym.sym.NONE := by
  intro e
  have hl := (List.getElem?_eq_some_iff.mp h).1
  rw [e, Wexpand.none_val] at hl
  omega

theorem bool_of_iff {a h : Bool} (e : a = true ↔ h = true) : a = h := by
  cases a <;> cases h <;> simp_all

set_option maxHeartbeats 16000000 in
/-- **`W_HDR_ARITY`**: `TEST_ARITY` / `is_tuple` / `IS_TAGGED_TUPLE` is the literal's verdict on the
header (and first field) words, read through the agreeing view (per-run `TypeSetRun`). -/
theorem rule_sound_W_HDR_ARITY (hprem : Wexpand.WexpandPremises) (hvl : VlkLive) :
    RuleSoundIf certcheck_word.W_HDR_ARITY TypeSetRun := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hrun
  have hwx := Wexpand.wexpandSoundThm_of hprem
  obtain ⟨small, -, -, -, -⟩ := hprem f V E ρ ar' pre ep hov hp hep vs hpre
  obtain ⟨lo, top, hyo, hol⟩ := hrun
  have hview := Wexpand.viewAgreesAll_of hyo hol
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n18, n20, n23, n27, n28⟩ := codes26
  rw [c26] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, n1, n6, n11, n18, n20, n23, n27, n28,
    if_false, ite_false, ↓reduceIte, if_true] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  cases n with
  | Op op a b =>
    simp only at h
    obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hb2 := second_opnd hwb
    have g12 := second_grows hb2
    have p1 := hfr _ _ _ _ _ _ _ _ hwa
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hwa0
    have key : certcheck_mach.path_check.value_leaves_kept ar2 a b wa wb = ok true ∧
        certcheck_mach.path_check.hdr_arity_rule ar2 pre op wa b holds lit pol ep = ok (true, ar') := by
      split at h
      all_goals first
        | exact ⟨vk_true h, hdr_fin (vk_ok h)⟩
        | (split at h <;> first | (ok_inj h; exact h.1.elim) | exact ⟨vk_true h, hdr_fin (vk_ok h)⟩)
    obtain ⟨hvk, hr⟩ := key
    obtain ⟨g2, hlive, h10, h112, h11, hnone⟩ :=
      Wexpand.hdr_words hp small hov hpre hlit hr (Wexpand.Grows.refl _)
    have hget' := prefix_get (p1.1.trans (g12.1.trans g2.1)) hget
    have hop3 : op.val = 10 ∨ op.val = 112 ∨ op.val = 11 := by
      by_contra hc
      simp only [not_or] at hc
      exact hnone hc.1 hc.2.1 hc.2.2
    have h14 : op.val ≠ 14 := by omega
    have hT := absArena_op hget' h14
    obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
    have hd := hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)
    obtain ⟨va, hva, hcase⟩ := denote_op_some hT hd
    obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
    have o2 := no_ovf_back g2.2 hov
    have o1 := no_ovf_back g12.2 o2
    have WX := hwx f V E ρ ar' ps.lits ep hov hp hep vs hlits
    have lwa := hlive hll hpl
    -- the second operand's word: an `Int`'s `Imm`, or `NONE`
    have wbl_int : ∀ c : Std.I64, ar'.nodes.val[b.val]? = some (.Int c) →
        wb ≠ ssa_sym.sym.NONE → LiveSub E ar' wb := by
      intro c hbT hwbn
      rcases hb2 with ⟨-, -, e⟩ | ⟨-, w3, hwbx⟩
      · exact absurd e hwbn
      obtain ⟨k, hk⟩ := Wexpand.wexpand_int hov hwbx hwbn g2 hbT
      exact LiveSub.leaf (by rw [Wexpand.wArena_get, hk]; rfl) rfl rfl
    have fin : ∀ bb : Bool, v = .bool bb → bb = holds → CondIs E cond.val holds := by
      intro bb hvb hbh
      subst hvb; subst hbh
      simp only [BeamcProofs.SsaSym.valLane] at ht
      subst ht
      exact hv
    rcases hop3 with h10' | h112' | h11'
    · ---------------------------------------------------------------- TEST_ARITY
      obtain ⟨c, hbT, h0, h1, x, kv, hiff, hpath⟩ := h10 h10'
      have hbne := ne_none_of_node small hbT
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
        rw [h10']; rfl
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, -⟩ := hm
      have lv := hvl E ar' ar2 a b wa wb cond.val hvk g2.1 hawf (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 lwa (wbl_int c hbT)
      rcases hcase with ⟨hbn, he⟩ | ⟨-, vb, hvb, he⟩
      · exact absurd (UScalar.eq_of_val_eq (by rw [hbn, BeamcProofs.SsaSym.Ext.none_val])) hbne
      rw [h10'] at he
      obtain ⟨fs, nn, rfl, hx, hn0, rfl⟩ := ev10 he
      simp only [Option.some.injEq] at hx
      subst hx
      rw [denote_int hbT] at hvb
      simp only [Option.some.injEq, FullVal.int.injEq] at hvb
      subst hvb
      have la := lane_of vs fa hva
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g2.1) o1 lv.1 _ hva
      rw [la] at ra
      simp only [LaneRepr] at ra
      refine fin _ rfl (bool_of_iff ?_)
      rw [beq_iff_eq, ← hiff]
      have hc64 : c.val.toNat * 64 < 2 ^ 64 := by omega
      rcases hpath with ⟨hload, rfl⟩ | ⟨hh, hload, hsh, rfl⟩
      · obtain ⟨hx, p, -, -, -, hlen, -⟩ := Wexpand.tuple_header_load hp hview hep hload ra
        rw [hx, Wexpand.ofNat64_inj (by omega) hc64]
        omega
      · obtain ⟨hx, p, -, -, -, hlen, -⟩ := Wexpand.tuple_header_load hp hview hep hload ra
        rw [hsh, hx]
        have e6 : BitVec.ofNat 64 (fs.length * 64) >>> 6 = BitVec.ofNat 64 fs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
          omega
        rw [e6, Wexpand.ofNat64_inj (by omega) (by omega)]
    · ---------------------------------------------------------------- TYPE_TEST + 12 (`is_tuple`)
      obtain ⟨hh1, hbox, x, hload, h63⟩ := h112 h112'
      subst hh1
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term], .Bool) := by
        rw [h112']; rfl
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, hbN⟩ := hm
      have lv := hvl E ar' ar2 a b wa wb cond.val hvk g2.1 hawf (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 lwa (fun e => absurd (wb_none hb2 hbN) e)
      have hev : BeamcProofs.SsaSym.evalOpX V.names op.val va none = some v := by
        rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
        · exact he
        · exact absurd (evalOpX_tt (by omega) (by omega) he).1 (by simp)
      obtain ⟨-, bb, htt, rfl⟩ := evalOpX_tt (by omega) (by omega) hev
      have la := lane_of vs fa hva
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g2.1) o1 lv.1 _ hva
      rw [la] at ra
      simp only [LaneRepr] at ra
      obtain ⟨st, arr, harr, hs, hk⟩ := Wexpand.word_mod4_of ra hbox
      have hst := Wexpand.boxedKind_lt hk
      have hx := Wexpand.boxed_header_load hp hview hep hload hs
      rw [makeHeader_toNat _ _ hst harr] at hx
      have hst0 : st = 0 := by
        rw [hx] at h63
        have := congrArg BitVec.toNat h63
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
        have h58 : (2 : Nat) ^ 58 = 288230376151711744 := by norm_num
        rw [h64] at this
        rw [h58] at harr
        rw [Nat.mod_eq_of_lt (by omega : arr * 64 + st < 18446744073709551616),
          Nat.mod_eq_of_lt (by norm_num : (63 : Nat) < 18446744073709551616),
          Nat.mod_eq_of_lt (by norm_num : (0 : Nat) < 18446744073709551616),
          show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
        omega
      subst hst0
      rcases hk with ⟨-, es, rfl⟩ | ⟨e, -⟩ | ⟨e | e, -⟩ | ⟨e | e | e, -⟩ <;>
        try (simp [hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin, hdrSubBin] at e)
      rw [h112'] at htt
      simp only [show (112 : Nat) - 100 = 12 from rfl, BeamcProofs.SsaSym.typeTestVal,
        Option.some.injEq] at htt
      exact fin _ rfl htt.symm
    · ---------------------------------------------------------------- IS_TAGGED_TUPLE
      obtain ⟨c, hbT, hA0, hA1, hT1, ht11, hf11⟩ := h11 h11'
      have hbne := ne_none_of_node small hbT
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
        rw [h11']; rfl
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, -⟩ := hm
      have lv := hvl E ar' ar2 a b wa wb cond.val hvk g2.1 hawf (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 lwa (wbl_int c hbT)
      rcases hcase with ⟨hbn, he⟩ | ⟨-, vb, hvb, he⟩
      · exact absurd (UScalar.eq_of_val_eq (by rw [hbn, BeamcProofs.SsaSym.Ext.none_val])) hbne
      rw [h11'] at he
      obtain ⟨w0, bb, hx, hchk, rfl⟩ := ev11 he
      simp only [Option.some.injEq] at hx
      subst hx
      rw [denote_int hbT] at hvb
      simp only [Option.some.injEq, FullVal.int.injEq] at hvb
      subst hvb
      have la := lane_of vs fa hva
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g2.1) o1 lv.1 _ hva
      rw [la] at ra
      simp only [LaneRepr] at ra
      have hunp : BeamcProofs.SsaSym.unpackTag c.val =
          ((c.val % 2 ^ 64).toNat / 2 ^ 32, (c.val % 2 ^ 64).toNat % 2 ^ 32) := rfl
      rw [hunp] at hchk
      generalize hAdef : (c.val % 2 ^ 64).toNat / 2 ^ 32 = A at hchk hA0 hA1 ht11 hf11
      generalize hTdef : (c.val % 2 ^ 64).toNat % 2 ^ 32 = At at hchk hT1 ht11 hf11
      -- the first field's word, for a tuple with a first element
      have fieldw : ∀ es : List FullVal, va = .tuple es → 0 < es.length → ∀ x : U32,
          Wexpand.LoadAt ar' ρ ep x wa 6#64 →
          ∃ e0 rest, ∃ w0 : UInt64, es = e0 :: rest ∧ ρ x.val = BitVec.ofNat 64 w0.toNat ∧
            FullRepr E.view (BitVec.ofNat 64 w0.toNat) e0 := by
        intro es hes hpos x hl
        subst hes
        obtain ⟨p, hw, -, -, -, -, hel⟩ := Wexpand.fullRepr_tuple_inv ra
        cases es with
        | nil => simp at hpos
        | cons e0 rest =>
          cases hel with
          | cons hs0 r0 _ =>
            obtain ⟨a1, hx, ha1⟩ := hl
            have hp8 : p + 8 < 2 ^ 64 := Wexpand.stable_lt hview hs0
            have ha1' : (ρ a1.val).toNat = p + 8 := by rw [ha1, hw]; exact Wexpand.tuple_addr_6 hp8
            exact ⟨e0, rest, _, rfl, Wexpand.load_view hp hview hx hep.symm (by rw [ha1']; exact hs0), r0⟩
      have tn : ∀ w0 : UInt64, (BitVec.ofNat 64 w0.toNat).toNat = w0.toNat := fun w0 => by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w0.toNat_lt
      have atom_of : ∀ (w0 : UInt64) (e0 : FullVal), FullRepr E.view (BitVec.ofNat 64 w0.toNat) e0 →
          w0.toNat = At * 64 + 11 → e0 = .atom At := by
        intro w0 e0 r0 hw0
        rcases BeamcProofs.Sim.ReprRules.TypeShape.classify r0 with ⟨_, -, e⟩ | ⟨id, -, rfl, e⟩ |
          ⟨-, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_, _, -, e⟩ | ⟨e, -⟩ <;> rw [tn, hw0] at e <;> try omega
        congr 1; omega
      have atom_w : ∀ (w0 : UInt64) (id : Nat), FullRepr E.view (BitVec.ofNat 64 w0.toNat) (.atom id) →
          w0.toNat = id * 64 + 11 := by
        intro w0 id r0
        rcases BeamcProofs.Sim.ReprRules.TypeShape.classify r0 with ⟨_, e, -⟩ | ⟨id', -, e, hw⟩ |
          ⟨e, -⟩ | ⟨_, _, -, e, -⟩ | ⟨_, _, e, -⟩ | ⟨-, _, _, -, -, hk⟩
        · cases e
        · simp only [FullVal.atom.injEq] at e; subst e; rw [← tn]; exact hw
        · cases e
        · cases e
        · cases e
        · rcases hk with ⟨-, _, e⟩ | ⟨-, _, e⟩ | ⟨-, _, e⟩ | ⟨-, _, e⟩ <;> cases e
      have hbb : bb = holds := by
        cases holds
        · rcases hf11 rfl with h1 | ⟨x, hl, hne⟩ | ⟨x, hl, hne⟩
          · by_cases htup : ∃ es, va = .tuple es
            · obtain ⟨es, rfl⟩ := htup; exact absurd (Wexpand.tuple_mod4 ra) h1
            · exact Wexpand.tagged_nontuple hchk (fun fs e => htup ⟨fs, e⟩)
          · by_cases htup : ∃ es, va = .tuple es
            · obtain ⟨es, rfl⟩ := htup
              obtain ⟨hx, -, -, -, -, hlen, -⟩ := Wexpand.tuple_header_load hp hview hep hl ra
              exact Wexpand.tagged_len_ne (fun e => hne (by rw [hx, e])) hchk
            · exact Wexpand.tagged_nontuple hchk (fun fs e => htup ⟨fs, e⟩)
          · by_cases htup : ∃ es, va = .tuple es
            · obtain ⟨es, rfl⟩ := htup
              by_cases hlenA : es.length = A
              · obtain ⟨e0, rest, w0, rfl, hx, r0⟩ := fieldw _ rfl (by omega) x hl
                refine Wexpand.tagged_head_ne (fun id rest' e => ?_) hchk
                simp only [List.cons.injEq] at e
                obtain ⟨rfl, -⟩ := e
                intro e; subst e
                exact hne (by rw [hx, atom_w w0 _ r0])
              · exact Wexpand.tagged_len_ne hlenA hchk
            · exact Wexpand.tagged_nontuple hchk (fun fs e => htup ⟨fs, e⟩)
        · obtain ⟨hbox, ⟨x', hl', hx'⟩, ⟨x, hl, hx⟩⟩ := ht11 rfl
          obtain ⟨st, arr, harr, hs, hk⟩ := Wexpand.word_mod4_of ra hbox
          have hst := Wexpand.boxedKind_lt hk
          have hxh := Wexpand.boxed_header_load hp hview hep hl' hs
          rw [makeHeader_toNat _ _ hst harr, hx'] at hxh
          rw [Wexpand.ofNat64_inj (by omega) (by omega)] at hxh
          have hst0 : st = 0 := by omega
          subst hst0
          rcases hk with ⟨-, es, rfl⟩ | ⟨e, -⟩ | ⟨e | e, -⟩ | ⟨e | e | e, -⟩ <;>
            try (simp [hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin, hdrSubBin] at e)
          obtain ⟨hxl, -, -, -, -, hlen, -⟩ := Wexpand.tuple_header_load hp hview hep hl' ra
          rw [hx', Wexpand.ofNat64_inj (by omega) (by omega)] at hxl
          have hlenA : es.length = A := by omega
          obtain ⟨e0, rest, w0, rfl, hxf, r0⟩ := fieldw _ rfl (by omega) x hl
          rw [hxf, Wexpand.ofNat64_inj w0.toNat_lt (by omega)] at hx
          have := atom_of w0 e0 r0 hx
          subst this
          exact Wexpand.tagged_true (by simp at hlenA; omega) hchk
      exact fin bb rfl hbb
  | Fails op a b =>
    simp only at h
    obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hop1; ok_inj hop1
    obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hbig : 200 ≤ op1.val := by
      rw [← hop1, UScalar.val_or]
      have : (32768#u16).val = 32768 := rfl
      rw [this]
      have t1 : Nat.testBit (op.val ||| 32768) 15 = true := by
        rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inr (by decide))
      exact le_trans (by decide) (Nat.ge_two_pow_of_testBit t1)
    have hfr := Wexpand.wexpandFrameThm
    have g12 := second_grows (second_opnd hwb)
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    have hr : certcheck_mach.path_check.hdr_arity_rule ar2 pre op1 wa b holds lit pol ep
        = ok (true, ar') := by
      split at h
      all_goals first
        | exact hdr_fin (vk_ok h)
        | (split at h <;> first | (ok_inj h; exact h.1.elim) | exact hdr_fin (vk_ok h))
    obtain ⟨small, -, -, -, -⟩ := hprem f V E ρ ar' pre ep hov hp hep vs hpre
    obtain ⟨-, -, -, -, -, hnone⟩ :=
      Wexpand.hdr_words (E := E) hp small hov hpre hlit hr (Wexpand.Grows.refl _)
    exact (hnone (by omega) (by omega) (by omega)).elim
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
