import BeamcProofs.CertCheck.Rebuild
import BeamcProofs.CertCheck.MemReadSem

/-!
# The memory read leaf (rule 5): `MemLeafOK`

`mem_read` on the substituted address: a found write gives the written word (8-byte read), no
write found gives the epoch's entry memory through `Load` (8 bytes) or the narrow-load `Opaque`
(`PathVal.loadNarrow`); in every case the result's word is the leaf's word at the step,
`R.mem.readSized (addr word) width`, because `R.mem` is the entry memory with the epoch's writes
(`HoldsM.mem`) and `disjoint` is sound (#1481: no region branch).
-/

namespace BeamcProofs.CertCheck.MemLeaf

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Rebuild
open BeamcProofs.CertCheck.SubstMemo (KidsDone)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- `MemReadSem.AddrVal` (on the extracted arena, `U32`-indexed) from a coherent valuation of an
extension of it. -/
theorem addrVal_of_pathVal {ar arF : Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (pre : ar.nodes.val <+: arF.nodes.val) (pv : PathVal (wArena arF) E ρ) :
    BeamcProofs.CertCheck.MemReadSem.AddrVal (fun x => ρ x.val) ar where
  add i b k c hi hk := by
    have h1 := pv.add i.val b k (BeamcProofs.CertCheck.PathValBridge.w_of
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi))
    have h2 := pv.imm k.val c (BeamcProofs.CertCheck.PathValBridge.w_of
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk))
    show ρ i.val = ρ b.val + c.bv
    rw [h1, show u k = k.val from rfl, h2, BeamcProofs.CertCheck.PathValBridge.ofNat_val]; rfl
  sub i b k c hi hk := by
    have h1 := pv.sub i.val b k (BeamcProofs.CertCheck.PathValBridge.w_of
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi))
    have h2 := pv.imm k.val c (BeamcProofs.CertCheck.PathValBridge.w_of
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk))
    show ρ i.val = ρ b.val - c.bv
    rw [h1, show u k = k.val from rfl, h2, BeamcProofs.CertCheck.PathValBridge.ofNat_val]; rfl

theorem w_plainN {ar : Arena} {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[i]? = some n) (hd : decodeLeaf n = none) :
    (wArena ar)[i]? = some (ofExtracted n) := w_plain hn hd

set_option maxHeartbeats 3000000 in
/-- **The memory leaf is sound.** -/
theorem memLeafOK (R : Reads) : MemLeafOK R := by
  intro ar ar1 st memo top a i x1 wd n hn ho hi hm
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
  have hwl : (wArena ar)[top.val]? = some (.InMem a ⟨BitVec.ofNat 8 wd.val⟩) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn']
    simp [ofExtractedLeaf, dec, BeamcProofs.CertCheck.LeafDecode.leafW]
  unfold certcheck_mach.mem_read at hm
  obtain ⟨bm, hbm, hm⟩ := (bind_eq_ok _ _ _).mp hm
  split at hm
  · -- a NIF bitmap word: refused (`NONE`, SEP-STATIC-FRESH; RC census lost 0)
    okc hm
    exact ⟨step_refl _, fun hr => absurd rfl hr⟩
  obtain ⟨rl, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
  split at hm
  · -- a word the runtime may have left in the address: refused (`NONE`, BITMAP-RT-LEAK)
    okc hm
    exact ⟨step_refl _, fun hr => absurd rfl hr⟩
  obtain ⟨out, dn, hloop, hm⟩ := bind2 hm
  -- the leaf's word at the step, for any final arena the read grew into
  have leafWord : ∀ (arF : Arena), BeamcProofs.CertCheck.AddSound.Grows ar arF →
      (∀ p ∈ memo.val, Good R ar st p.1 p.2) → KidsDone ar memo top →
      ∀ {Zn} E ρ φ, Coh Zn R arF st E ρ φ → MachTree (wArena arF) top.val →
      (wd.val = 1 ∨ wd.val = 2 ∨ wd.val = 4 ∨ wd.val = 8) ∧
      evalC (wArena arF) E ρ R top.val = R.mem.readSized (ρ i.val) wd.val := by
    intro arF gF hgood kd _ E ρ φ hc mt
    have pre := gF.1
    have hwF : (wArena arF)[top.val]? = some (.InMem a ⟨BitVec.ofNat 8 wd.val⟩) := by
      rw [wArena_getElem?_of_lt pre hlt, hwl]
    obtain ⟨w', hw', hal, hfp, hklt, hkmt⟩ := machTree_inv mt
    rw [hwF] at hw'
    cases hw'
    have bv8 : (⟨BitVec.ofNat 8 wd.val⟩ : U8).val = wd.val := by
      show (BitVec.ofNat 8 wd.val).toNat = wd.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    have hwd : wd.val = 1 ∨ wd.val = 2 ∨ wd.val = 4 ∨ wd.val = 8 := by
      have h' := of_decide_eq_true (show decide ((⟨BitVec.ofNat 8 wd.val⟩ : U8).val = 1 ∨
        (⟨BitVec.ofNat 8 wd.val⟩ : U8).val = 2 ∨ (⟨BitVec.ofNat 8 wd.val⟩ : U8).val = 4 ∨
        (⟨BitVec.ofNat 8 wd.val⟩ : U8).val = 8) = true from hal)
      rw [bv8] at h'
      exact h'
    have ha : a ∈ kidsW (.InMem a ⟨BitVec.ofNat 8 wd.val⟩) := by simp [kidsW]
    have nfa : isFlagsLeaf (wArena arF)[a.val]? = false := hfp a ha
    have topSmall : top.val < 4294967295 := by
      have h1 := hc.small
      have h2 : ar.nodes.val.length ≤ arF.nodes.val.length := pre.length_le
      omega
    have hane : a ≠ ssa_sym.sym.NONE := fun e => by
      have := hklt a ha; rw [e, none_val] at this; omega
    have hkids : certcheck_mach.children n =
        ok (Array.make 3#usize [a, ssa_sym.sym.NONE, ssa_sym.sym.NONE]) := by
      obtain ⟨k0, a0, b0, rfl⟩ : ∃ k0 a0 b0, n = .Opaque k0 a0 b0 := by
        cases n <;> simp_all [decodeLeaf]
      simp only [decodeLeaf] at dec
      split_ifs at dec with h1 h2 h3
      · simp [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW] at dec
      · simp [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW] at dec
      · simp only [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW, Option.some.injEq,
          WNode.InMem.injEq] at dec
        obtain ⟨rfl, -⟩ := dec
        have hb : b0 = ssa_sym.sym.NONE := by
          have e := none_val
          scalar_tac
        subst hb; rfl
      · simp at dec
    have ga := kid_good (k := 0) (by simp [Array.make]) hgood kd hn hkids hane hi
      (st1 := st) (step_of_grows gF)
    have wa := good_word ga (hkmt a ha) nfa hc
    refine ⟨hwd, ?_⟩
    unfold evalC
    simp only [evalW]
    rw [hwF]
    simp only [evalNode]
    rw [bv8]
    rw [show evalW (wArena arF) E ρ R top.val (u a) = ρ i.val by
      rw [wa, evalC]; exact evalW_stable (List.prefix_refl _) (hkmt a ha) _ (hklt a ha)]
  split at hm
  · -- a write found (or an alias: `NONE`)
    rename_i hdn
    okc hm
    refine ⟨step_refl _, fun hr hgood kd => ⟨hlt, fun mt {_} E ρ φ hc => ?_⟩⟩
    obtain ⟨hwd, hev⟩ := leafWord _ (BeamcProofs.CertCheck.AddSound.grows_refl _) hgood kd E ρ φ hc mt
    obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    have sem := BeamcProofs.CertCheck.MemReadSem.mem_read_sem_w
      (addrVal_of_pathVal (List.prefix_refl _) hc.pv)
      (BeamcProofs.CertCheck.Region.regionApart_of (List.prefix_refl _) hc.pv
        (addrVal_of_pathVal (List.prefix_refl _) hc.pv) hc.region.apart) hloop hc.mem8 hwd M (hc.hm.facts.2 M hM)
    obtain ⟨h8, hrd⟩ := sem.1 (by simpa using hdn) hr
    subst h8
    unfold GoodV
    rw [hwl, if_neg (by simp [isFlagsLeaf]), hev, hmem]
    exact hrd.symm
  · rename_i hdn
    obtain ⟨i1, hi1, hm⟩ := (bind_eq_ok _ _ _).mp hm
    obtain ⟨e, ar2, himm, hm⟩ := bind2 hm
    have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
    have hdnF : dn = false := by simpa using hdn
    split at hm
    · -- an 8-byte read of the entry memory: `Load`
      rename_i h8
      have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hm
      have g : BeamcProofs.CertCheck.AddSound.Grows ar ar1 :=
        ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
      refine ⟨step_of_grows g, fun hr hgood kd => ⟨lt_of_lt_of_le hlt g.1.length_le,
        fun mt {_} E ρ φ hc => ?_⟩⟩
      obtain ⟨hwd, hev⟩ := leafWord ar1 g hgood kd E ρ φ hc mt
      obtain ⟨M, hM, hmem⟩ := hc.hm.mem
      have sem := BeamcProofs.CertCheck.MemReadSem.mem_read_sem_w
        (addrVal_of_pathVal g.1 hc.pv)
        (BeamcProofs.CertCheck.Region.regionApart_of g.1 hc.pv (addrVal_of_pathVal g.1 hc.pv)
          hc.region.apart) hloop hc.mem8 hwd M (hc.hm.facts.2 M hM)
      have hrd := sem.2 hdnF
      obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hm
      have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
      simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
      subst h8
      unfold GoodV
      rw [wArena_getElem?_of_lt g.1 hlt, hwl, if_neg (by simp [isFlagsLeaf]), hev, hmem,
        hc.pv.load x1.val i st.epoch M hx hM]
      exact hrd.symm
    · -- a narrow read of the entry memory: `Opaque(OPQ_LOAD_NARROW + w, addr, Imm epoch)`
      rename_i hn8
      obtain ⟨i2, hi2, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨i3, hi3, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hm
      have g : BeamcProofs.CertCheck.AddSound.Grows ar ar1 :=
        ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
      refine ⟨step_of_grows g, fun hr hgood kd => ⟨lt_of_lt_of_le hlt g.1.length_le,
        fun mt {_} E ρ φ hc => ?_⟩⟩
      obtain ⟨hwd, hev⟩ := leafWord ar1 g hgood kd E ρ φ hc mt
      obtain ⟨M, hM, hmem⟩ := hc.hm.mem
      have sem := BeamcProofs.CertCheck.MemReadSem.mem_read_sem_w
        (addrVal_of_pathVal g.1 hc.pv)
        (BeamcProofs.CertCheck.Region.regionApart_of g.1 hc.pv (addrVal_of_pathVal g.1 hc.pv)
          hc.region.apart) hloop hc.mem8 hwd M (hc.hm.facts.2 M hM)
      have hrd := sem.2 hdnF
      have hi2v : i2.val = wd.val := by
        have e := Result.ok_injective hi2
        rw [← e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hi3v : i3.val = 279773184 + wd.val := by
        have := UScalar.add_equiv certcheck_mach.OPQ_LOAD_NARROW i2
        rw [hi3] at this
        simp [certcheck_mach.OPQ_LOAD_NARROW] at this
        omega
      have hi1v : i1.val = st.epoch.val := by
        have e := Result.ok_injective hi1
        rw [← e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hm
      have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
      have hx' : (wArena ar1)[x1.val]? = some (.Opaque i3 i e) := by
        rw [hx]
        simp only [ofExtractedLeaf, decodeLeaf]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rfl
      have he : (wArena ar1)[e.val]? = some (.Imm i1) := by
        unfold ssa_sym.sym.Arena.imm at himm
        obtain ⟨-, -, hn1⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok himm
        have ho2 : ar2.overflow = false := by
          cases e2 : ar2.overflow
          · rfl
          · have := g2.2 e2; rw [hc.noOvf] at this; cases this
        have := BeamcProofs.CertCheck.PathValBridge.w_of
          (BeamcProofs.CertCheck.AddSound.prefix_getElem? g2.1 (hn1 ho2))
        simpa [ofExtractedLeaf, decodeLeaf, ofExtracted] using this
      have hval := hc.pv.loadNarrow x1.val i3 i e i1 M hx' (by omega) (by omega) he
        (by rw [hi1v]; exact hM)
      unfold GoodV
      rw [wArena_getElem?_of_lt g.1 hlt, hwl, if_neg (by simp [isFlagsLeaf]), hev, hmem, hval,
        show i3.val - 279773184 = wd.val by omega]
      exact hrd.symm

/-- **`rebuild` is sound**, no premise left. -/
theorem rebuildSound (R : Reads) : BeamcProofs.CertCheck.SubstMemo.RebuildSound (Good R) Step :=
  rebuild_sound R (memLeafOK R)

/-- **`subst` is sound** (rule 5), no premise left: an accepted substitution moves along `Step`
and its non-`NONE` result is `Good` for the segment node. -/
theorem substGood (R : Reads) {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Step (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) :=
  subst_good R (memLeafOK R) h

end BeamcProofs.CertCheck.MemLeaf
