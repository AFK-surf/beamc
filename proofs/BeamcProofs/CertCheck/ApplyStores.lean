import BeamcProofs.CertCheck.ApplyWrites
import BeamcProofs.CertCheck.MemLeaf
import BeamcProofs.CertCheck.StoreKeep
import BeamcProofs.CertCheck.Walk

/-!
# Every accepted memory write passed `store_region_ok` (K2, CUT-P-GUARD)

`ApplyWrites.loop0_spec` keeps what an accepted `apply_writes` says of values and addresses, but not
that each write passed STORE-REGION. `stores_ok` adds it: for every write of an accepted step there
is the walk state `(ar2, st2)` at which it was checked, on the way to the loop's result, the address
node `a` it resolved to there, and `store_region_ok ar2 st2 a w = ok true`.
`storeZone_of_storeOk` reads it on the machine: the word the step stores to is a `StoreZone` word.
-/

namespace BeamcProofs.CertCheck.ApplyStores

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.SsaSym.W (Reads)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- Write `w` was accepted at some state on the way to `c`. -/
def StoreOk (R : Reads) (c : Arena × MState) (w : SegWrite) : Prop :=
  ∃ (ar2 : Arena) (st2 : MState) (a : U32), SStep (ar2, st2) c ∧
    certcheck_mach.store_region_ok ar2 st2 a w = ok true ∧
    (∀ an wd, w.loc = .Mem an wd → Good R ar2 st2 an a)

theorem StoreOk.mono {R : Reads} {c c' : Arena × MState} {w : SegWrite} (h : StoreOk R c w)
    (s : SStep c c') : StoreOk R c' w := by
  obtain ⟨ar2, st2, a, h1, h2, h3⟩ := h
  exact ⟨ar2, st2, a, sstep_trans _ _ _ h1 s, h2, h3⟩

set_option maxHeartbeats 3000000 in
/-- **Every write of an accepted loop 0 passed STORE-REGION.** -/
theorem stores_ok (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) (acc : y.2.2.2.2 = true) :
    ∀ k (hk : k < ws.val.length), StoreOk R (y.1, y.2.1) ws.val[k] := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      x.2.2.2.2.1 = true → ∀ k (_ : k < x.2.2.2.2.2.val) (hw : k < ws.val.length),
        StoreOk R (x.1, x.2.1) ws.val[k])
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      y.2.2.2.2 = true → ∀ k (hk : k < ws.val.length), StoreOk R (y.1, y.2.1) ws.val[k])
    ?cont ?done _ _ (fun _ k hk => absurd hk (by simp)) h acc
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y inv hb
    dsimp only at inv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · okc hb
        rename_i hok
        exact fun e => absurd e (by simpa using hok)
    · okc hb
      rename_i hge
      have hi : ws.val.length ≤ i.val := by
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
        omega
      exact fun e k hk => inv e k (by omega) hk
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' inv hb
    dsimp only at inv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · rename_i hok
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, ga⟩ := writeAddr R ha
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hst : ar3 = ar2 ∧ st3 = st2 ∧ (ok2 = true →
            a ≠ ssa_sym.sym.NONE ∧
              certcheck_mach.store_region_ok ar2 st2 a ws.val[i.val] = ok true) := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · rename_i han
              obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨b4, hb4, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1
                  refine ⟨rfl, rfl, fun e => ?_⟩
                  subst e
                  split at hb4
                  · okc hb4
                  · obtain ⟨b5, h5, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                    cases b5 with
                    | true => exact ⟨han, h5⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                      okc hb4
        obtain ⟨e3, e4, reg⟩ := hst
        subst ar3 st3
        dsimp only
        intro acc2 k hk hkw
        by_cases hki : k = i.val
        · subst hki
          exact ⟨ar2, st2, a, sstep_refl _, (reg acc2).2,
            fun an wd hl => ga an wd hl (reg acc2).1⟩
        · exact (inv hok k (by omega) hkw).mono (sstep_trans _ _ _ s1 s2)
      · okc hb
    · okc hb

/-- **The word an accepted write stores to** (`evalC` of the segment's address node, the machine's
address by E2) is a `StoreZone` word, for a coherent valuation of the state after loop 0. -/
theorem storeZone_of_storeOk {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {c : Arena × MState} {w : SegWrite} (h : StoreOk R c w) {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R c.1 c.2 E ρ φ) {an : U32}
    (hl : w.loc = .Mem an 8#u8) (mt : MachTree (wArena c.1) an.val)
    (nf : isFlagsLeaf ((wArena c.1)[an.val]?) = false) :
    StoreKeep.StoreZone Zn E (BeamcProofs.CertCheck.EvalStable.evalC (wArena c.1) E ρ R an.val) := by
  obtain ⟨ar2, st2, a, hs, reg, good⟩ := h
  have h2 : Coh Zn R ar2 st2 E ρ φ := Coh.back (a := (ar2, st2)) hs.1 hc
  have g := (good_mono R ar2 st2 c.1 c.2 an a hs.1 (good an _ hl)).2 mt E ρ φ hc
  unfold GoodV at g
  rw [nf] at g
  simp only [Bool.false_eq_true, ↓reduceIte] at g
  rw [← g]
  exact StoreKeep.storeZone_of_ok h2.region h2.pv
    (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h2.pv) hl reg

set_option maxHeartbeats 1000000 in
/-- **Every memory write of an accepted segment step goes to a `StoreZone` word**: from a coherent
walk state, for the word `v` the machine writes to (`Writes`, what E2 gives of the address node:
`SegprodSound.addr_writes`) under the step's own extension of the valuation, whose `ctx` and entry
SP are the old ones. -/
theorem storeZone_of_segStep {Zn : BeamcProofs.CertCheck.Region.Zones} (R R' : Reads)
    {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (eff : StepEffect (wArena ar) E R R' ws.val)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena ar) ws)
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) ws.val →
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ ∧
        BeamcProofs.CertCheck.TermCmpSubst.CmpAt E.cmpMem R st)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar') (opq : BeamcProofs.CertCheck.Extend.OpqFree E)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    {k : Nat} (hk : k < ws.val.length) {an : U32} (hl : ws.val[k].loc = .Mem an 8#u8)
    {v : BitVec 64}
    (word : ∀ E' ρ', PathVal (wArena ar') E' ρ' → E'.spEntry = E.spEntry → E'.ctx = E.ctx →
      evalW (wArena ar') E' ρ' R (an.val + 1) an.val = v) :
    StoreKeep.StoreZone Zn E v := by
  obtain ⟨mtv, nfv, mta, nfr⟩ := swf
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨E', ρ', φ', ⟨-, -, -, -, -, -, keeps, -⟩, st1, vals, addrs, h0, coh1⟩ :=
    SegStep.segStep_full R R' hc ba bm rb h eff mtv cmp nfv mta nfr wf fu opq no sm nnv
  have fr := BeamcProofs.CertCheck.Walk.FrameAgree.of_keeps keeps
  have ok1 := stores_ok R h0 rfl k hk
  have pre : wArena ar <+: wArena ar' := wArena_prefix (loop0_sstep R h0).1.1.1
  obtain ⟨mt, nf⟩ := mta k hk an _ hl
  have hnl : an.val < (wArena ar).length := by
    cases mt with | mk hw _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hw).1
  have nf' : isFlagsLeaf ((wArena ar')[an.val]?) = false := by
    rw [BeamcProofs.CertCheck.EvalStable.prefix_getElem? pre (List.getElem?_eq_getElem hnl)]
    rw [List.getElem?_eq_getElem hnl] at nf; exact nf
  have z := storeZone_of_storeOk ok1 coh1 hl (MachTree.mono pre mt) nf'
  have e : BeamcProofs.CertCheck.EvalStable.evalC (wArena ar') E' ρ' R an.val = v :=
    word E' ρ' coh1.pv fr.1 fr.2.1
  rw [e] at z
  unfold StoreKeep.StoreZone at z ⊢
  rw [fr.2.1] at z
  exact z

end BeamcProofs.CertCheck.ApplyStores
