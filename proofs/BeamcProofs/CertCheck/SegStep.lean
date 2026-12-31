import BeamcProofs.CertCheck.ApplyWrites
import BeamcProofs.CertCheck.Extend
import BeamcProofs.CertCheck.DenoteEval
import BeamcProofs.CertCheck.TermCmpCoh
import BeamcProofs.CertCheck.TermCmpSubst

/-!
# The segment step of the walk (rule 5)

**`segStep`**: from a coherent valuation of the checker state before a segment step (`Coh R`),
an accepted `apply_writes` (`ok1 = true`) and what the step does to the machine (`StepEffect`,
L1 / E2), there is a coherent valuation of the state after it for the machine state after it
(`Coh R'`). The valuation is extended to the nodes the step appended (`Extend`): a `reg_get` node
gets its register's word before the step, a clobber node its location's word after it (a memory
clobber: the word `StepEffect.mem` stores there), a new flags node the flag state before the step,
a flags clobber the flag state after it.

Named premises (per step, each a fact the checker can decide):
* `ARENA-CHILDREN-BELOW` (`Arena.WF`), `FRESH-UNIQUE` (agreed with P2 12-13 23:30): fail-closed in
  `intern` after closure;
* `FLAGS-VAL-NOT-FRESH` (P1 12-14 03:07): `check_segment`'s `flags_shape_ok`;
* `STATE-IN-ARENA` (`Below` / `BelowM` of the state after the step): the register table, the
  flags node and the epoch's writes name nodes of the arena;
* `OpqFree E` (LV defines `E.opaqueOp` from the ISA, none at the reserved codes);
* the segment's machine trees (`MachTree`, V1b #1490 / #1511) and words that are not the flags
  read leaf for register and memory writes. A register write may instead be a segment's term
  comparison (`TermCmpSubst.TermCmpNode`, `term_cmp_write_ok`); it needs `cmp`: the comparison
  invariant `CmpInv` of the valuation, and `CmpAt` (CMPMEM-PROPHECY at the step).
-/

namespace BeamcProofs.CertCheck.SegStep

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Rebuild (bind2 good_word good_flags)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.TermCmpCoh (CmpInv cmpInv_extend)
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.RouteB.E2.TermCmp
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.Sim (Memory)
open Classical
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The epoch's writes name nodes of the arena. -/
def BelowM (a : Arena × MState) : Prop :=
  ∀ e ∈ a.2.mem.val, e.1.val < a.1.nodes.val.length ∧ e.2.2.val < a.1.nodes.val.length

theorem applyWrites_congr {ρ ρ' : Nat → BitVec 64} :
    ∀ (ws : List (U32 × U8 × U32)) (M : Memory),
      (∀ e ∈ ws, ρ' e.1.val = ρ e.1.val ∧ ρ' e.2.2.val = ρ e.2.2.val) →
      applyWrites ρ' M ws = applyWrites ρ M ws := by
  intro ws
  induction ws with
  | nil => intro M _; rfl
  | cons e ws ih =>
    intro M h
    unfold applyWrites at ih ⊢
    rw [List.foldl_cons, List.foldl_cons, (h e (List.mem_cons_self)).1, (h e List.mem_cons_self).2]
    exact ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem wArena_plain {ar : Arena} {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ar.nodes.val[i]? = some n) (hd : decodeLeaf n = none) :
    (wArena ar)[i]? = some (ofExtracted n) := by
  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, h]
  simp [ofExtractedLeaf, hd]

theorem machTree_inv' {A : WArena} {x : Nat} (mt : MachTree A x) :
    ∃ w, A[x]? = some w ∧ allowedW w = true ∧ flagsPlaced A w ∧
      (∀ k ∈ kidsW w, k.val < x) ∧ (∀ k ∈ kidsW w, MachTree A k.val) := by
  cases mt with
  | mk hw ha hf hlt hmt => exact ⟨_, hw, ha, hf, hlt, hmt⟩

theorem memList_width {ws : List SegWrite} {vs ads : List U32}
    (h : ∀ w ∈ ws, ∀ a wd, w.loc = .Mem a wd → wd = 8#u8) :
    ∀ e ∈ memList ws vs ads, e.2.1 = 8#u8 := by
  intro e he
  unfold memList at he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨w, v, a⟩, hp, he⟩ := he
  cases hw : w.loc with
  | Mem an wd =>
    simp only [hw, Option.some.injEq] at he
    subst he
    exact h w (List.of_mem_zip hp).1 an wd hw
  | Reg r => simp [hw] at he
  | Flags => simp [hw] at he

open Classical in
/-- The word a new `Fresh` node gets: a `reg_get` node its register's word before the step, a
clobber the word its location holds after it. -/
noncomputable def freshWord (R R' : Reads) (n0 : Nat) (st1 : MState) (ws : List SegWrite)
    (vals : List U32) (vs : List (BitVec 64)) (x : Nat) : BitVec 64 :=
  if h : ∃ r, RegHolds st1 r x ∧ n0 ≤ x then R.reg (Classical.choose h)
  else if h2 : ∃ k, ∃ hk : k < ws.length, ws[k].val = ssa_sym.sym.NONE ∧ (vals.getD k 0#u32).val = x then
    match (ws[Classical.choose h2]?.map (fun w : SegWrite => w.loc) : Option SegLoc) with
    | some (opt_verify.seg.Loc.Reg r) => R'.reg r.val
    | some (opt_verify.seg.Loc.Mem _ _) => vs.getD (memIdx ws (Classical.choose h2)) 0
    | _ => 0
  else 0

open Classical in
/-- The flag state a new node gets: the flag state before the step for the flags node `subst`
created, after the step for a flags clobber. -/
noncomputable def freshFlags (R R' : Reads) (st st1 : MState) (ws : List SegWrite)
    (vals : List U32) (x : Nat) : FlagState :=
  if st1.flags ≠ st.flags ∧ x = st1.flags.val then R.flagState
  else if ∃ k, ∃ hk : k < ws.length, ws[k].loc = .Flags ∧ ws[k].val = ssa_sym.sym.NONE ∧
      (vals.getD k 0#u32).val = x then R'.flagState
  else (none, none)

/-- The segment form's word: `termCmpWord` of the step's memory and the operands' words
(`E2.TermCmp.termCmpSeg_evalW`, stated here below the runtime rows). -/
theorem segCmp_evalW {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads} {i : Nat}
    {k a b : U32} {x : Nat} (hn : A[i]? = some (.Opaque k a b))
    (hk : u k = opqTermCmpSeg + x) (hx : x < 2) (f : Nat) :
    evalW A E ρ R (f + 1) i =
      E.termCmpWord E.view (BitVec.ofNat 64 x) R.mem (evalW A E ρ R f (u a)) (evalW A E ρ R f (u b)) := by
  show evalNode A E ρ R (fun j => evalW A E ρ R f j) i A[i]? = _
  rw [hn]
  simp only [evalNode, isTermCmpSeg_of hk hx, if_true]
  rw [show u k - opqTermCmpSeg = x by omega]

private theorem memSpCtx_of_store {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {ar1 ar2 : Arena} {st1 st2 : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {w : SegWrite} {a an : U32}
    (hc : Coh Zn R ar2 st2 E ρ φ)
    (hl : w.loc = .Mem an 8#u8)
    (hreg : certcheck_mach.store_region_ok ar1 st1 a w = ok true)
    (hs : BeamcProofs.CertCheck.SubstState.SStep (ar1, st1) (ar2, st2)) :
    ∀ (b : U32) (off0 : I64),
      certcheck_mach.base_off ar2 a = ok (b, off0) →
      (ar2.nodes.val[b.val]? = some .SpEntry ∨ ar2.nodes.val[b.val]? = some .Ctx) →
      (ρ a.val).toNat + (8#u8 : U8).val ≤ 2 ^ 64 ∧
        (Zn.stack (ρ a.val).toNat (8#u8 : U8).val ∨ Zn.ctx (ρ a.val).toNat (8#u8 : U8).val) := by
  intro b off0 hbo hbc
  have h1 : Coh Zn R ar1 st1 E ρ φ := Coh.back (a := (ar1, st1)) hs.1 hc
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h1.pv
  unfold certcheck_mach.store_region_ok at hreg
  rw [hl] at hreg
  dsimp only at hreg
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp hreg
  rw [BeamcProofs.CertCheck.Region.region_of_eq] at hr
  obtain ⟨⟨b1, k1⟩, hb, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨n, hgn, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hbo2 : certcheck_mach.base_off ar2 a = ok (b1, k1) :=
    BeamcProofs.CertCheck.Coh.base_off_prefix' hs.1.1.1 hb
  have ebk := Result.ok_injective (hbo.symm.trans hbo2)
  simp only [Prod.mk.injEq] at ebk
  obtain ⟨rfl, rfl⟩ := ebk
  have ea : ρ a.val = ρ b.val + off0.bv :=
    BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hb
  have hget1 : ar1.nodes.val[b.val]? = some n := BeamcProofs.CertCheck.MemReadSem.get_ok hgn
  have hget2 : ar2.nodes.val[b.val]? = some n := BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1.1 hget1
  have hwd : 0 < (8#u8 : U8).val := by decide
  by_cases r0 : r = certcheck_mach.RG_NONE
  · subst r0; rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h
  rcases hbc with hsE | hcE
  · rw [hget2] at hsE; cases hsE
    have hstk : BeamcProofs.CertCheck.Region.StackWord off0 8#u8 st1 := by
      rcases BeamcProofs.CertCheck.Region.regionAt_cases hr r0 with ⟨-, -, hst⟩ | ⟨he, -, _, _⟩ |
          ⟨n1, _, -⟩ | ⟨n1, _, -⟩
      · exact hst
      · cases he
      · exact absurd rfl n1
      · exact absurd rfl n1
    have hst1 := h1.region.stack off0 8#u8 hwd hstk
    have ew : BeamcProofs.CertCheck.Region.baseWord E ρ .SpEntry b = E.spEntry := rfl
    have eb := BeamcProofs.CertCheck.Region.baseWord_eq h1.pv hget1
    rw [ea, ← eb, ew]
    exact ⟨hst1.1, .inl hst1.2⟩
  · rw [hget2] at hcE; cases hcE
    have hctx : certcheck_mach.ctx_real_offset off0 = ok true := by
      rcases BeamcProofs.CertCheck.Region.regionAt_cases hr r0 with ⟨he, _, _⟩ | ⟨-, -, _, hc0⟩ |
          ⟨_, n2, -⟩ | ⟨_, n2, -⟩
      · cases he
      · exact hc0
      · exact absurd rfl n2
      · exact absurd rfl n2
    have hct1 := h1.region.ctx off0 hctx
    have ew : BeamcProofs.CertCheck.Region.baseWord E ρ .Ctx b = E.ctx := rfl
    have eb := BeamcProofs.CertCheck.Region.baseWord_eq h1.pv hget1
    rw [ea, ← eb, ew]
    exact ⟨hct1.1, .inr hct1.2⟩

set_option maxHeartbeats 1000000 in
private theorem loop0_memSpCtx (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    {vals addrs vals' addrs' : alloc.vec.Vec U32} {ok1 : Bool} {i0 : Usize}
    (h : certcheck_mach.apply_writes_loop0 ar st ws vals addrs ok1 i0 =
      ok (ar', st', vals', addrs', true))
    (inv0 : ok1 = true → i0.val ≤ ws.val.length ∧ vals.val.length = i0.val ∧ addrs.val.length = i0.val ∧
      ∀ k (hk : k < i0.val) (hkw : k < ws.val.length) (an : U32) (wd : U8),
        ws.val[k].loc = .Mem an wd →
        ∃ (ar1 : Arena) (st1 : MState) (hl : k < addrs.val.length),
          BeamcProofs.CertCheck.SubstState.SStep (ar1, st1) (ar, st) ∧
          (certcheck_mach.store_region_ok ar1 st1 addrs.val[k] ws.val[k] = ok true ∨
            ∃ vv, certcheck_mach.cursor_write_ok ar1 st1 addrs.val[k] vv ws.val[k] = ok true)) :
    ∀ k (hk : k < ws.val.length) (an : U32) (wd : U8),
      ws.val[k].loc = .Mem an wd →
      ∃ (ar1 : Arena) (st1 : MState) (hl : k < addrs'.val.length),
        BeamcProofs.CertCheck.SubstState.SStep (ar1, st1) (ar', st') ∧
        (certcheck_mach.store_region_ok ar1 st1 addrs'.val[k] ws.val[k] = ok true ∨
          ∃ vv, certcheck_mach.cursor_write_ok ar1 st1 addrs'.val[k] vv ws.val[k] = ok true) := by
  unfold certcheck_mach.apply_writes_loop0 at h
  have := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) =>
      x.2.2.2.2.1 = true →
        x.2.2.2.2.2.val ≤ ws.val.length ∧
        x.2.2.1.val.length = x.2.2.2.2.2.val ∧ x.2.2.2.1.val.length = x.2.2.2.2.2.val ∧
        ∀ k (hk : k < x.2.2.2.2.2.val) (hkw : k < ws.val.length) (an : U32) (wd : U8),
          ws.val[k].loc = .Mem an wd →
          ∃ (ar1 : Arena) (st1 : MState) (hl : k < x.2.2.2.1.val.length),
            BeamcProofs.CertCheck.SubstState.SStep (ar1, st1) (x.1, x.2.1) ∧
            (certcheck_mach.store_region_ok ar1 st1 x.2.2.2.1.val[k] ws.val[k] = ok true ∨
              ∃ vv, certcheck_mach.cursor_write_ok ar1 st1 x.2.2.2.1.val[k] vv ws.val[k] = ok true))
    (fun (r : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) =>
      r.2.2.2.2 = true →
        r.2.2.1.val.length = ws.val.length ∧ r.2.2.2.1.val.length = ws.val.length ∧
        ∀ k (hk : k < ws.val.length) (an : U32) (wd : U8),
          ws.val[k].loc = .Mem an wd →
          ∃ (ar1 : Arena) (st1 : MState) (hl : k < r.2.2.2.1.val.length),
            BeamcProofs.CertCheck.SubstState.SStep (ar1, st1) (r.1, r.2.1) ∧
            (certcheck_mach.store_region_ok ar1 st1 r.2.2.2.1.val[k] ws.val[k] = ok true ∨
              ∃ vv, certcheck_mach.cursor_write_ok ar1 st1 r.2.2.2.1.val[k] vv ws.val[k] = ok true))
    ?_ ?_ (ar, st, vals, addrs, ok1, i0) (ar', st', vals', addrs', true) inv0 h rfl
  · exact fun k hk an wd hl => this.2.2 k hk an wd hl
  · rintro ⟨ar0, st0, vs0, as0, b0, i⟩ x' hinv hb
    dsimp only at hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : b0 = true
      · rw [if_pos hok] at hb
        have hi : i.val < ws.val.length := by simpa [Slice.len] using hlt
        obtain ⟨-, hlv, hla, hall⟩ := hinv hok
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hiw, hwe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := BeamcProofs.CertCheck.ApplyWrites.writeVal R hv
        obtain ⟨s2, -⟩ := BeamcProofs.CertCheck.ApplyWrites.writeAddr R ha
        have s12 := BeamcProofs.CertCheck.SubstState.sstep_trans _ _ _ s1 s2
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hvals, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, haddrs, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb; subst hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hv' := BeamcProofs.Ssa.push_ok _ _ _ hvals
        have ha' := BeamcProofs.Ssa.push_ok _ _ _ haddrs
        have hst : ar3 = ar2 ∧ st3 = st2 ∧ (ok2 = true →
            certcheck_mach.store_region_ok ar2 st2 a ws.val[i.val] = ok true ∨
              ∃ vv, certcheck_mach.cursor_write_ok ar2 st2 a vv ws.val[i.val] = ok true) := by
          split at hok2
          · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · obtain ⟨b, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hm1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              try dsimp only at hok2
              have hok2' := Result.ok_injective hok2
              simp only [Prod.mk.injEq] at hok2'
              obtain ⟨rfl, rfl, rfl⟩ := hok2'
              split at hm1
              · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · obtain ⟨b2, -, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                split at hm1
                · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · obtain ⟨b3, -, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                  obtain ⟨b4, hb4, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                  ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1
                  refine ⟨rfl, rfl, fun hb => ?_⟩
                  subst hb
                  cases b3
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                    obtain ⟨b5, hb5, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                    cases b5
                    · obtain ⟨b6, hb6, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                      cases b6
                      · cases Result.ok_injective hb4
                      · exact Or.inr ⟨v, hb6⟩
                    · exact Or.inl hb5
                  · simp only [↓reduceIte] at hb4
                    cases Result.ok_injective hb4
        obtain ⟨rfl, rfl, hrok⟩ := hst
        intro hok2
        refine ⟨by rw [hi2v]; omega,
          by rw [hv', List.length_append, List.length_singleton, hlv, hi2v],
          by rw [ha', List.length_append, List.length_singleton, hla, hi2v], fun k hk hkw an wd hl => ?_⟩
        by_cases heq : k = i.val
        · subst heq
          have hk' : i.val < addrs1.val.length := by rw [ha', List.length_append, List.length_singleton, hla]; omega
          refine ⟨ar3, st3, hk', BeamcProofs.CertCheck.SubstState.sstep_refl _, ?_⟩
          have : addrs1.val[i.val]'hk' = a := by
            simp only [ha', List.getElem_append_right (by omega : as0.val.length ≤ i.val),
              hla, Nat.sub_self, List.getElem_singleton]
          rw [this]; exact hrok hok2
        · obtain ⟨arX, stX, hlX, hsX, hrX⟩ := hall k (by dsimp only at hk; omega) hkw an wd hl
          have hk' : k < addrs1.val.length := by rw [ha', List.length_append, List.length_singleton]; omega
          refine ⟨arX, stX, hk', BeamcProofs.CertCheck.SubstState.sstep_trans _ _ _ hsX s12, ?_⟩
          have : addrs1.val[k]'hk' = as0.val[k]'hlX := by
            simp only [ha', List.getElem_append_left hlX]
          rw [this]; exact hrX
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb
  · rintro ⟨ar0, st0, vs0, as0, b0, i⟩ r hinv hb
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : b0 = true
      · rw [if_pos hok] at hb
        obtain ⟨-, -, -⟩ := hinv hok
        obtain ⟨w, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨v, ar1, st1⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨ar3, st3, ok2⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hok] at hb; ok_inj hb; subst hb; dsimp only; exact fun e => by subst e; contradiction
    · rw [if_neg hlt] at hb
      have hge := hlt
      ok_inj hb; subst hb
      intro hok
      obtain ⟨hi_le, hlv, hla, hall⟩ := hinv hok
      have hlen : ws.val.length ≤ i.val := by simpa [Slice.len] using hge
      have heq : i.val = ws.val.length := Nat.le_antisymm hi_le hlen
      exact ⟨by rw [hlv, heq], by rw [hla, heq], fun k hk => hall k (by rw [heq]; exact hk) hk⟩

set_option maxHeartbeats 3000000 in
/-- **The segment step keeps a coherent valuation**, with the state its values and addresses were
resolved in (`segStep` is the first part). -/
theorem segStep_full (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (eff : StepEffect (wArena ar) E R R' ws.val)
    (mtv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      MachTree (wArena ar) ws.val[k].val.val ∨
        (∃ r, ws.val[k].loc = .Reg r) ∧ TermCmpNode (wArena ar) ws.val[k].val.val)
    (cmp : CmpWrites (wArena ar) ws.val → CmpInv (wArena ar) E ρ ∧ CmpAt E.cmpMem R st)
    (nfv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → ws.val[k].loc ≠ .Flags →
      isFlagsLeaf (wArena ar)[ws.val[k].val.val]? = false)
    (mta : ∀ k (hk : k < ws.val.length) a wd, ws.val[k].loc = .Mem a wd →
      MachTree (wArena ar) a.val ∧ isFlagsLeaf (wArena ar)[a.val]? = false)
    (nfr : ∀ k (hk : k < ws.val.length), ws.val[k].loc = .Flags → ws.val[k].val ≠ ssa_sym.sym.NONE →
      ∀ kk, (wArena ar)[ws.val[k].val.val]? ≠ some (.Fresh kk))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    ∃ E' ρ' φ', (Coh Zn R' ar' st' E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧ Keeps E E' ∧
      -- CMPMEM-COH (P1 12-16): the new environment and valuation are the extension `Ex` / `ρx`.
      ∃ fv flv, E' = Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv ∧
        ρ' = ρx (wArena ar') ar.nodes.val.length E ρ φ fv flv) ∧
      -- the state after loop 0, coherent for the reads before the step (CUT-P-GUARD, K2)
      ∃ st1 vals addrs, certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
          (alloc.vec.Vec.new U32) true 0#usize = ok (ar', st1, vals, addrs, true) ∧
        Coh Zn R ar' st1 E' ρ' φ' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  have cmpv := cmp_loop0 (G := Good R) R (good_mono R)
    (BeamcProofs.CertCheck.MemLeaf.rebuildSound R) h0
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, wok, hinj⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 noOvf
  have af : AddsFresh (ar, st) (ar', st1) := (s01.2 ba noOvf).2
  obtain ⟨-, hep, -, hmem2, hreg2, hfl2⟩ := loop1_spec b1.1 hlv hla h1
  obtain ⟨vs, hvsl, hvs, hRmem⟩ := eff.mem ρ hc.pv
  -- the arenas and the extension
  have pre : ar.nodes.val <+: ar'.nodes.val := s01.1.1.1
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set fv := freshWord R R' n0 st1 ws.val vals.val vs
  set flv := freshFlags R R' st st1 ws.val vals.val
  set E' := Ex (wArena ar') n0 E ρ φ fv flv
  set ρ' := ρx (wArena ar') n0 E ρ φ fv flv
  set φ' := φx (wArena ar') n0 E ρ φ fv flv
  have pv' : PathVal (wArena ar') E' ρ' := extend_pathVal wf fu opq preW hn0 hc.pv (nnv.hnv hn0)
  have fv' : FlagsVal (wArena ar') ρ' φ' := extend_flagsVal wf opq preW hn0 hc.fv
  have ρold : ∀ x, x < n0 → ρ' x = ρ x := fun x hx => ρx_old hx
  have φold : ∀ x, x < n0 → φ' x = φ x := fun x hx => φx_old hx
  -- a new `Fresh` node's word and flags
  have freshW : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → ρ' x = fv x := by
    intro x k hx hk
    show ρx (wArena ar') n0 E ρ φ fv flv x = fv x
    rw [ρx_new wf hx, wArena_plain hk (by simp [decodeLeaf])]
    rfl
  have freshF : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → φ' x = flv x := by
    intro x k hx hk
    show phiOf _ _ _ _ _ _ = _
    unfold phiOf
    rw [if_neg (by omega), wArena_plain hk (by simp [decodeLeaf])]
    rfl
  -- the memory before the step
  have memOld : ∀ M, applyWrites ρ' M st.mem.val = applyWrites ρ M st.mem.val :=
    fun M => applyWrites_congr _ M (fun e he => ⟨ρold _ (bm e he).1, ρold _ (bm e he).2⟩)
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have step_ : st1.epoch = st.epoch := s01.1.2.2.2.2.1
  have rs1 : BeamcProofs.CertCheck.Region.RegionSame st st1 := s01.1.2.2.2.2.2
  have rs2 : BeamcProofs.CertCheck.Region.RegionSame st st' := rs1.trans hep.2
  have reg1 := hc.region.extend (E' := E') (ρ' := ρ') rfl rfl rb ρold rs1
  have reg2 := hc.region.extend (E' := E') (ρ' := ρ') rfl rfl rb ρold rs2
  have hview : E'.view = E'.memAt.view st1.epoch.val := by
    show E.view = E.memAt.view st1.epoch.val
    rw [step_]; exact hc.hm.view
  -- coherence after loop 0, for the reads before the step
  have coh1 : Coh Zn R ar' st1 E' ρ' φ' := by
    refine ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_, ?_, hview⟩, noOvf, small, ?_, reg1, ?_⟩
    · rcases af.1 r x hx with h0 | nf
      · rw [ρold x (ba.2.1 r x h0)]; exact hc.hm.regs r x h0
      · obtain ⟨hx0, k, hk⟩ := nf
        rw [freshW x k hx0 hk]
        have ex : ∃ r, RegHolds st1 r x ∧ n0 ≤ x := ⟨r, hx, hx0⟩
        show _ = freshWord R R' n0 st1 ws.val vals.val vs x
        unfold freshWord
        rw [dif_pos ex]
        have := af.2.1 r _ x hx (Classical.choose_spec ex).1 hx0
        rw [← this]
    · by_cases hf : st1.flags = st.flags
      · have hne' : st.flags.val ≠ 4294967295 := by rw [← hf]; exact hne
        have hlt : st.flags.val < n0 := by
          rcases ba.2.2 with h0 | h0
          · exact absurd (by rw [h0, none_val]) hne'
          · exact h0
        rw [hf, φold _ hlt]
        exact hc.hm.flags hne'
      · obtain ⟨-, hx0, k, hk⟩ := af.2.2 hf
        rw [freshF _ k hx0 hk]
        show R.CondEquiv (freshFlags R R' st st1 ws.val vals.val st1.flags.val)
        unfold freshFlags
        rw [if_pos ⟨hf, rfl⟩]
        exact fun c => R.condition_eq_all c
    · obtain ⟨M, hM, hmem⟩ := hc.hm.mem
      refine ⟨M, by rw [step_]; exact hM, ?_⟩
      rw [hmem, stmem, memOld]
    · -- HOLDSM-FACTS: loop 0 moves neither the write list nor `mem_facts`
      obtain ⟨hlen, hf⟩ := hc.hm.facts
      have ef1 : st1.mem_facts = st.mem_facts := rs1.2.2.2.2.2.2.2.2.1
      refine ⟨by rw [stmem, ef1]; exact hlen, fun M hM j hj hjf => ?_⟩
      have hv : st1.mem.val = st.mem.val := by rw [stmem]
      have hj0 : j < st.mem.val.length := by rw [← hv]; exact hj
      have hjf0 : j < st.mem_facts.val := by rw [← ef1]; exact hjf
      have hb := hf M (by rw [step_] at hM; exact hM) j hj0 hjf0
      have bj := bm _ (List.getElem_mem hj0)
      simp only [hv]
      rw [ρold _ bj.1, ρold _ bj.2]
      exact hb
    · rw [stmem]; exact hc.mem8
    · rw [stmem]; exact hc.memSpCtx.extend pre wf (fun x hx => (bm x hx).1) ρold
  -- a write's word: `Good` after loop 0, read at the step
  have wordAt : ∀ (n v : U32), Good R ar' st1 n v → MachTree (wArena ar) n.val →
      isFlagsLeaf (wArena ar)[n.val]? = false →
      ρ' v.val = evalW (wArena ar) E ρ R (n.val + 1) n.val := by
    intro n v g mt nf
    have hnl : n.val < (wArena ar).length := by
      cases mt with | mk hw _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hw).1
    have nf' : isFlagsLeaf (wArena ar')[n.val]? = false := by
      rw [prefix_getElem? preW (List.getElem?_eq_getElem hnl)]
      rw [List.getElem?_eq_getElem hnl] at nf; exact nf
    rw [good_word g (MachTree.mono preW mt) nf' coh1]
    unfold evalC
    rw [evalW_stable preW mt _ (by omega)]
    exact evalW_congr (fun x hx => ρold x (by omega)) mt _
  refine ⟨E', ρ', φ', ⟨⟨pv', fv', ⟨?regs, ?flags, ?mem, ?facts, by rw [hep.1]; exact hview⟩, noOvf, small, ?mem8, reg2, ?memSpCtx⟩, ?opq, rfl, rfl, ρold, fun i h => Or.inl h, keeps_Ex _ _ _ _ _ _ _, fv, flv, rfl, rfl⟩,
    st1, vals, addrs, h0, coh1⟩
  case opq =>
    intro k a b hk
    exact opq k a b hk
  case facts =>
    -- HOLDSM-FACTS: loop 1 only appends to the write list and keeps `mem_facts`
    obtain ⟨hlen, hf⟩ := hc.hm.facts
    have ef2 : st'.mem_facts = st.mem_facts := rs2.2.2.2.2.2.2.2.2.1
    have hpre : st.mem.val <+: st'.mem.val := by
      rw [hmem2, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega), stmem]
      exact List.prefix_append _ _
    refine ⟨by rw [ef2]; exact le_trans hlen hpre.length_le, fun M hM j hj hjf => ?_⟩
    have hjf0 : j < st.mem_facts.val := by rw [← ef2]; exact hjf
    have hj0 : j < st.mem.val.length := by omega
    have hb := hf M (by rw [hep.1, step_] at hM; exact hM) j hj0 hjf0
    have bj := bm _ (List.getElem_mem hj0)
    have he : st'.mem.val[j] = st.mem.val[j] := (hpre.getElem hj0).symm
    rw [he, ρold _ bj.1, ρold _ bj.2]
    exact hb
  case memSpCtx =>
    have hreg0 := loop0_memSpCtx R h0 (fun _ => ⟨Nat.zero_le _, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    rw [hmem2, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)]
    intro x b off0 hx hbo hbc
    rcases List.mem_append.mp hx with hx | hx
    · rw [stmem] at hx
      exact hc.memSpCtx.extend pre wf (fun y hy => (bm y hy).1) ρold x b off0 hx hbo hbc
    · have mem_memList' : ∀ {wsL : List SegWrite} {vsL adsL : List U32} {e : U32 × U8 × U32},
          e ∈ BeamcProofs.CertCheck.ApplyWrites.memList wsL vsL adsL →
          ∃ k, ∃ (hw : k < wsL.length) (hv : k < vsL.length) (ha : k < adsL.length), ∃ a wd,
            wsL[k].loc = .Mem a wd ∧ e = (adsL[k], wd, vsL[k]) := by
        intro wsL vsL adsL e he
        unfold BeamcProofs.CertCheck.ApplyWrites.memList at he
        obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp he
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        simp only [List.length_zip] at hk
        have hw : k < wsL.length := by omega
        have hv : k < vsL.length := by omega
        have ha : k < adsL.length := by omega
        refine ⟨k, hw, hv, ha, ?_⟩
        simp only [List.getElem_zip] at hf
        cases hl : wsL[k].loc with
        | Mem a wd => simp [hl] at hf; exact ⟨a, wd, rfl, hf.symm⟩
        | Reg r => simp [hl] at hf
        | Flags => simp [hl] at hf
      obtain ⟨k, hw, hv, ha, an, wd, hl, rfl⟩ := mem_memList' hx
      have hwd : wd = 8#u8 := by
        have := (wok k hv ha hw).2.2
        rw [hl] at this
        exact this.1
      subst hwd
      obtain ⟨arX, stX, hlX, hsX, hrX⟩ := hreg0 k hw an 8#u8 hl
      rcases hrX with hrX | ⟨vv, hcX⟩
      · exact memSpCtx_of_store coh1 hl hrX hsX b off0 hbo hbc
      · exfalso
        unfold certcheck_mach.cursor_write_ok at hcX
        rw [hl] at hcX
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcX
        obtain ⟨r, hr, hcX⟩ := (bind_eq_ok _ _ _).mp hcX
        have hrc : r = certcheck_mach.RG_CURSOR := by
          split at hcX
          · cases Result.ok_injective hcX
          · rename_i hne
            exact UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        subst hrc
        rw [BeamcProofs.CertCheck.Region.region_of_eq] at hr
        obtain ⟨⟨b2, off2⟩, hbo2, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨n, hgn, hr⟩ := (bind_eq_ok _ _ _).mp hr
        have hbo2' : certcheck_mach.base_off ar' (addrs.val[k], 8#u8, vals.val[k]).1 = ok (b2, off2) :=
          BeamcProofs.CertCheck.Coh.base_off_prefix' hsX.1.1.1 hbo2
        have ebk := Result.ok_injective (hbo.symm.trans hbo2')
        simp only [Prod.mk.injEq] at ebk
        obtain ⟨rfl, rfl⟩ := ebk
        have hget1 : arX.nodes.val[b.val]? = some n := BeamcProofs.CertCheck.MemReadSem.get_ok hgn
        have hget2 : ar'.nodes.val[b.val]? = some n := BeamcProofs.CertCheck.AddSound.prefix_getElem? hsX.1.1.1 hget1
        rcases BeamcProofs.CertCheck.Region.regionAt_cases hr (by decide +kernel) with
          ⟨_, hrg, _⟩ | ⟨_, hrg, _⟩ | ⟨_, _, ⟨hrg, _⟩ | ⟨hrg, _⟩⟩ | ⟨hnS, hnC, _⟩
        · exact absurd hrg (by decide +kernel)
        · exact absurd hrg (by decide +kernel)
        · exact absurd hrg (by decide +kernel)
        · exact absurd hrg (by decide +kernel)
        · rcases hbc with hS | hC
          · rw [hget2] at hS; cases hS; exact hnS rfl
          · rw [hget2] at hC; cases hC; exact hnC rfl
  case mem8 =>
    rw [hmem2, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [stmem] at hx; exact hc.mem8 x hx
    · refine memList_width (fun w hw a wd hl => ?_) x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have := (wok k (by omega) (by omega) hk).2.2
      rw [hl] at this
      exact this.1
  case regs =>
    intro r x hx
    rcases hreg2 r x hx with ⟨k, hkv, ⟨-, hkw, rr, hrr, hrv, hlast⟩, hxv⟩ | ⟨hno, hx1⟩
    · obtain ⟨hvn, hcl, hloc⟩ := wok k hkv (by omega) hkw
      rw [hrr] at hloc
      by_cases hval : ws.val[k].val = ssa_sym.sym.NONE
      · -- a clobber: the register's word after the step
        obtain ⟨⟨hx0, kk, hkk⟩, nr, -⟩ := hcl hval noOvf
        rw [hxv, freshW _ kk hx0 hkk]
        show R'.reg r = freshWord R R' n0 st1 ws.val vals.val vs vals.val[k].val
        unfold freshWord
        rw [dif_neg (fun ⟨r', h1, _⟩ => nr r' h1)]
        have ex : ∃ k', ∃ hk' : k' < ws.val.length, ws.val[k'].val = ssa_sym.sym.NONE ∧
            (vals.val.getD k' 0#u32).val = vals.val[k].val :=
          ⟨k, hkw, hval, by rw [List.getD_eq_getElem]⟩
        rw [dif_pos ex]
        obtain ⟨hk', hn', he'⟩ := Classical.choose_spec ex
        have hkk' : Classical.choose ex = k := by
          have hl' : Classical.choose ex < vals.val.length := by omega
          rw [List.getD_eq_getElem _ _ hl'] at he'
          exact hinj noOvf _ k hl' hkv hk' hkw hn' hval (UScalar.eq_of_val_eq he')
        rw [hkk', List.getElem?_eq_getElem hkw]
        simp only [Option.map_some, hrr]
        rw [hrv]
      · -- the last write's word
        have lw : LastWrite ws.val (.Reg rr) ws.val[k].val.val := by
          refine ⟨k, hkw, hrr, rfl, fun e => hval (UScalar.eq_of_val_eq (by rw [e, none_val]; rfl)), ?_⟩
          intro k' hk' hlt hl
          exact hlast k' hk' hlt (by omega) rr hl hrv
        rcases mtv k hkw hval with mt | ⟨-, tc⟩
        · rw [← hrv, eff.regW rr _ lw ρ hc.pv, hxv,
            wordAt _ _ (hloc hval) mt (nfv k hkw hval (by rw [hrr]; simp))]
        · -- a term comparison: the path code's word (`CmpInv`) is the segment node's
          obtain ⟨ci, cat⟩ := cmp ⟨k, hkw, hval, tc⟩
          obtain ⟨c, a, b, y, hn, hcc, hy, na, nb, ma, mb, fa, fb⟩ := tc
          have cv := (cmpv k vals.val[k] ws.val[k] (List.getElem?_eq_getElem hkv)
            (List.getElem?_eq_getElem hkw) hval (by rw [hrr]; simp) hvn).2 c a b y
            (prefix_getElem? preW hn) hcc hy na nb
          obtain ⟨c', a', b', hnode, ga, gb, he, hw, hc'⟩ := cv
          have ci' : CmpInv (wArena ar') E' ρ' := cmpInv_extend wf preW hn0 ci
          have hc'v : c'.val = termCmpCode st1.epoch.val st1.mem.val.length y := hc'
          have hnw : (wArena ar')[vals.val[k].val]? = some (.Opaque c' a' b') :=
            wArena_plain (hnode noOvf) (by
              simp only [decodeLeaf]
              unfold termCmpCode opqTermCmp at hc'v
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
          have hM : E'.cmpMem st1.epoch.val st1.mem.val.length = some R.mem := by
            rw [stmem, step_]; exact cat
          have hv := ci'.1.slot hnw hc' hy he hw hM
          have ew : ∀ (j v : U32), Good R ar' st1 j v → MachTree (wArena ar) j.val →
              isFlagsLeaf (wArena ar)[j.val]? = false → j.val < ws.val[k].val.val →
              evalW (wArena ar) E ρ R ws.val[k].val.val j.val = ρ' v.val := by
            intro j v g mt nf hlt
            rw [wordAt j v g mt nf]
            exact evalW_stable (List.prefix_refl _) mt _ hlt
          have kl := wf _ _ (prefix_getElem? preW hn)
          have ea : evalW (wArena ar) E ρ R ws.val[k].val.val (u a) = ρ' (u a') :=
            ew a a' ga ma fa kl.1
          have eb : evalW (wArena ar) E ρ R ws.val[k].val.val (u b) = ρ' (u b') :=
            ew b b' gb mb fb kl.2
          rw [← hrv, eff.regW rr _ lw ρ hc.pv, hxv, segCmp_evalW hn hcc hy, ea, eb, hv, ← hview]
          rfl
    · obtain ⟨e, he, he1, he2⟩ := hx1
      have nw : NoWrite ws.val (.Reg e.1) := by
        intro w hw hl
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        exact hno k hk (by omega) e.1 hl he1
      rw [← he1, eff.regK e.1 nw, he1]
      exact coh1.hm.regs r x ⟨e, he, he1, he2⟩
  case flags =>
    intro hne
    rcases hfl2 with ⟨k, hkv, ⟨-, hkw, hkf, hlast⟩, hf⟩ | ⟨hno, hf⟩
    · obtain ⟨hvn, hcl, hloc⟩ := wok k hkv (by omega) hkw
      rw [hkf] at hloc
      rw [hf]
      by_cases hval : ws.val[k].val = ssa_sym.sym.NONE
      · -- a flags clobber: the flag state after the step
        obtain ⟨⟨hx0, kk, hkk⟩, -, nfl⟩ := hcl hval noOvf
        rw [freshF _ kk hx0 hkk]
        show R'.CondEquiv (freshFlags R R' st st1 ws.val vals.val vals.val[k].val)
        unfold freshFlags
        rw [if_neg (fun ⟨_, h2⟩ => nfl h2), if_pos ⟨k, hkw, hkf, hval, by rw [List.getD_eq_getElem]⟩]
        exact fun c => R'.condition_eq_all c
      · have lw : LastWrite ws.val .Flags ws.val[k].val.val :=
          ⟨k, hkw, hkf, rfl, fun e => hval (UScalar.eq_of_val_eq (by rw [e, none_val]; rfl)),
            fun k' hk' hlt => hlast k' hk' hlt (by omega)⟩
        have fw := eff.flagsW _ lw
        have mt : MachTree (wArena ar) ws.val[k].val.val := (mtv k hkw hval).resolve_right
          (fun ⟨⟨r, hr⟩, _⟩ => by rw [hkf] at hr; cases hr)
        set n := ws.val[k].val
        set v := vals.val[k]
        rcases hloc hval with ⟨a, b, x, y, hn, hv, hx, hy, ga, gb⟩ |
            ⟨a, b, x, y, hn, hv, hx, hy, ga, gb⟩ | ⟨a, b, x, y, hn, hv, hx, hy, ga, gb⟩ |
            ⟨n1, hn, ns, na, nm, gn⟩
        · -- a compare
          have hnA : (wArena ar')[n.val]? = some (.Sub a b) := wArena_plain hn (by simp [decodeLeaf])
          have hvA : (wArena ar')[v.val]? = some (.Sub x y) :=
            wArena_plain (hv noOvf) (by simp [decodeLeaf])
          obtain ⟨w0, hw0, -, hfp, hklt, hkmt⟩ := machTree_inv' mt
          have e0 : w0 = .Sub a b := by
            rw [prefix_getElem? preW hw0] at hnA; exact Option.some.inj hnA
          subst e0
          cases fw with
          | cmp hn' ha hb hfl hm =>
            rw [hw0] at hn'; cases hn'
            have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
            have fa := hfp a (by simp [kidsW]); have fb := hfp b (by simp [kidsW])
            have wa := DenoteEval.denote_eval hc.pv ha ma
            have wb := DenoteEval.denote_eval hc.pv hb mb
            have h1 := fv'.sub v.val x y hvA
            have ex1 := wordAt a x ga ma fa
            have ex2 := wordAt b y gb mb fb
            intro c
            unfold FlagState.condition
            rw [h1]
            cases c <;> simp only [Reads.condition, BeamcProofs.Sim.cmpCond, hfl, hm, wa, wb, evalC, ex1, ex2, u]
          | add hn' => rw [hw0] at hn'; cases hn'
          | mul hn' => rw [hw0] at hn'; cases hn'
          | same hn' => rw [hw0] at hn'; cases hn'
          | clobber hn' => rw [hw0] at hn'; cases hn'
        · -- an addition
          have hnA : (wArena ar')[n.val]? = some (.Add a b) := wArena_plain hn (by simp [decodeLeaf])
          have hvA : (wArena ar')[v.val]? = some (.Add x y) :=
            wArena_plain (hv noOvf) (by simp [decodeLeaf])
          obtain ⟨w0, hw0, -, hfp, hklt, hkmt⟩ := machTree_inv' mt
          have e0 : w0 = .Add a b := by
            rw [prefix_getElem? preW hw0] at hnA; exact Option.some.inj hnA
          subst e0
          cases fw with
          | add hn' ha hb hfl hx' hm =>
            rw [hw0] at hn'; cases hn'
            have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
            have fa := hfp a (by simp [kidsW]); have fb := hfp b (by simp [kidsW])
            have wa := DenoteEval.denote_eval hc.pv ha ma
            have wb := DenoteEval.denote_eval hc.pv hb mb
            have h1 := fv'.add v.val x y hvA
            have ex1 := wordAt a x ga ma fa
            have ex2 := wordAt b y gb mb fb
            intro c
            rw [h1]
            cases c <;> simp only [Reads.condition, FlagState.condition, BeamcProofs.Sim.FlagSrc.condition, hfl, hx', hm, wa, wb, evalC, ex1, ex2, u, Option.bind_some]
          | cmp hn' => rw [hw0] at hn'; cases hn'
          | mul hn' => rw [hw0] at hn'; cases hn'
          | same hn' => rw [hw0] at hn'; cases hn'
          | clobber hn' => rw [hw0] at hn'; cases hn'
        · -- a multiply
          have hnA : (wArena ar')[n.val]? = some (.Mul a b) := wArena_plain hn (by simp [decodeLeaf])
          have hvA : (wArena ar')[v.val]? = some (.Mul x y) :=
            wArena_plain (hv noOvf) (by simp [decodeLeaf])
          obtain ⟨w0, hw0, -, hfp, hklt, hkmt⟩ := machTree_inv' mt
          have e0 : w0 = .Mul a b := by
            rw [prefix_getElem? preW hw0] at hnA; exact Option.some.inj hnA
          subst e0
          cases fw with
          | mul hn' ha hb hfl hx' hm =>
            rw [hw0] at hn'; cases hn'
            have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
            have fa := hfp a (by simp [kidsW]); have fb := hfp b (by simp [kidsW])
            have wa := DenoteEval.denote_eval hc.pv ha ma
            have wb := DenoteEval.denote_eval hc.pv hb mb
            have h1 := fv'.mul v.val x y hvA
            have ex1 := wordAt a x ga ma fa
            have ex2 := wordAt b y gb mb fb
            intro c
            rw [h1]
            cases c <;> simp only [Reads.condition, FlagState.condition, BeamcProofs.Sim.FlagSrc.condition, hfl, hx', hm, wa, wb, evalC, ex1, ex2, u, Option.bind_some, Option.bind_none]
          | cmp hn' => rw [hw0] at hn'; cases hn'
          | add hn' => rw [hw0] at hn'; cases hn'
          | same hn' => rw [hw0] at hn'; cases hn'
          | clobber hn' => rw [hw0] at hn'; cases hn'
        · -- the flags leaf (or nothing else: `FLAGS-VAL-NOT-FRESH`)
          obtain ⟨w0, hw0, -, -, -, -⟩ := machTree_inv' mt
          cases fw with
          | same hn' hfl hx' hm =>
            have fl : isFlagsLeaf (wArena ar')[n.val]? = true := by
              rw [prefix_getElem? preW hn']; rfl
            have := good_flags gn (MachTree.mono preW mt) fl coh1
            intro c
            rw [← this c]
            cases c <;> simp only [Reads.condition, hfl, hx', hm]
          | cmp hn' =>
            have h1 := prefix_getElem? preW hn'
            rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            cases n1 <;> (try simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, Option.getD_none,
              reduceCtorEq] at h1) <;>
              first
                | exact absurd rfl (ns _ _)
                | exact absurd rfl (na _ _)
                | exact absurd rfl (nm _ _)
                | (split_ifs at h1 <;> simp at h1)
                | skip
          | add hn' =>
            have h1 := prefix_getElem? preW hn'
            rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            cases n1 <;> (try simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, Option.getD_none,
              reduceCtorEq] at h1) <;>
              first
                | exact absurd rfl (ns _ _)
                | exact absurd rfl (na _ _)
                | exact absurd rfl (nm _ _)
                | (split_ifs at h1 <;> simp at h1)
                | skip
          | mul hn' =>
            have h1 := prefix_getElem? preW hn'
            rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            cases n1 <;> (try simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, Option.getD_none,
              reduceCtorEq] at h1) <;>
              first
                | exact absurd rfl (ns _ _)
                | exact absurd rfl (na _ _)
                | exact absurd rfl (nm _ _)
                | (split_ifs at h1 <;> simp at h1)
                | skip
          | clobber hn' => exact absurd hn' (nfr k hkw hkf hval _)
    · have nw : NoWrite ws.val .Flags := by
        intro w hw hl
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        exact hno k hk (by omega) hl
      rw [hf] at hne ⊢
      intro c
      rw [R'.condition_eq_all c, eff.flagsK nw, ← R.condition_eq_all c]
      exact coh1.hm.flags hne c
  case mem =>
    obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    refine ⟨M, by rw [hep.1, step_]; exact hM, ?_⟩
    rw [hmem2, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega), stmem, hRmem, hmem, ← memOld]
    unfold applyWrites
    rw [List.foldl_append]
    refine (fold_memList (fun x => ρ' x.val) (fun a => evalW (wArena ar) E ρ R (a.val + 1) a.val)
      ws.val vals.val addrs.val vs _ hlv hla hvsl ?_).symm
    intro k hk hv hav a wd hl
    obtain ⟨hj, hjw⟩ := memW_at ws.val k hk hl
    have hj' : memIdx ws.val k < vs.length := by rw [hvsl]; exact hj
    obtain ⟨hvn, hcl, hloc⟩ := wok k hv hav hk
    rw [hl] at hloc
    obtain ⟨h8, han, ga, gv⟩ := hloc
    obtain ⟨mta1, mta2⟩ := mta k hk a wd hl
    refine ⟨hj', wordAt a _ ga mta1 mta2, ?_⟩
    by_cases hval : ws.val[k].val = ssa_sym.sym.NONE
    · obtain ⟨⟨hx0, kk, hkk⟩, nr, -⟩ := hcl hval noOvf
      show ρ' vals.val[k].val = _
      rw [freshW _ kk hx0 hkk]
      show freshWord R R' n0 st1 ws.val vals.val vs vals.val[k].val = _
      unfold freshWord
      rw [dif_neg (fun ⟨r', h1, _⟩ => nr r' h1)]
      have ex : ∃ k', ∃ hk' : k' < ws.val.length, ws.val[k'].val = ssa_sym.sym.NONE ∧
          (vals.val.getD k' 0#u32).val = vals.val[k].val :=
        ⟨k, hk, hval, by rw [List.getD_eq_getElem]⟩
      rw [dif_pos ex]
      obtain ⟨hk', hn', he'⟩ := Classical.choose_spec ex
      have hkk' : Classical.choose ex = k := by
        have hl' : Classical.choose ex < vals.val.length := by omega
        rw [List.getD_eq_getElem _ _ hl'] at he'
        exact hinj noOvf _ k hl' hv hk' hk hn' hval (UScalar.eq_of_val_eq he')
      rw [hkk', List.getElem?_eq_getElem hk]
      simp only [Option.map_some, hl]
      rw [List.getD_eq_getElem _ _ hj']
    · have hw' := hvs (memIdx ws.val k) hj hj' (by rw [hjw]; exact fun e => hval (UScalar.eq_of_val_eq (by rw [e, none_val]; rfl)))
      rw [hw']
      simp only [hjw]
      exact wordAt _ _ (gv hval) ((mtv k hk hval).resolve_right
        (fun ⟨⟨r, hr⟩, _⟩ => by rw [hl] at hr; cases hr)) (nfv k hk hval (by rw [hl]; simp))

/-- **The segment step keeps a coherent valuation.** -/
theorem segStep (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (eff : StepEffect (wArena ar) E R R' ws.val)
    (mtv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      MachTree (wArena ar) ws.val[k].val.val ∨
        (∃ r, ws.val[k].loc = .Reg r) ∧ TermCmpNode (wArena ar) ws.val[k].val.val)
    (cmp : CmpWrites (wArena ar) ws.val → CmpInv (wArena ar) E ρ ∧ CmpAt E.cmpMem R st)
    (nfv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → ws.val[k].loc ≠ .Flags →
      isFlagsLeaf (wArena ar)[ws.val[k].val.val]? = false)
    (mta : ∀ k (hk : k < ws.val.length) a wd, ws.val[k].loc = .Mem a wd →
      MachTree (wArena ar) a.val ∧ isFlagsLeaf (wArena ar)[a.val]? = false)
    (nfr : ∀ k (hk : k < ws.val.length), ws.val[k].loc = .Flags → ws.val[k].val ≠ ssa_sym.sym.NONE →
      ∀ kk, (wArena ar)[ws.val[k].val.val]? ≠ some (.Fresh kk))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    ∃ E' ρ' φ', Coh Zn R' ar' st' E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧ Keeps E E' ∧
      -- CMPMEM-COH (P1 12-16): the new environment and valuation are the extension `Ex` / `ρx`.
      ∃ fv flv, E' = Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv ∧
        ρ' = ρx (wArena ar') ar.nodes.val.length E ρ φ fv flv := by
  obtain ⟨E', ρ', φ', h1, -⟩ := segStep_full R R' hc ba bm rb h eff mtv cmp nfv mta nfr wf fu opq
    noOvf small nnv
  exact ⟨E', ρ', φ', h1⟩

end BeamcProofs.CertCheck.SegStep
