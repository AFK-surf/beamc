import BeamcProofs.CertCheck.Coh
import BeamcProofs.CertCheck.LeafDecode
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.SubstMemo

/-!
# `rebuild` is sound node by node (rule 5)

`rebuild_sound`: `certcheck_mach.rebuild` moves the state along `Step` and, with every memo entry
`Good` and every child memoized, its non-`NONE` result is `Good` for the node (`RebuildSound`,
`SubstMemo.lean`), for the universal `Good` of `Coh.lean`. This instantiates `subst_sound`.

The cases: a word-arithmetic node goes through `Arena::add` / `alu` (`add_sound`, `alu_sound`
against the final arena, `SumVal.ofPathVal`), `Shift` / `SetCC` through `intern` and their
`PathVal` equation; a flags branch through φ (`FlagsVal`); the read leaves through `HoldsM`
(registers: `reg_get`, flags: the flags node, memory: `mem_read`). Nodes outside a machine tree
(`Op`, `Fails`, `Load`, non-leaf `Opaque`, value leaves) only need `Step`.
-/

namespace BeamcProofs.CertCheck.Rebuild

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.Sim (shiftVal cmpCond boolWord)
open BeamcProofs.CertCheck.SubstMemo (KidsDone memo_get_mem RebuildSound)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

local macro "okv " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨e1, e2, e3⟩ := e
             subst e1 e2 e3))

/-- A tuple-pattern bind (`let (a, b) ← x; g a b`) that succeeded. -/
theorem bind2 {α β γ : Type} {x : Result (α × β)} {g : α → β → Result γ} {y : γ}
    (h : (do let (a, b) ← x; g a b) = ok y) : ∃ a b, x = ok (a, b) ∧ g a b = ok y := by
  obtain ⟨⟨a, b⟩, hx, hg⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨a, b, hx, hg⟩

/-! ## Children through the memo -/

theorem m_of_ne {memo : Slice (U32 × U32)} {x i : U32} (hne : x ≠ ssa_sym.sym.NONE)
    (h : certcheck_mach.m memo x = ok i) : certcheck_mach.memo_get memo x = ok i := by
  unfold certcheck_mach.m at h
  rw [if_neg hne] at h
  exact h

/-- **A memoized child is `Good`** in a later state. -/
theorem kid_good {R : Reads} {ar ar1 : Arena} {st st1 : MState} {memo : Slice (U32 × U32)}
    {top : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node} {kids : Array U32 3#usize} {k : Nat}
    (hk : k < kids.val.length) {i : U32}
    (hgood : ∀ p ∈ memo.val, Good R ar st p.1 p.2) (kd : KidsDone ar memo top)
    (hn : ssa_sym.sym.Arena.get ar top = ok n) (hc : certcheck_mach.children n = ok kids)
    (hne : kids.val[k] ≠ ssa_sym.sym.NONE) (hm : certcheck_mach.m memo kids.val[k] = ok i)
    (hs : Step (ar, st) (ar1, st1)) : Good R ar1 st1 kids.val[k] i := by
  obtain ⟨v, hv, hvne⟩ := kd n kids hn hc k hk hne
  have hm' := m_of_ne hne hm
  rw [hm'] at hv
  have e := Result.ok_injective hv
  subst e
  exact good_mono R ar st ar1 st1 _ _ hs (hgood _ (memo_get_mem hm' hvne))

/-- A `Good` child that is not the flags leaf: its result's word is the child's word. -/
theorem good_word {R : Reads} {ar : Arena} {st : MState} {x r : U32} (g : Good R ar st x r)
    (mt : MachTree (wArena ar) x.val) (nf : isFlagsLeaf ((wArena ar)[x.val]?) = false)
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ) :
    ρ r.val = evalC (wArena ar) E ρ R x.val := by
  have := g.2 mt E ρ φ hc
  unfold GoodV at this
  rw [if_neg (by rw [nf]; simp)] at this
  exact this

/-- A `Good` flags leaf: its result is the flags node whose φ is the machine's flag state. -/
theorem good_flags {R : Reads} {ar : Arena} {st : MState} {x r : U32} (g : Good R ar st x r)
    (mt : MachTree (wArena ar) x.val) (fl : isFlagsLeaf ((wArena ar)[x.val]?) = true)
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ) :
    R.CondEquiv (φ r.val) := by
  have := g.2 mt E ρ φ hc
  unfold GoodV at this
  rw [if_pos fl] at this
  exact this

theorem machTree_inv {ar : WArena} {x : Nat} (mt : MachTree ar x) :
    ∃ w, ar[x]? = some w ∧ allowedW w = true ∧ flagsPlaced ar w ∧
      (∀ k ∈ kidsW w, k.val < x) ∧ (∀ k ∈ kidsW w, MachTree ar k.val) := by
  cases mt with
  | mk hw ha hf hlt hmt => exact ⟨_, hw, ha, hf, hlt, hmt⟩

/-- The word arena at an existing extracted node with no read-leaf decoding. -/
theorem w_plain {ar : Arena} {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[i]? = some n) (hd : decodeLeaf n = none) :
    (wArena ar)[i]? = some (ofExtracted n) := by
  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn]
  simp [ofExtractedLeaf, hd]

theorem top_lt_none {ar : Arena} {x : Nat} (hx : x < ar.nodes.val.length)
    (small : ar.nodes.val.length ≤ 4294967295) : x < 4294967295 := by omega

/-! ## Word arithmetic -/

/-- **A two-child word node** (`Add` … `Mul`): its result's word is the node's function of the
children's results, which is the node's word at this step. -/
theorem binop_good {R : Reads} {ar ar1 : Arena} {st : MState} {memo : Slice (U32 × U32)}
    {top a b i i1 x1 : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node} {w : WNode}
    {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hgood : ∀ p ∈ memo.val, Good R ar st p.1 p.2) (kd : KidsDone ar memo top)
    (hn : ssa_sym.sym.Arena.get ar top = ok n)
    (hc : certcheck_mach.children n = ok (Array.make 3#usize [a, b, ssa_sym.sym.NONE]))
    (hw : (wArena ar)[top.val]? = some w) (hkw : kidsW w = [a, b])
    (hplace : a.val < top.val → b.val < top.val → flagsPlaced (wArena ar1) w →
      isFlagsLeaf (wArena ar1)[a.val]? = false ∧ isFlagsLeaf (wArena ar1)[b.val]? = false)
    (hnf : isFlagsLeaf (some w) = false)
    (hev : ∀ (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (g : Nat → BitVec 64),
      isFlagsLeaf A[a.val]? = false → isFlagsLeaf A[b.val]? = false → allowedW w = true →
      evalNode A E ρ R g top.val (some w) = f (g a.val) (g b.val))
    (hia : certcheck_mach.m memo a = ok i) (hib : certcheck_mach.m memo b = ok i1)
    (hs : Step (ar, st) (ar1, st))
    (hval : ∀ {Zn} E ρ φ, Coh Zn R ar1 st E ρ φ → allowedW w = true →
      ρ x1.val = f (ρ i.val) (ρ i1.val)) :
    Good R ar1 st top x1 := by
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  refine ⟨lt_of_lt_of_le hlt hs.1.1.length_le, fun mt {_} E ρ φ hcoh => ?_⟩
  have hw1 : (wArena ar1)[top.val]? = some w := by rw [wArena_getElem?_of_lt hs.1.1 hlt, hw]
  unfold GoodV
  rw [hw1, if_neg (by rw [hnf]; simp)]
  obtain ⟨w', hw', hal, hfp, hklt, hkmt⟩ := machTree_inv mt
  rw [hw1] at hw'
  cases hw'
  have ha : a ∈ kidsW w := by rw [hkw]; simp
  have hb : b ∈ kidsW w := by rw [hkw]; simp
  obtain ⟨nfa, nfb⟩ := hplace (hklt a ha) (hklt b hb) hfp
  have topSmall : top.val < 4294967295 := by
    have h1 := hcoh.small
    have h2 : ar.nodes.val.length ≤ ar1.nodes.val.length := hs.1.1.length_le
    omega
  have hane : a ≠ ssa_sym.sym.NONE := fun e => by
    have := hklt a ha; rw [e, none_val] at this; omega
  have hbne : b ≠ ssa_sym.sym.NONE := fun e => by
    have := hklt b hb; rw [e, none_val] at this; omega
  have ga := kid_good (k := 0) (by simp [Array.make]) hgood kd hn hc hane hia hs
  have gb := kid_good (k := 1) (by simp [Array.make]) hgood kd hn hc hbne hib hs
  have wa := good_word ga (hkmt a ha) nfa hcoh
  have wb := good_word gb (hkmt b hb) nfb hcoh
  unfold evalC
  simp only [evalW]
  rw [hw1, hev _ _ _ _ nfa nfb hal]
  try dsimp only
  rw [evalW_stable (List.prefix_refl _) (hkmt a ha) top.val (hklt a ha),
    evalW_stable (List.prefix_refl _) (hkmt b hb) top.val (hklt b hb)]
  unfold evalC at wa wb
  rw [hval E ρ φ hcoh hal, wa, wb]
  rfl

/-! ## Fresh nodes and the register leaf -/

/-- `fresh` grows the arena and keeps `overflow` once set (no `FreshBound` needed). -/
theorem fresh_grow {ar ar' : Arena} {id : U32} (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
      (ar'.overflow = false → id.val = ar.nodes.val.length) := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · okc h
    exact ⟨List.prefix_refl _, fun _ => rfl, fun hc => by simp at hc⟩
  · obtain ⟨id', hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have hidv : id'.val = ar.nodes.val.length := by
      have e := Result.ok_injective hid
      rw [← e]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    okc h
    have hv' := BeamcProofs.Ssa.push_ok _ _ _ hv
    exact ⟨by show ar.nodes.val <+: v.val; rw [hv']; exact List.prefix_append _ _,
      fun ho => ho, fun _ => hidv⟩

/-- **`reg_get` records what it returns** (no sortedness needed): `r` holds the result in the new
state, every old entry stays, and only the arena (a fresh node) and the register table change. -/
theorem reg_get_holds {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) :
    Step (ar, st) (ar', st') ∧ RegHolds st' r.val x.val := by
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have ins : (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') →
      Step (ar, st) (ar', st') ∧ RegHolds st' r.val x.val := by
    intro h
    obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨-, hvv⟩ := BeamcProofs.CertCheck.RegFile.insert_pair_eq hv
    obtain ⟨pre, ovf, -⟩ := fresh_grow hf
    refine ⟨⟨⟨pre, ovf⟩, fun r' y ⟨e, he, h1, h2⟩ => ⟨e, ?_, h1, h2⟩, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      ⟨(r, x1), ?_, rfl, rfl⟩⟩
    · show e ∈ v.val
      rw [hvv]
      rw [← List.take_append_drop i.val st.regs.val] at he
      rcases List.mem_append.mp he with m | m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    · show (r, x1) ∈ v.val
      rw [hvv]; simp
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, hkv⟩ := vidx_ok _ _ _ hidx
    change (if k = r then ok (v, ar, st) else _) = _ at h
    split at h
    · rename_i hk
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨step_refl _, (k, _), by rw [hkv]; exact List.getElem_mem hl, by rw [hk], rfl⟩
    · exact ins h
  · exact ins h

/-- **A one-child word node** (`Shift`). -/
theorem unop_good {R : Reads} {ar ar1 : Arena} {st : MState} {memo : Slice (U32 × U32)}
    {top a i x1 : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node} {w : WNode}
    {f : BitVec 64 → BitVec 64}
    (hgood : ∀ p ∈ memo.val, Good R ar st p.1 p.2) (kd : KidsDone ar memo top)
    (hn : ssa_sym.sym.Arena.get ar top = ok n)
    (hc : certcheck_mach.children n =
      ok (Array.make 3#usize [a, ssa_sym.sym.NONE, ssa_sym.sym.NONE]))
    (hw : (wArena ar)[top.val]? = some w) (hkw : kidsW w = [a])
    (hplace : ∀ A : WArena, flagsPlaced A w → isFlagsLeaf A[a.val]? = false)
    (hnf : isFlagsLeaf (some w) = false)
    (hev : ∀ (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (g : Nat → BitVec 64),
      allowedW w = true → evalNode A E ρ R g top.val (some w) = f (g a.val))
    (hia : certcheck_mach.m memo a = ok i)
    (hs : Step (ar, st) (ar1, st))
    (hval : ∀ {Zn} E ρ φ, Coh Zn R ar1 st E ρ φ → allowedW w = true → ρ x1.val = f (ρ i.val)) :
    Good R ar1 st top x1 := by
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  refine ⟨lt_of_lt_of_le hlt hs.1.1.length_le, fun mt {_} E ρ φ hcoh => ?_⟩
  have hw1 : (wArena ar1)[top.val]? = some w := by rw [wArena_getElem?_of_lt hs.1.1 hlt, hw]
  unfold GoodV
  rw [hw1, if_neg (by rw [hnf]; simp)]
  obtain ⟨w', hw', hal, hfp, hklt, hkmt⟩ := machTree_inv mt
  rw [hw1] at hw'
  cases hw'
  have ha : a ∈ kidsW w := by rw [hkw]; simp
  have nfa := hplace _ hfp
  have topSmall : top.val < 4294967295 := by
    have h1 := hcoh.small
    have h2 : ar.nodes.val.length ≤ ar1.nodes.val.length := hs.1.1.length_le
    omega
  have hane : a ≠ ssa_sym.sym.NONE := fun e => by
    have := hklt a ha; rw [e, none_val] at this; omega
  have ga := kid_good (k := 0) (by simp [Array.make]) hgood kd hn hc hane hia hs
  have wa := good_word ga (hkmt a ha) nfa hcoh
  unfold evalC
  simp only [evalW]
  rw [hw1, hev _ _ _ _ hal]
  try dsimp only
  rw [evalW_stable (List.prefix_refl _) (hkmt a ha) top.val (hklt a ha)]
  unfold evalC at wa
  rw [hval E ρ φ hcoh hal, wa]
  rfl

/-- **A node `rebuild` returns unchanged** (constants, environment leaves): its word is ρ's. -/
theorem same_good {R : Reads} {ar : Arena} {st : MState} {top : U32} {w : WNode}
    (hlt : top.val < ar.nodes.val.length) (hw : (wArena ar)[top.val]? = some w)
    (hnf : isFlagsLeaf (some w) = false)
    (hev : ∀ (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (g : Nat → BitVec 64),
      evalNode A E ρ R g top.val (some w) = ρ top.val) :
    Good R ar st top top := by
  refine ⟨hlt, fun _ {_} E ρ φ _ => ?_⟩
  unfold GoodV
  rw [hw, if_neg (by rw [hnf]; simp)]
  unfold evalC
  simp only [evalW]
  rw [hw, hev]

/-- **A node outside every machine tree**: `Good` holds vacuously past its index. -/
theorem outside_good {R : Reads} {ar ar1 : Arena} {st : MState} {top x : U32} {w : WNode}
    (hlt : top.val < ar.nodes.val.length) (pre : ar.nodes.val <+: ar1.nodes.val)
    (hw : (wArena ar)[top.val]? = some w) (hna : allowedW w = false) :
    Good R ar1 st top x := by
  refine ⟨lt_of_lt_of_le hlt pre.length_le, fun mt _ _ _ _ => ?_⟩
  obtain ⟨w', hw', hal, -⟩ := machTree_inv mt
  rw [wArena_getElem?_of_lt pre hlt, hw] at hw'
  cases hw'
  rw [hna] at hal
  cases hal

/-! ## The memory leaf (from `mem_read`'s meaning) -/

/-- What the memory read leaf needs: `mem_read` on the resolved address moves along `Step` and
its non-`NONE` result is the leaf's word. Discharged by `MemReadSem` (`mem_read_sem`) against
`HoldsM.mem`. -/
def MemLeafOK (R : Reads) : Prop :=
  ∀ (ar ar1 : Arena) (st : MState) (memo : Slice (U32 × U32)) (top a i x1 : U32) (wd : U8)
    (n : BeamcCore.Opt.ssa_sym.sym.Node), ssa_sym.sym.Arena.get ar top = ok n →
    certcheck_mach.leaf n = ok (some (.Mem a wd)) →
    certcheck_mach.m memo a = ok i →
    certcheck_mach.mem_read ar st i wd = ok (x1, ar1) →
    Step (ar, st) (ar1, st) ∧ (x1 ≠ ssa_sym.sym.NONE →
      (∀ p ∈ memo.val, Good R ar st p.1 p.2) → KidsDone ar memo top → Good R ar1 st top x1)

theorem u_ofNat32 (r : U32) : u ⟨BitVec.ofNat 32 r.val⟩ = r.val := by
  show (BitVec.ofNat 32 r.val).toNat = r.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]

/-- `Step` for a row that only interns (state unchanged). -/
theorem step_of_grows {ar ar1 : Arena} {st : MState}
    (g : BeamcProofs.CertCheck.AddSound.Grows ar ar1) : Step (ar, st) (ar1, st) :=
  ⟨g, fun _ _ h => h, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


/-! ## `SetCC`: node equality, the flags leaf, condition codes -/

set_option maxHeartbeats 3000000 in
theorem node_eq_refl (a : BeamcCore.Opt.ssa_sym.sym.Node) :
    ssa_sym.sym.Node.Insts.CoreCmpPartialEqNode.eq a a = ok true := by
  unfold ssa_sym.sym.Node.Insts.CoreCmpPartialEqNode.eq
  cases a <;> simp [read_discriminant, BeamcCore.Opt.ssa_sym.sym.Node.read_discriminant,
    core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU16.eq,
    core.cmp.impls.PartialEqU64.eq, core.cmp.impls.PartialEqI64.eq, core.cmp.impls.PartialEqBool.eq,
    lift]

theorem node_eq_false {a b : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Node.Insts.CoreCmpPartialEqNode.eq a b = ok false) : a ≠ b := by
  intro e; subst e; rw [node_eq_refl] at h; simp at h

/-- The flags read leaf. -/
abbrev flagsNode : BeamcCore.Opt.ssa_sym.sym.Node :=
  .Opaque certcheck_mach.OPQ_IN_FLAGS ssa_sym.sym.NONE ssa_sym.sym.NONE

theorem in_flags_eq : certcheck_mach.in_flags = ok flagsNode := rfl

theorem ofExtractedLeaf_flags (n : BeamcCore.Opt.ssa_sym.sym.Node) :
    isFlagsLeaf (some (ofExtractedLeaf n)) = true ↔ n = flagsNode := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := BeamcProofs.CertCheck.LeafDecode.consts
  constructor
  · intro h
    cases n <;> simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isFlagsLeaf] at h
    rename_i k a b
    simp only [flagsNode, c1, c5]
    split_ifs at h with h1 h2 h3 <;> simp [isFlagsLeaf, Option.getD] at h
    obtain ⟨hk, ha, hb⟩ := h1
    congr 1 <;> apply UScalar.eq_of_val_eq <;> simp [hk, ha, hb]
  · intro h; subst h
    simp only [flagsNode, c1, c5, ofExtractedLeaf, decodeLeaf]
    rfl

theorem flags_leaf_iff (ar : Arena) (i : Nat) :
    isFlagsLeaf ((wArena ar)[i]?) = true ↔ ar.nodes.val[i]? = some flagsNode := by
  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?]
  cases hi : ar.nodes.val[i]? with
  | none => simp [isFlagsLeaf]
  | some n => simp only [Option.map, Option.some.injEq]; exact ofExtractedLeaf_flags n

theorem cond_ok {c : Nat} {cond : beamc_core.mach.Cond} (hc : c ≤ 11)
    (h : condOfCode c = some cond) :
    cond ≠ .MulOvf ∧ ∀ x y, ∃ r, cmpCond cond x y = some r := by
  interval_cases c <;> simp [condOfCode] at h <;> subst h <;>
    exact ⟨(fun h => by cases h), (fun x y => ⟨_, rfl⟩)⟩

theorem cond_some {c : Nat} (hc : c ≤ 11) : ∃ cond, condOfCode c = some cond := by
  interval_cases c <;> simp [condOfCode]

theorem cond_some12 {c : Nat} (hc : c ≤ 12) : ∃ cond, condOfCode c = some cond := by
  interval_cases c <;> simp [condOfCode]

/-! ## `rebuild_sound` -/

open BeamcProofs.CertCheck.AddSound (add_sound alu_sound intern_grows aluW sgn Grows) in
open BeamcProofs.CertCheck.PathValBridge (SumVal.ofPathVal) in
set_option maxHeartbeats 3000000 in
/-- **`rebuild` is sound** for the universal `Good` (the memory leaf through `MemLeafOK`). -/
theorem rebuild_sound (R : Reads) (memOK : MemLeafOK R) : RebuildSound (Good R) Step := by
  intro ar st memo top r ar' st' h
  unfold certcheck_mach.rebuild at h
  replace h := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
  cases o with
  | some l =>
    have hwl : (wArena ar)[top.val]? = some (BeamcProofs.CertCheck.LeafDecode.leafW l) := by
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn']
      simp [ofExtractedLeaf, dec]
    cases l with
    | Reg rg =>
      obtain ⟨hs, hold⟩ := reg_get_holds h
      refine ⟨hs, fun _ _ _ => ⟨lt_of_lt_of_le hlt hs.1.1.length_le, fun _ {_} E ρ φ hc => ?_⟩⟩
      have hw : (wArena ar')[top.val]? = some (.InReg ⟨BitVec.ofNat 32 rg.val⟩) := by
        rw [wArena_getElem?_of_lt hs.1.1 hlt, hwl]; rfl
      unfold GoodV
      rw [hw, if_neg (by simp [isFlagsLeaf])]
      unfold evalC
      simp only [evalW]
      rw [hw]
      show ρ r.val = R.reg (u ⟨BitVec.ofNat 32 rg.val⟩)
      rw [u_ofNat32]
      exact (hc.hm.regs rg.val r.val hold).symm
    | Flags =>
      try dsimp only at h
      have hw0 : (wArena ar)[top.val]? = some .InFlags := hwl
      split at h
      · rename_i hnone
        obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        obtain ⟨pre, ovf, -⟩ := fresh_grow hf
        have hs : Step (ar, st) (ar1, { st with flags := x1 }) :=
          ⟨⟨pre, ovf⟩, fun _ _ h => h, fun hne => absurd hnone hne, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        refine ⟨hs, fun hr _ _ => ⟨lt_of_lt_of_le hlt pre.length_le, fun _ {_} E ρ φ hc => ?_⟩⟩
        unfold GoodV
        rw [wArena_getElem?_of_lt pre hlt, hw0, if_pos (show isFlagsLeaf (some WNode.InFlags) = true from rfl)]
        exact hc.hm.flags (fun e => hr (UScalar.eq_of_val_eq (by rw [e, none_val])))
      · rename_i hsome
        okc h
        refine ⟨step_refl _, fun hr _ _ => ⟨hlt, fun _ {_} E ρ φ hc => ?_⟩⟩
        unfold GoodV
        rw [hw0, if_pos (show isFlagsLeaf (some WNode.InFlags) = true from rfl)]
        exact hc.hm.flags (fun e => hr (UScalar.eq_of_val_eq (by rw [e, none_val])))
    | Mem a wd =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      exact memOK ar ar1 st memo top a i x1 wd n hn ho hi hm
  | none =>
    have hd : decodeLeaf n = none := by simpa using dec
    have hw := w_plain hn' hd
    have two : ∀ {A : WArena} {w : WNode} {a b : U32}, kidsW w = [a, b] → flagsPlaced A w →
        (∀ c x y, w ≠ .SetCC c x y) →
        isFlagsLeaf A[a.val]? = false ∧ isFlagsLeaf A[b.val]? = false := by
      intro A w a b hk hf hns
      have hf' : ∀ k ∈ kidsW w, isFlagsLeaf A[k.val]? = false := by
        cases w <;> first | exact absurd rfl (hns _ _ _) | exact hf | simpa [flagsPlaced] using hf
      rw [hk] at hf'
      exact ⟨hf' a (by simp), hf' b (by simp)⟩
    cases n
    case Add a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      obtain ⟨pre, ovf, -⟩ := add_sound (ρ := fun _ => 0) hop
      exact ⟨step_of_grows ⟨pre, ovf⟩, fun _ hgood kd =>
        binop_good (f := (· + ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows ⟨pre, ovf⟩) (fun E ρ φ hc _ => by
            have := (add_sound (ρ := ρ) hop).2.2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf
            simpa [sgn] using this)⟩
    case Sub a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      obtain ⟨pre, ovf, -⟩ := add_sound (ρ := fun _ => 0) hop
      exact ⟨step_of_grows ⟨pre, ovf⟩, fun _ hgood kd =>
        binop_good (f := (· - ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows ⟨pre, ovf⟩) (fun E ρ φ hc _ => by
            have := (add_sound (ρ := ρ) hop).2.2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf
            simpa [sgn, BitVec.sub_eq_add_neg] using this)⟩
    case And a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := (alu_sound (ρ := fun _ => 0) hop).1
      exact ⟨step_of_grows g, fun _ hgood kd =>
        binop_good (f := (· &&& ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows g) (fun E ρ φ hc _ =>
            (alu_sound (ρ := ρ) hop).2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf)⟩
    case Or a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := (alu_sound (ρ := fun _ => 0) hop).1
      exact ⟨step_of_grows g, fun _ hgood kd =>
        binop_good (f := (· ||| ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows g) (fun E ρ φ hc _ =>
            (alu_sound (ρ := ρ) hop).2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf)⟩
    case Xor a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := (alu_sound (ρ := fun _ => 0) hop).1
      exact ⟨step_of_grows g, fun _ hgood kd =>
        binop_good (f := (· ^^^ ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows g) (fun E ρ φ hc _ =>
            (alu_sound (ρ := ρ) hop).2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf)⟩
    case Mul a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := (alu_sound (ρ := fun _ => 0) hop).1
      exact ⟨step_of_grows g, fun _ hgood kd =>
        binop_good (f := (· * ·)) hgood kd hn rfl hw rfl
          (fun _ _ hf => two rfl hf (fun _ _ _ h => by cases h)) rfl (fun _ _ _ _ _ _ _ => rfl) hi hi1
          (step_of_grows g) (fun E ρ φ hc _ =>
            (alu_sound (ρ := ρ) hop).2 ar1 (SumVal.ofPathVal hc.pv hc.small)
              (List.prefix_refl _) hc.noOvf)⟩
    case Shift sc a k =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := intern_grows hint
      refine ⟨step_of_grows g, fun _ hgood kd =>
        unop_good (f := fun x => match shiftOfCode sc.val with
          | some op => shiftVal op x (k.val % 64) | none => 0)
          hgood kd hn rfl hw rfl
          (fun A hf => (show ∀ k ∈ [a], isFlagsLeaf A[k.val]? = false from hf) a (by simp))
          rfl ?_ hi (step_of_grows g) ?_⟩
      · intro A E ρ g' hal
        simp only [allowedW, ofExtracted, Option.isSome_iff_exists] at hal
        obtain ⟨op, hop⟩ := hal
        simp only [evalNode, ofExtracted, hop]
        rfl
      · intro _ E ρ φ hc hal
        simp only [allowedW, ofExtracted, Option.isSome_iff_exists] at hal
        obtain ⟨op, hop⟩ := hal
        obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hint
        have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
        simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
        simp only [hop]
        exact hc.pv.shift x1.val sc i k op hx hop
    case Op o a b =>
      -- Value-side operations are not machine nodes: `rebuild` returns `NONE`.
      try dsimp only at h
      okv h
      exact ⟨step_refl _, fun hr _ _ => absurd rfl hr⟩
    case Fails o a b =>
      -- Value-side operations are not machine nodes: `rebuild` returns `NONE`.
      try dsimp only at h
      okv h
      exact ⟨step_refl _, fun hr _ _ => absurd rfl hr⟩
    case Load a e =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have g := intern_grows hint
      exact ⟨step_of_grows g, fun _ _ _ => outside_good hlt g.1 hw rfl⟩
    case Opaque o a b =>
      -- A segment's term comparison is re-keyed by the current epoch and write count (or `NONE`
      -- once out of keys); any other opaque node is re-interned. Neither is a machine node.
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · split at h
        · okv h
          exact ⟨step_refl _, fun hr _ _ => absurd rfl hr⟩
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · okv h
          exact ⟨step_refl _, fun hr _ _ => absurd rfl hr⟩
        iterate 9 obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        have g := intern_grows hint
        exact ⟨step_of_grows g, fun _ _ _ => outside_good hlt g.1 hw rfl⟩
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        have g := intern_grows hint
        exact ⟨step_of_grows g, fun _ _ _ => outside_good hlt g.1 hw rfl⟩
    case SetCC c a b =>
      try dsimp only at h
      obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [in_flags_eq] at hn2
      have e2 := Result.ok_injective hn2
      subst e2
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fa, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
      have faT : fa = true → ar.nodes.val[a.val]? = some flagsNode ∧
          ar.nodes.val[b.val]? = some flagsNode := by
        intro e
        subst e
        split at hfa
        · rename_i hb1t
          subst hb1t
          obtain ⟨n3, hn3, hfa⟩ := (bind_eq_ok _ _ _).mp hfa
          exact ⟨by rw [← BeamcProofs.CertCheck.Samples.node_eq_true hb1]; exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn1,
            by rw [← BeamcProofs.CertCheck.Samples.node_eq_true hfa]; exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn3⟩
        · simp at hfa
      have faF : fa = false → ¬ (ar.nodes.val[a.val]? = some flagsNode ∧
          ar.nodes.val[b.val]? = some flagsNode) := by
        rintro e ⟨ha, hb⟩
        subst e
        have g1 := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
        rw [ha] at g1
        cases g1
        rw [node_eq_refl] at hb1
        have e1 := Result.ok_injective hb1
        subst e1
        split at hfa
        · obtain ⟨n3, hn3, hfa⟩ := (bind_eq_ok _ _ _).mp hfa
          have g2 := BeamcProofs.CertCheck.ArenaFacts.get_ok hn3
          rw [hb] at g2
          cases g2
          rw [node_eq_refl] at hfa
          simp at hfa
        · rename_i hne; exact hne rfl
      split at h
      · -- a branch on the flags
        rename_i hft
        obtain ⟨hA, hB⟩ := faT hft
        obtain ⟨fl, hfl, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n3, hn3, h⟩ := (bind_eq_ok _ _ _).mp h
        have hn3' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn3
        -- what both sub-branches share: the flags leaf `a` gives φ fl, the node is a flags SetCC
        have common : ∀ ar1 : Arena, Grows ar ar1 → ∀ {Zn} E ρ φ, Coh Zn R ar1 st E ρ φ →
            MachTree (wArena ar1) top.val → (∀ p ∈ memo.val, Good R ar st p.1 p.2) →
            KidsDone ar memo top →
            ∃ cond, condOfCode c.val = some cond ∧ c.val ≤ 12 ∧ R.CondEquiv (φ fl.val) ∧
              evalC (wArena ar1) E ρ R top.val = optWord (R.condition cond) := by
          intro ar1 g _ E ρ φ hc mt hgood kd
          have hw1 : (wArena ar1)[top.val]? = some (.SetCC c a b) := by
            rw [wArena_getElem?_of_lt g.1 hlt, hw]; rfl
          obtain ⟨w', hw', hal, hfp, hklt, hkmt⟩ := machTree_inv mt
          rw [hw1] at hw'
          cases hw'
          have hc12 : c.val ≤ 12 := by simpa [allowedW] using hal
          obtain ⟨cond, hcond⟩ := cond_some12 hc12
          have ha : a ∈ kidsW (.SetCC c a b) := by simp [kidsW]
          have topSmall : top.val < 4294967295 := by
            have h1 := hc.small
            have h2 : ar.nodes.val.length ≤ ar1.nodes.val.length := g.1.length_le
            omega
          have hane : a ≠ ssa_sym.sym.NONE := fun e => by
            have := hklt a ha; rw [e, none_val] at this; omega
          have ga := kid_good (k := 0) (by simp [Array.make]) hgood kd hn rfl hane hfl
            (step_of_grows g)
          have fla : isFlagsLeaf ((wArena ar1)[a.val]?) = true :=
            (flags_leaf_iff ar1 a.val).mpr (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hA)
          have flb : isFlagsLeaf ((wArena ar1)[b.val]?) = true :=
            (flags_leaf_iff ar1 b.val).mpr (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hB)
          refine ⟨cond, hcond, hc12, good_flags ga (hkmt a ha) fla hc, ?_⟩
          unfold evalC
          simp only [evalW]
          rw [hw1]
          simp only [evalNode, ofExtracted, hcond, u, fla, flb, and_self, if_true]
        by_cases hsub : ∃ p q, n3 = .Sub p q
        · obtain ⟨p, q, rfl⟩ := hsub
          try dsimp only at h
          split at h
          · rename_i hc11b
            have hc11 : c.val ≤ 11 := by simpa using hc11b
            obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
            okv h
            have g := intern_grows hint
            refine ⟨step_of_grows g, fun _ hgood kd => ⟨lt_of_lt_of_le hlt g.1.length_le,
              fun mt {_} E ρ φ hc => ?_⟩⟩
            obtain ⟨cond, hcond, hc12, hflag, hev⟩ := common ar1 g E ρ φ hc mt hgood kd
            unfold GoodV
            rw [wArena_getElem?_of_lt g.1 hlt, hw, if_neg (by simp [isFlagsLeaf, ofExtracted]), hev,
              hflag cond]
            have hsubW : (wArena ar1)[fl.val]? = some (.Sub p q) := by
              have := BeamcProofs.CertCheck.PathValBridge.w_of
                (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hn3')
              simpa [ofExtractedLeaf, decodeLeaf, ofExtracted] using this
            have h1 := hc.fv.sub fl.val p q hsubW
            obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hint
            have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
            simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
            obtain ⟨r0, hr0⟩ := (cond_ok hc11 hcond).2 (ρ (u p)) (ρ (u q))
            rw [hc.pv.setCC x1.val c p q cond r0 hx hcond hr0]
            unfold FlagState.condition
            rw [h1]
            simp [hr0, optWord]
          · obtain ⟨ci0, hci0, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨ci, ar1, himm, h⟩ := bind2 h
            obtain ⟨x1, ar2, hint, h⟩ := bind2 h
            okv h
            have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
            have g2 := intern_grows hint
            have g : Grows ar ar2 := ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
            refine ⟨step_of_grows g, fun _ hgood kd => ⟨lt_of_lt_of_le hlt g.1.length_le,
              fun mt {_} E ρ φ hc => ?_⟩⟩
            obtain ⟨cond, hcond, hc12, hflag, hev⟩ := common ar2 g E ρ φ hc mt hgood kd
            unfold GoodV
            rw [wArena_getElem?_of_lt g.1 hlt, hw,
              if_neg (by simp [isFlagsLeaf, ofExtracted]), hev, hflag cond]
            have hciv : ci0.val = c.val := by
              have e := Result.ok_injective hci0
              rw [← e]
              exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
            have hci : (wArena ar2)[ci.val]? = some (.Imm ci0) := by
              unfold ssa_sym.sym.Arena.imm at himm
              obtain ⟨-, -, hn1⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok himm
              have ho1 : ar1.overflow = false := by
                cases e : ar1.overflow
                · rfl
                · have := g2.2 e; rw [hc.noOvf] at this; cases this
              have := BeamcProofs.CertCheck.PathValBridge.w_of
                (BeamcProofs.CertCheck.AddSound.prefix_getElem? g2.1 (hn1 ho1))
              simpa [ofExtractedLeaf, decodeLeaf, ofExtracted] using this
            obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hint
            have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
            have hx' : (wArena ar2)[x1.val]? =
                some (.Opaque certcheck_mach.OPQ_FLAGS_COND ci fl) := by
              rw [hx]
              simp [ofExtractedLeaf, decodeLeaf, ofExtracted, certcheck_mach.OPQ_FLAGS_COND]
            exact hc.fv.cond x1.val _ ci fl _ cond hx' (by unfold certcheck_mach.OPQ_FLAGS_COND; rfl) hci (by omega)
              (by rw [hciv]; exact hcond)
        · split at h
          all_goals first
            | (exfalso; exact hsub ⟨_, _, by assumption⟩)
            | (exfalso; exact hsub ⟨_, _, rfl⟩)
            | (try dsimp only at h
               obtain ⟨ci0, hci0, h⟩ := (bind_eq_ok _ _ _).mp h
               obtain ⟨ci, ar1, himm, h⟩ := bind2 h
               obtain ⟨x1, ar2, hint, h⟩ := bind2 h
               okv h
               have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
               have g2 := intern_grows hint
               have g : Grows ar ar2 := ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
               refine ⟨step_of_grows g, fun _ hgood kd => ⟨lt_of_lt_of_le hlt g.1.length_le,
                 fun mt {_} E ρ φ hc => ?_⟩⟩
               obtain ⟨cond, hcond, hc12, hflag, hev⟩ := common ar2 g E ρ φ hc mt hgood kd
               unfold GoodV
               rw [wArena_getElem?_of_lt g.1 hlt, hw,
                 if_neg (by simp [isFlagsLeaf, ofExtracted]), hev, hflag cond]
               have hciv : ci0.val = c.val := by
                 have e := Result.ok_injective hci0
                 rw [← e]
                 exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
               have hci : (wArena ar2)[ci.val]? = some (.Imm ci0) := by
                 unfold ssa_sym.sym.Arena.imm at himm
                 obtain ⟨-, -, hn1⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok himm
                 have ho1 : ar1.overflow = false := by
                   cases e : ar1.overflow
                   · rfl
                   · have := g2.2 e; rw [hc.noOvf] at this; cases this
                 have := BeamcProofs.CertCheck.PathValBridge.w_of
                   (BeamcProofs.CertCheck.AddSound.prefix_getElem? g2.1 (hn1 ho1))
                 simpa [ofExtractedLeaf, decodeLeaf, ofExtracted] using this
               obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hint
               have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
               have hx' : (wArena ar2)[x1.val]? =
                   some (.Opaque certcheck_mach.OPQ_FLAGS_COND ci fl) := by
                 rw [hx]
                 simp [ofExtractedLeaf, decodeLeaf, ofExtracted, certcheck_mach.OPQ_FLAGS_COND]
               exact hc.fv.cond x1.val _ ci fl _ cond hx' (by unfold certcheck_mach.OPQ_FLAGS_COND; rfl) hci (by omega)
                 (by rw [hciv]; exact hcond))
      · -- an ordinary compare
        rename_i hff
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        have g := intern_grows hint
        have hfF := faF (by cases fa <;> simp_all)
        refine ⟨step_of_grows g, fun _ hgood kd => ?_⟩
        refine ⟨lt_of_lt_of_le hlt g.1.length_le, fun mt {_} E ρ φ hc => ?_⟩
        have hw1 : (wArena ar1)[top.val]? = some (.SetCC c a b) := by
          rw [wArena_getElem?_of_lt g.1 hlt, hw]; rfl
        unfold GoodV
        rw [hw1, if_neg (by simp [isFlagsLeaf, ofExtracted])]
        obtain ⟨w', hw', hal, hfp, hklt, hkmt⟩ := machTree_inv mt
        rw [hw1] at hw'
        cases hw'
        have ha : a ∈ kidsW (.SetCC c a b) := by simp [kidsW]
        have hb : b ∈ kidsW (.SetCC c a b) := by simp [kidsW]
        have halt : a.val < ar.nodes.val.length := lt_trans (hklt a ha) hlt
        have hblt : b.val < ar.nodes.val.length := lt_trans (hklt b hb) hlt
        have nfa : isFlagsLeaf (wArena ar1)[a.val]? = false := by
          rw [wArena_getElem?_of_lt g.1 halt]
          cases hfa' : isFlagsLeaf (wArena ar)[a.val]?
          · rfl
          · exfalso; apply hfF
            have hfb' : isFlagsLeaf (wArena ar1)[b.val]? = true := by
              rw [← hfp.1, wArena_getElem?_of_lt g.1 halt, hfa']
            rw [wArena_getElem?_of_lt g.1 hblt] at hfb'
            exact ⟨(flags_leaf_iff ar a.val).mp hfa', (flags_leaf_iff ar b.val).mp hfb'⟩
        have nfb : isFlagsLeaf (wArena ar1)[b.val]? = false := by
          rw [← hfp.1, nfa]
        have hc11 : c.val ≤ 11 := hfp.2 nfa
        obtain ⟨cond, hcond⟩ := cond_some hc11
        obtain ⟨r0, hr0⟩ := (cond_ok hc11 hcond).2 (ρ i.val) (ρ i1.val)
        have topSmall : top.val < 4294967295 := by
          have h1 := hc.small; have h2 := g.1.length_le; omega
        have hane : a ≠ ssa_sym.sym.NONE := fun e => by
          have := hklt a ha; rw [e, none_val] at this; omega
        have hbne : b ≠ ssa_sym.sym.NONE := fun e => by
          have := hklt b hb; rw [e, none_val] at this; omega
        have ga := kid_good (k := 0) (by simp [Array.make]) hgood kd hn rfl hane hi (step_of_grows g)
        have gb := kid_good (k := 1) (by simp [Array.make]) hgood kd hn rfl hbne hi1 (step_of_grows g)
        have wa := good_word ga (hkmt a ha) nfa hc
        have wb := good_word gb (hkmt b hb) nfb hc
        obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hint
        have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
        simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
        rw [hc.pv.setCC x1.val c i i1 cond r0 hx hcond hr0]
        unfold evalC
        simp only [evalW]
        rw [hw1]
        simp only [evalNode, ofExtracted, hcond, u, nfa, nfb, Bool.false_eq_true, and_self, ↓reduceIte]
        have hwa : evalW (wArena ar1) E ρ R top.val a.val = ρ i.val :=
          (evalW_stable (List.prefix_refl _) (hkmt a ha) top.val (hklt a ha)).trans wa.symm
        have hwb : evalW (wArena ar1) E ρ R top.val b.val = ρ i1.val :=
          (evalW_stable (List.prefix_refl _) (hkmt b hb) top.val (hklt b hb)).trans wb.symm
        rw [hwa, hwb]
        simp [hr0]
    all_goals
      try dsimp only at h
      okc h
      exact ⟨step_refl _, fun _ _ _ => same_good hlt hw rfl (fun _ _ _ _ => rfl)⟩

/-- **`subst` is sound** (rule 5): an accepted substitution moves along `Step` and its result is
`Good` for the segment node: on a machine tree, for every coherent valuation of the final state,
the result's word is the node's word at this step (the flags node's φ is the machine's flag state
for the flags leaf). -/
theorem subst_good (R : Reads) (memOK : MemLeafOK R) {ar : Arena} {st : MState} {n r : U32}
    {ar' : Arena} {st' : MState} (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Step (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) :=
  BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans (good_mono R)
    (rebuild_sound R memOK) h

end BeamcProofs.CertCheck.Rebuild
