import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.FinishBarrier

/-!
# The checker's register table names only allowed registers along the walk (`RegsIn`)

For BAR-NC-KEEP part C (P4, 12-20): every register the checker's state holds a node in satisfies a
predicate `P` (P4's instance: a role register of the target's `RegInfo`, `sp` or `ctx`), at every
state of a `WalkRun`, given it at the walk's start.

A register enters the table only by
* a write to `Loc.Reg r` (`reg_set`: `apply_writes`, `finish_barrier`): `P r` is the producer's
  premise (`WritesIn`);
* a read leaf `Opaque (OPQ_IN_REG + r) NONE NONE` that `rebuild` meets (`reg_get` adds an entry for
  a register it has not seen): `P r` for every such leaf of the arena (`LeavesIn`), which
  `arena_facts_ok` checks on the final arena (P4's fail-closed check, lead 12-20 17:20); the
  walk's arenas are its prefixes;
* the collection's read of the heap register (`apply_gc`): the state's `heap_reg` field is `NONE`
  or satisfies `P` (`SIn`).
A collection (`gc_boundary`) only rewrites the nodes of the registers already held.

`KS P a b`: the arena grows from `a` to `b`, and if `b`'s arena has only allowed read leaves,
`SIn P` passes from `a`'s state to `b`'s.
-/

namespace BeamcProofs.CertCheck.RegsIn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Rebuild (bind2)
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok RebuildSound)
open BeamcProofs.CertCheck.CutWalk (WalkRun)

/-- No `Bad` code the walk body returns (`CM_ALIAS`, `CM_CHOICE`, `CM_SEGMENT`) is `VALID`. -/
local macro "cm_ne" : tactic => `(tactic| simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE,
  certcheck_mach.CM_SEGMENT, opt_verify.VALID])

local macro "stok " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             exact e.2.2.symm))

/-- Every register the state holds a node in satisfies `P`. -/
def RegsIn (P : Nat → Prop) (st : MState) : Prop := ∀ r y, RegHolds st r y → P r

/-- Every register read leaf of the arena names a register satisfying `P`. -/
def LeavesIn (P : Nat → Prop) (ar : Arena) : Prop :=
  ∀ (i : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node) (r : U32), ar.nodes.val[i]? = some n →
    certcheck_mach.leaf n = ok (some (.Reg r)) → P r.val

/-- The fields no step of the walk changes after the start (beside the regions): the heap register's
name and the unboxed lanes. -/
abbrev fixedF (st : MState) : U32 × alloc.vec.Vec Bool := (st.heap_reg, st.unboxed)

/-- `RegsIn`, and the state's heap register (read by a collection) is `NONE` or satisfies `P`. -/
def SIn (P : Nat → Prop) (st : MState) : Prop :=
  RegsIn P st ∧ (st.heap_reg = ssa_sym.sym.NONE ∨ P st.heap_reg.val)

/-- The arena grows; with the later arena's leaves allowed, `SIn` passes along; the fixed fields stay. -/
def KS (P : Nat → Prop) (a b : Arena × MState) : Prop :=
  Grow a b ∧ (LeavesIn P b.1 → SIn P a.2 → SIn P b.2) ∧ fixedF b.2 = fixedF a.2

theorem LeavesIn.of_prefix {P : Nat → Prop} {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val)
    (h : LeavesIn P ar') : LeavesIn P ar :=
  fun i n r hn hl => h i n r (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn) hl

theorem ks_refl (P : Nat → Prop) (a : Arena × MState) : KS P a a :=
  ⟨⟨List.prefix_refl _, id⟩, fun _ h => h, rfl⟩

theorem ks_trans {P : Nat → Prop} {a b c : Arena × MState} (h1 : KS P a b) (h2 : KS P b c) :
    KS P a c :=
  ⟨grow_trans h1.1 h2.1, fun lc sa => h2.2.1 lc (h1.2.1 (lc.of_prefix h2.1.1) sa),
    h2.2.2.trans h1.2.2⟩

/-- `SIn` passes to a state whose registers are old ones or allowed, with the same heap register. -/
theorem sIn_of {P : Nat → Prop} {st st' : MState} (hh : st'.heap_reg = st.heap_reg)
    (hk : ∀ q y, RegHolds st' q y → P q ∨ ∃ y', RegHolds st q y') (h : SIn P st) : SIn P st' := by
  refine ⟨fun q y hq => ?_, by rw [hh]; exact h.2⟩
  rcases hk q y hq with p | ⟨y', h'⟩
  · exact p
  · exact h.1 q y' h'

/-- A state with the same register table and heap register. -/
theorem sIn_same {P : Nat → Prop} {st st' : MState} (hr : st'.regs = st.regs)
    (hh : st'.heap_reg = st.heap_reg) (h : SIn P st) : SIn P st' :=
  sIn_of hh (fun q y hq => .inr ⟨y, by unfold RegHolds at hq ⊢; rw [hr] at hq; exact hq⟩) h

theorem ks_same {P : Nat → Prop} {a b : Arena × MState} (g : Grow a b) (hr : b.2.regs = a.2.regs)
    (hh : fixedF b.2 = fixedF a.2) : KS P a b :=
  ⟨g, fun _ s => sIn_same hr (congrArg Prod.fst hh) s, hh⟩

/-! ## The register table's primitives -/

/-- **`reg_get` adds at most register `r`.** -/
theorem reg_get_keys {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) :
    (ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true)) ∧
    fixedF st' = fixedF st ∧ ∀ q y, RegHolds st' q y → q = r.val ∨ ∃ y', RegHolds st q y' := by
  have ins : ∀ (i : Usize), (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') →
      (ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true)) ∧
      fixedF st' = fixedF st ∧ ∀ q y, RegHolds st' q y → q = r.val ∨ ∃ y', RegHolds st q y' := by
    intro i h
    obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨pre, ovf, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨-, hvv⟩ := BeamcProofs.CertCheck.RegFile.insert_pair_eq hv
    refine ⟨⟨pre, ovf⟩, rfl, fun q y hq => ?_⟩
    obtain ⟨e, he, h1, -⟩ := hq
    change e ∈ v.val at he
    rw [hvv] at he
    rcases List.mem_append.mp he with m | m
    · exact .inr ⟨e.2.val, e, List.mem_of_mem_take m, h1, rfl⟩
    · rcases List.mem_cons.mp m with m | m
      · subst m; exact .inl (by rw [← h1])
      · exact .inr ⟨e.2.val, e, List.mem_of_mem_drop m, h1, rfl⟩
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨⟨List.prefix_refl _, id⟩, rfl, fun q y hq => .inr ⟨y, hq⟩⟩
    · exact ins i h
  · exact ins i h

/-- **`reg_set` adds at most register `r`.** -/
theorem reg_set_keys {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    fixedF st' = fixedF st ∧ ∀ q y, RegHolds st' q y → q = r.val ∨ ∃ y', RegHolds st q y' := by
  have ins : ∀ (i : Usize), (do
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok { st with regs := v }) = ok st' →
      fixedF st' = fixedF st ∧ ∀ q y, RegHolds st' q y → q = r.val ∨ ∃ y', RegHolds st q y' := by
    intro i h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    subst e
    obtain ⟨-, hvv⟩ := BeamcProofs.CertCheck.RegFile.insert_pair_eq hv
    refine ⟨rfl, fun q y hq => ?_⟩
    obtain ⟨e, he, h1, -⟩ := hq
    change e ∈ v.val at he
    rw [hvv] at he
    rcases List.mem_append.mp he with m | m
    · exact .inr ⟨e.2.val, e, List.mem_of_mem_take m, h1, rfl⟩
    · rcases List.mem_cons.mp m with m | m
      · subst m; exact .inl (by rw [← h1])
      · exact .inr ⟨e.2.val, e, List.mem_of_mem_drop m, h1, rfl⟩
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, hkv⟩ := vidx_ok _ _ _ hidx
    change (if k = r then _ else _) = _ at h
    split at h
    · rename_i hk
      obtain ⟨⟨⟨k3, _⟩, back⟩, hbk, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      subst e
      obtain ⟨-, hset⟩ := vec_index_mut_ok hbk
      have hk3 : k3 = st.regs.val[i.val].1 := by
        rw [alloc.vec.Vec.index_mut_slice_index] at hbk
        unfold alloc.vec.Vec.index_mut_usize at hbk
        obtain ⟨y, hy, hbk⟩ := (bind_eq_ok _ _ _).mp hbk
        have hy' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) st.regs i = ok y := by
          rw [alloc.vec.Vec.index_slice_index]; exact hy
        obtain ⟨_, hyv⟩ := vidx_ok _ _ _ hy'
        have e := Result.ok_injective hbk
        simp only [Prod.mk.injEq] at e
        rw [← hyv, e.1]
      have hir : k3 = r := by rw [hk3, ← hk, ← hkv]
      refine ⟨rfl, fun q y hq => ?_⟩
      obtain ⟨e, he, h1, -⟩ := hq
      change e ∈ (back (k3, x)).val at he
      rw [hset] at he
      rcases List.mem_or_eq_of_mem_set he with m | m
      · exact .inr ⟨e.2.val, e, m, h1, rfl⟩
      · subst m; exact .inl (by rw [← h1, hir])
    · exact ins i h
  · exact ins i h


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- **`rebuild` changes the register table only by reading a register leaf of the arena.** -/
theorem rebuild_keys {ar ar' : Arena} {st st' : MState} {memo : Slice (U32 × U32)} {x r : U32}
    (h : certcheck_mach.rebuild ar st memo x = ok (r, ar', st')) :
    st' = st ∨ (∃ n rg, ar.nodes.val[x.val]? = some n ∧
      certcheck_mach.leaf n = ok (some (.Reg rg)) ∧ certcheck_mach.reg_get ar st rg = ok (r, ar', st')) ∨
      (st.flags = ssa_sym.sym.NONE ∧ ssa_sym.sym.Arena.impl.fresh ar = ok (r, ar') ∧
        st' = { st with flags := r }) := by
  unfold certcheck_mach.rebuild at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | some l =>
    cases l with
    | Reg rg => exact .inr (.inl ⟨n, rg, BeamcProofs.CertCheck.ArenaFacts.get_ok hn, ho, h⟩)
    | Flags =>
      try dsimp only at h
      split at h
      · rename_i hnone
        obtain ⟨x1, ar1, hf, h⟩ := bind2 h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact .inr (.inr ⟨hnone, hf, rfl⟩)
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact .inl e.2.2.symm
    | Mem a w =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨x1, ar1, -, h⟩ := bind2 h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact .inl e.2.2.symm
  | none =>
    left
    -- the state is threaded through unchanged; each arm is a fixed bind chain ending in `ok`
    cases n
    case SetCC c a b =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        all_goals (try dsimp only at h)
        all_goals (try split at h)
        all_goals first
          | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨_, _, -, h⟩ := bind2 h
             obtain ⟨_, _, -, h⟩ := bind2 h
             stok h)
          | (obtain ⟨_, _, -, h⟩ := bind2 h
             stok h)
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
    case Opaque o a b =>
      -- a segment term comparison is re-keyed (or `NONE`); the state is unchanged either way
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · split at h
        · stok h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · stok h
        iterate 9 obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
    all_goals (try dsimp only at h)
    all_goals first
      | stok h
      | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, _, -, h⟩ := bind2 h
         stok h)
      | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, _, -, h⟩ := bind2 h
         stok h)


/-- **`rebuild` moves along `KS`.** -/
theorem ks_rebuild (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState}
    {memo : Slice (U32 × U32)} {x r : U32}
    (h : certcheck_mach.rebuild ar st memo x = ok (r, ar', st')) : KS P (ar, st) (ar', st') := by
  have g : Grow (ar, st) (ar', st') :=
    grow_of_step (BeamcProofs.CertCheck.MemLeaf.rebuildSound R ar st memo x r ar' st' h).1
  refine ⟨g, fun lv s => ?_, ?_⟩
  swap
  · rcases rebuild_keys h with e | ⟨n, rg, -, -, hg⟩ | ⟨-, -, e⟩
    · subst e; rfl
    · exact (reg_get_keys hg).2.1
    · subst e; rfl
  rcases rebuild_keys h with e | ⟨n, rg, hn, hl, hg⟩ | ⟨-, -, e⟩
  · subst e; exact s
  · obtain ⟨-, hh, hk⟩ := reg_get_keys hg
    have prg : P rg.val :=
      lv x.val n rg (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hn) hl
    exact sIn_of (congrArg Prod.fst hh) (fun q y hq => by
      rcases hk q y hq with rfl | o
      · exact .inl prg
      · exact .inr o) s
  · subst e; exact sIn_same rfl rfl s

/-- **`subst` moves along `KS`.** -/
theorem ks_subst (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) : KS P (ar, st) (ar', st') := by
  have reb : RebuildSound (fun _ _ _ _ => True) (KS P) :=
    fun ar st memo top r ar' st' h => ⟨ks_rebuild P R h, fun _ _ _ => trivial⟩
  exact (BeamcProofs.CertCheck.SubstMemo.subst_sound (ks_refl P) (fun _ _ _ => ks_trans)
    (fun _ _ _ _ _ _ _ g => g) reb h).1

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

theorem ks_fresh (P : Nat → Prop) {ar ar' : Arena} {st : MState} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) : KS P (ar, st) (ar', st) := by
  obtain ⟨pre, ovf, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow h
  exact ks_same ⟨pre, ovf⟩ rfl rfl

theorem ks_intern (P : Nat → Prop) {ar ar' : Arena} {st : MState}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {i : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (i, ar')) : KS P (ar, st) (ar', st) :=
  ks_same (grow_of_step (BeamcProofs.CertCheck.SubstState.sstep_intern (st := st) h).1) rfl rfl

set_option maxHeartbeats 3000000 in
/-- **`subst_flags` moves along `KS`** (substitutions and an intern). -/
theorem ks_substFlags (P : Nat → Prop) (R : Reads) {ar : Arena} {st : MState} {n v : U32}
    {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst_flags ar st n = ok (v, ar', st')) : KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.subst_flags at h
  obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have two : ∀ (a b : U32) (mk : U32 → U32 → BeamcCore.Opt.ssa_sym.sym.Node),
      (do
        let (x, ar1, st1) ← certcheck_mach.subst ar st a
        let (y, ar2, st2) ← certcheck_mach.subst ar1 st1 b
        if x = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else if y = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else
          let (i, ar3) ← ssa_sym.sym.Arena.intern ar2 (mk x y)
          ok (i, ar3, st2)) = ok (v, ar', st') → KS P (ar, st) (ar', st') := by
    intro a b mk h
    obtain ⟨⟨x, ar1, st1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨y, ar2, st2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have k12 := ks_trans (ks_subst P R h1) (ks_subst P R h2)
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact k12
    · change (if y = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact k12
      · obtain ⟨i, ar3, hi, h⟩ := bind2 h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ks_trans k12 (ks_intern P hi)
  cases n1
  case Add a b => exact two a b .Add h
  case Sub a b => exact two a b .Sub h
  case Mul a b => exact two a b .Mul h
  all_goals exact ks_subst P R h

theorem ks_writeVal (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite}
    {v : U32} (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) : KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.write_val at h
  split at h
  · obtain ⟨i, ar1, hf, h⟩ := bind2 h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_fresh P hf
  · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact ks_substFlags P R h
    · exact ks_subst P R h

theorem ks_writeAddr (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite}
    {a : U32} (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) : KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.write_addr at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_refl P _
  · exact ks_subst P R h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_refl P _

set_option maxHeartbeats 3000000 in
/-- **Loop 0 of `apply_writes` moves along `KS`** (`ApplyWrites.loop0_sstep`'s proof). -/
theorem ks_loop0 (P : Nat → Prop) (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) : KS P (ar, st) (y.1, y.2.1) := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      KS P (ar, st) (x.1, x.2.1))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      KS P (ar, st) (y.1, y.2.1)) ?cont ?done _ _ (ks_refl P _) h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y hs hb
    dsimp only at hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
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
      · rw [if_neg hok] at hb; okc hb
        exact hs
    · rw [if_neg hlt] at hb; okc hb
      exact hs
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' hs hb
    dsimp only at hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        have s1 := ks_writeVal P R hv
        have s2 := ks_writeAddr P R ha
        have s0 := ks_trans hs (ks_trans s1 s2)
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        exact s0
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb

/-- **Loop 1 of `apply_writes` adds only the registers the writes name.** -/
theorem loop1_keys {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    fixedF st2 = fixedF st1 ∧ ∀ q y, RegHolds st2 q y →
      (∃ k, ∃ hk : k < ws.val.length, ∃ rr, ws.val[k].loc = .Reg rr ∧ rr.val = q) ∨
        ∃ y', RegHolds st1 q y' := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => fixedF x.1 = fixedF st1 ∧ ∀ q y, RegHolds x.1 q y →
      (∃ k, ∃ hk : k < ws.val.length, ∃ rr, ws.val[k].loc = .Reg rr ∧ rr.val = q) ∨
        ∃ y', RegHolds st1 q y')
    (fun st => fixedF st = fixedF st1 ∧ ∀ q y, RegHolds st q y →
      (∃ k, ∃ hk : k < ws.val.length, ∃ rr, ws.val[k].loc = .Reg rr ∧ rr.val = q) ∨
        ∃ y', RegHolds st1 q y') ?cont ?done _ _ ?init h
  case init => exact ⟨rfl, fun q y hq => .inr ⟨y, hq⟩⟩
  case done =>
    rintro ⟨st, i⟩ y hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · okc hb; exact hinv
    · okc hb; exact hinv
  case cont =>
    rintro ⟨st, i⟩ ⟨st', i'⟩ hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, hw, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hiw, hwe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        obtain ⟨st3, hs3, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        obtain ⟨hh, hk⟩ := hinv
        split at hs3
        next r hloc =>
          obtain ⟨_, -, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
          obtain ⟨hh', hk'⟩ := reg_set_keys hs3
          refine ⟨hh'.trans hh, fun q y hq => ?_⟩
          rcases hk' q y hq with rfl | ⟨y', h'⟩
          · exact .inl ⟨i.val, hiw, r, by rw [← hwe]; exact hloc, rfl⟩
          · exact hk q y' h'
        next =>
          obtain ⟨_, -, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
          obtain ⟨_, -, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
          obtain ⟨_, -, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
          have e := Result.ok_injective hs3
          subst e
          exact ⟨hh, hk⟩
        next =>
          obtain ⟨_, -, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
          have e := Result.ok_injective hs3
          subst e
          exact ⟨hh, hk⟩
      · exact absurd (Result.ok_injective hb) (by simp)
    · exact absurd (Result.ok_injective hb) (by simp)

/-- The writes name only registers satisfying `P`. -/
def WritesIn (P : Nat → Prop) (ws : Slice SegWrite) : Prop :=
  ∀ k (hk : k < ws.val.length) rr, ws.val[k].loc = .Reg rr → P rr.val

/-- **`apply_writes` moves along `KS`**, its writes' registers allowed. -/
theorem ks_applyWrites (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (hw : WritesIn P ws)
    (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) : KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  have k0 := ks_loop0 P R h0
  obtain ⟨hh, hk⟩ := loop1_keys h1
  refine ks_trans k0 ⟨⟨List.prefix_refl _, id⟩,
    fun _ s => sIn_of (congrArg Prod.fst hh) (fun q y hq => ?_) s, hh⟩
  rcases hk q y hq with ⟨k, hk', rr, hl, rfl⟩ | o
  · exact .inl (hw k hk' rr hl)
  · exact .inr o

theorem ks_resolveAll (P : Nat → Prop) (R : Reads) {ar : Arena} {st : MState} {xs : Slice U32}
    {out : alloc.vec.Vec U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => KS P (ar, st) (x.1, x.2.1))
    (fun y => KS P (ar, st) (y.2.1, y.2.2)) ?_ ?_ _ _ (ks_refl P _) h
  · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -⟩ := e
      exact ks_trans c1 (ks_subst P R hs)
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o', -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact c1

theorem ks_of_eq {P : Nat → Prop} {a : Arena × MState} {ar' : Arena} {st' : MState} {α : Type}
    {x y : α} (h : (ok (x, a.1, a.2) : Result (α × Arena × MState)) = ok (y, ar', st')) :
    KS P a (ar', st') := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  exact ks_refl P _

set_option maxHeartbeats 2000000 in
/-- **`resolve_end` moves along `KS`** (an end's operands). -/
theorem ks_resolveEnd (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState}
    {e : opt_verify.seg.SegEnd} {o : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st e = ok (o, ar', st')) : KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_end at h
  cases e
  case Edge blk args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := ks_resolveAll P R hr
    split at h
    · exact ks_trans c1 (ks_of_eq h)
    · obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h <;> exact ks_trans c1 (ks_of_eq h)
  case Return vals =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := ks_resolveAll P R hr
    split at h <;> exact ks_trans c1 (ks_of_eq h)
  case TailCall callee imm args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := ks_resolveAll P R hr
    obtain ⟨⟨ar2, st2, cl⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c2 : KS P (ar1, st1) (ar2, st2) := by
      split at hm
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact ks_refl P _
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact ks_refl P _
      · obtain ⟨⟨x, ar3, st3⟩, hs, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact ks_subst P R hs
    have c12 := ks_trans c1 c2
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact ks_trans c12 (ks_of_eq h)
    split at h
    · exact ks_trans c12 (ks_of_eq h)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact ks_trans c12 (ks_of_eq h)
  case Raise cls reason =>
    obtain ⟨⟨c, ar1, st1⟩, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar2, st2⟩, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c12 := ks_trans (ks_subst P R h1) (ks_subst P R h2)
    split at h
    · exact ks_trans c12 (ks_of_eq h)
    change (if r = ssa_sym.sym.NONE then _ else _) = ok (o, ar', st') at h
    split at h <;> exact ks_trans c12 (ks_of_eq h)
  case Unreachable => exact ks_of_eq h


/-! ## Collections, epochs, barriers -/

theorem newEpoch_keys {s s' : MState} (h : certcheck_mach.new_epoch s = ok s') :
    s'.regs = s.regs ∧ fixedF s' = fixedF s := by
  unfold certcheck_mach.new_epoch at h
  obtain ⟨ep, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨er, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  subst e
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 3000000 in
/-- **Loop 0 of `gc_boundary` moves along `KS`** (a substitution per root slot, then reads). -/
theorem ks_gcLoop0 (P : Nat → Prop) (R : Reads) {ep : U32} {rs : alloc.vec.Vec (U32 × U8)}
    {ar ar1 : Arena} {st st1 : MState} {ok0 ok1 : Bool}
    {c0 u0 carry uncarried : alloc.vec.Vec (U32 × U8 × U32)} {i0 : Usize}
    (h : certcheck_mach.gc_boundary_loop0 ar st ep ok0 c0 u0 rs i0 =
      ok (ar1, st1, ok1, carry, uncarried)) :
    KS P (ar, st) (ar1, st1) := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32) × Usize => KS P (ar, st) (x.1, x.2.1))
    (fun y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32) => KS P (ar, st) (y.1, y.2.1))
    ?cont ?done _ _ (ks_refl P _) h
  case done =>
    rintro ⟨ar', st', o, c, u, i⟩ y ch step
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step ch
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact ch
    · okc step; exact ch
  case cont =>
    rintro ⟨ar', st', o, c, u, i⟩ ⟨ar'', st'', o', c', u', i'⟩ ch step
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step ch
    split at step
    · split at step
      · obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, ar1, st1⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar2, st2, ok2, carry1, unc1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        have k1 := ks_trans ch (ks_subst P R hs)
        split at hb
        · okc hb; exact k1
        · obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨a1, b1, v, vu⟩, hab, hb⟩ := (bind_eq_ok _ _ _).mp hb
          okc hb
          refine ks_trans k1 (ks_same ?_ rfl rfl)
          split at hab
          · try obtain ⟨_, -, hab⟩ := (bind_eq_ok _ _ _).mp hab
            split at hab
            · obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok _ _ _).mp hab
              obtain ⟨⟨b2, v2, vu2⟩, -, hab⟩ := (bind_eq_ok _ _ _).mp hab
              okc hab
              have g := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows hr
              exact ⟨g.1, g.2⟩
            · okc hab; exact ⟨List.prefix_refl _, id⟩
          · okc hab; exact ⟨List.prefix_refl _, id⟩
      · okc step
    · okc step

set_option maxHeartbeats 3000000 in
/-- **`gc_boundary` moves along `KS`**: loop 0's substitutions, then the register loop rewrites the
nodes of the registers already held (`RegOK`: same register). -/
theorem ks_gcBoundary (P : Nat → Prop) (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2)) :
    KS P (ar, st) (ar2, st2) := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_refl P _
  obtain ⟨known, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, h⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨carry2, -, h⟩ :=
    (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, hcl, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, hold, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hf, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stF, hrm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stK, hckm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  have k0 := ks_gcLoop0 P R h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    BeamcProofs.CertCheck.ApplyGcMem.loop1_spec R h1
  obtain ⟨fg, hlen, hreg⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec h2
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨C, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  okc hf
  obtain ⟨Mv, Pa, rfl⟩ := BeamcProofs.CertCheck.ApplyGcMem.record_moved_eq hrm
  obtain ⟨T', G', Z', rfl, -, -, -⟩ := BeamcProofs.CertCheck.ApplyGcSpec.carry_known_moved_spec hckm
  have e2 : (ar3.nodes.val <+: ar2.nodes.val ∧ (ar3.overflow = true → ar2.overflow = true)) ∧
      ∃ Mv2, st2 = { st1 with regs := v8, terms := T', tags := G', sizes := Z', ctx_slots := C, moved := Mv2, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ } := by
    split at h
    · obtain ⟨⟨ar4, st4, c4⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fg4, ⟨Mv2, -, -, rfl, -, -, -, -⟩, -⟩ :=
        BeamcProofs.CertCheck.ApplyGcMem.carry_moved_root_slots_spec hcm
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨⟨fg4.1, fg4.2.1⟩, Mv2, rfl⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨⟨List.prefix_refl _, id⟩, Mv, rfl⟩
  obtain ⟨g34, Mv2, rfl⟩ := e2
  have keys : ∀ q y, RegHolds { st1 with regs := v8, terms := T', tags := G', sizes := Z', ctx_slots := C, moved := Mv2, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ } q y →
      ∃ y', RegHolds st1 q y' := by
    intro q y hq
    obtain ⟨e, he, h1, -⟩ := hq
    change e ∈ v8.val at he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj1 : j < st1.regs.val.length := by rw [← hlen]; exact hj
    have e1 := (hreg j hj1 hj).1
    exact ⟨_, st1.regs.val[j], List.getElem_mem hj1, by rw [← e1]; exact h1, rfl⟩
  exact ks_trans k0 ⟨⟨(g1.1.trans fg.1).trans g34.1, fun hh => g34.2 (fg.2.1 (g1.2 hh))⟩,
    fun _ s => sIn_of (st := st1) rfl (fun q y hq => .inr (keys q y hq)) s, rfl⟩

set_option maxHeartbeats 3000000 in
/-- **`apply_gc` moves along `KS`**: the boundary, a new epoch, and a read of the state's heap
register (allowed by `SIn`). -/
theorem ks_applyGc (P : Nat → Prop) (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en b : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (b, arF, stF)) :
    KS P (ar, st) (arF, stF) := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_refl P _
  obtain ⟨sv, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar3, st3⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have k0 := ks_gcBoundary P R hg
  try simp only [bind_ok] at h
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact k0
  | some c =>
    try dsimp only at h
    obtain ⟨st4, hn, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
    obtain ⟨hr4, hh4⟩ := newEpoch_keys hn
    have k1 : ∀ c i, KS P (ar3, st3) (ar3, { st4 with mem := c, mem_facts := i }) :=
      fun _ _ => ks_same ⟨List.prefix_refl _, id⟩ hr4 hh4
    refine ks_trans k0 ?_
    split at h
    · rename_i hne
      split at h
      · obtain ⟨⟨i1, ar2, st5⟩, hrg, h⟩ := (bind_eq_ok _ _ _).mp h
        try simp only [bind_ok] at h
        obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        obtain ⟨gg, hh, hk⟩ := reg_get_keys hrg
        refine ks_trans (k1 c (alloc.vec.Vec.len c)) ⟨⟨gg.1, gg.2⟩, fun _ s => ?_, hh⟩
        have hP : P st4.heap_reg.val :=
          s.2.resolve_left (fun e => by
            have e' : st4.heap_reg = ssa_sym.sym.NONE := e
            rw [e'] at hne; simp at hne)
        refine ⟨fun q y hq => ?_, .inr ?_⟩
        · rcases hk q y hq with rfl | ⟨y', h'⟩
          · exact hP
          · exact s.1 q y' h'
        · show P st5.heap_reg.val
          rw [show st5.heap_reg = st4.heap_reg from congrArg Prod.fst hh]; exact hP
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact k1 c _
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact k1 c _

theorem loc_clone' (l : opt_verify.seg.Loc) : opt_verify.seg.Loc.Insts.CoreCloneClone.clone l = ok l := by
  cases l <;> simp [opt_verify.seg.Loc.Insts.CoreCloneClone.clone, bind_ok, lift,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneU8.clone]

set_option maxHeartbeats 3000000 in
/-- `finish_barrier`'s writes are the step's write locations (with the paired results). -/
theorem fbLoop0_locs {results : Slice U32} {stp : opt_verify.seg.SymStep} {r}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes
      (alloc.vec.Vec.new opt_verify.seg.Write) 0#usize 0#usize true = ok r) :
    ∀ w ∈ r.1.val, ∃ j, ∃ hj : j < stp.writes.val.length, stp.writes.val[j].loc = w.loc := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec opt_verify.seg.Write × Usize × Usize × Bool =>
      ∀ w ∈ x.1.val, ∃ j, ∃ hj : j < stp.writes.val.length, stp.writes.val[j].loc = w.loc)
    (fun r : alloc.vec.Vec opt_verify.seg.Write × Usize × Bool =>
      ∀ w ∈ r.1.val, ∃ j, ∃ hj : j < stp.writes.val.length, stp.writes.val[j].loc = w.loc)
    ?cont ?done _ _ (fun w hw => by simp at hw) h
  case done =>
    rintro ⟨ws, k, i, o⟩ y hinv step
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact hinv
    · okc step; exact hinv
  case cont =>
    rintro ⟨ws, k, i, o⟩ ⟨ws', k', i', o'⟩ hinv step
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hiw, hwe⟩ := vidx_ok _ _ _ hw
        obtain ⟨⟨ws1, k1, ok2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -, -, -⟩ := e
        have hnew : ∀ l v ws2, opt_verify.seg.Loc.Insts.CoreCloneClone.clone w.loc = ok l →
            alloc.vec.Vec.push ws ({ loc := l, val := v } : opt_verify.seg.Write) = ok ws2 →
            ∀ x ∈ ws2.val, ∃ j, ∃ hj : j < stp.writes.val.length, stp.writes.val[j].loc = x.loc := by
          intro l v ws2 hc hp x hx
          rw [loc_clone'] at hc
          cases (Result.ok_injective hc)
          rw [BeamcProofs.Ssa.push_ok _ _ _ hp] at hx
          rcases List.mem_append.mp hx with m | m
          · exact hinv x m
          · simp only [List.mem_singleton] at m
            subst m
            exact ⟨i.val, hiw, by rw [hwe]⟩
        split at hb
        · obtain ⟨l, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨ws2, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
          okc hb
          exact hnew l _ _ hc hp
        · split at hb
          · obtain ⟨l, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨ws2, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨k2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            okc hb
            exact hnew l _ _ hc hp
          · okc hb; exact hinv
      · okc step
    · okc step

set_option maxHeartbeats 3000000 in
/-- **`finish_barrier`'s loop 2 adds only the registers its writes name.** -/
theorem fbLoop2_keys {ws : alloc.vec.Vec opt_verify.seg.Write} {ar ar' : Arena} {st st' : MState}
    {ok1 : Bool} {j : Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    fixedF st' = fixedF st ∧ ∀ q y, RegHolds st' q y →
      (∃ w ∈ ws.val, ∃ rr, w.loc = .Reg rr ∧ rr.val = q) ∨ ∃ y', RegHolds st q y' := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × Usize => fixedF x.2.1 = fixedF st ∧ ∀ q y, RegHolds x.2.1 q y →
      (∃ w ∈ ws.val, ∃ rr, w.loc = .Reg rr ∧ rr.val = q) ∨ ∃ y', RegHolds st q y')
    (fun y : Arena × MState => fixedF y.2 = fixedF st ∧ ∀ q y', RegHolds y.2 q y' →
      (∃ w ∈ ws.val, ∃ rr, w.loc = .Reg rr ∧ rr.val = q) ∨ ∃ y'', RegHolds st q y'')
    ?cont ?done _ _ ⟨rfl, fun q y hq => .inr ⟨y, hq⟩⟩ h
  case done =>
    rintro ⟨a, s, k⟩ y hinv step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact hinv
    · okc step; exact hinv
  case cont =>
    rintro ⟨a, s, k⟩ ⟨a', s', k'⟩ hinv step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hiw, hwe⟩ := vidx_ok _ _ _ hw
        obtain ⟨⟨a1, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨s1, hs1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        obtain ⟨hh, hk⟩ := hinv
        have hwm : w ∈ ws.val := by subst hwe; exact List.getElem_mem hiw
        split at hs1
        next r hloc =>
          obtain ⟨hh', hk'⟩ := reg_set_keys hs1
          refine ⟨hh'.trans hh, fun q y hq => ?_⟩
          rcases hk' q y hq with rfl | ⟨y', h'⟩
          · exact .inl ⟨w, hwm, r, hloc, rfl⟩
          · exact hk q y' h'
        next => okc hs1; exact ⟨hh, hk⟩
        next => okc hs1; exact ⟨hh, hk⟩
      · okc step
    · okc step

/-- **A barrier's collection step moves along `KS`.** -/
theorem ks_barrierGcStep (P : Nat → Prop) (R : Reads) {ar ar' : Arena} {st st' : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice SegWrite}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar', st')) :
    KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind
  case Barrier op imm args roots =>
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ks_refl P _
      obtain ⟨saved, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact ks_gcBoundary P R h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ks_refl P _
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ks_refl P _
  all_goals
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ks_refl P _

/-- Every step of the segment writes only registers satisfying `P` (the producer's premise, P4's
`seg_writes_ok`). -/
def SegWritesIn (P : Nat → Prop) (s : opt_verify.seg.Segment) : Prop :=
  ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
    ∀ k (hk : k < stp.writes.val.length) rr,
    stp.writes.val[k].loc = .Reg rr → P rr.val

theorem SegWritesIn.at {P : Nat → Prop} {s : opt_verify.seg.Segment} (hW : SegWritesIn P s)
    {j : Nat} {stp : opt_verify.seg.SymStep} (h : s.steps.val[j]? = some stp) :
    WritesIn P (alloc.vec.Vec.deref stp.writes) :=
  fun k hk rr hl => hW j stp h k (by simpa [BeamcProofs.Ssa.deref_val] using hk) rr
    (by simpa [BeamcProofs.Ssa.deref_val] using hl)

set_option maxHeartbeats 3000000 in
/-- **`finish_barrier` moves along `KS`**: the barrier's collection, a new epoch, the step's writes
with the paired results. -/
theorem ks_finishBarrier (P : Nat → Prop) (R : Reads) {ar ar' : Arena}
    {s : opt_verify.seg.Segment} {st st' : MState} {step : U32}
    {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor} {b : Bool} (hW : SegWritesIn P s)
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur')) :
    KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨bw, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bw with
  | false =>
    have e := Result.ok_injective h
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ks_refl P _
  | true =>
  try simp only [↓reduceIte] at h
  obtain ⟨⟨ws, k, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have locs := fbLoop0_locs h0
  obtain ⟨hlt, hse⟩ := vidx_ok _ _ _ hstp
  have hWs : ∀ w ∈ ws.val, ∀ rr, w.loc = .Reg rr → P rr.val := by
    intro w hw rr hl
    obtain ⟨j, hj, hjl⟩ := locs w hw
    exact hW _ stp (by rw [List.getElem?_eq_getElem hlt, hse]) j hj rr (by rw [hjl, hl])
  change (ite _ _ _) = _ at h
  split at h
  · split at h
    · obtain ⟨⟨o, ar1, st1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have k1 := ks_barrierGcStep P R hg
      cases o with
      | none =>
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        exact k1
      | some c =>
        try dsimp only at h
        obtain ⟨nc, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (bind_eq_ok _ _ _).mp h
        have hst2a : st2a.regs = st1.regs ∧ fixedF st2a = fixedF st1 := by
          split at hnk
          · obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
            exact ⟨rfl, rfl⟩
          · cases Result.ok_injective hnk; exact ⟨rfl, rfl⟩
        obtain ⟨st2, hn, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cm, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        obtain ⟨hr2, hh2⟩ := newEpoch_keys hn
        have hr2' : st2.regs = st1.regs := hr2.trans hst2a.1
        have hh2' : fixedF st2 = fixedF st1 := hh2.trans hst2a.2
        have g := BeamcProofs.CertCheck.CutWalk.finishBarrier_loop2_grow hl
        obtain ⟨hh3, hk3⟩ := fbLoop2_keys hl
        refine ks_trans k1 ⟨⟨g.1, g.2⟩, fun _ s =>
          sIn_of (congrArg Prod.fst (hh3.trans hh2')) (fun q y hq => ?_) s,
          hh3.trans hh2'⟩
        rcases hk3 q y hq with ⟨w, hw, rr, hl', rfl⟩ | ⟨y', e', he', h1', h2'⟩
        · exact .inl (hWs w hw rr hl')
        · exact .inr ⟨y', e', by rw [← hr2']; exact he', h1', h2'⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      exact ks_refl P _
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ks_refl P _


set_option maxHeartbeats 3000000 in
/-- **One continuing iteration of the target walk moves along `KS`** (`iter_grows_v`'s case split;
an accepted path has no `Bad` event). -/
theorem iter_ks (P : Nat → Prop) (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' = certcheck_mach.Ev.Bad k → k = opt_verify.VALID)
    (hW : SegWritesIn P s) :
    KS P (ar, st) (ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        exact ks_subst P R hs
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          exact ks_trans (ks_subst P R hs) (ks_applyWrites P R (hW.at hstp) hw)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact ks_applyWrites P R (hW.at hstp) hw
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact ks_applyWrites P R (hW.at hstp) hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (main): resolve, refuse a bitmap base, apply the writes, carry the frame, new epoch
      obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain rfl : b1 = true := by assumption
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3a, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
        obtain ⟨st3, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain ⟨hr3, hh3⟩ := newEpoch_keys hn
        exact ks_trans (ks_trans (ks_resolveAll P R hr) (ks_applyWrites P R (hW.at hstp) hw))
          (ks_same ⟨List.prefix_refl _, id⟩ hr3 hh3)
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact ks_resolveAll P R hr
  case h_4 k ro ke rm hk =>
    -- Gc
    obtain ⟨⟨b, ar1, st1⟩, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b
    · try simp only [Bool.false_eq_true, ↓reduceIte] at h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne)
    · try simp only [↓reduceIte] at h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ks_applyGc P R hg
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨rfl, t, z, tm, crb, rfl, -⟩ := branchFacts_shape hb
    exact ks_trans (ks_subst P R hs) (ks_same ⟨List.prefix_refl _, id⟩ rfl rfl)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact ks_applyWrites P R (hW.at hstp) hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact ks_resolveEnd P R hr

set_option maxHeartbeats 3000000 in
/-- **An accepted event moves along `KS`** (a barrier: its result nodes, then `finish_barrier`;
every other event keeps the state). -/
theorem ks_tgtEvent (P : Nat → Prop) (R : Reads) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hW : SegWritesIn P seg) :
    KS P (ar, st) (ar2, st2) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩ with hl
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · subst hb
      generalize hr : (((opt_verify.VALID, none), ar2, st2, ps1, cur2) :
          (Std.U8 × Option opt_verify.seg.SegEnd) × BeamcCore.Opt.ssa_sym.sym.Arena ×
            certcheck_mach.MState × certcheck_mach.path_check.P × certcheck_mach.Cursor) = rr at h
      peel_bind h as st1' with hrec
      obtain ⟨cs, rfl⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      have fin : ar2 = ar3 → st2 = { st1 with ctx_slots := cs } → KS P (ar, st) (ar2, st2) := by
        rintro rfl rfl
        exact ks_trans (ks_same (BeamcProofs.CertCheck.CutWalk.tgt_event_loop1_grow (st := st) hl) rfl rfl)
          (ks_trans (ks_finishBarrier P R hW hf) ⟨⟨List.prefix_refl _, id⟩, fun _ h => h, rfl⟩)
      have ks_asp : ∀ {a0 s0 p0 at_ a1 s1 p1},
          certcheck_mach.path_check.apply_src_projs a0 s0 p0 at_ = ok (a1, s1, p1) →
          KS P (a0, s0) (a1, s1) := by
        intro a0 s0 p0 at_ a1 s1 p1 hap
        unfold certcheck_mach.path_check.apply_src_projs at hap
        obtain ⟨⟨a2, s2, v5⟩, hl', hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
        have e2 := Result.ok_injective hap
        simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl, -⟩ := e2
        unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
        refine BeamcProofs.Opt.Escape.loop_success _
          (fun y => KS P (a0, s0) (y.1, y.2.1))
          (fun y => KS P (a0, s0) (y.1, y.2.1)) ?_ ?_ _ _ (ks_refl P _) hl'
        · rintro ⟨a, s, ws, kl, i⟩ x' hks step
          unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
          dsimp only at step
          split at step
          · peel_bind step as p
            peel_bind step as ⟨a1', s1', ws1, kl1⟩ with hbr
            peel_bind step as i1
            ok_inj step; subst step
            split at hbr
            · peel_bind hbr as bk
              peel_bind hbr as ⟨s2', w1⟩ with hw1
              have es2 : s2' = s := by
                split at hw1
                · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
                · peel_bind hw1 as w_p
                  split at hw1
                  · peel_bind hw1 as w2; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
                  · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
              change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1', s1', ws1, kl1) at hbr
              split at hbr
              · peel_bind hbr as b; peel_bind hbr as v3; peel_bind hbr as b1
                peel_bind hbr as v4; peel_bind hbr as v5; peel_bind hbr as i1'
                obtain ⟨⟨k, a2'⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                obtain ⟨⟨ad, a3'⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                obtain ⟨⟨l, a4'⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                peel_bind hbr as v6
                have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
                have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
                have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
                have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
                exact ks_trans hks (ks_same ⟨g1.1.trans (g2.1.trans g3.1), fun h => g3.2 (g2.2.1 (g1.2 h))⟩
                  (by rw [es2]) (by simp [fixedF, es2]))
              · peel_bind hbr as kl2
                have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
                rw [es2]; exact hks
            · have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
              exact hks
          · simp at step
        · rintro ⟨a, s, ws, kl, i⟩ y hks step
          unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
          dsimp only at step
          split at step
          · peel_bind step as p; peel_bind step as ⟨a1', s1', ws1, kl1⟩; peel_bind step as i1; simp at step
          · ok_inj step; subst step; exact hks
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h
        ok_inj h; subst h
        exact fin (Prod.mk.inj (Prod.mk.inj hr).2).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hr).2).2).1
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h
        have e := Result.ok_injective h
        rw [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e
        rw [Prod.mk.injEq] at e; obtain ⟨e_ar, e⟩ := e
        rw [Prod.mk.injEq] at e; obtain ⟨e_st, -⟩ := e
        exact fin ((congrArg (·.2.1) hr).trans e_ar.symm) ((congrArg (·.2.2.1) hr).trans e_st.symm)
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ks_refl P _
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ks_refl P _)
  | Gc _ =>
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ks_refl P _
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ks_refl P _
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ks_refl P _

set_option maxHeartbeats 3000000 in
/-- **The target walk moves along `KS`**: from its start to every state of the run that is running
or whose stop the path accepts (`walkRun_grow`'s induction). -/
theorem walkRun_ks (P : Nat → Prop) (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {cfg : CutWalk.SmfCtx} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : CutWalk.SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (hW : SegWritesIn P s) :
    KS P (x0.1, x0.2.1) (y.1, y.2.1) := by
  induction h with
  | refl => exact ks_refl P _
  | @iter n y z ps q hw hi ih =>
    have g0 := ih (.inl (BeamcProofs.CertCheck.CutWalk.iter_running hi))
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hr : run = true := BeamcProofs.CertCheck.CutWalk.iter_running hi
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    refine ks_trans g0 ?_
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
      exact ks_refl P _
    · refine iter_ks P R s choices stp hi hs ?_ hW
      intro hf k hk
      rcases hy with hy | hy
      · simp only at hy; rw [hy] at hf; cases hf
      · exact hy k hk
  | @event n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 hw ht hs ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      first | exact ht.1.1 | exact ht.1
    have h1 := ks_trans (ih (.inr hb)) (ks_tgtEvent P R ht hW)
    have hf := hs.frame
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hf
    refine ⟨h1.1, fun hL h0 => ?_, ?_⟩
    · have hS := h1.2.1 hL h0
      rw [hf]
      exact hS
    · rw [hf]
      exact h1.2.2

/-- **BAR-NC-KEEP part C's walk invariant**: along an accepted path's target walk, every register
the checker's state holds a node in satisfies `P`, and the heap register is `NONE` or satisfies `P`,
given it at the start, every write of the segment allowed (`SegWritesIn`, the producer), and every
register read leaf of the walk's arena allowed (`LeavesIn`, `arena_facts_ok` on the final arena). -/
theorem regsIn_run (P : Nat → Prop) (R : Reads) {s : opt_verify.seg.Segment}
    {choices : Slice U32} {cfg : CutWalk.SmfCtx} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : CutWalk.SmfState}
    (h : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (hW : SegWritesIn P s) (hL : LeavesIn P y.1) (h0 : SIn P x0.2.1) : SIn P y.2.1 :=
  (walkRun_ks P R h hy hW).2.1 hL h0

/-- **The walk keeps the unboxed lanes** (`MState.unboxed`, set once at its start). -/
theorem unboxed_run (R : Reads) {s : opt_verify.seg.Segment}
    {choices : Slice U32} {cfg : CutWalk.SmfCtx} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : CutWalk.SmfState}
    (h : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    y.2.1.unboxed = x0.2.1.unboxed :=
  congrArg Prod.snd (walkRun_ks (fun _ => True) R h hy (fun _ _ _ _ _ _ _ => trivial)).2.2

end BeamcProofs.CertCheck.RegsIn
