import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.Sim.MachEv

/-!
# `GcMach` from the machine's collection (`GcSite` v4; P3, statement 12-15, Draft 12-16 12:00)

`GcMach` (V2, `WalkGcStep.lean`) is the machine half of the walk's `Gc` step: what the collection
did to the registers, the memory, the value nodes' words and the regions, at the checker's states
of `apply_gc`. This file states its **one production lemma**, `gcMach_of_site`, shared by every
event that may move heap objects (NODE-ID 2): a `Gc` step (segprod T6: an inline `CallRt Yield /
GcAlloc` or `GrowStack`, a cold stub) and a paired barrier whose call may collect (rule 6).

`GcSite` (v4) is what such an event did, stated on the reads before (`R`) and after (`R'`) and
the checker's roots / kept locations, once for both kinds of event:

* `move`: for every coherent valuation of the base, a **word-level relocation** `g` (the machine's
  `MachEv.RelocFn`: beamrt's forwarding, `gc.rs:1104-1165`) and a new heap view: every root
  register / slot holds `g` of its old word and represents the same value in the new view; `g`
  fixes immediate-tagged words; the term words the collected state names lie in `Zn'.heap`
  (E2-ROOM). A non-collecting event (`GrowStack`, R-GROW) is `g = id` with `ReprKept`.
* `keptReg`: a `kept` register keeps its word;
* `stack`, `ctx`: the zones of the stack and `ctx` are the old ones (`feat/v2-coh-zones`).

v3's frame fields (SP, `ctx`, stack and `ctx` words) are gone: the collected state's memory is
only the carried root slots (`gcState`'s `mem := carry`), so `GcMach` reads nothing else.
-/

namespace BeamcProofs.CertCheck.GcMachProd

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.Region (Zones RegionFacts TermWord)
open BeamcProofs.CertCheck.Extend (ρx_new ρx)
open BeamcProofs.CertCheck.ApplyGc (Keep Held Stable.down stable_leaf)

/-- A value node of the `Term` lane (`E.valNode`). -/
def TermNode (A : WArena) (E : WEnv) (i : Nat) : Prop :=
  (A[i]?.any isValueNode) = true ∧ ∃ v, E.valNode i = some (.Term, v)

/-- **A node's word after the collection**: a `Term` value node's word moves by `g`, every other
node keeps its word. -/
noncomputable def relocW (A : WArena) (E : WEnv) (g : BitVec 64 → BitVec 64)
    (ρ : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  open Classical in if TermNode A E i then g (ρ i) else ρ i

/-- **What a collection point did** (`GcSite` v4), at the checker's base `(ar1, st1)` (after
`apply_gc`'s loop 0) and its collected state `st'`. -/
structure GcSite (Zn Zn' : Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (roots kept : Slice opt_verify.seg.Loc)
    (ar1 : Arena) (st1 st' : Coh.MState) : Prop where
  /-- The roots move by one word-level function `g`, keeping their values (in a new view);
  immediates are fixed; the term words the collected state names lie in the new heap zone.
  `g` is claimed only for a root word that is an immediate or represents a value (`RelocFn`):
  an untagged raw heap pointer root moves by its own rule (`gc.rs:2203-2210`). -/
  move : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    E.view.Le hv →
    ∃ (g : BitVec 64 → BitVec 64) (view' : BeamcProofs.Sim.HeapView),
      view'.Le hv' ∧ (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
      (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
        ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, BeamcProofs.Sim.FullRepr E.view (R.reg r.val) v) →
          R'.reg r.val = g (R.reg r.val)) ∧
        ∀ v, BeamcProofs.Sim.FullRepr E.view (R.reg r.val) v →
          BeamcProofs.Sim.FullRepr view' (R'.reg r.val) v) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ((R.mem.read64 (evalC (wArena ar1) E ρ R ad.val) &&& 3#64 = 3#64 ∨
            ∃ v, BeamcProofs.Sim.FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v) →
          R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) =
            g (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val))) ∧
        ∀ v, BeamcProofs.Sim.FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v →
          BeamcProofs.Sim.FullRepr view' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v) ∧
      (∀ w v, w &&& 3#64 = 3#64 → BeamcProofs.Sim.FullRepr E.view w v →
        BeamcProofs.Sim.FullRepr view' w v) ∧
      (∀ b k w, 0 < w.val → TermWord b k w st' → ((wArena ar1)[b.val]?.any isValueNode) = true →
        (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val)
  /-- A `kept` register keeps its word (a CSR the event preserves, not a root). -/
  keptReg : ∀ r : U32, certcheck_mach.loc_in kept (.Reg r) = ok true → R'.reg r.val = R.reg r.val
  /-- The stack and `ctx` zones are the old ones. -/
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx

/-- **A relocation-invariant tag test** (`certcheck_mach.rs` `relocation_invariant_tag_test`:
`SetCC(c, And(w, Imm mask), Imm k)` asserting equality, `mask` and `k` with both low tag bits set,
`w` a word of values only), stated by what it gives: its subgraph reads no leaf, and wherever it
holds, every value node it reaches holds an immediate-tagged word (which no collection moves). -/
def ImmLit (A : WArena) (ep : Nat) (n : Nat) (pol : Bool) : Prop :=
  (∀ y, Reaches A n y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧ epOK ep w = true) ∧
  ∀ (E : WEnv) (ρ : Nat → BitVec 64), PathVal A E ρ → ρ n = BeamcProofs.Sim.boolWord pol →
    ∀ y, Reaches A n y → (A[y]?.any isValueNode) = true → ρ y &&& 3#64 = 3#64

/-- **The literals that survive an epoch boundary** (`filter_lits`, NODE-ID 4): each GC-stable or
a relocation-invariant tag test. -/
def LitsKept (A : WArena) (ep : Nat) (lits : certcheck_word.Lits) : Prop :=
  ∀ p ∈ lits.v.val, Stable A ep p.1.val ∨ ImmLit A ep p.1.val p.2

/-- A word some root held before the collection (a root register's, a root slot's at its
address), or an immediate-tagged one: the words whose value the collection keeps. -/
def HeldW (R : Reads) (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64)
    (roots : Slice opt_verify.seg.Loc) (w : BitVec 64) : Prop :=
  (∃ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true ∧ R.reg r.val = w) ∨
  (∃ ad wd, opt_verify.seg.Loc.Mem ad wd ∈ roots.val ∧ R.mem.read64 (evalC A E ρ R ad.val) = w) ∨
  w &&& 3#64 = 3#64

/-! ## The register loop gives each clobbered register its own `Fresh` -/

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The register loop's invariant for fresh nodes: every register's node is below `L1` (an old
node) or a node of the arena no other register holds. -/
def FreshInv (L1 : Nat) (ar : Arena) (regs : List (U32 × U32)) : Prop :=
  L1 ≤ ar.nodes.val.length ∧ (ar.overflow = false → ∀ (j : Nat) (e : U32 × U32), regs[j]? = some e →
    e.2.val < L1 ∨ (e.2.val < ar.nodes.val.length ∧
      ∀ (j' : Nat) (e' : U32 × U32), regs[j']? = some e' → e'.2 = e.2 → j' = j))

theorem freshInv_step {roots kept : Slice opt_verify.seg.Loc} {L1 : Nat}
    (s s' : Arena × Coh.MState × Bool × Usize) (inv : FreshInv L1 s.1 s.2.1.regs.val)
    (step : certcheck_mach.apply_gc_loop1.body roots kept s.1 s.2.1 s.2.2.1 s.2.2.2 =
      ok (ControlFlow.cont s')) :
    FreshInv L1 s'.1 s'.2.1.regs.val := by
  obtain ⟨ar, st, o, r⟩ := s
  obtain ⟨hL, hinv⟩ := inv
  dsimp only at hL hinv
  unfold certcheck_mach.apply_gc_loop1.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  obtain ⟨⟨i1, i2⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨asr, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨kp, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨o2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨⟨arN, v⟩, hv, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨r1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  okc step
  split at hv
  · okc hv
    exact ⟨hL, hinv⟩
  · obtain ⟨⟨i3, arF⟩, hf, hv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv
    obtain ⟨⟨⟨i4, x4⟩, back⟩, hm, hv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv
    okc hv
    obtain ⟨hix2, -, hset⟩ := BeamcProofs.CertCheck.ApplyGc.vec_index_mut_ok' hm
    obtain ⟨fpre, fov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
    have hset' := hset (i4, i3)
    dsimp only at hset' ⊢
    refine ⟨le_trans hL fpre.length_le, fun hno j e hj => ?_⟩
    have hno' : ar.overflow = false := by
      cases hh : ar.overflow
      · rfl
      · rw [fov hh] at hno; cases hno
    obtain ⟨hid, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
    have hlenN := congrArg List.length hnodes
    simp only [List.length_append, List.length_singleton] at hlenN
    have hall := hinv hno'
    have lowAll : ∀ (j : Nat) (e : U32 × U32), st.regs.val[j]? = some e →
        e.2.val < ar.nodes.val.length := by
      intro j e h
      rcases hall j e h with h' | ⟨h', -⟩
      · omega
      · exact h'
    rw [hset', List.getElem?_set] at hj
    by_cases hjr : r.val = j
    · subst hjr
      rw [if_pos rfl, if_pos hix2] at hj
      cases hj
      refine .inr ⟨by rw [hlenN, hid]; omega, fun j' e' hj' he' => ?_⟩
      rw [hset', List.getElem?_set] at hj'
      by_cases hj'r : r.val = j'
      · exact hj'r.symm
      · rw [if_neg hj'r] at hj'
        have := lowAll j' e' hj'
        rw [he'] at this
        dsimp only at this
        omega
    · rw [if_neg hjr] at hj
      rcases hall j e hj with h | ⟨h, hu⟩
      · exact .inl h
      · refine .inr ⟨by omega, fun j' e' hj' he' => ?_⟩
        rw [hset', List.getElem?_set] at hj'
        by_cases hj'r : r.val = j'
        · subst hj'r
          rw [if_pos rfl, if_pos hix2] at hj'
          cases hj'
          dsimp only at he'
          rw [← he', hid] at h
          omega
        · rw [if_neg hj'r] at hj'
          exact hu j' e' hj' he'

/-- **A clobbered register's `Fresh` is its own** (`apply_gc_loop1`): in the collected registers,
a node at or past the base arena's length is held by one entry only. -/
theorem loop1_fresh {roots kept : Slice opt_verify.seg.Loc} {ar1 ar2 : Arena} {st1 : Coh.MState}
    {ok1 : Bool} {v : alloc.vec.Vec (U32 × U32)} {t : _}
    (below : ∀ e ∈ st1.regs.val, e.2.val < ar1.nodes.val.length)
    (h : certcheck_mach.apply_gc_loop1 ar1 st1 roots kept ok1 0#usize = ok (ar2, v, t))
    (no : ar2.overflow = false) :
    ∀ e1 ∈ v.val, ∀ e2 ∈ v.val, ar1.nodes.val.length ≤ e1.2.val → e1.2 = e2.2 → e1.1 = e2.1 := by
  unfold certcheck_mach.apply_gc_loop1 at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × Coh.MState × Bool × Usize) =>
      certcheck_mach.apply_gc_loop1.body roots kept x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => FreshInv ar1.nodes.val.length x.1 x.2.1.regs.val)
    (fun y => FreshInv ar1.nodes.val.length y.1 y.2.1.val)
    (fun s s' inv step => freshInv_step s s' inv step) ?_ _ _ ?_ h
  · intro e1 he1 e2 he2 hl heq
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.mp he1
    obtain ⟨j2, hj2⟩ := List.mem_iff_getElem?.mp he2
    rcases post.2 no j1 e1 hj1 with h1 | ⟨-, hu⟩
    · omega
    · have := hu j2 e2 hj2 heq.symm
      subst this
      rw [hj1] at hj2
      cases hj2
      rfl
  · intro x y inv step
    obtain ⟨ar, st, o, r⟩ := x
    unfold certcheck_mach.apply_gc_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      okc step
    · okc step
      exact inv
  · refine ⟨le_rfl, fun _ j e hj => .inl (below e (List.mem_of_getElem? hj))⟩

/-! ## A carried value node is a write of the epoch -/

/-- `mem_read`'s result: a write's value node, or a node that is no value node (a load). -/
theorem mem_read_origin {ar ar1 : Arena} {st : Coh.MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE)
    (no : ar1.overflow = false) :
    (∃ e ∈ st.mem.val, e.2.2 = x1) ∨ ∃ w, (wArena ar1)[x1.val]? = some w ∧ isValueNode w = false := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have spec := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    okc h
    obtain ⟨k, hk, hkv, -⟩ := spec.1 (by simpa using hdn) hne
    exact .inl ⟨_, List.getElem_mem hk, hkv⟩
  · obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, -, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    right
    split at h
    · obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, BeamcProofs.CertCheck.PathValBridge.w_of (hnode no), rfl⟩
    · obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, BeamcProofs.CertCheck.PathValBridge.w_of (hnode no), by
        simp only [ofExtractedLeaf, decodeLeaf]
        split_ifs <;> simp [ofExtracted, isValueNode]⟩

/-- Loop 0's invariant for carried value nodes. -/
def CarryInv (mem0 : List (U32 × U8 × U32)) (s : Arena × Coh.MState × Bool ×
    alloc.vec.Vec (U32 × U8 × U32) × Usize) : Prop :=
  s.2.1.mem.val = mem0 ∧ (s.2.2.1 = true → s.1.overflow = false → ∀ e ∈ s.2.2.2.1.val,
    (∃ e' ∈ mem0, e'.2.2 = e.2.2) ∨ ∃ w, (wArena s.1)[e.2.2.val]? = some w ∧ isValueNode w = false)

/-- **A carried value node is a write of the epoch** (`apply_gc_loop0`: `mem_read` gives a write's
value node or a load). -/
theorem loop0_carry (R : Reads) {roots kept : Slice opt_verify.seg.Loc} {ar ar1 : Arena} {st st1 : Coh.MState}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.apply_gc_loop0 ar st roots kept true
      (alloc.vec.Vec.new (U32 × U8 × U32)) 0#usize = ok (ar1, st1, true, carry))
    (no : ar1.overflow = false) :
    ∀ e ∈ carry.val, ((wArena ar1)[e.2.2.val]?.any isValueNode) = true →
      ∃ e' ∈ st1.mem.val, e'.2.2 = e.2.2 := by
  unfold certcheck_mach.apply_gc_loop0 at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × Coh.MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.apply_gc_loop0.body roots kept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (CarryInv st.mem.val)
    (fun (y : Arena × Coh.MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) =>
      CarryInv st.mem.val (y.1, y.2.1, y.2.2.1, y.2.2.2, 0#usize))
    ?_ ?_ _ _ ⟨rfl, fun _ _ e he => by simp at he⟩ h
  · obtain ⟨hm, hc⟩ := post
    dsimp only at hm hc
    intro e he hv
    rcases hc rfl no e he with ⟨e', he', heq⟩ | ⟨w, hw, hnv⟩
    · exact ⟨e', by rw [hm]; exact he', heq⟩
    · rw [hw] at hv; simp [hnv] at hv
  · rintro ⟨ar', st', o, c, i⟩ s' ⟨hm, hc⟩ step
    dsimp only at hm hc
    unfold certcheck_mach.apply_gc_loop0.body at step
    try dsimp only at step
    obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    split at step
    case isFalse => okc step
    split at step
    case isFalse => okc step
    obtain ⟨l, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨arN, stN, oN, cN⟩, hm', step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨i5, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    okc step
    cases l with
    | Reg _ =>
      try dsimp only at hm'
      have e := Result.ok_injective hm'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨hm, hc⟩
    | Flags =>
      try dsimp only at hm'
      have e := Result.ok_injective hm'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨hm, hc⟩
    | Mem addr width =>
      obtain ⟨⟨a, ar2, st2⟩, hs, hm'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm'
      change (if a = ssa_sym.sym.NONE then _ else _) = _ at hm'
      have s2 : Step (ar', st') (ar2, st2) := (BeamcProofs.CertCheck.SubstState.substS R hs).1.1
      have hm2 : st2.mem.val = st.mem.val := by rw [s2.2.2.2.1]; exact hm
      have keep : o = true → ar2.overflow = false → ∀ e ∈ c.val, (∃ e' ∈ st.mem.val, e'.2.2 = e.2.2) ∨
          ∃ w, (wArena ar2)[e.2.2.val]? = some w ∧ isValueNode w = false := by
        intro ho hno e he
        have hno' : ar'.overflow = false := by
          cases hh : ar'.overflow
          · rfl
          · rw [s2.1.2 hh] at hno; cases hno
        rcases hc ho hno' e he with h1 | ⟨w, hw, hnv⟩
        · exact .inl h1
        · exact .inr ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix s2.1.1) hw, hnv⟩
      by_cases hane : a = ssa_sym.sym.NONE
      · rw [if_pos hane] at hm'
        have e := Result.ok_injective hm'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨hm2, fun h => by cases h⟩
      rw [if_neg hane] at hm'
      obtain ⟨b, -, hm'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm'
      obtain ⟨⟨a1, b1, v⟩, hab, hm'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm'
      have e := Result.ok_injective hm'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      cases b
      · rw [if_neg (by simp)] at hab
        have e := Result.ok_injective hab
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨hm2, fun h => by cases h⟩
      · rw [if_pos rfl] at hab
        obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hab
        obtain ⟨⟨b2, v2⟩, hbv, hab⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hab
        have e := Result.ok_injective hab
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have g3 := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows hr
        obtain ⟨hoo, hcv⟩ := BeamcProofs.CertCheck.ApplyGcMem.slot_spec hbv
        refine ⟨hm2, fun hb2 hno e he => ?_⟩
        have hno2 : ar2.overflow = false := by
          cases hh : ar2.overflow
          · rfl
          · rw [g3.2 hh] at hno; cases hno
        have up : ∀ e ∈ c.val, (∃ e' ∈ st.mem.val, e'.2.2 = e.2.2) ∨
            ∃ w, (wArena ar3)[e.2.2.val]? = some w ∧ isValueNode w = false := by
          intro e he
          rcases keep (hoo hb2) hno2 e he with h1 | ⟨w, hw, hnv⟩
          · exact .inl h1
          · exact .inr ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g3.1) hw, hnv⟩
        rcases hcv hb2 with hc2 | ⟨hc2, hv0, -⟩
        · rw [hc2] at he; exact up e he
        · rw [hc2] at he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact up e he
          · rcases mem_read_origin hr hv0 hno with ⟨e', he', heq⟩ | h2
            · exact .inl ⟨e', by rw [← hm2]; exact he', heq⟩
            · exact .inr h2
  · rintro ⟨ar', st', o, c, i⟩ y ⟨hm, hc⟩ step
    dsimp only at hm hc
    unfold certcheck_mach.apply_gc_loop0.body at step
    try dsimp only at step
    obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨l, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact ⟨hm, hc⟩
    · okc step; exact ⟨hm, hc⟩

/-- An immediate-tagged constant's word has both low tag bits set. -/
theorem imm_tag {c : U64} (h : c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) :
    BitVec.ofNat 64 c.val &&& 3#64 = 3#64 := by
  simp only [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_IMMED] at h
  have hv : c.val &&& 3 = 3 := by
    have := congrArg UScalar.val h
    simpa [UScalar.val_and] using this
  have hlt : c.val < 2 ^ 64 := by scalar_tac
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, Nat.mod_eq_of_lt hlt, hv]

/-- **`GcMach` from the machine's collection.** At a `GcSite` whose checker states are the
collection's (`GcOut`), with 8-byte root slots (`Slots8`), no `kept` slot, root slot addresses
that are machine trees, not the flags leaf (T6: `sp_node`), the literals `filter_lits`
keeps (`LitsKept`), root value nodes of the `Term` lane (#1717 `is_term_value`), and surviving
term facts based on value nodes (`termsRooted`, RULES.md `TermFactsRooted`: R3 makes `gc_keeps_node`
keep only root-held bases), the machine half of the walk's `Gc` step holds. -/
theorem gcMach_of_site {Zn Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits}
    {ar : Arena} {st : Coh.MState} {roots kept : Slice opt_verify.seg.Loc} {room : U32}
    {ar1 ar2 arF : Arena} {st1 st2 stF : Coh.MState}
    (out : GcOut R lits ar st roots kept room ar1 st1 ar2 st2 arF stF)
    (s8 : Slots8 roots kept) (keptNoMem : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∉ kept.val)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (lk : LitsKept (wArena ar1) st2.epoch.val lits)
    (termRoots : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → ∀ x, StateNode st2 x →
      ((wArena ar2)[x]?.any isValueNode) = true → ∀ t v, E.valNode x = some (t, v) → t = .Term)
    (termsRooted : ∀ b ∈ st2.terms.val, ((wArena ar1)[b.val]?.any isValueNode) = true)
    {hv hv' : BeamcProofs.Sim.HeapView} (site : GcSite Zn Zn' R R' hv hv' roots kept ar1 st1 st2) :
    GcMach Zn Zn' R R' hv hv' lits roots kept ar1 st1 ar2 st2 := by
  classical
  intro fa ba rb E ρ φ hc opq cv lt ll vw
  obtain ⟨g, view', vle', gImm, gReg, gSlot, gImmV, gZone⟩ := site.move E ρ φ hc cv vw
  obtain ⟨carry, v, ep, er, T, G, Z, rfl, hl0, hl1, -, -, -, hcar, g12, hlen, hreg, hG, hT, hZ, her,
    hep, -⟩ := out
  obtain ⟨wf2, fu2, no2, sm2⟩ := fa
  have pre : ar1.nodes.val <+: ar2.nodes.val := g12.1
  have preW := wArena_prefix pre
  have nf := g12.2.2 no2
  have len1 : (wArena ar1).length = ar1.nodes.val.length := by simp [wArena]
  have old : ∀ {i : Nat}, i < ar1.nodes.val.length → (wArena ar2)[i]? = (wArena ar1)[i]? :=
    fun hi => wArena_getElem?_of_lt pre hi
  have lt1 : ∀ {i : Nat} {w : WNode}, (wArena ar1)[i]? = some w → i < ar1.nodes.val.length :=
    fun h => len1 ▸ (List.getElem?_eq_some_iff.mp h).1
  have newFresh : ∀ {i : Nat} {w : WNode}, ar1.nodes.val.length ≤ i → (wArena ar2)[i]? = some w →
      ∃ k, w = .Fresh k := by
    intro i w hi hw
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hw
    cases hn : ar2.nodes.val[i]? with
    | none => rw [hn] at hw; cases hw
    | some nd =>
      obtain ⟨f, rfl⟩ := nf i hi nd hn
      rw [hn] at hw
      exact ⟨f, (Option.some.inj hw).symm⟩
  -- the new words
  let fW : Nat → BitVec 64 := fun i =>
    if h : ∃ e ∈ v.val, e.2.val = i then R'.reg (Classical.choose h).1.val else 0
  let fv : Nat → BitVec 64 := fun i =>
    if i < ar1.nodes.val.length then relocW (wArena ar1) E g ρ i else fW i
  let live' : Nat → Prop := fun i => i < ar1.nodes.val.length ∧ E.live i ∧
    (TermNode (wArena ar1) E i → HeldW R (wArena ar1) E ρ roots (ρ i))
  let E0 : WEnv :=
    { E with view := view', epoch := ep.val,
             memAt := fun e => if e = ep.val then some R'.mem else E.memAt e }
  have fv_old : ∀ {i : Nat}, i < ar1.nodes.val.length → fv i = relocW (wArena ar1) E g ρ i :=
    fun hi => if_pos hi
  have ag : EnvAgree (wArena ar1) ep.val E E0 := by
    refine ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, rfl, fun i a e hi hlt => ?_⟩
    show (if u e = ep.val then _ else _) = _
    rw [if_neg (by omega)]
  have hle : st1.epoch.val ≤ ep.val := by omega
  have hfv : ∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i := by
    intro i w hw hnv
    rw [fv_old (lt1 hw), relocW, if_neg]
    rintro ⟨hv, -⟩
    rw [hw] at hv
    simp [hnv] at hv
  -- a register of the collected state: its entry in the base
  have regBase : ∀ e ∈ v.val, ∃ e0 ∈ st1.regs.val, e.1 = e0.1 ∧
      ((e.2 = e0.2 ∧ Keep ar2 st1.epoch.val roots kept e) ∨
        (ar1.nodes.val.length ≤ e.2.val ∧ ∃ k, ar2.nodes.val[e.2.val]? = some (.Fresh k))) := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · exact ⟨e0, he0, h1, .inl ⟨h2, hk rfl⟩⟩
    · exact ⟨e0, he0, h1, .inr (hf no2)⟩
  have holds : ∀ e0 ∈ st1.regs.val, R.reg e0.1.val = ρ e0.2.val :=
    fun e0 he0 => hc.hm.regs _ _ ⟨e0, he0, rfl, rfl⟩
  have below : ∀ e0 ∈ st1.regs.val, e0.2.val < ar1.nodes.val.length :=
    fun e0 he0 => ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
  have liveOf : ∀ x, StateNode st1 x → ((wArena ar1)[x]?.any isValueNode) = true → E.live x := by
    intro x hx hv
    obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[x]? = some w := by
      cases h : (wArena ar1)[x]? with
      | none => rw [h] at hv; cases hv
      | some w => exact ⟨w, rfl⟩
    exact cv x (.inl hx) ar2 ⟨pre, g12.2.1⟩ no2 sm2 wf2 x .refl (by rw [old (lt1 hw)]; exact hv)
  -- a live `Term` value node's word represents its value
  have termRepr : ∀ x, TermNode (wArena ar1) E x → E.live x →
      ∃ val, BeamcProofs.Sim.FullRepr E.view (ρ x) val := by
    rintro x ⟨hv, val, hvn⟩ hl
    obtain ⟨t, v', hvn', hlr⟩ := hc.pv.value x hl hv
    rw [hvn] at hvn'
    cases hvn'
    exact ⟨val, hlr⟩
  -- a `Term` value node's new word represents its value when its old word was a root's
  have moveTerm : ∀ i, TermNode (wArena ar1) E i → HeldW R (wArena ar1) E ρ roots (ρ i) →
      ∀ val, BeamcProofs.Sim.FullRepr E.view (ρ i) val →
        BeamcProofs.Sim.FullRepr view' (g (ρ i)) val := by
    intro i _ hh val hr
    rcases hh with ⟨r, hr0, hw⟩ | ⟨ad, wd, hm, hw⟩ | himm
    · obtain ⟨e1, e2⟩ := gReg r hr0
      rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
    · obtain ⟨e1, e2⟩ := gSlot ad wd hm
      rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
    · rw [gImm _ himm]; exact gImmV _ _ himm hr
  -- a root register's value node is a live `Term` node
  have rootTerm : ∀ e ∈ v.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧ isValueNode w = true) →
      e.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.val := by
    intro e he ⟨w, hw, hv⟩
    obtain ⟨e0, he0, h1, ⟨h2, -⟩ | ⟨hl, k, hk⟩⟩ := regBase e he
    · have hb : e.2.val < ar1.nodes.val.length := by rw [h2]; exact below e0 he0
      have hw1 : (wArena ar1)[e.2.val]? = some w := by rw [← old hb]; exact hw
      have hsn : StateNode st1 e.2.val := .inl ⟨e0, he0, by rw [h2]⟩
      have hv1 : ((wArena ar1)[e.2.val]?.any isValueNode) = true := by rw [hw1]; simpa using hv
      obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ (liveOf _ hsn hv1) hv1
      have ht := termRoots E ρ φ hc e.2.val (.inl ⟨e, he, rfl⟩)
        (by rw [hw]; simpa using hv) t val hvn
      subst ht
      exact ⟨hb, hv1, val, hvn⟩
    · obtain ⟨f, hf⟩ := newFresh hl hw
      subst hf; simp [isValueNode] at hv
  -- (named steps, proved below from `apply_gc`'s loops)
  have freshU : ∀ e1 ∈ v.val, ∀ e2 ∈ v.val, ar1.nodes.val.length ≤ e1.2.val → e1.2 = e2.2 →
      e1.1 = e2.1 := by
    obtain ⟨t, h1⟩ := hl1
    exact loop1_fresh below h1 no2
  have carryLive : ∀ e ∈ carry.val, ((wArena ar1)[e.2.2.val]?.any isValueNode) = true →
      StateNode st1 e.2.2.val := by
    intro e he hv
    obtain ⟨e', he', heq⟩ := loop0_carry R hl0 hc.noOvf e he hv
    exact .inr (.inl ⟨e', he', .inr (by rw [heq])⟩)
  -- a carried root slot: its value node, its address, its word
  have carryRoot : ∀ e ∈ carry.val, ((wArena ar1)[e.2.2.val]?.any isValueNode) = true →
      e.2.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.2.val ∧
      ∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ roots.val ∧ ρ e.1.val = evalC (wArena ar1) E ρ R ad.val ∧
        R.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he hv
    have hok := hcar e he
    obtain ⟨-, hm8, hr | ⟨ad, hm, -⟩⟩ := hok
    · obtain ⟨ad, hm, ⟨-, hgood⟩, w, hw, -⟩ := hr
      have hb : e.2.2.val < ar1.nodes.val.length := lt1 hw
      have hl := liveOf _ (carryLive e he hv) hv
      obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ hl hv
      have ht := termRoots E ρ φ hc e.2.2.val (.inr (.inl ⟨e, he, .inr rfl⟩))
        (by rw [old hb]; exact hv) t val hvn
      subst ht
      have hg := hgood (slotTree ad _ hm).1 E ρ φ hc
      unfold GoodV at hg
      rw [(slotTree ad _ hm).2] at hg
      exact ⟨hb, ⟨hv, val, hvn⟩, ad, hm, hg, hm8 (carry8 s8 (hcar e he)) E ρ φ hc⟩
    · exact absurd hm (keptNoMem ad _)
  -- a register's node in the collected state: a root's `Term` value node, a GC-stable old node,
  -- or a new `Fresh`
  have regNode : ∀ e ∈ v.val, (e.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.val ∧
        StateNode st1 e.2.val ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
        R.reg e.1.val = ρ e.2.val) ∨
      (e.2.val < ar1.nodes.val.length ∧ Stable (wArena ar1) st1.epoch.val e.2.val ∧ R.reg e.1.val = ρ e.2.val ∧
        (R'.reg e.1.val = R.reg e.1.val)) ∨
      (ar1.nodes.val.length ≤ e.2.val ∧ ∃ k, (wArena ar2)[e.2.val]? = some (.Fresh k)) := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | ⟨hl, k, hk⟩⟩ := regBase e he
    · have hb : e.2.val < ar1.nodes.val.length := by rw [h2]; exact below e0 he0
      have hR : R.reg e.1.val = ρ e.2.val := by rw [h1, holds e0 he0, h2]
      rcases hk with ⟨hr, w, hw, hv⟩ | ⟨hr, c, hcc, himm⟩ | ⟨hkr, hs⟩
      · obtain ⟨-, ht⟩ := rootTerm e he ⟨w, hw, hv⟩
        exact .inl ⟨hb, ht, .inl ⟨e0, he0, by rw [h2]⟩, hr, hR⟩
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm c) := by rw [← old hb]; exact hcc
        refine .inr (.inl ⟨hb, stable_leaf hcc1 rfl rfl rfl, hR, ?_⟩)
        have h3 : R.reg e.1.val &&& 3#64 = 3#64 := by
          rw [hR, hc.pv.imm _ c hcc1]; exact imm_tag himm
        rw [(gReg e.1 hr).1 (.inl h3), hR, hc.pv.imm _ c hcc1]
        exact gImm _ (imm_tag himm)
      · exact .inr (.inl ⟨hb, Stable.down (wArena_prefix pre) wf2 (len1 ▸ hb) hs, hR,
          site.keptReg e.1 hkr⟩)
    · exact .inr (.inr ⟨hl, k, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl⟩)
  -- the re-evaluated word of an old node that is GC-stable or a value node
  have cvOld : ∀ x, x < ar1.nodes.val.length →
      (Stable (wArena ar1) st1.epoch.val x ∨ ((wArena ar1)[x]?.any isValueNode) = true) →
      collectVal (wArena ar2) E0 ρ φ fv x = relocW (wArena ar1) E g ρ x := by
    intro x hx hsv
    rcases hsv with hs | hv
    · obtain ⟨w, hw, hnv, -⟩ := hs x .refl
      have e1 : collectVal (wArena ar2) E0 ρ φ fv x = ρ x :=
        stable_eval (wArena_prefix pre) wf2 hc.pv hc.fv ag hfv (fun _ => rfl) x (hs.ep_mono hle)
      rw [e1, relocW, if_neg]
      rintro ⟨hv, -⟩; rw [hw] at hv; simp [hnv] at hv
    · obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[x]? = some w := by
        cases h : (wArena ar1)[x]? with
        | none => rw [h] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      have hv' : isValueNode w = true := by rw [hw] at hv; simpa using hv
      show ρx (wArena ar2) 0 E0 ρ φ fv φ x = _
      rw [ρx_new wf2 (Nat.zero_le x), old hx, hw, BeamcProofs.CertCheck.Extend.nodeVal_of_value hv', fv_old hx]
  -- the value nodes the collected state holds are live
  have heldLive : ∀ x : U32, Held ar2 st1.epoch.val v.val carry.val x →
      ((wArena ar2)[x.val]?.any isValueNode) = true → live' x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs) hv
    · rcases regNode e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, -⟩ | ⟨hl, k, hk⟩
      · rw [old hb] at hv
        exact ⟨hb, liveOf _ hsn hv, fun _ => .inl ⟨e.1, hr, hR⟩⟩
      · obtain ⟨w, hw, hnv, -⟩ := hs _ .refl
        rw [old hb, hw] at hv; simp [hnv] at hv
      · rw [hk] at hv; simp [isValueNode] at hv
    · obtain ⟨-, -, hr | ⟨ad, hm, -⟩⟩ := hcar e he
      · obtain ⟨-, -, -, w, hw, hv1⟩ := hr
        have hv1' : ((wArena ar1)[e.2.2.val]?.any isValueNode) = true := by rw [hw]; simpa using hv1
        obtain ⟨hb, -, ad, hm, hev, hrd⟩ := carryRoot e he hv1'
        refine ⟨hb, liveOf _ (carryLive e he hv1') hv1', fun _ => .inr (.inl ⟨ad, e.2.1, hm, ?_⟩)⟩
        rw [← hev, hrd]
      · exact absurd hm (keptNoMem ad _)
    · obtain ⟨w, hw, hnv, -⟩ := hs _ .refl
      rw [hw] at hv; simp [hnv] at hv
  refine ⟨E0, fv, live', ag, opq, vle', hfv, ?_, site.keptReg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- value nodes: their new words represent their values in the new view
    intro i w hw hv ⟨hi, hl, hheld⟩
    have hw1 : (wArena ar1)[i]? = some w := by rw [← old hi]; exact hw
    have hv1 : ((wArena ar1)[i]?.any isValueNode) = true := by rw [hw1]; simpa using hv
    obtain ⟨t, val, hvn, hrep⟩ := hc.pv.value i hl hv1
    refine ⟨t, val, hvn, ?_⟩
    show BeamcProofs.Sim.LaneRepr view' t (fv i) val
    rw [fv_old hi, relocW]
    by_cases ht : TermNode (wArena ar1) E i
    · rw [if_pos ht]
      obtain ⟨-, val', hvn'⟩ := id ht
      rw [hvn] at hvn'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hvn')
      exact moveTerm i ht (hheld ht) _ hrep
    · rw [if_neg ht]
      cases t with
      | Term => exact absurd ⟨hv1, val, hvn⟩ ht
      | RawHeapPtr => exact hrep.elim
      | I64 => exact hrep
      | F64 => exact hrep
      | Bool => exact hrep
  · -- a root register holding an immediate keeps it
    intro e he hr ⟨c, hc1, hci⟩
    rcases regNode e he with ⟨-, ⟨hv, -⟩, -⟩ | ⟨-, -, -, hk⟩ | ⟨hl, -⟩
    · rw [hc1] at hv; simp [isValueNode] at hv
    · exact hk
    · exact absurd (lt1 hc1) (by omega)
  · -- a register holding a value node or a `Fresh` holds its new word
    intro e he ⟨w, hw, hk⟩
    rcases regNode e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, hR, hk'⟩ | ⟨hl, k, hk2⟩
    · obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ hsn ht.1)
      rw [fv_old hb, relocW, if_pos ht, (gReg e.1 hr).1 (.inr ⟨val, by rw [hR]; exact hval⟩), hR]
    · rcases hk with hv | ⟨kf, rfl⟩
      · obtain ⟨w', hw', hnv, -⟩ := hs _ .refl
        rw [old hb, hw'] at hw
        have := Option.some.inj hw
        subst this
        rw [hv] at hnv; cases hnv
      · rw [hk', hR, fv_old hb, relocW, if_neg]
        rintro ⟨hv, -⟩
        rw [← old hb, hw] at hv; simp [isValueNode] at hv
    · have hex : ∃ e' ∈ v.val, e'.2.val = e.2.val := ⟨e, he, rfl⟩
      show R'.reg e.1.val = (if e.2.val < ar1.nodes.val.length then _ else fW e.2.val)
      rw [if_neg (by omega)]
      show R'.reg e.1.val = (if h : ∃ e' ∈ v.val, e'.2.val = e.2.val then _ else 0)
      rw [dif_pos hex]
      obtain ⟨hm, heq⟩ := Classical.choose_spec hex
      rw [freshU e he _ hm hl (UScalar.eq_of_val_eq heq.symm)]
  · -- the value nodes the collected state names are live
    intro x hx w hw hv
    have hv2 : ((wArena ar2)[x]?.any isValueNode) = true := by rw [hw]; simpa using hv
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · exact heldLive _ (.inl ⟨e, he, rfl⟩) hv2
    · obtain ⟨hs, -⟩ := hcar e he
      obtain ⟨w', hw', hnv, -⟩ := hs _ .refl
      rw [old (lt1 hw'), hw'] at hv2; simp [hnv] at hv2
    · exact heldLive _ (.inr (.inl ⟨e, he, rfl⟩)) hv2
    · exact heldLive _ (hG e he).2 hv2
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact heldLive _ (.inl ⟨e, he', rfl⟩) hv2
    · exact heldLive _ (hT t ht).2 hv2
  · show (if ep.val = ep.val then some R'.mem else E.memAt ep.val) = some R'.mem
    rw [if_pos rfl]
  · -- the carried root slots hold their values' new words
    intro e he
    obtain ⟨hs, -, hr | ⟨ad, hm, -⟩⟩ := hcar e he
    · obtain ⟨-, -, -, w, hw, hv⟩ := hr
      have hv1 : ((wArena ar1)[e.2.2.val]?.any isValueNode) = true := by rw [hw]; simpa using hv
      obtain ⟨hb, ht, ad, hm, hev, hrd⟩ := carryRoot e he hv1
      obtain ⟨w', hw', -, -⟩ := hs _ .refl
      obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ (carryLive e he hv1) ht.1)
      rw [cvOld _ (lt1 hw') (.inl hs), cvOld _ hb (.inr hv1), relocW, relocW, if_pos ht, if_neg]
      · rw [hev, (gSlot ad e.2.1 hm).1 (.inr ⟨val, by rw [← hev, hrd]; exact hval⟩), ← hev, hrd]
      · rintro ⟨hv', -⟩
        obtain ⟨w'', hw'', hnv, -⟩ := hs _ .refl
        rw [hw''] at hv'; simp [hnv] at hv'
    · exact absurd hm (keptNoMem ad _)
  · -- the regions: the stack and `ctx` as before, no young region, the terms in the new heap zone
    refine ⟨fun k w hw hsw => ?_, fun k hk => ?_, fun b k w hw hH => ?_, fun b k w hw ht => ?_⟩
    · rw [site.stack]; exact hc.region.stack k w hw hsw
    · rw [site.ctx]; exact hc.region.ctx k hk
    · exfalso
      obtain ⟨-, hr, -⟩ := hH
      first | exact absurd hr (by decide) | (simp [gcState] at hr) | (revert hr; decide)
    · have hbT : b ∈ T.val := by
        simpa [gcState, BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      have hb : b.val < ar1.nodes.val.length := rb.2 b (hT b hbT).1
      have hbT2 : b ∈ (gcState st1 v carry ep er T G Z).terms.val := by
        simp only [gcState]; exact hbT
      have hvb := termsRooted b hbT2
      show (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat w.val
      rw [cvOld _ hb (.inr hvb)]
      exact gZone b k w hw ht hvb
  · -- the kept literals' value nodes keep their words
    intro p hp
    rcases lk p hp with hs | ⟨nl, hi⟩
    · exact stableFv_of_stable hs
    · intro y hy
      obtain ⟨w, hw, hnl, hepw⟩ := nl y hy
      refine ⟨w, hw, hnl, fun hv => ?_, hepw⟩
      have himm := hi E ρ hc.pv (lt p hp) y hy (by rw [hw]; simpa using hv)
      rw [fv_old (lt1 hw), relocW]
      split
      · exact gImm _ himm
      · rfl
  · -- the kept literals reach only live value nodes
    intro p hp T gT noT smT wfT y hy hv
    have hl := ll p hp T (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨pre, g12.2.1⟩ gT) noT smT wfT
      y hy hv
    have preT : wArena ar1 <+: wArena T := wArena_prefix ((g12.1).trans gT.1)
    rcases lk p hp with hs | ⟨nl, hi⟩
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      have hy1 := BeamcProofs.CertCheck.LiveStep.Reaches.down preT wfT (len1 ▸ lt1 hw) hy
      obtain ⟨w', hw', hnv, -⟩ := hs y hy1
      have hyl : y < ar1.nodes.val.length := lt1 hw'
      rw [BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl), hw'] at hv
      simp [hnv] at hv
    · obtain ⟨w, hw, -⟩ := nl _ .refl
      have hy1 := BeamcProofs.CertCheck.LiveStep.Reaches.down preT wfT (len1 ▸ lt1 hw) hy
      obtain ⟨w', hw', -⟩ := nl y hy1
      have hyl : y < ar1.nodes.val.length := lt1 hw'
      have hv1 : ((wArena ar1)[y]?.any isValueNode) = true := by
        rw [← BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl)]; exact hv
      exact ⟨hyl, hl, fun _ => .inr (.inr (hi E ρ hc.pv (lt p hp) y hy1 hv1))⟩

end BeamcProofs.CertCheck.GcMachProd
