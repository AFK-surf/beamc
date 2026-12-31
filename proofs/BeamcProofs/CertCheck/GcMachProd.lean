import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.Sim.MachEv

/-!
# `GcMachPin` from the machine's collection (`GcSite` v4; P3, statement 12-15, Draft 12-16 12:00)

`GcMachPin` (V2, `WalkGcStep.lean`) is the machine half of the walk's `Gc` step: what the collection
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
* `keptReg`: a saved register that is no root and holds a GC-stable word keeps it (`SavedKeep`);
* `csr` (`CsrSite`): the entry words after the event, `csrW`: a register or carried home slot that
  holds `Csr(k)` holds `csrW k` after it. The collection moves that word when the caller has CSR
  `k` as a register root (`MachEv.frameLoc`), so `csrW k` need not be the old word
  (CSR-PHYSREG-ROOT);
* `stack`, `ctx`: the zones of the stack and `ctx` are the old ones (`feat/v2-coh-zones`).

v3's frame fields (SP, `ctx`, stack and `ctx` words) are gone: the collected state's memory is
only the carried root slots (`gcState`'s `mem := carry`), so `GcMachPin` reads nothing else.
-/

namespace BeamcProofs.CertCheck.GcMachProd
variable {ub : Nat → Bool}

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

/-- A word some root held before the collection (a root register's, a root slot's at its
address), or an immediate-tagged one: the words whose value the collection keeps. -/
def HeldW (R : Reads) (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64)
    (roots : Slice opt_verify.seg.Loc) (w : BitVec 64) : Prop :=
  (∃ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true ∧ R.reg r.val = w) ∨
  (∃ ad wd, opt_verify.seg.Loc.Mem ad wd ∈ roots.val ∧ R.mem.read64 (evalC A E ρ R ad.val) = w) ∨
  w &&& 3#64 = 3#64

/-- The live set after a collection at the base `ar1` with roots `roots`: the value nodes live
before it, the `Term`-lane ones only when their word was a root's (the collector keeps nothing
else). -/
def GcLive (R : Reads) (roots : Slice opt_verify.seg.Loc) (ar1 : Arena) (E : WEnv)
    (ρ : Nat → BitVec 64) (i : Nat) : Prop :=
  i < ar1.nodes.val.length ∧ E.live i ∧
    (TermNode (wArena ar1) E i → HeldW R (wArena ar1) E ρ roots (ρ i))

/-- Like `GcLive`, parameterized by `en`: at a non-collecting stack-growth boundary (`en = false`),
nothing is collected so every live node of `E` stays live. -/
def GcLiveAt (en : Bool) (R : Reads) (roots : Slice opt_verify.seg.Loc) (ar1 : Arena) (E : WEnv)
    (ρ : Nat → BitVec 64) (i : Nat) : Prop :=
  i < ar1.nodes.val.length ∧ E.live i ∧
    (en = true → TermNode (wArena ar1) E i → HeldW R (wArena ar1) E ρ roots (ρ i))

@[simp]
theorem gcLiveAt_true (R : Reads) (roots : Slice opt_verify.seg.Loc) (ar1 : Arena) (E : WEnv)
    (ρ : Nat → BitVec 64) : GcLiveAt true R roots ar1 E ρ = GcLive R roots ar1 E ρ := by
  funext i; simp [GcLiveAt, GcLive]

theorem gcLiveAt_of_gcLive {en : Bool} {R : Reads} {roots : Slice opt_verify.seg.Loc} {ar1 : Arena}
    {E : WEnv} {ρ : Nat → BitVec 64} {i : Nat} (h : GcLive R roots ar1 E ρ i) :
    GcLiveAt en R roots ar1 E ρ i :=
  ⟨h.1, h.2.1, fun _ => h.2.2⟩

/-- **The entry words across a collection** (CSR-PHYSREG-ROOT): `csrW k` is the entry word of CSR
`k` after it. The collector moves the word of a caller's `PhysReg` root at its home: the save slot
of the frame that saved the CSR, else the register. The checker carries the leaf `Csr(k)` only
there (`csr_leaf_kept`, `csr_home_slot`), so these two homes are all that read it. `en`: the
collection is inside the frame. Machine side: `csrW` is `Callee.homeCsr` of the state after
(`CsrSiteMach.lean`). -/
structure CsrSite (Zn : Zones) (R R' : Reads) (csrW : Nat → BitVec 64) (en : Bool)
    (saved : Slice opt_verify.seg.Loc) (ar1 : Arena) (st1 st' : Coh.MState) (P : WEnv → Prop) :
    Prop where
  /-- `Reg k` holding `Csr(k)`, `k` with no home slot, holds the new entry word. -/
  reg : ∀ e ∈ st1.regs.val, ∀ k, (wArena ar1)[e.2.val]? = some (.Csr k) → e.1 = UScalar.cast .U32 k →
    BeamcProofs.CertCheck.ApplyGc.HomeNone st1 e.1 en →
    certcheck_mach.loc_in saved (.Reg e.1) = ok true → R'.reg e.1.val = csrW k.val
  /-- `r`'s home slot, carried with `Csr(r)`, holds the new entry word. -/
  home : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → ∀ e ∈ st'.mem.val, ∀ r : U32,
    certcheck_mach.csr_home_slot st1 r en = ok e.1 → e.1 ≠ ssa_sym.sym.NONE →
    (wArena ar1)[e.2.2.val]? = some (.Csr (UScalar.cast .U8 r)) →
    R'.mem.read64 (ρ e.1.val) = csrW (UScalar.cast .U8 r : U8).val

/-- **What a collection point did** (`GcSite` v4), at the checker's base `(ar1, st1)` (after
`apply_gc`'s loop 0) and its collected state `st'`. -/
structure GcSite (Zn Zn' : Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    {pin : Nat → Option (BitVec 64)}
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (roots saved : Slice opt_verify.seg.Loc)
    (ar1 : Arena) (st1 st' : Coh.MState) (csrW : Nat → BitVec 64) (en : Bool)
    (P P' : WEnv → Prop) : Prop where
  /-- The roots move by one word-level function `g`, keeping their values (in a new view), those of
  objects built in the epoch that closes too: what a root represents is read in the machine's view `hv`;
  immediates are fixed; the term words the collected state names lie in the new heap zone.
  `g` is claimed only for a root word that is an immediate or represents a value (`RelocFn`):
  an untagged raw heap pointer root moves by its own rule (`gc.rs:2203-2210`). For the walk's
  value map `vn` and predicate `P`: `relocW` reads the lanes, which `Coh` leaves free
  (`ValNodeFree.zone_fixes`). -/
  move : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → BeamcProofs.CertCheck.Walk.Pinned pin ar1.nodes.val.length ρ → E.valNode = vn → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    E.view.Le hv →
    ∃ (g : BitVec 64 → BitVec 64) (view' : BeamcProofs.Sim.HeapView),
      view' = hv' ∧
      -- the walk's predicate after the event, at the new view, epoch, entry words and live set
      P' { E with view := view', epoch := st'.epoch.val, csr := fun k => some (csrW k),
                  live := GcLiveAt en R roots ar1 E ρ } ∧
      (en = false → (∀ w, g w = w) ∧
        ∀ w v, BeamcProofs.Sim.FullRepr E.view w v → BeamcProofs.Sim.FullRepr view' w v) ∧
      (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
      (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
        ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, BeamcProofs.Sim.FullRepr E.view (R.reg r.val) v) →
          R'.reg r.val = g (R.reg r.val)) ∧
        ∀ v, BeamcProofs.Sim.FullRepr hv (R.reg r.val) v →
          BeamcProofs.Sim.FullRepr view' (R'.reg r.val) v) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ((R.mem.read64 (evalC (wArena ar1) E ρ R ad.val) &&& 3#64 = 3#64 ∨
            ∃ v, BeamcProofs.Sim.FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v) →
          R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) =
            g (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val))) ∧
        ∀ v, BeamcProofs.Sim.FullRepr hv (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v →
          BeamcProofs.Sim.FullRepr view' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v) ∧
      (∀ w v, w &&& 3#64 = 3#64 → BeamcProofs.Sim.FullRepr E.view w v →
        BeamcProofs.Sim.FullRepr view' w v) ∧
      (∀ b k w, 0 < w.val → TermWord b k w st' → StateNode st1 b.val →
        ((wArena ar1)[b.val]?.any isValueNode) = true →
        (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val) ∧
      (∀ b k w, 0 < w.val → certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
        b ∈ st1.ctx_slots.val → b.val < ar1.nodes.val.length →
        (relocW (wArena ar1) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.cursor (relocW (wArena ar1) E g ρ b.val + k.bv).toNat w.val)
  /-- A `saved` register (`kept`, and the callee-saved registers) that is no root and holds a
  GC-stable word keeps it. -/
  keptReg : SavedKeep R R' roots saved ar1 st1
  /-- The entry CSR words after the event. -/
  csr : CsrSite Zn R R' csrW en saved ar1 st1 st' P
  /-- At a non-collecting stack-growth boundary (`en = false`), `ctx` x-register slots keep their words. -/
  ctxXKeep : en = false → ∀ a, certcheck_mach.is_ctx_x_slot ar1 a = ok true →
    ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E →
      R'.mem.read64 (ρ a.val) = R.mem.read64 (ρ a.val)
  /-- The stack and `ctx` zones are the old ones. -/
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx

/-- **A relocation-invariant tag test** (`certcheck_mach.rs` `relocation_invariant_tag_test`:
`SetCC(c, And(w, Imm mask), Imm k)` asserting equality, `mask` and `k` with both low tag bits set,
`w` a word of values only), stated by what it gives: its subgraph reads no leaf, and wherever it
holds, every value node it reaches holds an immediate-tagged word (which no collection moves). -/
def ImmLit (A : WArena) (ep : Nat) (n : Nat) (pol : Bool) : Prop :=
  (∀ y, Reaches A n y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧ epOK ep w = true ∧
    isCsr w = false) ∧
  ∀ (E : WEnv) (ρ : Nat → BitVec 64), PathVal A E ρ → ρ n = BeamcProofs.Sim.boolWord pol →
    ∀ y, Reaches A n y → (A[y]?.any isValueNode) = true → ρ y &&& 3#64 = 3#64

/-- **The literals that survive an epoch boundary** (`filter_lits`, NODE-ID 4): each GC-stable or
a relocation-invariant tag test. -/
def LitsKept (A : WArena) (ep : Nat) (ub : Nat → Bool) (lits : certcheck_word.Lits) : Prop :=
  ∀ p ∈ lits.v.val, Stable A ep ub p.1.val ∨ ImmLit A ep p.1.val p.2

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

theorem unb_value {ub : Nat → Bool} {w : WNode} (h : unbVal ub w = true) : isValueNode w = true := by
  cases w <;> simp_all [unbVal, isValueNode]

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


/-- **`GcMachPin` from the machine's collection.** At a `GcSite` whose checker states are the
collection's (`GcOut`), with 8-byte root slots (`Slots8`), GC-stable CSR homes (`HomesStable`),
root slot addresses that are machine trees, not the flags leaf (T6: `sp_node`), the literals
`filter_lits` keeps (`LitsKept`), the machine half of the walk's `Gc` step holds, given these
named premises:

* `termRoots`: a root register's or carried root slot's value node is of the `Term` lane
  (#1754 `is_term_value`; TERMS-OK);
* `unbLane` (UNBOXED-LANE): a value node `MState.unboxed` marks is not of the `Term` lane;
* `addrNoVal` (SLOT-ADDR-NOVAL): a carried address reaches no value node (root slots and CSR
  homes are `SpEntry`-relative);
A register or carried CSR home slot holding `Csr(k)` holds the new entry word `csrW k`
(`GcSite.csr`), which is `E0`'s: `E0` differs from `E` in the entry words as well as in the view and
the epoch, and no GC-stable node or kept literal reads one (`CsrAgree`).
Named premise `memOpen` (MEMAT-PROPHECY at the new epoch's opening, LV `memAtOf_open`): the path's
prophecy `ma` (the walk's `E.memAt = ma`) of the new epoch is the machine's memory and view after the
collection. `E0` keeps `E.memAt` (the prophecy), so a load of a later epoch another path left in the
shared arena keeps its word. -/
theorem gcMach_of_site {Zn Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits}
    {pin : Nat → Option (BitVec 64)}
    {ar : Arena} {st : Coh.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32}
    {en : Bool} {ar1 ar2 arF : Arena} {st1 st2 stF : Coh.MState}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (s8 : Slots8 roots) (homes : HomesStable ar1 st1)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (lk : LitsKept (wArena ar1) st2.epoch.val (ApplyGc.ubS st1) lits)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {P P' : WEnv → Prop}
    {csrW : Nat → BitVec 64}
    (termRoots : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn →
      (∀ e ∈ st2.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        ((wArena ar2)[e.2.val]?.any isValueNode) = true → ∀ t v, E.valNode e.2.val = some (t, v) →
        t = .Term) ∧
      (∀ e ∈ st2.mem.val, ((wArena ar2)[e.2.2.val]?.any isValueNode) = true →
        ∀ t v, E.valNode e.2.2.val = some (t, v) → t = .Term))
    (unbLane : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn → ∀ i w, (wArena ar1)[i]? = some w →
      unbVal (ApplyGc.ubS st1) w = true → ¬ TermNode (wArena ar1) E i)
    (addrNoVal : ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena ar1) e.1.val y →
      (wArena ar1)[y]? = some w → isValueNode w = false)
    {ma : BeamcProofs.SsaSym.W.Openings} {hv hv' : BeamcProofs.Sim.HeapView} (memOpen : ma.Opens st2.epoch.val R'.mem hv')
    (site : GcSite Zn Zn' R R' hv hv' (pin := pin) vn roots saved ar1 st1 st2 csrW en P P')
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (movedZone : ∀ b k w, 0 < w.val → TermWord b k w st2 →
      (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st2.moved.val ∧
        ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w', tag, sz) ∈ known.val) →
      ∀ reg ∈ st2.regs.val, reg.2 = b →
        (R'.reg reg.1.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (R'.reg reg.1.val + k.bv).toNat w.val)
    (movedSlotZone : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn →
      ∀ b k w, 0 < w.val → TermWord b k w st2 →
        (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st2.moved.val ∧
          ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w', tag, sz) ∈ known.val) →
        ∀ u, ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val (ApplyGc.ubS st1) roots u →
        (u.1, 8#u8, b) ∈ st2.mem.val → ar1.nodes.val.length ≤ b.val →
          (R'.mem.read64 (ρ u.1.val) + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
          Zn'.heap (R'.mem.read64 (ρ u.1.val) + k.bv).toNat w.val)
    (rootSlotStack : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn →
      ∀ e ∈ st2.mem.val, e.2.1 = 8#u8 →
        (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ roots.val ∧ Good R ar1 st1 ad e.1) →
        (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) :
    GcMachPin Zn Zn' R R' hv hv' ma pin vn lits roots saved ar1 st1 ar2 st2 P P' := by
  classical
  intro fa ba rb E ρ φ hc hP hpin evn ema opq cv lt ll vw
  obtain ⟨g, view', vle', hP', gKeep, gImm, gReg, gSlot, gImmV, gZone, gCursor⟩ := site.move E ρ φ hc hP hpin evn cv vw
  replace gReg := fun r hr => And.intro (gReg r hr).1
    fun v h => (gReg r hr).2 v (BeamcProofs.Sim.FullRepr.mono vw h)
  replace gSlot := fun ad w hm => And.intro (gSlot ad w hm).1
    fun v h => (gSlot ad w hm).2 v (BeamcProofs.Sim.FullRepr.mono vw h)
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, ⟨⟨ar3, hl2, fg32, hcb⟩, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, hG, hT, hZ,
    hC, her, hep, -⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  obtain ⟨wf2, fu2, no2, sm2, -⟩ := fa
  have pre : ar1.nodes.val <+: ar2.nodes.val := g12.1
  have preW := wArena_prefix pre
  have nf := g12.2.2 no2
  have no1 := no_back g12.2.1 no2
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
  have nt := unbLane E ρ φ hc hP evn
  have notTermS : ∀ x, Stable (wArena ar1) st1.epoch.val (ApplyGc.ubS st1) x →
      ¬ TermNode (wArena ar1) E x := by
    intro x hs ht
    obtain ⟨w, hw, hnv, -⟩ := hs x .refl
    rcases hnv with hnv | hu
    · obtain ⟨hv, -⟩ := ht; rw [hw] at hv; simp [hnv] at hv
    · exact nt x w hw hu ht
  -- the new words
  let fW : Nat → BitVec 64 := fun i =>
    if h : ∃ e ∈ v.val, e.2.val = i then R'.reg (Classical.choose h).1.val
    else if h2 : ∃ e ∈ carry.val, e.2.2.val = i then R'.mem.read64 (ρ (Classical.choose h2).1.val)
    else 0
  let fv : Nat → BitVec 64 := fun i =>
    if i < ar1.nodes.val.length then relocW (wArena ar1) E g ρ i else fW i
  let live' : Nat → Prop := GcLiveAt en R roots ar1 E ρ
  let E0 : WEnv :=
    { E with view := view', epoch := ep.val, csr := fun k => some (csrW k) }
  have fv_old : ∀ {i : Nat}, i < ar1.nodes.val.length → fv i = relocW (wArena ar1) E g ρ i :=
    fun hi => if_pos hi
  have ag : EnvAgree (wArena ar1) ep.val E E0 := by
    refine ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  have hle : st1.epoch.val ≤ ep.val := by omega
  have hfv : ∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i := by
    intro i w hw hnv
    rw [fv_old (lt1 hw), relocW, if_neg]
    rintro ⟨hv, -⟩
    rw [hw] at hv
    simp [hnv] at hv
  have hub : UnbKeep (wArena ar1) (ApplyGc.ubS st1) fv ρ := by
    intro i w hw hu
    rw [fv_old (lt1 hw), relocW, if_neg (nt i w hw hu)]
  -- a register of the collected state: its entry in the base
  have regBase : ∀ e ∈ v.val, ∃ e0 ∈ st1.regs.val, e.1 = e0.1 ∧
      ((e.2 = e0.2 ∧ Keep ar2 st1.epoch.val st1 en roots saved e) ∨
        (ar1.nodes.val.length ≤ e.2.val ∧ ∃ k, ar2.nodes.val[e.2.val]? = some (.Fresh k))) := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · exact ⟨e0, he0, h1, .inl ⟨h2, hk⟩⟩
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
  -- a `Term` value node's new word represents its value when its old word was a root's (or at `!en`)
  have moveTerm : ∀ i, TermNode (wArena ar1) E i →
      (en = true → HeldW R (wArena ar1) E ρ roots (ρ i)) →
      ∀ val, BeamcProofs.Sim.FullRepr E.view (ρ i) val →
        BeamcProofs.Sim.FullRepr view' (g (ρ i)) val := by
    intro i _ hh val hr
    cases he : en
    · obtain ⟨gid, grepr⟩ := gKeep he
      rw [gid]; exact grepr _ _ hr
    · rcases hh he with ⟨r, hr0, hw⟩ | ⟨ad, wd, hm, hw⟩ | himm
      · obtain ⟨e1, e2⟩ := gReg r hr0
        rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
      · obtain ⟨e1, e2⟩ := gSlot ad wd hm
        rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
      · rw [gImm _ himm]; exact gImmV _ _ himm hr
  -- a root register's value node is a live `Term` node
  have rootTerm : ∀ e ∈ v.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
      (∃ w, (wArena ar2)[e.2.val]? = some w ∧ isValueNode w = true) →
      e.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.val := by
    intro e he hr ⟨w, hw, hv⟩
    obtain ⟨e0, he0, h1, ⟨h2, -⟩ | ⟨hl, k, hk⟩⟩ := regBase e he
    · have hb : e.2.val < ar1.nodes.val.length := by rw [h2]; exact below e0 he0
      have hw1 : (wArena ar1)[e.2.val]? = some w := by rw [← old hb]; exact hw
      have hsn : StateNode st1 e.2.val := .inl ⟨e0, he0, by rw [h2]⟩
      have hv1 : ((wArena ar1)[e.2.val]?.any isValueNode) = true := by rw [hw1]; simpa using hv
      obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ (liveOf _ hsn hv1) hv1
      have ht := (termRoots E ρ φ hc hP evn).1 e he hr (by rw [hw]; simpa using hv) t val hvn
      subst ht
      exact ⟨hb, hv1, val, hvn⟩
    · obtain ⟨f, hf⟩ := newFresh hl hw
      subst hf; simp [isValueNode] at hv
  have no3 : ar3.overflow = false := no_back fg32.2.1 no2
  have freshU : ∀ e1 ∈ v.val, ∀ e2 ∈ v.val, ar1.nodes.val.length ≤ e1.2.val → e1.2 = e2.2 →
      e1.1 = e2.1 := ApplyGc.loop2_fresh below hl2 no3
  -- the carried words
  have carryOld : ∀ e ∈ carry.val, StateNode st1 e.2.2.val ∨
      (∃ k, (wArena ar1)[e.2.2.val]? = some (.Csr k)) ∨
      (∃ f, (wArena ar2)[e.2.2.val]? = some (.Fresh f)) := by
    intro e he
    rcases hcar e he with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, hwr, -⟩ | ⟨-, -, -, -, hfr⟩
    · obtain ⟨e', he', heq, -⟩ := hwr no1
      exact .inl (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
    · exact .inr (.inl ⟨_, hn no1⟩)
    · obtain ⟨e', he', heq⟩ := hwr no1
      exact .inl (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
    · obtain ⟨-, -, f, hf⟩ := hfr no2
      exact .inr (.inr ⟨f, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hf]; rfl⟩)
  have addrStable : ∀ e ∈ carry.val, Stable (wArena ar1) st1.epoch.val (ApplyGc.ubS st1) e.1.val := by
    intro e he
    rcases hcar e he with ⟨ha, -⟩ | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | ⟨-, -, -, -, ha, -⟩ | ⟨-, ha, -⟩
    · exact ha.1
    · obtain ⟨r', hm⟩ := ApplyGc.csr_home_slot_mem hr hne
      exact homes r' e.1 hm
    · exact ha
    · exact ha.1
  have carryLive : ∀ e ∈ carry.val, ((wArena ar1)[e.2.2.val]?.any isValueNode) = true →
      StateNode st1 e.2.2.val := by
    intro e he hv
    rcases carryOld e he with h | ⟨k, hk⟩ | ⟨f, hf⟩
    · exact h
    · rw [hk] at hv; simp [isValueNode] at hv
    · exfalso
      rcases hcar e he with ⟨-, -, -, -, -, -, w, hw, -, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, -, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
      · have hb := lt1 hw; rw [old hb, hw] at hf; cases hf; rw [hw] at hv; simp [isValueNode] at hv
      · rw [hn no1] at hv; simp [isValueNode] at hv
      · rcases hvs no1 with ⟨hv1, -⟩ | ⟨hs, -⟩
        · obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena ar1)[e.2.2.val]?.isSome by
            rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv1; simp at hv1)
          have hb := lt1 hw'; rw [old hb, hw'] at hf; cases hf; rw [hw'] at hv1; simp [isValueNode] at hv1
        · obtain ⟨w', hw', -⟩ := hs _ .refl
          have hb := lt1 hw'; rw [old hb, hw'] at hf; cases hf; rw [hw'] at hv; simp [isValueNode] at hv
      · obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena ar1)[e.2.2.val]?.isSome by
          rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv; simp at hv)
        have hlt := lt1 hw'
        have := (hfr no2).1; omega
  -- a carried root slot: its value node, its address, its word
  have carryRoot : ∀ e ∈ carry.val,
      ApplyGcMem.RootCarry R ar1 st1 st1.epoch.val (ApplyGc.ubS st1) roots e →
      ((wArena ar1)[e.2.2.val]?.any isValueNode) = true →
      e.2.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.2.val ∧
      ∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ roots.val ∧ ρ e.1.val = evalC (wArena ar1) E ρ R ad.val ∧
        R.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he hrc hv
    obtain ⟨-, hm8, -, ad, hm, ⟨-, hgood⟩, w, hw, -⟩ := hrc
    have hb : e.2.2.val < ar1.nodes.val.length := lt1 hw
    have hl := liveOf _ (carryLive e he hv) hv
    obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ hl hv
    have ht := (termRoots E ρ φ hc hP evn).2 e he (by rw [old hb]; exact hv) t val hvn
    subst ht
    have hg := hgood (slotTree ad _ hm).1 E ρ φ hc
    unfold GoodV at hg
    rw [(slotTree ad _ hm).2] at hg
    exact ⟨hb, ⟨hv, val, hvn⟩, ad, hm, hg, hm8 (carry8 s8 (hcar e he)) E ρ φ hc⟩
  -- a register's node in the collected state: a root's `Term` value node, a GC-stable old node,
  -- an entry word, or a new `Fresh`
  have regNode : ∀ e ∈ v.val, (e.2.val < ar1.nodes.val.length ∧ TermNode (wArena ar1) E e.2.val ∧
        StateNode st1 e.2.val ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
        R.reg e.1.val = ρ e.2.val) ∨
      (e.2.val < ar1.nodes.val.length ∧ Stable (wArena ar1) st1.epoch.val (ApplyGc.ubS st1) e.2.val ∧
        R.reg e.1.val = ρ e.2.val ∧ R'.reg e.1.val = R.reg e.1.val ∧ StateNode st1 e.2.val) ∨
      (e.2.val < ar1.nodes.val.length ∧ ∃ k, (wArena ar1)[e.2.val]? = some (.Csr k)) ∨
      (ar1.nodes.val.length ≤ e.2.val ∧ ∃ k, (wArena ar2)[e.2.val]? = some (.Fresh k)) := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | ⟨hl, k, hk⟩⟩ := regBase e he
    · have hb : e.2.val < ar1.nodes.val.length := by rw [h2]; exact below e0 he0
      have hR : R.reg e.1.val = ρ e.2.val := by rw [h1, holds e0 he0, h2]
      have hsn : StateNode st1 e.2.val := .inl ⟨e0, he0, by rw [h2]⟩
      rcases hk with ⟨k, hk, -, -⟩ | ⟨hr, w, hw, hv, -⟩ | ⟨hr, c, hcc, himm⟩ | ⟨hkr, hnr, hs⟩
      · exact .inr (.inr (.inl ⟨hb, k, by rw [← old hb]; exact hk⟩))
      · obtain ⟨-, ht⟩ := rootTerm e he hr ⟨w, hw, hv⟩
        exact .inl ⟨hb, ht, hsn, hr, hR⟩
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm c) := by rw [← old hb]; exact hcc
        refine .inr (.inl ⟨hb, stable_leaf hcc1 rfl rfl rfl, hR, ?_, hsn⟩)
        have h3 : R.reg e.1.val &&& 3#64 = 3#64 := by
          rw [hR, hc.pv.imm _ c hcc1]; exact imm_tag himm
        rw [(gReg e.1 hr).1 (.inl h3), hR, hc.pv.imm _ c hcc1]
        exact gImm _ (imm_tag himm)
      · have hs1 := Stable.down (wArena_prefix pre) wf2 (len1 ▸ hb) hs
        exact .inr (.inl ⟨hb, hs1, hR,
          site.keptReg e ((Prod.ext h1 h2 : e = e0) ▸ he0) hkr hnr hs1, hsn⟩)
    · exact .inr (.inr (.inr ⟨hl, k, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl⟩))
  -- the re-evaluated word of an old node that is GC-stable or a value node
  have cvOld : ∀ x, x < ar1.nodes.val.length →
      (Stable (wArena ar1) st1.epoch.val (ApplyGc.ubS st1) x ∨ ((wArena ar1)[x]?.any isValueNode) = true) →
      collectVal (wArena ar2) E0 ρ φ fv x = relocW (wArena ar1) E g ρ x := by
    intro x hx hsv
    rcases hsv with hs | hv
    · have e1 : collectVal (wArena ar2) E0 ρ φ fv x = ρ x :=
        stable_eval (wArena_prefix pre) wf2 hc.pv hc.fv ag hfv (fun _ => rfl) hub x (hs.ep_mono hle)
      rw [e1, relocW, if_neg (notTermS x hs)]
    · obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[x]? = some w := by
        cases h : (wArena ar1)[x]? with
        | none => rw [h] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      have hv' : isValueNode w = true := by rw [hw] at hv; simpa using hv
      show ρx (wArena ar2) 0 E0 ρ φ fv φ x = _
      rw [ρx_new wf2 (Nat.zero_le x), old hx, hw, BeamcProofs.CertCheck.Extend.nodeVal_of_value hv', fv_old hx]
  -- the value nodes the collected state holds are live
  have regLive : ∀ e ∈ v.val, ((wArena ar2)[e.2.val]?.any isValueNode) = true → live' e.2.val := by
    intro e he hv
    rcases regNode e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, -, -, hsn⟩ | ⟨hb, k, hk⟩ | ⟨hl, k, hk⟩
    · rw [old hb] at hv
      exact ⟨hb, liveOf _ hsn hv, fun _ _ => .inl ⟨e.1, hr, hR⟩⟩
    · rw [old hb] at hv
      exact ⟨hb, liveOf _ hsn hv, fun _ ht => absurd ht (notTermS _ hs)⟩
    · rw [old hb, hk] at hv; simp [isValueNode] at hv
    · rw [hk] at hv; simp [isValueNode] at hv
  have carryWordLive : ∀ e ∈ carry.val, ((wArena ar2)[e.2.2.val]?.any isValueNode) = true →
      live' e.2.2.val := by
    intro e he hv
    rcases hcar e he with hrc | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -, -, hwr, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
    · have hb : e.2.2.val < ar1.nodes.val.length := by
        obtain ⟨-, -, -, -, -, -, w, hw, -⟩ := hrc; exact lt1 hw
      rw [old hb] at hv
      obtain ⟨-, -, ad, hm, hev, hrd⟩ := carryRoot e he hrc hv
      refine ⟨hb, liveOf _ (carryLive e he hv) hv, fun _ _ => .inr (.inl ⟨ad, e.2.1, hm, ?_⟩)⟩
      rw [← hev, hrd]
    · have hb := lt1 (hn no1)
      rw [old hb, hn no1] at hv; simp [isValueNode] at hv
    · rcases hvs no1 with ⟨hv1, -⟩ | ⟨hs, -⟩
      · obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[e.2.2.val]? = some w := by
          cases hq : (wArena ar1)[e.2.2.val]? with
          | none => rw [hq] at hv1; cases hv1
          | some w => exact ⟨w, rfl⟩
        have hb := lt1 hw
        exact ⟨hb, liveOf _ (carryLive e he hv1) hv1, fun ht => by cases hen.symm.trans ht⟩
      · obtain ⟨w, hw, -⟩ := hs _ .refl
        have hb := lt1 hw
        rw [old hb] at hv
        exact ⟨hb, liveOf _ (carryLive e he hv) hv, fun ht => by cases hen.symm.trans ht⟩
    · obtain ⟨-, -, f, hf⟩ := hfr no2
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hf] at hv
      change isValueNode (.Fresh f) = true at hv
      cases hv
  have heldLive : ∀ x : U32, Held ar2 st1.epoch.val (ApplyGc.ubS st1) v.val carry.val x →
      StateNode st1 x.val → ((wArena ar2)[x.val]?.any isValueNode) = true → live' x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs) hsn hv
    · exact regLive e he hv
    · exact carryWordLive e he hv
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      by_cases hb : x.val < ar1.nodes.val.length
      · have hs1 := Stable.down (wArena_prefix pre) wf2 (len1 ▸ hb) hs
        rw [old hb] at hv
        exact ⟨hb, liveOf _ hsn hv, fun _ ht => absurd ht (notTermS _ hs1)⟩
      · obtain ⟨k, rfl⟩ := newFresh (by omega) hw
        rw [hw] at hv; simp [isValueNode] at hv
  -- the unboxed value nodes an old state node reaches are live
  have unbOld : ∀ x, StateNode st1 x → BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1)
      (ApplyGc.ubS st1) live' x := by
    intro x hx y w hy hw hu
    have hv1 := unb_value hu
    have hyl := lt1 hw
    refine ⟨hyl, cv x (.inl hx) ar2 ⟨pre, g12.2.1⟩ no2 sm2 wf2 y (Reaches.of_prefix preW hy)
      (by rw [old hyl, hw]; simpa using hv1), fun _ ht => absurd ht (nt y w hw hu)⟩
  have notCsrS : ∀ x k, (wArena ar1)[x]? = some (.Csr k) →
      ¬ Stable (wArena ar1) st1.epoch.val (ApplyGc.ubS st1) x := by
    intro x k hk hs
    obtain ⟨w, hw, -, -, -, hc'⟩ := hs x .refl
    rw [hk] at hw; cases hw; simp [isCsr] at hc'
  refine ⟨E0, fv, live', hP', ag, rfl, rfl, rfl, opq, vle' ▸ BeamcProofs.Sim.HeapView.Le.refl _, hfv, hub, ?_, site.keptReg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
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
      exact moveTerm i ht (fun hen => hheld hen ht) _ hrep
    · rw [if_neg ht]
      cases t with
      | Term => exact absurd ⟨hv1, val, hvn⟩ ht
      | RawHeapPtr => exact hrep.elim
      | I64 => exact hrep
      | F64 => exact hrep
      | Bool => exact hrep
  · -- a root register holding an immediate keeps it
    intro e he hr ⟨c, hc1, hci⟩
    rcases regNode e he with ⟨-, ⟨hv, -⟩, -⟩ | ⟨-, -, -, hk, -⟩ | ⟨-, k, hk⟩ | ⟨hl, -⟩
    · rw [hc1] at hv; simp [isValueNode] at hv
    · exact hk
    · rw [hc1] at hk; cases hk
    · exact absurd (lt1 hc1) (by omega)
  · -- a register holding a value node or a `Fresh` holds its new word
    intro e he ⟨w, hw, hk⟩
    rcases regNode e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, hR, hk', -⟩ | ⟨hb, k, hkc⟩ | ⟨hl, k, hk2⟩
    · obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ hsn ht.1)
      rw [fv_old hb, relocW, if_pos ht, (gReg e.1 hr).1 (.inr ⟨val, by rw [hR]; exact hval⟩), hR]
    · rw [hk', hR, fv_old hb, relocW, if_neg (notTermS _ hs)]
    · rw [old hb, hkc] at hw
      cases hw
      rcases hk with hv | ⟨kf, hkf⟩
      · simp [isValueNode] at hv
      · cases hkf
    · have hex : ∃ e' ∈ v.val, e'.2.val = e.2.val := ⟨e, he, rfl⟩
      show R'.reg e.1.val = (if e.2.val < ar1.nodes.val.length then _ else fW e.2.val)
      rw [if_neg (by omega)]
      show R'.reg e.1.val = (if h : ∃ e' ∈ v.val, e'.2.val = e.2.val then _
        else if h2 : ∃ e' ∈ carry.val, e'.2.2.val = e.2.val then _ else 0)
      rw [dif_pos hex]
      obtain ⟨hm, heq⟩ := Classical.choose_spec hex
      rw [freshU e he _ hm hl (UScalar.eq_of_val_eq heq.symm)]
  · -- a register holding an entry word is its home: it holds the new entry word
    intro e he k hk
    obtain ⟨e0, he0, h1, ⟨h2, hkp⟩ | ⟨-, kf, hkf⟩⟩ := regBase e he
    · have hb : e.2.val < ar1.nodes.val.length := by rw [h2]; exact below e0 he0
      have hk1 : (wArena ar1)[e.2.val]? = some (.Csr k) := by rw [← old hb]; exact hk
      rcases hkp with ⟨k', hk', hid, hnone, hs⟩ | ⟨-, w, hw, hv, -⟩ | ⟨-, c, hc', -⟩ | ⟨-, -, hs⟩
      · rw [hk] at hk'; cases hk'
        exact site.csr.reg e ((Prod.ext h1 h2 : e = e0) ▸ he0) k hk1 hid hnone hs
      · rw [hk] at hw; cases hw; simp [isValueNode] at hv
      · rw [hk] at hc'; cases hc'
      · exfalso
        obtain ⟨w, hw, -, -, -, hc'⟩ := hs _ .refl
        rw [hk] at hw; cases hw; simp [isCsr] at hc'
    · exfalso
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hkf] at hk
      cases hk
  · -- the value nodes the collected state names are live
    intro x hx w hw hv
    have hv2 : ((wArena ar2)[x]?.any isValueNode) = true := by rw [hw]; simpa using hv
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · exact regLive e he hv2
    · obtain ⟨w', hw', -⟩ := addrStable e he _ .refl
      have := addrNoVal e he _ w' .refl hw'
      rw [old (lt1 hw'), hw'] at hv2; simp [this] at hv2
    · exact carryWordLive e he hv2
    · rcases hG e he with ⟨heG, hh⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact heldLive _ hh (.inr (.inr (.inl ⟨e, heG, rfl⟩))) hv2
      · rcases moved_held_of_upTo recd hMv1 hep' hm with ⟨reg, hreg', hre⟩ | ⟨c, hc, hce⟩
        · rw [← hre] at hv2 ⊢
          exact regLive reg hreg' hv2
        · rw [← hce] at hv2 ⊢
          exact carryWordLive c hc hv2
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regLive e he' hv2
    · rcases hT t ht with ⟨-, -, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
      · exact regLive e he hv2
      · exact carryWordLive e he hv2
      · rcases moved_held_of_upTo recd hMv1 hep' hm with ⟨reg, hreg', rfl⟩ | ⟨c, hc, rfl⟩
        · exact regLive reg hreg' hv2
        · exact carryWordLive c hc hv2
  · -- the unboxed value nodes a GC-stable node of the collected state reaches are live
    intro x hx hs
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases regNode e he with ⟨-, -, hsn, -⟩ | ⟨-, -, -, -, hsn⟩ | ⟨-, k, hk⟩ | ⟨hl, k, hk⟩
      · exact unbOld _ hsn
      · exact unbOld _ hsn
      · exact absurd hs (notCsrS _ k hk)
      · obtain ⟨w, hw, -⟩ := hs _ .refl
        exact absurd (lt1 hw) (by omega)
    · intro y w hy hw hu
      have := addrNoVal e he y w hy hw
      rw [unb_value hu] at this; cases this
    · rcases hcar e he with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, hwr, -⟩ | ⟨-, -, -, -, hfr⟩
      · obtain ⟨e', he', heq, -⟩ := hwr no1
        exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
      · exact absurd hs (notCsrS _ _ (hn no1))
      · obtain ⟨e', he', heq⟩ := hwr no1
        exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
      · obtain ⟨w, hw, -⟩ := hs _ .refl
        have hlt := lt1 hw
        have := (hfr no2).1; omega
    · rcases hG e he with ⟨heG, -⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact unbOld _ (.inr (.inr (.inl ⟨e, heG, rfl⟩)))
      · rcases moved_held_of_upTo recd hMv1 hep' hm with ⟨reg, hreg', hre⟩ | ⟨c, hc, hce⟩
        · rw [← hre]
          rcases regNode reg hreg' with ⟨-, -, hsn, -⟩ | ⟨-, -, -, -, hsn⟩ | ⟨-, k, hk⟩ | ⟨hl, k, hk⟩
          · exact unbOld _ hsn
          · exact unbOld _ hsn
          · exact absurd hs (notCsrS _ k (by rw [hre] at hk; exact hk))
          · obtain ⟨w, hw, -⟩ := hs _ .refl
            have := congrArg UScalar.val hre
            exact absurd (lt1 hw) (by omega)
        · rw [← hce]
          rcases hcar c hc with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, hwr, -⟩ | ⟨-, -, -, -, hfr⟩
          · obtain ⟨e', he', heq, -⟩ := hwr no1
            exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
          · exact absurd hs (notCsrS _ _ (by rw [hce] at hn; exact hn no1))
          · obtain ⟨e', he', heq⟩ := hwr no1
            exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
          · obtain ⟨w, hw, -⟩ := hs _ .refl
            have hlt := lt1 hw
            rw [← hce] at hlt
            have hge' := (hfr no2).1
            omega
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      rcases regNode e he' with ⟨-, -, hsn, -⟩ | ⟨-, -, -, -, hsn⟩ | ⟨-, k, hk⟩ | ⟨hl, k, hk⟩
      · exact unbOld _ hsn
      · exact unbOld _ hsn
      · exact absurd hs (notCsrS _ k hk)
      · obtain ⟨w, hw, -⟩ := hs _ .refl
        exact absurd (lt1 hw) (by omega)
    · rcases hT t ht with ⟨htT, -⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
      · exact unbOld _ (.inr (.inr (.inr (.inr ⟨t, htT, rfl⟩))))
      · rcases moved_held_of_upTo recd hMv1 hep' hm with ⟨reg, hreg', rfl⟩ | ⟨c, hc, rfl⟩
        · rcases regNode reg hreg' with ⟨-, -, hsn, -⟩ | ⟨-, -, -, -, hsn⟩ | ⟨-, k, hk⟩ | ⟨hl, k, hk⟩
          · exact unbOld _ hsn
          · exact unbOld _ hsn
          · exact absurd hs (notCsrS _ k hk)
          · obtain ⟨w, hw, -⟩ := hs _ .refl
            exact absurd (lt1 hw) (by omega)
        · rcases hcar c hc with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, hwr, -⟩ | ⟨-, -, -, -, hfr⟩
          · obtain ⟨e', he', heq, -⟩ := hwr no1
            exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
          · exact absurd hs (notCsrS _ _ (hn no1))
          · obtain ⟨e', he', heq⟩ := hwr no1
            exact unbOld _ (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
          · obtain ⟨w, hw, -⟩ := hs _ .refl
            have hlt := lt1 hw
            have hge' := (hfr no2).1
            omega
  · show E.memAt.Opens _ _ view'
    rw [ema, vle']; exact memOpen
  · -- the carried words hold their values' new words
    intro e he
    have hs := addrStable e he
    obtain ⟨w', hw', -⟩ := hs _ .refl
    rw [cvOld _ (lt1 hw') (.inl hs), relocW, if_neg (notTermS _ hs)]
    rcases hcar e he with hrc | ⟨-, -, ⟨r, hr, hne, hn⟩, -⟩ | ⟨hen, -, hrd, -, -, -, hslot, hvs⟩ | ⟨-, -, -, -, hfr⟩
    · have hrc' := hrc
      obtain ⟨-, -, -, -, -, -, w, hw, hv, -⟩ := hrc'
      have hv1 : ((wArena ar1)[e.2.2.val]?.any isValueNode) = true := by rw [hw]; simpa using hv
      obtain ⟨hb, ht, ad, hm, hev, hrd⟩ := carryRoot e he hrc hv1
      obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ (carryLive e he hv1) ht.1)
      rw [cvOld _ hb (.inr hv1), relocW, ite_eq_left ht]
      rw [hev, (gSlot ad e.2.1 hm).1 (.inr ⟨val, by rw [← hev, hrd]; exact hval⟩), ← hev, hrd]
    · have hcn := hn no1
      have hb := lt1 hcn
      show _ = ρx (wArena ar2) 0 E0 ρ φ fv φ e.2.2.val
      rw [ρx_new wf2 (Nat.zero_le _), old hb, hcn]
      exact site.csr.home E ρ φ hc hP e he r hr hne hcn
    · obtain ⟨gid, -⟩ := gKeep hen
      rw [site.ctxXKeep hen e.1 hslot E ρ φ hc hP, hrd E ρ φ hc]
      rcases hvs no1 with ⟨hv1, -⟩ | ⟨hst, -⟩
      · obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[e.2.2.val]? = some w := by
          cases hq : (wArena ar1)[e.2.2.val]? with
          | none => rw [hq] at hv1; cases hv1
          | some w => exact ⟨w, rfl⟩
        rw [cvOld _ (lt1 hw) (.inr hv1), relocW]
        split <;> [exact (gid _).symm; rfl]
      · obtain ⟨w, hw, -⟩ := hst _ .refl
        rw [cvOld _ (lt1 hw) (.inl hst), relocW, ite_eq_right (notTermS _ hst)]
    · obtain ⟨hl1, -, f, hf⟩ := hfr no2
      obtain ⟨hge3, huniqC⟩ := hcb rfl no2
      have h3e := hge3 e he hl1
      show R'.mem.read64 (ρ e.1.val) = ρx (wArena ar2) 0 E0 ρ φ fv φ e.2.2.val
      rw [ρx_new wf2 (Nat.zero_le _), BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hf]
      show R'.mem.read64 (ρ e.1.val) = fv e.2.2.val
      dsimp only [fv, fW]
      have hnv : ¬ ∃ e' ∈ v.val, e'.2.val = e.2.2.val := by
        rintro ⟨e', he', heq⟩
        obtain ⟨e0, he0, -, ⟨h2, -⟩ | hfr'⟩ := regOK_of_mem hlen hreg he'
        · have := below e0 he0; rw [← h2, heq] at this; omega
        · have hno3 : ar3.overflow = false := no_back fg32.2.1 no2
          have hlt3 : e'.2.val < ar3.nodes.val.length := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
            have hj1 : j < st1.regs.val.length := by rw [← hlen]; exact hj
            obtain ⟨-, ⟨h2', -⟩ | hfr3⟩ := (ApplyGc.loop2_spec hl2).2.2 j hj1 hj
            · rw [h2']; exact Nat.lt_of_lt_of_le (below _ (List.getElem_mem hj1)) (ApplyGc.loop2_spec hl2).1.1.length_le
            · obtain ⟨-, k, hk⟩ := hfr3 hno3
              exact (List.getElem?_eq_some_iff.mp hk).1
          rw [heq] at hlt3; omega
      rw [if_neg (by omega), dif_neg hnv]
      have hex : ∃ e' ∈ carry.val, e'.2.2.val = e.2.2.val := ⟨e, he, rfl⟩
      rw [dif_pos hex]
      obtain ⟨he', heq⟩ := Classical.choose_spec hex
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (show e ∈ carry.val from he)
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he'
      have hij : i = j := huniqC i j hi hj (by rw [hi_eq]; exact hl1) (by rw [hj_eq, heq]; exact hl1)
        (UScalar.eq_of_val_eq (by rw [hi_eq, hj_eq, heq]))
      have : e = Classical.choose hex :=
        hi_eq.symm.trans ((by simp only [hij] : carry.val[i] = carry.val[j]).trans hj_eq)
      rw [← this]
  · -- the regions: the stack and `ctx` as before, no young region, the terms in the new heap zone
    refine ⟨fun k w hw hsw => ?_, fun k hk => ?_, fun b k w hw hH => ?_, fun b k w hw ht => ?_, ?_⟩
    · rw [site.stack]; exact hc.region.stack k w hw hsw
    · rw [site.ctx]; exact hc.region.ctx k hk
    · exfalso
      obtain ⟨-, hr, -⟩ := hH
      first | exact absurd hr (by decide) | (simp [gcState] at hr) | (revert hr; decide)
    · have hbT : b ∈ T.val := by
        simpa [gcState, BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      rcases hT b hbT with ⟨hbT1, ⟨u, hu⟩, -⟩ | hkm
      · have hb : b.val < ar1.nodes.val.length := rb.2.1 b hbT1
        have hvb : ((wArena ar1)[b.val]?.any isValueNode) = true := by
          rw [← old hb, hu]; rfl
        show (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
          Zn'.heap (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat w.val
        rw [cvOld _ hb (.inr hvb)]
        exact gZone b k w hw ht (.inr (.inr (.inr (.inr ⟨b, hbT1, rfl⟩)))) hvb
      · obtain ⟨ep', w', tag, sz, hep', hm, hkw⟩ := hkm
        obtain ⟨-, nw, hnw, hall⟩ := recd
        have hmnw : (ep', w', b) ∈ nw := by
          rw [hnw] at hm
          rcases List.mem_append.mp hm with hm0 | hmnw
          · have := hMv1 _ hm0; dsimp only at this; omega
          · exact hmnw
        rcases hall _ hmnw with ⟨-, hne, j, hj, hj', hstj, hvj, -⟩ | ⟨-, -, -, hge_fn, u, hunc, -, huc⟩
        · have hregj := hreg j hj hj'
          have hl : ar1.nodes.val.length ≤ b.val ∧ ∃ kf, (wArena ar2)[b.val]? = some (.Fresh kf) := by
            rcases hregj with ⟨-, ⟨heq, -⟩ | hf⟩
            · exfalso; exact hne (by rw [← hstj, ← hvj, heq])
            · obtain ⟨hl', kf, hkf⟩ := hf no2
              exact ⟨by dsimp only at hvj; rw [← hvj]; exact hl', kf, by rw [hvj] at hkf; rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hkf]; rfl⟩
          have hmem_v : v.val[j] ∈ v.val := List.getElem_mem hj'
          have hmz := movedZone b k w hw ht ⟨ep', w', tag, sz, hep', hm, hkw⟩ v.val[j] hmem_v hvj
          obtain ⟨kf, hkf⟩ := hl.2
          have hcvb : collectVal (wArena ar2) E0 ρ φ fv b.val = R'.reg v.val[j].1.val := by
            show ρx (wArena ar2) 0 E0 ρ φ fv φ b.val = _
            rw [ρx_new wf2 (Nat.zero_le _), hkf]
            dsimp only [Extend.nodeVal, fv, fW]
            have hex : ∃ e' ∈ v.val, e'.2.val = b.val := ⟨v.val[j], hmem_v, congrArg UScalar.val hvj⟩
            rw [ite_eq_right (by omega), dif_pos hex]
            obtain ⟨hcm, hceq⟩ := Classical.choose_spec hex
            rw [freshU v.val[j] hmem_v _ hcm (by dsimp only at hvj; rw [hvj]; exact hl.1) (UScalar.eq_of_val_eq (by rw [hvj, hceq]))]
          show (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat w.val
          rw [hcvb]
          exact hmz
        · have hce : (u.1, 8#u8, b) ∈ carry.val := huc
          have hge_b : ar1.nodes.val.length ≤ b.val := hge_fn no2
          have hmz := movedSlotZone E ρ φ hc hP evn b k w hw ht ⟨ep', w', tag, sz, hep', hm, hkw⟩ u hunc huc hge_b
          have hcvb : collectVal (wArena ar2) E0 ρ φ fv b.val = R'.mem.read64 (ρ u.1.val) := by
            rcases hcar (u.1, 8#u8, b) hce with hrt | hcs | hctx | ⟨-, -, -, -, hfr⟩
            · exfalso
              obtain ⟨-, -, -, -, -, -, w'', hw'', -, -⟩ := hrt
              have := (List.getElem?_eq_some_iff.mp hw'').1; simp only [wArena, List.length_map] at this; omega
            · exfalso
              obtain ⟨-, -, ⟨r, -, -, hn⟩, -⟩ := hcs
              have := (List.getElem?_eq_some_iff.mp (hn no1)).1; simp only [wArena, List.length_map] at this; omega
            · exfalso
              rcases hctx.2.2.2.2.2.2.2 no1 with ⟨hv, -⟩ | ⟨hs, -⟩
              · cases hw'' : (wArena ar1)[b.val]? with
                | none => simp [hw''] at hv
                | some w'' =>
                  have := (List.getElem?_eq_some_iff.mp hw'').1; simp only [wArena, List.length_map] at this; omega
              · obtain ⟨w'', hw'', -⟩ := hs _ .refl
                have := (List.getElem?_eq_some_iff.mp hw'').1; simp only [wArena, List.length_map] at this; omega
            · obtain ⟨hl1, -, f, hf⟩ := hfr no2
              obtain ⟨hge3, huniqC⟩ := hcb rfl no2
              have h3e := hge3 (u.1, 8#u8, b) hce hl1
              show ρx (wArena ar2) 0 E0 ρ φ fv φ b.val = _
              rw [ρx_new wf2 (Nat.zero_le _), BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hf]
              change fv b.val = R'.mem.read64 (ρ u.1.val)
              dsimp only [fv, fW]
              have hnv : ¬ ∃ e' ∈ v.val, e'.2.val = b.val := by
                rintro ⟨e', he', heq⟩
                obtain ⟨e0, he0, -, ⟨h2, -⟩ | hfr'⟩ := regOK_of_mem hlen hreg he'
                · have := below e0 he0; rw [← h2, heq] at this; omega
                · have hno3 : ar3.overflow = false := no_back fg32.2.1 no2
                  have hlt3 : e'.2.val < ar3.nodes.val.length := by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
                    have hj1 : j < st1.regs.val.length := by rw [← hlen]; exact hj
                    obtain ⟨-, ⟨h2', -⟩ | hfr3⟩ := (ApplyGc.loop2_spec hl2).2.2 j hj1 hj
                    · rw [h2']; exact Nat.lt_of_lt_of_le (below _ (List.getElem_mem hj1)) (ApplyGc.loop2_spec hl2).1.1.length_le
                    · obtain ⟨-, k', hk'⟩ := hfr3 hno3
                      exact (List.getElem?_eq_some_iff.mp hk').1
                  rw [heq] at hlt3; dsimp only at h3e; omega
              rw [ite_eq_right (by omega), dif_neg hnv]
              have hex : ∃ e' ∈ carry.val, e'.2.2.val = b.val := ⟨(u.1, 8#u8, b), hce, rfl⟩
              rw [dif_pos hex]
              obtain ⟨he', heq⟩ := Classical.choose_spec hex
              obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hce
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he'
              have hij : i = j := huniqC i j hi hj (by rw [hi_eq]; exact hl1) (by rw [hj_eq, heq]; exact hl1)
                (UScalar.eq_of_val_eq (by rw [hi_eq, hj_eq, heq]))
              have : (u.1, 8#u8, b) = Classical.choose hex :=
                hi_eq.symm.trans ((by simp only [hij] : carry.val[i] = carry.val[j]).trans hj_eq)
              rw [← this]
          show (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat w.val
          rw [hcvb]
          exact hmz
    · intro b k w hw he
      have hbC : b ∈ C.val := by
        unfold certcheck_mach.cursor_region_of at he
        split at he
        · obtain ⟨b1, hb1, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp he
          split at he
          · rename_i ht
            have hb1t : certcheck_mach.contains
                (alloc.vec.Vec.deref (gcState st1 v carry ep er T G Z Mv Pa C).ctx_slots) b = ok true := by
              simpa [ht] using hb1
            simpa [gcState, BeamcProofs.Ssa.deref_val] using
              BeamcProofs.CertCheck.Region.contains_mem hb1t
          · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      have hmem : b ∈ st1.ctx_slots.val := (hC b hbC).1
      have hb : b.val < ar1.nodes.val.length := rb.2.2 b hmem
      have hvb : ((wArena ar1)[b.val]?.any isValueNode) = true := by
        obtain ⟨⟨u, hu⟩, -⟩ := (hC b hbC).2
        rw [← old hb, hu]; rfl
      show (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.cursor (collectVal (wArena ar2) E0 ρ φ fv b.val + k.bv).toNat w.val
      rw [cvOld _ hb (.inr hvb)]
      exact gCursor b k w hw he hmem hb
  · intro e b off0 he hbo hbc
    have hs := addrStable e he
    obtain ⟨w', hw', -⟩ := hs _ .refl
    have helt : e.1.val < ar1.nodes.val.length := lt1 hw'
    have hρe : collectVal (wArena ar2) E0 ρ φ fv e.1.val = ρ e.1.val := by
      rw [cvOld _ helt (.inl hs), relocW, if_neg (notTermS _ hs)]
    have hval := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
    rcases hcar e he with ⟨-, -, hwr, -⟩ | ⟨-, -, -, hwr⟩ | ⟨-, h8, -, -, -, -, hslot, -⟩ | ⟨h8, -, hgood, -⟩
    · obtain ⟨e', he', -, hsm⟩ := hwr no1
      exact ApplyGcMem.memSpCtx_of_same hc.memSpCtx site.stack site.ctx pre wf2 he' hsm helt hρe hval hbo hbc
    · obtain ⟨e', he', -, hsm⟩ := hwr no1 hc.small
      exact ApplyGcMem.memSpCtx_of_same hc.memSpCtx site.stack site.ctx pre wf2 he' hsm helt hρe hval hbo hbc
    · obtain ⟨b', k, hbo', hgn', hxr⟩ := ApplyGcMem.is_ctx_x_slot_sound hslot
      have hro : certcheck_mach.ctx_real_offset k = ok true := by
        let named : Array Std.I32 9#usize := Array.make 9#usize [
          abi.CTX_OFF_SAVED_PC, abi.CTX_OFF_SAVED_SP, abi.CTX_OFF_HEAP_TOP,
          abi.CTX_OFF_HEAP_LIMIT, abi.CTX_OFF_STACK_LIMIT, abi.CTX_OFF_REDS_LEFT,
          abi.CTX_OFF_EXC_CLASS, abi.CTX_OFF_EXC_REASON, abi.CTX_OFF_EXC_TRACE
          ]
        have hlen : (Array.to_slice named).len.val = 9 := by simp [named, Array.to_slice, Slice.len]
        have hstep : ∀ (n : Nat) (f : Bool) (i : Usize), 9 - i.val = n → i.val ≤ 9 →
            ∃ bv : Bool, certcheck_mach.ctx_real_offset_loop k named f i = ok bv := by
          intro n
          induction n with
          | zero =>
            intro f i hn hi
            refine ⟨f, ?_⟩
            rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
            simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
            have hlt : ¬ i < (Array.to_slice named).len := by
              show ¬ i.val < (Array.to_slice named).len.val; omega
            rw [ite_eq_right hlt]; simp
          | succ n ih =>
            intro f i hn hi
            have hi9 : i.val < 9 := by omega
            have hlt : i < (Array.to_slice named).len := by
              show i.val < (Array.to_slice named).len.val; omega
            cases f with
            | true =>
              refine ⟨true, ?_⟩
              rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
              simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
              rw [ite_eq_left hlt]; simp
            | false =>
              have hlenN : named.val.length = 9 := by simp [named]
              let i2 := named.val[i.val]'(by omega)
              have hi2 : Array.index_usize named i = ok i2 := by
                unfold Array.index_usize
                split
                · rename_i hnone
                  have : named.val[i.val]? = none := by simpa using hnone
                  rw [List.getElem?_eq_getElem (by omega)] at this; cases this
                · rename_i x hsome
                  have : named.val[i.val]? = some x := by simpa using hsome
                  rw [List.getElem?_eq_getElem (by omega)] at this
                  exact congrArg ok (Option.some.inj this).symm
              have hi4 : ∃ i4 : Usize, i + 1#usize = ok i4 ∧ i4.val = i.val + 1 := by
                have hmax : i.val + 1 ≤ Usize.max := by
                  have : 9 ≤ Usize.max := by
                    rcases System.Platform.numBits_eq with h | h <;>
                      simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
                  omega
                obtain ⟨i4, hadd, hv4⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
                  (Usize.add_spec (x := i) (y := 1#usize) (by simpa using hmax))
                exact ⟨i4, hadd, by simpa using hv4⟩
              obtain ⟨i4, hadd, hval4⟩ := hi4
              obtain ⟨bv, hbv⟩ := ih (decide (IScalar.cast .I64 i2 = k)) i4 (by omega) (by omega)
              refine ⟨bv, ?_⟩
              rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
              dsimp only
              conv_lhs =>
                arg 1
                simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
                rw [ite_eq_left hlt]
                simp only [hi2, hadd, bind_ok]
              simpa [certcheck_mach.ctx_real_offset_loop] using hbv
        obtain ⟨found, hfound⟩ := hstep 9 false 0#usize rfl (by decide)
        unfold certcheck_mach.ctx_real_offset
        change (do let found ← certcheck_mach.ctx_real_offset_loop k named false 0#usize; _) = ok true
        simp only [hfound, bind_ok]
        cases found
        · simpa [certcheck_mach.ctx_x_reg_offset] using hxr
        · simp [lift]
      have hev : ρ e.1.val = E.ctx + k.bv := by
        have hsd := BeamcProofs.CertCheck.MemReadSem.base_off_sound hval hbo'
        have hρb : ρ b'.val = E.ctx := hc.pv.ctx b'.val hgn'
        rw [hsd, hρb]
      obtain ⟨hb, hz⟩ := hc.region.ctx k hro
      rw [hρe, hev, h8, site.ctx]
      exact ⟨hb, .inr hz⟩
    · obtain ⟨hb, hz⟩ := rootSlotStack E ρ φ hc hP evn e he h8 hgood
      rw [hρe, h8, site.stack]
      exact ⟨hb, .inl hz⟩
  · -- the kept literals' value nodes keep their words, and no kept literal reads an entry word
    intro p hp
    rcases lk p hp with hs | ⟨nl, hi⟩
    · exact ⟨stableFv_of_stable hub hs, csrAgree_of_stable E E0 hs⟩
    · refine ⟨fun y hy => ?_, fun y k hy hk => ?_⟩
      swap
      · obtain ⟨w, hw, -, -, hcs⟩ := nl y hy
        rw [hk] at hw; cases hw; simp [isCsr] at hcs
      obtain ⟨w, hw, hnl, hepw, -⟩ := nl y hy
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
      rcases hnv with hnv | hu
      · rw [BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl), hw'] at hv
        simp [hnv] at hv
      · exact ⟨hyl, hl, fun _ ht => absurd ht (nt y w' hw' hu)⟩
    · obtain ⟨w, hw, -⟩ := nl _ .refl
      have hy1 := BeamcProofs.CertCheck.LiveStep.Reaches.down preT wfT (len1 ▸ lt1 hw) hy
      obtain ⟨w', hw', -⟩ := nl y hy1
      have hyl : y < ar1.nodes.val.length := lt1 hw'
      have hv1 : ((wArena ar1)[y]?.any isValueNode) = true := by
        rw [← BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl)]; exact hv
      exact ⟨hyl, hl, fun _ _ => .inr (.inr (hi E ρ hc.pv (lt p hp) y hy1 hv1))⟩

end BeamcProofs.CertCheck.GcMachProd
