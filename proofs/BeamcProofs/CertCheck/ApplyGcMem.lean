import BeamcProofs.CertCheck.ApplyGc
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.MemLeaf
import BeamcProofs.CertCheck.AddrTree

/-!
# `gc_boundary`'s memory: root slots (loop 0) and CSR home slots (loop 1)

Loop 0 resolves each memory root (`mem_locs roots`: `subst` of its address, `gc_stable` of the
address, `mem_read` of its word): a `Chain` of moves that keep `CohAt` with the pre-collection
reads; while the checks pass, every word it carries (`slot_carries`: a term value, not an entry
word) is `RootCarry`. Loop 1 reads each callee-saved register's home slot (`csr_home_slot`) and
carries it when it still holds the entry word `Csr(r)` (`CsrCarry`).
-/

namespace BeamcProofs.CertCheck.ApplyGcMem
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Collect (Stable)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (Stable.up isValue_of termValue_of ubS TermVal termVal_of)
open BeamcProofs.CertCheck.GcStable (gc_stable_sound)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows)
open BeamcProofs.CertCheck.Extend (NoNewVal)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}

abbrev Loc := opt_verify.seg.Loc

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

variable {lits : certcheck_word.Lits}

/-- A move keeps the state's unboxed lanes. -/
theorem Step.unboxed {a b : Arena × MState} (h : Step a b) : b.2.unboxed = a.2.unboxed := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := h
  exact hu

/-- A move keeps the state's CSR home slots. -/
theorem Step.homes {a b : Arena × MState} (h : Step a b) : b.2.csr_homes = a.2.csr_homes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := h
  exact hh

/-- A move keeps the state's heap register name. -/
theorem Step.heapReg {a b : Arena × MState} (h : Step a b) : b.2.heap_reg = a.2.heap_reg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := h
  exact hr

/-- **A move with fresh bookkeeping keeps `CohAt`.** -/
theorem cohAt_sstep (R : Reads) {ar ar' : Arena} {st st' : MState}
    (ss : SStep (ar, st) (ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, hci, hcm⟩ :=
    cohMove R hc ba bm rb ss wf fu opq no sm nnv
  have cv' := BeamcProofs.CertCheck.LiveWalk.cov_sstep (fun _ => ba) ss cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw, hci ci, hcm.trans ecm, hma.trans ema, hkp.1.trans evn, pn.mono ss.1.1.1.length_le ρold⟩

/-- `mem_read` only interns. -/
theorem mem_read_grows {ar ar1 : Arena} {st : MState} {a : U32} {w : U8} {x : U32}
    (h : certcheck_mach.mem_read ar st a w = ok (x, ar1)) : Grows ar ar1 := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact grows_refl _
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact grows_refl _
  obtain ⟨out, dn, -, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  split at h
  · okc h; exact grows_refl _
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    have g1 := imm_grows himm
    split at h
    · have g2 := intern_grows h
      exact ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have g2 := intern_grows h
      exact ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩

/-- **A move with fresh bookkeeping keeps `CohAtP P`** (`FrameStable P` through `cohMove`'s
`Keeps`). -/
theorem cohAtP_sstep {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar ar' : Arena}
    {st st' : MState}
    (ss : SStep (ar, st) (ar', st')) (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAtP P Zn R hv cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, hci, hcm⟩ :=
    cohMove R hc ba bm rb ss wf fu opq no sm nnv
  have cv' := BeamcProofs.CertCheck.LiveWalk.cov_sstep (fun _ => ba) ss cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw, hci ci, hcm.trans ecm,
    hma.trans ema, hkp.1.trans evn, pn.mono ss.1.1.1.length_le ρold,
    hP _ _ (FrameAgree.of_keeps hkp hma hl) hp⟩

theorem chain_grows (R : Reads) {ar ar1 : Arena} {st : MState} (g : Grows ar ar1) :
    Chain R lits (ar, st) (ar1, st) :=
  ⟨BeamcProofs.CertCheck.Rebuild.step_of_grows g, fun fa nnv {_ _ _ _ _ _} c =>
    cohAt_sstep R (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g) rfl) c fa nnv,
    fun fa nnv {_} hP {_ _ _ _ _ _} c =>
    cohAtP_sstep hP R (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g) rfl) c fa nnv⟩

/-- **Arena growth with the state fixed keeps `CohAt`** (`paired_results` and the like). -/
theorem cohAt_grow (R : Reads) {ar ar' : Arena} {st : MState} (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (g : Grow (ar, st) (ar', st)) (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv cm ma vn pin lits (ar', st) :=
  (chain_grows (lits := lits) R (st := st) (ar := ar) (ar1 := ar') g).2.1 fa nnv c

/-- **The same with the environment named**: an extension of `E` that keeps the value nodes and
the CSR words `E` has on the old nodes (`Extend.Ex`). -/
theorem cohGrow_env (R : Reads) {ar ar' : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E) (ia : InArena (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hnv : ∀ i w, ar.nodes.val.length ≤ i → (wArena ar')[i]? = some w →
      BeamcProofs.SsaSym.W.isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (moveWord R ar.nodes.val.length st i) v) :
    ∃ E' ρ' φ', Coh Zn R ar' st E' ρ' φ' ∧ BeamcProofs.CertCheck.Extend.OpqFree E' ∧
      E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧
      (∀ i, i < ar.nodes.val.length → E'.valNode i = E.valNode i) ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) := by
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss : SStep (ar, st) (ar', st) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g) rfl
  obtain ⟨h1, h2, h3, h3v, h4, h5⟩ := cohMove_ex R hc ia.1 ia.2.1 ia.2.2 ss wf fu opq no sm hnv
  refine ⟨_, _, _, h1, h2, h3, h3v, h4, h5, fun i hi => ?_, fun k v hk => ?_⟩
  · simp [BeamcProofs.CertCheck.Extend.Ex, hi]
  · simp [BeamcProofs.CertCheck.Extend.Ex, hk]

set_option maxHeartbeats 3000000 in
/-- **An 8-byte `mem_read`'s word is the memory at the address**: the epoch's entry memory `M` with the state's writes,
at a valuation of the read's arena whose regions lie apart. -/
theorem mem_read_val {ar ar1 : Arena} {st : MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE) (h8 : wd = 8#u8)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar1) E ρ) (ov : ar1.overflow = false)
    (apart : BeamcProofs.CertCheck.Region.RegionApartE E ρ st) (mem8 : ∀ x ∈ st.mem.val, x.2.1 = 8#u8)
    {M : BeamcProofs.Sim.Memory} (hM : E.memAt st.epoch.val = some M)
    (facts : ∀ j (hj : j < st.mem.val.length), j < st.mem_facts.val →
      M.read64 (ρ st.mem.val[j].1.val) = ρ st.mem.val[j].2.2.val) :
    (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M st.mem.val).read64 (ρ a.val) = ρ x1.val := by
  have g := mem_read_grows h
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have hwd : wd.val = 1 ∨ wd.val = 2 ∨ wd.val = 4 ∨ wd.val = 8 := by subst h8; right; right; right; rfl
  have sem := BeamcProofs.CertCheck.MemReadSem.mem_read_sem_w
    (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal g.1 pv)
    (BeamcProofs.CertCheck.Region.regionApart_of g.1 pv
      (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal g.1 pv) apart) hloop mem8 hwd M facts
  split at h
  · rename_i hdn
    okc h
    exact (sem.1 (by simpa using hdn) hne).2
  · rename_i hdn
    obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
    have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode ov)
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
    have hrd := sem.2 (by simpa using hdn)
    subst h8
    have e8 : ((8#u8 : U8) : Nat) = 8 := rfl
    rw [e8] at hrd
    rw [pv.load x1.val a st.epoch M hx hM]
    exact hrd

/-- `mem_read_val` at the walk's coherence: the word is the reads' memory at the address. -/
theorem mem_read_word (R : Reads) {ar ar1 : Arena} {st : MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE)
    (h8 : wd = 8#u8) :
    ∀ {Zn} E ρ φ, Coh Zn R ar1 st E ρ φ → R.mem.read64 (ρ a.val) = ρ x1.val := by
  intro _ E ρ φ hc
  obtain ⟨M, hM, hmem⟩ := hc.hm.mem
  rw [hmem]
  exact mem_read_val h hne h8 hc.pv hc.noOvf hc.region.apart hc.mem8 hM (hc.hm.facts.2 M hM)

/-! ## Loop 0: the root slots -/

/-- `mem_read`'s result: a write's value node (with `Same` address/width), or a node that is no value node (a load). -/
theorem mem_read_origin {ar ar1 : Arena} {st : MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE)
    (no : ar1.overflow = false) :
    (∃ e ∈ st.mem.val, e.2.2 = x1 ∧ BeamcProofs.CertCheck.MemRead.Same ar a wd e.1 e.2.1) ∨
      ∃ w, (wArena ar1)[x1.val]? = some w ∧ isValueNode w = false := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have spec := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    okc h
    obtain ⟨k, hk, hkv, hsame, -⟩ := spec.1 (by simpa using hdn) hne
    exact .inl ⟨_, List.getElem_mem hk, hkv, hsame⟩
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, -, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    right
    split at h
    · obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, BeamcProofs.CertCheck.PathValBridge.w_of (hnode no), rfl⟩
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, BeamcProofs.CertCheck.PathValBridge.w_of (hnode no), by
        simp only [ofExtractedLeaf, decodeLeaf]
        split_ifs <;> simp [ofExtracted, isValueNode]⟩

/-- `mem_locs` lists the memory roots. -/
theorem memLocs_spec {roots : Slice Loc} {out : alloc.vec.Vec (U32 × U8)}
    (h : certcheck_mach.mem_locs roots = ok out) :
    ∀ p ∈ out.val, opt_verify.seg.Loc.Mem p.1 p.2 ∈ roots.val := by
  unfold certcheck_mach.mem_locs certcheck_mach.mem_locs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × U8) × Usize) => certcheck_mach.mem_locs_loop.body roots y.1 y.2)
    (fun (y : alloc.vec.Vec (U32 × U8) × Usize) =>
      ∀ p ∈ y.1.val, opt_verify.seg.Loc.Mem p.1 p.2 ∈ roots.val)
    (fun r => ∀ p ∈ r.val, opt_verify.seg.Loc.Mem p.1 p.2 ∈ roots.val) ?_ ?_ _ _
    (by simp) h
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.mem_locs_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hl
      have hm := List.getElem_mem hlt
      split at ho1
      · okc ho1; exact inv
      · rename_i a w heq
        rw [push_ok _ _ _ ho1]
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact inv p hp
        · rw [← heq]; exact hm
      · okc ho1; exact inv
    · okc step
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.mem_locs_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- `slot_carries` carries only value nodes. -/
theorem slotCarries_value {ar : Arena} {st : MState} {v : U32}
    (h : certcheck_mach.slot_carries ar st v = ok true) :
    ∃ w, (wArena ar)[v.val]? = some w ∧ isValueNode w = true ∧ TermVal ar st.terms.val v := by
  unfold certcheck_mach.slot_carries at h
  obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h
  · obtain ⟨w, hw, hv⟩ := termValue_of h
    exact ⟨w, hw, hv, termVal_of h⟩

/-- `mem_read`'s result when `done1 = false`: the interned node is a `Load` or `Opaque` (never `Csr`). -/
theorem mem_read_origin_same {ar ar1 : Arena} {st : MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE)
    (no : ar1.overflow = false) :
    (∃ e ∈ st.mem.val, e.2.2 = x1 ∧ BeamcProofs.CertCheck.MemRead.Same ar a wd e.1 e.2.1) ∨
      ∃ nd, ar1.nodes.val[x1.val]? = some nd ∧
        ((∃ a' e', nd = .Load a' e') ∨ ∃ k a' e', nd = .Opaque k a' e') := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hne
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have spec := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    okc h
    obtain ⟨k, hk, hkv, hsame, -⟩ := spec.1 (by simpa using hdn) hne
    exact .inl ⟨_, List.getElem_mem hk, hkv, hsame⟩
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, -, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    right
    split at h
    · obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, hnode no, .inl ⟨a, st.epoch, rfl⟩⟩
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
      exact ⟨_, hnode no, .inr ⟨i3, a, e, rfl⟩⟩

private theorem same_mono {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val)
    {addr a : U32} {width w : U8} (h : BeamcProofs.CertCheck.MemRead.Same ar addr width a w) :
    BeamcProofs.CertCheck.MemRead.Same ar' addr width a w :=
  ⟨h.1, h.2.imp id fun ⟨p, p1, hp, hp1, heq⟩ =>
    ⟨p, p1, BeamcProofs.CertCheck.Coh.base_off_prefix' pre hp,
      BeamcProofs.CertCheck.Coh.base_off_prefix' pre hp1, heq⟩⟩

private theorem get_of_prefix_lt {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val)
    {x : Std.U32} (hx : x.val < ar.nodes.val.length) {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.get ar' x = ok n) : ssa_sym.sym.Arena.get ar x = ok n := by
  unfold ssa_sym.sym.Arena.get at h ⊢
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hk, bind_ok]
  have hkv : k.val = x.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hk).symm
  obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have hlt : k.val < ar.nodes.val.length := by rw [hkv]; exact hx
  have he : ar.nodes.val[k.val]'hlt = ar'.nodes.val[k.val]'hlt' := pre.getElem hlt
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split
  · rename_i hy; simp_all
  · rename_i y hy; simp_all

private theorem base_off_of_prefix_lt {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar'))
    {x : Std.U32} (hx : x.val < ar.nodes.val.length) {r : Std.U32 × Std.I64}
    (h : certcheck_mach.base_off ar' x = ok r) : certcheck_mach.base_off ar x = ok r := by
  unfold certcheck_mach.base_off at h ⊢
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := get_of_prefix_lt pre hx hn
  rw [hn', bind_ok]
  have hw : (wArena ar')[x.val]? = some (ofExtractedLeaf n) := by
    simp [wArena, BeamcProofs.CertCheck.MemReadSem.get_ok hn]
  cases n with
  | Add b k =>
    dsimp only at h ⊢
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hklt : k.val < x.val := (wf _ _ hw).2
    rw [get_of_prefix_lt pre (lt_trans hklt hx) hn1, bind_ok]
    exact h
  | Sub b k =>
    dsimp only at h ⊢
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hklt : k.val < x.val := (wf _ _ hw).2
    rw [get_of_prefix_lt pre (lt_trans hklt hx) hn1, bind_ok]
    exact h
  | _ => exact h

/-- `MemSpCtx` carries across `MemRead.Same` when stack/ctx zones and the entry's address word stay the same. -/
theorem memSpCtx_of_same {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {ar ar' : Arena}
    {ρ ρ' : Nat → BitVec 64} {mem : List (U32 × U8 × U32)} {e e' : U32 × U8 × U32}
    (h : BeamcProofs.CertCheck.Coh.MemSpCtx Zn ar ρ mem)
    (hstk : Zn'.stack = Zn.stack) (hctx : Zn'.ctx = Zn.ctx)
    (pre : ar.nodes.val <+: ar'.nodes.val) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar'))
    (he' : e' ∈ mem) (hs : BeamcProofs.CertCheck.MemRead.Same ar e.1 e.2.1 e'.1 e'.2.1)
    (helt : e.1.val < ar.nodes.val.length)
    (hρe : ρ' e.1.val = ρ e.1.val)
    (hval : BeamcProofs.CertCheck.MemReadSem.AddrVal (fun u => ρ u.val) ar)
    {b : U32} {off0 : I64} (hbo : certcheck_mach.base_off ar' e.1 = ok (b, off0))
    (hbc : ar'.nodes.val[b.val]? = some .SpEntry ∨ ar'.nodes.val[b.val]? = some .Ctx) :
    (ρ' e.1.val).toNat + e.2.1.val ≤ 2 ^ 64 ∧
      (Zn'.stack (ρ' e.1.val).toNat e.2.1.val ∨ Zn'.ctx (ρ' e.1.val).toNat e.2.1.val) := by
  have hbo_ar : certcheck_mach.base_off ar e.1 = ok (b, off0) :=
    base_off_of_prefix_lt pre wf helt hbo
  obtain ⟨hw, hor⟩ := hs
  have hsame_bo : certcheck_mach.base_off ar e'.1 = ok (b, off0) ∧ ρ e'.1.val = ρ e.1.val := by
    rcases hor with heq | ⟨p, p1, hp, hp1, heqp⟩
    · rw [heq]; exact ⟨hbo_ar, rfl⟩
    · have hp1' : p1 = (b, off0) := Result.ok_injective (hp1.symm.trans hbo_ar)
      have hpp1 : p = p1 := by
        unfold Pair.Insts.CoreCmpPartialEqPair.eq at heqp
        dsimp only at heqp
        obtain ⟨b1, hb1, heqp⟩ := (bind_eq_ok _ _ _).mp heqp
        split at heqp
        · rename_i hbt
          subst hbt
          have h1 : p.1 = p1.1 := by simpa [core.cmp.PartialEqU32] using hb1
          have h2 : p.2 = p1.2 := by simpa [core.cmp.PartialEqI64] using Result.ok_injective heqp
          exact Prod.ext h1 h2
        · cases Result.ok_injective heqp
      have hp' : certcheck_mach.base_off ar e'.1 = ok (b, off0) := by rw [hp, hpp1, hp1']
      have e1 := BeamcProofs.CertCheck.MemReadSem.base_off_sound hval hp'
      have e2 := BeamcProofs.CertCheck.MemReadSem.base_off_sound hval hbo_ar
      exact ⟨hp', e1.trans e2.symm⟩
  have hblt : b.val < ar.nodes.val.length := by
    unfold certcheck_mach.base_off at hbo_ar
    obtain ⟨n, hn, hrest⟩ := (bind_eq_ok _ _ _).mp hbo_ar
    have hlt_e := (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.MemReadSem.get_ok hn)).1
    have hwf_ar := wf _ _ (by
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre)
        (show (wArena ar)[e.1.val]? = some (ofExtractedLeaf n) by
          simp [wArena, BeamcProofs.CertCheck.MemReadSem.get_ok hn])
      exact this)
    cases n with
    | Add b1 k1 =>
      dsimp only at hrest
      obtain ⟨n1, -, hrest⟩ := (bind_eq_ok _ _ _).mp hrest
      cases n1 with
      | Imm _ =>
        dsimp only at hrest
        obtain ⟨_, -, hrest⟩ := (bind_eq_ok _ _ _).mp hrest
        have heq := congrArg Prod.fst (Result.ok_injective hrest)
        dsimp only at heq; subst heq; exact lt_trans hwf_ar.1 helt
      | _ =>
        have heq := congrArg Prod.fst (Result.ok_injective hrest)
        dsimp only at heq; subst heq; exact helt
    | Sub b1 k1 =>
      dsimp only at hrest
      obtain ⟨n1, -, hrest⟩ := (bind_eq_ok _ _ _).mp hrest
      cases n1 with
      | Imm _ =>
        dsimp only at hrest
        obtain ⟨_, -, hrest⟩ := (bind_eq_ok _ _ _).mp hrest
        obtain ⟨_, -, hrest⟩ := (bind_eq_ok _ _ _).mp hrest
        have heq := congrArg Prod.fst (Result.ok_injective hrest)
        dsimp only at heq; subst heq; exact lt_trans hwf_ar.1 helt
      | _ =>
        have heq := congrArg Prod.fst (Result.ok_injective hrest)
        dsimp only at heq; subst heq; exact helt
    | _ =>
      have heq := congrArg Prod.fst (Result.ok_injective hrest)
      dsimp only at heq; subst heq; exact helt
  have hbc_ar : ar.nodes.val[b.val]? = some .SpEntry ∨ ar.nodes.val[b.val]? = some .Ctx := by
    rcases hbc with h1 | h2
    · left
      rw [List.getElem?_eq_getElem hblt]
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le hblt pre.length_le)] at h1
      rw [← pre.getElem hblt] at h1
      exact h1
    · right
      rw [List.getElem?_eq_getElem hblt]
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le hblt pre.length_le)] at h2
      rw [← pre.getElem hblt] at h2
      exact h2
  have res := h e' b off0 he' hsame_bo.1 hbc_ar
  rw [hρe, ← hsame_bo.2, ← hw, hstk, hctx]
  exact res

/-- A carried root slot `(address, width, word)` at `(ar, st)` with the reads `R`: a GC-stable
address (epoch `ep`, unboxed lanes `ub`); 8 bytes wide, the reads' memory holds the word at the
address (every coherent valuation); a root slot `Loc.Mem ad` of that width whose address node
`ad` the carried address is (`Good`), holding a term's value node (`TermVal`), the value of a write of the epoch. -/
def RootCarry (R : Reads) (ar : Arena) (st : MState) (ep : Nat) (ub : Nat → Bool)
    (roots : Slice Loc) (e : U32 × U8 × U32) : Prop :=
  (Stable (wArena ar) ep ub e.1.val ∧ BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val) ∧
    (e.2.1 = 8#u8 → ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → R.mem.read64 (ρ e.1.val) = ρ e.2.2.val) ∧
    (ar.overflow = false → ∃ e' ∈ st.mem.val, e'.2.2 = e.2.2 ∧
      BeamcProofs.CertCheck.MemRead.Same ar e.1 e.2.1 e'.1 e'.2.1) ∧
    ∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ roots.val ∧ Good R ar st ad e.1 ∧
      ∃ w, (wArena ar)[e.2.2.val]? = some w ∧ BeamcProofs.SsaSym.W.isValueNode w = true ∧
        TermVal ar st.terms.val e.2.2

theorem RootCarry.mono {R : Reads} {ar ar' : Arena} {st st' : MState} {ep : Nat} {ub : Nat → Bool}
    {roots : Slice Loc} {e : U32 × U8 × U32} (hs : Step (ar, st) (ar', st'))
    (h : RootCarry R ar st ep ub roots e) : RootCarry R ar' st' ep ub roots e := by
  have preW := wArena_prefix hs.1.1
  obtain ⟨ha, hm8, hwr, ad, hm, hg, w, hw, hv, ht⟩ := h
  refine ⟨⟨Stable.up preW ha.1, BeamcProofs.CertCheck.HomesSp.SpTerm.up preW ha.2⟩, fun h8 {_} E ρ φ hc => hm8 h8 E ρ φ (Coh.back hs hc), fun ho => ?_,
    ad, hm, good_mono R ar st ar' st' ad e.1 hs hg, w,
    BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, hv, by
      rw [show st'.terms = st.terms from hs.2.2.2.2.2.2.2.1]
      exact ht.mono hs.1.1⟩
  have ho' : ar.overflow = false := by
    cases hh : ar.overflow
    · rfl
    · rw [hs.1.2 hh] at ho; cases ho
  rw [hs.2.2.2.1]
  obtain ⟨e', he', hv', hsm⟩ := hwr ho'
  exact ⟨e', he', hv', same_mono hs.1.1 hsm⟩

/-- Loop 0's body at fixed epoch and root slots. -/
abbrev body0 (ep : U32) (rs : alloc.vec.Vec (U32 × U8))
    (x : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize) :=
  certcheck_mach.gc_boundary_loop0.body ep rs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- The loop invariant. -/
def Inv0 (R : Reads) (roots : Slice Loc) (ep : Nat) (a0 : Arena × MState)
    (s : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize) : Prop :=
  Chain R lits a0 (s.1, s.2.1) ∧
    (s.2.2.1 = true → ∀ e ∈ s.2.2.2.1.val, RootCarry R s.1 s.2.1 ep (ubS a0.2) roots e)

set_option maxHeartbeats 3000000 in
theorem loop0_step (R : Reads) {roots : Slice Loc} {ep : U32} {rs : alloc.vec.Vec (U32 × U8)}
    (hrs : ∀ p ∈ rs.val, opt_verify.seg.Loc.Mem p.1 p.2 ∈ roots.val) {a0 : Arena × MState}
    (s s' : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize)
    (inv : Inv0 (lits := lits) R roots ep.val a0 s)
    (step : body0 ep rs s = ok (cont s')) : Inv0 (lits := lits) R roots ep.val a0 s' := by
  obtain ⟨ar, st, o, carry, i⟩ := s
  obtain ⟨ch, hcar⟩ := inv
  dsimp only at ch hcar
  unfold body0 certcheck_mach.gc_boundary_loop0.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  split at step
  case isFalse => okc step
  rename_i hlt ho
  obtain ⟨⟨addr, w⟩, hix, step⟩ := (bind_eq_ok (α := U32 × U8) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨hix', hixe⟩ := vidx_ok _ _ _ hix
  have hmem : opt_verify.seg.Loc.Mem addr w ∈ roots.val := by
    have := hrs _ (List.getElem_mem hix')
    rw [← hixe] at this; exact this
  obtain ⟨⟨a, ar1, st1⟩, hs, step⟩ := (bind_eq_ok (α := U32 × Arena × MState) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨⟨ar2, st2, ok2, c1⟩, hm, step⟩ := (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨i2, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
  okc step
  have ch1 : Chain R lits a0 (ar1, st1) := chain_trans ch (chain_subst R hs)
  have s1 : Step (ar, st) (ar1, st1) := (chain_subst (lits := lits) R hs).1
  split at hm
  · have e := Result.ok_injective hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨ch1, fun h => by cases h⟩
  rename_i hane
  obtain ⟨b, hb, hm⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hm
  obtain ⟨⟨a1, b1, v⟩, hab, hm⟩ := (bind_eq_ok (α := Arena × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hm
  try simp only [bind_ok] at hm
  have e := Result.ok_injective hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  cases b
  · rw [if_neg (by simp)] at hab
    have e := Result.ok_injective hab
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨ch1, fun h => by cases h⟩
  rw [if_pos rfl] at hab
  obtain ⟨b2, hat, hab⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hab
  cases b2
  · rw [if_neg (by simp)] at hab
    have e := Result.ok_injective hab
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨ch1, fun h => by cases h⟩
  rw [if_pos rfl] at hab
  obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok (α := U32 × Arena) _ _ _).mp hab
  try simp only [bind_ok] at hab
  obtain ⟨⟨b2, v2⟩, hbv, hab⟩ := (bind_eq_ok (α := Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hab
  try simp only [bind_ok] at hab
  have e := Result.ok_injective hab
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have g3 := mem_read_grows hr
  have s3 : Step (ar1, st1) (ar3, st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g3
  have s13 : Step (ar, st) (ar3, st1) := step_trans _ _ _ s1 s3
  refine ⟨chain_trans ch1 (chain_grows R g3), fun hb2 e he => ?_⟩
  have hoT : o = true := by simpa using ho
  split at hbv
  · have e := Result.ok_injective hbv
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hb2
  rename_i hv0
  obtain ⟨b3, hb3, hbv⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hbv
  obtain ⟨v3, hv3, hbv⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hbv
  have e := Result.ok_injective hbv
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  split at hv3
  · rename_i hb3t
    rw [push_ok _ _ _ hv3] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact (hcar hoT e he).mono s13
    · have hu : st1.unboxed = a0.2.unboxed := Step.unboxed ch1.1
      have hst := gc_stable_sound hb
      rw [hu] at hst
      have hg : Good R ar3 st1 addr a := good_mono R ar1 st1 ar3 st1 addr a s3
        ((BeamcProofs.CertCheck.Rebuild.subst_good R
          (BeamcProofs.CertCheck.MemLeaf.memLeafOK R) hs).2 hane)
      subst hb3t
      have hval := slotCarries_value hb3
      refine ⟨⟨Stable.up (wArena_prefix g3.1) hst, BeamcProofs.CertCheck.HomesSp.SpTerm.up
        (wArena_prefix g3.1) (BeamcProofs.CertCheck.AddrTree.addr_tree_sound hat)⟩,
        fun h8 => mem_read_word R hr hv0 h8,
        fun hno => ?_, addr, hmem, hg, hval⟩
      rcases mem_read_origin hr hv0 hno with ⟨e', he', hv', hsm⟩ | ⟨w', hw', hnv⟩
      · exact ⟨e', he', hv', same_mono g3.1 hsm⟩
      · obtain ⟨w, hw, hv, -⟩ := hval
        rw [hw] at hw'; cases hw'; rw [hv] at hnv; cases hnv
  · okc hv3
    exact (hcar hoT e he).mono s13

/-- **Loop 0's result**: a `Chain` from the start, and (checks passed) every carried word is a
`RootCarry` at the start's epoch and unboxed lanes. -/
theorem loop0_spec (R : Reads) {roots : Slice Loc} {rs : alloc.vec.Vec (U32 × U8)}
    (hrs : ∀ p ∈ rs.val, opt_verify.seg.Loc.Mem p.1 p.2 ∈ roots.val)
    {ar ar1 : Arena} {st st1 : MState} {ok1 : Bool} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.gc_boundary_loop0 ar st st.epoch true
      (alloc.vec.Vec.new (U32 × U8 × U32)) rs 0#usize = ok (ar1, st1, ok1, carry)) :
    Chain R lits (ar, st) (ar1, st1) ∧
      (ok1 = true → ∀ e ∈ carry.val, RootCarry R ar1 st1 st.epoch.val (ubS st) roots e) := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success (body0 st.epoch rs)
    (Inv0 (lits := lits) R roots st.epoch.val (ar, st))
    (fun (y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) =>
      Chain R lits (ar, st) (y.1, y.2.1) ∧
        (y.2.2.1 = true → ∀ e ∈ y.2.2.2.val, RootCarry R y.1 y.2.1 st.epoch.val (ubS st) roots e))
    (fun s s' inv step => loop0_step R hrs s s' inv step) ?_ _ _ ⟨chain_refl R _, fun _ e he => by
      simp at he⟩ h
  rintro ⟨ar', st', o, c, i⟩ y ⟨ch, hc⟩ step
  unfold body0 certcheck_mach.gc_boundary_loop0.body at step
  try dsimp only at step ch hc
  split at step
  · split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨ch, hc⟩
  · okc step; exact ⟨ch, hc⟩

/-- Loop 0's cover invariant: `Below` (without overflow) and the cover for `L`. -/
def CovInv0 (L : Nat → Prop) (s : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize) :
    Prop :=
  (s.1.overflow = false → Below (s.1, s.2.1)) ∧ BeamcProofs.CertCheck.LiveWalk.Cov L s.1 s.2.1

set_option maxHeartbeats 3000000 in
theorem loop0_cov_step (R : Reads) {L : Nat → Prop} {ep : U32} {rs : alloc.vec.Vec (U32 × U8)}
    (s s' : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize)
    (inv : CovInv0 L s) (step : body0 ep rs s = ok (cont s')) : CovInv0 L s' := by
  obtain ⟨ar, st, o, carry, i⟩ := s
  obtain ⟨ba, cv⟩ := inv
  dsimp only at ba cv
  unfold body0 certcheck_mach.gc_boundary_loop0.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  split at step
  case isFalse => okc step
  obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok (α := U32 × U8) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨⟨a, ar1, st1⟩, hs, step⟩ := (bind_eq_ok (α := U32 × Arena × MState) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨⟨ar2, st2, ok2, c1⟩, hm, step⟩ := (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨i2, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
  okc step
  have ss1 := (substS R hs).1
  have ba1 := BeamcProofs.CertCheck.LiveWalk.below_next ba ss1
  have cv1 := (BeamcProofs.CertCheck.LiveWalk.cov_subst R ba hs cv).1
  split at hm
  · have e := Result.ok_injective hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨ba1, cv1⟩
  obtain ⟨b, -, hm⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hm
  obtain ⟨⟨a1, b1, v⟩, hab, hm⟩ := (bind_eq_ok (α := Arena × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hm
  try simp only [bind_ok] at hm
  have e := Result.ok_injective hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  cases b
  · rw [if_neg (by simp)] at hab
    have e := Result.ok_injective hab
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨ba1, cv1⟩
  rw [if_pos rfl] at hab
  obtain ⟨bt, -, hab⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hab
  cases bt
  · rw [if_neg (by simp)] at hab
    have e := Result.ok_injective hab
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨ba1, cv1⟩
  rw [if_pos rfl] at hab
  obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok (α := U32 × Arena) _ _ _).mp hab
  try simp only [bind_ok] at hab
  obtain ⟨⟨b2, v2⟩, -, hab⟩ := (bind_eq_ok (α := Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hab
  try simp only [bind_ok] at hab
  have e := Result.ok_injective hab
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have g3 := mem_read_grows hr
  have ss3 : SStep (ar1, st1) (ar3, st1) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g3) rfl
  exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1 ss3,
    BeamcProofs.CertCheck.LiveWalk.Cov.mono g3 cv1⟩

/-- **Loop 0 keeps the walk's cover** for any predicate `L` (`PendFree` at a barrier's
boundary base, BAR-RES-NEW / `BarPendOK`), and `Below`. -/
theorem loop0_cov (R : Reads) {L : Nat → Prop} {rs : alloc.vec.Vec (U32 × U8)}
    {ar ar1 : Arena} {st st1 : MState} {ep : U32} {o : Bool} {c0 carry : alloc.vec.Vec (U32 × U8 × U32)}
    {ok1 : Bool}
    (h : certcheck_mach.gc_boundary_loop0 ar st ep o c0 rs 0#usize = ok (ar1, st1, ok1, carry))
    (ba : ar.overflow = false → Below (ar, st)) (cv : BeamcProofs.CertCheck.LiveWalk.Cov L ar st) :
    (ar1.overflow = false → Below (ar1, st1)) ∧ BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1 := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success (body0 ep rs) (CovInv0 L)
    (fun (y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) =>
      (y.1.overflow = false → Below (y.1, y.2.1)) ∧ BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1)
    (fun s s' inv step => loop0_cov_step R s s' inv step) ?_ _ _ ⟨ba, cv⟩ h
  rintro ⟨ar', st', o', c, i⟩ y ⟨b', c'⟩ step
  unfold body0 certcheck_mach.gc_boundary_loop0.body at step
  try dsimp only at step b' c'
  split at step
  · split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨b', c'⟩
  · okc step; exact ⟨b', c'⟩

/-- **Loop 0 only adds registers at fresh indices `≥ ar.nodes.val.length`.** -/
theorem loop0_regs_old (R : Reads) {rs : alloc.vec.Vec (U32 × U8)}
    {ar ar1 : Arena} {st st1 : MState} {ep : U32} {o : Bool} {c0 carry : alloc.vec.Vec (U32 × U8 × U32)}
    {ok1 : Bool}
    (h : certcheck_mach.gc_boundary_loop0 ar st ep o c0 rs 0#usize = ok (ar1, st1, ok1, carry))
    (ba : ar.overflow = false → Below (ar, st)) (no1 : ar1.overflow = false) :
    ∀ r x, RegHolds st1 r x → RegHolds st r x ∨ ar.nodes.val.length ≤ x := by
  let Inv : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize → Prop := fun s =>
    ar.nodes.val.length ≤ s.1.nodes.val.length ∧
    (ar.overflow = true → s.1.overflow = true) ∧
    (s.1.overflow = false → Below (s.1, s.2.1)) ∧
    (s.1.overflow = false → ∀ r x, RegHolds s.2.1 r x → RegHolds st r x ∨ ar.nodes.val.length ≤ x)
  unfold certcheck_mach.gc_boundary_loop0 at h
  have hres := BeamcProofs.Opt.Escape.loop_success (body0 ep rs) Inv
    (fun (y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) =>
      y.1.overflow = false → ∀ r x, RegHolds y.2.1 r x → RegHolds st r x ∨ ar.nodes.val.length ≤ x)
    ?_ ?_ _ _ ⟨Nat.le_refl _, id, ba, fun _ _ _ hr => .inl hr⟩ h
  · exact hres no1
  · rintro ⟨ar', st', o', carry', i⟩ ⟨ar'', st'', o'', carry'', i'⟩ ⟨hlen, hov, ba', hold⟩ step
    dsimp only at hlen hov ba' hold
    unfold body0 certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step
    split at step
    case isFalse => okc step
    split at step
    case isFalse => okc step
    obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok (α := U32 × U8) _ _ _).mp step
    try simp only [bind_ok] at step
    obtain ⟨⟨a, ar2, st2⟩, hs, step⟩ := (bind_eq_ok (α := U32 × Arena × MState) _ _ _).mp step
    try simp only [bind_ok] at step
    obtain ⟨⟨ar3, st3, ok2, c1⟩, hm, step⟩ := (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
    try simp only [bind_ok] at step
    obtain ⟨i2, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
    okc step
    have ss2 := (substS R hs).1
    have g2 : Grows ar' ar2 := ⟨ss2.1.1.1, ss2.1.1.2⟩
    have g23 : Grows ar2 ar'' ∧ st'' = st2 := by
      split at hm
      · have e := Result.ok_injective hm; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -⟩ := e; exact ⟨grows_refl _, rfl⟩
      obtain ⟨b, -, hm⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hm
      obtain ⟨⟨a1, b1, v⟩, hab, hm⟩ := (bind_eq_ok (α := Arena × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hm
      try simp only [bind_ok] at hm
      have e := Result.ok_injective hm; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -⟩ := e
      cases b
      · rw [if_neg (by simp)] at hab
        have e := Result.ok_injective hab; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e; exact ⟨grows_refl _, rfl⟩
      rw [if_pos rfl] at hab
      obtain ⟨bt, -, hab⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hab
      cases bt
      · rw [if_neg (by simp)] at hab
        have e := Result.ok_injective hab; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e; exact ⟨grows_refl _, rfl⟩
      rw [if_pos rfl] at hab
      obtain ⟨⟨v1, ar4⟩, hr, hab⟩ := (bind_eq_ok (α := U32 × Arena) _ _ _).mp hab
      try simp only [bind_ok] at hab
      obtain ⟨⟨b2, v2⟩, -, hab⟩ := (bind_eq_ok (α := Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hab
      try simp only [bind_ok] at hab
      have e := Result.ok_injective hab; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, -⟩ := e; exact ⟨mem_read_grows hr, rfl⟩
    obtain ⟨g3, hest⟩ := g23
    have ss3 : SStep (ar2, st2) (ar'', st'') := by
      rw [hest]; exact sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g3) rfl
    refine ⟨Nat.le_trans hlen (Nat.le_trans g2.1.length_le g3.1.length_le),
      fun ho => g3.2 (g2.2 (hov ho)),
      BeamcProofs.CertCheck.LiveWalk.below_next (BeamcProofs.CertCheck.LiveWalk.below_next ba' ss2) ss3,
      fun no3 r x hrx => ?_⟩
    rw [hest] at hrx
    have no2 : ar2.overflow = false := by cases e : ar2.overflow with | false => rfl | true => rw [g3.2 e] at no3; cases no3
    have no' : ar'.overflow = false := by cases e : ar'.overflow with | false => rfl | true => rw [g2.2 e] at no2; cases no2
    rcases (ss2.2 (ba' no') no2).2.1 r x hrx with hprev | ⟨hge, -⟩
    · exact hold no' r x hprev
    · exact .inr (Nat.le_trans hlen hge)
  · rintro ⟨ar', st', o', c, i⟩ y ⟨_, _, _, hold⟩ step
    unfold body0 certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact hold
    · okc step; exact hold

/-! ## Loop 1: the CSR home slots -/

/-- A carried CSR home `(address, 8, word)`: the address is `r`'s home slot at this collection
(`csr_home_slot`), the reads' memory holds the word there, and the word is the entry-word leaf
`Csr(r)` (the slot still holds `r`'s entry value). -/
def CsrCarry (R : Reads) (ar : Arena) (st : MState) (en : Bool) (e : U32 × U8 × U32) : Prop :=
  e.2.1 = 8#u8 ∧ (∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → R.mem.read64 (ρ e.1.val) = ρ e.2.2.val) ∧
  (∃ r : U32, certcheck_mach.csr_home_slot st r en = ok e.1 ∧ e.1 ≠ ssa_sym.sym.NONE ∧
    (ar.overflow = false → (wArena ar)[e.2.2.val]? = some (.Csr (UScalar.cast .U8 r)))) ∧
  (ar.overflow = false → ar.nodes.val.length ≤ 4294967295 →
    ∃ e' ∈ st.mem.val, e'.2.2 = e.2.2 ∧
      BeamcProofs.CertCheck.MemRead.Same ar e.1 e.2.1 e'.1 e'.2.1)

theorem CsrCarry.mono {R : Reads} {ar ar' : Arena} {st : MState} {en : Bool} {e : U32 × U8 × U32}
    (g : Grows ar ar') (h : CsrCarry R ar st en e) : CsrCarry R ar' st en e := by
  obtain ⟨h8, hrd, ⟨r, hr, hne, hn⟩, hwr⟩ := h
  have ho_back : ar'.overflow = false → ar.overflow = false := fun ho => by
    cases hh : ar.overflow
    · rfl
    · rw [g.2 hh] at ho; cases ho
  refine ⟨h8, fun {_} E ρ φ hc => hrd E ρ φ
    (Coh.back (a := (ar, st)) (b := (ar', st)) (BeamcProofs.CertCheck.Rebuild.step_of_grows g) hc),
    ⟨r, hr, hne, fun ho => BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g.1) (hn (ho_back ho))⟩,
    fun ho hsm =>
      let ⟨e', he', hve, hs⟩ := hwr (ho_back ho) (le_trans g.1.length_le hsm)
      ⟨e', he', hve, same_mono g.1 hs⟩⟩

/-- Loop 1's body. -/
abbrev body1 (st : MState) (en : Bool) (x : Arena × alloc.vec.Vec (U32 × U8 × U32) × Usize) :=
  certcheck_mach.gc_boundary_loop1.body st en x.1 x.2.1 x.2.2

/-- The loop invariant. -/
def Inv1 (R : Reads) (st : MState) (en : Bool) (ar0 : Arena) (c0 : List (U32 × U8 × U32))
    (s : Arena × alloc.vec.Vec (U32 × U8 × U32) × Usize) : Prop :=
  Grows ar0 s.1 ∧ ∀ e ∈ s.2.1.val, e ∈ c0 ∨ CsrCarry R s.1 st en e

set_option maxHeartbeats 3000000 in
theorem loop1_step (R : Reads) {st : MState} {en : Bool} {ar0 : Arena} {c0 : List (U32 × U8 × U32)}
    (s s' : Arena × alloc.vec.Vec (U32 × U8 × U32) × Usize) (inv : Inv1 R st en ar0 c0 s)
    (step : body1 st en s = ok (cont s')) : Inv1 R st en ar0 c0 s' := by
  obtain ⟨ar, carry, h⟩ := s
  obtain ⟨g0, hc⟩ := inv
  dsimp only at g0 hc
  unfold body1 certcheck_mach.gc_boundary_loop1.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  obtain ⟨⟨r, x⟩, hix, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨a, ha, step⟩ := (bind_eq_ok (α := U32) _ _ _).mp step
  obtain ⟨⟨ar1, c1⟩, hb, step⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
  try simp only [bind_ok] at step
  obtain ⟨h1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
  okc step
  split at hb
  · rename_i hane
    have hane' : a ≠ ssa_sym.sym.NONE := by simpa using hane
    obtain ⟨⟨v, ar2⟩, hr, hb⟩ := (bind_eq_ok (α := U32 × Arena) _ _ _).mp hb
    try simp only [bind_ok] at hb
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok (α := U8) _ _ _).mp hb
    obtain ⟨⟨c, ar3⟩, hin, hb⟩ := (bind_eq_ok (α := U32 × Arena) _ _ _).mp hb
    try simp only [bind_ok] at hb
    obtain ⟨v1, hv1, hb⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hb
    have e := Result.ok_injective hb
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have g2 := mem_read_grows hr
    have g3 := intern_grows hin
    have g23 : Grows ar ar3 := ⟨g2.1.trans g3.1, fun h => g3.2 (g2.2 h)⟩
    have hi1' : i1 = UScalar.cast .U8 r := by
      simp only [lift] at hi1; exact (Result.ok_injective hi1).symm
    refine ⟨⟨g0.1.trans g23.1, fun h => g23.2 (g0.2 h)⟩, fun e he => ?_⟩
    split at hv1
    · rename_i hvc
      rw [push_ok _ _ _ hv1] at he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · rcases hc e he with h | h
        · exact .inl h
        · exact .inr (h.mono g23)
      · obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok hin
        refine .inr ⟨rfl, fun {_} E ρ φ hco => ?_, ⟨r, ha, hane', fun ho => ?_⟩, fun ho hsm => ?_⟩
        · have hcn := hnode hco.noOvf
          have hclt := (List.getElem?_eq_some_iff.mp hcn).1
          have hvne : v ≠ ssa_sym.sym.NONE := by
            rw [hvc]
            intro hcN
            have := congrArg UScalar.val hcN
            rw [none_val] at this
            have hsm : ar3.nodes.val.length ≤ 4294967295 := hco.small
            omega
          have hc2 := Coh.back (a := (ar2, st)) (b := (ar3, st))
            (BeamcProofs.CertCheck.Rebuild.step_of_grows g3) hco
          have := mem_read_word R hr hvne rfl E ρ φ hc2
          rw [← hvc]; exact this
        · have := BeamcProofs.CertCheck.Rebuild.w_plain (hnode ho) rfl
          rw [hi1'] at this; exact this
        · have ho2 : ar2.overflow = false := by
            cases hh : ar2.overflow
            · rfl
            · rw [g3.2 hh] at ho; cases ho
          have hcn := hnode ho
          have hclt := (List.getElem?_eq_some_iff.mp hcn).1
          have hvne : v ≠ ssa_sym.sym.NONE := by
            rw [hvc]
            intro hcN
            have := congrArg UScalar.val hcN
            rw [none_val] at this
            dsimp only at hsm
            omega
          rcases mem_read_origin_same hr hvne ho2 with ⟨e', he', hve, hs⟩ | ⟨nd, hnd, hndc⟩
          · exact ⟨e', he', by rw [← hvc]; exact hve, same_mono g23.1 hs⟩
          · have h3 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g3.1 hnd
            rw [hvc, hcn] at h3
            cases Option.some.inj h3
            rcases hndc with ⟨_, _, hh⟩ | ⟨_, _, _, hh⟩ <;> cases hh
    · okc hv1
      rcases hc e he with h | h
      · exact .inl h
      · exact .inr (h.mono g23)
  · have e := Result.ok_injective hb
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨g0, hc⟩

/-- **Loop 1's result**: the arena grows, the state's fields pass through, and every word it adds
to the carry is a `CsrCarry`. -/
theorem loop1_spec (R : Reads) {st : MState} {en : Bool} {ar ar2 : Arena}
    {carry carry1 : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {i : U32} {v1 : alloc.vec.Vec (U32 × U8 × U32)} {i1 : U32}
    {v2 : alloc.vec.Vec (U32 × U32)} {i2 i3 : I64} {v3 : alloc.vec.Vec U32} {v4 rv : alloc.vec.Vec Bool}
    {v5 : alloc.vec.Vec (U32 × U64)} {v6 : alloc.vec.Vec (U32 × I64)} {i4 i5 : U32} {i6 : I64}
    {v7 : alloc.vec.Vec (U32 × U32)} {i7 : Usize} {mvd : alloc.vec.Vec (U32 × U32 × U32)}
    {pst : alloc.vec.Vec certcheck_mach.Past}
    (h : certcheck_mach.gc_boundary_loop1 ar st en carry 0#usize =
      ok (ar2, v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, carry1)) :
    Grows ar ar2 ∧ v = st.regs ∧ i = st.flags ∧ v1 = st.mem ∧ i1 = st.epoch ∧ v2 = st.epoch_regs ∧
      i2 = st.stack_lo ∧ i3 = st.stack_hi ∧ v3 = st.terms ∧ v4 = st.unboxed ∧ rv = st.raw ∧ v5 = st.tags ∧
      v6 = st.sizes ∧ i4 = st.heap_reg ∧ i5 = st.heap0 ∧ i6 = st.room ∧ v7 = st.csr_homes ∧
      i7 = st.mem_facts ∧ mvd = st.moved ∧ pst = st.past ∧ ∀ e ∈ carry1.val, e ∈ carry.val ∨ CsrCarry R ar2 st en e := by
  unfold certcheck_mach.gc_boundary_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success (body1 st en) (Inv1 R st en ar carry.val)
    (fun (y : Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 ×
        alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool ×
        alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 ×
        alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) ×
        alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec (U32 × U8 × U32)) =>
      Grows ar y.1 ∧ y.2.1 = st.regs ∧ y.2.2.1 = st.flags ∧ y.2.2.2.1 = st.mem ∧
      y.2.2.2.2.1 = st.epoch ∧ y.2.2.2.2.2.1 = st.epoch_regs ∧ y.2.2.2.2.2.2.1 = st.stack_lo ∧
      y.2.2.2.2.2.2.2.1 = st.stack_hi ∧ y.2.2.2.2.2.2.2.2.1 = st.terms ∧
      y.2.2.2.2.2.2.2.2.2.1 = st.unboxed ∧ y.2.2.2.2.2.2.2.2.2.2.1 = st.raw ∧
      y.2.2.2.2.2.2.2.2.2.2.2.1 = st.tags ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.sizes ∧ y.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap_reg ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap0 ∧ y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.room ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.csr_homes ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.mem_facts ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.moved ∧
      y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.past ∧
      ∀ e ∈ y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val, e ∈ carry.val ∨ CsrCarry R y.1 st en e)
    (fun s s' inv step => loop1_step R s s' inv step) ?_ _ _
    ⟨grows_refl _, fun e he => .inl he⟩ h
  rintro ⟨ar', c, hh⟩ y ⟨g, hc⟩ step
  unfold body1 certcheck_mach.gc_boundary_loop1.body at step
  try dsimp only at step g hc
  split at step
  · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
    okc step
  · okc step
    exact ⟨g, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩

/-- The record at a collection's end writes only `moved` and `past`. -/
theorem record_moved_eq {st st' : MState} {c : certcheck_mach.Past} {roots : Slice Loc} {old : Slice (U32 × U32)}
    (h : certcheck_mach.record_moved st c roots old = ok st') :
    ∃ Mv Pa, st' = { st with moved := Mv, past := Pa } := by
  unfold certcheck_mach.record_moved at h
  obtain ⟨P, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨M, -, h⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨M, P, (Result.ok_injective h).symm⟩

end BeamcProofs.CertCheck.ApplyGcMem
