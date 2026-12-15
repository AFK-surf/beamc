import BeamcProofs.CertCheck.WalkGcStep

/-!
# A collecting barrier keeps `CohAt` (`cohAt_barrierState`, rule 6)

The state `finish_barrier` leaves after a collecting barrier (P1's `feat/p1-barrier-epoch`:
flags unknown after the call, the new epoch's `epoch_regs` taken after the results are bound,
every register — written or not — through `barrier_gc`'s keep-or-`Fresh` rule) has the shape of
`apply_gc`'s collected state `gcState`, with two differences:

* a register the barrier writes holds the barrier's result (a shared `Fresh` node), or a new
  `Fresh` (a clobber) — not a register of the base state; `reg_set` may add a register;
* the results are recorded as terms (`st.terms.push`), besides the held terms the filter kept.

`cohAt_gcState_gen` is `WalkGcStep.cohAt_gcState` with these two cases admitted: each final
register is a `RegOK` image of a base register or a new `Fresh`, each term a held base term or a
new `Fresh`. The proof is `cohAt_gcState`'s with the new `Fresh` cases (they are `Cls`, and the
register clause takes them through the machine's `fv`, as a freshened register).

What the call and its collection did on the machine is `GcMach` at the barrier's safepoint
(`roots`) with `kept` the registers the callee preserves (the ABI's callee-saved registers the
step does not write) — the machine premise of rule 6 (V2 / E2, `MachEv` at the call).

The unfolding of `finish_barrier`'s Aeneas code to `cohAt_gcState_gen`'s premises waits for the
integrated extraction (R3) that carries both `barrier_gc` and LV's Zones `Coh`.
-/

namespace BeamcProofs.CertCheck.WalkBarrier

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Keep Held Stable.down stable_leaf)
open BeamcProofs.CertCheck.ApplyGcMem
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

variable {lits : certcheck_word.Lits}

/-- A new `Fresh` node of the collected arena. -/
def NewFreshNode (ar1 ar2 : Arena) (x : U32) : Prop :=
  ar1.nodes.val.length ≤ x.val ∧ ∃ k, ar2.nodes.val[x.val]? = some (.Fresh k)

theorem cls_newFresh {ar1 ar2 : Arena} {x : U32} (h : NewFreshNode ar1 ar2 x) : Cls ar1 ar2 x.val := by
  obtain ⟨-, k, hk⟩ := h
  exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl,
    .inr ⟨k, rfl⟩⟩

/-- A barrier result's node in the collected arena: a new `Fresh` (an unpaired barrier, a clobber)
or a value node (a paired barrier's `Val(dst)`, interned by `paired_results` before the walk). -/
def ResNode (ar1 ar2 : Arena) (x : U32) : Prop :=
  NewFreshNode ar1 ar2 x ∨ ∃ w, (wArena ar2)[x.val]? = some w ∧ isValueNode w = true

theorem cls_res {ar1 ar2 : Arena} {x : U32} (h : ResNode ar1 ar2 x) : Cls ar1 ar2 x.val := by
  rcases h with h | ⟨w, hw, hv⟩
  · exact cls_newFresh h
  · exact .inr ⟨w, hw, .inl hv⟩

set_option maxHeartbeats 3000000 in
/-- **`cohAt_gcState` with written registers and recorded results.** Each final register is the
`RegOK` image of a base register or a new `Fresh` (a barrier result or clobber); each term is a
held base term or a barrier result (`ResNode`: a new `Fresh`, or a paired barrier's value node,
whose word the machine premise `GcMach` gives through `rMoved` / `liveV`). -/
theorem cohAt_gcState_gen (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    (c : CohAt Zn R lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots kept)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e)
    (g12 : ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f))
    (hreg : ∀ e ∈ v.val, (∃ e0 ∈ st1.regs.val, RegOK ar1 ar2 roots kept true e0 e) ∨
      ResNode ar1 ar2 e.2)
    (hG : ∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ Held ar2 v.val carry.val e) ∨ ResNode ar1 ar2 e)
    (her : er.val = v.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (mach : GcMach Zn Zn' R R' lits roots kept ar1 st1 ar2 (gcState st1 v carry ep er T G Z)) :
    CohAt Zn' R' lits (ar2, gcState st1 v carry ep er T G Z) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll⟩ := c
  obtain ⟨wf, fu, no, sm⟩ := fa
  obtain ⟨pre, -, nf0⟩ := g12
  have nf := nf0 no
  obtain ⟨E0, fv, live', ag, opq0, hfv, hval, rKept, rImm, rMoved, liveV, memEnv, mem, region, kept',
    litsLive⟩ := mach E ρ φ hc opq
  set st' := gcState st1 v carry ep er T G Z
  have regCls : ∀ e ∈ v.val, Cls ar1 ar2 e.2.val := fun e he => by
    rcases hreg e he with ⟨e0, -, hok⟩ | hf
    · exact cls_reg pre wf nf hok no
    · exact cls_res hf
  have heldCls : ∀ x, Held ar2 v.val carry.val x → Cls ar1 ar2 x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).2
    · exact cls_stable pre wf nf hs
  have nodeCls : ∀ x, StateNode st' x → Cls ar1 ar2 x := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).1
    · exact (cls_carry pre (hcar e he)).2
    · exact heldCls _ (hG e he).2
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regCls e he'
    · rcases hT t ht with ⟨-, hh⟩ | hf
      · exact heldCls _ hh
      · exact cls_res hf
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar1) x ∧ R'.reg r = R.reg r ∧ RegHolds st1 r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar2)[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) := by
    rintro r x ⟨e, he, rfl, rfl⟩
    rcases hreg e he with ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ | ⟨-, k, hk⟩ | ⟨w, hw, hv⟩
    · have hb : e0.2.val < ar1.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
      have hx : e.2.val < (wArena ar1).length := by rw [h2]; simpa [wArena] using hb
      have hold : RegHolds st1 e.1.val e.2.val := ⟨e0, he0, by rw [h1], by rw [h2]⟩
      rcases hk rfl with ⟨-, w, hw, hv⟩ | ⟨hr, cc, hcc, himm⟩ | ⟨hk, hs⟩
      · exact .inr ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm cc) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pre) hx]; exact hcc
        exact .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e he hr ⟨cc, hcc1, himm⟩, hold⟩
      · exact .inl ⟨Stable.down (wArena_prefix pre) wf hx hs, rKept e.1 hk, hold⟩
    · obtain ⟨-, k, hk⟩ := hf no
      have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩
    · have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩
    · exact .inr ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩
  -- the cover
  have live : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st' x → Stable (wArena ar1) x ∨
      ∃ w, (wArena ar2)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ ∃ k, w = .Fresh k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x hx with hs | ⟨w, hw, hv | hk⟩
      · exact .inl hs
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr hk⟩
    · exact absurd rfl hne
  exact BeamcProofs.CertCheck.WalkGc.cohAt_collect hc pre wf fu no sm E0 ag opq0 fv live' hfv hval
    regs rfl memEnv (fun e he => ⟨carry8 w8 (hcar e he), mem e he⟩) region sia live lb lt kept'
    litsLive

/-- `cohAt_gcState` is the case with no written register and no recorded result. -/
example (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    (c : CohAt Zn R lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots kept)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e)
    (g12 : ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f))
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 roots kept true st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, e ∈ st1.terms.val ∧ Held ar2 v.val carry.val e)
    (her : er.val = v.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (mach : GcMach Zn Zn' R R' lits roots kept ar1 st1 ar2 (gcState st1 v carry ep er T G Z)) :
    CohAt Zn' R' lits (ar2, gcState st1 v carry ep er T G Z) :=
  cohAt_gcState_gen R R' c fa w8 hcar g12 (fun e he => .inl (regOK_of_mem hlen hreg he)) hG
    (fun e he => .inl (hT e he)) her sia mach

end BeamcProofs.CertCheck.WalkBarrier
