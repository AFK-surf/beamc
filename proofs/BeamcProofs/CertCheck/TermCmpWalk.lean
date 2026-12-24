/-
**CMPMEM-COH at a substitution** (P1, prophecy form, 12-17; lead's ruling 12-16 21:00, option 2).

The walk's `CohAt` fixes the environment's comparison memories to the path's prophecy `cm`
(`CMPMEM-PROPHECY`, the start condition: `cm e n` is the memory of the path's point with epoch `e`
and `n` writes) and keeps L1's `TermCmpVal` for every node (`CmpInv`). A substitution records
nothing: at the point where `subst` resolves a segment comparison into the path code `(e, n)` of the
current epoch and writes, the prophecy's entry is that point's memory (`CmpProphecyAt`, what
`HoldsM.mem` says the point's memory is), so the node's word is the comparison the runtime makes
there (`cohAt_termCmp_at`).

Nodes earlier paths left in the shared arena need no history: the path's start evaluates the whole
arena under `cm` (`TermCmpCoh.cmpInv_whole`); a node whose slot this path never reaches is never
read by this path's decisions (`TERMCMP-PROVENANCE`, "on this path").
-/
import BeamcProofs.CertCheck.Walk

namespace BeamcProofs.CertCheck.TermCmpWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.TermCmpCoh
open BeamcProofs.RouteB.E2.TermCmp
open BeamcProofs.Sim (Memory)

/-- **`CMPMEM-PROPHECY` at a point** (proved on the followed run: `FollowRun.runStat_self`): the
path's prophecy at the current epoch and number of writes is the point's memory `R.mem`. It holds at every point of
the path when the start takes `cm e n` to be the run's memory at the point with epoch `e` and `n`
writes: within an epoch the writes only grow, so two points with the same `(e, n)` have the same
writes and the same memory (`HoldsM.mem`). -/
def CmpProphecyAt (cm : Nat → Nat → Option Memory) (R : Reads) (st : MState) : Prop :=
  cm st.epoch.val st.mem.val.length = some R.mem

/-- **`CMPMEM-PROPHECY` over a path** (the start condition's Lean form; proved on the followed run): at every
point `j ≤ i` of the walk (`R j` its reads, `st j` its checker state), the prophecy at the point's
slot is the point's memory. The decision's consumer reads it at the earlier point of the
substitution whose result it decides on. -/
def CmpProphecy (cm : Nat → Nat → Option Memory) (R : Nat → Reads) (st : Nat → MState) (i : Nat) :
    Prop :=
  ∀ j ≤ i, CmpProphecyAt cm (R j) (st j)

/-- **`TERMCMP-PROVENANCE` at one substitution** (named premise, OPEN, P1): a path-code node the
substitution adds or reuses for its result is at the current slot `(epoch, writes so far)`
(`certcheck_mach.rs:644-653`: `subst` makes one only from a segment's term comparison, with
`st.epoch` and `st.mem.len()`; segments carry no path code, `opt_verify/seg.rs` `mach_tree_ok` /
`term_cmp_write_ok`). -/
def SubstProvenance (st : MState) (A : WArena) (r : Nat) : Prop :=
  ∀ (k a b : U32) (e n x : Nat), A[r]? = some (WNode.Opaque k a b) → u k = termCmpCode e n x →
    x < 2 → e < termCmpEpochs → n < termCmpWrites → e = st.epoch.val ∧ n = st.mem.val.length

/-- **A comparison resolved at a point has the runtime's word there**: at a `CohAt` state whose
point satisfies the prophecy, a path-code node of the current slot (the result of a `subst` there,
`SubstProvenance`) has the comparison word of the point's memory and its operands' words. -/
theorem cohAt_termCmp_at {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option Memory}
    {ma : Nat → Option Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar : Arena} {st : MState} (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (hp : CmpProphecyAt cm R st)
    {r : Nat} (prov : SubstProvenance st (wArena ar) r) :
    ∃ E ρ φ, Coh Zn R ar st E ρ φ ∧ E.cmpMem = cm ∧
      ∀ (k a b : U32) (e n x : Nat), (wArena ar)[r]? = some (WNode.Opaque k a b) →
        u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
        ρ r = E.termCmpWord (BitVec.ofNat 64 x) R.mem (ρ (u a)) (ρ (u b)) := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, ci, ecm, -, -, -⟩ := c
  refine ⟨E, ρ, φ, hc, ecm, fun k a b e n x hn hk hx he hw => ?_⟩
  obtain ⟨rfl, rfl⟩ := prov k a b e n x hn hk hx he hw
  exact ci.1 r k a b _ _ x R.mem hn hk hx he hw (by rw [ecm]; exact hp)

/-- The prophecy at a point is the memory `HoldsM.mem` gives there: the epoch's entry memory with
the epoch's writes (a check the walk's caller makes from the run). -/
theorem cmpProphecyAt_of_mem {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena}
    {st : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {cm : Nat → Nat → Option Memory} (hc : Coh Zn R ar st E ρ φ) {M0 : Memory}
    (hM0 : E.memAt st.epoch.val = some M0)
    (h : cm st.epoch.val st.mem.val.length = some (applyWrites ρ M0 st.mem.val)) :
    CmpProphecyAt cm R st := by
  obtain ⟨M1, h1, hR⟩ := hc.hm.mem
  rw [hM0] at h1; cases h1
  unfold CmpProphecyAt; rw [hR]; exact h

/-- **A register's node is forced** at a `CohAt` state: every coherent valuation gives it the
register's word (`HoldsM.regs`). The composer pins a `CallRt BifCmp`'s argument nodes this way at
the call (`TERMCMP-OPERAND-WORDS`). -/
theorem forced_reg {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option Memory}
    {ma : Nat → Option Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {ar : Arena} {st : MState}
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) {r x : Nat} (h : RegHolds st r x) :
    Forced Zn R (ar, st) x (R.reg r) :=
  ⟨c.1.2.1 r x h, fun _ ρ _ hc => (hc.hm.regs r x h).symm⟩

/-- **The decision's side of a resolved comparison** (`TERMCMP-OPERAND-WORDS` + CMPMEM-COH): at a
`CohAt` state whose pins give the operand nodes `a`, `b` the call's argument words `wa`, `wb`, a
path-code node `TermCmp(x, a, b, e, n)` whose slot's prophecy is `M` has the word
`termCmpWord x M wa wb`, the operands have the pinned words, and the environment's comparison
memories are `cm`: the inputs of `termCmp_row_carry` (with `ha` / `hb` by `ρ (u a) = wa`) and
`term_cmp_path_sound`. -/
theorem cohAt_termCmp_dec {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option Memory}
    {ma : Nat → Option Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAt Zn R hv cm ma vn pin lits a) {i : Nat} {k ka kb : U32} {e n x : Nat} {M : Memory}
    {wa wb : BitVec 64} (hn : (wArena a.1)[i]? = some (WNode.Opaque k ka kb))
    (hk : u k = termCmpCode e n x) (hx : x < 2) (he : e < termCmpEpochs) (hw : n < termCmpWrites)
    (hM : cm e n = some M) (pa : pin (u ka) = some wa) (pb : pin (u kb) = some wb) :
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ E.cmpMem = cm ∧ ρ (u ka) = wa ∧ ρ (u kb) = wb ∧
      E.cmpMem e n = some M ∧ TermCmpVal (wArena a.1) E ρ ∧
      ρ i = E.termCmpWord (BitVec.ofNat 64 x) M wa wb := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, ci, ecm, -, -, pn⟩ := c
  have ha := (pn _ _ pa).2
  have hb := (pn _ _ pb).2
  have hM' : E.cmpMem e n = some M := by rw [ecm]; exact hM
  refine ⟨E, ρ, φ, hc, ecm, ha, hb, hM', ci.1, ?_⟩
  rw [ci.1 i k ka kb e n x M hn hk hx he hw hM', ha, hb]

end BeamcProofs.CertCheck.TermCmpWalk
