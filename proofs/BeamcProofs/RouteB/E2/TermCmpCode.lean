import BeamcProofs.RouteB.Checker.MachInv

/-!
# W_TERM_CMP's path codes and `TermCmpVal` (L1, #1787; split out by P1 12-17 for CMPMEM-COH)

The codes of `certcheck_mach.rs` and the path form's word property, without the runtime rows
(`RouteB/E2/TermCmp.lean`), so the walk's invariant (`CertCheck.Walk.CohAt`) can name them.
-/

namespace BeamcProofs.RouteB.E2.TermCmp

open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv

/-! ## The codes -/

/-- `certcheck_mach::OPQ_TERM_CMP`: the path form's base code. -/
def opqTermCmp : Nat := 2097152000

/-- `certcheck_mach::TERM_CMP_WRITES`. -/
def termCmpWrites : Nat := 65536

/-- `certcheck_mach::TERM_CMP_EPOCHS`. -/
def termCmpEpochs : Nat := 512

/-- The path form's code for `TermCmp(x, a, b, e, n)`. -/
def termCmpCode (e n x : Nat) : Nat := opqTermCmp + 2 * (e * termCmpWrites + n) + x

theorem opqTermCmpSeg_eq :
    opqTermCmpSeg = BeamcCore.CertCheck.certcheck_mach.OPQ_TERM_CMP_SEG.val := by
  simp [opqTermCmpSeg, BeamcCore.CertCheck.certcheck_mach.OPQ_TERM_CMP_SEG]

theorem opqTermCmp_eq : opqTermCmp = BeamcCore.CertCheck.certcheck_mach.OPQ_TERM_CMP.val := by
  simp [opqTermCmp, BeamcCore.CertCheck.certcheck_mach.OPQ_TERM_CMP]

theorem termCmpWrites_eq :
    termCmpWrites = BeamcCore.CertCheck.certcheck_mach.TERM_CMP_WRITES.val := by
  simp [termCmpWrites, BeamcCore.CertCheck.certcheck_mach.TERM_CMP_WRITES]

theorem termCmpEpochs_eq :
    termCmpEpochs = BeamcCore.CertCheck.certcheck_mach.TERM_CMP_EPOCHS.val := by
  simp [termCmpEpochs, BeamcCore.CertCheck.certcheck_mach.TERM_CMP_EPOCHS]

theorem isTermCmpSeg_of {k x : Nat} (hk : k = opqTermCmpSeg + x) (hx : x < 2) :
    isTermCmpSeg k = true := by
  subst hk
  unfold isTermCmpSeg
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp

/-- `exact ≠ 0` for the flag value `x < 2` as a word. -/
theorem decide_ofNat_ne {x : Nat} (hx : x < 2) :
    decide (BitVec.ofNat 64 x ≠ 0) = decide (x ≠ 0) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> decide


/-! ## The path form (AX_TERMCMP, `PathVal.termCmp`) -/

/-- **`PathVal.termCmp`**: a resolved term comparison `TermCmp(x, a, b, e, n)` has the word
`termCmpWord x` of its slot's memory (`E.cmpMem e n`) and its operands' words, in the heap view its
epoch opened with (`E.memAt.view e`; a non-collecting barrier's new terms grow the view, and the
nodes of the epochs before keep theirs). The walk establishes it
when `subst` resolves a segment node, because then `E.cmpMem e n` is the step's memory (P1,
`CMPMEM-COH`), and keeps it afterwards. -/
def TermCmpVal (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∀ i (k a b : Aeneas.Std.U32) e n x, A[i]? = some (.Opaque k a b) →
    u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
    ρ i = E.termCmpWord (E.memAt.view e) (BitVec.ofNat 64 x) (E.slotMem e n) (ρ (u a)) (ρ (u b))

/-- `TermCmpVal` at a slot whose memory is known. -/
theorem TermCmpVal.slot {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (tv : TermCmpVal A E ρ)
    {i : Nat} {k a b : Aeneas.Std.U32} {e n x : Nat} {M : BeamcProofs.Sim.Memory}
    (hn : A[i]? = some (.Opaque k a b)) (hk : u k = termCmpCode e n x) (hx : x < 2)
    (he : e < termCmpEpochs) (hw : n < termCmpWrites) (hM : E.cmpMem e n = some M) :
    ρ i = E.termCmpWord (E.memAt.view e) (BitVec.ofNat 64 x) M (ρ (u a)) (ρ (u b)) := by
  rw [tv i k a b e n x hn hk hx he hw]
  unfold WEnv.slotMem
  rw [hM]
  rfl

end BeamcProofs.RouteB.E2.TermCmp
