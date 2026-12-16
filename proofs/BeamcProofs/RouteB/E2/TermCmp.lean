import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.Sim.ReprRules.TermCmp
import BeamcProofs.Sim.MachEv

/-!
# W_TERM_CMP's word layer: the `TermCmp` nodes and R-RT-BifCmp (L1; AX_TERMCMP, E2 T13)

`CallRt BifCmp` writes `cret := TermCmp`. The node has two forms:

* **Segment form.** `Opaque(OPQ_TERM_CMP_SEG + x, a, b)`, where `x ∈ {0, 1}` is `exact`. It denotes
  `E.termCmpWord x mem wa wb` at the reads of its step (`MachInv.evalNode`; `termCmpSeg_evalW`).
* **Path form.** `subst` resolves the segment form at epoch `e`, after the epoch's first `n`
  writes, to `Opaque(OPQ_TERM_CMP + 2 (e · TERM_CMP_WRITES + n) + x, a', b')` (`certcheck_mach.rs`
  `subst`). Its word is `E.termCmpWord x M (ρ a') (ρ b')`, where `M = E.cmpMem e n` is that
  epoch's entry memory with those `n` writes applied. This is `TermCmpVal`, a predicate beside
  `PathVal` that the walk carries in `CohAt` (P1, `CMPMEM-COH`).

The runtime fixes the word (#1762, `Runtime.termCmpWord`, R-RT-BifCmp deterministic):

* `bifCmp_cret_word` (T13's `cret`): after the call, the return register holds the segment node's
  word. This needs the walk's environment to take the runtime's function (`E.termCmpWord =
  runtime.termCmpWord`).
* `bifCmp_at`: the row's sign facts about that word (`BifCmpResult`).
* `term_cmp_path_sound` (AX_TERMCMP): a W_TERM_CMP decision on a path node is the source
  comparison, given the facts `bifCmp_at` gives for the node's word.

`CallRt BifCmp` becomes a non-collecting barrier (`BIFCMP-FLOAT-NOT-BARRIER`, RULES.md). The
T13 barrier lemma then also has to establish `bifCmp_cret_word`'s premise `h` (the row's
`RowSem.termCmp`) from the OSBODY row's `RowSat`. The environment premises are `TERMCMP-ENV-WORD` (`hE`) and
`TERMCMP-OPQ-FREE` (`opaqueOp` is `none` on the term-comparison codes); carrying `bifCmp_at`'s fact to the
decision is `TERMCMP-ROW-CARRY`.
-/

namespace BeamcProofs.RouteB.E2.TermCmp

open BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Sim.ReprRules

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

/-! ## The segment form -/

/-- **The segment form's word**: `termCmpWord x` of the step's memory and the operands' words. -/
theorem termCmpSeg_evalW {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads} {i : Nat}
    {k a b : Aeneas.Std.U32} {x : Nat} (hn : A[i]? = some (.Opaque k a b))
    (hk : u k = opqTermCmpSeg + x) (hx : x < 2) (f : Nat) :
    evalW A E ρ R (f + 1) i =
      E.termCmpWord (BitVec.ofNat 64 x) R.mem (evalW A E ρ R f (u a)) (evalW A E ρ R f (u b)) := by
  show evalNode A E ρ R (fun j => evalW A E ρ R f j) i A[i]? = _
  rw [hn]
  simp only [evalNode, isTermCmpSeg_of hk hx, if_true]
  rw [show u k - opqTermCmpSeg = x by omega]

/-! ## The row (R-RT-BifCmp, #1762) -/

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace} {w₁ : W}

/-- The row's word: `retReg = runtime.termCmpWord (arg 3) mem (arg 1) (arg 2)`. -/
theorem bifCmp_ret (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s') :
    s'.m.regs arch.retReg =
      runtime.termCmpWord (arch.arg s.m 3) s.m.mem (arch.arg s.m 1) (arch.arg s.m 2) :=
  h.2.2.1

/-- **T13, `cret`'s word**: after the call, the return register holds the word of the segment
form `Opaque(OPQ_TERM_CMP_SEG + x, a, b)` at the reads before the call. The premises:
- `hE`: the walk's environment takes the runtime's function;
- `ha`, `hb`: the operand nodes' words are arguments 1 and 2 (the producer reads them with `reg`);
- `h3`: argument 3 is the constant `x` the producer found (`const_before`). -/
theorem bifCmp_cret_word {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {i : Nat}
    {k a b : Aeneas.Std.U32} {x : Nat} (hn : A[i]? = some (.Opaque k a b))
    (hk : u k = opqTermCmpSeg + x) (hx : x < 2)
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (hE : E.termCmpWord = runtime.termCmpWord)
    (ha : evalW A E ρ (Reads.ofState s.m) i (u a) = arch.arg s.m 1)
    (hb : evalW A E ρ (Reads.ofState s.m) i (u b) = arch.arg s.m 2)
    (h3 : arch.arg s.m 3 = BitVec.ofNat 64 x) :
    s'.m.regs arch.retReg = evalW A E ρ (Reads.ofState s.m) (i + 1) i := by
  rw [termCmpSeg_evalW hn hk hx, ha, hb, hE, bifCmp_ret h, h3]
  rfl

/-- **The row's facts about `cret`'s word** (what the walk records at the call, for
`term_cmp_path_sound`). The operands represent two terms in the call's heap view, and the result
word `termCmpWord x mem wa wb` has their term order (`exact = 0`) or `=:=` (`exact ≠ 0`) as its
sign. This holds for every name list that agrees with the linked atom table. -/
theorem bifCmp_at {x : Nat} (hx : x < 2)
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (h3 : arch.arg s.m 3 = BitVec.ofNat 64 x)
    (names : List String) (hn : ∀ i n, names[i]? = some n → n = prog.atomName i) :
    ∃ va vb, FullRepr (MachEv.heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (MachEv.heapView arch prog s) (arch.arg s.m 2) vb ∧
      BifCmpResult names (decide (x ≠ 0)) va vb
        (runtime.termCmpWord (BitVec.ofNat 64 x) s.m.mem (arch.arg s.m 1) (arch.arg s.m 2)) := by
  obtain ⟨va, vb, ra, rb, r⟩ := bifCmpResult_of_termCmp h names hn
  rw [bifCmp_ret h, h3, decide_ofNat_ne hx] at r
  exact ⟨va, vb, ra, rb, r⟩

/-! ## The path form (AX_TERMCMP, `TermCmpVal`) -/

/-- **`TermCmpVal`**: a resolved term comparison `TermCmp(x, a, b, e, n)` has the word
`termCmpWord x` of the memory `E.cmpMem e n` and its operands' words. The walk establishes it
when `subst` resolves a segment node, because then `E.cmpMem e n` is the step's memory (P1,
`CMPMEM-COH`), and keeps it afterwards. -/
def TermCmpVal (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∀ i (k a b : Aeneas.Std.U32) e n x M, A[i]? = some (.Opaque k a b) →
    u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
    E.cmpMem e n = some M →
    ρ i = E.termCmpWord (BitVec.ofNat 64 x) M (ρ (u a)) (ρ (u b))

/-- **AX_TERMCMP**: W_TERM_CMP's decision on a resolved term comparison is the source
comparison. The premise `row` is what `bifCmp_at` gives at the call: the result word's sign
facts for the two terms the operands represent. Then whenever the source comparison of those
terms has a result, it is the decision on the node's word (`term_cmp_sound`). -/
theorem term_cmp_path_sound {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    (tv : TermCmpVal A E ρ) {i : Nat} {k a b : Aeneas.Std.U32} {e n x : Nat} {M : Memory}
    (hn : A[i]? = some (.Opaque k a b)) (hk : u k = termCmpCode e n x) (hx : x < 2)
    (he : e < termCmpEpochs) (hw : n < termCmpWrites) (hM : E.cmpMem e n = some M)
    {names : List String} {op : FullSsa.ExtCmp} {va vb : FullVal} {bo : Bool}
    (row : BifCmpResult names (decide (x ≠ 0)) va vb
      (E.termCmpWord (BitVec.ofNat 64 x) M (ρ (u a)) (ρ (u b))))
    (hex : cmpExact op = decide (x ≠ 0)) (hr : FullSsa.ExtCmp.result names va vb op = some bo) :
    bo = termCmpDecision op (ρ i) := by
  rw [tv i k a b e n x M hn hk hx he hw hM]
  rw [← hex] at row
  exact term_cmp_sound row hr

end BeamcProofs.RouteB.E2.TermCmp
