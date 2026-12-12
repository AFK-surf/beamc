import BeamcProofs.Opt.FullPassSound.Bsm

/-!
# Route B cut invariants (G2): the match context `bsm` hoists

`bsm` moves the loop header `H`'s `BsStartMatch(C)` to the end of each predecessor whose edge
does not already pass a match context (`opt/bsm.rs`; `BsmRefinement.InsertedAt.actual`). In
`H`, only `RedsCheck` / `Line` may precede the start (`bsm.rs` `header_start`), and neither
touches the process heap.

Match contexts live in `process.heap`; `bsStartMatch` on a bitstring pushes `⟨slice, 0⟩` and
returns its address `heap.size`, on a live context returns it unchanged
(`Spec/FullPrim.lean`). So at the cut `H_g ↔ H_f`, for the header parameter `C`, the two runs
are related in one of two ways (`MatchCtxRel`):

* **(a) started**: `f` passes a live context; `g` holds the same value, the processes are equal.
* **(b) pending**: `f` passes a bitstring; `g` has already started on it, so its process is
  `f`'s with that one context pushed, and `g`'s `C` is its address `pF.heap.size`.

`f`'s first heap step in `H` is its own start (`matchCtx_barrier`): it yields `g`'s value and
`g`'s process, closing (b) into equality, which the segment engine takes as an `f`-side
stutter at the segment start. On the failure arm the input is neither, and `g`'s start at the
predecessor evaluates on the same input and the same process as `f`'s start at `H` (no heap
step in between), so both fail alike.
-/

namespace BeamcProofs.RouteB.Cut

open Spec FullMachine
open BeamcProofs.Opt.FullPassSound.Bsm

variable {World : Type}

/-- The cut relation on the hoisted header parameter `C`: `f`'s value `vf` in process `pF`,
`g`'s value `vg` in process `pG`. -/
def MatchCtxRel (pF pG : Process World) (vf vg : FullVal) : Prop :=
  (pG = pF ∧ vg = vf ∧ ∃ a, vf = .matchCtx a ∧ pF.heap[a]?.isSome = true) ∨
  (∃ slice, vf = .bitstring slice ∧ vg = .matchCtx pF.heap.size ∧
    pG = { pF with heap := pF.heap.push ⟨slice, 0⟩ })

/-- The process relation a cut invariant carries: equality, or the one pending start of the
hoisted parameter. -/
def ProcRel (pF pG : Process World) (pending : Option (FullVal × FullVal)) : Prop :=
  match pending with
  | none => pG = pF
  | some (vf, vg) => MatchCtxRel pF pG vf vg

/-- `g`'s hoisted start at the end of the predecessor, from equal processes, establishes the
cut relation for `C` (`f` has not started yet). -/
theorem hoisted_start_rel (runtime : Runtime World) (caller : Nat) {p p' : Process World}
    {v v' : FullVal} {tr : Trace}
    (started : Prim.eval runtime caller p .bsStartMatch [v] = .values [v'] p' tr) :
    MatchCtxRel p p' v v' := by
  cases v with
  | bitstring slice =>
    rw [start_on_bitstring] at started
    simp only [PrimOutcome.values.injEq, List.cons.injEq, and_true] at started
    obtain ⟨rfl, rfl, -⟩ := started
    exact .inr ⟨slice, rfl, rfl, rfl⟩
  | matchCtx a =>
    cases lookup : p.heap[a]? with
    | none =>
      -- `getCtx` and `FullPrim`'s `badarg` are private; the unfolding is by definitional equality.
      have key : Prim.eval runtime caller p .bsStartMatch [.matchCtx a] =
          if (p.heap[a]?.map (a, ·)).isSome then PrimOutcome.values [.matchCtx a] p
          else PrimOutcome.failed FullMachine.badarg p := rfl
      rw [key, lookup] at started
      simp at started
    | some ctx =>
      have live : p.heap[a]?.isSome = true := by simp [lookup]
      rw [start_reuses_context runtime caller p a live] at started
      simp only [PrimOutcome.values.injEq, List.cons.injEq, and_true] at started
      obtain ⟨rfl, rfl, -⟩ := started
      exact .inl ⟨rfl, rfl, a, rfl, live⟩
  | _ =>
    change PrimOutcome.failed _ _ _ = _ at started
    cases started

/-- **Barrier**: `f`'s start at `H` on its value of `C` produces `g`'s value of `C` and `g`'s
process; the relation closes into equality. -/
theorem matchCtx_barrier (runtime : Runtime World) (caller : Nat) {pF pG : Process World}
    {vf vg : FullVal} (rel : MatchCtxRel pF pG vf vg) :
    Prim.eval runtime caller pF .bsStartMatch [vf] = .values [vg] pG [] := by
  rcases rel with ⟨rfl, rfl, a, rfl, live⟩ | ⟨slice, rfl, rfl, rfl⟩
  · exact start_reuses_context runtime caller _ a live
  · exact start_on_bitstring runtime caller _ slice

end BeamcProofs.RouteB.Cut
