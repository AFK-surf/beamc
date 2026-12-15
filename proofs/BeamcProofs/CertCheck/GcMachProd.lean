import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.Sim.MachEv

/-!
# `GcMach` from the machine's collection (P1; statement 12-15, Draft 12-16 12:00)

`GcMach` (V2, `WalkGcStep.lean`) is the machine half of the walk's `Gc` step: what the collection
did to the registers, the memory, the value nodes' words and the regions, at the checker's states
of `apply_gc`. This file states its **one production lemma**, shared by every event that may move
heap objects (NODE-ID 2):

* a `Gc` stub (`Yield`, `GcAlloc`, `GrowStack`; segprod T6): its row's `RowSat` with
  `collects = true`, through `rowSat_callBack`;
* a paired barrier whose call may collect (rule 6): the machine call's `CallBack` (L1, E2 glue),
  once `barrier_gc` and `apply_gc` are one boundary function (RC, 12-15 14:00).

Both give a `GcSite`: the runtime's one notion of a collection (`MachEv.Relocated`: every root that
represented a value represents the same value after), the frame (stack and `ctx` words are kept
unless they are roots; SP / `ctx` kept), the preserved registers and slots (`kept`), and the
correspondence of the checker's `roots` with the machine's roots (E2's producer facts: segprod's
`gc_roots` cover the safepoint's stack map, L1 `BarrierProd.shape` / T6).
-/

namespace BeamcProofs.CertCheck.GcMachProd

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **The machine's collection at a safepoint**, as the checker's `roots` / `kept` name it
(`(ar1, st1)`: the checker's base, after `apply_gc`'s loop 0). -/
structure GcSite (arch : Arch) (abi : Abi) (prog : Prog) (k liveX : Nat) (written : CtxField → Bool)
    (s s' : State W) (roots kept : Slice opt_verify.seg.Loc) (ar1 : Arena) (st1 : BeamcProofs.CertCheck.Coh.MState) : Prop where
  /-- **What the event did to the roots.** Either it collected (`Relocated`; every root register /
  slot the checker names is a machine root, the slot at the address its node computes in every
  coherent valuation of the base: `evalC`, as V2's `Good`; the address is a `MachTree`, T6), or it
  did not move anything (a non-collecting stub such as `GrowStack`, R-GROW: `ReprKept`, and every
  root register / slot the checker names keeps its word). -/
  move :
    (Relocated arch abi prog k liveX s s' written ∧
      (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
        Loc.reg r.val ∈ machRoots arch abi prog s k liveX written) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ∀ E ρ φ, Coh (Reads.ofState s.m) ar1 st1 E ρ φ →
          Loc.slot (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState s.m) ad.val) ∈
            machRoots arch abi prog s k liveX written)) ∨
    (ReprKept arch prog s s' ∧
      (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true → s'.m.regs r.val = s.m.regs r.val) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ∀ E ρ φ, Coh (Reads.ofState s.m) ar1 st1 E ρ φ →
          let a := BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState s.m) ad.val
          s'.m.mem.read64 a = s.m.mem.read64 a))
  /-- A `kept` register keeps its word (a CSR the collection preserves, not a root). -/
  keptReg : ∀ r : U32, certcheck_mach.loc_in kept (.Reg r) = ok true → s'.m.regs r.val = s.m.regs r.val
  /-- A `kept` slot keeps its word. -/
  keptSlot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ kept.val →
    ∀ E ρ φ, Coh (Reads.ofState s.m) ar1 st1 E ρ φ →
      let a := BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState s.m) ad.val
      s'.m.mem.read64 a = s.m.mem.read64 a
  /-- A machine root holding an immediate-tagged word keeps it (the collector rewrites only
  pointer words: beamrt `gc.rs`; to become a clause of `MachEv.Relocated`, P1 with the proof). -/
  immRoot : ∀ l ∈ machRoots arch abi prog s k liveX written,
    s.read l &&& 3#64 = 3#64 → s'.read l = s.read l
  /-- The frame: SP and `ctx` kept; a stack word is kept unless it is a root. -/
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  ctx : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s k liveX written
  /-- A real `ctx` word is kept unless the row writes it or it is a root field. -/
  ctxw : ∀ f, CtxReal abi f → written f = false → ctxWord abi s' f = ctxWord abi s f ∨
    (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i)

/-- **No load of a later epoch** (NODE-ID 2): every `Load` node of the arena reads an epoch at or
before the state's. The target walk interns loads only at `st.epoch` (`mem_read`,
`certcheck_mach.rs` `Node::Load(addr, st.epoch)`) and the epoch only grows; the src half runs after
the target walk. A walk invariant (P1, with `gcMach_of_site`'s proof, 12-16 12:00): what lets the
collection's fresh epoch take the post-collection memory without disagreeing with any old node. -/
def LoadsBelow (ar : Arena) (st : BeamcProofs.CertCheck.Coh.MState) : Prop :=
  ∀ (i : Nat) (a e : U32), (wArena ar)[i]? = some (WNode.Load a e) → e.val ≤ st.epoch.val

/-- **`GcMach` from the machine's collection.** At a `GcSite` whose checker states are the
collection's (`GcOut`), with 8-byte root / kept slots (`Slots8`, V2's T6), the machine half of the
walk's `Gc` step holds. -/
theorem gcMach_of_site {arch : Arch} {abi : Abi} {prog : Prog} {k liveX : Nat}
    {written : CtxField → Bool} {s s' : State W} {lits : certcheck_word.Lits}
    {ar : Arena} {st : BeamcProofs.CertCheck.Coh.MState} {roots kept : Slice opt_verify.seg.Loc} {room : U32}
    {ar1 ar2 arF : Arena} {st1 st2 stF : BeamcProofs.CertCheck.Coh.MState}
    (out : GcOut (Reads.ofState s.m) lits ar st roots kept room ar1 st1 ar2 st2 arF stF)
    (s8 : Slots8 roots kept) (lb : LoadsBelow ar1 st1)
    (site : GcSite arch abi prog k liveX written s s' roots kept ar1 st1) :
    GcMach (Reads.ofState s.m) (Reads.ofState s'.m) lits roots kept ar1 st1 ar2 st2 := by
  sorry

end BeamcProofs.CertCheck.GcMachProd
