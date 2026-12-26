import BeamcProofs.RouteB.Checker.TailArm
import BeamcProofs.Sim.MachEvXShiftReal

/-!
# Entering a function by its x-entry (A1)

An indirect call or tail jump to a compiled function goes through its x-entry stub, which loads the arguments from the
x registers into the argument locations a direct call leaves them in (`MachEv.XEntryPost`). So the callee's entry cut
has the same contract as after a direct call.

* `argAt_xentry`: after the stub, the location of argument `j` holds x register `j`'s word from before the edge;
* `heapView_xentry`: the stub writes no word of the young generation, so the heap view is the one before the edge;
* `xentered_contract`: the entry cut's contract, from x registers that represent the arguments.
-/

namespace BeamcProofs.RouteB.Checker.XEnter

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.TailVals (argAt entered)
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.TailArm
open BeamcProofs.Sim
open BeamcProofs.Sim.F0 (Apart8)
open BeamcProofs.Sim.MachEv (Arch Abi Prog XEntryPost xAddr xentryMem xentryMem_eq_shiftMem shiftMem_hit heapView
  heapView_congr heapView_write_outside)
open BeamcProofs.SsaSym (WfTyped Sigs)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **After the x-entry stub argument `j` is in its location** (`argAt`: a register, or a `ctx` word past `|cArgs|`),
the word x register `j` held before the edge. -/
theorem argAt_xentry {arch : Arch} {abi : Abi} {ctxA xeA : BitVec 64} {xW : Nat → BitVec 64} {n : Nat}
    {m m' : MState} (post : XEntryPost arch abi ctxA xeA xW n m m') {rs : List U8}
    (hrs : rs.map (·.val) = arch.cArgs) {pin : EntryPin} (hctx : pin.ctx = ctxA)
    (hoff : ∀ i, i < 16 → abi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) (h16 : 16 ≤ abi.xRegs)
    (hn : n ≤ rs.length + 16)
    (apart : ∀ i < 16, ∀ j < 16, i ≠ j → Apart8 (xAddr abi ctxA xeA i) (xAddr abi ctxA xeA j)) {j : Nat}
    (hj : j < n) : argAt rs pin m' j = xW j := by
  have hcl : arch.cArgs.length = rs.length := by rw [← hrs, List.length_map]
  unfold argAt
  by_cases hlt : j < rs.length
  · rw [dif_pos hlt]
    refine post.2.1 j _ hj ?_
    rw [← hrs, List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  · rw [dif_neg hlt, post.2.2.2.2.1, xentryMem_eq_shiftMem]
    have hit := shiftMem_hit (xAddr abi ctxA xeA) xW arch.cArgs.length m.mem (n - arch.cArgs.length)
      (fun i hi k hk hik => apart i (by omega) k (by omega) hik) (j - arch.cArgs.length) (by omega)
    rw [show arch.cArgs.length + (j - arch.cArgs.length) = j by omega] at hit
    have ha : xAddr abi ctxA xeA (j - arch.cArgs.length) =
        pin.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * (j - rs.length)) := by
      unfold xAddr
      rw [if_pos (by omega), hoff _ (by omega), hctx, hcl]
    rw [ha] at hit
    exact hit

/-- Stores apart from the young generation keep the heap view. -/
theorem heapView_stores {arch : Arch} {prog : Prog} {A V : Nat → BitVec 64} :
    ∀ (l : List Nat) (s t : MachEv.State World),
      t.m.mem = l.foldl (fun mem j => mem.write64 (A j) (V j)) s.m.mem → t.proc = s.proc →
      t.m.regs arch.heapReg = s.m.regs arch.heapReg →
      (∀ j ∈ l, (A j).toNat + 8 ≤ 2 ^ 64 ∧
        ((A j).toNat + 8 ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ (A j).toNat)) →
      heapView arch prog t = heapView arch prog s
  | [], _, _, hmem, hproc, heap, _ => heapView_congr hmem hproc heap
  | j :: l, s, t, hmem, hproc, heap, out => by
    have h1 : heapView arch prog { s with m := { s.m with mem := s.m.mem.write64 (A j) (V j) } } =
        heapView arch prog s :=
      heapView_write_outside rfl rfl rfl (out j (List.mem_cons_self ..)).1 (out j (List.mem_cons_self ..)).2
    exact (heapView_stores l { s with m := { s.m with mem := s.m.mem.write64 (A j) (V j) } } t hmem hproc heap
      fun j' hj' => out j' (List.mem_cons_of_mem _ hj')).trans h1

/-- **The x-entry stub keeps the heap view**: the x registers it writes are apart from the young generation. -/
theorem heapView_xentry {arch : Arch} {abi : Abi} {prog : Prog} {ctxA xeA : BitVec 64} {xW : Nat → BitVec 64}
    {n : Nat} {s t : MachEv.State World} (hmem : t.m.mem = xentryMem arch abi ctxA xeA xW n s.m.mem)
    (hproc : t.proc = s.proc) (heap : t.m.regs arch.heapReg = s.m.regs arch.heapReg)
    (out : ∀ j, arch.cArgs.length + j < n → (xAddr abi ctxA xeA j).toNat + 8 ≤ 2 ^ 64 ∧
      ((xAddr abi ctxA xeA j).toNat + 8 ≤ s.proc.youngLo.toNat ∨
        (s.m.regs arch.heapReg).toNat ≤ (xAddr abi ctxA xeA j).toNat)) :
    heapView arch prog t = heapView arch prog s :=
  heapView_stores (A := xAddr abi ctxA xeA) (V := fun j => xW (arch.cArgs.length + j))
    (List.range (n - arch.cArgs.length)) s t hmem hproc heap
    fun j hj => out j (by have := List.mem_range.mp hj; omega)

/-- **The callee's contract at a machine that entered it by its x-entry**: `entered_contract`, its arguments the x
registers' words from before the edge (`xW`), which represent them in the heap view there. -/
theorem xentered_contract {X : CutCtx World} {mabi : Abi} {e : Nat} (ec : EntryCut X e) (ea : EntryAbiCtx X mabi)
    {sigs : Sigs} (wf : WfTyped sigs X.f) {runtime : Runtime World} (hrun : X.runtime = runtime) {rs : List U8}
    (hrs : rs.map (·.val) = X.arch.cArgs) (hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i)
    (h16 : 16 ≤ mabi.xRegs) {σ1 : State World} {s0 : MachEv.State World} {vs : List FullVal} {xeA : BitVec 64}
    {xW : Nat → BitVec 64} {n : Nat} {m : MState}
    (post : XEntryPost X.arch mabi s0.proc.ctxAddr xeA xW n m s0.m) (hn : X.f.param_types.val.length = n)
    (hlen : vs.length = X.f.param_types.val.length) (hle : vs.length ≤ rs.length + 16)
    (apart : ∀ i < 16, ∀ j < 16, i ≠ j →
      Apart8 (xAddr mabi s0.proc.ctxAddr xeA i) (xAddr mabi s0.proc.ctxAddr xeA j))
    {hv : HeapView} (view : heapView X.arch X.prog s0 = hv)
    (repr : ∀ j (h1 : j < X.f.param_types.val.length) (h3 : j < vs.length),
      LaneRepr hv X.f.param_types.val[j] (xW j) vs[j])
    (hf : s0.func = X.func) (ht : s0.m.pc = 0)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) (entered runtime σ1 X.m X.base vs))
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr) :
    CutContract X (fun k => s0.m.regs k) ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr,
      heapView X.arch X.prog s0⟩ e (entered runtime σ1 X.m X.base vs) s0 := by
  refine entered_contract (rs := rs) (σt := s0)
    (pin := ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr, heapView X.arch X.prog s0⟩) ec ea wf hrun hrs hoff hlen hle rfl
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun j h1 h3 => ?_) hf ht safe hrg
  rw [argAt_xentry post hrs rfl hoff h16 (by omega) apart (by omega), view]
  exact repr j h1 h3

end BeamcProofs.RouteB.Checker.XEnter
