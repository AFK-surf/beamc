import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.OffKeep
import BeamcProofs.Sim.MachToIsa.AbiReal

/-!
# A step off the runtime calls keeps the heap limit (K2, CUT-P-GUARD; x86-64)

`limit_kept`: every `MachEv` edge that is no runtime call leaves the `ctx` heap-limit word as it was.
It is what `ZonesIn` needs across a silent step (V2's `machEvStep_zonesIn_of_limit`). A local step has
it from its edge (`HeapLimitKept`). The other edges that write memory are the return address a call
pushes, the frame a `FrameEnter` claims, and the x registers an x-entry stub shifts arguments into;
the edges bound the first two below by `stackLo`, so only `SP ≤ stackTop` is asked of the state.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.LimitKept

open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (read64_write64_apart apart_of_sep)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {W : Type}

/-- The address of the heap-limit word. -/
abbrev limA (s : MachEv.State W) : BitVec 64 :=
  s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .heapLimit)

/-- The word a call pushes. -/
theorem push_limit {s : MachEv.State W} {ra : BitVec 64} {env : MachConsts} {m' : MState}
    (cs : CtxApart abiReal s)
    (lo : s.stackLo.toNat + Arch.x86.raPush ≤ (s.m.regs Arch.x86.spReg).toNat)
    (hi : (s.m.regs Arch.x86.spReg).toNat ≤ s.stackTop.toNat)
    (h : CallPost Arch.x86 ra s.m env m') : m'.mem.read64 (limA s) = s.m.mem.read64 (limA s) := by
  obtain ⟨-, hm, -⟩ := h
  have hm' : m'.mem = s.m.mem.write64 (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8) ra := hm
  have lo' : s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat := lo
  obtain ⟨nw, ap⟩ := cs .heapLimit trivial
  have hs := (s.m.regs Arch.x86.spReg).isLt
  have e : (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8).toNat =
      (s.m.regs Arch.x86.spReg).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have nw' : (limA s).toNat + 8 ≤ 2 ^ 64 := nw
  have ap' : (limA s).toNat + 8 ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ (limA s).toNat := ap
  rw [hm']
  exact read64_write64_apart _ _ _ _ (apart_of_sep (by omega) nw' (by omega))

/-- The frame a `FrameEnter` claims. -/
theorem enter_limit {s : MachEv.State W} {saved : List Nat} {frame : Nat} {m' : MState}
    (cs : CtxApart abiReal s) (lo : s.stackLo.toNat + frame ≤ (s.m.regs Arch.x86.spReg).toNat)
    (hi : (s.m.regs Arch.x86.spReg).toNat ≤ s.stackTop.toNat)
    (h : FrameEnterPost Arch.x86 saved frame s.m m') :
    m'.mem.read64 (limA s) = s.m.mem.read64 (limA s) := by
  obtain ⟨-, -, -, -, hout, -⟩ := h
  obtain ⟨nw, ap⟩ := cs .heapLimit trivial
  refine read64_congr fun i hi8 => hout _ fun hin => ?_
  have hs := (s.m.regs Arch.x86.spReg).isLt
  have hl := (limA s).isLt
  have nw' : (limA s).toNat + 8 ≤ 2 ^ 64 := nw
  have ap' : (limA s).toNat + 8 ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ (limA s).toNat := ap
  generalize limA s = l at hin hl nw' ap'
  generalize s.m.regs Arch.x86.spReg = sp at hin hs lo hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
  omega

/-- The x registers an x-entry stub shifts arguments into. -/
theorem xentry_limit {s : MachEv.State W} {xWords : Nat → BitVec 64} {n : Nat} {mem : Memory}
    {prog : Prog} (cs : CtxApart abiReal s) (xs : XExtraSep abiReal prog s) (hn : n ≤ 256) :
    (xentryMem Arch.x86 abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) xWords n mem).read64
      (limA s) = mem.read64 (limA s) := by
  have nl := (cs .heapLimit trivial).1
  have apart : ∀ j < 250, ∀ (mem : Memory) (w : BitVec 64),
      (mem.write64 (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j) w).read64 (limA s) =
        mem.read64 (limA s) := by
    intro j hj mem w
    by_cases hx : j < 16
    · have e : xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j =
          s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg j)) := ite_eq_left hx
      have nx := (cs (.xReg j) hx).1
      rw [e]
      refine read64_write64_apart _ _ _ _ (apart_of_sep ?_ nl nx)
      have e1 : abiReal.ctxOff (.xReg j) = 0x68 + 8 * j := rfl
      have e2 : abiReal.ctxOff .heapLimit = 0x08 := rfl
      rw [e2] at nl
      rw [e1] at nx
      simp only [limA]
      rw [e1, e2]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
    · have e : xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j =
          ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16)) := ite_eq_right hx
      have top : (ctxWord abiReal s .xExtra).toNat + 8 * 240 = s.stackLo.toNat := xs.1
      have ap : (limA s).toNat + 8 ≤ (ctxWord abiReal s .xExtra).toNat ∨
          s.stackLo.toNat ≤ (limA s).toNat := xs.2.2.1 .heapLimit trivial
      have hs := s.stackLo.isLt
      have ea : (ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16))).toNat =
          (ctxWord abiReal s .xExtra).toNat + 8 * (j - 16) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (j - 16)) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [e]
      exact read64_write64_apart _ _ _ _ (apart_of_sep (by omega) nl (by omega))
  unfold xentryMem
  have hl : ∀ j ∈ List.range (n - Arch.x86.cArgs.length), j < 250 := by
    intro j hj
    have := List.mem_range.mp hj
    have e : Arch.x86.cArgs.length = 6 := rfl
    omega
  generalize List.range (n - Arch.x86.cArgs.length) = l at hl
  induction l generalizing mem with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')), apart j (hl j (List.mem_cons_self ..))]

/-- **A step off the runtime calls keeps the heap limit.** -/
theorem limit_kept {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W}
    {tr : Trace} (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (hc : tbl.calleeAt prog s.func s.m.pc = none)
    (hi : (s.m.regs Arch.x86.spReg).toNat ≤ s.stackTop.toNat) (cs : CtxApart abiReal s)
    (xs : XExtraSep abiReal prog s) :
    ctxWord abiReal s' .heapLimit = ctxWord abiReal s .heapLimit := by
  cases h with
  | localOp _ _ _ keep => exact keep
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ _ _ _ lo hpost => exact push_limit cs lo hi hpost
  | callInd _ _ _ _ lo hpost hx =>
    refine Eq.trans ?_ (push_limit cs lo hi hpost)
    obtain ⟨hn, -, -, -, hm, -⟩ := hx
    exact (congrArg (fun m : Memory => m.read64 (limA s)) hm).trans (xentry_limit cs xs hn)
  | ret _ _ _ _ _ hpost =>
    obtain ⟨-, -, hm, -⟩ := hpost
    exact congrArg (fun m : Memory => m.read64 (limA s)) hm
  | retTop => rfl
  | tailFunc _ _ _ _ hpost =>
    obtain ⟨-, hm, -⟩ := hpost
    exact congrArg (fun m : Memory => m.read64 (limA s)) hm
  | tailInd _ _ _ _ hpost hx =>
    obtain ⟨-, hm1, -⟩ := hpost
    obtain ⟨hn, -, -, -, hm, -⟩ := hx
    exact ((congrArg (fun m : Memory => m.read64 (limA s)) hm).trans (xentry_limit cs xs hn)).trans
      (congrArg (fun m : Memory => m.read64 (limA s)) hm1)
  | xret _ _ _ _ _ _ hpost =>
    obtain ⟨-, -, hm, -⟩ := hpost
    exact congrArg (fun m : Memory => m.read64 (limA s)) hm
  | xretTop => rfl
  | callXret _ _ _ _ lo hpost hret =>
    obtain ⟨-, -, hm, -⟩ := hret
    have hp := push_limit cs lo hi hpost
    exact (congrArg (fun m : Memory => m.read64 (limA s)) hm).trans hp
  | frameNop => rfl
  | frameEnter _ _ _ lo hpost => exact enter_limit cs lo hi hpost
  | frameExit _ _ _ hpost =>
    obtain ⟨-, -, -, -, hm, -⟩ := hpost
    exact congrArg (fun m : Memory => m.read64 (limA s)) hm
  | trap => rfl
  | jumpTable _ _ _ _ _ _ _ hpost =>
    obtain ⟨-, hm, -⟩ := hpost
    exact congrArg (fun m : Memory => m.read64 (limA s)) hm

end BeamcProofs.CertCheck.LimitKept
