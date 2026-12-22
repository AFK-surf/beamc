import BeamcProofs.CertCheck.StoreKeep
import BeamcProofs.CertCheck.ZonesDrop
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.Sim.MachEvXShiftReal

/-!
# What a CUT run's step writes may be written (K2, CUT-P-GUARD; x86-64)

* `sp_bounds`: the stack pointer, the activation's entry slot moved by the producer's offset, is in
  the process stack (`SP ≤ stackTop`, asked by `LimitKept.limit_kept`);
* `stepWritesKeep_of`: `StepWritesKeep` at a state on the walk, from where its `Store` goes
  (`StoreZone`), the room below SP the edges carry, and the state's separations;
* `zonesIn_dropAlloc`: `ZonesIn` after a `B_BIFCMP`, with the allocation zone dropped.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.WritesOf

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.StoreKeep
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.CertCheck.ZonesDrop (dropAlloc)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {W : Type}

/-- **`ZonesIn` with the allocation zone dropped**, across a step that keeps the stack bounds and the
`ctx` address: of the heap limit only `youngLo ≤ heap_limit` after the step is asked. -/
theorem zonesIn_dropAlloc {abi : MachEv.Abi} {s s' : MachEv.State W} {Zn : Zones}
    (h : ZonesIn abi s Zn) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (yl : s'.proc.youngLo.toNat ≤ (ctxWord abi s' .heapLimit).toNat) :
    ZonesIn abi s' (dropAlloc Zn) := by
  refine ⟨?_, ?_, _, le_rfl, yl, fun _ _ hz => hz.elim⟩
  · show Zn.stack = _
    rw [h.stack]; funext a w; simp only [ZonesOf.stackZ, lo, top]
  · show Zn.ctx = _
    rw [h.ctx]; funext a w; simp only [ZonesOf.ctxZ, ZonesOf.ctxA, ca]

/-- **The stack pointer is in the process stack**: it is the entry slot's address moved by the
producer's offset `d`, `0` before `FrameEnter` and `-frame` after it; the entry slot is a stack word
of the checker (`StackWord 0 8`), and `stackLo` is above every frame size (`Init`). -/
theorem sp_bounds {abi : MachEv.Abi} {s : MachEv.State W} {Zn : Zones} {E : WEnv}
    {ρ : Nat → BitVec 64} {st : certcheck_mach.MState} (rf : RegionFacts Zn E ρ st)
    (zi : ZonesIn abi s Zn) (entry : StackWord 0#i64 8#u8 st) {d : I64} {frame : Nat}
    (hsp : s.m.regs Arch.x86.spReg = E.spEntry + d.bv)
    (hd : d.val = 0 ∨ d.val = -(frame : Int)) (hf : frame < 2 ^ 31)
    (big : 2 ^ 31 ≤ s.stackLo.toNat) :
    (s.m.regs Arch.x86.spReg).toNat + 8 ≤ s.stackTop.toNat ∧
      ((s.m.regs Arch.x86.spReg).toNat : Int) = E.spEntry.toNat + d.val := by
  obtain ⟨-, z⟩ := rf.stack 0#i64 8#u8 (by decide) entry
  obtain ⟨-, lo, hi⟩ := zi.stack_in z
  have ht := s.stackTop.isLt
  have v0 : (0#i64 : I64).val = 0 := by decide
  have v8 : (8#u8 : U8).val = 8 := rfl
  have hx := E.spEntry.isLt
  have e0 := BootRegion.toNat_add_int (x := E.spEntry) (k := 0#i64) (by omega) (by omega)
  have lo' : s.stackLo.toNat ≤ E.spEntry.toNat := by omega
  have hi' : E.spEntry.toNat + 8 ≤ s.stackTop.toNat := by omega
  have e := BootRegion.toNat_add_int (x := E.spEntry) (k := d) (by omega) (by omega)
  rw [hsp]
  constructor
  · omega
  · exact e

/-- **`StepWritesKeep` at a state on a CUT run's walk** (x86-64). -/
theorem stepWritesKeep_of {prog : Prog} {s : MachEv.State W} {Zn : Zones} {E : WEnv}
    (zi : ZonesIn abiReal s Zn) (ctx : E.ctx = s.proc.ctxAddr)
    (sep : Separated Arch.x86 abiReal s) (os : OffSeparated abiReal prog s)
    (bs : BinsSeparated abiReal s) (xs : XExtraSep abiReal prog s)
    (top : (s.m.regs Arch.x86.spReg).toNat ≤ s.stackTop.toNat)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreZone Zn E (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (push : (∃ f sp, prog.opAt s.func s.m.pc = some (.CallFunc f sp)) ∨
        (∃ r sp, prog.opAt s.func s.m.pc = some (.CallInd r sp)) →
      s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat)
    (enter : ∀ frame, prog.opAt s.func s.m.pc = some (.FrameEnter frame) →
      s.stackLo.toNat + frame.val ≤ (s.m.regs Arch.x86.spReg).toNat)
    (params : ∀ f, prog.nparams f ≤ 256) : StepWritesKeep Arch.x86 abiReal prog s := by
  have hs := (s.m.regs Arch.x86.spReg).isLt
  have sub : ∀ n : Nat, n ≤ (s.m.regs Arch.x86.spReg).toNat →
      (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 n).toNat =
        (s.m.regs Arch.x86.spReg).toNat - n := by
    intro n hn
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have keep : ∀ {a}, StoreZone Zn E a → WordKeeps abiReal prog s a := fun h =>
    wordKeeps_of_storeZone (fun a w hz => (zi.stack_in hz).2)
      (fun a w hz => by
        obtain ⟨t, h1, -, ha⟩ := zi.alloc
        obtain ⟨-, l, u⟩ := ha a w hz
        exact ⟨le_trans h1 l, u⟩) ctx sep os bs h
  refine ⟨⟨fun r b off ho => keep (store r b off ho), fun rem ho => absurd ho (noDiv rem)⟩,
    fun hop _ => ?_, fun frame ho p hp => ?_, fun f _ j hj => ?_⟩
  · have lo := push hop
    have e := sub 8 (by omega)
    show WordKeeps abiReal prog s (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8)
    exact wordKeeps_stack sep.ctxApart os bs (by omega) (by omega)
  · have lo := enter frame ho
    have e := sub frame.val (by omega)
    exact byteKeeps_frame sep.ctxApart os bs (by omega) (by omega) hp
  · have hn := params f
    have e6 : Arch.x86.cArgs.length = 6 := rfl
    by_cases hx : j < 16
    · have e : xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j =
          s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg j)) := ite_eq_left hx
      rw [e, ← ctx]
      exact keep (.inr (.inl ⟨j, hx, rfl⟩))
    · have e : xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j =
          ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16)) := ite_eq_right hx
      have pin : (ctxWord abiReal s .xExtra).toNat + 8 * 240 = s.stackLo.toNat := xs.1
      have hst := s.stackLo.isLt
      have ea : (ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16))).toNat =
          (ctxWord abiReal s .xExtra).toNat + 8 * (j - 16) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (j - 16)) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [e]
      exact wordKeeps_xbuf sep.ctxApart os xs (by omega) (by omega)

end BeamcProofs.CertCheck.WritesOf
