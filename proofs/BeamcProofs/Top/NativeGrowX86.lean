import BeamcProofs.Top.ThunkReturn
import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Top.NativeXEntryX86

/-!
# The `GrowStack` site on x86-64 (`growLane_x86`)

`encode_function` lowers `GrowStack frame` to `thunk_calls::x86_grow_stack(frame)`:
`[MovRI r10 frame, CallFunc(GrowStack thunk)]`, i.e. `mov r10, frame` and a `call rel32`
relocated to the grow thunk (E4 `X86GrowCallAt`). From a state related to the op, the `mov` runs
within its bytes (quiet) and the `call` steps to the thunk entry, entered as `X86RtEnter` with the
scratch `r10` holding the frame: the lane `x86Other` takes for a `GrowStack`.
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- One more quiet step after a quiet run. -/
theorem quietN_snoc {World : Type} {I : LTS} {abi : EventABI I.St World} {reds : RedsBackend I.St}
    {costs : Nat → Option Nat} {y : I.St} :
    ∀ {k : Nat} {x u : I.St}, QuietN I abi reds costs k x u → QuietPoint I abi reds costs u →
      I.step u none y → QuietN I abi reds costs (k + 1) x y
  | _, _, _, .zero _, qp, st => .succ qp st (.zero _)
  | _, _, _, .succ h st rest, qp, st' => .succ h st (quietN_snoc rest qp st')

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog}

/-- **The `GrowStack` lane** (x86-64): `mov r10, frame` (its bytes `bs`, a plain zone) then a
`call rel32` relocated to the grow thunk: quiet steps to the thunk entry, `X86RtEnter [10]`. -/
theorem growLane_x86 (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ms : State W} {x : X86St} {fr : Std.U32} {v : Std.U64} {bs : List Std.U8} {d : BitVec 32}
    {S : String}
    (hop : prog.opAt ms.func ms.m.pc = some (.GrowStack fr))
    (rel : IsaMachEvRelX86 mabi prog ms x)
    (hb : X86BytesAt code x.pc (bs ++ call32Bytes d)) (hne : 0 < bs.length)
    (hmov : BlockInX86 bs (effOp (.MovRI 10#u8 v))) (hv : v.bv = BitVec.ofNat 64 fr.val)
    (zone : X86PlainZone code relocs costs x.pc (x.pc + bs.length))
    (hr : RelocAtX86 relocs (x.pc + bs.length + 1) S) (noSite : costs (x.pc + bs.length) = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = x.pc + bs.length + 5) :
    ∃ n u off, QuietN (x86LTSR code relocs dataAddr) abi reds costs n x u ∧ RelocAtX86 relocs off S ∧
      u.pc = externPc off ∧ X86RtEnter prog [10] ms u := by
  have regs := rel.match_.2
  obtain ⟨y, run, ypc, yrel⟩ := hmov (code.take (x.pc + bs.length)) x ms.m
    (X86BytesAt.take (X86BytesAt.left hb) (Nat.le_refl _)) regs trivial
  have hc : X86BytesAt code y.pc (call32Bytes d) := by rw [ypc]; exact X86BytesAt.right hb
  have hr' : RelocAtX86 relocs (y.pc + 1) S := by rw [ypc]; exact hr
  have qp := quietPoint_pfx0 (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf
    (by have := hc.lt_length; simp [call32Bytes] at this ⊢; omega) (by rw [ypc]; exact noSite) hc
    (decode_call32 d) rfl
  have st := x86R_externCall_step (dataAddr := dataAddr) hc hr'
  have y4 : y.r 4 = ms.m.regs 4 := by
    rw [yrel.tracked 4 (Or.inl (by decide))]; simp [effOp, MState.set, Function.update]
  have ymem : y.mem = ms.m.mem := by rw [yrel.mem]; rfl
  have y10 : y.r 10 = BitVec.ofNat 64 fr.val := by
    rw [yrel.tracked 10 (Or.inl (by decide))]; simp [effOp, MState.set, hv]
  have yr : ∀ r, r < 16 → r ≠ 10 → y.r r = ms.m.regs r := fun r h16 h10 => by
    rw [yrel.regs r h16]; simp [effOp, MState.set, Function.update_of_ne h10]
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (y.pc + 5) := by
    rw [ypc, ← next]; simp [opAddrOf]
  have enter : X86RtEnter prog [10] ms (y.call 5 (externPc (y.pc + 1))) := by
    refine ⟨?_, ?_, fun r h16 h4 h10 => ?_, fun fr' h => ?_⟩
    · simp [X86St.call, X86St.write, y4]
    · simp [X86St.call, X86St.write, y4, ra, ymem]
    · have h10' : r ≠ 10 := fun h => h10 (by simp [h])
      simp [X86St.call, X86St.write, Function.update_of_ne h4, yr r h16 h10']
    · rw [hop] at h; cases h
      simp [X86St.call, X86St.write, Function.update_of_ne (show (10 : Nat) ≠ 4 by decide), y10]
  rcases quiet_of_runWithin quiet pcOf zone.body run with h | ⟨k, u, qrun, qu, last⟩
  · subst h; omega
  · exact ⟨k + 1 + 1, _, y.pc + 1, quietN_snoc (quietN_snoc qrun qu last) qp st, hr', rfl, enter⟩

end BeamcProofs.Top
