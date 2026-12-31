/- Instruction-level runs of the x86-64 call ops (`CallFunc`, `TailJmpFunc`, `CallInd`; `CallRt` is a
`CallFunc` to its native thunk in production) over the bytes `X86CallEmit` proves the production emitter
appends, with the rel32 field holding any displacement whose `x86Target` is `t` (the value the
`FuncFixup` / `RtCall` relocation resolves to). -/
import BeamcProofs.Sim.MachToIsa.X86CallEmit
import BeamcProofs.Sim.MachToIsa.X86Frame

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- `call rel32` executes as one near call to `t`. -/
theorem x86_call32_exec (s : X86St) (d : BitVec 32) (t : Nat) (ht : x86Target s.pc 5 d = some t) :
    ExecX86 (call32Bytes d).length s ⟨0, false, [0xE8], 0, none, (le32 d).map (·.bv)⟩ (s.call 5 t) := by
  rw [call32Bytes_length]
  simp only [le32, List.map_cons, List.map_nil]
  apply ExecX86.call
  convert ht using 2
  exact le32val_le32 d

/-- `CallFunc` (`E8 rel32`, rel32 resolved to `t`): one `call` step: `pc := t`, `rsp -= 8`,
`[rsp'] :=` the address after the call; other registers, flags unchanged. -/
theorem x86_callFunc_run (code : List Std.U8) (s : X86St) (d : BitVec 32) (t : Nat)
    (hb : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some t) :
    ∃ u, Star (x86LTS code) s [] u ∧ u.pc = t ∧
      u.r = Function.update s.r 4 (s.r 4 - 8) ∧
      u.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧ u.flags = s.flags := by
  refine ⟨s.call 5 t, x86_run_one hb (decode_call32 d) (x86_call32_exec s d t ht), rfl, ?_, rfl, rfl⟩
  simp [X86St.call, X86St.write, toNat_four4]

/-- `TailJmpFunc` (`E9 rel32`, rel32 resolved to `t`): `pc := t`, nothing else changes. -/
theorem x86_tailJmpFunc_run (code : List Std.U8) (s : X86St) (d : BitVec 32) (t : Nat)
    (hb : X86BytesAt code s.pc (jmp32Bytes d)) (ht : x86Target s.pc 5 d = some t) :
    Star (x86LTS code) s [] { s with pc := t } := by
  refine x86_run_one hb (decode_jmp32 d) ?_
  rw [jmp32Bytes_length]
  simp only [le32, List.map_cons, List.map_nil]
  apply ExecX86.jmp
  convert ht using 2
  exact le32val_le32 d

/-- `CallInd r` (`call r64`, the bytes `x86_emit_callInd` gives): one `call` step to the
register's value read before RSP changes: `pc := (s.r r).toNat`, `rsp -= 8`, `[rsp'] :=` the
address after the call; other registers, flags unchanged. -/
theorem x86_callInd_run (code : List Std.U8) (s : X86St) (r : Std.U8) (hr16 : r.val < 16)
    (bs : List Std.U8) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩) :
    ∃ u, Star (x86LTS code) s [] u ∧ u.pc = (s.r r.val).toNat ∧
      u.r = Function.update s.r 4 (s.r 4 - 8) ∧
      u.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + bs.length)) ∧
      u.flags = s.flags := by
  refine ⟨_, x86_run_one hb hd ExecX86.callReg, ?_, ?_, rfl, rfl⟩
  · simp [X86St.call, x86_reg4 r hr16]
  · simp [X86St.call, X86St.write, toNat_four4]

end BeamcProofs.Sim
