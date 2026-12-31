/- `MachOp::Trap`: the production bytes (`ud2` / `brk #0`) decode to an instruction with no
ISA step, so the ISA model stops there. `MachEv` maps that stop to its `.fault` observation
(the source `error`); this file only fixes the byte-level facts. -/
import BeamcProofs.Sim.MachToIsa.A64Det
import BeamcProofs.Sim.MachToIsa.X86Block
import BeamcProofs.EncodeAArch64.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.DiffFuzz

/-- `UD2` (`0F 0B`). -/
def ud2Inst : Inst := ⟨0, false, [0x0F, 0x0B], 0, none, []⟩

theorem ud2_decode : decodeX86 [0x0F#8, 0x0B#8] = some ud2Inst := by decide

/-- No x86-64 rule executes `UD2` (it raises `#UD`). -/
theorem ud2_no_step {n s s'} : ¬ ExecX86 n s ud2Inst s' := by
  intro h
  have hn : ¬ X86NanSelf s ud2Inst := by
    rintro ⟨d, r, he, _⟩; cases he
  have h0 : execX86Step n s ud2Inst = none := rfl
  rw [execX86Step_complete h hn] at h0
  cases h0

theorem x86_emit_trap (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (hop : ops.val[i.val]? = some .Trap)
    (h : e.buf.val.length + 2 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ [15#u8, 11#u8] := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  have hb := emits_bind (b_emits e 15#u8 (by omega)) (fun e1 he1 =>
    b_emits e1 11#u8 (by rw [he1]; simp; omega)) (k := fun e1 => encode.x86_64.X86Emitter.b e1 11#u8)
  obtain ⟨e', he, hbuf⟩ := hb
  refine ⟨e', ?_, by simpa using hbuf⟩
  simp only [encode.x86_64.X86Emitter.ud2] at *
  rw [he, bind_ok]

/-- No AArch64 rule executes `BRK #0`. -/
theorem brk0_no_step {s s'} : ¬ ExecA64 s A64.Inst.brk0 s' := by
  intro h; cases h

theorem brk0_decode : A64.decodeA64 encode.aarch64.BRK0.bv = some .brk0 := by
  unfold encode.aarch64.BRK0; decide

theorem a64_emit_trap (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (hop : ops.val[i.val]? = some .Trap)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e', encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 encode.aarch64.BRK0.bv := by
  obtain ⟨e', he, hb⟩ := A64.w_spec e encode.aarch64.BRK0 h
  refine ⟨e', ?_, hb⟩
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [he, bind_ok]

end BeamcProofs.Sim
