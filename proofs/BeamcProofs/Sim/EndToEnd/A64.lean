/- AArch64 endpoint over the exact buffer from the extracted emitter. -/
import BeamcProofs.Sim.EndToEnd.Compiler
import BeamcProofs.Sim.MachToIsa.A64Program

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std
open beamc_core
open Spec
open Spec.Mach (CompilerCorrect LTS)

def a64Init (addr : Nat → Nat) (m : MState) : A64St :=
  ⟨addr m.pc, m.regs, m.regs 31, m.flags.elim ⟨false, false, false, false⟩ (fun (a, b) => subFlags a b), m.mem⟩

theorem a64Init_match (addr : Nat → Nat) (m : MState) (hclear : m.mulOverflow = none) :
    A64Match addr m (a64Init addr m) := by
  refine ⟨rfl, fun _ _ => rfl, ?_, rfl, rfl, ?_⟩
  · intro a b h
    simp [a64Init, h]
  · intro ov h
    simp [hclear] at h

def a64Convention (code : List U8) (exit : Nat) (yieldEdge : Nat → Nat → Option Spec.Mach.Obs) :=
  integerReturn (I := a64LTS code) A64St.pc (fun s => s.x 0) exit yieldEdge

theorem a64_exit {code addr m i mark exit} (hp : m.pc = exit) (hi : A64Match addr m i) :
    (a64Convention code (addr exit) mark).result i = some (.val (.int (m.regs 0).toInt)) := by
  have hz := hi.2.regs 0 (by unfold A64Reg; decide)
  simp [a64Convention, integerReturn, hi.1, hp, hz]

theorem a64_fused_exit {code addr pending m i mark exit} (hp : m.pc = exit)
    (hboundary : pending exit = none) (hi : A64FusedMatch addr pending m i) :
    (a64Convention code (addr exit) mark).result i = some (.val (.int (m.regs 0).toInt)) :=
  a64_exit hp ((a64_fused_match_boundary (hp ▸ hboundary)).mp hi)

/-- The selected entry must be a physical instruction boundary. The observer
relates return and yield events using the same pending moves as the emitter. -/
theorem beam_to_a64_correct {nx code a s0 m0 sel inv}
    (hs : BeamToSsa.Supported nx code) (ha : SsaToMach.Checked (BeamToSsa.prog nx code) a)
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (hl : LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (chosen : @Selected A64Reg (lowerBeam nx code a) ops.val sel inv)
    (hstart : SsaToMach.BeamRel nx code a s0 m0) (hr : Representable sel m0) (hinv : inv m0) :
    ∃ out e addr pending, encode.aarch64.emit_ops e0 ops labels safepoints pb = .ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧ pending 0 = none ∧ pending ops.val.length = none ∧
      ∀ mark, pending (sel.index m0.point) = none →
        Observations chosen (a64LTS e.buf.val) (a64Convention e.buf.val (addr sel.exit) mark)
          (A64FusedMatch addr pending) →
        CompilerCorrect code (observed (a64LTS e.buf.val) (a64Convention e.buf.val (addr sel.exit) mark))
          s0 (a64Init addr (initialMachine sel m0)) := by
  obtain ⟨out, e, addr, pending, he, hb, hzero, hfirst, hlast, hsim⟩ :=
    a64_emit_ops_sim e0 ops labels safepoints pb hf hl hbuf hsize
  refine ⟨out, e, addr, pending, he, hb, hzero, hfirst, hlast, fun _ hentry ho => ?_⟩
  exact compiler_correct_selected hs ha chosen hsim ho hstart hr hinv (a64Init addr)
    ((a64_fused_match_boundary hentry).mpr (a64Init_match addr _ rfl))

end BeamcProofs.Sim.EndToEnd
