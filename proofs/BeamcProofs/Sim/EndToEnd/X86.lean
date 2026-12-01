/- x86-64 endpoint over the exact buffer from the extracted emitter. -/
import BeamcProofs.Sim.EndToEnd.Compiler
import BeamcProofs.Sim.MachToIsa.X86Program

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std
open beamc_core
open Spec
open Spec.Mach (CompilerCorrect LTS)

def x86Init (addr : Nat → Nat) (m : MState) : X86St :=
  ⟨addr m.pc, m.regs, m.flags.elim ⟨false, false, false, false, none⟩ (fun (a, b) => x86SubFlags a b), m.mem⟩

theorem x86Init_match (addr : Nat → Nat) (m : MState) (hclear : m.mulOverflow = none) :
    X86Match addr m (x86Init addr m) := by
  refine ⟨rfl, fun _ _ => rfl, ?_, rfl, ?_⟩
  · intro a b h
    simp [x86Init, h]
  · intro ov h
    simp [hclear] at h

def x86Convention (code : List U8) (exit : Nat) (yieldEdge : Nat → Nat → Option Spec.Mach.Obs) :=
  integerReturn (I := x86LTS code) X86St.pc (fun s => s.r 0) exit yieldEdge

theorem x86_exit {code addr m i mark exit} (hp : m.pc = exit) (hi : X86Match addr m i) :
    (x86Convention code (addr exit) mark).result i = some (.val (.int (m.regs 0).toInt)) := by
  have hz := hi.2.regs 0 (by decide)
  simp [x86Convention, integerReturn, hi.1, hp, hz]

theorem beam_to_x86_correct {nx code a s0 m0 sel inv}
    (hs : BeamToSsa.Supported nx code) (ha : SsaToMach.Checked (BeamToSsa.prog nx code) a)
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragX86 op)
    (hl : LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (chosen : @Selected (· < 16) (lowerBeam nx code a) ops.val sel inv)
    (hstart : SsaToMach.BeamRel nx code a s0 m0) (hr : Representable sel m0) (hinv : inv m0) :
    ∃ out e addr, encode.x86_64.emit_ops e0 ops labels safepoints pb = .ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧
      ∀ mark, Observations chosen (x86LTS e.buf.val) (x86Convention e.buf.val (addr sel.exit) mark)
        (X86Match addr) →
      CompilerCorrect code (observed (x86LTS e.buf.val) (x86Convention e.buf.val (addr sel.exit) mark))
        s0 (x86Init addr (initialMachine sel m0)) := by
  obtain ⟨out, e, addr, he, hb, hzero, hsim⟩ := x86_emit_ops_sim e0 ops labels safepoints pb hf hl hbuf hsize
  exact ⟨out, e, addr, he, hb, hzero, fun _ ho =>
    compiler_correct_selected hs ha chosen hsim ho hstart hr hinv (x86Init addr) (x86Init_match addr _ rfl)⟩

end BeamcProofs.Sim.EndToEnd
