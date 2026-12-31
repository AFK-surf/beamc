/-
# `F.regLt` from a certified x86-64 build (owner P2)

K2's x86-64 op facts (`Top/NativeOpFacts.lean`, `regLt`) need every `CallInd` / `TailJmpInd`
register of the instance's program below 16 (the 4-bit encoding `emit_op` uses). `check_func_cert`'s
check 66 (`register_class_ok`, x86-64 `op_class_ok`: `CallInd { reg } / TailJmpInd { reg } →
gpr16`) refuses any other; the strict linear checker runs it on every selected function of a
certified build (`CompileSpec.strictChecked`).
-/
import BeamcProofs.Sim.F0.CertBridgeSpec
import BeamcProofs.Sim.F0.CertBridgeClass

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Sim.F0.CertBridge BeamcProofs.Sim.F0.CertCheck

/-- **`F.regLt`**: in a certified x86-64 build, every `CallInd` / `TailJmpInd` register of a Lean
program whose functions are the selected program's ops is below 16 (check 66). -/
theorem regLt_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false)
    (x86 : target = .LinuxX86_64) {P : BeamcProofs.Sim.MachEv.Prog}
    (hfuncs : P.funcs = st.mach.functions.val.map (·.ops.val)) :
    ∀ f k r, (∃ n, P.opAt f k = some (.CallInd r n)) ∨ P.opAt f k = some (.TailJmpInd r) →
      r.val < 16 := by
  intro f k r hop
  obtain ⟨op, hat, hcase⟩ : ∃ op, P.opAt f k = some op ∧
      ((∃ n, op = .CallInd r n) ∨ op = .TailJmpInd r) := by
    rcases hop with ⟨n, h⟩ | h
    · exact ⟨_, h, .inl ⟨n, rfl⟩⟩
    · exact ⟨_, h, .inr rfl⟩
  unfold BeamcProofs.Sim.MachEv.Prog.opAt at hat
  rw [hfuncs, List.getElem?_map] at hat
  cases hf : st.mach.functions.val[f]? with
  | none => simp [hf] at hat
  | some mf =>
    have hg : f < st.mach.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
    have hops : mf.ops.val[k]? = some op := by simpa [hf] using hat
    obtain ⟨mc, -, strict⟩ := compiled.strictChecked cert linear
    obtain ⟨-, -, -, acc⟩ := check_program_strict_ok strict
    obtain ⟨j, hj⟩ := usize_of_lt hg
    subst hj
    obtain ⟨_, c, -, hc⟩ := acc j hg
    obtain ⟨lf, x, -, -, hmf, -, ar, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc, -⟩ :=
      check_func_cert_ok hc
    have hreg := register_class_ok_absFx ar hrc
    rw [List.getElem?_eq_getElem hg] at hf
    cases hf
    have hk : (absFx x (archOfTarget target)).ops[k]? = some op := by
      rw [absFx_ops, hmf]
      exact hops
    exact indReg_of_opClass (registerClassB_at hreg (by rw [absFx_arch, x86]; rfl) hk) hcase

end BeamcProofs.Top.General
