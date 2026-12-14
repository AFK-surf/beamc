import BeamcProofs.Top.General
import BeamcProofs.Top.CertifiedX86Only

/-!
`certifiedX86Only_all`: the row name `General.stages.tsv` and `Stmt.nativeMachEv`'s docstring use
for `CERT-X86-ONLY`, the extracted certified orchestration's refusal of every target but
linux-x86_64 (`Orch.compileProgram_certified_nonX86`).
-/

namespace BeamcProofs.Top.General

/-- **`Stmt.certifiedX86Only`** (`CERT-X86-ONLY`). -/
theorem certifiedX86Only_all : Stmt.certifiedX86Only :=
  fun prod raw target witness h => Orch.compileProgram_certified_nonX86 prod raw target witness h

end BeamcProofs.Top.General
