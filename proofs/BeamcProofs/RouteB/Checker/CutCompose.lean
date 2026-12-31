import BeamcProofs.RouteB.Checker.MachSim
import BeamcProofs.Refine.EndsUpTo
import BeamcProofs.Sim.F0.Hop

/-!
# The obligations of the cut hop's `Checked` instances (LV)

The lowered resumed step (`low`), the boot obligation on `machSem` (`BootOb`), and `Obligations`' fields one by one
(`RankOb`, `StartOb`, `DeterminedOb`, `StepOb`, `ExitFinalOb`), as the per-function and the whole-program instance prove
them (`CutPathsOf`, `CutStepGlue`, `CutExitGlue`, `CutWhole`).

The hop itself is not composed here. It is per run: `CutWholeRuns` / `CutSelHop.runFacts_followed` give the facts of
each followed run and `Refine/HopOfRuns` the one hop (`CutSelHop.selHopX86_cut`). The earlier composition on `machSem`,
through one structure of named premises, was never met and is gone.
-/

namespace BeamcProofs.RouteB.Checker.CutCompose

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents)

variable {World : Type}

/-- The lowered resumed step. -/
abbrev low (runtime : Runtime World) (code : FullSsa.Program) := resumeStep (FullSsa.step runtime code)

/-- **The boot** (rule 12): every boot state of a safe source run enters a cut contract with the
lowered initial state (the source's safety, `SafeFrom`, is carried by the path invariant: the src
walk's rows step only from a state that does not get stuck, P2 rule 8). -/
def BootOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable World)
    (runtime : Runtime World) (code : FullSsa.Program) (cert : MachRel.Cert)
    (C : Checked (machSem arch abi prog tbl runtime code)) : Prop :=
  ∀ (s0 : MachEv.State World) (f : Nat) (fc : MachRel.FuncCert) (process : Process World)
    (args : List FullVal), MachEv.Init arch abi prog f s0 → cert.funcs s0.func = some fc →
    Sim.F0.BootOk arch abi prog runtime s0 fc process args →
    SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
    ∃ x, RelI C x (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0

/-- The obligations on `C`, one per field of `Obligations`. -/
def RankOb {S : Sem} (C : Checked S) : Prop := ∀ p ∈ C.paths, RankOk C.M C.cutRank p.shape

def StartOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c σs σt, C.Contract c σs σt →
    (∀ π, C.Inv c π 0 σs σt) ∧ ∃ p ∈ C.paths, Extends p c (fun _ => 0) 0

def DeterminedOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c π i b p q, p ∈ C.paths → q ∈ C.paths →
    Extends p c π i → Extends q c π i → p.choice i = b → q.choice i = b →
    p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
    (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut)

def StepOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs, S.erase evs = S.erase ev ∧
        (if p.shape.src i then S.SrcPlus σs evs σs' else σs' = σs ∧ evs = []) ∧
        (if i + 1 < p.shape.len then C.Inv c (push π i (p.choice i)) (i + 1) σs' σt'
         else C.Contract p.shape.endCut σs' σt' ∨ C.Exit σs' σt')

def ExitFinalOb {S : Sem} (C : Checked S) : Prop :=
  ∀ σs σt ev σt', C.Exit σs σt → ¬ S.tgtStep σt ev σt'

end BeamcProofs.RouteB.Checker.CutCompose
