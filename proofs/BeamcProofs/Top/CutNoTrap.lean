import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.RouteB.Checker.CutDead
import BeamcProofs.Top.CutCalls

/-!
# No reachable state is at a `Trap`, from the accepted program (DEAD-NO-TRAP; LV)

`WalkPos.noTrap_followed` reads, for each function, the static facts `FnFacts`. Here they come from the
acceptance (`fnFacts_of`): the function's context is `cutCtxOf`, its listed paths `pathsOf`, its call table
`CallsOf`. `noTrap_reach` then has the shape `CutDead.not_dead` asks: a path of the machine from the boot is a
finite run (`exists_traj`), and every run is followed.

What a followed run still owes at its boundaries is `RunPos`, by row: `absorbed` and `tail` MACRO-FACTS, `moved`
EMPTY-STEPS, `unwB` UNW-BOUNDARY, `stub` T6.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutNoTrap

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.NoTrapRun
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym (Env EnvTyped)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutCalls

variable {World : Type}

/-- **`FnFacts` of an accepted function.** `ty`: SRC-TYPED and VAL-UNIQ; `link`, `lits`, `stat`: the linked
program's facts of the function. -/
theorem fnFacts_of {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (ty : d.TypedRun) (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) {P : WProg World}
    (hX : P.X g = cutCtxOf E p t g d) (hprog : P.prog = E.prog) (hpaths : P.paths g = pathsOf (P.X g))
    (hW : CallsOf (P.X g) target (P.W g)) (ops : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (link : (P.X g).LinkOk) (lits : (P.X g).LitFacts)
    (stat : ∀ Es : Env, EnvTyped (P.X g).f Es → Es.literal = (P.X g).link.literal →
      Es.names = (P.X g).names.names → Statics (P.X g) Es) : FnFacts P g where
  func := by rw [hX]; rfl
  prog := by rw [hX, hprog]; rfl
  code := ops
  paths := by rw [hpaths]; exact pathsOf_spec _
  acc := by rw [hX]; exact acc_cutCtxOf hd ty E p t
  ends := hW.ends
  cutLabel := hW.cutLabel
  link := link
  lits := lits
  stat := stat

variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}

/-- **What a followed run owes at its boundaries up to `n`** (named premises of `noTrap_followed`). -/
structure RunPos {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (n : Nat) : Prop where
  /-- UNW-BOUNDARY. -/
  unwB : ∀ L j σs k, k < n → P.unw L j σs (τ.st k) → B P τ.st (k + 1)
  /-- MACRO-FACTS (`WalkReach.absorbedAt_of`). -/
  absorbed : ∀ g, g < P.nfun → ∀ i, i < n → AbsorbedAt P τ.st g i
  /-- EMPTY-STEPS. -/
  moved : ∀ k, k ≤ n → B P τ.st k → ∀ g pin ci y,
    OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E) g pin ci y (k, F.E k) →
    ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l
  /-- MACRO-FACTS. -/
  tail : ∀ k, k < n → B P τ.st k → ∀ g pin ci y,
    OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E) g pin ci y (k, F.E k) →
    ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (τ.st k) d y → B P τ.st (k + 1)
  /-- T6. -/
  stub : ∀ j, j ≤ n → InStub P τ.st j → NoTrap P (τ.st j)

/-- **DEAD-NO-TRAP**: no reachable running state is at a `Trap` (`CutDead.not_dead`'s `noTrap`). -/
theorem noTrap_reach (follow : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ)
    (at' : ∀ τ, MacroFacts.FollowedAt (follow τ)) (hP : MacroWindow.ProducerOf P)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (pos : ∀ (τ : Traj (edgeW P mabi) s0) n, InLen τ.len n → (τ.st n).outcome = .running →
      RunPos (follow τ) n) :
    ∀ k tr t, RelSeg (edgeW P mabi) s0 k tr t → t.outcome = .running →
      P.prog.opAt t.func t.m.pc ≠ some .Trap := by
  intro k tr t path run
  obtain ⟨τ, hl, rfl, -⟩ := exists_traj path
  have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
  have h := pos τ k hin run
  exact noTrap_followed (follow τ) (at' τ) hP fn len lastNoCall hin run unw h.unwB h.absorbed h.moved h.tail
    h.stub k (Nat.le_refl _)

end BeamcProofs.Top.CutNoTrap
