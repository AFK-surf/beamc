import BeamcProofs.RouteB.Checker.AbsorbedOf
import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.RouteB.Checker.CutDead
import BeamcProofs.Top.CutCalls

/-!
# No reachable state is at a `Trap`, from the accepted program (DEAD-NO-TRAP; LV)

`WalkPos.noTrap_followed` reads, for each function, the static facts `FnFacts`. Here they come from the
acceptance (`fnFacts_of`): the function's context is `cutCtxOf`, its listed paths `pathsOf`, its call table
`CallsOf`. `noTrap_reach` then has the shape `CutDead.not_dead` asks: a path of the machine from the boot is a
finite run (`exists_traj`), and every run is followed.

What a followed run still owes at its boundaries is `WalkPos.BoundaryOwes`, by row: `absorbed` and `tail`
MACRO-FACTS, `moved` and `notEdge` EMPTY-STEPS; and `stub` (T6).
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

/-- **`FnFacts` of an accepted function.** `link`, `lits`, `stat`: the linked
program's facts of the function. -/
theorem fnFacts_of {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) {P : WProg World}
    (hX : P.X g = cutCtxOf E p t g d) (hprog : P.prog = E.prog) (hpaths : P.paths g = pathsOf (P.X g))
    (hW : CallsOf (P.X g) target (P.W g)) (ops : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (link : (P.X g).LinkOk) (lits : (P.X g).LitFacts)
    (takes : ∀ n, BeamcProofs.RouteB.Checker.LitLeaves.TakesLit d.mf n → (E.litAddr n.val).isSome = true)
    (stat : ∀ Es : Env, EnvTyped (P.X g).f Es → Es.literal = (P.X g).link.literal →
      (P.X g).SrcNames Es → Statics (P.X g) Es) : FnFacts P g where
  func := by rw [hX]; rfl
  prog := by rw [hX, hprog]; rfl
  code := ops
  paths := by rw [hpaths]; exact pathsOf_spec _
  acc := by rw [hX]; exact acc_cutCtxOf hd E p t takes
  ends := hW.ends
  cutLabel := hW.cutLabel
  edgeCut := hW.edgeCut
  edgePc := hW.edgePc
  cutOf := hW.cutOf
  cutNum b r h hne := by
    obtain ⟨hcuts, -⟩ := checkMachListed_meta hd.listed
    rw [hX] at h ⊢
    have hcuts : d.cert.cut.cuts.val.length ≤ 2 ^ 32 := hcuts
    rcases BeamcProofs.CertCheck.BootAccept.find_cut_some
        (by rw [BeamcProofs.CertCheck.SegprodTrace.vec_deref_val]; exact hcuts) h with h1 | ⟨t, ht⟩
    · exact absurd h1 hne
    · exact ⟨t, by rw [← BeamcProofs.CertCheck.SegprodTrace.vec_deref_val]; exact ht⟩
  cutAt := hW.cutAt
  start ci h := by
    obtain ⟨fr, hfr, hs⟩ := hW.start
    obtain ⟨l, b, c0, hc, hb0, hb1, h0, ha, hl⟩ := hs ci h
    refine ⟨b, c0, ?_, h0, ha, hl⟩
    by_cases hz : l.1.val = 0
    · rw [hb0 hz]
      exact BeamcProofs.CertCheck.CutFrame.cutOff_entry hc hz
    · rw [hb1 hz]
      exact BeamcProofs.CertCheck.CutFrame.cutOff_framed hc hz hfr
  link := link
  lits := lits
  stat := stat

/-- **`TableOf` of an accepted function**, from its call table: what MACRO-FACTS' `absorbed` and `tail` are read
off (`AbsorbedOf.boundaryOwes_of`). -/
theorem tableOf_of {target : BeamcCore.Opt.Target} {g : Nat} {P : WProg World}
    (hW : CallsOf (P.X g) target (P.W g)) (ops : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (below : BeamcProofs.CertCheck.SegprodTrace.LabelsBelow (P.W g).mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val) :
    BeamcProofs.RouteB.Checker.AbsorbedOf.TableOf P g :=
  ⟨ops, hW.inv, below, uniq, hW.noErr⟩

variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}

/-- **DEAD-NO-TRAP**: no reachable running state is at a `Trap` (`CutDead.not_dead`'s `noTrap`). -/
theorem noTrap_reach (follow : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ)
    (at' : ∀ τ, MacroFacts.FollowedAt (follow τ)) (hP : MacroWindow.ProducerOf P)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (pos : ∀ (τ : Traj (edgeW P mabi) s0) n, InLen τ.len n → (τ.st n).outcome = .running →
      BoundaryOwes (follow τ) n)
    (stub : ∀ (τ : Traj (edgeW P mabi) s0) n, InLen τ.len n → (τ.st n).outcome = .running →
      ∀ j, j ≤ n → InStub P τ.st j → NoTrap P (τ.st j)) :
    ∀ k tr t, RelSeg (edgeW P mabi) s0 k tr t → t.outcome = .running →
      P.prog.opAt t.func t.m.pc ≠ some .Trap := by
  intro k tr t path run
  obtain ⟨τ, hl, rfl, -⟩ := exists_traj path
  have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
  exact noTrap_followed (follow τ) (at' τ) hP fn len lastNoCall unw hin run (pos τ k hin run)
    (stub τ k hin run) k (Nat.le_refl _)

end BeamcProofs.Top.CutNoTrap
