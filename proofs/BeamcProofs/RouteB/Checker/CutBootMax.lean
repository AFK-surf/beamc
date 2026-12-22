import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.CertCheck.Inv0Witness
import BeamcProofs.CertCheck.BootMax

/-!
# `bootAt_cut`'s certificate, ABI and link premises are jointly satisfiable: `max(a, b)` (G7, rule 12)

On the hand-written `max` certificate (`Witness.lean`; P3's `BootMax.XmaxW`, LV's
`Inv0Witness` segments), every premise of `bootAt_cut` that is about the certificate, the
checker ABI or the link holds:

* `check_mach_listed` accepts `max`'s certificate on `run`'s arena (`listed_valid`, by `cbv`);
* `FcLink` for the function record `fcMax`, `EntryAbi` on AArch64 (the fixture's argument
  registers `0`, `1` are AArch64's `x0`, `x1`; on x86-64 they are `rdi`, `rsi` = `7`, `6`, which
  the fixture does not use);
* `EntryRegions` from `entryRegions_real`, whose stack-window premises (ENTRY-STACK-WINDOW) hold
  for the fixture's ABI (`stack_lo = stack_hi = 0`) on AArch64 (`raPush = 0`);
* the source's `SafeFrom` is `BootMax.maxSafe`.

The fixture's checker `Abi` (`BeamcProofs.CertCheck.Witness.abi`: `arg_locs = [Reg 0, Reg 1]`, `stack_lo = stack_hi = 0`) is
the hand-written one of `Witness.lean`, **not** what `cut_abi` returns for `max` (`cut_abi` sets
`stack_hi = 8` on every target, which is ENTRY-STACK-WINDOW's `hhi` false on AArch64, and gives the
arch's argument registers). So this shows the premises of `bootAt_cut` are jointly satisfiable, not
that they hold of a production run. What is left are the run's boot facts (`MachEv.Init`, `BootOk`),
which a loaded image supplies: `bootAt_max` states the conclusion from those
alone. The real object (hello88) has no certified image in Lean (the only one is F0's); its half is
the row `CUTWALK-INV0-REAL-WITNESS`.
-/

namespace BeamcProofs.RouteB.Checker.CutBootMax

open Aeneas Aeneas.Std Result BeamcCore.CertCheck
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.Spec FullMachine

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- `check_mach_listed` on `max`'s certificate, from `run`'s arena. -/
def listedR : Result Std.U8 := do
  let (_, _, _, _, ar) ← BeamcProofs.CertCheck.Inv0Witness.pre
  let (c, _) ← certcheck_mach.path_check.check_mach_listed ar maxFn anyVals
    BeamcProofs.CertCheck.Inv0Witness.segsMax maxCert BeamcProofs.CertCheck.Witness.abi
  ok c

-- One declaration per host width, so that each evaluation has its own heartbeat budget.
theorem listedR_valid32 (h : System.Platform.numBits = 32) : listedR = ok 0#u8 := by
  unfold listedR BeamcProofs.CertCheck.Inv0Witness.pre
  conv_lhs => cbv
  rfl

theorem listedR_valid64 (h : System.Platform.numBits = 64) : listedR = ok 0#u8 := by
  unfold listedR BeamcProofs.CertCheck.Inv0Witness.pre
  conv_lhs => cbv
  rfl

theorem listedR_valid : listedR = ok 0#u8 :=
  System.Platform.numBits_eq.elim listedR_valid32 listedR_valid64

/-- **`check_mach_listed` accepts `max`'s certificate.** -/
theorem listed_valid : ∃ ar ar', certcheck_mach.path_check.check_mach_listed ar maxFn anyVals
    BeamcProofs.CertCheck.Inv0Witness.segsMax maxCert BeamcProofs.CertCheck.Witness.abi = ok (opt_verify.VALID, ar') := by
  have h := listedR_valid
  unfold listedR at h
  obtain ⟨⟨_, _, _, _, ar⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c, ar'⟩, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hc : c = 0#u8 := Result.ok_injective h
  subst hc
  exact ⟨ar, ar', by rw [hp, BeamcProofs.CertCheck.Inv0Witness.valid_eq]⟩

variable {World : Type}

/-- `max`'s function record. -/
def fcMax : BeamcProofs.Sim.MachRel.FuncCert where
  fn := maxFn
  modAtom := 0
  base := 0
  entry := [(0#u32 : Std.U32), (1#u32 : Std.U32)]
  opAt := fun _ => none
  retOpAt := fun _ => none
  loc := fun _ _ => none
  locAcross := fun _ _ => none

abbrev Xa (runtime : Runtime World) (prog : BeamcProofs.Sim.MachEv.Prog)
    (tbl : BeamcProofs.Sim.MachEv.AbiTable World) : CutCtx World :=
  BeamcProofs.CertCheck.BootMax.XmaxW runtime BeamcProofs.Sim.MachEv.Arch.a64 prog tbl

theorem fcLink_max (runtime : Runtime World) (prog : BeamcProofs.Sim.MachEv.Prog)
    (tbl : BeamcProofs.Sim.MachEv.AbiTable World) : FcLink (Xa runtime prog tbl) fcMax :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem entryAbi_max (runtime : Runtime World) (prog : BeamcProofs.Sim.MachEv.Prog)
    (tbl : BeamcProofs.Sim.MachEv.AbiTable World) : EntryAbi (Xa runtime prog tbl) where
  block0 := ⟨_, rfl, rfl⟩
  nodup := by
    show ([(0#u32 : Std.U32), (1#u32 : Std.U32)].map (fun e : U32 => e.val)).Nodup
    decide
  argRegs := by
    intro j r h
    rcases j with _ | _ | j
    · change some (BeamcCore.Opt.certfmt.MachLoc.Reg 0#u32) = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) at h
      simp only [Option.some.injEq, BeamcCore.Opt.certfmt.MachLoc.Reg.injEq] at h
      subst h; rfl
    · change some (BeamcCore.Opt.certfmt.MachLoc.Reg 1#u32) = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) at h
      simp only [Option.some.injEq, BeamcCore.Opt.certfmt.MachLoc.Reg.injEq] at h
      subst h; rfl
    · change ([BeamcCore.Opt.certfmt.MachLoc.Reg 0#u32, BeamcCore.Opt.certfmt.MachLoc.Reg 1#u32] : List _)[j + 2]? = _ at h
      simp at h
  inRegs := by
    intro l hl
    change l ∈ [BeamcCore.Opt.certfmt.MachLoc.Reg 0#u32, BeamcCore.Opt.certfmt.MachLoc.Reg 1#u32] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  hasLoc := by
    intro j hj
    change j < 2 at hj
    rcases j with _ | _ | j
    · exact ⟨0#u32, rfl⟩
    · exact ⟨1#u32, rfl⟩
    · omega
  unique := by
    show BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs maxFn
    unfold BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs
    decide
  litTerms := by intro n x h; cases h

/-- **Rule 12 on `max`** (AArch64): from the run's boot facts alone (`Init`, `BootOk` of the
arguments `a`, `b`), the boot state is related to `max a b`'s initial state at the
entry cut. -/
theorem bootAt_max (runtime : Runtime World) (prog : BeamcProofs.Sim.MachEv.Prog)
    (tbl : BeamcProofs.Sim.MachEv.AbiTable World) {paths : List CPath} {M : Nat}
    {cutRank : Nat → Nat} {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {s0 : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init BeamcProofs.Sim.MachEv.Arch.a64
      BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 s0)
    {process : Process World} {a b : _root_.Int64}
    (boot : BeamcProofs.Sim.F0.BootOk BeamcProofs.Sim.MachEv.Arch.a64
      BeamcProofs.Sim.F0.AbiWitness.abiReal prog runtime s0 fcMax process [.i64 a, .i64 b])
    {T : MTrace (Xa runtime prog tbl) BeamcProofs.Sim.F0.AbiWitness.abiReal} {B : Nat → Prop} {Cut : Nat × Nat → Prop}
    {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {k : Nat × Nat} (hT : T.st k.1 = s0)
    -- the run is at a cut point there
    (he0 : Cut k)
    -- the two sides' worlds at the start (CUT-WORLD-AHEAD)
    (ahead : AheadX (Xa runtime prog tbl) (BeamcProofs.CertCheck.BootMax.s0 process a b) s0) :
    ∃ x, RelI (cutChecked (Xa runtime prog tbl) BeamcProofs.Sim.F0.AbiWitness.abiReal paths M
      cutRank T B Cut E W cm ma pw Exit) x (BeamcProofs.CertCheck.BootMax.s0 process a b) k := by
  obtain ⟨ar, ar', acc⟩ := listed_valid
  have hlo0 : 0 ≤ (Xa runtime prog tbl).abi.stack_lo.val := by simp [Xa, BeamcProofs.CertCheck.BootMax.XmaxW, BeamcProofs.CertCheck.BootMax.Xmax, BeamcProofs.CertCheck.Witness.abi, BeamcProofs.CertCheck.Witness.maxCert, BeamcProofs.CertCheck.Witness.vec, BeamcProofs.Sim.MachEv.Arch.a64]
  have hhi : (Xa runtime prog tbl).abi.stack_hi.val ≤ (Xa runtime prog tbl).arch.raPush := by simp [Xa, BeamcProofs.CertCheck.BootMax.XmaxW, BeamcProofs.CertCheck.BootMax.Xmax, BeamcProofs.CertCheck.Witness.abi, BeamcProofs.CertCheck.Witness.maxCert, BeamcProofs.CertCheck.Witness.vec, BeamcProofs.Sim.MachEv.Arch.a64]
  have hra : (Xa runtime prog tbl).arch.raPush ≤ 8 := by simp [Xa, BeamcProofs.CertCheck.BootMax.XmaxW, BeamcProofs.CertCheck.BootMax.Xmax, BeamcProofs.CertCheck.Witness.abi, BeamcProofs.CertCheck.Witness.maxCert, BeamcProofs.CertCheck.Witness.vec, BeamcProofs.Sim.MachEv.Arch.a64]
  exact bootAt_cut (X := Xa runtime prog tbl) acc rfl init hT (fcLink_max runtime prog tbl)
    (entryAbi_max runtime prog tbl) boot (BeamcProofs.CertCheck.BootMax.maxSafe runtime process a b)
    (entryRegions_real init hlo0 hhi hra rfl) he0 ahead

end BeamcProofs.RouteB.Checker.CutBootMax
