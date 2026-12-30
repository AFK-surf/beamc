import BeamcProofs.RouteB.Checker.RtOutPrim
import BeamcProofs.Top.CutCallers

/-!
# `PrimOk` of a certified run's CUT program (EXC-RAW, PRIM-OF-IMAGE)

`primOk_wprog`: the premise `RtOutPrim.prim_site` takes, at the whole program of the accepted data (`CutProg.wprog`), at
every `CallRt Prim` the producer accepted:

* the descriptor argument is the word the function's `PrimDesc` loaded (`prim_desc_before_value`), and the
  linked program's table has that descriptor's code there. The second half is the premise `PrimsLinked`
  (PRIM-OF-IMAGE), which `PrimOfImage.primsLinked_inst` proves at a finished encoding;
* the count argument is the count the producer read (`count_before_value_straight`);
* the check the producer asked after the call leads into a propagation code (`PropCodeOf.code_of_check`), of a length
  the run has.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutPrim

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.PropCodeOf (code_of_check)
open BeamcProofs.RouteB.Checker.RtOutPrim (PrimOk)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.RouteB.E2 (LineRun Straight arg_of_ri count_before_value_straight lineRun_env lineRun_keeps
  prim_desc_before_sound straight_cons)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode (codeFacts_of)

variable {World : Type}

/-- A program that calls no primitive asks nothing of its image. -/
theorem primOk_of_none {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ProgStat P mabi row sigs) (no : ∀ g pc sp, P.prog.opAt g pc ≠ some (.CallRt .Prim sp)) : PrimOk P := by
  intro g hg _ _ cl _ n0 hop _ _ _ _ _
  refine absurd ?_ (no g cl.pos.val n0)
  simp only [MachEv.Prog.opAt, (S.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
  exact cl.atOp.trans (congrArg some hop)

theorem machStep_primDesc {ops : List beamc_core.mach.MachOp} {m m' : MState} {d : U8} {l : U32}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.PrimDesc d l)) : m'.regs d.val = m.env.prims l := by
  cases h <;> simp_all [MState.set, MState.adv]

/-- **What `prim_desc_before` found is the register's value at `pos`**: the word of the descriptor `l` it read, on every
straight-line run into `pos` from the `PrimDesc` it found. -/
theorem prim_desc_before_value {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} {r : U8}
    {pk : U32 × alloc.vec.Vec U64} (h : mach_verify.segprod.prim_desc_before mf pos r = ok (some pk)) :
    ∃ j l pd, j < pos.val ∧ Straight mf.ops.val j pos.val ∧ mf.ops.val[j]? = some (.PrimDesc r l) ∧
      mf.prims.val[l.val]? = some pd ∧
      encode.prim_key pd = ok pk ∧ ∀ st, LineRun mf.ops.val st j pos.val →
        (st pos.val).regs r.val = (st pos.val).env.prims l := by
  obtain ⟨j, l, pd, hj, hop, hpd, hkey, nw⟩ := prim_desc_before_sound h
  refine ⟨j, l, pd, hj, straight_cons hop trivial nw, hop, hpd, hkey, fun st run => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  have hd' : pos.val = (j + 1) + d := hd
  have s := machStep_primDesc (run.step j le_rfl hj) (by rw [run.pc j le_rfl hj.le]; exact hop)
  have e := (run.step j le_rfl hj).env_eq
  rw [hd'] at nw run ⊢
  rw [lineRun_env d (run.mono (Nat.le_succ j)), e]
  exact (lineRun_keeps d (run.mono (Nat.le_succ j)) nw).trans s

/-- **The linked program has the selected program's primitives** (PRIM-OF-IMAGE, `PrimOfImage.primsLinked_inst`): the
word a function loads for a descriptor `l` it uses names, in the image's primitive table, the code `encode.prim_key`
gives that descriptor. -/
def PrimsLinked (prog : MachEv.Prog) (mach' : BeamcCore.Mach.mach.PhysMachProgram) : Prop :=
  ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf →
    ∀ (j : Nat) (d : U8) (l : U32), mf.ops.val[j]? = some (.PrimDesc d l) →
      ∀ pd (code : U32) (key : alloc.vec.Vec U64), mf.prims.val[l.val]? = some pd →
        encode.prim_key pd = ok (code, key) →
        prog.primOf ((prog.consts g).prims l).toNat = some code.val

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}

/-- **The image's primitives are the producer's, at a certified run's CUT program.** -/
theorem primOk_wprog (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (U : CutCallers.UlensOk E.prog rd.ulens) (I : PrimsLinked E.prog mach') :
    PrimOk (wprog E p t mach'.functions.val.length D W rd) := by
  intro g hg ci m cl hC n0 hop code key r1 hr1 hdesc
  have hg : g < mach'.functions.val.length := hg
  have hC : (W g).C ci m = some cl := hC
  have hr1 : (W g).p0.ri.args.val[1]? = some r1 := hr1
  have hdesc : mach_verify.segprod.prim_desc_before (W g).mf cl.pos r1 = ok (some (code, key)) := hdesc
  have calls := A.calls g hg
  have ci_lt := A.dom g hg ci m cl hC
  have hpf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  refine ⟨?_, fun r2 k hr2 hk => ?_, fun chk => ?_⟩
  · obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primOf (E.arch.arg (ms cl.pos.val) 1).toNat = some code.val
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact I g _ hpf j r1 l hop' pd code key hpd hkey
  · have hr2 : (W g).p0.ri.args.val[2]? = some r2 := hr2
    obtain ⟨j, hj, str, main⟩ := count_before_value_straight hk
    refine ⟨j, hj, str, fun ms run => ?_⟩
    show E.arch.arg (ms cl.pos.val) 2 = k.bv
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr2]
    exact main ms run
  · intro chk
    obtain ⟨l, imm, K, o1, hz⟩ := chk
    obtain ⟨code', F⟩ := codeFacts_of st L A hg
    obtain ⟨pcs, h1, h2, h3, h4⟩ := code_of_check F K o1 (.inr hz)
    exact ⟨_, pcs, code', U g _ _ code' h2.1 (by omega), h2, h3, h4, _, imm, o1, hz⟩

end BeamcProofs.Top.CutPrim
