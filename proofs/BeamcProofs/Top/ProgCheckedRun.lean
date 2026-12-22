/-
# `ProgChecked` for a certified run, from `CompileSpec` alone (owner P1)

The single entry K2's `nativeMachEv_x86`'s `ahead` input / V2's `guardAhead_of_progChecked` read. Its premises are:

* `compiled`, `cert`: the certified run (`CompileSpec` in a certified build mode). The strict
  linear check (`strictChecked`) and the lowered program's recheck (`rechecked`) are its
  fail-closed checks; the atom tables (`atomsEq_of_compileSpec`), the selected header
  (`selHeader_of_compileSpec`) and the Bridge (`strictMirror_of_compileSpec`) follow from them.
* `inst`: K2's instance values (`InstVals`; `rfl` for `instX86`).
* `built`: the lowered program's full-form translation, linked against the runtime.
* `table`: the runtime's BIF table, TCB row `R-RT-BIFTABLE` (`OtpBifTableN`).
-/
import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.Top.ProgCheckedExports

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (OtpBifTableN)
open BeamcProofs.Top
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.Narrow

/-- **`ProgChecked` for a certified run.** -/
theorem progChecked_of_compileSpec {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages} {i : MachEvInst}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false)
    (inst : InstVals target st i)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex =
      some code)
    (table : OtpBifTableN link (alloc.vec.Vec.deref (lowOf st).atom_table).val)
    (litSees : LitSees st i.prog) :
    ProgChecked (archOf target) i.prog
      (certOf (strictMirror_of_compileSpec compiled cert linear inst) (lowOf st)) (lowOf st) code
      st.mach.atom_table.val (fnsOf st) i.thunkOf i.unpack := by
  obtain ⟨_mc, -, strict⟩ := compiled.strictChecked cert linear
  have atoms := atomsEq_of_compileSpec compiled cert
  exact progChecked_of_strict inst strict (compiled.rechecked cert)
    (strictMirror_of_compileSpec compiled cert linear inst) (selHeader_of_compileSpec compiled cert linear)
    (hexp_of_compileSpec compiled cert (atoms.1.trans atoms.2.1) built table inst) litSees

/-- **The entry-param `Term` premise of `certOf_entryParamsTerm`** for a certified run, from the
strict check's per-function shape (`e67`: E1's `entryParamsTerm_of_strict`, reason 67; once it is on
main, K2 passes `fun h _ hg => entryParamsTerm_of_strict h hg`). -/
theorem entryTerm_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false)
    (e67 : ∀ {ctx : Slice U64},
      BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low target st.mach ctx =
        .ok (.Ok ()) →
      ∀ (g : Nat), g < st.mach.functions.val.length →
        ∃ lf b0,
          st.low.functions.val[g]? = some lf ∧ lf.ssa.blocks.val[0]? = some b0 ∧
          ∀ v ∈ b0.params.val, lf.ssa.val_types.val[v.val]? = some .Term) :
    ∀ (g : Nat) (f : ssa.SsaFunction), (fnsOf st)[g]? = some f → ∀ b0, f.blocks.val[0]? = some b0 →
      ∀ v ∈ b0.params.val, f.val_types.val[v.val]? = some .Term := by
  intro g f hf b0 hb0 v hv
  obtain ⟨_mc, -, strict⟩ := compiled.strictChecked cert linear
  obtain ⟨-, sameLen, -, -⟩ := BeamcProofs.Sim.F0.CertBridge.check_program_strict_ok strict
  rw [fnsOf, List.getElem?_map] at hf
  cases e : st.low.functions.val[g]? with
  | none => rw [e] at hf; cases hf
  | some lf0 =>
    rw [e] at hf
    have hf' : lf0.ssa = f := Option.some.inj hf
    subst hf'
    have hlt : g < st.low.functions.val.length := (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨lf, b1, hlf, hb1, ht⟩ := e67 strict g (by rw [sameLen]; exact hlt)
    rw [e] at hlf
    obtain rfl := Option.some.inj hlf
    rw [hb1] at hb0
    obtain rfl := Option.some.inj hb0
    exact ht v hv

end BeamcProofs.Top.General
