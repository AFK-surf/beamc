import BeamcProofs.Top.CutHeapRow
import BeamcProofs.Top.MakeFunLinkOfImage

/-!
# A process start at a local fun: the function and its records (`BOOT-CLOSURE`)

`spawn(fun () -> ... end)` starts a process at the x-entry of a lambda, with the call's arguments and then the captured
values in the argument registers. The object names that x-entry by module atom, FunT index, arity and capture count
(`Image.lambdaCode`, what `FullRepr` reads of a closure's descriptor), no export does. This file says what the compile
run knows of the function there:

* `lambda_rows`: its index `g` in every stage, the FunT index table's row for it, and its parameter count, which is the
  arity plus the captures;
* `input_entry`: the lifted program's full-form translation has the fun, with the same signature;
* `lowered_entry`: an entry of the lowered program's fun table at that index is `g`'s base;
* `wired_local`: `CutMachBoot.machBoot_wiring_cut` for such a start.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutLocalBoot

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf (certCut cutFuncCert)
open BeamcProofs.Top.CutHeapRow (BootFacts)
open BeamcProofs.Top.Orch.LocalFuns (MachClosure)
open private decodedMember from BeamcProofs.Top.ImageFuns

/-- **A lambda of the object is a closure of the selected program**: function `g` of the image, of the lambda's module,
with its arity and captures as parameters, whose FunT index in the image is the lambda's. -/
theorem closure_of_lambdaCode {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    {beam : BeamcCore.Lift.beam.BeamProgram} (m : mach.PhysMachProgram) (target : Target)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok img, e1))
    (linked : LinkedRowsChecked beam m img) {obj : Image} (funcs : obj.funcs = (Image.ofProgram img).funcs)
    (rows : obj.localFuns = (Image.ofProgram img).localFuns) {mod index arity n : Nat} {code : UInt64}
    (found : obj.lambdaCode mod index arity n = some code) :
    ∃ (g : Nat) (cf : BeamcCore.Verify.encode.CompiledFunc),
      obj.funcs[g]? = some (code.toNat, mod, arity + n) ∧ img.funcs.val[g]? = some cf ∧
      cf.arity.val = arity + n ∧ MachClosure m target mod g n ∧ (Image.ofProgram img).funIndexOf g = some index := by
  obtain ⟨g, hg, hmem, hnz⟩ := ClosureLambda.lambdaCode_spec found
  have hg' := hg
  rw [funcs] at hg'
  simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, List.getElem?_map,
    Option.map_eq_some_iff, Prod.mk.injEq] at hg'
  obtain ⟨cf, hcf, hx, -, ha⟩ := hg'
  obtain ⟨tail, first, rowsN, hL, -, hiff, hlinked⟩ :=
    Orch.LocalFuns.finish_checked_linked_rows ends e0 e1 m target true img h
  obtain ⟨keys, fi, ff, -, -, hidx, -⟩ := linked
  have hloc : (Image.ofProgram img).localFuns =
      (rowsOf tail.val first.val rowsN.val).zip (rowIndicesOf tail.val first.val rowsN.val) := by
    simp [Image.ofProgram, hL]
  rw [rows] at hmem
  -- the lambda's row, and the function the rows find by its x-entry
  have closure : MachClosure m target mod g n := by
    have hmem' := hmem
    rw [hloc] at hmem'
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hmem'
    rw [List.getElem?_zip_eq_some] at hr
    obtain ⟨hr1, -⟩ := hr
    simp only [rowsOf, List.getElem?_map] at hr1
    obtain ⟨r1, hr1, e1'⟩ := Option.map_eq_some_iff.mp hr1
    obtain ⟨hrlt, hrv1⟩ := List.getElem?_eq_some_iff.mp hr1
    rw [List.getElem_range] at hrv1
    subst hrv1
    rw [List.length_range] at hrlt
    simp only [Prod.mk.injEq] at e1'
    obtain ⟨rx, rn, rm⟩ := e1'
    have row := ImageFuns.tailFuns_row hrlt hcf (by rw [hx]; exact hnz) (hx.trans rx.symm)
      (hlinked _ _ hidx r hrlt).1
    rw [rn, rm] at row
    exact (hiff rfl mod g n).mp row
  obtain ⟨cf', k, hcf', hk, -, uniq⟩ := Orch.LocalFuns.closure_row_funIndex ends e0 e1 m target true img h hidx closure
  rw [hcf] at hcf'
  obtain rfl := Option.some.inj hcf'
  have same := congrArg Prod.snd (uniq _ hmem hx.symm)
  exact ⟨g, cf, hg, hcf, ha, closure, by rw [hk]; exact congrArg some same.symm⟩

/-- **The function of a lambda of the object along a compile run** (see the module doc): function `g` of every stage. -/
structure LambdaRows (st : Stages) (obj : Image) (mod index arity n : Nat) (code : UInt64) (g : Nat) : Prop where
  xentry : obj.funcs[g]? = some (code.toNat, mod, arity + n)
  core : ∃ f : ssa.SsaFunction, st.core.functions.val[g]? = some f ∧ f.id.val = g ∧ f.mod_atom.val = mod ∧
    f.conv = .Boxed ∧ f.param_types.val.length = arity + n
  low : ∃ lf : lower_rt.LowFunction, st.low.functions.val[g]? = some lf ∧ lf.ssa.id.val = g ∧
    lf.ssa.mod_atom.val = mod ∧ (General.entryOf lf.ssa).length = arity + n
  mach : ∃ mf : mach.PhysMachFunction, st.mach.functions.val[g]? = some mf ∧ mf.nparams.val = arity + n
  key : st.funIndex mod g = some (index, n)
  /-- No other function of the module has the FunT index. -/
  unique : ∀ id k, st.funIndex mod id = some (index, k) → id = g

/-- **`LambdaRows` of every lambda of a compile run's object.** -/
theorem lambda_rows {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image} {bm : Std.U64} [CertMode bm]
    (run : CertifiedRun prod raw target witness st img bm) (agrees : DriverAgrees obj img)
    {mod index arity n : Nat} {code : UInt64} (found : obj.lambdaCode mod index arity n = some code) :
    ∃ g, LambdaRows st obj mod index arity n code g := by
  obtain ⟨_, _, _, spec, _, out, hfin, rfl, linked⟩ := run
  rw [CertMode.certified (mode := bm)] at hfin
  obtain ⟨-, -, -, -, _, -, -, hfuncs, -, -, -, hrows, -⟩ := agrees
  obtain ⟨g, cf, xentry, hcf, ha, closure, hidx⟩ :=
    closure_of_lambdaCode _ _ _ _ _ _ hfin linked hfuncs hrows found
  obtain ⟨f, lf, cf', k, hf, hfi, hfm, hfb, hlf, hli, hlm, hlp, hcf', hk, hkey, hle, har⟩ :=
    MakeFunLinkOfImage.closure_params spec hfin linked closure
  rw [hcf] at hcf'
  obtain rfl := Option.some.inj hcf'
  rw [hidx] at hk
  obtain rfl := Option.some.inj hk
  have params : f.param_types.val.length = arity + n := by omega
  obtain ⟨mf, hmf, -⟩ := closure
  obtain ⟨⟨h0, -, hp, hpt, -⟩, -⟩ := BeamcProofs.Ssa.verify_struct lf.ssa
    (CutEntryTerms.recheck_code (spec.rechecked (CertMode.certified (mode := bm))) g lf hlf)
  refine ⟨g, xentry, ⟨f, hf, hfi, hfm, hfb, params⟩, ⟨lf, hlf, hli, hlm, ?_⟩,
    ⟨mf, hmf, by rw [MakeFunLinkOfImage.sel_nparams spec hmf hlf, hlp, params]⟩, hkey, ?_⟩
  · simp only [General.entryOf, List.getElem?_eq_getElem h0, Option.map_some, Option.getD_some]
    rw [hp, ← hpt, hlp, params]
  · -- the module's FunT names one function per index
    intro id k' other
    obtain ⟨plan, prepared, planProg, -, -⟩ :=
      BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
    rw [Stages.funIndex_of_prepared prepared] at hkey other
    obtain ⟨p, M, mc, atK, hmc, firstK, fe, entry, callee, named, hcallee, hfeI, -⟩ :=
      LiftFunIndex.funIndexOf_some hkey
    have atK' := atK
    rw [List.getElem?_zip_eq_some, planProg] at atK'
    obtain ⟨_, d, hd, rfl⟩ :=
      decodedMember spec.decoded M (by rw [← spec.program]; exact List.mem_of_getElem? atK'.1)
    obtain ⟨indicesDistinct, -⟩ := DecodeProj.funs_unique_of_decoded hd
    have keyed : (LiftFunIndex.funIndexOf plan mc.mod_atom.val id).map Prod.fst = some fe.index.val := by
      rw [hmc, other, hfeI]; rfl
    rw [LiftMakeFunLink.funIndexOf_unique atK firstK indicesDistinct entry named keyed, hcallee]

section

variable {st : Stages} {obj : Image} {mod index arity n g : Nat} {code : UInt64}

/-- The fun table of a full-form translation is its link's. -/
theorem funs_of_ext {p : ssa.SsaProgram} {external : Exports}
    {table : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {program : FullSsa.Program}
    (full : programExt p external table = some program) : program.funs = (programLink p table).funs := by
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_eq_with] at full
  exact (BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables full).2.1

/-- **The translation of the lifted program has the fun of every lambda**, with the lambda's signature. -/
theorem input_entry (rows : LambdaRows st obj mod index arity n code g) {external : Exports}
    {input : FullSsa.Program} (full : programExt st.core external (some st.funIndex) = some input) :
    ∃ entry, input.funs mod index = some entry ∧ entry.signature = ⟨arity, n⟩ := by
  obtain ⟨f, hf, hfi, rfl, boxed, params⟩ := rows.core
  obtain ⟨pc, -, at'⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.funs_funIndex (table := st.funIndex) (id := f.id)
    (g := f) (index := index) (n := n) (by rw [hfi]; exact hf) rfl (by rw [hfi]; exact rows.key)
    (fun other _ _ keyed => by
      rw [hfi]
      obtain ⟨⟨i, k⟩, row, same⟩ := Option.map_eq_some_iff.mp keyed
      obtain rfl : i = index := same
      exact rows.unique _ k row) boxed (by omega)
  refine ⟨_, by rw [funs_of_ext full]; exact at', ?_⟩
  show (⟨f.param_types.val.length - n, n⟩ : FunSignature) = ⟨arity, n⟩
  rw [params, Nat.add_sub_cancel]

/-- **An entry of the lowered program's fun table at a lambda's index is the base of its function.** -/
theorem lowered_entry (rows : LambdaRows st obj mod index arity n code g)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st)) {external : Exports} {lowered : FullSsa.Program}
    (built : programExt (lowOf st) external (some st.funIndex) = some lowered) {entry : LocalFunEntry}
    (at' : lowered.funs mod index = some entry) :
    ∃ fc, (certCut st.low (lowOf st)).funcs g = some fc ∧ fc.entry.length = arity + n ∧
      (⟨mod, entry.pc⟩ : Point) = ⟨fc.modAtom, fc.base⟩ := by
  obtain ⟨lf, hlf, -, hlm, params⟩ := rows.low
  rw [funs_of_ext built] at at'
  obtain ⟨f, k, pc, row, -, keyed, -, -, callee, rfl⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.funs_some at'
  rw [rows.unique _ _ keyed] at row
  have lowRow : (lowOf st).functions.val[g]? = some lf.ssa := by
    rw [lowOf_functions]
    simp only [fnsOf, List.getElem?_map, hlf, Option.map_some]
  rw [lowRow] at row
  obtain rfl := Option.some.inj row
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_callee_table] at callee
  have base := (baseOf_spec ids lowRow).1
  rw [callee] at base
  have pcIs : pc = baseOf (lowOf st) lf.ssa := (Prod.mk.inj (Option.some.inj base)).2
  refine ⟨cutFuncCert (lowOf st) lf.ssa, by simp only [certCut, hlf, Option.map_some], params, ?_⟩
  simp only [cutFuncCert, Point.mk.injEq]
  exact ⟨hlm.symm, pcIs⟩

/-- **The boot wiring at a local fun** (`machBoot_wiring_cut`'s conclusion): a machine start at the lambda's function,
with as many arguments as arity and captures together, none of them raw, has the hop's `Init`, certificate, `BootOk`
and entry point. -/
theorem wired_local {W : Type} {i : MachEvInst} {runtime : Runtime W} (B : BootFacts st)
    (rows : LambdaRows st obj mod index arity n code g) {external : Exports} {lowered : FullSsa.Program}
    (built : programExt (lowOf st) external (some st.funIndex) = some lowered) {entry : LocalFunEntry}
    (at' : lowered.funs mod index = some entry) {args : List FullVal} (width : args.length = arity + n)
    (accepted : args.all (CallRep.accepts .term) = true) {process : Process W} {s0 : MachEv.State W}
    (mb : MachBootAt i g args process s0) :
    ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ (certCut st.low (lowOf st)).funcs s0.func = some fc ∧
      BootOk i.arch i.abi i.prog runtime s0 fc process args ∧
      (⟨mod, entry.pc⟩ : Point) = ⟨fc.modAtom, fc.base⟩ := by
  obtain ⟨fc, hfc, count, point⟩ := lowered_entry rows B.ids built at'
  exact ⟨g, fc, mb.init, by rw [mb.init.1]; exact hfc,
    Narrow.bootOk_of_entryParamsTerm (B.terms g fc hfc) (width.trans count.symm) accepted mb.argsRepr mb.world
      mb.mailbox,
    point⟩

end

end BeamcProofs.Top.CutLocalBoot
