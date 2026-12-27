import BeamcProofs.Top.MakeFunSourceOfImage

/-!
# What the image's lambdas are in the lowered program (CALL-APPLY-RUN, `ApplyLink.lambda`)

`erlang:apply/2` of a local fun enters the fun's code at the x-entry its descriptor holds, with the arguments and then
the captured values. A represented fun is in the object's lambda table (`Image.lambdaCode`), which names it by module
atom, FunT index, arity and capture count. This file says what a certified run knows of it:

* `closure_of_row`: a linked local fun row of the image at a function's x-entry is a closure the selected program
  builds (`MachClosure`);
* `closure_of_lambdaCode`, `closure_of_funIndexOf`: so of every lambda of the object, and of every function the image
  gives a FunT index;
* `closure_module`: the image's module of that function is the closure's;
* `lambda_lowered`: a lambda's arity and captures are at most 256, and the one function of its module that has its FunT
  index is the lowered program's local fun of that index, of as many parameters, all terms.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.ImageLambdas

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.Orch.LocalFuns (MachClosure)

section Rows
variable {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
  {beam : BeamcCore.Lift.beam.BeamProgram} (m : mach.PhysMachProgram) (target : Target)
  (img : BeamcCore.Verify.encode.CompiledProgram)
  (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok img, e1))
  (linked : LinkedRowsChecked beam m img)
include h linked

/-- **A linked local fun row at a function's x-entry is a closure of the selected program.** -/
theorem closure_of_row {x n mod index g : Nat} {cf : BeamcCore.Verify.encode.CompiledFunc}
    (hmem : ((x, n, mod), index) ∈ (Image.ofProgram img).localFuns) (hcf : img.funcs.val[g]? = some cf)
    (hx : cf.xentry.val = x) (hnz : x ≠ 0) : MachClosure m target mod g n := by
  obtain ⟨tail, first, rowsN, hL, -, hiff, hlinked⟩ :=
    Orch.LocalFuns.finish_checked_linked_rows ends e0 e1 m target true img h
  obtain ⟨keys, fi, ff, -, -, hidx, -⟩ := linked
  have hloc : (Image.ofProgram img).localFuns =
      (rowsOf tail.val first.val rowsN.val).zip (rowIndicesOf tail.val first.val rowsN.val) := by
    simp [Image.ofProgram, hL]
  rw [hloc] at hmem
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hmem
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

/-- **A lambda of the object is a closure of the selected program**: function `g` of the image, of the lambda's module,
with its arity and captures as parameters, whose FunT index in the image is the lambda's. -/
theorem closure_of_lambdaCode {obj : Image} (funcs : obj.funcs = (Image.ofProgram img).funcs)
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
  rw [rows] at hmem
  have closure := closure_of_row ends e0 e1 m target img h linked hmem hcf hx hnz
  obtain ⟨keys, fi, ff, -, -, hidx, -⟩ := linked
  obtain ⟨cf', k, hcf', hk, -, uniq⟩ :=
    Orch.LocalFuns.closure_row_funIndex ends e0 e1 m target true img h hidx closure
  rw [hcf] at hcf'
  obtain rfl := Option.some.inj hcf'
  have same := congrArg Prod.snd (uniq _ hmem hx.symm)
  exact ⟨g, cf, hg, hcf, ha, closure, by rw [hk]; exact congrArg some same.symm⟩

/-- **A function the image gives a FunT index is a closure of the selected program.** -/
theorem closure_of_funIndexOf {g index : Nat} (found : (Image.ofProgram img).funIndexOf g = some index) :
    ∃ mod n, MachClosure m target mod g n := by
  unfold Image.funIndexOf at found
  rw [Option.bind_eq_bind] at found
  obtain ⟨f, hf, found⟩ := Option.bind_eq_some_iff.mp found
  rw [Option.bind_eq_bind] at found
  obtain ⟨⟨⟨x, n, mod⟩, i⟩, hrow, -⟩ := Option.bind_eq_some_iff.mp found
  have key := List.find?_some hrow
  simp only [beq_iff_eq] at key
  have hmem := List.mem_of_find?_eq_some hrow
  simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, List.getElem?_map,
    Option.map_eq_some_iff] at hf
  obtain ⟨cf, hcf, rfl⟩ := hf
  have hx : cf.xentry.val = x := key.symm
  obtain ⟨rows, hL, hfun, -⟩ := ClosureKeyUnique.linked_rows_find ends e0 e1 m target true img h
  have hloc : (Image.ofProgram img).localFuns = rows := by simp [Image.ofProgram, hL]
  obtain ⟨cf0, -, h0, nz⟩ := hfun _ (hloc ▸ hmem)
  exact ⟨mod, n, closure_of_row ends e0 e1 m target img h linked hmem hcf hx (by
    have h0 : cf0.xentry.val = x := h0
    rw [← h0]
    exact nz)⟩

omit linked in
/-- **The image's module of a closure's function is the closure's.** -/
theorem closure_module {mod g n : Nat} (closure : MachClosure m target mod g n)
    {cf : BeamcCore.Verify.encode.CompiledFunc} (hcf : img.funcs.val[g]? = some cf) : cf.mod_atom.val = mod := by
  obtain ⟨f, hf, hfm, -⟩ := closure
  obtain ⟨out0, w, ⟨sites, addrs, rets⟩, hlay, -, hfuncs⟩ :=
    Orch.finish_checked_layout ends e0 e1 m target true img h
  obtain ⟨-, -, hall⟩ := ProgOfImageX86.layout_tables hlay
  obtain ⟨f', cf', hf', hcf', e⟩ := hall g (List.getElem?_eq_some_iff.mp hf).1
  rw [hf] at hf'
  rw [← hfuncs, hcf] at hcf'
  cases hf'
  cases hcf'
  rw [e]
  exact hfm

end Rows

/-- **A lambda of the image in the lowered program** (`ApplyLink.lambda`; see the module doc). -/
theorem lambda_lowered {raw : List (Slice Std.U8)} {target : Target} {wit : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {mode : Std.U64} [CertMode mode]
    (cs : CompileSpec mode raw target wit extra st) {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out) {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {World : Type} {arch : Arch} {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable World}
    (image : ProgOfImage arch obj literals bootRet prog tbl) (lambdas : literals.lambda = obj.lambdaCode)
    {external : Exports} {lowered : FullSsa.Program}
    (built : programExt (lowOf st) external (some st.funIndex) = some lowered)
    {certs : Slice certfmt.Cert} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low target st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    {m index arity n : Nat} {code : UInt64} (found : prog.literals.lambda m index arity n = some code) :
    arity + n ≤ 256 ∧ ∀ fn, prog.modAtom fn = m → prog.funIndexAt fn = some index →
      fn < st.mach.functions.val.length ∧ ∃ lf : lower_rt.LowFunction, st.low.functions.val[fn]? = some lf ∧
        m = lf.ssa.mod_atom.val ∧ lowered.funs m index = some ⟨baseOf (lowOf st) lf.ssa, ⟨arity, n⟩⟩ ∧
        lf.ssa.param_types.val.length = arity + n ∧ ∀ t ∈ lf.ssa.param_types.val, t = .Term := by
  have cert : certified mode = true := CertMode.certified
  obtain ⟨-, -, -, -, _, -, -, hfuncs, -, -, -, hrows, -⟩ := driver
  rw [image.literals, lambdas] at found
  obtain ⟨g, cf, -, hcf, ha, closure, hidx⟩ :=
    closure_of_lambdaCode _ _ _ _ _ _ hfin linked hfuncs hrows found
  obtain ⟨f, lf, cf', k', hf, hfi, hfm, hfb, hlf, hli, hlm, hlp, hcf', hk, hkey, hle, har⟩ :=
    MakeFunLinkOfImage.closure_params cs hfin linked closure
  rw [hcf] at hcf'
  obtain rfl := Option.some.inj hcf'
  rw [hidx] at hk
  obtain rfl := Option.some.inj hk
  have params : lf.ssa.param_types.val.length = arity + n := by omega
  obtain ⟨mf, hmf, -⟩ := id closure
  have few := CutNparams.nparams_le_max_of_cut h g mf hmf
  rw [MakeFunLinkOfImage.sel_nparams cs hmf hlf, params] at few
  refine ⟨few, fun fn hm hi => ?_⟩
  -- the function is the lambda's: a module has one function of an index
  have eg : fn = g := by
    rw [image.funIndexAt] at hi
    have hi' : (Image.ofProgram out).funIndexOf fn = some index := by
      rw [← hi]
      unfold Image.funIndexOf
      rw [hfuncs, hrows]
    obtain ⟨mod', n', closure'⟩ := closure_of_funIndexOf _ _ _ _ _ _ hfin linked hi'
    obtain ⟨-, -, cf2, k2, -, -, -, -, -, -, -, -, hcf2, hk2, hkey2, -, -⟩ :=
      MakeFunLinkOfImage.closure_params cs hfin linked closure'
    rw [hi'] at hk2
    obtain rfl := Option.some.inj hk2
    have mod2 := closure_module _ _ _ _ _ _ hfin closure' hcf2
    have row2 : obj.funcs[fn]? = some (cf2.xentry.val, cf2.mod_atom.val, cf2.arity.val) := by
      rw [hfuncs]
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf2]
    rw [image.modAtom, row2] at hm
    have hm : cf2.mod_atom.val = m := hm
    rw [mod2.symm.trans hm] at hkey2
    exact MakeFunSourceOfImage.funIndex_unique cs hkey (by rw [hkey2]; rfl)
  -- the lowered program's fun table has it
  rw [eg]
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := cs.functionIds
  have row : (lowOf st).functions.val[g]? = some lf.ssa := by
    rw [lowOf_functions]
    simp only [fnsOf, List.getElem?_map, hlf, Option.map_some]
  have conv : lf.ssa.conv = .Boxed := by
    rw [← hfb]
    refine MakeFunSourceOfImage.lowered_conv (CertMode.lowerRt (mode := mode)) cs.lowered (i := g) ?_ hlf
    rw [optimized_eq_core cs.optimized cert]
    exact hf
  obtain ⟨pc, callee, funs⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.funs_funIndex (table := st.funIndex)
    (id := lf.ssa.id) (g := lf.ssa) (index := index) (n := n) (by rw [hli]; exact row) rfl
    (by rw [hlm, hli]; exact hkey)
    (fun other _ _ keyed => by
      rw [hlm] at keyed
      rw [hli]
      exact MakeFunSourceOfImage.funIndex_unique cs hkey keyed) conv (by omega)
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_callee_table] at callee
  have base := (baseOf_spec ids row).1
  rw [callee] at base
  obtain rfl : pc = baseOf (lowOf st) lf.ssa := (Prod.mk.inj (Option.some.inj base)).2
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_eq_with] at built
  have tab := (BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables built).2.1
  refine ⟨(List.getElem?_eq_some_iff.mp hmf).1, lf, hlf, hlm.symm, ?_, params, fun t ht => ?_⟩
  · rw [tab, ← hlm, funs, params, Nat.add_sub_cancel]
  · -- every parameter is a term, as in the lifted program
    obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions cs.lowered
    obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hlf
    have hp : g < st.optimized.functions.val.length := by omega
    have same := (Sim.SsaToMach.LowerRtProgram.DomainShape.certified_ids (CertMode.lowerRt (mode := mode))
      (each g hg hp)).2
    rw [hgv] at same
    rw [same] at ht
    refine CutEntryTerms.lift_param_types cs.lifted g st.optimized.functions.val[g] ?_ t ht
    rw [← optimized_eq_core cs.optimized cert]
    exact List.getElem?_eq_getElem hp

end BeamcProofs.Top.ImageLambdas
