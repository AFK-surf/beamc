import BeamcProofs.Top.BootEntryNarrow
import BeamcProofs.Top.NativeFinishExports
import BeamcProofs.Top.ImportResolvesExportReal

/-!
# `exportsAgree_all`: the image's export table agrees with the source's (APPLY-CALLEE-AGREE v3)

A dynamic call (`apply`, a fun call to an export) resolves `m:f/a` at run time through the loaded
image's export table (`img.entries`), and in the source through the source export table. On every
certified run, for every name:

* **image to source**: an image entry `x` belongs to the callee the link's `exportId` selects. That
  callee resolves as `ImportResolvesExport` says (the source and lifted export tables take `m:f/a`
  as it), and `x` is the callee's x-entry in the image function table (`img.funcs`). The encoder
  check `export_row_ok` compares each row's `+20` word with `out.funcs[fid].xentry`
  (`FinishExports.exports_of_finish`). The certified validator's `exports_certified` makes export
  keys unique and function ids their indices (`verify_certified_exports`), so the row the runtime
  finds in the sorted table names the same function as the linker's first match in
  `exports` order.
* **the function class**: the source exports `m:f/a` as a function iff the image has an entry for
  it. The source-to-image half is narrow BOOT-ENTRY's argument (`exportsEntered_narrow`). The
  image-to-source half is the first item's `ImportResolvesExport`. So `img.entries = none` means the
  source's name is a builtin or undefined. V5's `Stmt.applyCalleeAgree` tells those apart through
  `link.builtin` / `link.fallbackBuiltin`.

This file is outside `Top/ImportResolvesExportReal.lean` because `BootExportNarrow` imports that
file.
-/

namespace BeamcProofs.Top.ExportsAgree

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.General
open BeamcProofs.Top.BootExportNarrow
open BeamcProofs.Top.BootEntryNarrow
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programLink_exportId)

/-- The linker's first match in `exports` order, as a `find?`. -/
private theorem findSome_eq_find_map (m f a : Nat) :
    ∀ l : List (Std.U32 × Std.U32 × Std.U32 × ssa.FuncId),
    l.findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = f ∧ arity.val = a then some id else none) =
    (l.find? fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a).map (·.2.2.2)
  | [] => rfl
  | ⟨r1, r2, r3, r4⟩ :: l => by
    rw [List.findSome?_cons, List.find?_cons, findSome_eq_find_map m f a l]
    by_cases h : r1.val = m ∧ r2.val = f ∧ r3.val = a
    · simp [h.1, h.2.1, h.2.2]
    · have hb : ¬ ((r1.val == m && r2.val == f && r3.val == a) = true) := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        tauto
      simp [h, hb]

/-- `exportId` is the function of the first export row with the key. -/
theorem exportId_eq_find (core : ssa.SsaProgram) (m f a : Nat) :
    (programLink (funIndex := none) core).exportId m f a =
      (core.exports.val.find? fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a).map
        (·.2.2.2) := by
  rw [programLink_exportId]
  exact findSome_eq_find_map m f a core.exports.val

/-- `x86FuncAt` names a function below the bound whose x-entry is the address. -/
private theorem x86FuncAt_some {out : BeamcCore.Verify.encode.CompiledProgram} {n : Nat}
    {w : BitVec 64} {g : Nat} (h : x86FuncAt out n w = some g) :
    g < n ∧ x86XEntryOf out g = w.toNat := by
  unfold x86FuncAt at h
  split at h
  · rename_i ex
    cases h
    exact Nat.find_spec ex
  · cases h

/-- An image entry is never `0` (`Image.ofCompiled` reads `0` as no entry). -/
private theorem entries_ne_zero {out : BeamcCore.Verify.encode.CompiledProgram} {m f a x : Nat}
    (h : (Image.ofProgram out).entries m f a = some x) : x ≠ 0 := by
  simp only [Image.ofProgram, Image.ofCompiled, Option.bind_eq_some_iff] at h
  obtain ⟨e, -, h⟩ := h
  split at h
  · cases h
  · cases h
    assumption

/-- **An image entry's export row**: the first row of the selected program with its key names a selected function, and
the entry is that function's x-entry. It is not `0`. -/
theorem entry_row {End : Type} {ends : BeamcCore.Orch.PipelineEnds End} {eR e1 : End} {mach : mach.PhysMachProgram}
    {target : Target} {out : BeamcCore.Verify.encode.CompiledProgram}
    (finished : BeamcCore.Orch.finish_checked ends eR mach target true = ok (.Ok out, e1)) {m f a x : Nat}
    (found : (Image.ofProgram out).entries m f a = some x) :
    x ≠ 0 ∧ ∃ r, mach.exports.val.find? (fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a) = some r ∧
      r.2.2.2.val < mach.functions.val.length ∧
      ∃ fn, out.funcs.val[r.2.2.2.val]? = some fn ∧ fn.xentry.val = x := by
  have nz := entries_ne_zero found
  obtain ⟨g, hg, hat, hx, -⟩ := FinishExports.exports_of_finish ends eR mach target out e1 finished rfl m f a x found
  obtain ⟨out', w, sites, steps, rets, hv, -, -⟩ :=
    FinishExports.finish_exports_same ends eR mach target true out e1 finished
  obtain ⟨hids, -, -⟩ := BeamcProofs.EncodeVerify.Certified.verify_certified_exports mach out' w _ (by simpa using hv)
  -- the export row `machFuncOfExport` reads, and its function index
  unfold machFuncOfExport at hg
  cases hfind : mach.exports.val.find?
      (fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a) with
  | none => simp [hfind] at hg
  | some r =>
    obtain ⟨r1, r2, r3, fid⟩ := r
    simp only [hfind, Option.bind_eq_bind, Option.bind_some] at hg
    obtain ⟨glt, gid, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hg
    have idx := hids g _ (List.getElem?_eq_getElem glt)
    have gfid : g = fid.val := by
      simp only [beq_iff_eq] at gid
      omega
    refine ⟨nz, _, rfl, by rw [← gfid]; exact glt, ?_⟩
    -- the x-entry
    obtain ⟨-, xe⟩ := x86FuncAt_some hat
    rw [hx] at xe
    unfold x86XEntryOf at xe
    rw [← gfid]
    cases hfun : out.funcs.val[g]? with
    | none =>
      rw [hfun] at xe
      simp only [Option.map_none, Option.getD_none] at xe
      exact absurd xe.symm nz
    | some fn =>
      rw [hfun] at xe
      simp only [Option.map_some, Option.getD_some] at xe
      exact ⟨fn, rfl, xe⟩

/-- **The image entry is the x-entry of the callee the linker selects.** -/
theorem entry_xentry {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {m f a x : Nat}
    (found : img.entries m f a = some x) :
    ∃ callee, (programLink (funIndex := none) st.core).exportId m f a = some callee ∧
      ∃ ma ar, img.funcs[callee.val]? = some (x, ma, ar) := by
  have coreExports := machCoreExports prod raw target witness st img bm run
  obtain ⟨eR, extra, e1, -, -, out, finished, rfl, -⟩ := run
  rw [CertMode.certified (mode := bm)] at finished
  obtain ⟨-, r, hfind, -, fn, hfun, xe⟩ := entry_row finished found
  refine ⟨r.2.2.2, ?_, fn.mod_atom.val, fn.arity.val, ?_⟩
  · rw [exportId_eq_find, ← coreExports, hfind]
    rfl
  · simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hfun, xe]

/-- **`ImportResolvesExport` on a certified run** (`importResolvesExport_real`'s argument, from the
run's own `lift_program`, `lift_prepare` and projection instead of a `Setting`). -/
theorem importResolvesExport_run {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {link : Frontend.Linkage}
    (linkNames : link.names = st.core.atom_table.val)
    (exact : LiftVisibleExports.BifFirstExactN link link.names)
    {source : LiftGuard.SourceProgram} (sourceOf : SourceProgramOf link st.beam source)
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    (links : LiftSsaExt.program st.core (linkExternal link) funIndex = some lifted)
    {m f a : Nat} {callee : ssa.FuncId} (selected : (programLink (funIndex := none) st.core).exportId m f a = some callee) :
    ∃ spc tpc, ImportResolvesExport st.core source lifted m f a callee spc tpc := by
  have notBuiltin :=
    exportsNotBuiltin_narrow coreIdsUnique prod raw target witness st img link bm run linkNames exact
  have unique := coreIdsUnique prod raw target witness st img bm run
  obtain ⟨eR, extra, e1, compiled, -, -⟩ := run
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  obtain ⟨g, _, gAt, gid, gMod, gFun, _⟩ :=
    export_function_named_of_lift compiled.lifted prepares selected
  obtain ⟨tpc, calleeAt⟩ := Opt.Extracted.CoreToFullSsa.programLink_callee_of_function gAt gid
  obtain ⟨-, -, entry⟩ := programLink_callee_parts calleeAt
  rw [gMod] at entry
  obtain ⟨spc, sourceExport⟩ := core_export_source labelsUniqueF0 compiled.liftedCertified prepares
    (decoded_of_compiled compiled) projects linkNames unique selected (notBuiltin _ _ _ _ selected)
  exact ⟨spc, tpc, selected, ⟨g, calleeAt, gMod, gFun⟩, sourceExport,
    lifted_exports_of_some links selected entry⟩

/-- A source export as a function has an image entry (narrow BOOT-ENTRY's argument, per name). -/
theorem entry_of_source_export {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {link : Frontend.Linkage}
    (linkNames : link.names = st.core.atom_table.val)
    (exactTable : LiftVisibleExports.BifFirstExactN link link.names)
    {source : LiftGuard.SourceProgram} (sourceOf : SourceProgramOf link st.beam source)
    {m f a spc : Nat} (exported : source.tables.exports m f a = .function spc) :
    ∃ x, img.entries m f a = some x := by
  have bifTable : LiftVisibleExports.OtpBifTable link (alloc.vec.Vec.deref st.core.atom_table) := by
    apply LiftVisibleExports.otpBifTable_of_n
    rw [BeamcProofs.Ssa.deref_val, ← linkNames]
    exact LiftVisibleExports.otpBifTableN_of_exact exactTable
  have run' := run
  obtain ⟨eR, extra, e1, compiled, extraRun, finished⟩ := run'
  have shown := sourceExportsVisible prod raw target witness st img link bm run linkNames bifTable source
    sourceOf _ _ _ _ exported
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  rw [LiftSourceNames.canonical_exports] at exported
  obtain ⟨k, mB, mc, mBAt, mcAt, mcAtom, e, eMem, named, arity⟩ := source_export_origin projects exported
  have planProg : plan.prog = st.beam := by
    obtain ⟨plan', prepared, planProg, _⟩ := LiftProgram.lift_program_tables compiled.lifted
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    subst e
    exact planProg
  rw [planProg] at mBAt
  have decoded := decoded_of_compiled compiled
  obtain ⟨row, member, hm, hn, ha⟩ := export_core_row labelsUniqueF0 compiled.liftedCertified prepares decoded
    projects linkNames (coreIdsUnique prod raw target witness st img bm run) mBAt mcAt eMem named
    (fun q h1 h2 h3 => shown q (h1.trans mcAtom) h2 (h3.trans arity))
  rw [← machCoreExports prod raw target witness st img bm run] at member
  obtain ⟨x, found⟩ := machExportsImaged prod raw target witness st img bm run row member
  rw [hm, mcAtom, hn, ha, arity] at found
  exact ⟨x, found⟩

/-- **`exportsAgree_all`** (APPLY-CALLEE-AGREE v3, the function class; V5's `Stmt.applyCalleeAgree`
bridges `img.entries` to the machine's `exportOf`). On every certified run, for a linkage named by
the core's atom table whose builtins are the BIF-first table:
* an image entry `x` of `m:f/a` belongs to the callee `exportId` selects, which both export tables
  of the lift hop resolve (`ImportResolvesExport`), and `x` is that callee's x-entry in `img.funcs`
  (the row's first component, `CompiledFunc.xentry`: the start of the boxed entry `encode::x86_64::encode_xentry`
  emits, which `XEntryPost` describes, not the C-ABI wrapper or op 0 of the function's body);
* the source exports `m:f/a` as a function iff the image has an entry for it. -/
theorem exportsAgree_all :
    ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
      CertifiedRun prod raw target witness st img →
      ∀ (link : Frontend.Linkage), link.names = st.core.atom_table.val →
        LiftVisibleExports.BifFirstExactN link link.names →
      ∀ source, SourceProgramOf link st.beam source →
      ∀ funIndex lifted, LiftSsaExt.program st.core (linkExternal link) funIndex = some lifted →
      ∀ m f a,
        (∀ x, img.entries m f a = some x →
          ∃ callee spc tpc, (programLink (funIndex := none) st.core).exportId m f a = some callee ∧
            ImportResolvesExport st.core source lifted m f a callee spc tpc ∧
            ∃ ma ar, img.funcs[callee.val]? = some (x, ma, ar)) ∧
        ((∃ spc, source.tables.exports m f a = .function spc) ↔ (img.entries m f a).isSome) := by
  intro prod raw target witness st img run link linkNames exact source sourceOf funIndex lifted links m f a
  have imageSide : ∀ x, img.entries m f a = some x →
      ∃ callee spc tpc, (programLink (funIndex := none) st.core).exportId m f a = some callee ∧
        ImportResolvesExport st.core source lifted m f a callee spc tpc ∧
        ∃ ma ar, img.funcs[callee.val]? = some (x, ma, ar) := by
    intro x found
    obtain ⟨callee, selected, funcs⟩ := entry_xentry run found
    obtain ⟨spc, tpc, resolves⟩ :=
      importResolvesExport_run run linkNames exact sourceOf links selected
    exact ⟨callee, spc, tpc, selected, resolves, funcs⟩
  refine ⟨imageSide, ⟨?_, ?_⟩⟩
  · rintro ⟨spc, exported⟩
    obtain ⟨x, found⟩ := entry_of_source_export run linkNames exact sourceOf exported
    rw [found]
    rfl
  · intro isSome
    obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp isSome
    obtain ⟨_, spc, _, _, resolves, _⟩ := imageSide x found
    exact ⟨spc, resolves.2.2.1⟩

end BeamcProofs.Top.ExportsAgree
