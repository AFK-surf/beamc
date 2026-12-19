/-
`IMAGE-DATA` (`Image.funs`, V5; F-A #1451; IMAGE-FUNS): the object's local fun signature table is the
one `compile_program_with` checked. It is keyed as the runtime names a closure, by module atom and
FunT index (`programFuns`), and every closure it names, the run's full-form translation names with
the same signature (`programFuns_included`): `check_linked_indices` checked each linked row's FunT
index and free count against the FunT (`LinkedRowsChecked`). A booted call's arguments, valid for the
object's table (`ExportBoot.entered_valid`, the loader booting with the object's own table,
`META-LOAD`), are then valid for the translation's (`validEntryValue_mono`).
-/
import BeamcProofs.Top.CutHeader
import BeamcProofs.Top.OrchLocalFuns
import BeamcProofs.Top.FunIndexTableSem
import BeamcProofs.Top.Boot
import BeamcProofs.Top.FunIndexDef
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Top.LiftClosureTables
import BeamcProofs.Top.FunctionIds
import BeamcProofs.EncodeVerifyRows
import BeamcProofs.Sim.F0.CertBridgeProgram
import BeamcProofs.Ssa.VerifyWF

namespace BeamcProofs.Top.ImageFuns

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine BeamcProofs.Top
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- A value valid for the empty signature table (no local closure) is valid for every table. -/
theorem validEntryValue_of_none {funs : FunSignatures} {v : FullVal}
    (h : ValidEntryValue (fun _ _ => none) v) : ValidEntryValue funs v := by
  induction h with
  | int n => exact .int n
  | floatBits b => exact .floatBits b
  | atom i => exact .atom i
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | tuple _ ih => exact .tuple ih
  | bitstring s => exact .bitstring s
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | localFun hf _ _ => exact absurd hf (by simp)
  | exportedFun m f a => exact .exportedFun m f a
  | record _ ih => exact .record ih
  | pid i => exact .pid i
  | port i => exact .port i
  | ref i => exact .ref i

/-- A signature table `small` included in `big`: every closure `small` names, `big` names with the
same signature. -/
def FunsIncluded (small big : FunSignatures) : Prop :=
  ∀ m index sig, small m index = some sig → big m index = some sig

/-- A value valid for a table is valid for every table that includes it. -/
theorem validEntryValue_mono {small big : FunSignatures} (sub : FunsIncluded small big) {v : FullVal}
    (h : ValidEntryValue small v) : ValidEntryValue big v := by
  induction h with
  | int n => exact .int n
  | floatBits b => exact .floatBits b
  | atom i => exact .atom i
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | tuple _ ih => exact .tuple ih
  | bitstring s => exact .bitstring s
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | localFun hf _ ih => exact .localFun (sub _ _ _ hf) ih
  | exportedFun m f a => exact .exportedFun m f a
  | record _ ih => exact .record ih
  | pid i => exact .pid i
  | port i => exact .port i
  | ref i => exact .ref i


/-- A closure `programFuns` names comes from a linked row `r` (module `m`, FunT index `index`) and
the function `g` whose x-entry the row names. -/
theorem programFuns_row {out : BeamcCore.Verify.encode.CompiledProgram} {tail : List Std.U8}
    {first rows : Nat}
    (hL : localFunIndexedRows out = some ((rowsOf tail first rows).zip (rowIndicesOf tail first rows)))
    {m index : Nat} {sig : FunSignature} (h : programFuns out m index = some sig) :
    ∃ r < rows, ∃ (g : Nat) (cf : BeamcCore.Verify.encode.CompiledFunc), out.funcs.val[g]? = some cf ∧
      cf.xentry.val ≠ 0 ∧ cf.xentry.val = rdv tail (first + 28 * r) ∧
      rdv tail (first + 28 * r + 8) = m ∧ rdv tail (first + 28 * r + 20) = index ∧
      sig = ⟨cf.arity.val - rdv tail (first + 28 * r + 4), rdv tail (first + 28 * r + 4)⟩ := by
  unfold programFuns at h
  rw [hL] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cf, hcf, h⟩ := Option.bind_eq_some_iff.mp h
  have hsig := (Option.some.inj h).symm
  have hrowm := List.find?_some hrow
  have hrowmem := List.mem_of_find?_eq_some hrow
  have hcfm := List.find?_some hcf
  have hcfmem := List.mem_of_find?_eq_some hcf
  simp only [Bool.and_eq_true, beq_iff_eq] at hrowm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcfm
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hrowmem
  have hkl : k < rows := by
    have := hk; simp [rowsOf, rowIndicesOf] at this; omega
  have hke' : row = ((rowsOf tail first rows).zip (rowIndicesOf tail first rows))[k] := hke.symm
  simp [rowsOf, rowIndicesOf, List.getElem_zip] at hke'
  obtain ⟨g, hg, hge⟩ := List.getElem_of_mem hcfmem
  refine ⟨k, hkl, g, cf, by rw [← hge]; exact List.getElem?_eq_getElem hg, hcfm.1, ?_, ?_, ?_, ?_⟩
  · rw [hcfm.2, hke']
  · rw [← hrowm.1, hke']
  · rw [← hrowm.2, hke']
  · rw [hsig, hke']


/-- The linked-row check of a run: the plan `lift_prepare` builds from the beam program, and tables
`fi` / `ff` `check_linked_indices` accepted `out`'s rows against, whose entry `g` (when a FunT index)
is `funIndexOf plan` of Mach function `g`'s module atom and `FuncId`. -/
theorem linked_funIndexOf {beam : BeamcCore.Lift.beam.BeamProgram} {mach : BeamcCore.Mach.mach.PhysMachProgram}
    {out : BeamcCore.Verify.encode.CompiledProgram} (linked : LinkedRowsChecked beam mach out) :
    ∃ plan, BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan) ∧
      ∃ fi ff : alloc.vec.Vec Std.U32,
        BeamcCore.Orch.closure_rows.check_linked_indices out (alloc.vec.Vec.deref fi)
          (alloc.vec.Vec.deref ff) = ok true ∧
        ∀ (g : Nat) (i f : Std.U32), fi.val[g]? = some i → ff.val[g]? = some f →
          i ≠ BeamcCore.Orch.ssa.program.NO_FUN_INDEX →
          ∃ mf : BeamcCore.Mach.mach.PhysMachFunction, mach.functions.val[g]? = some mf ∧
            LiftFunIndex.funIndexOf plan mf.mod_atom.val mf.id.val = some (i.val, f.val) := by
  obtain ⟨keys, fi, ff, hkeys, htab, hchk⟩ := linked
  unfold BeamcCore.Orch.ssa.program.fun_index_table at htab
  obtain ⟨r, hr, htab⟩ := (BeamcProofs.Top.Orch.bind_eq_ok _ _ _).mp htab
  cases r with
  | Err e => cases Result.ok_injective htab
  | Ok t =>
    have ht := Result.ok_injective htab
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht
    obtain ⟨plan, hplan, hl1, hl2, hrows⟩ := FunIndexTableSem.fun_index_table_val hr
    refine ⟨plan, hplan, fi, ff, hchk, fun g i f hi hf hno => ?_⟩
    have hkv := Orch.LocalFuns.fun_keys_val _ _ hkeys
    have hg1 : g < fi.val.length := (List.getElem?_eq_some_iff.mp hi).1
    have hg2 : g < ff.val.length := (List.getElem?_eq_some_iff.mp hf).1
    have hgk : g < (alloc.vec.Vec.deref keys).val.length := by
      have : (alloc.vec.Vec.deref keys).val.length = fi.val.length := by
        rw [hl1]
      omega
    obtain ⟨a1, a2⟩ := hrows g hgk hg1 hg2
    have hkeq : (alloc.vec.Vec.deref keys).val = keys.val := FunIndexTableSem.deref_val keys
    have hgm : g < mach.functions.val.length := by
      have := hgk; rw [hkeq, hkv, List.length_map] at this; exact this
    refine ⟨mach.functions.val[g], List.getElem?_eq_getElem hgm, ?_⟩
    have hkg : (alloc.vec.Vec.deref keys).val[g] =
        (mach.functions.val[g].mod_atom, mach.functions.val[g].id) := by
      simp only [hkeq, hkv, List.getElem_map]
    rw [hkg] at a1 a2
    have ei : fi.val[g] = i := Option.some.inj ((List.getElem?_eq_getElem hg1).symm.trans hi)
    have ef : ff.val[g] = f := Option.some.inj ((List.getElem?_eq_getElem hg2).symm.trans hf)
    rw [ei] at a1; rw [ef] at a2
    have hno' : i ≠ BeamcCore.Lift.ssa.program.NO_FUN_INDEX := by
      intro e; apply hno; rw [e]
      unfold BeamcCore.Lift.ssa.program.NO_FUN_INDEX BeamcCore.Orch.ssa.program.NO_FUN_INDEX
      rfl
    exact FunIndexTableSem.funIndexOf_of_fun_index a1 a2 hno'


/-! ## Lookups -/

private theorem find?_first {α} {l : List α} {p : α → Bool} {b : α} (h : l.find? p = some b) :
    ∃ k : Nat, l[k]? = some b ∧ p b = true ∧ ∀ j < k, ∀ x, l[j]? = some x → p x = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      simp only [List.find?, hx, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, hx, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | false =>
      simp only [List.find?, hx] at h
      obtain ⟨k, hk, hb, hfirst⟩ := ih h
      refine ⟨k + 1, by simpa using hk, hb, fun j hj y hy => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy; exact hx
      | succ j => exact hfirst j (by omega) y (by simpa using hy)

private theorem find?_of_first {α} {l : List α} {p : α → Bool} {r : Nat} {b : α}
    (at_ : l[r]? = some b) (hb : p b = true)
    (before : ∀ j < r, ∀ x, l[j]? = some x → p x = false) : l.find? p = some b := by
  induction l generalizing r with
  | nil => simp at at_
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      simp [List.find?, hb]
    | succ r =>
      have px : p x = false := before 0 (by omega) x (by simp)
      simp only [List.find?, px]
      exact ih (by simpa using at_) (fun j hj y hy => before (j + 1) (by omega) y (by simpa using hy))

/-- `funIndexOf` read back: the first module of the plan with the atom, and a FunT entry of it whose
label the module's `label_func` maps to the function. -/
theorem funIndexOf_some {plan : BeamcCore.Lift.ssa.program.LiftPlan} {a id index free : Nat}
    (h : LiftFunIndex.funIndexOf plan a id = some (index, free)) :
    ∃ (k : Nat) (m : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
      (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc) ∧ mc.mod_atom.val = a ∧
      (∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
        mc'.mod_atom.val ≠ mc.mod_atom.val) ∧
      ∃ fe ∈ m.funs.val, ∃ callee : Std.U32, mc.label_func.val[fe.label.val]? = some callee ∧
        callee.val = id ∧ fe.index.val = index ∧ fe.num_free.val = free := by
  unfold LiftFunIndex.funIndexOf at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨m, mc⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨fe, hfe, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨k, hk, hmod, hfirst⟩ := find?_first hp
  simp only [decide_eq_true_eq] at hmod
  have member := List.mem_of_find?_eq_some hfe
  have test := List.find?_some hfe
  simp only [decide_eq_true_eq] at test
  obtain ⟨callee, at', same⟩ := Option.map_eq_some_iff.mp test
  refine ⟨k, m, mc, hk, hmod, fun j hj m' mc' hj' => ?_, fe, member, callee, at', same, h.1, h.2⟩
  have := hfirst j hj (m', mc') hj'
  simp only [decide_eq_false_iff_not] at this
  rw [hmod]; exact this

/-- The row `r` of strictly increasing x-entries whose x-entry is function `g`'s is the row
`tailFuns` finds for `g`: under the row's module atom, the row's free count. -/
theorem tailFuns_row {funcs : List BeamcCore.Verify.encode.CompiledFunc} {t : List Std.U8}
    {first rows r g : Nat} {cf : BeamcCore.Verify.encode.CompiledFunc} (hr : r < rows)
    (hcf : funcs[g]? = some cf) (hnz : cf.xentry.val ≠ 0) (hx : cf.xentry.val = rdv t (first + 28 * r))
    (inc : ∀ r' < r, rdv t (first + 28 * r') < rdv t (first + 28 * r)) :
    tailFuns funcs (rowsOf t first rows) (rdv t (first + 28 * r + 8)) g =
      some (rdv t (first + 28 * r + 4)) := by
  have hfind : (rowsOf t first rows).find? (fun q => q.1 == cf.xentry.val) =
      some (rdv t (first + 28 * r), rdv t (first + 28 * r + 4), rdv t (first + 28 * r + 8)) := by
    refine find?_of_first (r := r) ?_ (by simp [hx]) ?_
    · simp [rowsOf, List.getElem?_range hr]
    · intro j hj x hxj
      have hjr : j < rows := by omega
      simp only [rowsOf, List.getElem?_map, List.getElem?_range hjr, Option.map_some,
        Option.some.injEq] at hxj
      subst hxj
      have := inc j hj
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
  simp only [tailFuns, hcf, hnz, ↓reduceIte, hfind]

/-! ## Function headers along the certified chain -/

section Headers
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Sim.SsaToMach.LowerRtProgram BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

/-- What the certified lowering keeps of a function's header: id, module atom and arity. -/
theorem certified_header {f : ssa.SsaFunction} {all : U32} {mode : U64}
    {lf : lower_rt.LowFunction} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) :
    lf.ssa.id = f.id ∧ lf.ssa.mod_atom = f.mod_atom ∧ lf.ssa.arity = f.arity := by
  obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert run
  have header := (certified_function_shape inserted rebuilt).1
  have e1 : lf.ssa.id = g0.id := congrArg (fun h => h.id) header
  have e2 : lf.ssa.mod_atom = g0.mod_atom := congrArg (fun h => h.mod_atom) header
  have e3 : lf.ssa.arity = g0.arity := congrArg (fun h => h.arity) header
  rcases cs with ⟨-, rfl⟩ | ⟨-, -, -, -, hsplit⟩
  · exact ⟨e1, e2, e3⟩
  · obtain ⟨i, m, -, a, -⟩ := BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Outer.split_checked_spec hsplit
    exact ⟨e1.trans i, e2.trans m, e3.trans a⟩

/-- Certified lowering keeps each function's header at its row. -/
theorem lowered_header {p : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low)) :
    ∀ (i : Nat) (lf : lower_rt.LowFunction), low.functions.val[i]? = some lf →
      ∃ f, p.functions.val[i]? = some f ∧ lf.ssa.id = f.id ∧ lf.ssa.mod_atom = f.mod_atom ∧
        lf.ssa.arity = f.arity := by
  obtain ⟨_, _, hlen, each⟩ := lower_program_functions run
  intro i lf hlf
  obtain ⟨hi, hlfv⟩ := List.getElem?_eq_some_iff.mp hlf
  have hp : i < p.functions.val.length := by omega
  refine ⟨p.functions.val[i], List.getElem?_eq_getElem hp, ?_⟩
  have := certified_header cert (each i hi hp)
  rw [hlfv] at this
  exact this

end Headers

/-- The certified verifier's header check (`linear_check_cert`, `function header mismatch`): an
accepted Mach function has the lowered function's id and arity. -/
theorem linear_cert_header {low : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize}
    {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ctx : Slice U64}
    {a} {c : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : BeamcCore.MachVerify.mach_verify.linear.linear_check_cert low i target mf ctx none =
      ok (BeamcCore.MachVerify.mach_verify.linear.LinearVerdict.Accepted a, some c)) :
    ∃ lf, low.functions.val[i.val]? = some lf ∧ mf.id = lf.ssa.id ∧ mf.arity = lf.ssa.arity := by
  unfold BeamcCore.MachVerify.mach_verify.linear.linear_check_cert at h
  obtain ⟨lf, hlf, h⟩ := (Orch.bind_eq_ok _ _ _).mp h
  obtain ⟨hl, hv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hlf
  refine ⟨lf, by rw [hv]; exact List.getElem?_eq_getElem hl, ?_⟩
  obtain ⟨_, -, h⟩ := (Orch.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨b, hb, h⟩ := (Orch.bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    rw [if_pos rfl] at h
    exact absurd (Result.ok_injective h) (by simp)
  | false =>
  rw [if_neg Bool.false_ne_true] at h
  have hid : mf.id = lf.ssa.id := by
    by_contra hne
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, hne] at hb
  refine ⟨hid, ?_⟩
  by_cases c1 : (mf.mod_atom != lf.ssa.mod_atom) = true
  · rw [if_pos c1] at h
    exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg c1] at h
  by_cases c2 : (mf.fun_atom != lf.ssa.fun_atom) = true
  · rw [if_pos c2] at h
    exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg c2] at h
  by_cases c3 : (mf.arity != lf.ssa.arity) = true
  · rw [if_pos c3] at h
    exact absurd (Result.ok_injective h) (by simp)
  first | exact UScalar.eq_of_val_eq (by simpa using c3) | simpa using c3

/-- **The selected function's header** in a certified build: function `g` of the Mach program has
the id and arity of the lowered function `g` (`check_program_strict`), and `g` is below the
verifier's function bound. -/
theorem sel_header_strict {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    (linear : cutSwitch bm = false)
    (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction) (hmf : st.mach.functions.val[g]? = some mf) :
    g < 4294967271 ∧ ∃ lf, st.low.functions.val[g]? = some lf ∧ mf.id = lf.ssa.id ∧
      mf.arity = lf.ssa.arity := by
  obtain ⟨mc, -, strict⟩ := spec.strictChecked (CertMode.certified (mode := bm)) linear
  obtain ⟨hbound, hlen, -, acc⟩ := BeamcProofs.Sim.F0.CertBridge.check_program_strict_ok strict
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hmf
  obtain ⟨i, hi⟩ : ∃ i : Usize, i.val = g := ⟨⟨BitVec.ofNat _ g⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := st.mach.functions.property; scalar_tac)⟩
  subst hi
  refine ⟨by omega, ?_⟩
  obtain ⟨a, c, hlin, -⟩ := acc i hg
  obtain ⟨lf, hlf, hid, har⟩ := linear_cert_header hlin
  rw [hgv] at hid har
  exact ⟨lf, hlf, hid, har⟩

/-- **The selected function's header, Route B** (CUT-SWITCH): `check_program_cut`'s common header
check (#1651c-(a), C2: reason 52, arity, function count; fail closed) on a CUT run. -/
theorem sel_header_cut {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    (cut : cutSwitch bm = true)
    (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction) (hmf : st.mach.functions.val[g]? = some mf) :
    g < 4294967271 ∧ ∃ lf, st.low.functions.val[g]? = some lf ∧ mf.id = lf.ssa.id ∧
      mf.arity = lf.ssa.arity := by
  obtain ⟨fi, code, hcut, hvalid⟩ := spec.cutChecked (CertMode.certified (mode := bm)) cut
  have hv : code = BeamcCore.CertCheck.opt_verify.VALID := by
    revert hvalid
    unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID
    simp
  obtain ⟨hbound, hlen, hdr⟩ := CutHeader.cut_header_of_cut hcut hv
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hmf
  have hl : g < st.low.functions.val.length := by omega
  obtain ⟨hid, har⟩ := hdr g hg hl
  refine ⟨by omega, st.low.functions.val[g], List.getElem?_eq_getElem hl, ?_, ?_⟩
  · rw [← hgv]; exact hid
  · rw [← hgv]; exact har

/-- **The selected function's header** in a certified build, at either selection check: function
`g` of the Mach program has the id and arity of the lowered function `g`, and `g` is below the
verifier's function bound (`check_program_strict`, or `check_program_cut`'s header check). -/
theorem sel_header {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction) (hmf : st.mach.functions.val[g]? = some mf) :
    g < 4294967271 ∧ ∃ lf, st.low.functions.val[g]? = some lf ∧ mf.id = lf.ssa.id ∧
      mf.arity = lf.ssa.arity := by
  cases h : cutSwitch bm
  · exact sel_header_strict spec h g mf hmf
  · exact sel_header_cut spec h g mf hmf

/-- A lifted function's parameter types are its arity (`verify_function`'s header). -/
theorem core_arity {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (i : Nat) (f : BeamcCore.Opt.ssa.SsaFunction) (hf : core.functions.val[i]? = some f) :
    f.param_types.val.length = f.arity.val := by
  obtain ⟨_, -, -, functionsRun, -⟩ := BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables lifts
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by
        have := core.functions.property; have := (List.getElem?_eq_some_iff.mp hf).1; scalar_tac)⟩
  obtain ⟨_, _, _, verified⟩ :=
    (BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_functions_rows functionsRun).2 index f
      (by rw [indexVal]; exact hf)
  have hs := BeamcProofs.Ssa.verify_struct f (LiftHopGeneric.verify_code_of_function verified)
  obtain ⟨_, _, _, hpt, _⟩ := hs.1
  exact hpt

section Closure
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFunIndex (funIndexOf)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)

set_option maxHeartbeats 1600000 in
/-- **A FunT entry's closure entry and function** on the narrow build (`closure_entry_of_narrow`,
with the function `fe`'s label names and its parameter count, `fe.arity`). -/
theorem closure_entry_params {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ BeamcCore.Lift.ssa.program.NONE) :
    (∃ g : BeamcCore.Opt.ssa.SsaFunction, core.functions.val[callee.val]? = some g ∧
      g.param_types.val.length = fe.arity.val) ∧
    ∃ e, (programLink core (some (funIndexOf plan))).funs mc.mod_atom.val fe.index.val = some e ∧
      e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
  have mMem := List.mem_of_getElem? atModule
  have hk := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨_, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  have tab : DecodeProj.TablesNarrow m := by
    have := (DecodeProj.first_untabled_module_ok ht tge k hk).1
    rwa [(List.getElem?_eq_some_iff.mp atModule).2] at this
  have freeFits := tab.funFree fe entry
  obtain ⟨bytes, dm, decodedRun, rfl⟩ := decoded _ mMem
  obtain ⟨indicesDistinct, labelsDistinct⟩ := DecodeProj.funs_unique_of_decoded decodedRun
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked⟩ : ∃ dv, beamc_core.beam.validate.check_labels dm = ok (.Ok dv) := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl⟩
  have defsD := Frontend.check_labels_defs labelsChecked
  obtain ⟨fi, insF, w, i1, lab, insAt, fop, arg2, next, labelOf, lv, wv⟩ :=
    DecodeProj.funs_func_info_of_decoded decodedRun entry
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection dm) i1 = ok (some lab) := by
    rw [← labelOf]; rfl
  obtain ⟨callee', g, calleeAt, _, row, same, module, boxed, params⟩ :=
    LiftFunTEntry.funT_entry_function lifts prepares (LiftFunctionCount.lift_program_ids_nodup lifts)
      atModule atMc (by omega) defsD (ranges _ mMem).1 insAt fop arg2 next labelOfStrip
      (by rw [wv]; exact fe.arity.hBounds)
  rw [lv, labelAt] at calleeAt
  obtain rfl := Option.some.inj calleeAt
  obtain ⟨plan', prepared', planProg, -, -⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared'
    exact (Std.core.result.Result.Ok.inj (Result.ok_injective h))
  have atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (stripReflection dm, mc) := by
    rw [List.getElem?_zip_eq_some, planProg]
    exact ⟨atModule, atMc⟩
  have first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val := by
    intro j lt m' mc' atJ sameAtom
    rw [List.getElem?_zip_eq_some, planProg] at atJ
    have := mod_atoms_distinct lifts prepares narrow atJ.1 atModule atJ.2 atMc sameAtom
    omega
  refine ⟨⟨g, row, by rw [params, wv]⟩, ?_⟩
  exact LiftMakeFunLink.closureEntry_linked atK first labelsDistinct indicesDistinct
    (label_func_injective lifts prepares atMc) entry labelAt real row same (congrArg UScalar.val module)
    boxed (by rw [params, wv]) freeFits

end Closure

private theorem decodedMember {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule}
    (h : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) rs ms) :
    ∀ m ∈ ms, ∃ r decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m inside
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨decoded, ok, rfl⟩ := head
      exact ⟨_, decoded, ok, rfl⟩
    · exact ih m later

/-- **`IMAGE-FUNS`**: every closure the certified image's local fun table names (`programFuns`, by
module atom and FunT index), the run's full-form translation names with the same signature. A
linked row's FunT index and free count are the FunT's (`check_linked_indices`, `LinkedRowsChecked`),
its function is the lifted function the FunT entry names, and the translation's closure table
(`closureEntries` under `some st.funIndex`) has that function with that signature. -/
theorem programFuns_included {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {external : Exports} {input : FullSsa.Program}
    (full : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt st.core external (some st.funIndex) =
      some input) :
    FunsIncluded (programFuns out) (funSignatures input.funs) := by
  intro m index sig h
  -- the linked rows (rodata, E1) and the row of the closure
  obtain ⟨tail, first, rows, hL, -, hiff, hlinked⟩ :=
    Orch.LocalFuns.finish_checked_linked_rows ends eR e1 st.mach target true out hfin
  obtain ⟨r, hr, gi, cf, hcf, hxnz, hx, hm, hidx, hsig⟩ := programFuns_row hL h
  obtain ⟨plan, hplan, fi, ff, hchk, hfun⟩ := linked_funIndexOf linked
  obtain ⟨hinc, hrl⟩ := hlinked (alloc.vec.Vec.deref fi) (alloc.vec.Vec.deref ff) hchk r hr
  obtain ⟨⟨i, hi, hno, hiv⟩, ⟨f, hf, -, hfv⟩⟩ := hrl gi cf hcf hx
  rw [FunIndexTableSem.deref_val] at hi hf
  obtain ⟨mf, hmf, hkey⟩ := hfun gi i f hi hf hno
  -- the row's module is the Mach function's (`check_local_funs`, through `MachClosure`)
  have htf := tailFuns_row hr hcf hxnz hx hinc
  rw [hm] at htf
  obtain ⟨mf', hmf', hmod, -⟩ := (hiff rfl m gi _).mp htf
  rw [hmf] at hmf'
  obtain rfl := Option.some.inj hmf'
  -- the headers along the chain, at the same index `gi`
  obtain ⟨gBound, lf, hlf, hidl, harl⟩ := sel_header spec gi mf hmf
  obtain ⟨fc, hfc, hidc, -, harc⟩ := lowered_header (CertMode.lowerRt (mode := bm)) spec.lowered gi lf hlf
  have hgid : fc.id.val = gi := spec.optimizedIds gi fc hfc
  have opt := spec.optimized
  simp only [OptimizeStep, (CertMode.certified (mode := bm)), ↓reduceIte] at opt
  rw [opt.2] at hfc
  have hparams := core_arity spec.lifted gi fc hfc
  have hmid : mf.id.val = gi := by rw [hidl, hidc]; exact hgid
  -- the FunT entry the table names
  obtain ⟨k, M, mc, atK, hmc, -, fe, entry, callee, named, hcallee, hfeI, hfeF⟩ := funIndexOf_some hkey
  obtain ⟨plan', prepared', planProg, -, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  obtain rfl : plan = plan' := by
    have e := hplan.symm.trans prepared'
    exact Std.core.result.Result.Ok.inj (Result.ok_injective e)
  rw [List.getElem?_zip_eq_some, planProg] at atK
  obtain ⟨atModule, atMc⟩ := atK
  have real : callee ≠ BeamcCore.Lift.ssa.program.NONE := by
    intro e
    have hv := congrArg UScalar.val e
    rw [hcallee, hmid] at hv
    have : (BeamcCore.Lift.ssa.program.NONE).val = 4294967295 := by
      unfold BeamcCore.Lift.ssa.program.NONE
      first | rfl | decide | simp [core.num.U32.MAX] | (simp [core.num.U32.MAX, UScalar.max]; rfl)
    omega
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have e := spec.narrow
    rw [(CertMode.certified (mode := bm))] at e
    exact e
  have decoded : ∀ m ∈ st.beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d :=
    fun m' mem => decodedMember spec.decoded m' (by rw [← spec.program]; exact mem)
  obtain ⟨⟨g, hg, hgp⟩, e, he, hes⟩ :=
    closure_entry_params spec.lifted prepared' decoded narrow atModule atMc entry named real
  -- `g` is the core function `gi`
  rw [hcallee, hmid, hfc] at hg
  obtain rfl := Option.some.inj hg
  -- the translation's table
  have hfuns : input.funs = (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink st.core
      (some st.funIndex)).funs := by
    rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_eq_with] at full
    exact (BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables full).2.1
  rw [Stages.funIndex_of_prepared prepared'] at hfuns
  -- the image's arity is the FunT's
  obtain ⟨out0, w, x, hv, -, hfeq⟩ := Orch.finish_checked_layout ends eR e1 st.mach target true out hfin
  obtain ⟨c0, hc0, hca⟩ := BeamcProofs.EncodeVerify.Rows.layout_arity st.mach out0 w x hv gi mf hmf
  rw [hfeq, hc0] at hcf
  obtain rfl := Option.some.inj hcf
  have harity : c0.arity.val = fe.arity.val := by
    rw [hca, harl, harc, ← hparams, hgp]
  have hm' : mc.mod_atom.val = m := hmc.trans hmod
  have hi' : fe.index.val = index := by rw [hfeI, hiv, hidx]
  rw [hm', hi'] at he
  simp only [funSignatures, hfuns, he, Option.map_some, Option.some.injEq]
  rw [hes, hsig, harity, hfeF, hfv]

/-- **The linked rows' closure identities are distinct** (`IMAGE-FUNS`, #1823 Ready item): two
linked local fun rows of a certified image whose x-entries are functions' (as `check_local_funs`
requires of every row) and that carry the same module atom (bytes 8..12) and FunT index
(`new_index`, bytes 20..24) are the same row. The runtime finds a closure's row by its entry, the
model (`programFuns`, `Image.funIndexOf`) by `(module, index)`: this makes the two agree. Each row's
`new_index` is its function's FunT index (`check_linked_indices`), its module the function's
(`MachClosure`); one module's FunT names one function per index (`funIndexOf_unique`, the
decoder's distinct indices); functions sit at their `FuncId` (`sel_header`, `lowered_header`,
`CompileSpec.optimizedIds`); and the rows' x-entries strictly increase (`RowLinked`). -/
theorem linked_rows_unique {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out) :
    ∃ (tail : List Std.U8) (first rows : Nat),
      localFunIndexedRows out = some ((rowsOf tail first rows).zip (rowIndicesOf tail first rows)) ∧
      ∀ r1 < rows, ∀ r2 < rows,
        (∃ (g : Nat) (c : BeamcCore.Verify.encode.CompiledFunc), out.funcs.val[g]? = some c ∧
          c.xentry.val ≠ 0 ∧ c.xentry.val = rdv tail (first + 28 * r1)) →
        (∃ (g : Nat) (c : BeamcCore.Verify.encode.CompiledFunc), out.funcs.val[g]? = some c ∧
          c.xentry.val ≠ 0 ∧ c.xentry.val = rdv tail (first + 28 * r2)) →
        rdv tail (first + 28 * r1 + 8) = rdv tail (first + 28 * r2 + 8) →
        rdv tail (first + 28 * r1 + 20) = rdv tail (first + 28 * r2 + 20) → r1 = r2 := by
  obtain ⟨tail, first, rows, hL, -, hiff, hlinked⟩ :=
    Orch.LocalFuns.finish_checked_linked_rows ends eR e1 st.mach target true out hfin
  obtain ⟨plan, hplan, fi, ff, hchk, hfun⟩ := linked_funIndexOf linked
  refine ⟨tail.val, first.val, rows.val, hL, ?_⟩
  have key : ∀ r < rows.val, ∀ (g : Nat) (c : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[g]? = some c → c.xentry.val ≠ 0 → c.xentry.val = rdv tail.val (first.val + 28 * r) →
      ∃ mf : BeamcCore.Mach.mach.PhysMachFunction, st.mach.functions.val[g]? = some mf ∧
        mf.id.val = g ∧ mf.mod_atom.val = rdv tail.val (first.val + 28 * r + 8) ∧
        ∃ n, LiftFunIndex.funIndexOf plan mf.mod_atom.val mf.id.val =
          some (rdv tail.val (first.val + 28 * r + 20), n) := by
    intro r hr g c hc hnz hx
    obtain ⟨hinc, hrl⟩ := hlinked (alloc.vec.Vec.deref fi) (alloc.vec.Vec.deref ff) hchk r hr
    obtain ⟨⟨i, hi, hno, hiv⟩, ⟨f, hf, -, -⟩⟩ := hrl g c hc hx
    rw [FunIndexTableSem.deref_val] at hi hf
    obtain ⟨mf, hmf, hkey⟩ := hfun g i f hi hf hno
    have htf := tailFuns_row hr hc hnz hx hinc
    obtain ⟨mf', hmf', hmod, -⟩ := (hiff rfl _ g _).mp htf
    rw [hmf] at hmf'
    obtain rfl := Option.some.inj hmf'
    obtain ⟨-, lf, hlf, hidl, -⟩ := sel_header spec g mf hmf
    obtain ⟨fc, hfc, hidc, -, -⟩ := lowered_header (CertMode.lowerRt (mode := bm)) spec.lowered g lf hlf
    have hgid : fc.id.val = g := spec.optimizedIds g fc hfc
    refine ⟨mf, hmf, by rw [hidl, hidc]; exact hgid, hmod, f.val, ?_⟩
    rw [← hiv]; exact hkey
  intro r1 h1 r2 h2 ⟨g1, c1, hc1, hnz1, hx1⟩ ⟨g2, c2, hc2, hnz2, hx2⟩ hmodeq hidxeq
  obtain ⟨mf1, hmf1, hid1, hmod1, n1, hk1⟩ := key r1 h1 g1 c1 hc1 hnz1 hx1
  obtain ⟨mf2, hmf2, hid2, hmod2, n2, hk2⟩ := key r2 h2 g2 c2 hc2 hnz2 hx2
  rw [hmod1, hmodeq, ← hmod2, hidxeq] at hk1
  obtain ⟨k, M, mc, atK, hmc, firstK, fe, entry, callee, named, hcallee, hfeI, -⟩ := funIndexOf_some hk2
  obtain ⟨plan', prepared', planProg, -, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  obtain rfl : plan = plan' := by
    have e := hplan.symm.trans prepared'
    exact Std.core.result.Result.Ok.inj (Result.ok_injective e)
  have atK' := atK
  rw [List.getElem?_zip_eq_some, planProg] at atK'
  have mMem := List.mem_of_getElem? atK'.1
  obtain ⟨bytes, d, hd, rfl⟩ :=
    decodedMember spec.decoded M (by rw [← spec.program]; exact mMem)
  obtain ⟨indicesDistinct, -⟩ := DecodeProj.funs_unique_of_decoded hd
  have keyed : (LiftFunIndex.funIndexOf plan mc.mod_atom.val mf1.id.val).map Prod.fst =
      some fe.index.val := by
    rw [hmc, hk1, hfeI]; rfl
  have same := LiftMakeFunLink.funIndexOf_unique atK firstK indicesDistinct entry named keyed
  have hg : g1 = g2 := by rw [← hid1, ← hid2, same, hcallee]
  subst hg
  rw [hc1] at hc2
  obtain rfl := Option.some.inj hc2
  have hxx : rdv tail.val (first.val + 28 * r1) = rdv tail.val (first.val + 28 * r2) := by
    rw [← hx1, ← hx2]
  rcases Nat.lt_trichotomy r1 r2 with hlt | heq | hgt
  · have := (hlinked (alloc.vec.Vec.deref fi) (alloc.vec.Vec.deref ff) hchk r2 h2).1 r1 hlt
    omega
  · exact heq
  · have := (hlinked (alloc.vec.Vec.deref fi) (alloc.vec.Vec.deref ff) hchk r1 h1).1 r2 hgt
    omega

/-- A booted call of a model that boots with the object's table `obj.funs` is valid for every
table that includes `obj.funs`. -/
theorem boot_valid {St World : Type} {model : NativeModel St World} {pc : St → Nat}
    {ret : St → BitVec 64} {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    {textLength : Nat} {obj : Image} {funs : FunSignatures} (sub : FunsIncluded obj.funs funs)
    (booting : model.BootsAtExports pc ret obj.funs bootRet isa textLength)
    {call : ExportedCall} {process : Process World} {native}
    (booted : model.boot obj call process native) :
    ∀ v ∈ call.args, ValidEntryValue funs v := by
  obtain ⟨⟨b, hb⟩, _⟩ := booting
  rw [hb] at booted
  obtain ⟨_, _, entered, _⟩ := booted
  intro v hv
  exact validEntryValue_mono sub (b.entered_valid entered v hv)

end BeamcProofs.Top.ImageFuns
