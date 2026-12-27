import BeamcProofs.Top.ClosureKeyUnique
import BeamcProofs.Top.LinkDataWitness
import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.ProgOfImageInstX86

/-!
# A local closure's code word is the entry of that lambda in this image (`HEAPWF-CLOSURES`)

`FullRepr.closure` reads a closure's descriptor (`FunEntry`): module, FunT index, arity, capture count
and the code word at `+0`, which must be the constant area's `ConstArea.lambda` at the first four. The
loader premise `LoadsImage.lambdas` says that table is the object's (`Image.lambdaCode`: the linked local
fun rows with the function table). From the two:

* `lambdaCode_spec`: a code word the table gives is the non-zero x-entry of a function of that module
  with `arity + captures` parameters, and the object has the local fun row
  `((x-entry, captures, module), index)`.
* `closure_is_lambda`: on a program of the image (`ProgOfImage`), for every represented local closure the
  code word resolves (`Prog.funcAt`) to a function of the closure's module whose FunT index
  (`Prog.funIndexAt`) is the closure's. The premise that the rows' x-entries are distinct is
  `closure_is_lambda_compiled`'s from the compile run's checks.
* `lambdaCode_of_closure`: the table is complete: it has every closure the Mach program builds
  (`MachClosure`), at its function's x-entry. So `MakeFunLink.lambda` and the last conjunct of
  `RowSem.makeFun` do not exclude a compiled `MakeFun` (`Top/MakeFunLinkOfImage.lean`: the whole link).
* `closure_nondegenerate` (R10): the premises hold together with a non-empty table: the joint
  `LoadsImage` witness `LinkDataWitness.loadsImage_lam`, whose object has one made up lambda row, a program of
  that image, and a state whose heap holds a closure of that lambda with one capture.

What stays trusted is that beamrt makes a descriptor with a non-zero code word only from the object's
rows (`META-LOAD`, `META-RT`; `machev-probe` C16 / C17 measure it).
-/

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcProofs.Top
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

namespace BeamcProofs.Top.ClosureLambda

open BeamcProofs.Top.Orch.LocalFuns BeamcProofs.Top.ClosureKeyUnique

/-- **What an entry of the object's lambda table is**: the non-zero x-entry of a function of the
module with `arity + n` parameters, and the object's local fun row of that x-entry. -/
theorem lambdaCode_spec {obj : Image} {m index arity n : Nat} {code : UInt64}
    (h : obj.lambdaCode m index arity n = some code) :
    ∃ g : Nat, obj.funcs[g]? = some (code.toNat, m, arity + n) ∧
      ((code.toNat, n, m), index) ∈ obj.localFuns ∧ code.toNat ≠ 0 := by
  unfold Image.lambdaCode at h
  rw [Option.bind_eq_bind] at h
  obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.bind_eq_bind] at h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  have rk := List.find?_some hrow
  simp only [Bool.and_eq_true, beq_iff_eq] at rk
  have fk := List.find?_some hf
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at fk
  obtain ⟨⟨rm, ri⟩, rn⟩ := rk
  obtain ⟨⟨⟨fnz, fx⟩, fm⟩, fa⟩ := fk
  split at h
  · rename_i lt
    obtain rfl : UInt64.ofNat f.1 = code := Option.some.inj h
    have e : (UInt64.ofNat f.1).toNat = f.1 := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt lt
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
    refine ⟨g, ?_, ?_, by rw [e]; exact fnz⟩
    · rw [e, hg, ← fm, ← fa]
    · have mem := List.mem_of_find?_eq_some hrow
      have er : row = ((f.1, n, m), index) :=
        Prod.ext (Prod.ext fx.symm (Prod.ext rn rm)) ri
      rw [e, ← er]; exact mem
  · cases h

/-- No lambda's x-entry is `0`: a remote descriptor (`resolve_fun_entry`, `code = 0`) is in no
object's lambda table, so a closure over it has no `FullRepr`. -/
theorem lambdaCode_ne_zero {obj : Image} {m index arity n : Nat} {code : UInt64}
    (h : obj.lambdaCode m index arity n = some code) : code ≠ 0 := by
  obtain ⟨_, -, -, nz⟩ := lambdaCode_spec h
  rintro rfl
  exact nz rfl

/-- **A represented local closure is this image's lambda** (`HEAPWF-CLOSURES`): its cell's descriptor
`fe` holds the code word `code`, which is the entry of a function `f` of the program, of the
closure's module, whose FunT index is the closure's, with the closure's arguments and captures as its
parameters; the object's local fun row at that x-entry has the closure's module, index and capture
count. -/
theorem closure_is_lambda {W : Type} {arch : Arch} {obj : Image} {literals : ConstArea}
    {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (distinct : (obj.localFuns.map (·.1.1)).Nodup)
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode)
    {s : MachEv.State W} {w : BitVec 64} {mo index arity : Nat} {caps : List FullVal}
    (repr : FullRepr (heapView arch prog s) w (.fn (.local mo index arity) caps)) :
    ∃ (p fe : Nat) (code : UInt64) (f : Nat), w = BitVec.ofNat 64 (p + 2) ∧
      (heapView arch prog s).stable (p + 8) = some (UInt64.ofNat fe) ∧
      (heapView arch prog s).stable fe = some code ∧ code ≠ 0 ∧
      prog.funcAt (BitVec.ofNat 64 code.toNat) = some f ∧
      prog.modAtom f = mo ∧ prog.funIndexAt f = some index ∧
      obj.funcs[f]? = some (code.toNat, mo, arity + caps.length) ∧
      ((code.toNat, caps.length, mo), index) ∈ obj.localFuns := by
  cases repr with
  | legacy hl _ =>
    obtain ⟨old, -, hof⟩ := hl
    cases old <;> simp [FullVal.ofVal] at hof
  | entity _ _ e => cases e
  | @closure p fe _ _ _ _ code _ _ _ _ _ _ hfe _ _ _ _ _ _ _ hcode hlam _ =>
    have hl : obj.lambdaCode mo index arity caps.length = some code := by
      rw [← lambdas, ← image.literals]; exact hlam
    obtain ⟨g, hg, hmem, hnz⟩ := lambdaCode_spec hl
    refine ⟨p, fe, code, g, rfl, hfe, hcode, lambdaCode_ne_zero hl, ?_, ?_, ?_, hg, hmem⟩
    · exact image.funcAt g code.toNat (by rw [hg]; rfl)
    · rw [image.modAtom g, hg]; rfl
    · rw [image.funIndexAt g]
      unfold Image.funIndexOf
      rw [hg]
      show ((obj.localFuns.find? fun r => r.1.1 == code.toNat) >>= fun row => pure row.2) = some index
      cases hf : obj.localFuns.find? (fun r => r.1.1 == code.toNat) with
      | none =>
        have := List.find?_eq_none.mp hf _ hmem
        simp at this
      | some row =>
        have hr := List.find?_some hf
        simp only [beq_iff_eq] at hr
        rw [eq_of_map_nodup (f := fun r : (Nat × Nat × Nat) × Nat => r.1.1) distinct
          (List.mem_of_find?_eq_some hf) hmem hr]
        rfl

/-- `closure_is_lambda` on the object of a compile run: the rows' x-entries are distinct by the checks
the run made (`finish_checked`, `LinkedRowsChecked`). The object's rows are the compiled image's
(`DriverAgrees`). -/
theorem closure_is_lambda_compiled {E W : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    {beam : BeamcCore.Lift.beam.BeamProgram} (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    (linked : LinkedRowsChecked beam m img)
    {arch : Arch} {obj : Image} (rows : obj.localFuns = (Image.ofProgram img).localFuns)
    {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode)
    {s : MachEv.State W} {w : BitVec 64} {mo index arity : Nat} {caps : List FullVal}
    (repr : FullRepr (heapView arch prog s) w (.fn (.local mo index arity) caps)) :
    ∃ (p fe : Nat) (code : UInt64) (f : Nat), w = BitVec.ofNat 64 (p + 2) ∧
      (heapView arch prog s).stable (p + 8) = some (UInt64.ofNat fe) ∧
      (heapView arch prog s).stable fe = some code ∧ code ≠ 0 ∧
      prog.funcAt (BitVec.ofNat 64 code.toNat) = some f ∧
      prog.modAtom f = mo ∧ prog.funIndexAt f = some index ∧
      obj.funcs[f]? = some (code.toNat, mo, arity + caps.length) ∧
      ((code.toNat, caps.length, mo), index) ∈ obj.localFuns := by
  obtain ⟨keys, fi, ff, -, -, hidx, -⟩ := linked
  obtain ⟨rs, hL, nd⟩ := linked_rows_xentries_nodup ends e0 e1 m target c img h hidx
  have hloc : (Image.ofProgram img).localFuns = rs := by simp [Image.ofProgram, hL]
  exact closure_is_lambda (by rw [rows, hloc]; exact nd) image lambdas repr

/-- **The lambda table has every closure the compiled code builds**: for a Mach closure of function
`fid` of module `mod` with `n` captures (`MachClosure`), the image's table at the module, the function's
FunT index (`Image.funIndexOf`), the function's remaining parameters `a` and `n` is the function's
x-entry. -/
theorem lambdaCode_of_closure {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    {beam : BeamcCore.Lift.beam.BeamProgram} (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    (linked : LinkedRowsChecked beam m img)
    {mod fid n : Nat} (hmc : MachClosure m target mod fid n) :
    ∃ (cf : BeamcCore.Verify.encode.CompiledFunc) (k : Nat), img.funcs.val[fid]? = some cf ∧
      (Image.ofProgram img).funIndexOf fid = some k ∧
      ∀ a, cf.arity.val = a + n →
        (Image.ofProgram img).lambdaCode mod k a n = some (UInt64.ofNat cf.xentry.val) := by
  obtain ⟨keys, fi, ff, -, -, hidx, huniq⟩ := linked
  obtain ⟨cf, k, hcf, hk, hmem, -⟩ := closure_row_funIndex ends e0 e1 m target c img h hidx hmc
  refine ⟨cf, k, hcf, hk, fun a ha => ?_⟩
  -- the function's module is the closure's, by the layout check
  have hmod : cf.mod_atom.val = mod := by
    obtain ⟨f, hf, hfm, -⟩ := hmc
    obtain ⟨out, w, ⟨sites, addrs, rets⟩, hlay, -, hfuncs⟩ :=
      BeamcProofs.Top.Orch.finish_checked_layout ends e0 e1 m target c img h
    obtain ⟨-, -, hall⟩ := BeamcProofs.Top.ProgOfImageX86.layout_tables hlay
    obtain ⟨f', cf', hf', hcf', e⟩ := hall fid (List.getElem?_eq_some_iff.mp hf).1
    rw [hf] at hf'; rw [← hfuncs, hcf] at hcf'
    cases hf'; cases hcf'
    rw [e]; exact hfm
  obtain ⟨rows, hL, ndk⟩ := linked_keys_nodup ends e0 e1 m target c img h huniq
  obtain ⟨rows', hL', hfun, -⟩ := linked_rows_find ends e0 e1 m target c img h
  obtain rfl : rows = rows' := Option.some.inj (hL.symm.trans hL')
  have hloc : (Image.ofProgram img).localFuns = rows := by simp [Image.ofProgram, hL]
  rw [hloc] at hmem
  have hnz : cf.xentry.val ≠ 0 := by
    obtain ⟨cf0, -, hx, nz⟩ := hfun _ hmem
    rw [← show cf0.xentry.val = cf.xentry.val from hx]; exact nz
  -- the row found by module, index and free count is the closure's
  have hrow : rows.find? (fun r => r.1.2.2 == mod && r.2 == k && r.1.2.1 == n) =
      some ((cf.xentry.val, n, mod), k) := by
    cases hf : rows.find? (fun r => r.1.2.2 == mod && r.2 == k && r.1.2.1 == n) with
    | none =>
      have := List.find?_eq_none.mp hf _ hmem
      simp at this
    | some r =>
      have hr := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      rw [eq_of_map_nodup (f := fun r : (Nat × Nat × Nat) × Nat => (r.1.2.2, r.2)) ndk
        (List.mem_of_find?_eq_some hf) hmem (by simp [hr.1.1, hr.1.2])]
  have hfmem : (cf.xentry.val, cf.mod_atom.val, cf.arity.val) ∈ (Image.ofProgram img).funcs := by
    have : (Image.ofProgram img).funcs[fid]? =
        some (cf.xentry.val, cf.mod_atom.val, cf.arity.val) := by
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf]
    exact List.mem_of_getElem? this
  have hlt : cf.xentry.val < 2 ^ 64 := by scalar_tac
  unfold Image.lambdaCode
  rw [hloc, hrow]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases hf : (Image.ofProgram img).funcs.find? (fun f => f.1 != 0 && f.1 == cf.xentry.val &&
      f.2.1 == mod && f.2.2 == a + n) with
  | none =>
    have := List.find?_eq_none.mp hf _ hfmem
    simp [hnz, hmod, ha] at this
  | some f =>
    have hfk := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hfk
    simp only [Option.bind_some, hfk.1.1.2, if_pos hlt, Option.pure_def]

/-! ## The premises hold together on a non-empty lambda table (R10) -/

open BeamcProofs.Top.LoadsImageWitness BeamcProofs.Top.LinkDataWitness

/-- A program of `objF0Lam`: its functions with no code (`ProgOfImage` binds the tables, not the ops). -/
noncomputable def progLam : Prog where
  funcs := [[], [], []]
  consts := fun _ => {}
  savedCsrMask := fun _ => 0
  frameSize := fun _ => 0
  funcAt := fun a => objF0Lam.funcs.findIdx? (fun f => f.1 == a.toNat)
  xret := BitVec.ofNat 64 384
  retAddr := fun _ _ => 0
  entryRet := bootRetBV
  literals := litsOf objF0Lam.lambdaCode
  stackRoots := fun _ _ => none
  modAtom := fun g => ((objF0Lam.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objF0Lam
  atomName := fun n => objF0Lam.atoms.getD n ""
  atomCount := objF0Lam.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objF0Lam.atoms
  nparams := fun _ => 0
  funIndexAt := objF0Lam.funIndexOf

/-- The runtime table `ProgOfImage.table` names for `objF0Lam`. -/
noncomputable def tblLam : AbiTable Unit :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objF0Lam.entries m f a).map (BitVec.ofNat 64))

theorem progLam_opAt (g k : Nat) : progLam.opAt g k = none := by
  unfold Prog.opAt
  show (([[], [], []] : List (List beamc_core.mach.MachOp))[g]? >>= fun ops => ops[k]?) = none
  rcases g with _ | _ | _ | g <;> simp

theorem progLam_noCall {g k : Nat} (h : SafepointCallAt progLam g k) : False := by
  rcases h with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;>
    (rw [progLam_opAt] at h; cases h)

theorem progLam_image : ProgOfImage Arch.x86 objF0Lam (litsOf objF0Lam.lambdaCode) bootRetBV
    progLam tblLam where
  table := rfl
  stackRoots := fun _ _ _ h _ => (progLam_noCall h).elim
  frameSize := fun _ _ _ h _ => (progLam_noCall h).elim
  csrMask := fun _ _ _ h _ => (progLam_noCall h).elim
  walked := fun _ _ h _ => (progLam_noCall h).elim
  safepoint := fun _ _ h => Bool.noConfusion (show false = true from h)
  atomName := fun _ => rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := by rw [objF0Lam_funcs]; rfl
  funcAt := by
    intro g e h
    show objF0Lam.funcs.findIdx? (fun f => f.1 == (BitVec.ofNat 64 e).toNat) = some g
    rw [objF0Lam_funcs] at h ⊢
    rcases g with _ | _ | _ | g
    · obtain rfl : 358 = e := Option.some.inj h
      decide
    · obtain rfl : 363 = e := Option.some.inj h
      decide
    · obtain rfl : 368 = e := Option.some.inj h
      decide
    · simp at h
  modAtom := fun _ => rfl
  funIndexAt := fun _ => rfl
  primOf := fun _ => rfl
  bifOfKey := rfl
  xret := rfl

/-- The words of a closure of the lambda `(31, 0)` with one capture, `42`: the cell at `4096`, its
descriptor at `8192`. -/
def closureWords : Mem := fun a =>
  if a = 4096 then some (makeHeader hdrFun 2)
  else if a = 4104 then some (UInt64.ofNat 8192)
  else if a = 4112 then some (encodeSmall 42)
  else if a = 8192 then some 368
  else if a = 8200 then some (encodeAtom 31)
  else if a = 8216 then some (UInt64.ofNat (0 + 1 * 2 ^ 32))
  else if a = 8224 then some (UInt64.ofNat (0 + 0 * 2 ^ 32))
  else none

/-- A state whose old generation holds `closureWords` (an empty young block). -/
def stateLam : MachEv.State Unit where
  m := { pc := 0, regs := fun _ => 0, flags := none }
  func := 0
  frames := []
  outcome := .running
  stackTop := 0
  stackLo := 0
  entered := false
  proc :=
    { ctxAddr := 0, youngLo := 0, off := closureWords, bins := fun _ => none, excTrace := []
      mbox := {}, dict := [], peers := [], pendingExit := none, liveX := 0, world := ()
      pid := ⟨0, 0, 0, 0⟩ }

theorem stateLam_stable {a : Nat} {x : UInt64} (h : closureWords a = some x) :
    (heapView Arch.x86 progLam stateLam).stable a = some x := by
  show (if (0 : BitVec 64).toNat ≤ a ∧ a + 8 ≤ (0 : BitVec 64).toNat then
      Memory.words stateLam.m.mem a
    else (closureWords a).orElse fun _ => progLam.literals a) = some x
  rw [if_neg (by simp), h]
  rfl

/-- The closure is represented: its code word is the x-entry `objF0Lam`'s table has for the lambda. -/
theorem stateLam_closure : FullRepr (heapView Arch.x86 progLam stateLam) (BitVec.ofNat 64 (4096 + 2))
    (.fn (.local 31 0 0) [.int 42]) :=
  .closure (p := 4096) (fe := 8192) (hi := 0) (code := 368) (by decide) (by decide) (by decide)
    (stateLam_stable (by decide)) (by decide) (stateLam_stable (by decide)) (by decide)
    (stateLam_stable (by decide)) (by decide) (stateLam_stable (by decide)) (by decide) (by decide)
    (stateLam_stable (by decide)) (stateLam_stable (by decide)) objF0Lam_lambdaCode
    (.cons (w := encodeSmall 42) (stateLam_stable (by decide))
      (.legacy ⟨.int 42, by rw [wordU_ofNat_toNat]; exact .small (by unfold IsFixnum; decide), rfl⟩ rfl)
      .nil)

/-- **`HEAPWF-CLOSURES` is not degenerate (R10)**: `LoadsImage` holds, field `lambdas` included, on an
object whose lambda table is not empty; that object has a program (`ProgOfImage`), its rows' x-entries
are distinct, and a state of the program holds a represented closure with a capture. So the premises of
`closure_is_lambda` hold together, and its conclusion there is of a real function. -/
theorem closure_nondegenerate :
    General.LoadsImageX86 (obj := objF0Lam) (modelOf objF0Lam.lambdaCode) noFuns bootRetBV
        (litsOf objF0Lam.lambdaCode) ∧
      objF0Lam.lambdaCode 31 0 0 1 = some 368 ∧
      (objF0Lam.localFuns.map (·.1.1)).Nodup ∧
      ProgOfImage Arch.x86 objF0Lam (litsOf objF0Lam.lambdaCode) bootRetBV progLam tblLam ∧
      FullRepr (heapView Arch.x86 progLam stateLam) (BitVec.ofNat 64 (4096 + 2))
        (.fn (.local 31 0 0) [.int 42]) ∧
      ∃ f, progLam.funcAt (BitVec.ofNat 64 368) = some f ∧ progLam.modAtom f = 31 ∧
        progLam.funIndexAt f = some 0 := by
  have nd : (objF0Lam.localFuns.map (·.1.1)).Nodup := by rw [objF0Lam_localFuns]; decide
  refine ⟨loadsImage_lam, objF0Lam_lambdaCode, nd, progLam_image, stateLam_closure, ?_⟩
  obtain ⟨g, hg, -, -⟩ := lambdaCode_spec objF0Lam_lambdaCode
  obtain ⟨p, fe, code, f, hw, hfe, hcode, -, hf, hm, hi, -, hmem⟩ :=
    closure_is_lambda nd progLam_image loadsImage_lam.lambdas stateLam_closure
  rw [objF0Lam_localFuns, List.mem_singleton] at hmem
  have e : code.toNat = 368 := congrArg (fun r : (Nat × Nat × Nat) × Nat => r.1.1) hmem
  rw [e] at hf
  exact ⟨f, hf, hm, hi⟩

end BeamcProofs.Top.ClosureLambda
