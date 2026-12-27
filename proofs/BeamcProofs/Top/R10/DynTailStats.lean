import BeamcProofs.Top.ApplyLinkOf
import BeamcProofs.Top.F0.CutStats
import BeamcProofs.Top.R10.DynTailAccepted
import BeamcProofs.Top.R10.DynTailObject
import BeamcProofs.Top.R10.DynTailSrcChecked

/-!
# `ApplyLink` on a compiled object with dynamic tail calls (TAIL-APPLY-RUN, x86-64)

`together_dyn`: the static premises of `RtOutApplyMfa.out_applyMfa` hold together (`ApplyStats`) on the CUT build of
`dyn_tail.erl` (`none(M, F) -> M:F().`, `one/3`, `four/6`), on data the checker's acceptance gives:

* **the link is the object's**: the program is `DynTailObject.progD`, which `objD` describes (`progOfImage_dyn`), and
  the export table the resolver reads (`exportD`) is `objD`'s own;
* **`ApplyLink` is not empty** (`applyLink_dyn`): the resolver finds `dyn_tail:none/2`, at the x-entry of function 0
  (`found_none2`), and does not find `dyn_tail:none/0`, which is not BIF first (`missing_none0`); the producer has a
  call at the dynamic apply of `none/2` (`apply_call`), so the field `code` is of a call there is;
* `CutFollowedProg.owes_of` applies (`owes_of_data`), with its premise `ApplyOk` from `applyLink_dyn` and not from the
  absence of an apply (as at the other samples).

## What it does not show

* The imports are the admitted builtins only (`importsD`), and the runtime is made up (`runtimeD`): the linkage of a
  real link (`linkExternal`, `BifFirstExactN`) is not here. `ApplyLinkOf.applyLink_inst` derives `ApplyLink` from it.
* The premises about a run are not shown of a run: `owes_of_data` is for every boot state, and that there is one is not
  shown (as at `R10/Stats.lean`). `R10/DynTailCall.lean` has the row at a chosen state.
* `module_info/0,1` call the packed resolver (`CallFunc ApplyMfaPacked`), as every compiled module does; nothing here is
  about those calls beyond what the shared facts ask.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.R10.DynTailStats

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (Call bar_from bar_not_gc)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink programLink_exportId ExtCtx)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CallersRun (CallersStat)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyLink)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.BeamToSsa.LiftBifSearch (deref_ok len_ok resolves_false_of_search)
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (programExt_exports_of_none)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Sigs sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (runData calleeRow calleeRow_ok bifKeys_of)
open BeamcProofs.Top.ExportsAgree (exportId_eq_find)
open BeamcProofs.Top.F0.CutStats (fetchLocal_of_same fetchCommute_of_still noMakeFun no_makeFun noPrim no_prim)
open BeamcProofs.Top.R10.DynTailAccepted (accepted_dyn barrier barrierNone barrier_made)
open BeamcProofs.Top.R10.DynTailData (machD machD0)
open BeamcProofs.Top.R10.DynTailObject (objD progD tblD progOfImage_dyn)
open BeamcProofs.Top.R10.DynTailSample
open BeamcProofs.Top.R10.DynTailSrcChecked

set_option maxRecDepth 100000

/-! ## The linked program -/

/-- The export table the resolver reads: the object's. -/
noncomputable def exportD (m f a : Nat) : Option (BitVec 64) :=
  (objD.entries m f a).map (BitVec.ofNat 64)

/-- The imports: the admitted builtins, by the sample's names. -/
def importsD : Exports := fun m f a =>
  if F0Builtin (atoms.val.getD m "") (atoms.val.getD f "") a then .builtin else .undefined

theorem code_isSome : (programExt ssaD importsD none).isSome = true := by decide +kernel

/-- The `FullSsa` meaning of the lowered program. -/
def codeD : FullSsa.Program := (programExt ssaD importsD none).get code_isSome

theorem codeD_eq : programExt ssaD importsD none = some codeD := (Option.some_get code_isSome).symm

/-- A runtime with the sample's atom table. -/
def runtimeD : Runtime Bool := { ThunkReturnLive.runtimeLive with atomNames := atoms.val }

/-- Its builtins answer the same in both worlds. -/
theorem runtimeD_same (w w' : Bool) (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtimeD.bifStep w' callerMod modAtom funAtom args).1 = (runtimeD.bifStep w callerMod modAtom funAtom args).1 := by
  unfold Runtime.bifStep
  cases pureOutcome runtimeD.atomNames modAtom funAtom args <;> rfl

/-- Its builtins leave the world as it was. -/
theorem runtimeD_still (w : Bool) (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtimeD.bifStep w callerMod modAtom funAtom args).2.1 = w := by
  unfold Runtime.bifStep
  cases pureOutcome runtimeD.atomNames modAtom funAtom args <;> rfl

/-- The sample's environment: the object's program and table. -/
noncomputable def envD : CutEnv Bool where
  runtime := runtimeD
  code := codeD
  names := ExtCtx.ofProgram ssaD
  arch := MachEv.Arch.x86
  prog := progD
  tbl := tblD Bool
  litAddr := fun _ => none

/-- The sample's whole program of the checker's data. -/
noncomputable def wholeD (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg Bool :=
  wprog envD ssaD none machD.functions.val.length D W (runData progD)

theorem linked_dyn : LinkedX86 envD machD where
  arch := rfl
  funcs := rfl
  frame _ := rfl
  mask _ := rfl
  nparams _ := rfl
  roots _ _ := rfl
  xret := by
    show progD.funcAt progD.xret = none
    decide +kernel
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

theorem xret_ne : progD.xret ≠ 0 := by decide +kernel

theorem funcs_len : machD.functions.val.length = 5 := by decide

/-- The object's atom table is the lowered program's. -/
theorem atoms_obj : objD.atoms = atoms.val := rfl

theorem atomName_eq (n : Nat) : progD.atomName n = atoms.val.getD n "" := by
  show objD.atoms.getD n "" = _
  rw [atoms_obj]

theorem atomNames_dyn : BeamcProofs.RouteB.E2.TermCmp.AtomNames (ExtCtx.ofProgram ssaD).names progD := by
  refine ⟨?_, fun k n hk => ?_⟩
  · show _ ≤ _
    exact le_of_eq rfl
  · rw [atomName_eq, List.getD_eq_getElem?_getD, show atoms.val[k]? = some n from hk]
    rfl

theorem atomName_dyn (n : Nat) (s : String) (hs : lowD.atom_table.val[n]? = some s) : progD.atomName n = s := by
  rw [atomName_eq, List.getD_eq_getElem?_getD, show atoms.val[n]? = some s from hs, Option.getD_some]

/-! ## The source program -/

theorem low_ssa : ssaD.functions.val = lowD.functions.val.map (·.ssa) := functions_low

theorem ids_dyn : Opt.FullPassSound.Gvn.FunctionIds ssaD := by
  intro g f h
  rcases fn_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem mod_dyn {g : Nat} {f : ssa.SsaFunction} (h : ssaD.functions.val[g]? = some f) : f.mod_atom.val = 31 := by
  rcases fn_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem exportMod_dyn {m n a : Nat} {id : ssa.FuncId}
    (found : (programLink (funIndex := none) ssaD).exportId m n a = some id) : m = 31 := by
  rw [exportId_eq_find, Option.map_eq_some_iff] at found
  obtain ⟨r, hr, -⟩ := found
  have key := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  have all : ∀ x ∈ exports.val, x.1.val = 31 := by decide
  exact key.1.1.symm.trans (all r (List.mem_of_find?_eq_some hr))

theorem not_erlang : atoms.val[31]? ≠ some "erlang" := by decide

/-- `progStat_of`'s `exports`: the sample exports functions of its own module. -/
theorem exports_dyn : ∀ m n a id cf pc, (programLink ssaD none).exportId m n a = some id →
    (programLink ssaD none).callee id = some (cf, pc) →
    codeD.exports m n a = .function pc ∧ runtimeD.isApply m n a = false := by
  intro m n a id cf pc hx hc
  obtain rfl := exportMod_dyn hx
  obtain ⟨hcf, -, -⟩ := programLink_callee_parts hc
  have hmod := mod_dyn hcf
  refine ⟨?_, Runtime.isApply_false_of_names (names := atoms.val) rfl fun h => not_erlang h.1⟩
  rw [← hmod] at hx ⊢
  exact BeamcProofs.Sim.F0.programExt_exports_callee codeD_eq hc hx

/-- The admitted builtins the sample can name are builtins of its program: `dyn_tail` is no module of theirs. -/
theorem builtins_dyn : ∀ m f a, F0Builtin (progD.atomName m) (progD.atomName f) a →
    codeD.exports m f a = .builtin := by
  intro m f a hb
  have own : (programLink (funIndex := none) ssaD).exportId m f a = none := by
    cases found : (programLink (funIndex := none) ssaD).exportId m f a with
    | none => rfl
    | some id =>
      obtain rfl := exportMod_dyn found
      rw [atomName_eq, show atoms.val.getD 31 "" = "dyn_tail" from rfl] at hb
      simp [F0Builtin, f0Builtins] at hb
  rw [programExt_exports_of_none codeD_eq own]
  rw [atomName_eq, atomName_eq] at hb
  exact if_pos hb

/-! ## The ops -/

/-- Whether an op is no runtime call but a yield's or a dynamic apply's. -/
def rtDyn : beamc_core.mach.MachOp → Bool
  | .CallRt s _ => match s with
    | .Yield => true
    | .ApplyMfa => true
    | _ => false
  | _ => true

theorem rt_all : ∀ ops ∈ progD.funcs, ∀ op ∈ ops, rtDyn op = true := by
  show ∀ ops ∈ machD.functions.val.map (·.ops.val), ∀ op ∈ ops, rtDyn op = true
  decide +kernel

/-- The runtime calls of the program: yields and dynamic applies. -/
theorem rt_dyn (g pc : Nat) (s : beamc_core.mach.RtSym) (sp : U32) (hop : progD.opAt g pc = some (.CallRt s sp)) :
    s = .Yield ∨ s = .ApplyMfa := by
  have hop' : (progD.funcs[g]?).bind (·[pc]?) = some (.CallRt s sp) := hop
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have ok := rt_all ops (List.mem_of_getElem? hops) _ (List.mem_of_getElem? hk)
  cases s
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | simp [rtDyn] at ok

theorem noMakeFun_dyn : ∀ ops ∈ progD.funcs, ∀ op ∈ ops, noMakeFun op = true := by
  show ∀ ops ∈ machD.functions.val.map (·.ops.val), ∀ op ∈ ops, noMakeFun op = true
  decide +kernel

theorem noPrim_dyn : ∀ ops ∈ progD.funcs, ∀ op ∈ ops, noPrim op = true := by
  show ∀ ops ∈ machD.functions.val.map (·.ops.val), ∀ op ∈ ops, noPrim op = true
  decide +kernel

/-- No op takes a literal's address. -/
theorem noLit_dyn : ∀ f ∈ machD.functions.val, ∀ op ∈ f.ops.val, LitLeaves.litLea op = false := by
  decide +kernel

/-! ## The export table -/

/-- The object's export rows: module, function, arity, x-entry. -/
def entriesD : List (Nat × Nat × Nat × Nat) :=
  [(31, 32, 2, 742), (31, 33, 3, 755), (31, 34, 6, 772), (31, 35, 0, 810), (31, 35, 1, 815)]

theorem exportD_eq (m f a : Nat) : exportD m f a =
    ((entriesD.find? fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a).bind fun e =>
      if e.2.2.2 = 0 then none else some e.2.2.2).map (BitVec.ofNat 64) := rfl

/-- Whether a type is a term's. -/
def isTerm : ssa.ValType → Bool
  | .Term => true
  | _ => false

theorem isTerm_eq {t : ssa.ValType} (h : isTerm t = true) : t = .Term := by
  cases t <;> first | rfl | cases h

/-- **The object's rows against the selected and the lowered program**: each address is not null and is the x-entry of
the function the lowered program exports under the row's name, of as many parameters as the row's arity, all terms. -/
theorem table_dyn : ∀ e ∈ entriesD, ∃ g ∈ List.range 5, BitVec.ofNat 64 e.2.2.2 ≠ 0 ∧
    progD.funcAt (BitVec.ofNat 64 e.2.2.2) = some g ∧ progD.nparams g ≤ 256 ∧
    (exports.val.find? fun x => x.1.val == e.1 && x.2.1.val == e.2.1 && x.2.2.1.val == e.2.2.1).map (·.2.2.2.val) =
      some g ∧
    e.1 = 31 ∧
    (lowD.functions.val[g]?).map (fun f => (f.ssa.param_types.val.length, f.ssa.param_types.val.all isTerm)) =
      some (e.2.2.1, true) := by
  decide +kernel

/-- **An address the resolver finds**: `table_dyn` at its row. -/
theorem exported {m f a : Nat} {w : BitVec 64} (h : exportD m f a = some w) :
    ∃ g, g < 5 ∧ w ≠ 0 ∧ progD.funcAt w = some g ∧ progD.nparams g ≤ 256 ∧
      (∃ id : ssa.FuncId, id.val = g ∧ (programLink (funIndex := none) ssaD).exportId m f a = some id) ∧ m = 31 ∧
      ∀ lf, lowD.functions.val[g]? = some lf → lf.ssa.param_types.val.length = a ∧
        ∀ t ∈ lf.ssa.param_types.val, t = .Term := by
  rw [exportD_eq, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨e, he, hx⟩ := Option.bind_eq_some_iff.mp hx
  have hx : e.2.2.2 = x := by
    split at hx
    · cases hx
    · exact Option.some.inj hx
  have key := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := key
  subst hx
  obtain ⟨g, hg, nz, at_, np, row, m31, par⟩ := table_dyn e (List.mem_of_find?_eq_some he)
  obtain ⟨r, hr, hid⟩ := Option.map_eq_some_iff.mp row
  refine ⟨g, List.mem_range.mp hg, nz, at_, np, ⟨r.2.2.2, hid, ?_⟩, m31, fun lf hlf => ?_⟩
  · rw [exportId_eq_find]
    show (exports.val.find? _).map _ = _
    rw [hr]
    rfl
  · rw [hlf, Option.map_some] at par
    have par := Prod.mk.inj (Option.some.inj par)
    exact ⟨par.1, fun t ht => isTerm_eq (List.all_eq_true.mp par.2 t ht)⟩

/-- Every export's address is the x-entry of a function of the program. -/
theorem entries_dyn (m f a : Nat) (w : BitVec 64) (h : exportD m f a = some w) : RunFrames.XEntry progD w := by
  obtain ⟨g, hg, -, at_, np, -⟩ := exported h
  exact ⟨g, at_, hg, np⟩

/-- Every export of the lowered program has an object row. -/
theorem rows_dyn : ∀ x ∈ exports.val, (exportD x.1.val x.2.1.val x.2.2.1.val).isSome = true := by decide +kernel

/-- **A name the object's table does not have** is not exported by the lowered program. -/
theorem unexported {m f a : Nat} (h : exportD m f a = none) :
    (programLink (funIndex := none) ssaD).exportId m f a = none := by
  cases found : (programLink (funIndex := none) ssaD).exportId m f a with
  | none => rfl
  | some id =>
    rw [exportId_eq_find, Option.map_eq_some_iff] at found
    obtain ⟨r, hr, -⟩ := found
    have key := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    have there := rows_dyn r (List.mem_of_find?_eq_some hr)
    rw [key.1.1, key.1.2, key.2, h] at there
    cases there

/-- **The resolver finds `dyn_tail:none/2`**, at the x-entry of function 0. -/
theorem found_none2 : exportD 31 32 2 = some 742 ∧ progD.funcAt 742 = some 0 ∧
    progD.atomName 31 = "dyn_tail" ∧ progD.atomName 32 = "none" := by
  decide +kernel

/-- No module named `dyn_tail` has a closed-world override (as `Rt.Tables.no_override`). -/
theorem no_override (m f : Str) (a : U32) (named : m.val = beamc_core.utf8Bytes "dyn_tail") :
    BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok false := by
  have isNot : ∀ s : Str, (beamc_core.utf8Bytes "dyn_tail" == s.val) = false →
      Str.Insts.CoreCmpPartialEqStr.eq m s = ok false := by
    intro s h
    unfold Str.Insts.CoreCmpPartialEqStr.eq
    rw [named, h]
  have h1 := isNot (toStr "code") (by decide +kernel)
  have h2 := isNot (toStr "erlang") (by decide +kernel)
  have h3 := isNot (toStr "init") (by decide +kernel)
  have h4 := isNot (toStr "prim_tty") (by decide +kernel)
  have h5 := isNot (toStr "counters") (by decide +kernel)
  have h6 := isNot (toStr "prim_inet") (by decide +kernel)
  unfold BeamcCore.Lift.abi_names.is_closed_world_override
  simp only [h1, h2, h3, h4, h5, h6, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

theorem small_mod : (beamc_core.utf8Bytes "dyn_tail").length ≤ 4294967295 := by decide +kernel
theorem small_fun : (beamc_core.utf8Bytes "none").length ≤ 4294967295 := by decide +kernel

/-- `dyn_tail:none/0` is not BIF first. -/
theorem none0_notFirst : ¬ progD.bifFirst 31 32 0 := by
  rintro ⟨dm, df, ua, ⟨sm, sf, hua, h1, h2, h3, h4⟩, h⟩
  obtain rfl : "dyn_tail" = sm := Option.some.inj (show some "dyn_tail" = some sm from h1)
  obtain rfl : "none" = sf := Option.some.inj (show some "none" = some sf from h2)
  rw [deref_ok _ small_mod] at h3
  rw [deref_ok _ small_fun] at h4
  obtain rfl := Result.ok_injective h3
  obtain rfl := Result.ok_injective h4
  obtain rfl : ua = 0#u32 := UScalar.eq_of_val_eq (hua.trans (by decide +kernel))
  rcases h with h | h
  · have no := resolves_false_of_search (m := Slice.from (beamc_core.utf8Bytes "dyn_tail") (len_ok _ small_mod))
      (f := Slice.from (beamc_core.utf8Bytes "none") (len_ok _ small_fun)) (a := 0#u32) (by decide +kernel)
      (by decide +kernel)
    exact absurd (Result.ok_injective (no.symm.trans h)) (by decide)
  · have no := no_override _ (Slice.from (beamc_core.utf8Bytes "none") (len_ok _ small_fun)) 0#u32
      (Slice.from_val (beamc_core.utf8Bytes "dyn_tail") (len_ok _ small_mod))
    exact absurd (Result.ok_injective (no.symm.trans h)) (by decide)

/-- **The resolver does not find `dyn_tail:none/0`**, which is no admitted builtin and not BIF first. -/
theorem missing_none0 : exportD 31 32 0 = none ∧ ¬ F0Builtin (progD.atomName 31) (progD.atomName 32) 0 ∧
    ¬ progD.bifFirst 31 32 0 :=
  ⟨by decide +kernel, by decide +kernel, none0_notFirst⟩

/-! ## The witness -/

/-- **The static premises of `RtOutApplyMfa.out_applyMfa`**, for a whole program: all but the walk's own ones and those
about the run. -/
structure ApplyStats {World : Type} (P : WProg World) (row : MachEv.AbiRow) (ssigs : Sigs)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (names : List String) : Prop where
  x86 : P.arch = MachEv.Arch.x86
  /-- Whatever the run's prophecies are. -/
  prog : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row ssigs
  move : ∀ g, g < P.nfun → MoveStat P g
  bifs : ∀ g, g < P.nfun → BifStat P g
  mfIn : ∀ g, g < P.nfun → MfIn P.arch.csrs P.prog g (P.W g).mf
  frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val
  code : ∃ dep fl, CodeStatic P.prog P.tbl dep fl
  bifLink : ∀ pid, BifLink P names pid
  keys : Keys P unpackMfa exportOf
  /-- What the image says of the names a dynamic apply resolves. -/
  apply : ApplyLink P exportOf
  /-- What gives the premise `callers`, along a run. -/
  callers : CallersStat P

section
variable {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {D : Nat → CutFnData} {W : Nat → SegCalls}

/-- `FnOwes` of each function. -/
theorem owes_dyn (A : ProgData lowD machD certs sigs envD ssaD none D W) (g : Nat)
    (hg : g < machD.functions.val.length) : FnOwes envD ssaD none g (D g) := by
  have row := row_of A low_ssa hg
  have raw : BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa := by
    rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  exact
    { ver := ver_dyn row
      raw := raw
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = _
        rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
      link :=
        { modm := by
            show progD.modAtom g = (D g).lf.ssa.mod_atom.val
            rw [mod_dyn row]
            have all : ∀ g < 5, progD.modAtom g = 31 := by decide +kernel
            exact all g (by rw [← funcs_len]; exact hg)
          lit := fun _ _ h => by cases h
          noArith := noArith_of_calls (A.calls g hg) }
      lits :=
        { index := fun _ h => by cases h
          repr := fun _ _ _ h => by cases h
          ptr := fun _ _ h => by cases h
          value := fun _ h => by cases h }
      takes := fun n ht => absurd ht (LitLeaves.not_takesLit_of noLit_dyn (A.acc g hg).mf n)
      stat := fun Es typed lits src => CutStatics.statics_of codeD_eq rfl ids_dyn row (ver_dyn row)
        (CutStatics.rows_of_accepts (A.acc g hg)) raw typed lits src }

/-- **`ApplyLink` on the object**, whatever data the checker's acceptance gives. -/
theorem applyLink_dyn {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowD .LinuxX86_64 machD certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowD machD certs sigs envD ssaD none D W) : ApplyLink (wholeD D W) exportD where
  nonzero _ _ _ _ hv := by
    obtain ⟨-, -, nz, -⟩ := exported hv
    exact nz
  function m f a w _ hv := by
    obtain ⟨g, hg, -, at_, -, ⟨id, idv, sel⟩, m31, par⟩ := exported hv
    have hg' : g < machD.functions.val.length := by rw [funcs_len]; exact hg
    have row := row_of A low_ssa hg'
    have idf : (D g).lf.ssa.id = id := UScalar.eq_of_val_eq ((ids_dyn _ _ row).trans idv.symm)
    have callee := (baseOf_spec ids_dyn row).1
    rw [idf] at callee
    obtain ⟨len, terms⟩ := par _ (A.acc g hg').lf
    exact ⟨g, hg', at_, m31.trans (mod_dyn row).symm, (exports_dyn _ _ _ _ _ _ sel callee).1, len, terms⟩
  missing m f a hb hn _ := by
    show codeD.exports m f a = .undefined
    rw [programExt_exports_of_none codeD_eq (unexported hn)]
    have hb : ¬ F0Builtin (progD.atomName m) (progD.atomName f) a := hb
    rw [atomName_eq, atomName_eq] at hb
    exact if_neg hb
  code g hg ci j cl hC n hop := by
    obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ :=
      ApplyLinkOf.apply_code (rd := runData progD) (progStruct_of_cut h) linked_dyn A hg hC hop
    exact ⟨ops, pcs, CutCallers.ulensOf_ok progD g ops _ h2 h3.1 h1, h2, h3, h4, h5, h6⟩

/-- **They hold together** on the accepted object, whatever data the checker's acceptance gives. -/
theorem stats_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowD .LinuxX86_64 machD certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowD machD certs sigs envD ssaD none D W) :
    ApplyStats (wholeD D W) calleeRow (sigsOf ssaD) exportD atoms.val := by
  have L := linked_dyn
  have U := CutCallers.ulensOf_ok progD
  obtain ⟨dep, fl, code⟩ := CodeStaticCut.codeStatic_of_cut (World := Bool) (unpack := unpackMfa)
    (exportOf := exportD) h L.funcs L.frame L.mask L.roots L.xret L.flags
  exact
    { x86 := rfl
      prog := fun cm ma pw => progStat_of (rd := ⟨CutCallers.ulensOf progD, cm, ma, pw⟩) h L A low_ssa ids_dyn
        wf_dyn (owes_dyn A) exports_dyn calleeRow_ok
      move := fun g hg => MoveStatOf.moveStat_of (rd := runData progD) L A hg
      bifs := fun g hg => MoveStatOf.bifStat_of (rd := runData progD) A hg atomNames_dyn
      mfIn := fun g hg => StubStatOf.mfIn_of L A hg
      frame := fun g hg => (StubStatOf.mfIn_of L A hg).frame
      code := ⟨dep, fl, code⟩
      bifLink := fun pid => BifLinkOf.bifLink_of (rd := runData progD) h L A U atomName_eq builtins_dyn
        (f0ApplyFree_of_table (table := atoms.val) atomName_eq rfl) (fetchLocal_of_same runtimeD_same _)
        (fetchCommute_of_still runtimeD_still pid _) xret_ne
      keys := KeysOf.keys_of (rd := runData progD) A rfl atomName_dyn entries_dyn
      apply := applyLink_dyn h A
      callers := CutCallers.callersStat_of (rd := runData progD) h L A U }

/-- **`CutFollowedProg.owes_of` at the object**: its `ApplyOk` is `applyLink_dyn`'s. -/
theorem owes_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowD .LinuxX86_64 machD certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowD machD certs sigs envD ssaD none D W) (cert : MachRel.Cert)
    (s0 : MachEv.State Bool) (σ0 : FullMachine.State Bool)
    (b : FollowRun.Boot (wholeD D W) abiReal cert s0 σ0) :
    FollowStub.RunsOwe (wholeD D W) abiReal calleeRow σ0 s0 := by
  have S := stats_of_data h A
  have P := S.prog (runData progD).cm (runData progD).ma (runData progD).pw
  exact CutFollowedProg.owes_of (rd := runData progD) h linked_dyn A (CutCallers.ulensOf_ok progD) S.prog
    atomNames_dyn (bifKeys_of (rd := runData progD) linked_dyn A (congrArg directBifKeyOf atoms_obj) atomName_dyn)
    S.keys (fun pid _ => S.bifLink pid) (RtOutMakeFun.makeFunOk_of_none P (no_makeFun noMakeFun_dyn))
    (fun _ _ _ _ => S.apply) (CutPrim.primOk_of_none P (no_prim noPrim_dyn))
    (fun _ _ _ _ h => by rcases rt_dyn _ _ _ _ h with h | h <;> simp [h]) s0 σ0 b
    (fetchCommute_of_still runtimeD_still σ0.process.pid atoms.val)

end

/-! ## The producer's call -/

/-- What `none/2`'s ops say of an op a barrier can come from: no `CallFunc`, and a `CallRt` is a yield's, or the dynamic
apply's at op 9. -/
def barOp (k : Nat) : Option beamc_core.mach.MachOp → Bool
  | some (.CallFunc _ _) => false
  | some (.CallRt s _) => match s with
    | .Yield => true
    | .ApplyMfa => k == 9
    | _ => false
  | _ => true

theorem barOps : ∀ k < 27, barOp k (machD0.ops.val[k]?) = true := by decide +kernel

theorem ops_len : machD0.ops.val.length = 27 := by decide

/-- **The producer has a call at `none/2`'s dynamic apply**, on the sample's certificates (their cuts are the
producer's). So `ApplyLink.code` is of a call there is. -/
theorem apply_call {World : Type} {sigs : Slice (U32 × U32)} {E : CutEnv World}
    {p : ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (A : ProgData lowD machD certsD sigs E p t D W) :
    ∃ (ci : Usize) (j : Nat) (c : Call (W 0).mf (W 0).sigs (W 0).atoms) (n : U32),
      (W 0).C ci j = some c ∧ c.op = .CallRt .ApplyMfa n ∧ c.pos.val = 9 := by
  have hg : 0 < machD.functions.val.length := by decide
  have hd := A.acc 0 hg
  have hc := A.calls 0 hg
  obtain ⟨ar, out, h1, h2, h3, -⟩ := hd.segs
  have lf : (D 0).lf = low0 :=
    Option.some.inj (hd.lf.symm.trans (show lowD.functions.val[0]? = some low0 from rfl))
  have mf : (D 0).mf = machD0 :=
    Option.some.inj (hd.mf.symm.trans (show machD.functions.val[0]? = some machD0 from rfl))
  have cert : (D 0).cert = cert0 :=
    Option.some.inj (hd.cert.symm.trans (show certsD.val[0]? = some cert0 from rfl))
  rw [lf, mf, cert] at h2
  have r := barrier_made sigs
  unfold barrierNone at r
  rw [h1, bind_ok, h2, bind_ok] at r
  have r' : out.segs.val.any barrier = true := Result.ok_injective r
  obtain ⟨s, hs, hr⟩ := List.any_eq_true.mp r'
  obtain ⟨i, hi, hsi⟩ := List.mem_iff_getElem.mp hs
  unfold barrier at hr
  obtain ⟨a, hm, hx⟩ := List.any_eq_true.mp hr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨b, imm, args, roots, hk⟩ : ∃ b imm args roots, a.kind = opt_verify.seg.StepKind.Barrier b imm args roots := by
    cases hkd : a.kind with
    | Barrier b imm args roots => exact ⟨b, imm, args, roots, rfl⟩
    | _ => simp [hkd] at hx
  obtain ⟨ci, hci⟩ : ∃ ci : Usize, ci.val = i := ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := out.segs.property; scalar_tac)⟩
  have hv : (cutCtxOf E p t 0 (D 0)).segs.val = out.segs.val := by
    show (D 0).segs.val = _
    rw [h3]
    exact CutCallProp.deref_val _
  have hlt : ci.val < (cutCtxOf E p t 0 (D 0)).segs.val.length := by
    rw [hv, hci]
    exact hi
  have hss : (cutCtxOf E p t 0 (D 0)).segs.val[ci.val] = s := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlt, hv, hci, List.getElem?_eq_getElem hi, hsi]
  have I := hc.inv ci hlt
  rw [hss] at I
  obtain ⟨c, hC, -, -⟩ := I.get j a hj
  -- the call's op, among `none/2`'s
  have at_ : ∀ mf', (W 0).mf = mf' → mf'.ops.val[c.pos.val]? = some c.op := by
    rintro _ rfl
    exact c.atOp
  have at_ := at_ machD0 ((A.mf 0 hg).trans mf)
  have ok := barOps c.pos.val (by rw [← ops_len]; exact (List.getElem?_eq_some_iff.mp at_).1)
  rw [at_] at ok
  rcases bar_from I hj hk hC
      (fun cond l h => EmptyArrive.jcc_notBarrier (W := W 0) I h hj hC _ _ _ _ hk) with ⟨f, n, h⟩ | ⟨sym, n, h⟩
  · rw [h] at ok
    simp [barOp] at ok
  · have notGc := bar_not_gc I hj hk hC h
    rw [h] at ok
    cases sym
    case ApplyMfa => exact ⟨ci, j, c, n, hC, h, by simpa [barOp] using ok⟩
    case Yield => exact absurd rfl notGc.1
    all_goals simp [barOp] at ok

/-- **TAIL-APPLY-RUN on a compiled object**: on `objD`'s own program and export table, the static premises of
`out_applyMfa` hold together, `CutFollowedProg.owes_of` applies, the resolver finds one name and does not find another
that is not BIF first, and the producer has a call at `none/2`'s dynamic apply. -/
theorem together_dyn :
    ProgOfImage Arch.x86 objD LoadsImageWitness.noLiterals LoadsImageWitness.bootRetBV progD (tblD Bool) ∧
    ∃ P : WProg Bool, P.prog = progD ∧ P.tbl = tblD Bool ∧ P.nfun = 5 ∧
      ApplyStats P calleeRow (sigsOf ssaD) (fun m f a => (objD.entries m f a).map (BitVec.ofNat 64)) atoms.val ∧
      (∀ cert s0 σ0, FollowRun.Boot P abiReal cert s0 σ0 → FollowStub.RunsOwe P abiReal calleeRow σ0 s0) ∧
      (∃ pc, exportD 31 32 2 = some 742 ∧ P.code.exports 31 32 2 = .function pc) ∧
      (exportD 31 32 0 = none ∧ ¬ P.prog.bifFirst 31 32 0 ∧ P.code.exports 31 32 0 = .undefined) ∧
      ∃ (ci : Usize) (j : Nat) (c : Call (P.W 0).mf (P.W 0).sigs (P.W 0).atoms) (n : U32),
        (P.W 0).C ci j = some c ∧ c.op = .CallRt .ApplyMfa n ∧ c.pos.val = 9 := by
  obtain ⟨sigs, D, W, -, A⟩ := exists_data accepted_dyn linked_dyn ssaD none (by rw [funcs_len]; decide)
    (fun g pc s sp hop => by rcases rt_dyn g pc s sp hop with h | h <;> simp [h])
  have stats := stats_of_data accepted_dyn A
  obtain ⟨f1, -⟩ := found_none2
  obtain ⟨m1, m2, m3⟩ := missing_none0
  have notBif : ¬ F0Builtin (progD.atomName 31) (progD.atomName 32) 2 := by decide +kernel
  obtain ⟨_, -, -, -, fn, -⟩ := stats.apply.function 31 32 2 742 notBif f1
  exact ⟨progOfImage_dyn Bool, wholeD D W, rfl, rfl, funcs_len, stats, owes_of_data accepted_dyn A, ⟨_, f1, fn⟩,
    ⟨m1, m3, stats.apply.missing 31 32 0 m2 m1 m3⟩, apply_call A⟩

end BeamcProofs.Top.R10.DynTailStats
