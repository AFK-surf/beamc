import BeamcProofs.Top.F0.CutStats
import BeamcProofs.Top.R10.Accepted
import BeamcProofs.Top.R10.SrcChecked

/-!
# The static facts of a CUT build's whole program hold together on the second sample (R10, x86-64)

`together_r10`: as `F0.CutWitness.together_f0`, on a compiled program that has what the F0 sample lacks. At its ops
(`has_call`, `has_raise`, `has_gc`, `has_bif`):

* `f` calls the compiled `g`, and `g` is in no set of functions that raise nothing (`raises_g`): so `CallersStat.calls`
  gives that call's exception check and its propagation code (`call_checked`), not the other branch;
* `g` raises (its missing clause), and the producer's table has a call there (`raise_call`); it allocates a tuple and
  calls the collector for room;
* `b` calls a builtin directly.

The linked program is the model's (`linkR`): its code, frames, roots and names are the selected program's; the addresses
of its functions are chosen here, no object is read.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.R10.Stats

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink programLink_exportId ExtCtx)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CallChecks (NtSet)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EndKind (kind_of_entry op_raise)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (runData calleeRow calleeRow_ok bifKeys_of)
open BeamcProofs.Top.F0.CutStats (Stats)
open BeamcProofs.Top.LoadsImageWitness (noLiterals)
open BeamcProofs.Top.R10.Accepted (accepted_r10 raiseEnds raisesG raise_made)
open BeamcProofs.Top.R10.Sample
open BeamcProofs.Top.R10.SrcChecked

set_option maxRecDepth 100000

/-! ## The linked program -/

/-- The entry address of function `g`. -/
def entryR (g : Nat) : BitVec 64 := BitVec.ofNat 64 (0x401000 + 0x1000 * g)

/-- The linked program. -/
def linkR : MachEv.Prog where
  funcs := machR.functions.val.map (·.ops.val)
  consts := fun _ => F0.ComposeWitness.x86C
  savedCsrMask g := ((machR.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machR.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt w := (List.range 5).find? fun g => entryR g == w
  xret := 0x500000
  retAddr g k := entryR g + BitVec.ofNat 64 k
  entryRet := 0x500100
  literals := noLiterals
  stackRoots g k := machStackRoots MachEv.Arch.x86.csrs machR g k
  modAtom g := ((machR.functions.val[g]?).map (·.mod_atom.val)).getD 0
  bifOfKey := directBifKeyOf machR.atom_table.val
  atomName n := machR.atom_table.val.getD n ""
  atomCount := machR.atom_table.val.length
  nparams g := ((machR.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The export table: the entry of the exported function. -/
def exportR (m f a : Nat) : Option (BitVec 64) :=
  (machFuncOfExport machR m f a).map entryR

/-- The builtins the sample calls: `erlang:atom_to_list/1` and `erlang:get_module_info/1,2`. -/
def importsR : Exports := fun m f a =>
  if m = 25 ∧ (f = 35 ∧ a = 1 ∨ f = 37 ∧ (a = 1 ∨ a = 2)) then .builtin else .undefined

theorem code_isSome : (programExt progR importsR none).isSome = true := by decide +kernel

/-- The `FullSsa` meaning of the lowered program. -/
def codeR : FullSsa.Program := (programExt progR importsR none).get code_isSome

theorem codeR_eq : programExt progR importsR none = some codeR := (Option.some_get code_isSome).symm

/-- A runtime with the sample's atom table. -/
def runtimeR : Runtime Unit := { ThunkReturnLive.runtimeLive with atomNames := atoms.val }

/-- The sample's environment. -/
noncomputable def envR : CutEnv Unit where
  runtime := runtimeR
  code := codeR
  names := ExtCtx.ofProgram progR
  arch := MachEv.Arch.x86
  prog := linkR
  tbl := MachEv.abiTable MachEv.Arch.x86 reservedThunk unpackMfa exportR
  litAddr := fun _ => none

/-- The sample's whole program of the checker's data. -/
noncomputable def wholeR (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg Unit :=
  wprog envR progR none machR.functions.val.length D W (runData linkR)

theorem linked_r10 : LinkedX86 envR machR where
  arch := rfl
  funcs := rfl
  frame _ := rfl
  mask _ := rfl
  roots _ _ := rfl
  xret := by
    show (List.range 5).find? (fun g => entryR g == 0x500000) = none
    decide
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

theorem funcs_len : machR.functions.val.length = 5 := by decide

theorem atomNames_r10 : BeamcProofs.RouteB.E2.TermCmp.AtomNames (ExtCtx.ofProgram progR).names linkR := by
  refine ⟨le_refl _, fun k n hk => ?_⟩
  show n = atoms.val.getD k ""
  rw [List.getD_eq_getElem?_getD, show atoms.val[k]? = some n from hk]
  rfl

theorem atomName_r10 (n : Nat) (s : String) (hs : lowR.atom_table.val[n]? = some s) : linkR.atomName n = s := by
  show atoms.val.getD n "" = s
  rw [List.getD_eq_getElem?_getD, show atoms.val[n]? = some s from hs, Option.getD_some]

/-! ## The source program -/

theorem ids_r10 : Opt.FullPassSound.Gvn.FunctionIds progR := by
  intro g f h
  rcases fn_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem mod_r10 {g : Nat} {f : ssa.SsaFunction} (h : progR.functions.val[g]? = some f) : f.mod_atom.val = 31 := by
  rcases fn_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem exportMod_r10 {m n a : Nat} {id : ssa.FuncId}
    (found : (programLink (funIndex := none) progR).exportId m n a = some id) : m = 31 := by
  rw [programLink_exportId] at found
  obtain ⟨⟨m', n', a', id'⟩, mem, hit⟩ := List.exists_of_findSome?_eq_some found
  have all : ∀ x ∈ exports.val, x.1.val = 31 := by decide
  have h31 : m'.val = 31 := all _ mem
  have same : m'.val = m ∧ n'.val = n ∧ a'.val = a := by
    by_contra differ
    simp only [differ, ite_false] at hit
    cases hit
  exact same.1.symm.trans h31

theorem not_erlang : atoms.val[31]? ≠ some "erlang" := by decide

/-- `progStat_of`'s `exports`: the sample exports functions of its own module. -/
theorem exports_r10 : ∀ m n a id cf pc, (programLink progR none).exportId m n a = some id →
    (programLink progR none).callee id = some (cf, pc) →
    codeR.exports m n a = .function pc ∧ runtimeR.isApply m n a = false := by
  intro m n a id cf pc hx hc
  obtain rfl := exportMod_r10 hx
  obtain ⟨hcf, -, -⟩ := programLink_callee_parts hc
  have hmod := mod_r10 hcf
  refine ⟨?_, Runtime.isApply_false_of_names (names := atoms.val) rfl fun h => not_erlang h.1⟩
  rw [← hmod] at hx ⊢
  exact BeamcProofs.Sim.F0.programExt_exports_callee codeR_eq hc hx

/-! ## The witness -/

section
variable {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {D : Nat → CutFnData} {W : Nat → SegCalls}

theorem low_ssa : progR.functions.val = lowR.functions.val.map (·.ssa) := functions_low

/-- `FnOwes` of each function. -/
theorem owes_r10 (A : ProgData lowR machR certs sigs envR progR none D W) (g : Nat)
    (hg : g < machR.functions.val.length) : FnOwes envR progR none g (D g) := by
  have row := row_of A low_ssa hg
  exact
    { ver := ver_r10 row
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = _
        rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
      link :=
        { modm := by
            show linkR.modAtom g = (D g).lf.ssa.mod_atom.val
            rw [mod_r10 row]
            have all : ∀ g < 5, linkR.modAtom g = 31 := by decide
            exact all g (by rw [← funcs_len]; exact hg)
          lit := fun _ _ h => by cases h }
      lits :=
        { index := fun _ h => by cases h
          repr := fun _ _ _ h => by cases h
          ptr := fun _ _ h => by cases h }
      stat := fun Es typed lits src => CutStatics.statics_of codeR_eq rfl ids_r10 row (ver_r10 row)
        (CutStatics.rows_of_accepts (A.acc g hg)) typed lits src }

/-- **They hold together** on the accepted sample, whatever data the checker's acceptance gives. -/
theorem stats_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowR .LinuxX86_64 machR certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowR machR certs sigs envR progR none D W) :
    Stats (wholeR D W) calleeRow (sigsOf progR) exportR := by
  have L := linked_r10
  have st := progStruct_of_cut h
  have U := CutCallers.ulensOf_ok linkR
  exact
    { prog := progStat_of (rd := runData linkR) h L A low_ssa ids_r10 wf_r10 (owes_r10 A) exports_r10 calleeRow_ok
      callers := CutCallers.callersStat_of (rd := runData linkR) h L A U
      keys := KeysOf.keys_of (rd := runData linkR) A rfl atomName_r10
      bifKeys := bifKeys_of (rd := runData linkR) L A rfl
      raise := fun g hg ci j c hC n hop => CutCallers.raiseCode_of (rd := runData linkR) h L A U hg hC hop
      move := fun g hg => MoveStatOf.moveStat_of (rd := runData linkR) L A hg
      bifs := fun g hg => MoveStatOf.bifStat_of (rd := runData linkR) A hg atomNames_r10
      stub := fun g hg => StubStatOf.stubStat_of (rd := runData linkR) st L A hg
      seg := fun g hg => SegStatOf.segStat_of st L A hg }

end

/-- **The producer has a call at `g`'s raise**: a step of its table, whose op is the `CallRt Raise`. So the facts of
`Stats.raise` are of a call there is. -/
theorem raise_call {World : Type} {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
    {p : ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (A : ProgData lowR machR certs sigs E p t D W) :
    ∃ (ci : Usize) (j : Nat) (c : BeamcProofs.CertCheck.SegprodTrace.Call (W 1).mf (W 1).sigs (W 1).atoms) (n : U32),
      (W 1).C ci j = some c ∧ c.op = .CallRt .Raise n := by
  have hg : 1 < machR.functions.val.length := by decide
  have hd := A.acc 1 hg
  have hc := A.calls 1 hg
  obtain ⟨ar, out, h1, h2, h3, -⟩ := hd.segs
  have lf : (D 1).lf = low1 :=
    Option.some.inj (hd.lf.symm.trans (show lowR.functions.val[1]? = some low1 from rfl))
  have mf : (D 1).mf = mach1 :=
    Option.some.inj (hd.mf.symm.trans (show machR.functions.val[1]? = some mach1 from rfl))
  rw [lf, mf] at h2
  have r := raise_made sigs
  unfold raisesG at r
  rw [h1, bind_ok, h2, bind_ok] at r
  have r' : out.segs.val.any raiseEnds = true := Result.ok_injective r
  obtain ⟨s, hs, hr⟩ := List.any_eq_true.mp r'
  obtain ⟨i, hi, hsi⟩ := List.mem_iff_getElem.mp hs
  unfold raiseEnds at hr
  obtain ⟨⟨v, e⟩, hm, hx⟩ := List.any_eq_true.mp hr
  rw [Bool.and_eq_true] at hx
  obtain ⟨he, hk⟩ := hx
  obtain ⟨cl, rs, rfl⟩ : ∃ cl rs, e = opt_verify.seg.SegEnd.Raise cl rs := by
    cases e with
    | Raise cl rs => exact ⟨cl, rs, rfl⟩
    | _ => simp at he
  obtain ⟨a, ha, hE⟩ : ∃ a, s.steps.val[v.val]? = some a ∧ a.kind = opt_verify.seg.StepKind.End := by
    unfold BeamcProofs.CertCheck.EvalSparse.lget at hk
    cases hl : s.steps.val[v.val]? with
    | none => simp [hl] at hk
    | some a =>
      refine ⟨a, rfl, ?_⟩
      cases hkd : a.kind with
      | End => rfl
      | _ => simp [hl, hkd] at hk
  obtain ⟨ci, hci⟩ : ∃ ci : Usize, ci.val = i := ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := out.segs.property; scalar_tac)⟩
  have hv : (cutCtxOf E p t 1 (D 1)).segs.val = out.segs.val := by
    show (D 1).segs.val = _
    rw [h3]
    exact CutCallProp.deref_val _
  have hlt : ci.val < (cutCtxOf E p t 1 (D 1)).segs.val.length := by
    rw [hv, hci]
    exact hi
  have hss : (cutCtxOf E p t 1 (D 1)).segs.val[ci.val] = s := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlt, hv, hci, List.getElem?_eq_getElem hi, hsi]
  have I := hc.inv ci hlt
  have en := hc.ends ci hlt
  rw [hss] at I en
  obtain ⟨c, hC, -, -⟩ := I.get v.val a ha
  have kind := kind_of_entry en.sorted ha hE hm rfl
  obtain ⟨n, hop⟩ := op_raise I en ha hE hC kind
  exact ⟨ci, v.val, c, n, hC, hop⟩

/-- **R10 on the second sample**: the facts hold together, and the producer has a call at `g`'s raise. -/
theorem together_r10 :
    ∃ (P : WProg Unit) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = machR.functions.val.map (·.ops.val) ∧ P.nfun = 5 ∧
        P.tbl.thunkOf = reservedThunk ∧ Stats P calleeRow (sigsOf progR) exportOf ∧
        ∃ (ci : Usize) (j : Nat) (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W 1).mf (P.W 1).sigs (P.W 1).atoms)
          (n : U32), (P.W 1).C ci j = some c ∧ c.op = .CallRt .Raise n := by
  obtain ⟨sigs, D, W, -, A⟩ := exists_data accepted_r10 linked_r10 progR none (by rw [funcs_len]; decide)
  exact ⟨wholeR D W, _, rfl, funcs_len, rfl, stats_of_data accepted_r10 A, raise_call A⟩

/-! ## What the sample exercises -/

variable {P : WProg Unit} (code : P.prog.funcs = machR.functions.val.map (·.ops.val))
include code

theorem opAt_eq (g pc : Nat) : P.prog.opAt g pc = linkR.opAt g pc := by
  unfold MachEv.Prog.opAt
  rw [code]
  rfl

/-- `f` calls `g`. -/
theorem has_call : P.prog.opAt 0 11 = some (.CallFunc 1#u32 1#u32) := (opAt_eq code 0 11).trans rfl

/-- `g` raises. -/
theorem has_raise : P.prog.opAt 1 39 = some (.CallRt .Raise 1#u32) := (opAt_eq code 1 39).trans rfl

/-- `g`'s heap check calls the collector. -/
theorem has_gc : P.prog.opAt 1 51 = some (.CallRt .GcAlloc 2#u32) := (opAt_eq code 1 51).trans rfl

/-- `b` calls a builtin directly. -/
theorem has_bif : P.prog.opAt 2 7 = some (.CallFunc 4294967291#u32 1#u32) := (opAt_eq code 2 7).trans rfl

/-- `g` is in no set of functions that raise nothing. -/
theorem raises_g {NT : Nat → Prop} (h : NtSet P NT) : ¬ NT 1 := fun hg => h 1 hg 39 _ (has_raise code)

/-- **`CallersStat` says something here**: the call of `g` has its check, on a propagation code. -/
theorem call_checked (thunks : P.tbl.thunkOf = reservedThunk) (h : CallersRun.CallersStat P) :
    (∃ (q : Usize) (l : U32), q.val = 11 ∧ RetSiteOf.CheckAt (P.W 0).p0 (P.W 0).mf q l) ∧
      ∀ fr : MachFrame, fr.func = 0 → fr.retOp = 12 →
        ∃ L ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L fr := by
  obtain ⟨NT, closed, calls⟩ := h.calls
  have none : P.tbl.thunkOf (1#u32 : U32).val = none := by rw [thunks]; decide
  exact (calls 0 11 1#u32 1#u32 (has_call code) none).resolve_left (raises_g code closed)

end BeamcProofs.Top.R10.Stats
