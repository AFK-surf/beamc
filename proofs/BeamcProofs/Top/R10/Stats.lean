import BeamcProofs.Top.F0.CutStats
import BeamcProofs.Top.R10.Accepted
import BeamcProofs.Top.R10.SrcChecked

/-!
# The static facts of a CUT build's whole program hold together on the second sample (R10, x86-64)

`together_r10`: as `F0.CutWitness.together_f0`, on a compiled program that has what the F0 sample lacks:

* `f` calls the compiled `g` (`has_call`), and `g` is in no set of functions that raise nothing (`raises_g`): so
  `CallersStat.calls` gives that call's exception check and its propagation code (`call_checked`), not the other branch;
* `g` raises, its missing clause (`has_raise`), and the producer's table has a call there (`raise_call`): `Stats.raise`
  is of a call there is;
* `f`'s frame grows the stack (`has_grow`), and `b` calls a builtin directly (`has_bif`). Of these two only the op is
  shown, not the producer's call at it.

It makes no closure, so `Stats.makeFun` holds of no call. What it does not have either is a heap allocation, so
`StubStat.roomRegs` holds of no op here: this source builds no tuple and no list cell. The certified build does accept
opcodes that allocate (`LiftAdmit.wideOps`). Nor does it take a literal's address (`noLit_r10`), and no literal has one
here: `FnOwes.takes` and `lits` hold vacuously.

The linked program is the model's (`linkR`): its code, frames, roots and names are the selected program's; the addresses
of its functions are chosen here, no object is read. As at F0 the whole program is taken without a function-value table.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.R10.Stats

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink programLink_exportId ExtCtx literalTable)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CallChecks (NtSet)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EndKind (kind_of_entry op_raise)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (runData calleeRow calleeRow_ok bifKeys_of)
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (programExt_exports_of_none)
open BeamcProofs.Top.F0.CutStats (Stats rtAdmitted rt_of_all noMakeFun
  no_makeFun noPrim no_prim noCallInd)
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
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN machR.atom_table.val
  nparams g := ((machR.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The export table: the entry of the exported function. -/
def exportR (m f a : Nat) : Option (BitVec 64) :=
  (machFuncOfExport machR m f a).map entryR

/-- The imports: the admitted builtins, by the sample's names. -/
def importsR : Exports := fun m f a =>
  if (atoms.val.getD m "", atoms.val.getD f "", a) ∈ f0Builtins then .builtin else .undefined

theorem code_isSome : (programExt progR importsR none).isSome = true := by decide +kernel

/-- The `FullSsa` meaning of the lowered program. -/
def codeR : FullSsa.Program := (programExt progR importsR none).get code_isSome

theorem codeR_eq : programExt progR importsR none = some codeR := (Option.some_get code_isSome).symm

/-- A runtime with the sample's atom table. -/
def runtimeR : Runtime Bool := { ThunkReturnLive.runtimeLive with atomNames := atoms.val }

/-- Its builtins answer the same in both worlds. -/
theorem runtimeR_same (w w' : Bool) (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtimeR.bifStep w' callerMod modAtom funAtom args).1 = (runtimeR.bifStep w callerMod modAtom funAtom args).1 := by
  unfold Runtime.bifStep
  cases pureOutcome runtimeR.atomNames modAtom funAtom args <;> rfl

/-- R-RT-FETCH-APART of it: it answers every call the same in both worlds, and it never looks. -/
theorem runtimeR_apart (pid : EntityId) : runtimeR.F0FetchApart pid atoms.val :=
  Runtime.fetchApart_of_same runtimeR_same (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- The sample's environment. -/
noncomputable def envR : CutEnv Bool where
  runtime := runtimeR
  code := codeR
  names := ExtCtx.ofProgram progR
  arch := MachEv.Arch.x86
  prog := linkR
  tbl := MachEv.abiTable MachEv.Arch.x86 reservedThunk unpackMfa exportR
  litAddr := fun _ => none

/-- The sample's whole program of the checker's data. -/
noncomputable def wholeR (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg Bool :=
  wprog envR progR none machR.functions.val.length D W (runData linkR)

theorem linked_r10 : LinkedX86 envR machR where
  arch := rfl
  funcs := rfl
  frame _ := rfl
  mask _ := rfl
  nparams _ := rfl
  roots _ _ := rfl
  xret := by
    show (List.range 5).find? (fun g => entryR g == 0x500000) = none
    decide
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

theorem xret_ne : linkR.xret ≠ 0 := by
  show (0x500000 : BitVec 64) ≠ 0
  decide

theorem funcs_len : machR.functions.val.length = 5 := by decide

/-- Every export's address is the x-entry of a function of the program. -/
theorem entries_r10 (m f a : Nat) (w : BitVec 64) (h : exportR m f a = some w) : RunFrames.XEntry linkR w := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  have all : ∀ g < 5, linkR.funcAt (entryR g) = some g ∧ g < linkR.funcs.length ∧ linkR.nparams g ≤ 256 := by decide
  exact ⟨g, all g (by rw [← funcs_len]; exact machFuncOfExport_lt hg)⟩

/-- Every address the program names a function at is that function's x-entry. -/
theorem codes_r10 (w : BitVec 64) (g : Nat) (h : linkR.funcAt w = some g) : RunFrames.XEntry linkR w := by
  have found : (List.range 5).find? (fun g => entryR g == w) = some g := h
  have all : ∀ g < 5, g < linkR.funcs.length ∧ linkR.nparams g ≤ 256 := by decide
  exact ⟨g, h, all g (List.mem_range.mp (List.mem_of_find?_eq_some found))⟩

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

/-- The admitted builtins the sample can name are builtins of its program: `r10` is no module of theirs. -/
theorem builtins_r10 : ∀ m f a, F0Builtin (linkR.atomName m) (linkR.atomName f) a →
    codeR.exports m f a = .builtin := by
  intro m f a hb
  have own : (programLink (funIndex := none) progR).exportId m f a = none := by
    cases found : (programLink (funIndex := none) progR).exportId m f a with
    | none => rfl
    | some id =>
      obtain rfl := exportMod_r10 found
      have here : linkR.atomName 31 = "r10" := rfl
      rw [here] at hb
      simp [F0Builtin, f0Builtins] at hb
  rw [programExt_exports_of_none codeR_eq own]
  exact if_pos hb

theorem rt_r10 : ∀ ops ∈ linkR.funcs, ∀ op ∈ ops, rtAdmitted op = true := by
  show ∀ ops ∈ machR.functions.val.map (·.ops.val), ∀ op ∈ ops, rtAdmitted op = true
  decide +kernel

theorem noMakeFun_r10 : ∀ ops ∈ linkR.funcs, ∀ op ∈ ops, noMakeFun op = true := by
  show ∀ ops ∈ machR.functions.val.map (·.ops.val), ∀ op ∈ ops, noMakeFun op = true
  decide +kernel

theorem noPrim_r10 : ∀ ops ∈ linkR.funcs, ∀ op ∈ ops, noPrim op = true := by
  show ∀ ops ∈ machR.functions.val.map (·.ops.val), ∀ op ∈ ops, noPrim op = true
  decide +kernel

theorem noCallInd_r10 : ∀ ops ∈ linkR.funcs, ∀ op ∈ ops, noCallInd op = true := by
  show ∀ ops ∈ machR.functions.val.map (·.ops.val), ∀ op ∈ ops, noCallInd op = true
  decide +kernel

/-! ## The witness -/

section
variable {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {D : Nat → CutFnData} {W : Nat → SegCalls}

theorem low_ssa : progR.functions.val = lowR.functions.val.map (·.ssa) := functions_low

/-- No op takes a literal's address. -/
theorem noLit_r10 : ∀ f ∈ machR.functions.val, ∀ op ∈ f.ops.val, LitLeaves.litLea op = false := by
  decide +kernel

/-- `FnOwes` of each function. -/
theorem owes_r10 (A : ProgData lowR machR certs sigs envR progR none D W) (g : Nat)
    (hg : g < machR.functions.val.length) : FnOwes envR progR none g (D g) := by
  have row := row_of A low_ssa hg
  have raw : BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa := by
    rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  exact
    { ver := ver_r10 row
      raw := raw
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
          ptr := fun _ _ h => by cases h
          value := fun _ h => by cases h
          litTuples := ⟨by change atoms.val.Nodup; decide +kernel,
            fun litId elems hmem v hval =>
              collect_lit_tuples_sound (p := progR) (t := none) (A.acc g hg).litTuples_eq litId elems hmem v hval⟩ }
      takes := fun n ht => absurd ht (LitLeaves.not_takesLit_of noLit_r10 (A.acc g hg).mf n)
      stat := fun Es typed lits src => CutStatics.statics_of codeR_eq rfl ids_r10 row (ver_r10 row)
        (CutStatics.rows_of_accepts (A.acc g hg)) raw typed lits src }

/-- **They hold together** on the accepted sample, whatever data the checker's acceptance gives. -/
theorem stats_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowR .LinuxX86_64 machR certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowR machR certs sigs envR progR none D W) :
    Stats (wholeR D W) calleeRow (sigsOf progR) exportR atoms.val := by
  have L := linked_r10
  have st := progStruct_of_cut h
  have U := CutCallers.ulensOf_ok linkR
  obtain ⟨dep, fl, code⟩ := CodeStaticCut.codeStatic_of_cut (World := Bool) (unpack := unpackMfa)
    (exportOf := exportR) h L.funcs L.frame L.mask L.roots L.xret L.flags
  have prog := fun cm ma pw => progStat_of (rd := ⟨CutCallers.ulensOf linkR, cm, ma, pw⟩) h L A low_ssa ids_r10
    wf_r10 (owes_r10 A) exports_r10 calleeRow_ok
  exact
    { x86 := rfl
      prog := prog
      makeFun := RtOutMakeFun.makeFunOk_of_none (prog (runData linkR).cm (runData linkR).ma (runData linkR).pw)
        (no_makeFun noMakeFun_r10)
      prims := CutPrim.primOk_of_none (prog (runData linkR).cm (runData linkR).ma (runData linkR).pw)
        (no_prim noPrim_r10)
      code := ⟨dep, fl, code⟩
      rt := rt_of_all rt_r10
      callers := CutCallers.callersStat_of (rd := runData linkR) h L A U
      keys := KeysOf.keys_of (rd := runData linkR) A rfl atomName_r10 entries_r10 codes_r10
      bifKeys := bifKeys_of (rd := runData linkR) L A rfl atomName_r10
      bifLink := fun pid => BifLinkOf.bifLink_of (rd := runData linkR) h L A U (fun _ => rfl) rfl builtins_r10
        (f0ApplyFree_of_table (table := atoms.val) (fun _ => rfl) rfl) (runtimeR_apart pid)
        xret_ne
      raise := fun g hg ci j c hC n hop => CutCallers.raiseCode_of (rd := runData linkR) h L A U hg hC hop
      frame := fun g hg => (StubStatOf.mfIn_of L A hg).frame
      regs := fun g hg => StubStays.regsAre_x86 (StubStatOf.regs_of A hg)
      named := fun g hg => CutFnStat.named_ne_none (A.acc g hg) envR progR none
      move := fun g hg => MoveStatOf.moveStat_of (rd := runData linkR) L A hg
      bifs := fun g hg => MoveStatOf.bifStat_of (rd := runData linkR) A hg atomNames_r10
      stub := fun g hg => StubStatOf.stubStat_of (rd := runData linkR) st L A hg
      seg := fun g hg => SegStatOf.segStat_of st L A hg }

/-- **`ApplyLink` at the sample**: `R10` has no `CallRt ApplyMfa`, and its 4 exports match `progR`. -/
theorem applyLink_r10 {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (A : ProgData lowR machR certs sigs envR progR none D W)
    (S : Stats (wholeR D W) calleeRow (sigsOf progR) exportR atoms.val) :
    RtOutApplyMfa.ApplyLink (wholeR D W) exportR where
  nonzero := fun m f a w h => by
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    have all : ∀ g < 5, entryR g ≠ 0 := by decide
    exact all g (by rw [← funcs_len]; exact machFuncOfExport_lt hg)
  function := fun m f a w _ h => by
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlt : g < 5 := by rw [← funcs_len]; exact machFuncOfExport_lt hg
    have hfa : linkR.funcAt (entryR g) = some g :=
      (show ∀ g < 5, linkR.funcAt (entryR g) = some g by decide) g hlt
    have hex : (m = 31 ∧ f = 38 ∧ a = 1 ∧ g = 4) ∨ (m = 31 ∧ f = 38 ∧ a = 0 ∧ g = 3) ∨
        (m = 31 ∧ f = 36 ∧ a = 1 ∧ g = 2) ∨ (m = 31 ∧ f = 32 ∧ a = 1 ∧ g = 0) := by
      unfold machFuncOfExport at hg
      obtain ⟨⟨m', f', a', fid⟩, he, hf⟩ := Option.bind_eq_some_iff.mp hg
      have hpred := (List.find?_eq_some_iff_append.mp he).1
      have hmem := List.mem_of_find?_eq_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpred
      have hlist : (m', f', a', fid) ∈
          [(31#u32, (38#u32, (1#u32, 4#u32))), (31#u32, (38#u32, (0#u32, 3#u32))),
           (31#u32, (36#u32, (1#u32, 2#u32))), (31#u32, (32#u32, (1#u32, 0#u32)))] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
      rcases hlist with h | h | h | h <;> cases h
      · have hidx : (machR.functions.val.findIdx? fun g => g.id.val == 4) = some 4 := by decide
        exact .inl ⟨rfl, rfl, rfl, Option.some.inj (hf.symm.trans hidx)⟩
      · have hidx : (machR.functions.val.findIdx? fun g => g.id.val == 3) = some 3 := by decide
        exact .inr (.inl ⟨rfl, rfl, rfl, Option.some.inj (hf.symm.trans hidx)⟩)
      · have hidx : (machR.functions.val.findIdx? fun g => g.id.val == 2) = some 2 := by decide
        exact .inr (.inr (.inl ⟨rfl, rfl, rfl, Option.some.inj (hf.symm.trans hidx)⟩))
      · have hidx : (machR.functions.val.findIdx? fun g => g.id.val == 0) = some 0 := by decide
        exact .inr (.inr (.inr ⟨rfl, rfl, rfl, Option.some.inj (hf.symm.trans hidx)⟩))
    have hD := A.acc g (by rw [funcs_len]; exact hlt)
    have hlf : progR.functions.val[g]? = some (D g).lf.ssa := by
      have : lowR.functions.val[g]? = some (D g).lf := hD.lf
      change (lowR.functions.val.map (·.ssa))[g]? = some (D g).lf.ssa
      rw [List.getElem?_map, this]; rfl
    obtain ⟨hcal, -⟩ := baseOf_spec ids_r10 hlf
    have hprog : ∀ {id : ssa.FuncId}, (programLink progR none).exportId m f a = some id →
        (D g).lf.ssa.id = id →
        (D g).lf.ssa.mod_atom.val = m →
        (D g).lf.ssa.param_types.val.length = a →
        (∀ t ∈ (D g).lf.ssa.param_types.val, t = .Term) →
        g < (wholeR D W).nfun ∧ (wholeR D W).prog.funcAt (entryR g) = some g ∧
        m = ((wholeR D W).X g).m ∧ codeR.exports m f a = .function ((wholeR D W).X g).base ∧
        ((wholeR D W).X g).f.param_types.val.length = a ∧
        ∀ t ∈ ((wholeR D W).X g).f.param_types.val, t = .Term := by
      intro id hx hid hm hp ht
      refine ⟨by show g < machR.functions.val.length; rw [funcs_len]; exact hlt, hfa, hm.symm, ?_, hp, ht⟩
      exact (exports_r10 m f a id (D g).lf.ssa (baseOf progR (D g).lf.ssa) hx (hid ▸ hcal)).1
    rcases hex with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hf4 : (D 4).lf.ssa = low4.ssa := by
        rcases fn_cases hlf with h | h | h | h | h <;> first | exact h.2 | exact absurd h.1 (by omega)
      exact ⟨4, hprog (id := 4#u32) (by decide +kernel) (by rw [hf4]; rfl) (by rw [hf4]; rfl)
        (by rw [hf4]; rfl) (by rw [hf4]; intro t ht; simp [show low4.ssa.param_types.val = [.Term] from rfl] at ht; exact ht)⟩
    · have hf3 : (D 3).lf.ssa = low3.ssa := by
        rcases fn_cases hlf with h | h | h | h | h <;> first | exact h.2 | exact absurd h.1 (by omega)
      exact ⟨3, hprog (id := 3#u32) (by decide +kernel) (by rw [hf3]; rfl) (by rw [hf3]; rfl)
        (by rw [hf3]; rfl) (by rw [hf3]; intro t ht; simp [show low3.ssa.param_types.val = [] from rfl] at ht)⟩
    · have hf2 : (D 2).lf.ssa = low2.ssa := by
        rcases fn_cases hlf with h | h | h | h | h <;> first | exact h.2 | exact absurd h.1 (by omega)
      exact ⟨2, hprog (id := 2#u32) (by decide +kernel) (by rw [hf2]; rfl) (by rw [hf2]; rfl)
        (by rw [hf2]; rfl) (by rw [hf2]; intro t ht; simp [show low2.ssa.param_types.val = [.Term] from rfl] at ht; exact ht)⟩
    · have hf0 : (D 0).lf.ssa = low0.ssa := by
        rcases fn_cases hlf with h | h | h | h | h <;> first | exact h.2 | exact absurd h.1 (by omega)
      exact ⟨0, hprog (id := 0#u32) (by decide +kernel) (by rw [hf0]; rfl) (by rw [hf0]; rfl)
        (by rw [hf0]; rfl) (by rw [hf0]; intro t ht; simp [show low0.ssa.param_types.val = [.Term] from rfl] at ht; exact ht)⟩
  missing := fun m f a hnb hnone _ => by
    have hown : (programLink progR none).exportId m f a = none := by
      cases hx : (programLink progR none).exportId m f a with
      | none => rfl
      | some id =>
        exfalso
        rw [programLink_exportId] at hx
        obtain ⟨⟨m', f', a', id'⟩, hmem, hhit⟩ := List.exists_of_findSome?_eq_some hx
        have hlist : (m', f', a', id') ∈
            [(31#u32, (38#u32, (1#u32, 4#u32))), (31#u32, (38#u32, (0#u32, 3#u32))),
             (31#u32, (36#u32, (1#u32, 2#u32))), (31#u32, (32#u32, (1#u32, 0#u32)))] := hmem
        have hsame : m'.val = m ∧ f'.val = f ∧ a'.val = a := by
          by_contra diff
          simp only [diff, ite_false] at hhit
          cases hhit
        obtain ⟨rfl, rfl, rfl⟩ := hsame
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
        rcases hlist with h | h | h | h <;> cases h <;> exact absurd hnone (by decide)
    show codeR.exports m f a = .undefined
    rw [programExt_exports_of_none codeR_eq hown]
    exact if_neg hnb
  applies := by
    funext m f n
    show linkR.isApply m f n = runtimeR.isApply m f n
    simp only [MachEv.Prog.isApply, Runtime.isApply, linkR, runtimeR, List.getD_eq_getElem?_getD]
    have hA : machR.atom_table.val = atoms.val := rfl
    rw [hA]
    cases atoms.val[m]? <;> cases atoms.val[f]? <;> simp
  code0 := by
    show linkR.funcAt 0 = none
    decide
  lambda := fun m index arity n code hl => by
    exfalso
    change linkR.literals.lambda m index arity n = some code at hl
    have hnone : linkR.literals.lambda m index arity n = none := rfl
    rw [hnone] at hl
    cases hl
  code := fun g hg ci j cl hC n hop => by
    have hcode : (wholeR D W).prog.funcs[g]? = some ((wholeR D W).W g).mf.ops.val :=
      ((S.prog (runData linkR).cm (runData linkR).ma (runData linkR).pw).fn g hg).table.code
    have hopP : (wholeR D W).prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
      unfold MachEv.Prog.opAt
      rw [hcode]
      exact hop ▸ cl.atOp
    exact absurd (S.rt g cl.pos.val .ApplyMfa n hopP) (by simp)
  rows := fun g hg ci j cl hC n hop _ => by
    have hcode : (wholeR D W).prog.funcs[g]? = some ((wholeR D W).W g).mf.ops.val :=
      ((S.prog (runData linkR).cm (runData linkR).ma (runData linkR).pw).fn g hg).table.code
    have hopP : (wholeR D W).prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
      unfold MachEv.Prog.opAt
      rw [hcode]
      exact hop ▸ cl.atOp
    exact absurd (S.rt g cl.pos.val .ApplyMfa n hopP) (by simp)
  codeFun := fun g hg ci j cl hC n hop => by
    have hcode : (wholeR D W).prog.funcs[g]? = some ((wholeR D W).W g).mf.ops.val :=
      ((S.prog (runData linkR).cm (runData linkR).ma (runData linkR).pw).fn g hg).table.code
    have hopP : (wholeR D W).prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
      unfold MachEv.Prog.opAt
      rw [hcode]
      exact hop ▸ cl.atOp
    exact absurd (S.rt g cl.pos.val .ApplyFun n hopP) (by simp)
  rowsFun := fun g hg ci j cl hC n hop _ => by
    have hcode : (wholeR D W).prog.funcs[g]? = some ((wholeR D W).W g).mf.ops.val :=
      ((S.prog (runData linkR).cm (runData linkR).ma (runData linkR).pw).fn g hg).table.code
    have hopP : (wholeR D W).prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
      unfold MachEv.Prog.opAt
      rw [hcode]
      exact hop ▸ cl.atOp
    exact absurd (S.rt g cl.pos.val .ApplyFun n hopP) (by simp)
  codePacked := fun g hg ci j cl hC f n hop hf op imm xs roots ws hr hopE _ => by
    have e := cl.eq
    rw [hr, hop] at e
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hres, -⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf e hopE
    obtain ⟨_, _, -, -, hci⟩ := BeamcProofs.RouteB.Checker.MacroWindow.resolver_ops hres
    have hfuncs : linkR.funcs[g]? = some ((wholeR D W).W g).mf.ops.val := by
      show (machR.functions.val.map (·.ops.val))[g]? = some _
      rw [List.getElem?_map, (A.acc g hg).mf]
      exact congrArg (fun m => some m.ops.val) (A.mf g hg).symm
    have hbad := noCallInd_r10 _ (List.mem_of_getElem? hfuncs) _
      (List.mem_of_getElem? (by simpa [wholeR] using hci))
    simp [noCallInd] at hbad
  rowsPacked := fun g hg ci j cl hC f n hop hf op imm xs roots ws hr hopE => by
    have e := cl.eq
    rw [hr, hop] at e
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hres, -⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf e hopE
    obtain ⟨_, _, -, -, hci⟩ := BeamcProofs.RouteB.Checker.MacroWindow.resolver_ops hres
    have hfuncs : linkR.funcs[g]? = some ((wholeR D W).W g).mf.ops.val := by
      show (machR.functions.val.map (·.ops.val))[g]? = some _
      rw [List.getElem?_map, (A.acc g hg).mf]
      exact congrArg (fun m => some m.ops.val) (A.mf g hg).symm
    have hbad := noCallInd_r10 _ (List.mem_of_getElem? hfuncs) _
      (List.mem_of_getElem? (by simpa [wholeR] using hci))
    simp [noCallInd] at hbad

/-- **`CutFollowedProg.owes_of` at the sample** (as `F0.CutStats.owes_of_data`). -/
theorem owes_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut lowR .LinuxX86_64 machR certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData lowR machR certs sigs envR progR none D W) (cert : MachRel.Cert)
    (s0 : MachEv.State Bool) (σ0 : FullMachine.State Bool)
    (b : FollowRun.Boot (wholeR D W) abiReal cert s0 σ0) :
    FollowStub.RunsOwe (wholeR D W) abiReal calleeRow σ0 s0 := by
  have S := stats_of_data h A
  exact CutFollowedProg.owes_of (rd := runData linkR) h linked_r10 A (CutCallers.ulensOf_ok linkR) S.prog
    atomNames_r10 S.bifKeys S.keys (fun pid _ => S.bifLink pid) S.makeFun
    (fun _ _ _ _ => applyLink_r10 A S) S.prims
    (fun _ _ _ _ h => by rcases S.rt _ _ _ _ h with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
    (fun g hg => (owes_r10 A g hg).raw) s0 σ0 b
    (runtimeR_apart σ0.process.pid)

end

/-- **The producer has a call at `g`'s raise**, on the sample's certificates (their cuts are the producer's): a step of
its table, whose op is the `CallRt Raise`. So the facts of `Stats.raise` are of a call there is. -/
theorem raise_call {World : Type} {sigs : Slice (U32 × U32)} {E : CutEnv World}
    {p : ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (A : ProgData lowR machR certsR sigs E p t D W) :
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
  have cert : (D 1).cert = cert1 :=
    Option.some.inj (hd.cert.symm.trans (show certsR.val[1]? = some cert1 from rfl))
  rw [lf, mf, cert] at h2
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

/-! ## What the sample exercises -/

section
variable {P : WProg Bool} (code : P.prog.funcs = machR.functions.val.map (·.ops.val))
include code

theorem opAt_eq (g pc : Nat) : P.prog.opAt g pc = linkR.opAt g pc := by
  unfold MachEv.Prog.opAt
  rw [code]
  rfl

/-- `f` calls `g`. -/
theorem has_call : P.prog.opAt 0 11 = some (.CallFunc 1#u32 1#u32) := (opAt_eq code 0 11).trans rfl

/-- `f` grows the stack for its frame. -/
theorem has_grow : P.prog.opAt 0 19 = some (.GrowStack 8#u32) := (opAt_eq code 0 19).trans rfl

/-- `g` raises. -/
theorem has_raise : P.prog.opAt 1 16 = some (.CallRt .Raise 1#u32) := (opAt_eq code 1 16).trans rfl

/-- `b` calls a builtin directly. -/
theorem has_bif : P.prog.opAt 2 7 = some (.CallFunc 4294967291#u32 1#u32) := (opAt_eq code 2 7).trans rfl

/-- `g` is in no set of functions that raise nothing. -/
theorem raises_g {NT : Nat → Prop} (h : NtSet P NT) : ¬ NT 1 := fun hg => h 1 hg 16 _ (has_raise code)

/-- **`CallersStat` says something here**: the call of `g` has its check, on a propagation code. -/
theorem call_checked (thunks : P.tbl.thunkOf = reservedThunk) (h : CallersRun.CallersStat P)
    (hnlc : ¬ CutUnwind.LocalCheck P 0 11) :
    (∃ (q : Usize) (l : U32), q.val = 11 ∧ RetSiteOf.CheckAt (P.W 0).p0 (P.W 0).mf q l) ∧
      ∀ fr : MachFrame, fr.func = 0 → fr.retOp = 12 →
        ∃ L ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L fr := by
  obtain ⟨NT, closed, calls⟩ := h.calls
  have none : P.tbl.thunkOf (1#u32 : U32).val = none := by rw [thunks]; decide
  exact ((calls 0 11 1#u32 1#u32 (has_call code) none).resolve_left (raises_g code closed)).resolve_left hnlc

end

/-- **R10 on the second sample**: the facts hold together, `CutFollowedProg.owes_of` applies, the producer has a call
at `g`'s raise, and `f`'s call of `g` has its check, on a propagation code. -/
theorem together_r10 :
    ∃ (P : WProg Bool) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = machR.functions.val.map (·.ops.val) ∧ P.nfun = 5 ∧
        P.tbl.thunkOf = reservedThunk ∧ Stats P calleeRow (sigsOf progR) exportOf atoms.val ∧
        (∀ cert s0 σ0, FollowRun.Boot P abiReal cert s0 σ0 → FollowStub.RunsOwe P abiReal calleeRow σ0 s0) ∧
        (∃ (ci : Usize) (j : Nat) (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W 1).mf (P.W 1).sigs (P.W 1).atoms)
          (n : U32), (P.W 1).C ci j = some c ∧ c.op = .CallRt .Raise n) ∧
        (∃ (q : Usize) (l : U32), q.val = 11 ∧ RetSiteOf.CheckAt (P.W 0).p0 (P.W 0).mf q l) ∧
        ∀ fr : MachFrame, fr.func = 0 → fr.retOp = 12 →
          ∃ L ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L fr := by
  obtain ⟨sigs, D, W, -, A⟩ := exists_data accepted_r10 linked_r10 progR none (by rw [funcs_len]; decide)
    (fun g pc s sp hop => by rcases rt_of_all rt_r10 g pc s sp hop with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
  have stats := stats_of_data accepted_r10 A
  have hnlc0 : ¬ CutUnwind.LocalCheck (wholeR D W) 0 11 := by
    rintro ⟨q, l, -, -, hop, hnp⟩
    have h0 : 0 < machR.functions.val.length := by decide
    have hmf0 : ((wholeR D W).W 0).mf = mach0 := by
      have := (A.acc 0 h0).mf
      exact (A.mf 0 h0).trans (Option.some.inj this).symm
    rw [hmf0] at hop hnp
    have h13 : mach0.ops.val[11 + 2]? = some (.Jcc .Eq 2#u32) := rfl
    rw [h13] at hop
    have hl : l = 2#u32 := by cases hop; rfl
    subst hl
    have hc : CutCalls.CallsOf (cutCtxOf envR progR none 0 (D 0)) .LinuxX86_64 ((wholeR D W).W 0) := A.calls 0 h0
    obtain ⟨nt, cret, C⟩ := CutCallProp.callProp_of_cut accepted_r10
    obtain ⟨_, mf', labels, _, _, -, hmf', hlab, -⟩ := C.checked 0 h0
    have hmf_eq : mf' = mach0 := Option.some.inj (hmf'.symm.trans rfl)
    subst hmf_eq
    have htab := BeamcProofs.RouteB.Checker.LabelTables.labelTable_table hlab (by
      show (UScalar.cast .Usize (7#u32 : U32)).val ≤ 4294967295
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; decide)
    have hlast2 : BeamcProofs.RouteB.Checker.LabelTables.LastAt mach0.ops.val mach0.ops.val.length 2 27#usize := by
      refine .inl ⟨by show 27 < 31; omega, ⟨2#u32, rfl, rfl⟩, ?_⟩
      intro j l' ha hj hlb
      have ha' : 28 ≤ j := by have : (27#usize : Usize).val = 27 := rfl; omega
      have hj' : j < 31 := hj
      interval_cases j <;> simp [mach0] at hlb
    have h2lt : 2 < labels.val.length := by
      rw [htab.1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; decide
    have hlab2 : labels.val[2]? = some 27#usize := by
      rw [List.getElem?_eq_getElem h2lt]
      exact congrArg some ((htab.2 2 _ (List.getElem?_eq_getElem h2lt)).unique hlast2)
    have hpos : ((wholeR D W).W 0).p0.label_pos.val[2]? = some 27#usize :=
      BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan hlab (hmf0 ▸ hc.scan) 2#u32 27#usize hlab2
    have hfr : ((wholeR D W).W 0).p0.frame = some 8#u32 := by
      have he : BeamcProofs.RouteB.Checker.FrameScan.Enters mach0.ops.val := ⟨5, 8#u32, rfl⟩
      obtain ⟨fr, hfr, j, hj⟩ := BeamcProofs.RouteB.Checker.FrameScan.frameScan (hmf0 ▸ hc.frame) he
      have hjlt : j < 31 := (List.getElem?_eq_some_iff.mp hj).1
      have hfr8 : fr = 8#u32 := by
        interval_cases j <;> simp [mach0] at hj
        exact hj.symm
      exact hfr.trans (congrArg some hfr8)
    obtain ⟨ri, hri, hregs⟩ := hc.ri
    have hri' : ri = beamc_core.mach.X86_REGS := by
      have hx : BeamcCore.Mach.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
      exact Result.ok_injective (hri.symm.trans hx)
    subst hri'
    have hcret : ((wholeR D W).W 0).p0.ri.cret = 0#u8 := by
      unfold BeamcCore.CertCheck.mach_verify.segprod.regs_of at hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      have e := Result.ok_injective hregs
      rw [← e]; unfold beamc_core.mach.X86_REGS; rfl
    have succ27 : (27#usize : Usize) + 1#usize = ok 28#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := mach0) (i := 27#usize) rfl
      have hv := UScalar.add_equiv (27#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 28#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    have succ28 : (28#usize : Usize) + 1#usize = ok 29#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := mach0) (i := 28#usize) rfl
      have hv := UScalar.add_equiv (28#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 29#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    have succ29 : (29#usize : Usize) + 1#usize = ok 30#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := mach0) (i := 29#usize) rfl
      have hv := UScalar.add_equiv (29#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 30#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    obtain ⟨i31, succ30⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := mach0) (i := 30#usize) rfl
    have hnv : abi.TERM_THE_NON_VALUE = 19#u64 := by unfold abi.TERM_THE_NON_VALUE; rfl
    have hacc : BeamcProofs.RouteB.Checker.PropAtBlock.Acc ((wholeR D W).W 0).p0 mach0 0#u8 28#usize false :=
      BeamcProofs.RouteB.Checker.PropAtBlock.acc_mov succ28 (by rw [hcret, hnv]; rfl) (by
        rw [hfr]; exact BeamcProofs.RouteB.Checker.PropAtBlock.acc_exit succ29 hfr rfl
          (BeamcProofs.RouteB.Checker.PropAtBlock.acc_ret succ30 rfl))
    have hc2 : (UScalar.cast .Usize (2#u32 : U32) : Usize).val = 2 :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hlt2 : (UScalar.cast .Usize (2#u32 : U32) : Usize) < alloc.vec.Vec.len ((wholeR D W).W 0).p0.label_pos := by
      have h1 := (List.getElem?_eq_some_iff.mp hpos).1
      show (UScalar.cast .Usize (2#u32 : U32) : Usize).val < _
      rw [hc2]; simpa using h1
    have hget2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ((wholeR D W).W 0).p0.label_pos
        (UScalar.cast .Usize (2#u32 : U32)) = ok 27#usize := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
        hc2, hpos]
    have hne27 : (27#usize : Usize) ≠ mach_verify.segprod.NOPOS := by
      rintro he
      have h1 := mach0.ops.property
      have h2 : mach_verify.segprod.NOPOS.val = Usize.max := by
        unfold mach_verify.segprod.NOPOS core.num.Usize.MAX; simp
      have h3 : (27#usize : Usize).val = mach_verify.segprod.NOPOS.val := congrArg UScalar.val he
      have h4 : (27#usize : Usize).val < mach0.ops.val.length := by show 27 < 31; omega
      omega
    have hpb : mach_verify.segprod.prop_block ((wholeR D W).W 0).p0 mach0 2#u32 = ok true := by
      unfold mach_verify.segprod.prop_block
      simp only [lift, bind_ok]
      rw [if_pos hlt2, hget2]
      simp only [bind_ok]
      rw [if_neg hne27, succ27]
      unfold mach_verify.segprod.prop_from
      have hl : mach_verify.segprod.prop_from_loop ((wholeR D W).W 0).p0.ri.pool ((wholeR D W).W 0).p0.ri.falloc
          ((wholeR D W).W 0).p0.ri.args ((wholeR D W).W 0).p0.ri.rets ((wholeR D W).W 0).p0.ri.s0
          ((wholeR D W).W 0).p0.ri.s1 ((wholeR D W).W 0).p0.ri.sp ((wholeR D W).W 0).p0.ri.ctx
          ((wholeR D W).W 0).p0.ri.reds ((wholeR D W).W 0).p0.ri.heap ((wholeR D W).W 0).p0.ri.cret
          ((wholeR D W).W 0).p0.ri.fs0 ((wholeR D W).W 0).p0.ri.fs1 ((wholeR D W).W 0).p0.label_pos
          ((wholeR D W).W 0).p0.cut_of ((wholeR D W).W 0).p0.frame ((wholeR D W).W 0).p0.steps
          ((wholeR D W).W 0).p0.ends ((wholeR D W).W 0).p0.resolved ((wholeR D W).W 0).p0.resolver_pos
          ((wholeR D W).W 0).p0.last_callind ((wholeR D W).W 0).p0.exc_branches mach0 ((wholeR D W).W 0).p0.ri.cret
          0#u8 28#usize false = ok 3#u8 := hacc
      simp only [bind_ok, hl, decide_true]
    exact hnp hpb
  exact ⟨wholeR D W, exportR, rfl, funcs_len, rfl, stats, owes_of_data accepted_r10 A, raise_call A,
    call_checked rfl rfl stats.callers hnlc0⟩

end BeamcProofs.Top.R10.Stats
