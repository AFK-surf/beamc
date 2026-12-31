import BeamcProofs.CertCheck.IdProgram
import BeamcProofs.RouteB.Checker.RunWitness
import BeamcProofs.Top.CutFollowBoot
import BeamcProofs.Top.CutFollowedProg
import BeamcProofs.Top.KeysOf

/-!
# The premises of a followed run hold together (MACRO-FACTS, R10; V2)

`CutFollowedProg.owes_of` takes an accepted `check_program_cut`, the linked program, the runtime's laws and
`ProgStat`, and gives `RunsOwe` of every run from a `FollowRun.Boot` state. This file meets all of it at once, on the
program of `CertCheck/IdProgram.lean`: `f(a) = a` on x86-64, `mov rax, rdi; ret`, accepted by the extracted checker
itself (`programCut_ok`).

* `progStat`: `ProgStat` at every prophecy, from `CutProg.progStat_of`;
* `boot`: a boot state of `f(5)`, with a message waiting in the world (`Runtime.arrivalWitness`, which is not
  `OneProcess`);
* `runs`: the run from there takes both steps and returns `5`;
* `macroFacts_premises`: `ProgStat`, `Boot` and `RunsOwe` (so `StepsOwe` of every run so far) for one program and one
  state, and with them `MacroFacts` of every run from it (`StubRun.macroFacts_run`).

Not covered: the program has no frame, no call, no safepoint, no literal, no export and no atom, so what is asked of
those (`BifLink`'s calls, `FnOwes.lits` and `takes`, the exports of `progStat_of`, the atom names `bifKeys_of`,
`keys_of` and `AtomNames` read) holds vacuously here. A run that raises is `CUT-WITNESS`'s.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.MacroFactsWitness

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.IdProgram (fn low machProg certs programCut_ok)
open BeamcProofs.CertCheck.Witness (vec)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink ExtCtx)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.RouteB.Checker.FollowStub (RunsOwe)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink)
open BeamcProofs.RouteB.Checker.RunWitness (SP TOP LO CTX YOUNG HLIM LIM XE mem0 read_lim read_hlim read_xe read_ra
  ctx_toNat ctxOff_le)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst BeamcProofs.Top.CutFollowedProg

/-! ## The source program and the linked one -/

/-- The lowered program `check_program_cut` reads. -/
def src : ssa.SsaProgram where
  atom_table := vec []
  functions := vec [fn]
  exports := vec []
  literals := vec []
  on_load := vec []
  records := vec []

/-- `f` lowered at base 0: it returns its parameter. -/
def lowered : FullSsa.Program where
  blocks := fun m => (List.lookup m [(0, #[FullSsa.Block.control (.retMany [.param 1])])]).getD #[]
  exports := fun _ _ _ => .undefined
  atomTable := src.atom_table.val
  funs := (programLink src none).funs

set_option maxRecDepth 8192 in
theorem lowered_ok : programExt src (fun _ _ _ => .undefined) none = some lowered := by
  with_unfolding_all rfl

/-- `InstX86`'s program at this machine code, with addresses chosen by hand. -/
def prog : MachEv.Prog where
  funcs := machProg.functions.val.map (·.ops.val)
  consts := fun _ => { logicFlags := true, shiftFlags := true }
  savedCsrMask := fun g => ((machProg.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize := fun g => ((machProg.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun _ => none
  xret := 1
  retAddr := fun f k => BitVec.ofNat 64 (4096 * (f + 1) + k)
  entryRet := 0
  literals := ConstArea.empty
  stackRoots := machStackRoots Arch.x86.csrs machProg
  modAtom := fun g => ((machProg.functions.val[g]?).map (·.mod_atom.val)).getD 0
  bifOfKey := directBifKeyOf low.atom_table.val
  atomName := fun n => low.atom_table.val.getD n ""
  atomCount := low.atom_table.val.length
  bifFirst := fun _ _ _ => False
  nparams := fun g => ((machProg.functions.val[g]?).map (·.nparams.val)).getD 0

noncomputable def env : CutEnv Bool where
  runtime := Runtime.arrivalWitness
  code := lowered
  names := ExtCtx.ofProgram src
  arch := Arch.x86
  prog := prog
  tbl := abiTable Arch.x86 reservedThunk unpackMfa fun _ _ _ => none
  litAddr := fun _ => none

theorem accepted : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs =
    ok (1#usize, BeamcCore.CertCheck.opt_verify.VALID) := by
  rw [programCut_ok]
  unfold BeamcCore.CertCheck.opt_verify.VALID
  rfl

theorem linked : LinkedX86 env machProg where
  arch := rfl
  funcs := rfl
  frame := fun _ => rfl
  mask := fun _ => rfl
  nparams := fun _ => rfl
  roots := fun _ _ => rfl
  xret := rfl
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

theorem machFns : machProg.functions.val = [BeamcProofs.CertCheck.IdProgram.mf] := alloc.vec.Vec.from_val _ _
theorem lowFns : low.functions.val = [{ ssa := fn, safepoints := vec [] }] := alloc.vec.Vec.from_val _ _
theorem srcFns : src.functions.val = [fn] := alloc.vec.Vec.from_val _ _
theorem noAtoms : low.atom_table.val = [] := alloc.vec.Vec.from_val _ _

theorem pos : 0 < machProg.functions.val.length := by
  rw [machFns]
  exact Nat.zero_lt_one

theorem hp : src.functions.val = low.functions.val.map (·.ssa) := by
  rw [srcFns, lowFns]
  rfl

theorem src_row {g : Nat} {f : ssa.SsaFunction} (h : src.functions.val[g]? = some f) : g = 0 ∧ f = fn := by
  rw [srcFns] at h
  rcases g with _ | g
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp at h

theorem ids : Opt.FullPassSound.Gvn.FunctionIds src := by
  intro g f h
  obtain ⟨rfl, rfl⟩ := src_row h
  rfl

theorem wf (g : Nat) (f : ssa.SsaFunction) (h : src.functions.val[g]? = some f) :
    BeamcProofs.SsaSym.WfTyped (sigsOf src) f := by
  obtain ⟨-, rfl⟩ := src_row h
  refine ⟨⟨_, rfl, ?_⟩, fun b blk hb => ?_⟩
  · show List.Forall₂ (BeamcProofs.SsaSym.TyIs fn) [(0#u32 : U32)] [.Term]
    exact .cons rfl .nil
  · rcases b with _ | b
    · obtain rfl := Option.some.inj hb
      refine ⟨fun ins hi => ?_, ?_⟩
      · exact absurd (show ins ∈ ([] : List ssa.SsaInstr) from hi) List.not_mem_nil
      · show List.Forall₂ (BeamcProofs.SsaSym.TyIs fn) [(0#u32 : U32)] [.Term]
        exact .cons rfl .nil
    · exact absurd (show (none : Option ssa.SsaBlock) = some blk from hb) (by simp)

open scoped BeamcProofs.CertCheck.Eval in
set_option maxRecDepth 131072 in
set_option maxHeartbeats 3000000 in
set_option cbv.maxSteps 20000000 in
/-- The optimizer's verifier accepts `f`. -/
theorem verified : ssa.verify.verify_code fn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | done | with_unfolding_all rfl

/-! ## The operations -/

theorem prog_funcs : prog.funcs = [BeamcProofs.CertCheck.IdProgram.ops] := by
  show machProg.functions.val.map (·.ops.val) = _
  rw [machFns]
  exact congrArg (fun x => [x]) (alloc.vec.Vec.from_val _ _)

theorem ops_cases {g k : Nat} {op : beamc_core.mach.MachOp} (h : prog.opAt g k = some op) :
    op = .MovRR 0#u8 7#u8 ∨ op = .Ret := by
  unfold Prog.opAt at h
  rw [prog_funcs] at h
  rcases g with _ | g
  · rcases k with _ | _ | k <;> simp [BeamcProofs.CertCheck.IdProgram.ops] at h <;> simp [← h]
  · simp at h

theorem atomName (n : Nat) : prog.atomName n = "" := by
  show low.atom_table.val.getD n "" = ""
  rw [noAtoms]
  simp

/-- The program has no atom, so its names are the machine's. -/
theorem names (i : Nat) (n : String) (h : low.atom_table.val[i]? = some n) : prog.atomName i = n := by
  rw [noAtoms] at h
  simp at h

theorem not_f0Builtin {m f a : Nat} : ¬ F0Builtin (prog.atomName m) (prog.atomName f) a := by
  rw [atomName, atomName]
  intro h
  have hnone : "" ∉ f0Builtins.map Prod.fst := by decide
  exact hnone (List.mem_map_of_mem (f := Prod.fst) (show ("", "", a) ∈ f0Builtins from h))

/-! ## `ProgStat` and `RunsOwe` -/

section Owes
variable {sigs : Slice (U32 × U32)} {D : Nat → CutFnData} {W : Nat → SegCalls}

/-- The whole program of the accepted data. -/
noncomputable abbrev P (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg Bool :=
  wprog env src none machProg.functions.val.length D W (runData prog)

theorem fn_of (A : ProgData low machProg certs sigs env src none D W) {g : Nat}
    (hg : g < machProg.functions.val.length) : (D g).lf.ssa = fn :=
  (src_row (row_of A hp hg)).2

/-- No op takes a literal's address. -/
theorem noLit : ∀ f ∈ machProg.functions.val, ∀ op ∈ f.ops.val, LitLeaves.litLea op = false := by decide +kernel

theorem owes (A : ProgData low machProg certs sigs env src none D W) (g : Nat)
    (hg : g < machProg.functions.val.length) : FnOwes env src none g (D g) := by
  have ver : BeamcProofs.Opt.Preserve.VerifiedFacts (D g).lf.ssa := by
    rw [fn_of A hg]
    exact .of_verify verified
  have raw : BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa := by
    rw [fn_of A hg]
    exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  exact
    { ver := ver
      raw := raw
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = [.Term]
        rw [fn_of A hg]
        rfl
      link :=
        { modm := by
            show ((machProg.functions.val[g]?).map (·.mod_atom.val)).getD 0 = (D g).lf.ssa.mod_atom.val
            rw [(A.acc g hg).mf, ← modAtom_of_accepts (A.acc g hg)]
            rfl
          lit := fun _ _ h => by cases h }
      lits :=
        { index := fun _ h => by cases h
          repr := fun _ _ _ h => by cases h
          ptr := fun _ _ h => by cases h
          value := fun _ h => by cases h
          litTuples := ⟨List.nodup_nil, fun litId _ _ v hv => by
            change (#[] : Array (Option _))[litId.val]?.join = some v at hv
            simp at hv⟩ }
      takes := fun n ht => absurd ht (LitLeaves.not_takesLit_of noLit (A.acc g hg).mf n)
      stat := fun Es typed lits src' => CutStatics.statics_of lowered_ok rfl ids (row_of A hp hg) ver
        (CutStatics.rows_of_accepts (A.acc g hg)) raw typed lits src' }

/-- **`ProgStat`** at every prophecy. -/
theorem progStat (A : ProgData low machProg certs sigs env src none D W) (cm ma pw) :
    ProgStat (withProph (P D W) cm ma pw) abiReal calleeRow (sigsOf src) :=
  progStat_of (rd := ⟨CutCallers.ulensOf prog, cm, ma, pw⟩) accepted linked A hp ids wf (owes A)
    (fun _ _ _ id _ _ h _ => absurd (show (none : Option ssa.FuncId) = some id from h) (by simp)) calleeRow_ok

theorem bifLink (pid : EntityId) (apart : env.runtime.F0FetchApart pid low.atom_table.val) :
    BifLink (P D W) low.atom_table.val pid where
  atoms := fun _ => rfl
  rtNames := rfl
  exports := fun _ _ _ h => absurd h not_f0Builtin
  notApply := fun _ _ _ h => absurd h not_f0Builtin
  apart := apart
  code := fun _ _ _ _ h _ _ => by rcases ops_cases h with e | e <;> cases e
  res := fun _ _ _ _ h _ => by rcases ops_cases h with e | e <;> cases e
  xret0 := by
    show (1 : BitVec 64) ≠ 0
    decide

/-- **`RunsOwe`** of every run from a boot state. -/
theorem runsOwe (A : ProgData low machProg certs sigs env src none D W) (s0 : MachEv.State Bool)
    (σ0 : FullMachine.State Bool) (b : Boot (P D W) abiReal (certCut low src) s0 σ0) :
    RunsOwe (P D W) abiReal calleeRow σ0 s0 :=
  owes_of (rd := runData prog) (names := low.atom_table.val) accepted linked A (CutCallers.ulensOf_ok prog)
    (progStat A)
    ⟨Nat.le_refl _, fun i n h => by
      have h' : low.atom_table.val[i]? = some n := h
      rw [noAtoms] at h'
      simp at h'⟩
    (bifKeys_of linked A rfl names)
    (KeysOf.keys_of (exportOf := fun _ _ _ => none) A rfl names (fun _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h))
    bifLink
    (RtOutMakeFun.makeFunOk_of_none (progStat A (runData prog).cm (runData prog).ma (runData prog).pw)
      fun _ _ _ h => by rcases ops_cases h with e | e <;> cases e)
    (RtOutApplyMfa.applyOk_of_none
      (fun _ _ _ =>
        And.intro
          (fun h => by rcases ops_cases h with e | e <;> cases e)
          (fun h => by rcases ops_cases h with e | e <;> cases e))
      (fun g pc ⟨hg, ci, j, cl, f, n, _, _, _, _, _, _, hpos, hop, _, _, _⟩ => by
        have hopAt : (P D W).prog.opAt g pc = some (.CallFunc f n) := by
          have hmf : ((P D W).W g).mf.ops.val[pc]? = some (.CallFunc f n) := by
            simpa [hpos, hop] using cl.atOp
          have hf : (P D W).prog.funcs[g]? = some ((P D W).W g).mf.ops.val := by
            show (machProg.functions.val.map (·.ops.val))[g]? = some _
            rw [List.getElem?_map, (A.acc g hg).mf]
            exact congrArg (fun m => some m.ops.val) (A.mf g hg).symm
          simp [MachEv.Prog.opAt, hf, hmf]
        rcases ops_cases hopAt with e | e <;> cases e)
      (fun _ _ _ _ h => by rcases ops_cases h with e | e <;> cases e))
    (CutPrim.primOk_of_none (progStat A (runData prog).cm (runData prog).ma (runData prog).pw)
      fun _ _ _ h => by rcases ops_cases h with e | e <;> cases e)
    (fun _ _ _ _ h => by rcases ops_cases h with e | e <;> cases e)
    (fun g hg => (owes A g hg).raw)
    s0 σ0 b Runtime.arrivalWitness_fetchApart

end Owes

/-! ## The boot state of `f(5)` -/

/-- `rdi` holds `5` (`95 = 5 · 16 + 15`). -/
def regs0 : Nat → BitVec 64 := fun r =>
  if r = 4 then SP else if r = 15 then CTX else if r = 13 then YOUNG else if r = 7 then 95 else 0

/-- A message waits in the world (`true`). -/
def s0 : MachEv.State Bool where
  m := { pc := 0, regs := regs0, flags := none, mem := mem0, env := prog.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := false
  proc :=
    { ctxAddr := CTX, youngLo := YOUNG, off := fun _ => none, bins := fun _ => none, excTrace := []
      mbox := {}, pid := ⟨0, 0, 0, 0⟩, dict := [], peers := [], pendingExit := none, liveX := 0
      world := true }

def process : Process Bool where
  pid := ⟨0, 0, 0, 0⟩
  reds := 4000
  heap := #[]
  mailbox := {}
  world := true

def σ0 : FullMachine.State Bool := State.initial ⟨0, 0⟩ process [.int 5]

theorem init : MachEv.Init Arch.x86 abiReal prog 0 s0 := by
  have hl : ctxWord abiReal s0 .heapLimit = HLIM := read_hlim
  have hx : ctxWord abiReal s0 .xExtra = XE := read_xe
  have hs : ctxWord abiReal s0 .stackLimit = LIM := read_lim
  have ctx : ∀ f, CtxReal abiReal f →
      (s0.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ 0x100000 + 0xE8 := by
    intro f hf
    have hb := ctxOff_le f hf
    show (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ _
    rw [ctx_toNat _ (by omega)]; omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, read_ra, rfl, rfl, rfl, by show _ ≤ LO.toNat; decide,
    by show LO.toNat ≤ SP.toNat; decide, by show SP.toNat + 8 ≤ TOP.toNat; decide,
    by show (SP.toNat + 8) % 16 = 0; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; show LO.toNat + abiReal.stackGuard + 16 ≤ LIM.toNat; decide
  · rw [hs]; show LIM.toNat ≤ SP.toNat; decide
  · refine ⟨?_, .inr ?_, fun f hf => ?_, by show YOUNG.toNat ≤ YOUNG.toNat; exact le_rfl,
      ⟨by rw [hl]; decide, fun _ _ _ => rfl⟩⟩
    · rw [hl]; show YOUNG.toNat ≤ HLIM.toNat; decide
    · rw [hl]; show HLIM.toNat ≤ LO.toNat; decide
    · have h := ctx f hf
      refine ⟨by omega, .inl ?_, .inl ?_⟩
      · show _ ≤ YOUNG.toNat
        have : YOUNG.toNat = 0x200000 := rfl
        omega
      · show _ ≤ LO.toNat
        have : LO.toNat = 0x80001000 := rfl
        omega
  · intro a x h; simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro a h; simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro rc bs h; cases h
  · intro rc bs h; cases h
  · refine ⟨?_, .inr ?_, fun f hf => .inl ?_, fun a x h => ?_, fun rc bs h => ?_⟩
    · rw [hx]; show XE.toNat + 8 * xExtraCap abiReal = LO.toNat; decide
    · rw [hl, hx]; show HLIM.toNat ≤ XE.toNat; decide
    · have h := ctx f hf
      rw [hx]
      have : XE.toNat = 0x80000880 := rfl
      omega
    · simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
    · cases h

/-- The word `95` is the integer `5` in every heap. -/
theorem repr5 (h : HeapView) : FullRepr h 95 (.int 5) := by
  refine FullRepr.of_legacy ⟨.int 5, ?_, rfl⟩
  have e : wordU (95 : BitVec 64) = encodeSmall 5 := by decide
  rw [e]
  exact .small ⟨by decide, by decide⟩

theorem bootOk : Sim.F0.BootOk Arch.x86 abiReal prog Runtime.arrivalWitness s0 (cutFuncCert src fn) process
    [.int 5] where
  count := rfl
  argsRepr := by
    intro j id v hj hv
    rcases j with _ | j
    · obtain rfl : (0#u32 : U32) = id := Option.some.inj hj
      obtain rfl : FullVal.int 5 = v := Option.some.inj hv
      exact ⟨.Term, rfl, repr5 _⟩
    · simp at hv
  typed := by
    intro id x h
    by_cases e : id = (0#u32 : U32)
    · subst e
      obtain rfl : FullVal.int 5 = x := Option.some.inj h
      exact ⟨.Term, rfl, trivial⟩
    · have h' : ([FullVal.int 5] : List FullVal)[BeamcProofs.Opt.Extracted.CoreToFullSsa.slot [(0#u32 : U32)] id]? =
          some x := h
      have n : [(0#u32 : U32)].idxOf? id = none := by
        rw [List.idxOf?_eq_none_iff]
        simpa using e
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.slot at h'
      rw [n] at h'
      simp at h'
  ahead := ⟨[], .done _, .nil⟩

/-- `f` is its module's first function. -/
theorem base0 : baseOf src fn = 0 := by
  have h := (baseOf_spec ids (show src.functions.val[0]? = some fn from rfl)).1
  have h0 : (programLink src none).callee fn.id = some (fn, 0) := by with_unfolding_all rfl
  exact (congrArg Prod.snd (Option.some.inj (h0.symm.trans h))).symm

theorem step0 : ∃ tr f, FullSsa.step Runtime.arrivalWitness lowered σ0 = .done tr f := ⟨_, _, rfl⟩

/-- **The source run of `f(5)` is safe.** -/
theorem safe : SafeFrom (FullSsa.step Runtime.arrivalWitness lowered) σ0 := by
  obtain ⟨tr, f, h⟩ := step0
  have r : resumeStep (FullSsa.step Runtime.arrivalWitness lowered) σ0 = .done tr f := by
    simp [resumeStep, h]
  intro n trace s seg
  cases seg with
  | nil => rw [h]; exact fun e => by cases e
  | cons first rest => rw [r] at first; cases first

/-- **The boot state** of `f(5)`. -/
theorem boot (D : Nat → CutFnData) (W : Nat → SegCalls) : Boot (P D W) abiReal (certCut low src) s0 σ0 where
  boot := by
    refine ⟨0, cutFuncCert src fn, process, [.int 5], init, rfl, bootOk, ?_, safe⟩
    show σ0 = State.initial ⟨fn.mod_atom.val, baseOf src fn⟩ process [.int 5]
    rw [base0]
    rfl
  ahead := .start rfl rfl ⟨.nil, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  al8 := by
    show YOUNG.toNat % 8 = 0
    decide

/-- The run of `f(5)` is not empty: two steps, to the return of `5`. -/
theorem runs : ∃ s1 s2 : MachEv.State Bool,
    MachEvStep Arch.x86 abiReal prog env.tbl Runtime.arrivalWitness s0 [] s1 ∧
      MachEvStep Arch.x86 abiReal prog env.tbl Runtime.arrivalWitness s1 [] s2 ∧ s2.outcome = .returned 95 := by
  have code : prog.funcs[0]? = some BeamcProofs.CertCheck.IdProgram.ops := by rw [prog_funcs]; rfl
  refine ⟨_, _, .localOp rfl code (.movRR (d := 0#u8) (s := 7#u8) rfl (by unfold IsGpr; decide)
    (by unfold IsGpr; decide)) rfl, .retTop rfl ?_ rfl read_ra, rfl⟩
  show (prog.funcs[0]? >>= fun ops => ops[1]?) = _
  rw [code]
  rfl

/-- **MACRO-FACTS' premises hold together**: one accepted program with `ProgStat`, a boot state of it, and `RunsOwe`
of every run from there; so `StubRun.macroFacts_run` gives `MacroFacts` of each. -/
theorem macroFacts_premises : ∃ (sigs : Slice (U32 × U32)) (D : Nat → CutFnData) (W : Nat → SegCalls),
    ProgData low machProg certs sigs env src none D W ∧
      ∃ (S : ∀ cm ma pw, ProgStat (withProph (P D W) cm ma pw) abiReal calleeRow (sigsOf src))
        (X : CutWholeBoot.BootX (P D W) abiReal (certCut low src))
        (N : ∀ g fc, (certCut low src).funcs g = some fc → g < (P D W).nfun)
        (b : Boot (P D W) abiReal (certCut low src) s0 σ0) (O : RunsOwe (P D W) abiReal calleeRow σ0 s0),
        ∀ τ, MacroFacts.MacroFacts (FollowStub.follow_all (BeamcProofs.SsaSym.W.Reads.ofState s0.m) S
          (CutCallers.ulensOf_pos prog) (CutCallers.ulensOf_ne prog) X N b O τ) := by
  obtain ⟨sigs, D, W, -, A⟩ := exists_data accepted linked src none pos
    (fun _ _ _ _ h => by rcases ops_cases h with e | e <;> cases e)
  have X : CutWholeBoot.BootX (P D W) abiReal (certCut low src) :=
    CutWholeBootOf.bootX_cutCtxOf (P D W) _ src none (fun _ _ => rfl) A.acc linked.arch rfl rfl rfl rfl
      (fun g hg => (owes A g hg).ver) (fun g hg => (owes A g hg).fits)
      (fun g hg => (owes A g hg).raw)
  have N : ∀ g fc, (certCut low src).funcs g = some fc → g < (P D W).nfun := fun g fc h => by
    have lt := CutWholeBootOf.certCut_lt h
    rw [lowFns] at lt
    show g < machProg.functions.val.length
    rw [machFns]
    exact lt
  exact ⟨sigs, D, W, A, progStat A, X, N, boot D W, runsOwe A s0 σ0 (boot D W),
    fun τ => StubRun.macroFacts_run _ _ _ _ _ _ _ _ τ⟩

end BeamcProofs.Top.MacroFactsWitness
