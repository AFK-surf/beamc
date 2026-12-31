import BeamcProofs.CertCheck.RaiseAccepted
import BeamcProofs.RouteB.Checker.RaiseRun
import BeamcProofs.RouteB.Checker.RaiseSrc
import BeamcProofs.RouteB.Checker.PropAtBlock
import BeamcProofs.RouteB.Checker.FrameScan
import BeamcProofs.Top.CutFollowBoot
import BeamcProofs.Top.CutFollowedProg
import BeamcProofs.Top.KeysOf
import BeamcProofs.Top.F0.BootEntry

/-!
# A followed run that raises (`CUT-WITNESS`: `STEP-RAISED`, `WHOLE-STEP`; R10; P1)

The program is `g(a) -> a. f(X) -> g(X), ok.`, compiled to x86-64 without its `module_info` functions
(`CertCheck/RaiseProgram.lean`) and accepted by the extracted `check_program_cut` (`CertCheck/RaiseAccepted.lean`, by
`cbv`). On `f(error)` the machine (`RouteB/Checker/RaiseRun.lean`) takes 36 steps, `CallRt Raise` from state 24, and
the source (`RouteB/Checker/RaiseSrc.lean`) 10, a `Line` with no machine step before the raise. Here the program is
linked, the premises of a followed run are proved of it, and the run is followed (`raise_followed`). Outside the
headline's import closure.

Not covered:
* the program has no literal and calls no builtin, directly or through the resolver, so what is asked of those
  (`FnOwes.lits` and `takes`, `BifLink`'s `code` and `res`) holds vacuously here;
* the code has the yields and the growth of the stack, but this run reaches neither;
* `Runtime.arrivalWitness` names no atom, so that the runtime's atoms are the program's is not shown of a runtime
  that names some;
* x86-64 only.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.RaiseWitness

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RaiseProgram (gSsa fSsa gLow fLow gMach fMach gOps fOps low machProg certs atomTable)
open BeamcProofs.CertCheck.Witness (vec)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink programLink_exportId ExtCtx literalTable)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.RouteB.Checker.FollowStub (RunsOwe)
open BeamcProofs.RouteB.Checker.RaiseRun (prog tbl exc SP TOP LO CTX YOUNG regs0)
open BeamcProofs.RouteB.Checker.RaiseSrc (ssaProg external code code_eq arg)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (sigsOf TyIs)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst BeamcProofs.Top.CutFollowedProg

/-! ## The linked program -/

noncomputable def rtWitness : Runtime Bool :=
  { Runtime.arrivalWitness with atomNames := atomTable.val }

noncomputable def env : CutEnv Bool where
  runtime := rtWitness
  code := code
  names := ExtCtx.ofProgram ssaProg
  arch := Arch.x86
  prog := prog
  tbl := tbl
  litAddr := fun _ => none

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

theorem machFns : machProg.functions.val = [gMach, fMach] := alloc.vec.Vec.from_val _ _
theorem lowFns : low.functions.val = [gLow, fLow] := alloc.vec.Vec.from_val _ _
theorem srcFns : ssaProg.functions.val = [gSsa, fSsa] := alloc.vec.Vec.from_val _ _

theorem pos : 0 < machProg.functions.val.length := by
  rw [machFns]
  exact Nat.succ_pos _

theorem hp : ssaProg.functions.val = low.functions.val.map (·.ssa) := by
  rw [srcFns, lowFns]
  rfl

theorem src_row {g : Nat} {f : ssa.SsaFunction} (h : ssaProg.functions.val[g]? = some f) :
    (g = 0 ∧ f = gSsa) ∨ (g = 1 ∧ f = fSsa) := by
  rw [srcFns] at h
  rcases g with _ | _ | g
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  · simp at h

theorem ids : Opt.FullPassSound.Gvn.FunctionIds ssaProg := by
  intro g f h
  rcases src_row h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-! ## The types -/

theorem gTy : gSsa.val_types.val = [.Term, .Term, .Term, .Term, .Bool] := alloc.vec.Vec.from_val _ _
theorem fTy : fSsa.val_types.val = [.Term, .Term, .Term, .Term, .Term] := alloc.vec.Vec.from_val _ _

theorem wf_g : BeamcProofs.SsaSym.WfTyped (sigsOf ssaProg) gSsa := by
  have t0 : TyIs gSsa 0#u32 .Term := rfl
  have t1 : TyIs gSsa 1#u32 .Term := rfl
  have t2 : TyIs gSsa 2#u32 .Term := rfl
  have t3 : TyIs gSsa 3#u32 .Term := rfl
  have t4 : TyIs gSsa 4#u32 .Bool := rfl
  refine ⟨⟨_, rfl, .cons t0 .nil⟩, fun b blk hb => ?_⟩
  rcases b with _ | _ | _ | _ | b
  · obtain rfl := Option.some.inj hb
    refine ⟨fun ins hi => ?_, ⟨_, rfl, .cons ⟨_, t0, t1⟩ .nil⟩⟩
    obtain rfl := List.mem_singleton.mp (show ins ∈ [_] from hi)
    trivial
  · obtain rfl := Option.some.inj hb
    refine ⟨fun ins hi => ?_, t2⟩
    rcases List.mem_cons.mp (show ins ∈ [_, _] from hi) with rfl | hi
    · trivial
    · obtain rfl := List.mem_singleton.mp hi
      exact t2
  · obtain rfl := Option.some.inj hb
    refine ⟨fun ins hi => ?_, .inl t4, ⟨_, rfl, .nil⟩, ⟨_, rfl, .nil⟩⟩
    rcases List.mem_cons.mp (show ins ∈ [_, _] from hi) with rfl | hi
    · exact t3
    · obtain rfl := List.mem_singleton.mp hi
      exact ⟨trivial, .inr ⟨_, rfl, .inl t4⟩⟩
  · obtain rfl := Option.some.inj hb
    exact ⟨fun ins hi => absurd (show ins ∈ ([] : List ssa.SsaInstr) from hi) List.not_mem_nil, .cons t1 .nil⟩
  · exact absurd (show (none : Option ssa.SsaBlock) = some blk from hb) (by simp)

theorem wf_f : BeamcProofs.SsaSym.WfTyped (sigsOf ssaProg) fSsa := by
  have t0 : TyIs fSsa 0#u32 .Term := rfl
  have t1 : TyIs fSsa 1#u32 .Term := rfl
  have t3 : TyIs fSsa 3#u32 .Term := rfl
  have t4 : TyIs fSsa 4#u32 .Term := rfl
  refine ⟨⟨_, rfl, .cons t0 .nil⟩, fun b blk hb => ?_⟩
  rcases b with _ | _ | b
  · obtain rfl := Option.some.inj hb
    refine ⟨fun ins hi => ?_, ⟨_, rfl, .cons ⟨_, t0, t1⟩ .nil⟩⟩
    obtain rfl := List.mem_singleton.mp (show ins ∈ [_] from hi)
    trivial
  · obtain rfl := Option.some.inj hb
    refine ⟨fun ins hi => ?_, .cons t4 .nil⟩
    rcases List.mem_cons.mp (show ins ∈ [_, _] from hi) with rfl | hi
    · exact ⟨⟨_, rfl, .cons t1 .nil⟩, _, rfl, .cons t3 .nil⟩
    · obtain rfl := List.mem_singleton.mp hi
      exact t4
  · exact absurd (show (none : Option ssa.SsaBlock) = some blk from hb) (by simp)

theorem wf (g : Nat) (f : ssa.SsaFunction) (h : ssaProg.functions.val[g]? = some f) :
    BeamcProofs.SsaSym.WfTyped (sigsOf ssaProg) f := by
  rcases src_row h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact wf_g
  · exact wf_f

section Verify
open scoped BeamcProofs.CertCheck.Eval
set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- The optimizer's verifier accepts `g`. -/
theorem verified_g : ssa.verify.verify_code gSsa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | done | with_unfolding_all rfl

/-- The optimizer's verifier accepts `f`. -/
theorem verified_f : ssa.verify.verify_code fSsa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | done | with_unfolding_all rfl

end Verify

/-! ## The operations -/

theorem prog_funcs : prog.funcs = [gOps, fOps] := by
  show machProg.functions.val.map (·.ops.val) = _
  rw [machFns]
  exact congrArg₂ (fun x y => [x, y]) (alloc.vec.Vec.from_val _ _) (alloc.vec.Vec.from_val _ _)

theorem op_mem {g k : Nat} {op : beamc_core.mach.MachOp} (h : prog.opAt g k = some op) : op ∈ gOps ++ fOps := by
  unfold Prog.opAt at h
  rw [prog_funcs] at h
  rcases g with _ | _ | g
  · exact List.mem_append_left _ (List.mem_of_getElem? (show gOps[k]? = some op from h))
  · exact List.mem_append_right _ (List.mem_of_getElem? (show fOps[k]? = some op from h))
  · simp at h

theorem calls {g k : Nat} {f n : U32} (h : prog.opAt g k = some (.CallFunc f n)) : f = 0#u32 := by
  have m := op_mem h
  simp [gOps, fOps] at m
  exact m.1

theorem rtCalls {g k : Nat} {s : beamc_core.mach.RtSym} {sp : U32} (h : prog.opAt g k = some (.CallRt s sp)) :
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send := by
  have m := op_mem h
  simp [gOps, fOps] at m
  rcases m with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

theorem noMakeFun (g k : Nat) (sp : U32) : prog.opAt g k ≠ some (.CallRt .MakeFun sp) := by
  intro h
  have m := op_mem h
  simp [gOps, fOps] at m

theorem noPrim (g k : Nat) (sp : U32) : prog.opAt g k ≠ some (.CallRt .Prim sp) := by
  intro h
  have m := op_mem h
  simp [gOps, fOps] at m

/-! ## The exports -/

theorem exported {m n a : Nat} {id : ssa.FuncId}
    (h : (programLink (funIndex := none) ssaProg).exportId m n a = some id) :
    m = 31 ∧ n = 34 ∧ a = 1 ∧ id = 1#u32 := by
  rw [programLink_exportId] at h
  obtain ⟨⟨m', n', a', id'⟩, mem, hit⟩ := List.exists_of_findSome?_eq_some h
  have e : ssaProg.exports.val = [((31#u32 : U32), (34#u32 : U32), (1#u32 : U32), (1#u32 : U32))] :=
    alloc.vec.Vec.from_val _ _
  rw [e] at mem
  obtain e' := List.mem_singleton.mp mem
  obtain ⟨rfl, rfl, rfl, rfl⟩ : m' = 31#u32 ∧ n' = 34#u32 ∧ a' = 1#u32 ∧ id' = 1#u32 := by
    simpa only [Prod.mk.injEq] using e'
  dsimp only at hit
  split at hit
  · rename_i c
    exact ⟨c.1.symm, c.2.1.symm, c.2.2.symm, (Option.some.inj hit).symm⟩
  · cases hit

/-- `atomTable` has no `"apply"`, so `rtWitness.isApply` is always `false`. -/
theorem notApply (m n a : Nat) : rtWitness.isApply m n a = false := by
  unfold Runtime.isApply
  have h : rtWitness.atomNames[n]? ≠ some "apply" := by
    intro heq
    have hmem : "apply" ∈ atomTable.val := List.mem_of_getElem? heq
    exact absurd hmem (by decide)
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inl (Or.inr h)

theorem exports_ok (m n a : Nat) (id : ssa.FuncId) (cf : ssa.SsaFunction) (pc : Nat)
    (hx : (programLink (funIndex := none) ssaProg).exportId m n a = some id)
    (hc : (programLink (funIndex := none) ssaProg).callee id = some (cf, pc)) :
    env.code.exports m n a = .function pc ∧ env.runtime.isApply m n a = false := by
  refine ⟨?_, notApply m n a⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := exported hx
  have hcf : cf = fSsa := (Option.some.inj ((show ssaProg.functions.val[1]? = some fSsa by rw [srcFns]; rfl).symm.trans
    (callee_row hc))).symm
  subst hcf
  exact BeamcProofs.Sim.F0.programExt_exports_callee code_eq hc hx

theorem builtin_exports (m f a : Nat) (h : F0Builtin (prog.atomName m) (prog.atomName f) a) :
    env.code.exports m f a = .builtin := by
  have none' : (programLink (funIndex := none) ssaProg).exportId m f a = none := by
    rcases hx : (programLink (funIndex := none) ssaProg).exportId m f a with _ | id
    · rfl
    · obtain ⟨rfl, rfl, rfl, -⟩ := exported hx
      exact absurd h (by decide +kernel)
  rw [show env.code.exports m f a = external m f a from
    BeamcProofs.Top.F0.BootEntry.programExt_exports_none code_eq none']
  exact ite_eq_left (show F0Builtin (atomTable.val.getD m "") (atomTable.val.getD f "") a from h)

/-! ## `ProgStat` and `RunsOwe` -/

/-- The extracted checker accepts the compiled program (`CertCheck/RaiseAccepted.lean`). -/
theorem accepted : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs =
    ok (2#usize, BeamcCore.CertCheck.opt_verify.VALID) := by
  rw [BeamcProofs.CertCheck.RaiseProgram.programCut_ok]
  unfold BeamcCore.CertCheck.opt_verify.VALID
  rfl

section Owes
variable {sigs : Slice (U32 × U32)} {D : Nat → CutFnData} {W : Nat → SegCalls}

/-- The whole program of the accepted data. -/
noncomputable abbrev P (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg Bool :=
  wprog env ssaProg none machProg.functions.val.length D W (runData prog)

theorem fn_of (A : ProgData low machProg certs sigs env ssaProg none D W) {g : Nat}
    (hg : g < machProg.functions.val.length) : (D g).lf.ssa = gSsa ∨ (D g).lf.ssa = fSsa :=
  (src_row (row_of A hp hg)).imp And.right And.right

/-- No op takes a literal's address. -/
theorem noLit : ∀ f ∈ machProg.functions.val, ∀ op ∈ f.ops.val, LitLeaves.litLea op = false := by decide +kernel

theorem owes (A : ProgData low machProg certs sigs env ssaProg none D W) (g : Nat)
    (hg : g < machProg.functions.val.length) : FnOwes env ssaProg none g (D g) := by
  have ver : BeamcProofs.Opt.Preserve.VerifiedFacts (D g).lf.ssa := by
    rcases fn_of A hg with e | e <;> rw [e]
    · exact .of_verify verified_g
    · exact .of_verify verified_f
  have raw : BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa := by
    rcases fn_of A hg with e | e <;> rw [e] <;> exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  exact
    { ver := ver
      raw := raw
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = [.Term]
        rcases fn_of A hg with e | e <;> rw [e] <;> rfl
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
          litTuples := ⟨by change atomTable.val.Nodup; decide +kernel,
            fun litId elems hmem v hval =>
              collect_lit_tuples_sound (p := ssaProg) (t := none) (A.acc g hg).litTuples_eq litId elems hmem v hval⟩ }
      takes := fun n ht => absurd ht (LitLeaves.not_takesLit_of noLit (A.acc g hg).mf n)
      stat := fun Es typed lits src' => CutStatics.statics_of code_eq rfl ids (row_of A hp hg) ver
        (CutStatics.rows_of_accepts (A.acc g hg)) raw typed lits src' }

/-- **`ProgStat`** at every prophecy. -/
theorem progStat (A : ProgData low machProg certs sigs env ssaProg none D W) (cm ma pw) :
    ProgStat (withProph (P D W) cm ma pw) abiReal calleeRow (sigsOf ssaProg) :=
  progStat_of (rd := ⟨CutCallers.ulensOf prog, cm, ma, pw⟩) accepted linked A hp ids wf (owes A) exports_ok
    calleeRow_ok

theorem bifLink (pid : EntityId) (apart : env.runtime.F0FetchApart pid low.atom_table.val) :
    BifLink (P D W) low.atom_table.val pid where
  atoms := fun _ => rfl
  rtNames := rfl
  exports := builtin_exports
  notApply := fun m f a _ => notApply m f a
  apart := apart
  code := fun _ _ _ _ h t _ => by
    rw [calls h] at t
    exact absurd (show (tbl (W := Bool)).thunkOf 0 = some _ from t) (by decide)
  res := fun _ _ _ _ h t => by
    rw [calls h] at t
    exact absurd (show (tbl (W := Bool)).thunkOf 0 = some _ from t) (by decide)
  xret0 := by
    show (1 : BitVec 64) ≠ 0
    decide

theorem atomNames (i : Nat) (n : String) (h : low.atom_table.val[i]? = some n) : prog.atomName i = n := by
  show low.atom_table.val.getD i "" = n
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem rtWitness_fetchApart {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    rtWitness.FetchApart pid commutes :=
  Runtime.fetchApart_of_same
    (fun _ _ _ modAtom funAtom args => by
      unfold Runtime.bifStep
      cases pureOutcome rtWitness.atomNames modAtom funAtom args <;> rfl)
    (fun _ _ _ _ _ => rfl) fun _ _ => rfl

/-- **`RunsOwe`** of every run from a boot state. -/
theorem runsOwe (A : ProgData low machProg certs sigs env ssaProg none D W) (s0 : MachEv.State Bool)
    (σ0 : FullMachine.State Bool) (b : Boot (P D W) abiReal (certCut low ssaProg) s0 σ0) :
    RunsOwe (P D W) abiReal calleeRow σ0 s0 :=
  owes_of (rd := runData prog) (names := low.atom_table.val) accepted linked A (CutCallers.ulensOf_ok prog)
    (progStat A) ⟨Nat.le_refl _, fun i n h => (atomNames i n h).symm⟩ (bifKeys_of linked A rfl atomNames)
    (KeysOf.keys_of (exportOf := fun _ _ _ => none) A rfl atomNames (fun _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h))
    bifLink
    (RtOutMakeFun.makeFunOk_of_none (progStat A (runData prog).cm (runData prog).ma (runData prog).pw) noMakeFun)
    (RtOutApplyMfa.applyOk_of_none
      (fun _ _ _ => ⟨fun h => by simpa using rtCalls h, fun h => by simpa using rtCalls h⟩)
      (fun g pc ⟨hg, ci, j, cl, f, n, _, _, _, _, _, _, hpos, hop, hf, _, _⟩ => by
        have hfe : f = 4294967292#u32 := by
          unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf
          have hv := BeamcProofs.RouteB.E2.u32_max_sub hf
          have h3 : (3#u32 : U32).val = 3 := rfl
          exact UScalar.eq_of_val_eq (by change f.val = 4294967292; omega)
        subst hfe
        have hopAt : (P D W).prog.opAt g pc = some (.CallFunc 4294967292#u32 n) := by
          have hmf : ((P D W).W g).mf.ops.val[pc]? = some (.CallFunc 4294967292#u32 n) := by
            simpa [hpos, hop] using cl.atOp
          have hf : (P D W).prog.funcs[g]? = some ((P D W).W g).mf.ops.val := by
            show (machProg.functions.val.map (·.ops.val))[g]? = some _
            rw [List.getElem?_map, (A.acc g hg).mf]
            exact congrArg (fun m => some m.ops.val) (A.mf g hg).symm
          simp [MachEv.Prog.opAt, hf, hmf]
        have m := op_mem hopAt
        simp [gOps, fOps] at m)
      (fun _ _ f _ h ht => by
        rw [calls h] at ht
        exact absurd (show (tbl (W := Bool)).thunkOf 0 = some _ from ht) (by decide)))
    (CutPrim.primOk_of_none (progStat A (runData prog).cm (runData prog).ma (runData prog).pw) noPrim)
    (fun _ _ _ _ h => by rcases rtCalls h with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
    (fun g hg => (owes A g hg).raw) s0 σ0 b
    rtWitness_fetchApart

end Owes

/-! ## The boot state of `f(error)` -/

/-- A message waits in the world (`true`). -/
abbrev s0 : MachEv.State Bool := RaiseRun.H true 0

abbrev process : Process Bool := RaiseSrc.proc true 4000

def σ0 : FullMachine.State Bool := State.initial ⟨31, 9⟩ process [arg]

theorem repr0 (h : HeapView) : FullRepr h 203 arg := fullRepr_atom (id := 3) (by decide)

theorem bootOk : Sim.F0.BootOk Arch.x86 abiReal prog rtWitness s0 (cutFuncCert ssaProg fSsa) process
    [arg] where
  count := rfl
  argsRepr := by
    intro j id v hj hv
    rcases j with _ | j
    · obtain rfl : (0#u32 : U32) = id := Option.some.inj hj
      obtain rfl : arg = v := Option.some.inj hv
      exact ⟨.Term, rfl, repr0 _⟩
    · simp at hv
  typed := by
    intro id x h
    by_cases e : id = (0#u32 : U32)
    · subst e
      obtain rfl : arg = x := Option.some.inj h
      exact ⟨.Term, rfl, trivial⟩
    · have h' : ([arg] : List FullVal)[BeamcProofs.Opt.Extracted.CoreToFullSsa.slot [(0#u32 : U32)] id]? =
          some x := h
      have n : [(0#u32 : U32)].idxOf? id = none := by
        rw [List.idxOf?_eq_none_iff]
        simpa using e
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.slot at h'
      rw [n] at h'
      simp at h'
  ahead := ⟨[], .done _, .nil⟩

/-- `f` comes after `g`'s nine rows. -/
theorem base9 : baseOf ssaProg fSsa = 9 := by
  have h := (baseOf_spec ids (show ssaProg.functions.val[1]? = some fSsa by rw [srcFns]; rfl)).1
  have h0 : (programLink ssaProg none).callee fSsa.id = some (fSsa, 9) := by with_unfolding_all rfl
  exact (congrArg Prod.snd (Option.some.inj (h0.symm.trans h))).symm

/-- `RaiseSrc.S` never reads `atomNames`, so `rtWitness` and `Runtime.arrivalWitness` agree on all 11 states. -/
private theorem step_rtWitness_eq {j : Nat} (hj : j ≤ 10) :
    FullSsa.step rtWitness code (RaiseSrc.S true j) =
      FullSsa.step Runtime.arrivalWitness code (RaiseSrc.S true j) := by
  interval_cases j <;> rfl

/-- A source run from step `j` is at a later state of `RaiseSrc.S`. -/
theorem on_run {j n : Nat} {tr : Trace} {s : FullMachine.State Bool} (hj : j ≤ 10)
    (seg : Opt.FullPassSound.Segment (resumeStep (FullSsa.step rtWitness code)) (RaiseSrc.S true j) n
      tr s) :
    ∃ k ≤ 10, s = RaiseSrc.S true k := by
  induction n generalizing j tr with
  | zero => cases seg; exact ⟨j, hj, rfl⟩
  | succ n ih =>
    cases seg with
    | cons first rest =>
      rcases Nat.lt_or_eq_of_le hj with lt | rfl
      · rw [resumeStep_next ((step_rtWitness_eq hj).trans (RaiseSrc.run true j lt))] at first
        cases first
        exact ih lt rest
      · simp [resumeStep, step_rtWitness_eq (Nat.le_refl 10), RaiseSrc.ends] at first

/-- **The source run of `f(error)` is safe.** -/
theorem safe : SafeFrom (FullSsa.step rtWitness code) σ0 := by
  intro n tr s seg
  obtain ⟨k, hk, rfl⟩ := on_run (j := 0) (Nat.zero_le _) seg
  rcases Nat.lt_or_eq_of_le hk with lt | rfl
  · rw [step_rtWitness_eq hk, RaiseSrc.run true k lt]; exact fun e => by cases e
  · rw [step_rtWitness_eq hk, RaiseSrc.ends]; exact fun e => by cases e

/-- **The boot state** of `f(error)`. -/
theorem boot (D : Nat → CutFnData) (W : Nat → SegCalls) : Boot (P D W) abiReal (certCut low ssaProg) s0 σ0 where
  boot := by
    refine ⟨1, cutFuncCert ssaProg fSsa, process, [arg], RaiseRun.init true, ?_, bootOk, ?_, safe⟩
    · show (low.functions.val[1]?).map (fun lf => cutFuncCert ssaProg lf.ssa) = some (cutFuncCert ssaProg fSsa)
      rw [lowFns]; rfl
    · show σ0 = State.initial ⟨fSsa.mod_atom.val, baseOf ssaProg fSsa⟩ process [arg]
      rw [base9]
      rfl
  ahead := .start rfl rfl ⟨.nil, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  al8 := by
    show YOUNG.toNat % 8 = 0
    decide

/-! ## The run -/

/-- **The run that raises**, as a trajectory of the whole program: 36 steps, `CallRt Raise` the one from 24. -/
def τ (D : Nat → CutFnData) (W : Nat → SegCalls) : Traj (edgeW (P D W) abiReal) s0 where
  st := RaiseRun.H true
  ev := fun _ => []
  len := some 36
  start := rfl
  step := fun k h => RaiseRun.run true k (Nat.lt_of_succ_le (h 36 rfl))

/-! ## After the raise -/

section After
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.CutUnwind (PropOp)
variable {D : Nat → CutFnData} {W : Nat → SegCalls}

theorem label_g {l : U32} {k k' : Nat} (hl : l = 4#u32) (h : LabelAt gOps l k') (hk : k = 23) : k' = k := by
  subst hl hk
  have lt : k' < gOps.length := (List.getElem?_eq_some_iff.mp h).1
  have lt : k' < 27 := lt
  unfold LabelAt at h
  interval_cases k' <;> first | rfl | (exfalso; revert h; simp [gOps])

/-- The jump after `CallRt Raise` (step 25). -/
theorem jump : UnwindJump (P D W) (RaiseRun.H true 25) :=
  .inr ⟨4#u32, 15, 1#u32, rfl, rfl, rfl⟩

/-- **Every position from the raise to `f`'s check is in propagation code or on the way to it**: the state after
`CallRt Raise` (25), `g`'s propagation code, and the state its `Ret` lands in (30). -/
theorem raising (CS : CallersRun.CallersStat (P D W)) (hmf : ((P D W).W 1).mf = fMach)
    (hnlc : ¬ CutUnwind.LocalCheck (P D W) 1 11) :
    ∀ j, 25 ≤ j → j ≤ 30 → Raising (P D W) (RaiseRun.H true) j := by
  intro j lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact .inr (.inr ⟨24, rfl, .inr ⟨1#u32, rfl⟩⟩)
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt30
    · obtain ⟨NT, hNT, hcalls⟩ := CS.calls
      have hnot0 : ¬ NT 0 := fun h0 => by
        exact hNT 0 h0 (RaiseRun.H true 24).m.pc (.CallRt .Raise 1#u32)
          (rfl : (P D W).prog.opAt (RaiseRun.H true 24).func (RaiseRun.H true 24).m.pc = some (.CallRt .Raise 1#u32))
      have hcall := hcalls 1 11 0#u32 1#u32 rfl rfl
      rcases hcall with h0 | hlc | ⟨⟨q, l, hq, K⟩, -⟩
      · exact absurd h0 hnot0
      · exact absurd hlc hnlc
      · obtain ⟨imm, _, hcmp, -, -⟩ := K.cmp
        rw [hmf, hq] at hcmp
        have h12 : fMach.ops.val[11 + 1]? = some (.CmpRI 0#u8 19#i32) := rfl
        rw [h12] at hcmp
        have heq := Option.some.inj hcmp
        injection heq with hcret himm
        refine .inr (.inl ⟨rfl, q, l, 19#i32, K, ?_, ?_, rfl⟩)
        · show 12 = q.val + 1; omega
        · show (P D W).prog.opAt 1 12 = some (.CmpRI ((P D W).W 1).p0.ri.cret 19#i32)
          rw [← hcret]
          rfl
    · refine .inl (.inl ⟨25, lt, .inl jump, fun m h1 h2 => ?_⟩)
      have h3 : m < 29 := by omega
      have h4 : 25 < m := h1
      interval_cases m
      · exact ⟨gOps, rfl, rfl, .inl (.label (l := 4#u32) rfl)⟩
      · exact ⟨gOps, rfl, rfl, .inl (.movNV (d := 0#u8) (imm := 19#u64) rfl rfl (by decide))⟩
      · exact ⟨gOps, rfl, rfl, .inl (.frameExit (fr := 8#u32) rfl rfl (by decide))⟩

/-- **No traversal is at such a position**, on any followed run of the program that is this one (`STEP-RAISED`): `f`'s
call of `g` is back at `f`'s depth in state 30, and what keeps the walk from going on there is `WRun.Trav`'s
`¬ R.U`. -/
theorem no_trav (CS : CallersRun.CallersStat (P D W)) (hmf : ((P D W).W 1).mf = fMach)
    (hnlc : ¬ CutUnwind.LocalCheck (P D W) 1 11)
    {σ : FullMachine.State Bool} (F : CutWholeRuns.Followed (P D W) abiReal σ (τ D W))
    (h : MacroFacts.FollowedAt F) {j : Nat} (lo : 25 ≤ j) (hi : j ≤ 30) {g c k0 i : Nat} {x : Nat × Nat}
    (e : x.1 = j) :
    ¬ (CutWholeRuns.runOn (P D W) abiReal (τ D W) F.cm F.ma F.pw F.B F.Cut F.E F.U).Trav g c k0 i x := by
  intro t
  refine t.2.2 ?_
  show F.U x.1
  rw [h.prop, e]
  exact raising CS hmf hnlc j lo hi

/-- `g` runs one frame deeper than its caller, from its entry (12) to its `Ret` (29 to 30). -/
theorem depth : (RaiseRun.H true 11).frames.length = 0 ∧ (RaiseRun.H true 30).frames.length = 0 ∧
    ∀ j, 11 < j → j < 30 → (RaiseRun.H true j).frames.length = 1 := by
  refine ⟨rfl, rfl, fun j lo hi => ?_⟩
  interval_cases j <;> rfl

end After

/-! ## The witness -/

/-- The steps of the raise: the machine's `CallRt Raise` is the step from state 24. -/
theorem raise_op (D : Nat → CutFnData) (W : Nat → SegCalls) :
    (P D W).prog.opAt (RaiseRun.H true 24).func (RaiseRun.H true 24).m.pc = some (.CallRt .Raise 1#u32) := rfl

/-- The source's step 8 is at the first row of `g`'s block 1, its `Line`. -/
theorem line_row :
    (programLink ssaProg none).callee gSsa.id = some (gSsa, 0) ∧
      (RaiseSrc.S true 8).frame.point = ⟨gSsa.mod_atom.val, BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc gSsa 0 1⟩ ∧
      (gSsa.blocks.val[1]?).bind (·.instrs.val[0]?) = some (.Line 3#u32) :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **A followed run that raises** (`CUT-WITNESS`: `STEP-RAISED`, `WHOLE-STEP`), with no premise. The checker's data
of the compiled program exist; every run of it from the boot state of `f(error)` is followed (`MacroFacts`); and one
of them, `τ`, calls `g`, which raises (`CallRt Raise`, the step from state 24) after a row with no machine step (the
source's `Line`, step 8), and ends in the uncaught error the source run ends in. From the raise to `f`'s check no
position is a traversal's. -/
theorem raise_followed :
    ∃ (sigs : Slice (U32 × U32)) (D : Nat → CutFnData) (W : Nat → SegCalls),
    ProgData low machProg certs sigs env ssaProg none D W ∧
      (∃ (S : ∀ cm ma pw, ProgStat (withProph (P D W) cm ma pw) abiReal calleeRow (sigsOf ssaProg))
        (X : CutWholeBoot.BootX (P D W) abiReal (certCut low ssaProg))
        (N : ∀ g fc, (certCut low ssaProg).funcs g = some fc → g < (P D W).nfun)
        (b : Boot (P D W) abiReal (certCut low ssaProg) s0 σ0) (O : RunsOwe (P D W) abiReal calleeRow σ0 s0),
        (∀ t, MacroFacts.MacroFacts (FollowStub.follow_all (BeamcProofs.SsaSym.W.Reads.ofState s0.m) S
          (CutCallers.ulensOf_pos prog) (CutCallers.ulensOf_ne prog) X N b O t)) ∧
        ∃ F : CutWholeRuns.Followed (P D W) abiReal σ0 (τ D W), MacroFacts.MacroFacts F ∧
          ∀ j, 25 ≤ j → j ≤ 30 → ∀ g c k0 i (x : Nat × Nat), x.1 = j →
            ¬ (CutWholeRuns.runOn (P D W) abiReal (τ D W) F.cm F.ma F.pw F.B F.Cut F.E F.U).Trav g c k0 i x) ∧
      (P D W).prog.opAt ((τ D W).st 24).func ((τ D W).st 24).m.pc = some (.CallRt .Raise 1#u32) ∧
      MachEv.Ends Arch.x86 abiReal prog tbl ((τ D W).st 36) [.evExit exc] (.exited exc) ∧
      ((programLink ssaProg none).callee gSsa.id = some (gSsa, 0) ∧
        (RaiseSrc.S true 8).frame.point =
          ⟨gSsa.mod_atom.val, BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc gSsa 0 1⟩ ∧
        (gSsa.blocks.val[1]?).bind (·.instrs.val[0]?) = some (.Line 3#u32)) ∧
      (∀ j < 10, FullSsa.step Runtime.arrivalWitness code (RaiseSrc.S true j) = .next [] (RaiseSrc.S true (j + 1))) ∧
      FullSsa.step Runtime.arrivalWitness code (RaiseSrc.S true 10) = .done [.evExit exc] (.exited exc) := by
  obtain ⟨sigs, D, W, -, A⟩ := exists_data accepted linked ssaProg none pos
    fun _ _ _ _ h => by rcases rtCalls h with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have X : CutWholeBoot.BootX (P D W) abiReal (certCut low ssaProg) :=
    CutWholeBootOf.bootX_cutCtxOf (P D W) _ ssaProg none (fun _ _ => rfl) A.acc linked.arch rfl rfl rfl rfl
      (fun g hg => (owes A g hg).ver) (fun g hg => (owes A g hg).fits)
      (fun g hg => (owes A g hg).raw)
  have N : ∀ g fc, (certCut low ssaProg).funcs g = some fc → g < (P D W).nfun := fun g fc h => by
    have lt := CutWholeBootOf.certCut_lt h
    rw [lowFns] at lt
    show g < machProg.functions.val.length
    rw [machFns]
    exact lt
  have CS : CallersRun.CallersStat (P D W) :=
    CutCallers.callersStat_of (rd := runData prog) accepted linked A (CutCallers.ulensOf_ok prog)
  have hmf1 : ((P D W).W 1).mf = fMach := by
    have h1 : 1 < machProg.functions.val.length := by rw [machFns]; decide
    have := (A.acc 1 h1).mf
    rw [machFns] at this
    exact (A.mf 1 h1).trans (Option.some.inj this).symm
  have hnlc1 : ¬ CutUnwind.LocalCheck (P D W) 1 11 := by
    rintro ⟨q, l, -, -, hop, hnp⟩
    have h1 : 1 < machProg.functions.val.length := by rw [machFns]; decide
    rw [hmf1] at hop hnp
    have h13 : fMach.ops.val[11 + 2]? = some (.Jcc .Eq 2#u32) := rfl
    rw [h13] at hop
    have hl : l = 2#u32 := by cases hop; rfl
    subst hl
    have hc : CutCalls.CallsOf (cutCtxOf env ssaProg none 1 (D 1)) .LinuxX86_64 ((P D W).W 1) := A.calls 1 h1
    obtain ⟨nt, cret, C⟩ := CutCallProp.callProp_of_cut accepted
    obtain ⟨_, mf', labels, _, _, -, hmf', hlab, -⟩ := C.checked 1 h1
    have hmf_eq : mf' = fMach := Option.some.inj (hmf'.symm.trans (by rw [machFns]; rfl))
    subst hmf_eq
    have htab := BeamcProofs.RouteB.Checker.LabelTables.labelTable_table hlab (by
      show (UScalar.cast .Usize (7#u32 : U32)).val ≤ 4294967295
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; decide)
    have hlast2 : BeamcProofs.RouteB.Checker.LabelTables.LastAt fMach.ops.val fMach.ops.val.length 2 27#usize := by
      refine .inl ⟨by show 27 < 31; omega, ⟨2#u32, rfl, rfl⟩, ?_⟩
      intro j l' ha hj hlb
      have ha' : 28 ≤ j := by have : (27#usize : Usize).val = 27 := rfl; omega
      have hj' : j < 31 := hj
      rw [show fMach.ops.val = fOps from alloc.vec.Vec.from_val _ _] at hlb
      interval_cases j <;> simp [fOps] at hlb
    have h2lt : 2 < labels.val.length := by
      rw [htab.1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; decide
    have hlab2 : labels.val[2]? = some 27#usize := by
      rw [List.getElem?_eq_getElem h2lt]
      exact congrArg some ((htab.2 2 _ (List.getElem?_eq_getElem h2lt)).unique hlast2)
    have hpos : ((P D W).W 1).p0.label_pos.val[2]? = some 27#usize :=
      BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan hlab (hmf1 ▸ hc.scan) 2#u32 27#usize hlab2
    have hfr : ((P D W).W 1).p0.frame = some 8#u32 := by
      have he : BeamcProofs.RouteB.Checker.FrameScan.Enters fMach.ops.val := ⟨5, 8#u32, rfl⟩
      obtain ⟨fr, hfr, j, hj⟩ := BeamcProofs.RouteB.Checker.FrameScan.frameScan (hmf1 ▸ hc.frame) he
      have hjlt : j < 31 := (List.getElem?_eq_some_iff.mp hj).1
      have hfr8 : fr = 8#u32 := by
        rw [show fMach.ops.val = fOps from alloc.vec.Vec.from_val _ _] at hj
        interval_cases j <;> simp [fOps] at hj
        exact hj.symm
      exact hfr.trans (congrArg some hfr8)
    obtain ⟨ri, hri, hregs⟩ := hc.ri
    have hri' : ri = beamc_core.mach.X86_REGS := by
      have hx : BeamcCore.Mach.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
      exact Result.ok_injective (hri.symm.trans hx)
    subst hri'
    have hcret : ((P D W).W 1).p0.ri.cret = 0#u8 := by
      unfold BeamcCore.CertCheck.mach_verify.segprod.regs_of at hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
      have e := Result.ok_injective hregs
      rw [← e]; unfold beamc_core.mach.X86_REGS; rfl
    have succ27 : (27#usize : Usize) + 1#usize = ok 28#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := fMach) (i := 27#usize) rfl
      have hv := UScalar.add_equiv (27#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 28#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    have succ28 : (28#usize : Usize) + 1#usize = ok 29#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := fMach) (i := 28#usize) rfl
      have hv := UScalar.add_equiv (28#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 29#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    have succ29 : (29#usize : Usize) + 1#usize = ok 30#usize := by
      obtain ⟨y, hy⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := fMach) (i := 29#usize) rfl
      have hv := UScalar.add_equiv (29#usize : Usize) 1#usize; rw [hy] at hv; simp at hv
      have : y = 30#usize := UScalar.eq_of_val_eq (by rw [hv.2.1]; rfl)
      exact this ▸ hy
    obtain ⟨i31, succ30⟩ := BeamcProofs.RouteB.Checker.PropAtBlock.succ_ok (mf := fMach) (i := 30#usize) rfl
    have hnv : abi.TERM_THE_NON_VALUE = 19#u64 := by unfold abi.TERM_THE_NON_VALUE; rfl
    have hacc : BeamcProofs.RouteB.Checker.PropAtBlock.Acc ((P D W).W 1).p0 fMach 0#u8 28#usize false :=
      BeamcProofs.RouteB.Checker.PropAtBlock.acc_mov succ28 (by rw [hcret, hnv]; rfl) (by
        rw [hfr]; exact BeamcProofs.RouteB.Checker.PropAtBlock.acc_exit succ29 hfr rfl
          (BeamcProofs.RouteB.Checker.PropAtBlock.acc_ret succ30 rfl))
    have hc2 : (UScalar.cast .Usize (2#u32 : U32) : Usize).val = 2 :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hlt2 : (UScalar.cast .Usize (2#u32 : U32) : Usize) < alloc.vec.Vec.len ((P D W).W 1).p0.label_pos := by
      have h1 := (List.getElem?_eq_some_iff.mp hpos).1
      show (UScalar.cast .Usize (2#u32 : U32) : Usize).val < _
      rw [hc2]; simpa using h1
    have hget2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ((P D W).W 1).p0.label_pos
        (UScalar.cast .Usize (2#u32 : U32)) = ok 27#usize := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
        hc2, hpos]
    have hne27 : (27#usize : Usize) ≠ mach_verify.segprod.NOPOS := by
      rintro he
      have h1 := fMach.ops.property
      have h2 : mach_verify.segprod.NOPOS.val = Usize.max := by
        unfold mach_verify.segprod.NOPOS core.num.Usize.MAX; simp
      have h3 : (27#usize : Usize).val = mach_verify.segprod.NOPOS.val := congrArg UScalar.val he
      have h4 : (27#usize : Usize).val < fMach.ops.val.length := by show 27 < 31; omega
      omega
    have hpb : mach_verify.segprod.prop_block ((P D W).W 1).p0 fMach 2#u32 = ok true := by
      unfold mach_verify.segprod.prop_block
      simp only [lift, bind_ok]
      rw [if_pos hlt2, hget2]
      simp only [bind_ok]
      rw [if_neg hne27, succ27]
      unfold mach_verify.segprod.prop_from
      have hl : mach_verify.segprod.prop_from_loop ((P D W).W 1).p0.ri.pool ((P D W).W 1).p0.ri.falloc
          ((P D W).W 1).p0.ri.args ((P D W).W 1).p0.ri.rets ((P D W).W 1).p0.ri.s0 ((P D W).W 1).p0.ri.s1
          ((P D W).W 1).p0.ri.sp ((P D W).W 1).p0.ri.ctx ((P D W).W 1).p0.ri.reds ((P D W).W 1).p0.ri.heap
          ((P D W).W 1).p0.ri.cret ((P D W).W 1).p0.ri.fs0 ((P D W).W 1).p0.ri.fs1 ((P D W).W 1).p0.label_pos
          ((P D W).W 1).p0.cut_of ((P D W).W 1).p0.frame ((P D W).W 1).p0.steps ((P D W).W 1).p0.ends
          ((P D W).W 1).p0.resolved ((P D W).W 1).p0.resolver_pos ((P D W).W 1).p0.last_callind
          ((P D W).W 1).p0.exc_branches fMach ((P D W).W 1).p0.ri.cret 0#u8 28#usize false = ok 3#u8 := hacc
      simp only [bind_ok, hl, decide_true]
    exact hnp hpb
  have M := fun t => StubRun.macroFacts_run (BeamcProofs.SsaSym.W.Reads.ofState s0.m) (progStat A)
    (CutCallers.ulensOf_pos prog) (CutCallers.ulensOf_ne prog) X N (boot D W)
    (runsOwe A s0 σ0 (boot D W)) t
  exact ⟨sigs, D, W, A,
    ⟨progStat A, X, N, boot D W, runsOwe A s0 σ0 (boot D W), M, _, M (τ D W),
      fun j lo hi g c k0 i x e => no_trav CS hmf1 hnlc1 _ (M (τ D W)).followed lo hi e⟩,
    raise_op D W, RaiseRun.ends true, line_row, fun j h => RaiseSrc.run true j h, RaiseSrc.ends true⟩

end BeamcProofs.Top.RaiseWitness
