import BeamcProofs.Top.R10.CutObject
import BeamcProofs.Top.R10.CutObjectProg
import BeamcProofs.Top.ThunkReturnLive

/-!
# The CUT object under a runtime whose calls return (`CUT-WITNESS`, R10, x86-64)

`CutObject.premises_r10`'s model stops at every runtime entry, so there `THUNK-RETURN` holds without a call returning.
Here the same object, the one the production driver writes for `r10.beam` with `--certified --cut-switch`, runs under
`ThunkReturnLive.liveAbi`:

* at its two `beamrt_apply_mfa_packed_thunk` calls (`module_info/0,1`; relocations at 260 and 335)
  `erlang:get_module_info/1` returns `[{ok, <<"x">>}]`, laid out at the heap top, or raises `error:badarg`;
* at its five `beamrt_yield_thunk` calls (74, 159, 220, 282 and 361) the process is suspended and resumed.

`premises_r10_live`: that one model satisfies every premise `Stmt.endToEndCut` puts on the runtime, a call the headline
covers boots, and at an entry of each kind, with the call's return address on the stack, the runtime returns, raises or
resumes at the op after the call and the instance does not stop. So
`THUNK-RETURN`'s returning branch is satisfiable on a CUT object, for every program the object describes
(`CutObjectProg.progOfImage_r10` gives one).

## What it does not show

* The model stops at the object's other three runtime calls: `beamrt_grow_stack_thunk` (60, `f/1`'s stack check),
  `beamrt_raise_thunk` (145) and `beamrt_call_bif_direct` (201, `monotonic_time/1`), and at an `apply_mfa_packed` entry
  whose call is not `get_module_info/1`, whose argument is not an immediate, or where the heap has no room for the result.
  `CutObjectReturns` has a model that returns from those three calls too.
* The entry states are chosen; that a run from the boot reaches them is not shown. That is so on the F0 object too
  (`ThunkReturnLive.loadsImage_live_nondegenerate`).
* The model is not beamrt; what beamrt does is `CUT-RT-EVIDENCE`'s. Nothing arrives in its world, which has one state.
* No exit signal is ever fetched in this model, so a kill at the return landing (`ReturnLanding.killed`) has no instance on
  a CUT object; on the F0 object it has one (`KilledLandingWitness.killed_landing`).
* The object has no root at a call of compiled code and no saved register (`CutObjectProg`).
-/

namespace BeamcProofs.Top.R10.CutObjectLive

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Verify
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.LoadsImageWitness
open BeamcProofs.Top.ThunkReturnLive
open BeamcProofs.Top.R10.CutObject

set_option maxRecDepth 100000

variable {dataAddr : String → Option (BitVec 64)}

/-! ## The object and the runtime -/

/-- No two relocations of the object at one offset name different symbols. -/
theorem relocs_r10 : (objR10.relocs.all fun a => objR10.relocs.all fun b =>
    a.offset.val != b.offset.val || a.symbol == b.symbol) = true := by
  decide +kernel

theorem relocSym_r10 {off : Nat} {S T : String} (h1 : RelocAtX86 objR10.relocs off S)
    (h2 : RelocAtX86 objR10.relocs off T) : S = T := by
  obtain ⟨r1, m1, o1, s1, -, -⟩ := h1
  obtain ⟨r2, m2, o2, s2, -, -⟩ := h2
  have h := List.all_eq_true.mp (List.all_eq_true.mp relocs_r10 r1 m1) r2 m2
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (o1.trans o2.symm) (by simpa using h)
  · exact s1.symm.trans ((beq_iff_eq.mp h).trans s2)

/-- The object's `beamc_xret` is at 672. -/
theorem liveObj_r10 : LiveObj objR10 672 where
  relocSym := relocSym_r10
  noSite := redsSites_extern
  xret := rfl
  below := text_below_landingR

/-- `runtimeR10` with a BIF that answers: `[{ok, <<"x">>}]`, or `error:badarg` on `0` (`gmiOut`). -/
noncomputable def runtimeR10Live : Runtime Unit :=
  { runtimeR10 with invokeBif := fun w req => (gmiOut (req.args.headD .nil), w) }

theorem liveRt_r10 : LiveRt objR10 runtimeR10Live := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem runtimeR10Live_agrees : RuntimeAtomsAgree objR10.atoms runtimeR10Live where
  erlang := runtimeR10_agrees.erlang
  loadNif := runtimeR10_agrees.loadNif
  tryClause := runtimeR10_agrees.tryClause
  exceptionExit := runtimeR10_agrees.exceptionExit
  infinity := runtimeR10_agrees.infinity
  timeoutValue := runtimeR10_agrees.timeoutValue
  all := runtimeR10_agrees.all
  badfield := runtimeR10_agrees.badfield
  novalue := runtimeR10_agrees.novalue
  names := rfl

theorem oneProcess_r10Live : runtimeR10Live.OneProcess := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The model -/

/-- The environment ends no process of this model. -/
def noEnds : X86St → Unit → EnvEnd → Prop := fun _ _ _ => False

noncomputable def abiR10Live : EventABI X86St Unit := liveAbi objR10 672 noEnds

/-- `modelR10` with calls that return. -/
noncomputable def modelR10Live : NativeModel X86St Unit :=
  ⟨abiR10Live, runtimeR10Live, linkR10, exportBootF0.boot⟩

/-- **`THUNK-RETURN` where the runtime returns**, on the CUT object: every program it describes, every call site the
clause admits (`ThunkReturnLive.live_thunk`). -/
theorem thunkReturn_r10Live :
    General.ThunkReturnAllX86 (obj := objR10) modelR10Live bootRetBV noLiterals := by
  intro prog tbl hp c off hrel t ms1 hpc running hc csok _pre sep hctx _lim hlo hhi _guard inmem _pend _env _al chain enter
  obtain ⟨hr, hn, he, hl⟩ := live_thunk liveObj_r10 liveRt_r10 prog tbl hp c off hrel t ms1 hpc running hc csok sep hctx
    hlo hhi (fun h => ⟨(chain h).1, (chain h).2.1⟩) (fun h => (chain h).2.2) inmem enter
  exact ⟨hr, hn, he, hl, fun h => False.elim h⟩

/-- Every field of `LoadsImage` at once, on the CUT object, under a runtime whose calls return. -/
theorem loadsImage_r10Live :
    General.LoadsImageX86 (obj := objR10) modelR10Live objR10.funs bootRetBV noLiterals :=
  { coherent := ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h _ => h.elim⟩
    interned := runtimeR10Live_agrees
    booting := ⟨⟨exportBootF0, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landingR⟩
    marks := ⟨codeQuiet_of liveObj_r10, returnLanding_of liveObj_r10 fun _ _ _ => ⟨False.elim, fun h => by cases h⟩,
      failStopScope_of, fun _ _ _ h => False.elim h⟩
    loads := rfl
    bifTable := linkR10_bifTable
    thunkReturn := thunkReturn_r10Live
    arrivals := Runtime.OneProcess.arrivalsOk oneProcess_r10Live
    linkData := NativeModel.LinkData.of_eq fun _ => rfl
    litLoaded := litLoaded_r10
    lambdas := lambdaCode_r10.symm }

theorem fetchCommute_r10Live : General.FetchCommuteAtBoot (obj := objR10) modelR10Live :=
  fun _ _ _ _ => Runtime.OneProcess.fetchCommute oneProcess_r10Live

/-- The model boots `r10:f(a)`, as `modelR10` does. -/
theorem r10_boots_live : ∃ native, modelR10Live.boot objR10 callF process0 native := r10_boots

/-! ## Entries at which the runtime returns -/

/-- The packed MFA of `erlang:get_module_info/1` (`m | f << 16 | arity << 32`, atoms 25 and 39). -/
def gmiKeyR10 : BitVec 64 := BitVec.ofNat 64 (25 + 39 * 65536 + 4294967296)

/-- The aligned words of `gmiState`: at `rsp` the return address of the call at 260, `ctx.heap_limit` (`ctx + 0x08`) a
page above the heap top `0`, `arg` in `x_regs[0]` (`ctx + 0x68`), every other word `nil`. -/
def gmiWords (arg : BitVec 64) (a : Nat) : BitVec 64 :=
  if a = spAt then BitVec.ofNat 64 264
  else if a = ctxBase + 0x08 then BitVec.ofNat 64 4096
  else if a = ctxBase + 0x68 then arg
  else BitVec.ofNat 64 termNil.toNat

/-- The thunk entry of the relocation at 260 (`module_info/0`'s call): the key in `rsi`, the call's return address 264
at `rsp`, `arg` as the argument. -/
noncomputable def gmiState (arg : BitVec 64) : X86St :=
  { pc := externPc 260,
    r := fun i => if i = 4 then BitVec.ofNat 64 spAt else if i = 6 then gmiKeyR10
      else if i = 15 then BitVec.ofNat 64 ctxBase else 0,
    flags := ⟨none, none, none, none, none⟩,
    mem := wordMem (gmiWords arg) }

theorem gmiState_ctx (arg : BitVec 64) (o : Nat) (ho : o < 0x100) (al : o % 8 = 0) :
    (gmiState arg).mem.read64 ((gmiState arg).r 15 + BitVec.ofNat 64 o) = gmiWords arg (ctxBase + o) := by
  have e : ((gmiState arg).r 15 + BitVec.ofNat 64 o).toNat = ctxBase + o := by
    change (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 o).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ctxBase]
    omega
  change (wordMem (gmiWords arg)).read64 _ = _
  rw [read64_wordMem _ _ (by rw [e]; unfold ctxBase; omega), e]

theorem gmiState_arg (arg : BitVec 64) :
    (gmiState arg).mem.read64 (x0Addr ((gmiState arg).r 15)) = arg := by
  change (gmiState arg).mem.read64 ((gmiState arg).r 15 + BitVec.ofNat 64 0x68) = _
  rw [gmiState_ctx arg 0x68 (by decide) (by decide)]
  unfold gmiWords
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem gmiState_live {arg : BitVec 64} {v : FullVal} (h : FullRepr emptyView arg v) : Live objR10 (gmiState arg) := by
  refine ⟨⟨260, rfl, ⟨260#u32, "beamrt_apply_mfa_packed_thunk", .X86PcRel32, (-4)#i64⟩,
    List.mem_of_getElem? (i := 6) rfl, rfl, rfl, rfl, rfl⟩, ?_, v, ?_, ?_⟩
  · have h6 : (gmiState arg).r 6 = gmiKeyR10 := rfl
    have hm : mfaMod gmiKeyR10 = 25 := by unfold mfaMod gmiKeyR10; simp
    have hf : mfaFun gmiKeyR10 = 39 := by unfold mfaFun gmiKeyR10; simp
    have ha : mfaArity gmiKeyR10 = 1 := by unfold mfaArity gmiKeyR10; simp
    rw [h6, IsGmi, hm, hf, ha]
    exact ⟨rfl, rfl, rfl⟩
  · rw [gmiState_arg]; exact h
  · refine room_of (by simp [gmiState]) ?_
    change (gmiState arg).mem.read64 ((gmiState arg).r 15 + BitVec.ofNat 64 0x08) = _
    rw [gmiState_ctx arg 0x08 (by decide) (by decide)]
    unfold gmiWords
    rw [if_neg (by decide), if_pos rfl]

/-- **The return is the call's**: whatever the BIF answers, the runtime's return pops 264, the op after the call, where
the object has a stack-map row. -/
theorem gmiState_next (arg : BitVec 64) (out : BifOutcome) :
    (popRet 672 (gmiState arg) out).pc = 264 ∧ (objR10.stackMap 264).isSome = true := by
  refine ⟨?_, by decide +kernel⟩
  change ((wordMem (gmiWords arg)).read64 (BitVec.ofNat 64 spAt)).toNat = 264
  have e : (BitVec.ofNat 64 spAt).toNat = spAt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold spAt stackEnd; omega)
  have w : gmiWords arg spAt = BitVec.ofNat 64 264 := if_pos rfl
  rw [read64_wordMem _ _ (by rw [e]; unfold spAt stackEnd; omega), e]
  exact (congrArg BitVec.toNat w).trans (by decide)

/-- The argument `[]`, on which the BIF answers. -/
noncomputable def liveStateR10 : X86St := gmiState (BitVec.ofNat 64 termNil.toNat)

/-- The argument `0`, on which it raises. -/
noncomputable def raiseStateR10 : X86St := gmiState (BitVec.ofNat 64 (encodeSmall 0).toNat)

/-- **The call returns**: from `module_info/0`'s call, with `[]` in `x_regs[0]`, a native edge to the return with
`[{ok, <<"x">>}]`, and no stop. -/
theorem returns_r10 :
    ∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨liveStateR10, ()⟩ out
        ⟨popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult), ()⟩ ∧
      ¬ abiR10Live.failStopAt liveStateR10 := by
  have hl : Live objR10 liveStateR10 := gmiState_live fullRepr_nil
  have hw : liveStateR10.mem.read64 (x0Addr (liveStateR10.r 15)) = BitVec.ofNat 64 termNil.toNat := gmiState_arg _
  have hout : gmiOut hl.2.2.choose = .returned F0.NestedResult.gmiResult := by
    rw [choose_nil hl hw]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := 672) (ends := noEnds) liveRt_r10 () hl
  rw [hout] at edge
  exact ⟨out, edge, quiet⟩

/-- **The call raises**: the same entry with `0` in `x_regs[0]`, a native edge to the return with `error:badarg`. -/
theorem raises_r10 :
    ∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨raiseStateR10, ()⟩ out
        ⟨popRet 672 raiseStateR10 (.raised badargExc), ()⟩ ∧
      ¬ abiR10Live.failStopAt raiseStateR10 := by
  have hl : Live objR10 raiseStateR10 :=
    gmiState_live (v := .int 0) (fullRepr_small (by unfold IsFixnum fixMin fixMax; norm_num))
  have hw : raiseStateR10.mem.read64 (x0Addr (raiseStateR10.r 15)) = BitVec.ofNat 64 (encodeSmall 0).toNat :=
    gmiState_arg _
  have hout : gmiOut hl.2.2.choose = .raised badargExc := by
    rw [choose_zero hl hw]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := 672) (ends := noEnds) liveRt_r10 () hl
  rw [hout] at edge
  exact ⟨out, edge, quiet⟩

/-- The thunk entry of `f/1`'s yield (relocation at 74), its return address 78 on the stack. -/
noncomputable def yieldStateR10 : X86St :=
  { yieldState with pc := externPc 74, mem := wordMem (fun _ => BitVec.ofNat 64 78) }

theorem yieldStateR10_at : AtYield objR10 yieldStateR10 :=
  ⟨74, rfl, ⟨74#u32, "beamrt_yield_thunk", .X86PcRel32, (-4)#i64⟩, List.mem_of_getElem? (i := 1) rfl, rfl, rfl, rfl, rfl⟩

/-- **The yield resumes** at 78, the op after the call, where the object has a stack-map row. -/
theorem yields_r10 :
    EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨yieldStateR10, ()⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldStateR10, ()⟩ ∧
      (yieldRet yieldStateR10).pc = 78 ∧ (objR10.stackMap 78).isSome = true ∧
      ¬ abiR10Live.failStopAt yieldStateR10 := by
  obtain ⟨edge, quiet⟩ := edge_of_yield (dataAddr := dataAddr) (xr := 672) (R := runtimeR10Live)
    (ends := noEnds) () yieldStateR10_at
  refine ⟨edge, ?_, by decide +kernel, quiet⟩
  change ((wordMem (fun _ => BitVec.ofNat 64 78)).read64 (BitVec.ofNat 64 spAt)).toNat = 78
  rw [read64_wordMem _ _ (by simp [spAt, stackEnd])]
  rfl

/-! ## The premises, together -/

/-- **`CUT-WITNESS`, the object under a runtime that returns**: one model of the object the driver writes for `r10.beam`
with `--certified --cut-switch` satisfies every premise `Stmt.endToEndCut` puts on the runtime, boots a call the headline
covers, and does return, to the op after the call: from an `apply_mfa_packed` call with a value and with an exception, and
from a yield. -/
theorem premises_r10_live :
    General.LoadsImageX86 (obj := objR10) modelR10Live objR10.funs bootRetBV noLiterals ∧
      General.FetchCommuteAtBoot (obj := objR10) modelR10Live ∧
      BootArgs objR10.funs callF.args process0 ∧
      (∃ native, modelR10Live.boot objR10 callF process0 native) ∧
      (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨liveStateR10, ()⟩ out
        ⟨popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult), ()⟩) ∧
      (popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult)).pc = 264 ∧
      (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨raiseStateR10, ()⟩ out
        ⟨popRet 672 raiseStateR10 (.raised badargExc), ()⟩) ∧
      (popRet 672 raiseStateR10 (.raised badargExc)).pc = 264 ∧
      EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨yieldStateR10, ()⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldStateR10, ()⟩ ∧
      (yieldRet yieldStateR10).pc = 78 ∧
      ((objR10.stackMap 264).isSome = true ∧ (objR10.stackMap 78).isSome = true) ∧
      ¬ abiR10Live.failStopAt liveStateR10 ∧ ¬ abiR10Live.failStopAt raiseStateR10 ∧
      ¬ abiR10Live.failStopAt yieldStateR10 := by
  obtain ⟨o1, e1, f1⟩ := returns_r10 (dataAddr := dataAddr)
  obtain ⟨o2, e2, f2⟩ := raises_r10 (dataAddr := dataAddr)
  obtain ⟨e3, p3, m3, f3⟩ := yields_r10 (dataAddr := dataAddr)
  exact ⟨loadsImage_r10Live, fetchCommute_r10Live, callF_covered, r10_boots_live, ⟨o1, e1⟩,
    (gmiState_next _ _).1, ⟨o2, e2⟩, (gmiState_next _ _).1, e3, p3,
    ⟨(gmiState_next 0 (.raised badargExc)).2, m3⟩, f1, f2, f3⟩

end BeamcProofs.Top.R10.CutObjectLive
