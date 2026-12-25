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
covers boots, and at an entry of each kind the runtime returns, raises or resumes and the instance does not stop. So
`THUNK-RETURN`'s returning branch is satisfiable on a CUT object, for every program the object describes
(`CutObjectProg.progOfImage_r10` gives one).

## What it does not show

* The model stops at the object's other three runtime calls: `beamrt_grow_stack_thunk` (60, `f/1`'s stack check),
  `beamrt_raise_thunk` (145) and `beamrt_call_bif_direct` (201, `monotonic_time/0`), and at an `apply_mfa_packed` entry
  whose call is not `get_module_info/1`, whose argument is not an immediate, or where the heap has no room for the result.
  Those rows are not shown satisfiable by a return on this object.
* The entry states are chosen; that a run from the boot reaches them is not shown. That is so on the F0 object too
  (`ThunkReturnLive.loadsImage_live_nondegenerate`).
* The model is not beamrt; what beamrt does is `CUT-RT-EVIDENCE`'s. Nothing arrives in its world, which has one state.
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

theorem liveRt_r10 : LiveRt objR10 runtimeR10Live := ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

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

theorem oneProcess_r10Live : runtimeR10Live.OneProcess := ⟨fun _ _ => rfl, fun _ => rfl⟩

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
    marks := ⟨codeQuiet_of liveObj_r10, returnLanding_of liveObj_r10, failStopScope_of, fun _ _ _ h => False.elim h⟩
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

/-- `s` at the thunk entry of the relocation at 260 (`module_info/0`'s call), with this object's key. -/
noncomputable def atGmi (s : X86St) : X86St :=
  { s with pc := externPc 260, r := Function.update s.r 6 gmiKeyR10 }

theorem atGmi_key (s : X86St) : (atGmi s).r 6 = gmiKeyR10 := by
  change Function.update s.r 6 gmiKeyR10 6 = _
  rw [Function.update_self]

theorem atGmi_reg (s : X86St) {i : Nat} (h : i ≠ 6) : (atGmi s).r i = s.r i := by
  change Function.update s.r 6 gmiKeyR10 i = _
  rw [Function.update_of_ne h]

theorem atGmi_live {s : X86St} (h : ∃ v, FullRepr emptyView (s.mem.read64 (x0Addr (s.r 15))) v ∧ HeapRoom s) :
    Live objR10 (atGmi s) := by
  refine ⟨⟨260, rfl, ⟨260#u32, "beamrt_apply_mfa_packed_thunk", .X86PcRel32, (-4)#i64⟩,
    List.mem_of_getElem? (i := 6) rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · have h6 : (atGmi s).r 6 = gmiKeyR10 := atGmi_key s
    have hm : mfaMod gmiKeyR10 = 25 := by unfold mfaMod gmiKeyR10; simp
    have hf : mfaFun gmiKeyR10 = 39 := by unfold mfaFun gmiKeyR10; simp
    have ha : mfaArity gmiKeyR10 = 1 := by unfold mfaArity gmiKeyR10; simp
    rw [h6, IsGmi, hm, hf, ha]
    exact ⟨rfl, rfl, rfl⟩
  · have h15 : (atGmi s).r 15 = s.r 15 := atGmi_reg s (by decide)
    have h13 : (atGmi s).r 13 = s.r 13 := atGmi_reg s (by decide)
    obtain ⟨v, r, room⟩ := h
    refine ⟨v, ?_, ?_⟩
    · rw [h15]; exact r
    · unfold HeapRoom at room ⊢
      rw [h13, h15]; exact room

/-- **The call returns**: from `module_info/0`'s call, with `[]` in `x_regs[0]`, a native edge to the return with
`[{ok, <<"x">>}]`, and no stop. -/
theorem returns_r10 :
    ∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨atGmi liveState, ()⟩ out
        ⟨popRet 672 (atGmi liveState) (.returned F0.NestedResult.gmiResult), ()⟩ ∧
      ¬ abiR10Live.failStopAt (atGmi liveState) := by
  have hl : Live objR10 (atGmi liveState) := atGmi_live liveState_live.2.2
  have hw : (atGmi liveState).mem.read64 (x0Addr ((atGmi liveState).r 15)) =
      BitVec.ofNat 64 termNil.toNat := by
    have h15 : (atGmi liveState).r 15 = liveState.r 15 := atGmi_reg liveState (by decide)
    rw [h15]
    exact liveState_arg
  have hout : gmiOut hl.2.2.choose = .returned F0.NestedResult.gmiResult := by
    rw [choose_nil hl hw]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := 672) (ends := noEnds) liveRt_r10 hl
  rw [hout] at edge
  exact ⟨out, edge, quiet⟩

/-- **The call raises**: the same entry with `0` in `x_regs[0]`, a native edge to the return with `error:badarg`. -/
theorem raises_r10 :
    ∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨atGmi raiseState, ()⟩ out
        ⟨popRet 672 (atGmi raiseState) (.raised badargExc), ()⟩ ∧
      ¬ abiR10Live.failStopAt (atGmi raiseState) := by
  have hl : Live objR10 (atGmi raiseState) := atGmi_live raiseState_live.2.2
  have hw : (atGmi raiseState).mem.read64 (x0Addr ((atGmi raiseState).r 15)) =
      BitVec.ofNat 64 (encodeSmall 0).toNat := by
    have h15 : (atGmi raiseState).r 15 = raiseState.r 15 := atGmi_reg raiseState (by decide)
    rw [h15]
    exact raiseState_arg
  have hout : gmiOut hl.2.2.choose = .raised badargExc := by
    rw [choose_zero hl hw]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := 672) (ends := noEnds) liveRt_r10 hl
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
    (ends := noEnds) yieldStateR10_at
  refine ⟨edge, ?_, by decide +kernel, quiet⟩
  change ((wordMem (fun _ => BitVec.ofNat 64 78)).read64 (BitVec.ofNat 64 spAt)).toNat = 78
  rw [read64_wordMem _ _ (by simp [spAt, stackEnd])]
  rfl

/-! ## The premises, together -/

/-- **`CUT-WITNESS`, the object under a runtime that returns**: one model of the object the driver writes for `r10.beam`
with `--certified --cut-switch` satisfies every premise `Stmt.endToEndCut` puts on the runtime, boots a call the headline
covers, and does return: from an `apply_mfa_packed` call with a value and with an exception, and from a yield. -/
theorem premises_r10_live :
    General.LoadsImageX86 (obj := objR10) modelR10Live objR10.funs bootRetBV noLiterals ∧
      General.FetchCommuteAtBoot (obj := objR10) modelR10Live ∧
      BootArgs objR10.funs callF.args process0 ∧
      (∃ native, modelR10Live.boot objR10 callF process0 native) ∧
      (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨atGmi liveState, ()⟩ out
        ⟨popRet 672 (atGmi liveState) (.returned F0.NestedResult.gmiResult), ()⟩) ∧
      (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨atGmi raiseState, ()⟩ out
        ⟨popRet 672 (atGmi raiseState) (.raised badargExc), ()⟩) ∧
      EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Live runtimeR10Live
        (x86RedsBackend objR10.text) objR10.redsSites ⟨yieldStateR10, ()⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldStateR10, ()⟩ ∧
      ¬ abiR10Live.failStopAt (atGmi liveState) ∧ ¬ abiR10Live.failStopAt (atGmi raiseState) ∧
      ¬ abiR10Live.failStopAt yieldStateR10 := by
  obtain ⟨o1, e1, f1⟩ := returns_r10 (dataAddr := dataAddr)
  obtain ⟨o2, e2, f2⟩ := raises_r10 (dataAddr := dataAddr)
  obtain ⟨e3, -, -, f3⟩ := yields_r10 (dataAddr := dataAddr)
  exact ⟨loadsImage_r10Live, fetchCommute_r10Live, callF_covered, r10_boots_live, ⟨o1, e1⟩, ⟨o2, e2⟩, e3, f1, f2, f3⟩

end BeamcProofs.Top.R10.CutObjectLive
