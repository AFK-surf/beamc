import BeamcProofs.Top.R10.CutObjectLive
import BeamcProofs.Top.ThunkReturnAll

/-!
# The CUT object under a runtime that returns from every call (`CUT-WITNESS`, R10, x86-64)

`CutObjectLive`'s model stops the instance at three of the object's ten runtime calls. Here the same object runs under
`ThunkReturnAll.retAbi`, which returns from those too:

* `beamrt_grow_stack_thunk` (60, `f/1`'s stack check, frame 8): `ctx.stack_limit` goes down by 16 when the reservation has
  room; otherwise the process ends with the stack exhausted (`envEndAt .stackExhausted`, `StackExit`);
* `beamrt_raise_thunk` (145, `g/1`'s `function_clause`): `THE_NON_VALUE`, the exception recorded;
* `beamrt_call_bif_direct` (201, `b/1`'s `erlang:monotonic_time/1`): the reading 7, or `error:badarg` on the unit `0`.

`premises_r10_returns`: that one model satisfies every premise `Stmt.endToEndCut` puts on the runtime, boots a call the
headline covers, and has, at an entry of each of the five thunks the object calls, a return to the op after the call.
`THUNK-RETURN`'s returning branch is so satisfiable at every row the object uses, for every program it describes.

## What it does not show

* The entry states are chosen; that a run from the boot reaches them is not shown (as on the F0 object).
* The instance still stops at an `apply_mfa_packed` or direct entry whose call is another builtin or whose argument is not
  an immediate, and where the heap has no room for `get_module_info/1`'s result.
* The model is not beamrt; what beamrt does is `CUT-RT-EVIDENCE`'s. `monotonic_time/1` answers a constant. The trace
  slot of a raise is written `[]`.
* Nothing arrives in its world, which has one state: no exit signal, no kill.
* The object has no root at a call of compiled code and no saved register (`CutObjectProg`), and no `MakeFun`, `GcAlloc`
  or `BifCmp` call: those rows have no returning witness here.
-/

namespace BeamcProofs.Top.R10.CutObjectReturns

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Verify
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.LoadsImageWitness
open BeamcProofs.Top.CutRtOps (raiseSym bifSym)
open BeamcProofs.Top.ThunkReturnLive
open BeamcProofs.Top.ThunkReturnAll
open BeamcProofs.Top.R10.CutObject
open BeamcProofs.Top.R10.CutObjectLive

set_option maxRecDepth 100000

variable {dataAddr : String → Option (BitVec 64)}

/-! ## The runtime and the model -/

/-- `runtimeR10`, with `monotonic_time` (atom 37) answering `monoOut` and any other builtin `gmiOut`. -/
noncomputable def runtimeR10Ret : Runtime Unit :=
  { runtimeR10 with invokeBif := fun w req =>
      (if req.funAtom = 37 then monoOut (req.args.headD .nil) else gmiOut (req.args.headD .nil), w) }

/-- `get_module_info` is not atom 37, and `monotonic_time` is only atom 37. -/
theorem names_r10 : objR10.atoms[37]? = some "monotonic_time" ∧
    ∀ n, objR10.atoms[n]? = some "monotonic_time" → n = 37 := by
  refine ⟨rfl, fun n h => ?_⟩
  have hlt : n < 40 := by
    obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.mp h
    exact hn
  have all : ∀ n < 40, objR10.atoms[n]? = some "monotonic_time" → n = 37 := by decide +kernel
  exact all n hlt h

theorem retRt_r10 : RetRt objR10 runtimeR10Ret where
  names := rfl
  invoke w req h := by
    have ne : req.funAtom ≠ 37 := by
      intro e
      rw [e, names_r10.1] at h
      exact absurd (Option.some.inj h) (by decide)
    change (if req.funAtom = 37 then _ else _, w) = _
    rw [if_neg ne]
  noNif := fun _ _ _ _ => rfl
  mono w req h := by
    change (if req.funAtom = 37 then _ else _, w) = _
    rw [if_pos (names_r10.2 _ h)]

theorem runtimeR10Ret_agrees : RuntimeAtomsAgree objR10.atoms runtimeR10Ret where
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

theorem oneProcess_r10Ret : runtimeR10Ret.OneProcess := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

noncomputable def abiR10Ret : EventABI X86St Unit := retAbi objR10 672

/-- `modelR10` with every call returning. -/
noncomputable def modelR10Ret : NativeModel X86St Unit :=
  ⟨abiR10Ret, runtimeR10Ret, linkR10, exportBootF0.boot⟩

/-- **`THUNK-RETURN`** on the CUT object, every program it describes, every call site the clause admits. -/
theorem thunkReturn_r10Ret :
    General.ThunkReturnAllX86 (obj := objR10) modelR10Ret bootRetBV noLiterals := by
  intro prog tbl hp c off hrel t ms1 hpc running hc csok pre sep hctx lim hlo hhi _guard inmem _pend _env _al chain enter
  exact ret_thunk liveObj_r10 retRt_r10 prog tbl hp c off hrel t ms1 hpc running hc csok pre sep hctx lim
    hlo hhi (fun h => ⟨(chain h).1, (chain h).2.1⟩) (fun h => (chain h).2.2) inmem enter

/-- Every field of `LoadsImage` at once, on the CUT object, under a runtime that returns from every call. -/
theorem loadsImage_r10Ret :
    General.LoadsImageX86 (obj := objR10) modelR10Ret objR10.funs bootRetBV noLiterals :=
  { coherent := ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h _ => h.elim⟩
    interned := runtimeR10Ret_agrees
    booting := ⟨⟨exportBootF0, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landingR⟩
    marks := ⟨ret_codeQuiet liveObj_r10, ret_landing liveObj_r10 fun _ => rfl, ret_failStopScope, ret_envEndScope⟩
    loads := rfl
    bifTable := linkR10_bifTable
    thunkReturn := thunkReturn_r10Ret
    arrivals := Runtime.OneProcess.arrivalsOk oneProcess_r10Ret
    linkData := NativeModel.LinkData.of_eq fun _ => rfl
    litLoaded := litLoaded_r10
    lambdas := lambdaCode_r10.symm }

theorem fetchCommute_r10Ret : General.FetchCommuteAtBoot (obj := objR10) modelR10Ret :=
  fun _ _ _ _ => Runtime.OneProcess.fetchCommute oneProcess_r10Ret

/-- The model boots `r10:f(a)`, as `modelR10` does. -/
theorem r10_boots_ret : ∃ native, modelR10Ret.boot objR10 callF process0 native := r10_boots

/-! ## Entries at which the runtime returns -/

/-- The aligned words of an entry state: at `rsp` the call's return address, `ctx.stack_limit` (`ctx + 0x10`),
`ctx.x_extra` (`ctx + 0xe8`) at the low end of the reservation, every other word `nil`. -/
def entryWords (ret limit : Nat) (a : Nat) : BitVec 64 :=
  if a = spAt then BitVec.ofNat 64 ret
  else if a = ctxBase + 0x10 then BitVec.ofNat 64 limit
  else if a = ctxBase + 0xe8 then BitVec.ofNat 64 xExtraAt
  else BitVec.ofNat 64 termNil.toNat

/-- The thunk entry of the relocation at `off`: the call's return address on the stack, `rsi`, `rdx` and `r10` as given. -/
noncomputable def entryState (off ret limit : Nat) (rsi rdx r10 : BitVec 64) : X86St :=
  { pc := externPc off,
    r := fun i => if i = 4 then BitVec.ofNat 64 spAt else if i = 6 then rsi else if i = 2 then rdx
      else if i = 10 then r10 else if i = 15 then BitVec.ofNat 64 ctxBase else 0,
    flags := ⟨none, none, none, none, none⟩,
    mem := wordMem (entryWords ret limit) }

/-- Whatever a return writes, it goes to the word at `rsp`: the call's return address. -/
theorem entry_ret {off ret limit : Nat} {rsi rdx r10 : BitVec 64} (small : ret < 2 ^ 64) (v : BitVec 64)
    (ws : List (Sim.MachEv.CtxField × BitVec 64)) : (rtRet (entryState off ret limit rsi rdx r10) v ws).pc = ret := by
  change ((wordMem (entryWords ret limit)).read64 (BitVec.ofNat 64 spAt)).toNat = ret
  have e : (BitVec.ofNat 64 spAt).toNat = spAt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold spAt stackEnd; omega)
  have w : entryWords ret limit spAt = BitVec.ofNat 64 ret := if_pos rfl
  rw [read64_wordMem _ _ (by rw [e]; unfold spAt stackEnd; omega), e, w, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt small

theorem entry_ctx {off ret limit : Nat} {rsi rdx r10 : BitVec 64} (o : Nat) (ho : o < 0x100) (al : o % 8 = 0) :
    (entryState off ret limit rsi rdx r10).mem.read64
      ((entryState off ret limit rsi rdx r10).r 15 + BitVec.ofNat 64 o) = entryWords ret limit (ctxBase + o) := by
  have e : ((entryState off ret limit rsi rdx r10).r 15 + BitVec.ofNat 64 o).toNat = ctxBase + o := by
    change (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 o).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ctxBase]
    omega
  change (wordMem (entryWords ret limit)).read64 _ = _
  rw [read64_wordMem _ _ (by rw [e]; unfold ctxBase; omega), e]

/-- `GrowRoom` at an entry state: the frame's 16 bytes fit between the guard and the limit. -/
theorem entry_room {off ret limit : Nat} {rsi rdx : BitVec 64} (small : limit < 2 ^ 64) :
    GrowRoom (entryState off ret limit rsi rdx (BitVec.ofNat 64 8)) ↔ limitAt + 16 ≤ limit := by
  have hx : ctxAt (entryState off ret limit rsi rdx (BitVec.ofNat 64 8)) .xExtra = BitVec.ofNat 64 xExtraAt := by
    refine (entry_ctx 0xe8 (by decide) (by decide)).trans ?_
    unfold entryWords
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hs : ctxAt (entryState off ret limit rsi rdx (BitVec.ofNat 64 8)) .stackLimit = BitVec.ofNat 64 limit := by
    refine (entry_ctx 0x10 (by decide) (by decide)).trans ?_
    unfold entryWords
    rw [if_neg (by decide), if_pos rfl]
  have hb : growBytes (entryState off ret limit rsi rdx (BitVec.ofNat 64 8)) = 16 := by
    change ((BitVec.ofNat 64 8).toNat + 15) / 16 * 16 = 16
    decide
  unfold GrowRoom
  rw [hx, hs, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by unfold xExtraAt stackBase; omega)]
  unfold limitAt xExtraAt stackBase
  omega

/-- `f/1`'s stack check with 64 KiB of the reservation left. -/
noncomputable def growStateR10 : X86St := entryState 60 64 (stackBase + 65536) 0 0 (BitVec.ofNat 64 8)

/-- The same with the limit at the guard: no room for a frame. -/
noncomputable def fullStateR10 : X86St := entryState 60 64 limitAt 0 0 (BitVec.ofNat 64 8)

/-- `g/1`'s `raise`: class `error` (2), reason `function_clause` (atom 8). -/
noncomputable def raiseCallR10 : X86St := entryState 145 149 limitAt 2 (BitVec.ofNat 64 (encodeAtom 8).toNat) 0

/-- `b/1`'s call: the key of `erlang:monotonic_time/1` (module atom 25, registry id 9; the call site's `mov esi`), `arg`
in `rdx`. -/
noncomputable def monoStateR10 (arg : BitVec 64) : X86St := entryState 201 205 limitAt (BitVec.ofNat 64 9437209) arg 0

theorem at_reloc {off i : Nat} {S : String} {o : U32} (ho : o.val = off)
    (hi : objR10.relocs[i]? = some ⟨o, S, .X86PcRel32, (-4)#i64⟩) {s : X86St} (hpc : s.pc = externPc off) :
    AtSym objR10 S s :=
  ⟨off, hpc, ⟨o, S, .X86PcRel32, (-4)#i64⟩, List.mem_of_getElem? hi, ho, rfl, rfl, rfl⟩

theorem growStateR10_at : AtSym objR10 growSym growStateR10 := at_reloc (i := 0) (o := 60#u32) rfl rfl rfl

theorem fullStateR10_at : AtSym objR10 growSym fullStateR10 := at_reloc (i := 0) (o := 60#u32) rfl rfl rfl

theorem raiseCallR10_at : AtSym objR10 raiseSym raiseCallR10 := at_reloc (i := 2) (o := 145#u32) rfl rfl rfl

theorem key_r10 : directBifKey objR10 9437209 = some (25, 37, 1) := by decide +kernel

theorem monoStateR10_direct {arg : BitVec 64} {v : FullVal} (h : FullRepr emptyView arg v) :
    Direct objR10 (monoStateR10 arg) := by
  refine ⟨?_, (25, 37, v), ?_, rfl, rfl, h⟩
  · exact at_reloc (i := 4) (o := 201#u32) rfl rfl rfl
  · change directBifKey objR10 (BitVec.ofNat 64 9437209).toNat = _
    rw [show (BitVec.ofNat 64 9437209).toNat = 9437209 by decide]
    exact key_r10

/-- **The stack growth returns** to 64. -/
theorem grows_r10 :
    EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret (x86RedsBackend objR10.text)
        objR10.redsSites ⟨growStateR10, ()⟩ [.evGcSafepoint 0] ⟨growRet growStateR10, ()⟩ ∧
      (growRet growStateR10).pc = 64 ∧ ¬ abiR10Ret.failStopAt growStateR10 := by
  have room : GrowRoom growStateR10 :=
    (entry_room (by unfold stackBase; omega)).mpr (by unfold limitAt; omega)
  obtain ⟨edge, goes⟩ := edge_of_grow (dataAddr := dataAddr) (xr := 672) (R := runtimeR10Ret) () growStateR10_at room
  exact ⟨edge, entry_ret (by decide) _ _, goes⟩

/-- **The stack growth without room ends the process**, not the instance. -/
theorem exhausted_r10 : abiR10Ret.envEndAt fullStateR10 () .stackExhausted ∧ ¬ abiR10Ret.failStopAt fullStateR10 := by
  refine ⟨⟨rfl, fullStateR10_at, fun room => ?_⟩, fun h => h.2.2.2.2.2 fullStateR10_at⟩
  have := (entry_room (by unfold limitAt stackBase; omega)).mp room
  omega

/-- **`raise` returns** to 149, where the object has a stack-map row. -/
theorem raiseReturns_r10 :
    EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret (x86RedsBackend objR10.text)
        objR10.redsSites ⟨raiseCallR10, ()⟩ [.evGcSafepoint 0] ⟨raiseRet raiseCallR10, ()⟩ ∧
      (raiseRet raiseCallR10).pc = 149 ∧ (objR10.stackMap 149).isSome = true ∧ ¬ abiR10Ret.failStopAt raiseCallR10 := by
  obtain ⟨edge, goes⟩ := edge_of_raise (dataAddr := dataAddr) (xr := 672) (R := runtimeR10Ret) () raiseCallR10_at
  exact ⟨edge, entry_ret (by decide) _ _, by decide +kernel, goes⟩

/-- **`monotonic_time/1` answers** and returns to 205: on `[]` the reading, on `0` `error:badarg`. -/
theorem mono_r10 {arg : BitVec 64} {v : FullVal} (h : FullRepr emptyView arg v) :
    (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨monoStateR10 arg, ()⟩ out
        ⟨directRet (monoStateR10 arg) (monoOut v), ()⟩) ∧
      (directRet (monoStateR10 arg) (monoOut v)).pc = 205 ∧ ¬ abiR10Ret.failStopAt (monoStateR10 arg) := by
  obtain ⟨edge, goes⟩ := edge_of_direct (dataAddr := dataAddr) liveObj_r10 retRt_r10 () (monoStateR10_direct h)
    (v := v) h
  refine ⟨edge, ?_, goes⟩
  cases monoOut v <;> exact entry_ret (by decide) _ _

/-- `get_module_info/1` answers on `[]` under this model too. -/
theorem gmi_r10 :
    (∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨liveStateR10, ()⟩ out
        ⟨popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult), ()⟩) ∧
      ¬ abiR10Ret.failStopAt liveStateR10 := by
  have hl : Live objR10 liveStateR10 := gmiState_live fullRepr_nil
  have hw : liveStateR10.mem.read64 (x0Addr (liveStateR10.r 15)) = BitVec.ofNat 64 termNil.toNat := gmiState_arg _
  have hout : gmiOut hl.2.2.choose = .returned F0.NestedResult.gmiResult := by
    rw [choose_nil hl hw]; rfl
  obtain ⟨out, edge, goes⟩ := edge_of_live (dataAddr := dataAddr) (xr := 672) (ends := noEnds) retRt_r10.toLiveRt () hl
  rw [hout] at edge
  exact ⟨⟨out, edge_lift edge⟩, goes_lift goes⟩

/-- The yield resumes under this model too. -/
theorem yield_r10 :
    EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨yieldStateR10, ()⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldStateR10, ()⟩ ∧
      ¬ abiR10Ret.failStopAt yieldStateR10 := by
  obtain ⟨edge, goes⟩ := edge_of_yield (dataAddr := dataAddr) (xr := 672) (R := runtimeR10Ret)
    (ends := noEnds) () yieldStateR10_at
  exact ⟨edge_lift edge, goes_lift goes⟩

/-! ## The premises, together -/

/-- **`CUT-WITNESS`, the object under a runtime that returns from each of its thunks**: one model of the object the driver
writes for `r10.beam` with `--certified --cut-switch` satisfies every premise `Stmt.endToEndCut` puts on the runtime,
boots a call the headline covers, and returns to the op after the call from the stack growth (64), from `raise` (149),
from the direct `monotonic_time/1` with a value and with an exception (205), from `apply_mfa_packed` (264) and from the
yield (78). A stack growth without room ends the process there. None of these entries stops the instance. -/
theorem premises_r10_returns :
    (General.LoadsImageX86 (obj := objR10) modelR10Ret objR10.funs bootRetBV noLiterals ∧
      General.FetchCommuteAtBoot (obj := objR10) modelR10Ret ∧
      BootArgs objR10.funs callF.args process0 ∧
      ∃ native, modelR10Ret.boot objR10 callF process0 native) ∧
    (EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret (x86RedsBackend objR10.text)
        objR10.redsSites ⟨growStateR10, ()⟩ [.evGcSafepoint 0] ⟨growRet growStateR10, ()⟩ ∧
      (growRet growStateR10).pc = 64) ∧
    (EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret (x86RedsBackend objR10.text)
        objR10.redsSites ⟨raiseCallR10, ()⟩ [.evGcSafepoint 0] ⟨raiseRet raiseCallR10, ()⟩ ∧
      (raiseRet raiseCallR10).pc = 149) ∧
    ((∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨monoStateR10 (BitVec.ofNat 64 termNil.toNat), ()⟩ out
        ⟨directRet (monoStateR10 (BitVec.ofNat 64 termNil.toNat)) (.returned (.int 7)), ()⟩) ∧
      (directRet (monoStateR10 (BitVec.ofNat 64 termNil.toNat)) (.returned (.int 7))).pc = 205) ∧
    ((∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨monoStateR10 (BitVec.ofNat 64 (encodeSmall 0).toNat), ()⟩ out
        ⟨directRet (monoStateR10 (BitVec.ofNat 64 (encodeSmall 0).toNat)) (.raised badargExc), ()⟩) ∧
      (directRet (monoStateR10 (BitVec.ofNat 64 (encodeSmall 0).toNat)) (.raised badargExc)).pc = 205) ∧
    ((∃ out, EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨liveStateR10, ()⟩ out
        ⟨popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult), ()⟩) ∧
      (popRet 672 liveStateR10 (.returned F0.NestedResult.gmiResult)).pc = 264) ∧
    (EventEdge (x86LTSR objR10.text objR10.relocs dataAddr) abiR10Ret runtimeR10Ret
        (x86RedsBackend objR10.text) objR10.redsSites ⟨yieldStateR10, ()⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldStateR10, ()⟩ ∧
      (yieldRet yieldStateR10).pc = 78) ∧
    abiR10Ret.envEndAt fullStateR10 () .stackExhausted ∧
    ∀ s ∈ [growStateR10, fullStateR10, raiseCallR10, monoStateR10 (BitVec.ofNat 64 termNil.toNat),
      monoStateR10 (BitVec.ofNat 64 (encodeSmall 0).toNat), liveStateR10, yieldStateR10],
      ¬ abiR10Ret.failStopAt s := by
  obtain ⟨e1, p1, f1⟩ := grows_r10 (dataAddr := dataAddr)
  obtain ⟨x2, f2⟩ := exhausted_r10
  obtain ⟨e3, p3, -, f3⟩ := raiseReturns_r10 (dataAddr := dataAddr)
  obtain ⟨e4, p4, f4⟩ := mono_r10 (dataAddr := dataAddr) fullRepr_nil
  obtain ⟨e5, p5, f5⟩ := mono_r10 (dataAddr := dataAddr) (v := .int 0)
    (fullRepr_small (by unfold IsFixnum fixMin fixMax; norm_num))
  obtain ⟨e6, f6⟩ := gmi_r10 (dataAddr := dataAddr)
  obtain ⟨e7, f7⟩ := yield_r10 (dataAddr := dataAddr)
  have p7 := (yields_r10 (dataAddr := dataAddr)).2.1
  refine ⟨⟨loadsImage_r10Ret, fetchCommute_r10Ret, callF_covered, r10_boots_ret⟩, ⟨e1, p1⟩, ⟨e3, p3⟩, ⟨e4, p4⟩,
    ⟨e5, p5⟩, ⟨e6, (gmiState_next _ _).1⟩, ⟨e7, p7⟩, x2, fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [f1, f2, f3, f4, f5, f6, f7]

end BeamcProofs.Top.R10.CutObjectReturns
