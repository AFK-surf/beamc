import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.CertifiedRtCalls
import BeamcProofs.Top.NativeOpFactsInstX86

/-!
# `CUTCTX-LINK`: the linked program's facts the cut walk does not check (V5)

The cut walk (`CertCheck/CutContract`, `CutInvStep`) takes two facts about the linked program that
the per-function checker `check_mach` does not establish; the composition layer gives them where
`CutCtx` is built for the compiled function `g` of a certified object `obj`, with `X.prog` / `X.tbl`
the program and table `ProgOfImage` binds and `X.m` the module column of `obj.funcs` at `g`:

* `CutCtx.LinkOk.modm` (`linkOk_of_image`): the compiled function's defining module is the cut's
  module. It is `ProgOfImage.modAtom` at `g`. Relating that column to the source function's module
  atom (the src side's `currentModule`) is the separate row `CUTCTX-MODCOL`.
* `Hop.bifKey` (`bifKey_of_noBifDirect`): no op of a certified x86-64 object calls the direct-BIF
  thunk (`calleeAt_ne_bifDirect`), so the field's premise
  `X.tbl.calleeAt X.prog σt.func σt.m.pc = some (.thunk .bifDirect)` never holds. A `CallFunc` to the
  thunk's reserved id is a `call rel32` relocated against `beamrt_call_bif_direct` (`X86OpFacts`
  `thunkCallAt`); the certified validator accepts a relocation only against a symbol the object
  defines that is no thunk's name (`verify_certified_noThunkNames`) or a certified runtime callee
  (`verify_certified_relocs`, `CERTIFIED_RT_THUNKS`), and `beamrt_call_bif_direct` is neither.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutCtxLink

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open beamc_core
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Top.OpFactsX86Cert
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)

/-! ## `modm` -/

/-- **`CutCtx.LinkOk` for a cut built from the image** (`CUTCTX-LINK`, `modm`): the program `X.prog`
the object describes (`ProgOfImage`) gives the compiled function `X.func` the module of its
`obj.funcs` row, which the construction site takes as `X.m`. -/
theorem linkOk_of_image {W : Type} {X : CutCtx W} {arch : Arch} {obj : Image} {literals : Spec.Mem}
    {bootRet : BitVec 64} (img : ProgOfImage arch obj literals bootRet X.prog X.tbl)
    (hm : X.m = ((obj.funcs[X.func]?).map (·.2.1)).getD 0) : X.LinkOk :=
  ⟨(img.modAtom X.func).trans hm.symm⟩

/-! ## The direct-BIF thunk is not called by a certified object -/

/-- The bytes of `beamrt_call_bif_direct`. -/
def bifDirectBytes : List Std.U8 := beamc_core.utf8Bytes "beamrt_call_bif_direct"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `beamrt_call_bif_direct` is no certified runtime callee's symbol (`CERTIFIED_RT_THUNKS`). -/
theorem bifDirect_not_certified {nm : Str} (h : nm.val = bifDirectBytes) : ¬ CertifiedRtName nm := by
  rintro ⟨i, nt, id, symbol, hnt, hid, hsym, hval⟩
  rw [h] at hval
  unfold Array.index_usize encode.verify.CERTIFIED_RT_THUNKS at hnt
  have cases3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
    by_contra c
    have e : 3 ≤ i.val := by omega
    have none3 : ([abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.Raise,
        abi_names.native_thunk.NativeThunk.ApplyMfaPacked] : List _)[i.val]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [Array.make, none3] at hnt
  rcases cases3 with e | e | e <;>
  · simp [Array.make, e] at hnt
    subst hnt
    unfold abi_names.native_thunk.NativeThunk.func_id at hid
    rw [thunk_first_func_id] at hid
    simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
      rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, lift, IScalar.hcast_val_eq] at hid
    subst hid
    unfold abi_names.native_thunk.NativeThunk.func_symbol at hsym
    rw [thunk_first_func_id] at hsym
    simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
      UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption] at hsym
    subst hsym
    revert hval
    decide +kernel

set_option maxRecDepth 20000 in
/-- The literal's `str` bytes are its UTF-8 bytes. -/
theorem bifDirect_toStr_val : (toStr "beamrt_call_bif_direct").val = bifDirectBytes := by
  decide +kernel

/-- A Rust `str` literal's text is the literal (as `CertifiedRtCalls`). -/
private theorem strText_toStr' (s : String) (h : s.toByteArray.size ≤ U32.max) :
    beamc_core.strText (toStr s h) = s := by
  unfold beamc_core.strText beamc_core.bytesOf toStr
  rw [Slice.from_val, List.map_map]
  have e : ∀ l : List UInt8, ∀ f : UInt8 → U8, (∀ x, (f x).val = x.toNat) →
      (⟨(l.map ((fun b : U8 => UInt8.ofNat b.val) ∘ f)).toArray⟩ : ByteArray) = ⟨l.toArray⟩ := by
    intro l f hf
    congr 2
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro x _
    simp [hf x]
  have back : ∀ bs : ByteArray, (⟨bs.toList.toArray⟩ : ByteArray) = bs := by
    intro bs
    rw [BeamcProofs.Lift.AtomTable.bytes_toList]
  rw [e _ _ (fun x => rfl), back]
  unfold String.fromUTF8?
  rw [dite_cond_eq_true (eq_true s.isValidUTF8)]
  cases s
  rfl

/-- The thunk's `String` symbol at the instance (`x86CalleeSym`) is `beamrt_call_bif_direct`. -/
theorem x86CalleeSym_bifDirect : x86CalleeSym (.thunk .bifDirect) = "beamrt_call_bif_direct" := by
  have hS : abi_names.native_thunk.thunk_symbol (thunkIdOf .bifDirect) =
      .ok (some "beamrt_call_bif_direct") := by
    unfold abi_names.native_thunk.thunk_symbol
    rw [func_symbol_bifDirect]
    simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from, strText_toStr']
  exact symOfId_eq hS

/-- **No relocation of a certified run's object names `beamrt_call_bif_direct`.** -/
theorem certified_noBifDirectReloc {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∀ r ∈ img.relocs, r.symbol ≠ x86CalleeSym (.thunk .bifDirect) := by
  intro r hr hsym
  obtain ⟨eR, -, e1, -, -, final, hfin, himg⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, hrel, -, hsyms, -, -, -, -, -, -⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  subst himg
  have hr' : r ∈ out.relocs.val := by
    have : r ∈ final.relocs.val := hr
    rwa [hrel] at this
  have modeled := verify_certified_relocs st.mach out w _ hv r (List.mem_append_left _ hr')
  have noThunk := verify_certified_noThunkNames st.mach out w _ hv
  rw [x86CalleeSym_bifDirect] at hsym
  have hbytes : beamc_core.utf8Bytes r.symbol = bifDirectBytes := by
    rw [hsym]; rfl
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    have e : bifDirectBytes.length = 22 := by decide +kernel
    rw [hbytes, e]; scalar_tac
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = bifDirectBytes := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hbytes]
  rcases modeled nm hnm with ⟨s, hs, n, hn, hnv⟩ | cert
  · exact noThunk s hs n hn (thunkIdOf .bifDirect) _ func_symbol_bifDirect
      (by rw [bifDirect_toStr_val, hnv, nmVal])
  · exact bifDirect_not_certified nmVal cert

/-- **No op of a certified x86-64 object calls the direct-BIF thunk**, for the program and op facts
of its instance (`X86OpFacts` with the table `reservedThunk` and the symbols `x86CalleeSym`). -/
theorem calleeAt_ne_bifDirect {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img)
    {costs : Nat → Option Nat} {mabi : Abi} {prog : Prog} {ret : Nat} {mask : Nat → Nat}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (F : X86OpFacts img.text img.relocs costs mabi prog ret mask reservedThunk x86CalleeSym envOk
      symName xsym)
    {tbl : AbiTable W} (hth : tbl.thunkOf = reservedThunk) :
    ∀ f pc, tbl.calleeAt prog f pc ≠ some (.thunk .bifDirect) := by
  intro f pc hc
  unfold AbiTable.calleeAt at hc
  split at hc
  · cases hc
  · cases hc
  · rename_i g n hop
    rw [hth] at hc
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨kk, hkk, e⟩ := hc
    cases e
    obtain ⟨d, -, ⟨r, hr, -, hsym, -, -⟩, -, -⟩ := F.thunkCallAt f pc g n .bifDirect hop hkk
    exact certified_noBifDirectReloc run r hr hsym
  · cases hc

/-- **`Hop.bifKey` from the table** (`CUTCTX-LINK`, BIF-key half): when no op of `X.prog` calls the
direct-BIF thunk through `X.tbl` (`calleeAt_ne_bifDirect` on a certified object), the field's
premise never holds. -/
theorem bifKey_of_noBifDirect {W : Type} {X : CutCtx W}
    (no : ∀ f pc, X.tbl.calleeAt X.prog f pc ≠ some (.thunk .bifDirect))
    {σt : BeamcProofs.Sim.MachEv.State W} {s : opt_verify.seg.Segment}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} :
    ∀ (stp : opt_verify.seg.SymStep) (op : Std.U32) (imm : alloc.vec.Vec Std.U64)
      (args : alloc.vec.Vec Std.U32) roots,
      s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Barrier op imm args roots →
      op = certcheck_mach.path_check.B_CALL_BIF →
      X.tbl.calleeAt X.prog σt.func σt.m.pc = some (.thunk .bifDirect) →
      ∃ ma fa : Std.U64, imm.val = [ma, fa] ∧
        X.prog.bifOfKey (X.arch.arg σt.m 1).toNat = some (ma.val, fa.val, args.val.length) := by
  intro _ _ _ _ _ _ _ _ hc
  exact absurd hc (no _ _)

end BeamcProofs.Top.CutCtxLink
