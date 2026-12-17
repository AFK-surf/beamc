import BeamcProofs.Top.CertifiedRelocs
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.NativeFinish

/-!
# No call site of a certified program calls `CallRt BifCmp` (G4-try)

`certified_noCmp`: in an instance of a certified x86-64 run, no op of the selected program is a
`CallRt BifCmp`, so no call site's callee is `.rt .BifCmp` (the `noCmp` premise of
`chainHere_of_chainHereF`). A program fact, not a fact of the machine model: the encoder lowers
`CallRt BifCmp` to a call relocated against `beamrt_bif_cmp_thunk` (E4 `layout_rtCall_certified`);
the certified validator refuses a relocation that names neither a defined symbol nor a certified
runtime callee (E1, CERT-RT-RELOCS, `verify_certified_relocs`), refuses a defined symbol named like
a runtime thunk (`verify_certified_noThunkNames`), and `beamrt_bif_cmp_thunk` is not the symbol of
`Yield`, `Raise` or `ApplyMfaPacked` (`CERTIFIED_RT_THUNKS`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A Rust `str` literal's text is the literal. -/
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

/-- The bytes of `beamrt_bif_cmp_thunk`. -/
def bifCmpBytes : List Std.U8 := beamc_core.utf8Bytes "beamrt_bif_cmp_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt BifCmp` calls `func_id BifCmp`, whose symbol is `beamrt_bif_cmp_thunk`. -/
theorem bifCmp_symbol {sp : Std.U32} {g : Std.U32} {S : String}
    (call : encode.thunk_calls.runtime_call .BifCmp sp = ok (.CallFunc g sp))
    (sym : abi_names.native_thunk.thunk_symbol g = ok (some S)) :
    S = "beamrt_bif_cmp_thunk" ∧
      abi_names.native_thunk.NativeThunk.func_symbol g =
        ok (some (toStr "beamrt_bif_cmp_thunk")) := by
  unfold encode.thunk_calls.runtime_call abi_names.native_thunk.NativeThunk.from_rt
    encode.thunk_calls.thunk_call at call
  simp only [bind_ok] at call
  obtain ⟨id, hid, call⟩ := (bind_eq_ok _ _ _).mp call
  obtain rfl : id = g := by
    have := Result.ok_injective call
    cases this; rfl
  unfold abi_names.native_thunk.NativeThunk.func_id at hid
  rw [thunk_first_func_id] at hid
  simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
    rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    Result.ofOption, lift, IScalar.hcast_val_eq] at hid
  have hg : id.val = 4294967285 := by rw [← hid]; rfl
  obtain rfl : id = 4294967285#u32 := UScalar.eq_of_val_eq (by rw [hg]; rfl)
  have fs : abi_names.native_thunk.NativeThunk.func_symbol 4294967285#u32 =
      ok (some (toStr "beamrt_bif_cmp_thunk")) := by
    unfold abi_names.native_thunk.NativeThunk.func_symbol
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
      UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption]
  refine ⟨?_, fs⟩
  unfold abi_names.native_thunk.thunk_symbol at sym
  rw [fs] at sym
  simp only [bind_ok, alloc.string.String.Insts.CoreConvertFromShared0Str.from] at sym
  obtain rfl := (Option.some.inj (Result.ok_injective sym)).symm
  exact strText_toStr' _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `beamrt_bif_cmp_thunk` is no certified runtime callee's symbol. -/
theorem bifCmp_not_certified {nm : Str} (h : nm.val = bifCmpBytes) : ¬ CertifiedRtName nm := by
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
theorem bifCmp_toStr_val : (toStr "beamrt_bif_cmp_thunk").val = bifCmpBytes := by
  decide +kernel

/-- **No op of a certified x86-64 program is `CallRt BifCmp`.** -/
theorem certified_no_bifCmp_op {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∀ (g k : Nat) (sp : Std.U32), g < st.mach.functions.val.length →
      (BeamcProofs.Sim.fnOps st.mach g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .BifCmp sp) := by
  intro g k sp hg hop
  obtain ⟨eR, -, e1, -, -, final, hfin, -⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, -, -, -, -, -, -, -, -, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  obtain ⟨g', S, call, sym, -, ⟨r, hr, -, hrs, -, -⟩, -⟩ :=
    EncInX86.layout_rtCall_certified ht hv g hg k .BifCmp sp hop
  obtain ⟨rfl, fs⟩ := bifCmp_symbol call sym
  have modeled := verify_certified_relocs st.mach out w _ hv r (List.mem_append_left _ hr)
  have noThunk := verify_certified_noThunkNames st.mach out w _ hv
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    have e : (beamc_core.utf8Bytes "beamrt_bif_cmp_thunk").length = 20 := by decide +kernel
    rw [hrs, e]; scalar_tac
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = bifCmpBytes := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hrs]; rfl
  rcases modeled nm hnm with ⟨s, hs, n, hn, hnv⟩ | cert
  · exact noThunk s hs n hn g' _ fs (by rw [bifCmp_toStr_val, hnv, nmVal])
  · exact bifCmp_not_certified nmVal cert

/-- **No call site of a certified x86-64 program calls `CallRt BifCmp`** (the `noCmp` premise of
`chainHere_of_chainHereF`, in K2's instance). -/
theorem certified_noCmp {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i) :
    ∀ g k, (i.tbl W).calleeAt i.prog g k ≠ some (.rt .BifCmp) := by
  intro g k hc
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i s sp hop
    obtain rfl : s = .BifCmp := by cases hc; rfl
    have hop' : (i.prog.funcs[g]?).bind (·[k]?) = some (.CallRt .BifCmp sp) := hop
    rw [inst.funcs] at hop'
    obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
    have hg : g < st.mach.functions.val.length := by
      have := (List.getElem?_eq_some_iff.mp hops).1
      simpa using this
    refine certified_no_bifCmp_op run g k sp hg ?_
    unfold BeamcProofs.Sim.fnOps
    rw [hops]
    exact hk
  · cases hc
  · rename_i hfun
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨_, _, e⟩ := hc
    cases e
  · cases hc

/-! ## No `CallRt ApplyFun` (`call_fun`) in a certified program

The same argument for `beamrt_apply_fun_thunk`, the resolver of `call_fun` / `apply(Fun, As)`
(`sel_dyn_call` / `sel_dyn_tail`): it is not one of `CERTIFIED_RT_THUNKS`, so a certified
program has no `CallRt ApplyFun` op (a program containing `call_fun` is refused at the
relocation gate). -/

/-- The bytes of `beamrt_apply_fun_thunk`. -/
def applyFunBytes : List Std.U8 := beamc_core.utf8Bytes "beamrt_apply_fun_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt ApplyFun` calls `func_id BifCmp`, whose symbol is `beamrt_apply_fun_thunk`. -/
theorem applyFun_symbol {sp : Std.U32} {g : Std.U32} {S : String}
    (call : encode.thunk_calls.runtime_call .ApplyFun sp = ok (.CallFunc g sp))
    (sym : abi_names.native_thunk.thunk_symbol g = ok (some S)) :
    S = "beamrt_apply_fun_thunk" ∧
      abi_names.native_thunk.NativeThunk.func_symbol g =
        ok (some (toStr "beamrt_apply_fun_thunk")) := by
  unfold encode.thunk_calls.runtime_call abi_names.native_thunk.NativeThunk.from_rt
    encode.thunk_calls.thunk_call at call
  simp only [bind_ok] at call
  obtain ⟨id, hid, call⟩ := (bind_eq_ok _ _ _).mp call
  obtain rfl : id = g := by
    have := Result.ok_injective call
    cases this; rfl
  unfold abi_names.native_thunk.NativeThunk.func_id at hid
  rw [thunk_first_func_id] at hid
  simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
    rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    Result.ofOption, lift, IScalar.hcast_val_eq] at hid
  have hg : id.val = 4294967286 := by rw [← hid]; rfl
  obtain rfl : id = 4294967286#u32 := UScalar.eq_of_val_eq (by rw [hg]; rfl)
  have fs : abi_names.native_thunk.NativeThunk.func_symbol 4294967286#u32 =
      ok (some (toStr "beamrt_apply_fun_thunk")) := by
    unfold abi_names.native_thunk.NativeThunk.func_symbol
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
      UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption]
  refine ⟨?_, fs⟩
  unfold abi_names.native_thunk.thunk_symbol at sym
  rw [fs] at sym
  simp only [bind_ok, alloc.string.String.Insts.CoreConvertFromShared0Str.from] at sym
  obtain rfl := (Option.some.inj (Result.ok_injective sym)).symm
  exact strText_toStr' _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `beamrt_apply_fun_thunk` is no certified runtime callee's symbol. -/
theorem applyFun_not_certified {nm : Str} (h : nm.val = applyFunBytes) : ¬ CertifiedRtName nm := by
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
theorem applyFun_toStr_val : (toStr "beamrt_apply_fun_thunk").val = applyFunBytes := by
  decide +kernel

/-- **No op of a certified x86-64 program is `CallRt ApplyFun`.** -/
theorem certified_no_applyFun_op {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∀ (g k : Nat) (sp : Std.U32), g < st.mach.functions.val.length →
      (BeamcProofs.Sim.fnOps st.mach g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .ApplyFun sp) := by
  intro g k sp hg hop
  obtain ⟨eR, -, e1, -, -, final, hfin, -⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, -, -, -, -, -, -, -, -, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  obtain ⟨g', S, call, sym, -, ⟨r, hr, -, hrs, -, -⟩, -⟩ :=
    EncInX86.layout_rtCall_certified ht hv g hg k .ApplyFun sp hop
  obtain ⟨rfl, fs⟩ := applyFun_symbol call sym
  have modeled := verify_certified_relocs st.mach out w _ hv r (List.mem_append_left _ hr)
  have noThunk := verify_certified_noThunkNames st.mach out w _ hv
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    have e : (beamc_core.utf8Bytes "beamrt_apply_fun_thunk").length = 22 := by decide +kernel
    rw [hrs, e]; scalar_tac
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = applyFunBytes := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hrs]; rfl
  rcases modeled nm hnm with ⟨s, hs, n, hn, hnv⟩ | cert
  · exact noThunk s hs n hn g' _ fs (by rw [applyFun_toStr_val, hnv, nmVal])
  · exact applyFun_not_certified nmVal cert

/-- **No call site of a certified x86-64 program calls `CallRt ApplyFun`** (the relocation gate:
`ApplyFun` is not a certified runtime callee, so no certified program calls a fun value). -/
theorem certified_noApplyFun {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i) :
    ∀ g k, (i.tbl W).calleeAt i.prog g k ≠ some (.rt .ApplyFun) := by
  intro g k hc
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i s sp hop
    obtain rfl : s = .ApplyFun := by cases hc; rfl
    have hop' : (i.prog.funcs[g]?).bind (·[k]?) = some (.CallRt .ApplyFun sp) := hop
    rw [inst.funcs] at hop'
    obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
    have hg : g < st.mach.functions.val.length := by
      have := (List.getElem?_eq_some_iff.mp hops).1
      simpa using this
    refine certified_no_applyFun_op run g k sp hg ?_
    unfold BeamcProofs.Sim.fnOps
    rw [hops]
    exact hk
  · cases hc
  · rename_i hfun
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨_, _, e⟩ := hc
    cases e
  · cases hc

end BeamcProofs.Top
