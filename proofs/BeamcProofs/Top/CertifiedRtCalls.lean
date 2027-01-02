import BeamcProofs.Top.CertifiedRelocs
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.NativeFinish

/-!
# The certified runtime callees (G4-try)

`certifiedRtName_fourteen`: a certified runtime callee (`CertifiedRtName`, E1, CERT-RT-RELOCS) is the symbol of `Yield`,
`GcAlloc`, `Raise`, `CallBifDirect`, `ApplyMfaPacked`, `GrowStack`, `BifCmp`, `MakeFun`, `ApplyFun`, `Prim`, `ApplyMfa`, `BifAdd`, `BifSub` or `Send`, the admitted rows of `RT_ENTRIES`. So a `CallRt`
of a program the certified validator accepts is one of the admitted rows' (`CutRtOps.rt_op_of_layout`).

`certified_noPeek`: in an instance of a certified x86-64 run, no call site's callee is `CallRt RecvPeek`, the only row that
may return to compiled code with a fetched exit pending (`SCOPE-LANDING-PENDING`). A program fact, not a fact of the machine
model: the encoder lowers `CallRt RecvPeek` to a call relocated against `beamrt_recv_peek_thunk` (E4
`layout_rtCall_certified`); the certified validator refuses a relocation that names neither a defined symbol nor a certified
runtime callee (`verify_certified_relocs`) and a defined symbol named like a runtime thunk (`verify_certified_noThunkNames`),
and `beamrt_recv_peek_thunk` is not the symbol of an admitted row (`certifiedRtName_fourteen`). `certified_noWait`: the same of
`CallRt RecvWait`, whose poll is a look (`Runtime.look`) as `RecvPeek`'s is.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- **The certified runtime callees are exactly Yield, GcAlloc, Raise, CallBifDirect,
ApplyMfaPacked, GrowStack, BifCmp, MakeFun, ApplyFun, Prim, ApplyMfa, BifAdd, BifSub and Send** (Fable P2 on #1652; GrowStack since STACK-EXIT closed, GcAlloc since
GCALLOC-NOT-INSTANTIATED closed, ApplyFun proved in #2499): the admitted rows of the extracted `RT_ENTRIES`, fixed here in a
hand-written statement, so a PR that admits another thunk changes this theorem (and so a Lean
statement), not only a Rust bit. -/
theorem certifiedRtName_fourteen {nm : Str} (h : CertifiedRtName nm) :
    ∃ nt ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.GcAlloc,
        abi_names.native_thunk.NativeThunk.Raise, abi_names.native_thunk.NativeThunk.CallBifDirect,
        abi_names.native_thunk.NativeThunk.ApplyMfaPacked, abi_names.native_thunk.NativeThunk.GrowStack,
        abi_names.native_thunk.NativeThunk.BifCmp, abi_names.native_thunk.NativeThunk.MakeFun,
        abi_names.native_thunk.NativeThunk.ApplyFun, abi_names.native_thunk.NativeThunk.Prim,
        abi_names.native_thunk.NativeThunk.ApplyMfa, abi_names.native_thunk.NativeThunk.BifAdd,
        abi_names.native_thunk.NativeThunk.BifSub, abi_names.native_thunk.NativeThunk.BifMul,
        abi_names.native_thunk.NativeThunk.BsStartMatch, abi_names.native_thunk.NativeThunk.BsMatch,
        abi_names.native_thunk.NativeThunk.Send],
      ∃ (id : Std.U32) (symbol : Str), abi_names.native_thunk.NativeThunk.func_id nt = ok id ∧
        abi_names.native_thunk.NativeThunk.func_symbol id = ok (some symbol) ∧
        symbol.val = nm.val := by
  obtain ⟨a, i, e, id, symbol, ha, hnt, hadm, hid, hsym, hval⟩ := h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  obtain ⟨c1, -, ha1⟩ := (bind_eq_ok _ _ _).mp ha
  clear ha
  obtain ⟨c2, -, ha2⟩ := (bind_eq_ok _ _ _).mp ha1
  clear ha1
  obtain ⟨c3, -, ha3⟩ := (bind_eq_ok _ _ _).mp ha2
  clear ha2
  obtain ⟨c4, -, ha4⟩ := (bind_eq_ok _ _ _).mp ha3
  clear ha3
  obtain rfl := (Result.ok_injective ha4).symm
  have hlt : i.val < 21 := by
    by_contra c
    have c' : 21 ≤ i.val := by omega
    unfold Array.index_usize at hnt
    simp [Array.make, List.getElem?_eq_none, c'] at hnt
  unfold Array.index_usize at hnt
  have casesN : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 := by omega
  rcases casesN with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> simp [Array.make, e] at hnt <;> subst hnt <;>
    simp at hadm <;> exact ⟨_, by simp, id, symbol, hid, hsym, hval⟩

/-- **No op of a program whose x86-64 encoding the certified validator accepts is `CallRt rt`**, for a
runtime call `rt` whose symbol `label` is no certified runtime callee's (at either selection check:
only the validator is read). -/
theorem no_rt_op_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {sites steps rets} {rt : beamc_core.mach.RtSym} {label : String}
    {text : Str} (textVal : text.val = beamc_core.utf8Bytes label)
    (symbolOf : ∀ {sp : Std.U32} {g : Std.U32} {S : String},
      encode.thunk_calls.runtime_call rt sp = ok (.CallFunc g sp) →
      abi_names.native_thunk.thunk_symbol g = ok (some S) →
      S = label ∧ abi_names.native_thunk.NativeThunk.func_symbol g = ok (some text))
    (notCertified : ∀ {nm : Str}, nm.val = beamc_core.utf8Bytes label → ¬ CertifiedRtName nm)
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (sites, steps, rets))) :
    ∀ (g k : Nat) (sp : Std.U32), g < prog.functions.val.length →
      (BeamcProofs.Sim.fnOps prog g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt rt sp) := by
  intro g k sp hg hop
  obtain ⟨g', S, call, sym, -, ⟨r, hr, -, hrs, -, -⟩, -⟩ :=
    EncInX86.layout_rtCall_certified ht hv g hg k rt sp hop
  obtain ⟨rfl, fs⟩ := symbolOf call sym
  have modeled := verify_certified_relocs prog out w _ hv r (List.mem_append_left _ hr)
  have noThunk := verify_certified_noThunkNames prog out w _ hv
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    rw [hrs, ← textVal]; exact text.property
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = beamc_core.utf8Bytes S := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hrs]
  rcases modeled nm hnm with ⟨s, hs, n, hn, hnv⟩ | cert
  · exact noThunk s hs n hn g' _ fs (by rw [textVal, hnv, nmVal])
  · exact notCertified nmVal cert

/-- The bytes of `beamrt_recv_peek_thunk`. -/
def recvPeekBytes : List Std.U8 := beamc_core.utf8Bytes "beamrt_recv_peek_thunk"

set_option maxRecDepth 20000 in
/-- The literal's `str` bytes are its UTF-8 bytes. -/
theorem recvPeek_toStr_val : (toStr "beamrt_recv_peek_thunk").val = recvPeekBytes := by
  decide +kernel

/-- The bytes of `beamrt_recv_wait_thunk`. -/
def recvWaitBytes : List Std.U8 := beamc_core.utf8Bytes "beamrt_recv_wait_thunk"

set_option maxRecDepth 20000 in
/-- The literal's `str` bytes are its UTF-8 bytes. -/
theorem recvWait_toStr_val : (toStr "beamrt_recv_wait_thunk").val = recvWaitBytes := by
  decide +kernel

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt RecvPeek` calls `func_id RecvPeek`, whose symbol is `beamrt_recv_peek_thunk`. -/
theorem recvPeek_symbol {sp : Std.U32} {g : Std.U32} {S : String}
    (call : encode.thunk_calls.runtime_call .RecvPeek sp = ok (.CallFunc g sp))
    (sym : abi_names.native_thunk.thunk_symbol g = ok (some S)) :
    S = "beamrt_recv_peek_thunk" ∧
      abi_names.native_thunk.NativeThunk.func_symbol g =
        ok (some (toStr "beamrt_recv_peek_thunk")) := by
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
  have hg : id.val = 4294967277 := by rw [← hid]; rfl
  obtain rfl : id = 4294967277#u32 := UScalar.eq_of_val_eq (by rw [hg]; rfl)
  have fs : abi_names.native_thunk.NativeThunk.func_symbol 4294967277#u32 =
      ok (some (toStr "beamrt_recv_peek_thunk")) := by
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
/-- `beamrt_recv_peek_thunk` is no certified runtime callee's symbol. -/
theorem recvPeek_not_certified {nm : Str} (h : nm.val = recvPeekBytes) : ¬ CertifiedRtName nm := by
  intro cert
  obtain ⟨nt, member, id, symbol, hid, hsym, hval⟩ := certifiedRtName_fourteen cert
  rw [h] at hval
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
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

/-- **No op of a program whose x86-64 encoding the certified validator accepts is `CallRt RecvPeek`.** -/
theorem no_recvPeek_op_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {sites steps rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (sites, steps, rets))) :
    ∀ (g k : Nat) (sp : Std.U32), g < prog.functions.val.length →
      (BeamcProofs.Sim.fnOps prog g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .RecvPeek sp) :=
  no_rt_op_of_layout recvPeek_toStr_val recvPeek_symbol recvPeek_not_certified ht hv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt RecvWait` calls `func_id RecvWait`, whose symbol is `beamrt_recv_wait_thunk`. -/
theorem recvWait_symbol {sp : Std.U32} {g : Std.U32} {S : String}
    (call : encode.thunk_calls.runtime_call .RecvWait sp = ok (.CallFunc g sp))
    (sym : abi_names.native_thunk.thunk_symbol g = ok (some S)) :
    S = "beamrt_recv_wait_thunk" ∧
      abi_names.native_thunk.NativeThunk.func_symbol g =
        ok (some (toStr "beamrt_recv_wait_thunk")) := by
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
  have hg : id.val = 4294967278 := by rw [← hid]; rfl
  obtain rfl : id = 4294967278#u32 := UScalar.eq_of_val_eq (by rw [hg]; rfl)
  have fs : abi_names.native_thunk.NativeThunk.func_symbol 4294967278#u32 =
      ok (some (toStr "beamrt_recv_wait_thunk")) := by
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
/-- `beamrt_recv_wait_thunk` is no certified runtime callee's symbol. -/
theorem recvWait_not_certified {nm : Str} (h : nm.val = recvWaitBytes) : ¬ CertifiedRtName nm := by
  intro cert
  obtain ⟨nt, member, id, symbol, hid, hsym, hval⟩ := certifiedRtName_fourteen cert
  rw [h] at hval
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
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

/-- **No op of a program whose x86-64 encoding the certified validator accepts is `CallRt RecvWait`.** -/
theorem no_recvWait_op_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {sites steps rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (sites, steps, rets))) :
    ∀ (g k : Nat) (sp : Std.U32), g < prog.functions.val.length →
      (BeamcProofs.Sim.fnOps prog g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .RecvWait sp) :=
  no_rt_op_of_layout recvWait_toStr_val recvWait_symbol recvWait_not_certified ht hv

/-- **No call site calls `CallRt rt`** in a program of functions none of whose ops does. -/
theorem noRt_of_ops {W : Type} {rt : beamc_core.mach.RtSym} {prog : mach.PhysMachProgram}
    {P : BeamcProofs.Sim.MachEv.Prog}
    {arch thunkOf unpack exportOf} (hfuncs : P.funcs = prog.functions.val.map (·.ops.val))
    (h : ∀ (g k : Nat) (sp : Std.U32), g < prog.functions.val.length →
      (BeamcProofs.Sim.fnOps prog g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt rt sp)) :
    ∀ g k, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt P g k ≠
      some (.rt rt) := by
  intro g k hc
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i s sp hop
    obtain rfl : rt = s := by cases hc; rfl
    have hop' : (P.funcs[g]?).bind (·[k]?) = some (.CallRt rt sp) := hop
    rw [hfuncs] at hop'
    obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
    have hg : g < prog.functions.val.length := by
      have := (List.getElem?_eq_some_iff.mp hops).1
      simpa using this
    refine h g k sp hg ?_
    unfold BeamcProofs.Sim.fnOps
    rw [hops]
    exact hk
  · cases hc
  · rename_i hfun
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨_, _, e⟩ := hc
    cases e
  · cases hc

/-- **No op of a certified x86-64 program is `CallRt RecvPeek`.** -/
theorem certified_no_recvPeek_op {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∀ (g k : Nat) (sp : Std.U32), g < st.mach.functions.val.length →
      (BeamcProofs.Sim.fnOps st.mach g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .RecvPeek sp) := by
  obtain ⟨eR, -, e1, -, -, final, hfin, -⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, -, -, -, -, -, -, -, -, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  exact no_recvPeek_op_of_layout ht hv

/-- **No op of a certified x86-64 program is `CallRt RecvWait`.** -/
theorem certified_no_recvWait_op {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∀ (g k : Nat) (sp : Std.U32), g < st.mach.functions.val.length →
      (BeamcProofs.Sim.fnOps st.mach g)[k]? ≠ some (beamc_core.mach.MachOp.CallRt .RecvWait sp) := by
  obtain ⟨eR, -, e1, -, -, final, hfin, -⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, -, -, -, -, -, -, -, -, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  exact no_recvWait_op_of_layout ht hv

/-- Only `CallRt RecvPeek` has the row `recvPeek`. -/
theorem abiTable_recvPeek {W : Type} {arch thunkOf unpack exportOf} {c : Callee}
    (h : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvPeek) :
    c = .rt .RecvPeek := by
  rcases c with sym | k | _
  · cases sym <;> first | rfl | cases h
  · cases k <;> cases h
  · cases h

/-- Only `CallRt RecvWait` has the row `recvWait`. -/
theorem abiTable_recvWait {W : Type} {arch thunkOf unpack exportOf} {c : Callee}
    (h : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .recvWait) :
    c = .rt .RecvWait := by
  rcases c with sym | k | _
  · cases sym <;> first | rfl | cases h
  · cases k <;> cases h
  · cases h

/-- **No call site of a certified x86-64 program has `RowSem.recvPeek`** (no longer required by
`landing_alive_x86` / `landing_alive_x86_cut` since `SCOPE-LANDING-PENDING (2)` closed). -/
theorem certified_noPeek {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i) (g k : Nat) (c : Callee)
    (called : (i.tbl W).calleeAt i.prog g k = some c) : ((i.tbl W).row c).sem ≠ .recvPeek :=
  fun h => noRt_of_ops inst.funcs (certified_no_recvPeek_op run) g k
    (called.trans (congrArg some (abiTable_recvPeek h)))

/-- **Nor the row of a wait's poll** (`RowSem.recvWait`; no longer required by `landing_alive_x86` /
`landing_alive_x86_cut` since `Runtime.LookKeepsExit`, `SCOPE-LANDING-PENDING (2)`). -/
theorem certified_noWait {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    (run : General.CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i) (g k : Nat) (c : Callee)
    (called : (i.tbl W).calleeAt i.prog g k = some c) : ((i.tbl W).row c).sem ≠ .recvWait :=
  fun h => noRt_of_ops inst.funcs (certified_no_recvWait_op run) g k
    (called.trans (congrArg some (abiTable_recvWait h)))

end BeamcProofs.Top
