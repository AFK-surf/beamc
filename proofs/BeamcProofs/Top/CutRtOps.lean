import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.GuardPreRun
import BeamcProofs.RouteB.Checker.RtcallClause
import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.CertCheck.RaiseVals
import BeamcProofs.Top.CertifiedRtCalls
import BeamcProofs.Top.CutProg
import BeamcProofs.Top.LiftErlangAtom
import BeamcProofs.Top.ThunkReturnLive

/-!
# No runtime entry is called at a `.rtcall` step of a finished encoding (MAKEFUN-CALL-RUN's guard; LV, x86-64)

`StepsOwed.StepOpen.rt` asks what a step of a CUT walk did when the machine calls a runtime entry (`CallRt sym`, `sym`
neither `Yield` nor `GcAlloc`) at a `.rtcall` step. At a finished encoding there is no such step (`rt_absurd`):

* the certified encoder refuses an object that relocates against a runtime thunk whose row is not admitted, so every
  `CallRt` of the program is `Yield`, `Raise` or `GrowStack` (`rt_op_of_layout`);
* the producer ends a segment at a `Raise`, so its step is no barrier (`raise_new_end`), and refuses `CallRt GrowStack`
  (its row has no barrier).

For the same reason the guard asks nothing of a `CallRt` row (`rtPre_of`, GUARD-PRE's `RtPre`): `Yield` and `Raise` have
no condition, and a followed run is at no `CallRt GrowStack`. `BifCmp`'s operands (TERMCMP-OPERAND-WORDS) are owed when
its row is admitted.

This holds of every image the certified build finishes today. A row admitted later (`MakeFun`: MAKEFUN-CALL-RUN (b))
changes `certifiedRtName_five` and so breaks `rt_op_of_layout`: the step at its call is owed then.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutRtOps

open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

section Encoder
open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Top.CutCtxOf (CutEnv)
open BeamcProofs.Top.LiftErlangAtom (strText_of_bytes)
open BeamcProofs.Top.ThunkReturnLive (strText_toStr nt_of_yieldSym nt_of_applySym yieldSym applySym)

/-! ## The runtime callees' symbols -/

/-- A `str` literal's bytes are its UTF-8 bytes. -/
theorem toStr_val (s : String) (h : s.toByteArray.size ≤ U32.max) :
    (toStr s h).val = beamc_core.utf8Bytes s := by
  unfold toStr beamc_core.utf8Bytes
  rw [Slice.from_val]
  refine List.map_congr_left fun x _ => ?_
  first | rfl | (apply UScalar.eq_of_val_eq; simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Every native thunk's id names a symbol. -/
theorem symbol_of_nt (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g) :
    ∃ (s : String) (h : s.toByteArray.size ≤ U32.max),
      abi_names.native_thunk.NativeThunk.func_symbol g = ok (some (toStr s h)) := by
  cases nt <;>
    (unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     generalize hx : abi_names.native_thunk.NativeThunk.func_symbol _ = x
     unfold abi_names.native_thunk.NativeThunk.func_symbol at hx
     rw [thunk_first_func_id] at hx
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption] at hx
     subst hx
     exact ⟨_, _, rfl⟩)

/-- A symbol's text, from the id's name. -/
theorem symbol_text {g : Std.U32} {v : Str} {s : String}
    (h : abi_names.native_thunk.NativeThunk.func_symbol g = ok (some v)) (hv : v.val = beamc_core.utf8Bytes s) :
    abi_names.native_thunk.thunk_symbol g = ok (some s) := by
  unfold abi_names.native_thunk.thunk_symbol
  rw [h]
  simp only [bind_ok, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  rw [strText_of_bytes hv]

/-- The symbols of `Raise`, `CallBifDirect` and `GrowStack`. -/
def raiseSym : String := "beamrt_raise_thunk"
@[inherit_doc raiseSym] def bifSym : String := "beamrt_call_bif_direct"
@[inherit_doc raiseSym] def growSym : String := "beamrt_grow_stack_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The five certified thunks' symbols. -/
theorem five_symbol {nt : abi_names.native_thunk.NativeThunk} {g : Std.U32} {s : String}
    (h0 : nt ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.Raise,
      abi_names.native_thunk.NativeThunk.CallBifDirect, abi_names.native_thunk.NativeThunk.ApplyMfaPacked,
      abi_names.native_thunk.NativeThunk.GrowStack])
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some s)) :
    (nt = .Yield ∧ s = yieldSym) ∨ (nt = .Raise ∧ s = raiseSym) ∨ (nt = .CallBifDirect ∧ s = bifSym) ∨
      (nt = .ApplyMfaPacked ∧ s = applySym) ∨ (nt = .GrowStack ∧ s = growSym) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rcases h0 with rfl | rfl | rfl | rfl | rfl <;>
    (unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, strText_toStr] at h2
     subst h2
     simp [yieldSym, raiseSym, bifSym, applySym, growSym])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `Raise`'s id names `raiseSym`. -/
theorem nt_of_raiseSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some raiseSym)) : nt = .Raise := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, raiseSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `CallBifDirect`'s id names `bifSym`. -/
theorem nt_of_bifSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifSym)) : nt = .CallBifDirect := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `GrowStack`'s id names `growSym`. -/
theorem nt_of_growSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some growSym)) : nt = .GrowStack := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, growSym, strText_toStr] at h2)

/-! ## The program's `CallRt`s -/

/-- **Every `CallRt` of a program whose x86-64 encoding the certified validator accepts is `Yield`, `Raise` or
`GrowStack`**: the runtime entries whose rows are admitted. -/
theorem rt_op_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites steps rets} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (sites, steps, rets))) {g k : Nat}
    (hg : g < prog.functions.val.length) {s : beamc_core.mach.RtSym} {sp : Std.U32}
    (hop : (BeamcProofs.Sim.fnOps prog g)[k]? = some (.CallRt s sp)) : s = .Yield ∨ s = .Raise ∨ s = .GrowStack := by
  obtain ⟨g', S, call, sym, -, ⟨r, hr, -, hrs, -, -⟩, -⟩ := EncInX86.layout_rtCall_certified ht hv g hg k s sp hop
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at call
  obtain ⟨nt, hnt, call⟩ := (bind_eq_ok _ _ _).mp call
  obtain ⟨id, hid, call⟩ := (bind_eq_ok _ _ _).mp call
  have e := Result.ok_injective call
  simp only [beamc_core.mach.MachOp.CallFunc.injEq] at e
  obtain ⟨eg, -⟩ := e
  rw [← eg] at sym
  obtain ⟨S0, hsize, fs⟩ := symbol_of_nt nt hid
  have eS : S = S0 :=
    Option.some.inj (Result.ok_injective (sym.symm.trans (symbol_text fs (toStr_val S0 hsize))))
  rw [eS] at sym hrs
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    rw [hrs, ← toStr_val S0 hsize]
    exact (toStr S0 hsize).property
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = beamc_core.utf8Bytes S0 := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hrs]
  have same : ∃ nt' ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.Raise,
      abi_names.native_thunk.NativeThunk.CallBifDirect, abi_names.native_thunk.NativeThunk.ApplyMfaPacked,
      abi_names.native_thunk.NativeThunk.GrowStack], nt = nt' := by
    rcases verify_certified_relocs prog out w _ hv r (List.mem_append_left _ hr) nm hnm with ⟨d, hd, n, hn, hnv⟩ | cert
    · exact (verify_certified_noThunkNames prog out w _ hv d hd n hn id _ fs (by rw [toStr_val, hnv, nmVal])).elim
    obtain ⟨nt', hm, id', v, hid', hv', hval⟩ := certifiedRtName_five cert
    refine ⟨nt', hm, ?_⟩
    rcases five_symbol hm hid' (symbol_text hv' (hval.trans nmVal)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nt_of_yieldSym nt hid sym
    · exact nt_of_raiseSym nt hid sym
    · exact nt_of_bifSym nt hid sym
    · exact nt_of_applySym nt hid sym
    · exact nt_of_growSym nt hid sym
  obtain ⟨nt', hm, rfl⟩ := same
  unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
  cases s <;> (have e := Result.ok_injective hnt; subst e; simp at hm ⊢)

/-- The same at the instance's program. -/
theorem rt_op_of_linked {E : CutEnv World} {mach' : mach.PhysMachProgram} (L : CutProg.LinkedX86 E mach')
    {out : encode.CompiledProgram} {w : encode.EncodeWitness} {sites steps rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified mach' out w = ok (.Ok (sites, steps, rets))) :
    ∀ g pc s sp, E.prog.opAt g pc = some (.CallRt s sp) → s = .Yield ∨ s = .Raise ∨ s = .GrowStack := by
  intro g pc s sp hop
  have hop' : (E.prog.funcs[g]?).bind (·[pc]?) = some (.CallRt s sp) := hop
  rw [L.funcs] at hop'
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have hg : g < mach'.functions.val.length := by
    have := (List.getElem?_eq_some_iff.mp hops).1
    simpa using this
  refine rt_op_of_layout ht hv hg (k := pc) (sp := sp) ?_
  unfold BeamcProofs.Sim.fnOps
  rw [hops]
  exact hk

end Encoder

/-! ## The step a `Raise` pushes -/

section Checker
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RaiseVals (raise_pushed)
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CutWhole (WProg)
open BeamcProofs.RouteB.Checker.RtcallClause (RtAt)
open BeamcProofs.RouteB.E2 (branch_cases)
open BeamcProofs.Sim

/-- A step whose kind is `End` up to `next` is an `End`. -/
theorem end_of_skel {k : opt_verify.seg.StepKind} (h : skel .End = skel k) : k = .End := by
  cases k <;> simp_all [skel]

/-- **The step `one_op`'s end cases push** (`end_tail_at`'s tail) is an `End`. -/
theorem end_tail_kind {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {first prev first' prev' : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_end p e
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p2, first1) ← mach_verify.segprod.link p1 first prev val
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p2, ar, sp, on_path, first1, prev,
          sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r1, p1, ar, sp, on_path, first, prev, sub)) =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    ∀ b, p'.steps.val[p.steps.val.length]? = some b → b.kind = .End := by
  obtain ⟨⟨r0, p1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨⟨p2, f1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    intro b hb
    obtain ⟨mono, -, -, -⟩ := link_mono hl
    rcases push_end_ok hp with ⟨hn, -⟩ | ⟨i, -, hi, hs, -, he⟩
    · exact absurd rfl (hn v)
    · obtain ⟨b', hb', same⟩ := mono.get p.steps.val.length (fresh .End (alloc.vec.Vec.new _)) (by rw [hs]; simp)
      obtain rfl := Option.some.inj (hb'.symm.trans hb)
      exact end_of_skel same.1
  · obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    intro b hb
    rcases push_end_ok hp with ⟨-, rfl⟩ | ⟨i, hi, -⟩
    · exact absurd (List.getElem?_eq_some_iff.mp hb).1 (Nat.lt_irrefl _)
    · cases hi

section Producer
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize}
  {sp sp' : I64} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}

/-- **A `CallRt Raise`'s call** pushes an `End`. -/
theorem raise_new_end {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise k) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    ∀ b, p'.steps.val[p.steps.val.length]? = some b → b.kind = .End := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨leaves, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact fun b hb => absurd (List.getElem?_eq_some_iff.mp hb).1 (Nat.lt_irrefl _)
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨cls, ar1⟩, hcls, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rsn, ar2⟩, hrsn, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  exact end_tail_kind h

/-- **The producer refuses `CallRt GrowStack`**: its row is one with its own rule. -/
theorem grow_refused {k : U32} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GrowStack k) pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) : False := by
  obtain ⟨nt, r, hnt, hr, -, -, -, -, _, _, -, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.rt_row_call_ok (OpenTgtOf.one_op_callRt_growStack h)
  unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
  obtain rfl := (Result.ok_injective hnt).symm
  have own : r.result = .Own := by
    obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound hr
    unfold mach_verify.linear.table.RT_ENTRIES at ha
    simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
      lift] at ha
    subst ha
    simp [Std.Array.make] at hmem
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp_all
  rcases ho with ⟨h1, -⟩ | ⟨h1, -⟩ <;> · rw [own] at h1; cases h1

end Producer

/-! ## The `.rtcall` step -/

/-- **No runtime entry other than `Yield` is called at a `.rtcall` step** of a program whose `CallRt`s are `Yield`,
`Raise` and `GrowStack`. -/
theorem rt_absurd {P : WProg World} {g : Nat} (T : TableOf P g) {pin : EntryPin}
    {σt : BeamcProofs.Sim.MachEv.State World} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl)
    (ops : ∀ f pc s sp, (P.X g).prog.opAt f pc = some (.CallRt s sp) → s = .Yield ∨ s = .Raise ∨ s = .GrowStack)
    {sym : beamc_core.mach.RtSym} {n : U32} (hop : cl.op = .CallRt sym n) (hY : sym ≠ .Yield) : False := by
  obtain ⟨hs, a, b, imm, args, roots, ha, hk, -⟩ := A.bar
  obtain ⟨-, _, _, _, hfn, hI, -⟩ := A.pos
  have hat : (P.X g).prog.opAt (P.X g).func cl.pos.val = some (.CallRt sym n) := by
    simp only [BeamcProofs.Sim.MachEv.Prog.opAt, hfn, Option.bind_eq_bind, Option.bind_some]
    exact hop ▸ cl.atOp
  have eq := cl.eq
  rw [hop] at eq
  rcases ops _ _ _ _ hat with rfl | rfl | rfl
  · exact hY rfl
  · obtain ⟨c', hc', o, -⟩ := hI.get _ a ha
    have ec : cl = c' := Option.some.inj (A.call.symm.trans hc')
    rw [← ec] at o
    obtain ⟨np, push⟩ := raise_pushed eq
    cases o with
    | stepped hr _ _ _ => exact np _ _ hr
    | @inCall lo b' hb same _ =>
      have lt := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨_, _, _, _, _, -, -, -, -, i, -, hl, -⟩ := push (by omega)
      have ej : y.2.2.1.step.val = cl.pB.steps.val.length := by omega
      rw [ej] at hb
      have h1 := same.1
      rw [raise_new_end eq b' hb] at h1
      have h2 := end_of_skel h1
      rw [hk] at h2
      cases h2
  · rcases EventTgt.rt_answer A.call (T.noErr ci hs) (.inl ⟨.GrowStack, n, hop, by nofun⟩) with
      ⟨kind, ws, hr⟩ | ⟨-, _, _, -, h⟩
    · rw [hr] at eq
      exact grow_refused eq
    · cases hop.symm.trans h

end Checker

/-! ## The guard at the runtime entries -/

section Guard
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (RtPre)
open BeamcProofs.RouteB.Checker.HeapMovesRun (here_followed)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.StoreRun (opAt_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top (Traj InLen)

/-- **At a `CallRt GrowStack` the machine is at the walk's current call** (`GuardPreRun.current_call`'s case for this
op): the ops the producer absorbs, a tail resolver's exit and a cut's `Label` are no `CallRt`. -/
theorem current_grow {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} {y : WState} (h : TgtPc X W pin ci σt y) {k : U32}
    (hop : X.prog.opAt σt.func σt.m.pc = some (.CallRt .GrowStack k)) :
    ∃ (_ : ci.val < X.segs.val.length) (c : Call W.mf W.sigs W.atoms),
      W.C ci y.2.2.1.step.val = some c ∧ c.op = .CallRt .GrowStack k := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have hop' : W.mf.ops.val[σt.m.pc]? = some (.CallRt .GrowStack k) := by rw [← opAt_of hfn']; exact hop
  have at_op : ∀ c' : Call W.mf W.sigs W.atoms, σt.m.pc = c'.pos.val → c'.op = .CallRt .GrowStack k :=
    fun c' hp => by
      have e := c'.atOp
      rw [← hp, hop'] at e
      exact (Option.some.inj e).symm
  rcases ha with ⟨ha, -, -⟩ | tl | ed
  · generalize hx : (σt.m.pc, d) = x at ha
    cases ha with
    | refl => exact ⟨hs, c, hc, at_op c (congrArg Prod.fst hx)⟩
    | goto ca hx' hr np lp rest =>
      exfalso
      have e := at_op ca (congrArg Prod.fst (hx.trans hx'.symm))
      rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases e.symm.trans h
  · exfalso
    rcases MidState.tailAt_op hfn' tl with ⟨n, h⟩ | ⟨r, h⟩ <;> cases hop.symm.trans h
  · exfalso
    obtain ⟨-, -, cond, l, l', -, -, hpc⟩ := ed
    rcases (hI.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
    · have lt := (List.getElem?_eq_some_iff.mp hop').1
      have le : W.mf.ops.val.length ≤ Usize.max := W.mf.ops.property
      rw [hpc, h, HeapStepRun.nopos_val] at lt
      omega
    · rw [← hpc, hop'] at h
      cases h

/-- **GUARD-PRE at the runtime entries** (`GuardPreRun.RtPre`) of a program whose `CallRt`s are `Yield`, `Raise` and
`GrowStack`: a followed run is at no `CallRt GrowStack`, and the other two rows have no condition. -/
theorem rtPre_of {P : WProg World} {s0 : BeamcProofs.Sim.MachEv.State World} {σ0 : State World} {cert : MachRel.Cert}
    {row : BeamcProofs.Sim.MachEv.AbiRow} {sigs : Sigs} (b : Boot P abiReal cert s0 σ0)
    (S : ProgStat P abiReal row sigs)
    (ops : ∀ f pc s sp, P.prog.opAt f pc = some (.CallRt s sp) → s = .Yield ∨ s = .Raise ∨ s = .GrowStack) :
    RtPre P σ0 s0 := by
  intro τ n hin run so H sym nY _ nR _ _ hc
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt sym k) := by
    have h := hc
    unfold BeamcProofs.Sim.MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym' k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  rcases ops _ _ _ _ hop with rfl | rfl | rfl
  · exact absurd rfl nY
  · exact absurd rfl nR
  exfalso
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have F := S.facts g body.1
  have SF := S.fn g body.1
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, -⟩ := body
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, hcall, hcop⟩ := current_grow tp (by rw [F.prog]; exact hop)
  rcases EventTgt.rt_answer hcall (SF.table.noErr ci hs) (.inl ⟨.GrowStack, k, hcop, by nofun⟩) with
    ⟨kind, ws, hr⟩ | ⟨-, _, _, -, h⟩
  · have e := c.eq
    rw [hr, hcop] at e
    exact grow_refused e
  · cases hcop.symm.trans h

end Guard

end BeamcProofs.Top.CutRtOps
