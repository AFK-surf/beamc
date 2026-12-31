import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.F0.SiteWitnessData
import BeamcProofs.Top.ThunkReturnLive

/-!
# `F0-RT-STEP-BYTES-X86`: the byte facts of F0's `STEP_RT` steps on x86-64

The certified F0 run has two `STEP_RT` steps on x86-64, the `CallRt Yield` of `module_info/0`
(function 1, step 15) and of `module_info/1` (function 2, step 18). `StepEncodedF0` puts them in
its `noEffect` class, which asks no byte fact. `f0_x86_rtStep_bytes` gives them one: whenever
`verify_encoded_layout_certified` accepts an x86-64 `out` for `stF0.mach` with the steps
`stepsF0`, each `STEP_RT` step of F0 is a `CallRt`, and at its validated step address the text
holds `call rel32` with field 0, the field carries an `X86PcRel32` relocation to the symbol of
the op's runtime thunk, and the next op is 5 bytes on (`layout_rtCall_certified` instantiated).

That theorem's premise, that the extracted validator accepts F0's encoding, has no Lean instance
(the validator is not run in the kernel), so on its own it is not evidence about F0 (R10).
`f0_x86_rtStep_bytes_image` is: with no premise, on the certified image's own bytes and relocations
(`CompiledData.tablesF0`, and `tablesObjF0`, read back from the written object), each `STEP_RT` step
of F0 is `CallRt Yield`; at its address there are the bytes of `call rel32` with field 0, the field's
relocation is to the symbol of that op's runtime thunk, and the next step starts 5 bytes on. The
address is the trace's (`funcOffsetsF0`, the step's `off`), which the bytes themselves confirm: they
are the image's only calls relocated to that symbol (`f0_x86_yield_relocs`).
-/

namespace BeamcProofs.Top.F0.RtStepBytesX86

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Top.F0.RunData (stF0 stepsF0)

/-- F0's `STEP_RT` steps on x86-64 are exactly step 15 of function 1 and step 18 of function 2,
and each starts at the `CallRt` of the step's index (`first = j`; the step's op count is not asked). -/
theorem f0_x86_rtSteps_table : ∀ i, i < 3 →
    (List.range (fnSteps stepsF0 i).length).all (fun j =>
      match (fnSteps stepsF0 i)[j]? with
      | some st => st.kind.val != 4 ||
          (((i == 1 && j == 15) || (i == 2 && j == 18)) && st.first.val == j &&
            (match (fnOps stF0.mach i)[j]? with
             | some (.CallRt _ _) => true
             | _ => false))
      | none => true) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

theorem fnSteps_stepsF0_ge {i : Nat} (hi : 3 ≤ i) : fnSteps stepsF0 i = [] := by
  unfold fnSteps
  have : stepsF0.val.length = 3 := by decide +kernel
  rw [List.getElem?_eq_none (by simpa using (by omega : stepsF0.val.length ≤ i))]
  rfl

/-- `layout_rtCall_certified` at F0's two `STEP_RT` steps. Its premise `h`, that the extracted validator
accepts, has no Lean instance; `f0_x86_rtStep_bytes_image` states the same byte facts of the image
itself without it, and is what closes the row. -/
theorem f0_x86_rtStep_bytes {out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64) (hw : w.steps = stepsF0)
    (h : encode.verify.verify_encoded_layout_certified stF0.mach out w =
      ok (.Ok (reds, addrs, rets))) :
    ∀ i j (st : EncStep), (fnSteps stepsF0 i)[j]? = some st → st.kind.val = 4 →
      ((i = 1 ∧ j = 15) ∨ (i = 2 ∧ j = 18)) ∧ st.first.val = j ∧
      ∃ sym sp, (fnOps stF0.mach i)[j]? = some (.CallRt sym sp) ∧
        ∃ g S, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
          abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
          X86BytesAt out.text.val (stepAddr addrs i j) (call32Bytes 0) ∧
          RelocAtX86 out.relocs.val (stepAddr addrs i j + 1) S ∧
          VerifyLocalX86.encAddr out addrs i (j + 1) = stepAddr addrs i j + 5 := by
  intro i j st hst hk
  have hi : i < 3 := by
    by_contra hge
    rw [fnSteps_stepsF0_ge (by omega)] at hst
    simp at hst
  have hj : j < (fnSteps stepsF0 i).length := (List.getElem?_eq_some_iff.mp hst).1
  have hrow := List.all_eq_true.1 (f0_x86_rtSteps_table i hi) j (List.mem_range.2 hj)
  rw [hst] at hrow
  simp only [hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hrow
  obtain ⟨⟨hij, hfirst⟩, hop⟩ := hrow
  split at hop
  · next sym sp hopk =>
    have hil : i < stF0.mach.functions.val.length := by
      have : stF0.mach.functions.val.length = 3 := by decide +kernel
      omega
    obtain ⟨g, S, hg, hS, hb, hr, hn⟩ :=
      EncInX86.layout_rtCall_certified ht h i hil j sym sp hopk
    have hv : w.steps.val[i]? = some (stepsF0.val[i]'(by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega)) := by
      rw [hw]; exact List.getElem?_eq_getElem _
    have hjv : j < (stepsF0.val[i]'(by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega)).val.length := by
      unfold fnSteps at hj
      simpa [List.getElem?_map, List.getElem?_eq_getElem (by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega : i < stepsF0.val.length)] using hj
    have he := VerifyLocalX86.encAddr_eq_stepAddr
      (EncodeVerify.Certified.verify_certified_narrowKinds _ _ _ _ h).2 hv hjv
    rw [EncInX86.encAddr_eq] at hb hr hn
    rw [he] at hb hr hn
    exact ⟨hij, hfirst, sym, sp, hopk, g, S, hg, hS, hb, hr, hn⟩
  · exact absurd hop (by simp)

/-! ## On the image itself -/

open BeamcProofs.Top.F0.RunData (funcOffsetsF0)
open BeamcProofs.Top.F0.CompiledData (tablesF0 tablesObjF0)
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)

/-- **F0's `CallRt` ops are exactly these two**: op 15 of function 1 and op 18 of function 2. The step
kinds are the run's own (not checked), so this is what says that no `CallRt` of F0 is missed by
quantifying over the `STEP_RT` steps. -/
theorem f0_callRt_ops {i j : Nat} {sym sp}
    (h : (fnOps stF0.mach i)[j]? = some (.CallRt sym sp)) :
    (i = 1 ∧ j = 15) ∨ (i = 2 ∧ j = 18) := by
  have table : ∀ i, i < 3 → (List.range (fnOps stF0.mach i).length).all (fun j =>
      match (fnOps stF0.mach i)[j]? with
      | some (.CallRt _ _) => (i == 1 && j == 15) || (i == 2 && j == 18)
      | _ => true) = true := by
    intro i hi
    interval_cases i <;> decide +kernel
  have hi : i < 3 := by
    by_contra hge
    have hl : stF0.mach.functions.val.length = 3 := by decide +kernel
    have hn : stF0.mach.functions.val[i]? = none := List.getElem?_eq_none (by omega)
    simp [fnOps, List.getElem?_map, hn] at h
  have hj := (List.getElem?_eq_some_iff.mp h).1
  have hr := List.all_eq_true.1 (table i hi) j (List.mem_range.2 hj)
  rw [h] at hr
  simpa using hr

/-- The address of step `j` of function `i` in the x86-64 text, from the run's trace. -/
def rtAddr (i : Nat) (st : EncStep) : Nat := funcOffsetsF0.getD i 0 + st.off.val

/-- The `STEP_RT` steps of F0: `(function, step index, step, next step)`. -/
def rtStepsF0 : List (Nat × Nat × EncStep × EncStep) :=
  (List.range stepsF0.val.length).flatMap fun i =>
    (List.range (fnSteps stepsF0 i).length).filterMap fun j =>
      match (fnSteps stepsF0 i)[j]?, (fnSteps stepsF0 i)[j + 1]? with
      | some st, some nx => if st.kind.val = 4 then some (i, j, st, nx) else none
      | _, _ => none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt Yield` calls the thunk whose symbol is `beamrt_yield_thunk`. -/
theorem yield_symbol (sp : Std.U32) :
    ∃ g, encode.thunk_calls.runtime_call .Yield sp = ok (.CallFunc g sp) ∧
      abi_names.native_thunk.thunk_symbol g = ok (some "beamrt_yield_thunk") := by
  have hid : ∃ g, abi_names.native_thunk.NativeThunk.func_id .Yield = ok g ∧
      g.val = 4294967272 := by
    unfold abi_names.native_thunk.NativeThunk.func_id
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
      rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, lift, IScalar.hcast_val_eq]
    try rfl
  obtain ⟨g, hg, hv⟩ := hid
  obtain rfl : g = 4294967272#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
  have fs : abi_names.native_thunk.NativeThunk.func_symbol 4294967272#u32 =
      ok (some (toStr "beamrt_yield_thunk")) := by
    unfold abi_names.native_thunk.NativeThunk.func_symbol
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
      UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption]
  refine ⟨4294967272#u32, ?_, ?_⟩
  · unfold encode.thunk_calls.runtime_call abi_names.native_thunk.NativeThunk.from_rt
      encode.thunk_calls.thunk_call
    simp only [bind_ok, hg]
  · unfold abi_names.native_thunk.thunk_symbol
    rw [fs]
    simp only [bind_ok, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
    rw [BeamcProofs.Top.ThunkReturnLive.strText_toStr]

/-- The two steps: function 1's step 15 at 59, function 2's step 18 at 138. -/
theorem rtStepsF0_eq : rtStepsF0.map (fun x => (x.1, x.2.1, rtAddr x.1 x.2.2.1)) =
    [(1, 15, 59), (2, 18, 138)] := by decide +kernel

/-- The image relocates exactly these two calls to `beamrt_yield_thunk`. -/
theorem f0_x86_yield_relocs :
    (tablesF0.relocs.filter fun r => r.symbol == "beamrt_yield_thunk").map (·.offset.val) =
      [60, 139] := by decide +kernel

/-- The image half over the table of the two steps. -/
theorem f0_x86_rtStep_bytes_table : ∀ x ∈ rtStepsF0,
    (∃ sp, (fnOps stF0.mach x.1)[x.2.2.1.first.val]? = some (.CallRt .Yield sp) ∧
      ∃ g, encode.thunk_calls.runtime_call .Yield sp = ok (.CallFunc g sp) ∧
        abi_names.native_thunk.thunk_symbol g = ok (some "beamrt_yield_thunk")) ∧
    (∀ t ∈ [tablesF0, tablesObjF0],
      X86BytesAt t.text (rtAddr x.1 x.2.2.1) (call32Bytes 0) ∧
        RelocAtX86 t.relocs (rtAddr x.1 x.2.2.1 + 1) "beamrt_yield_thunk") ∧
    rtAddr x.1 x.2.2.2 = rtAddr x.1 x.2.2.1 + 5 := by
  have table : rtStepsF0.all (fun x =>
      (match (fnOps stF0.mach x.1)[x.2.2.1.first.val]? with
        | some (.CallRt .Yield _) => true
        | _ => false) &&
      ([tablesF0, tablesObjF0].all fun t =>
        decide ((t.text.drop (rtAddr x.1 x.2.2.1)).take 5 = call32Bytes 0) &&
        decide (rtAddr x.1 x.2.2.1 ≤ t.text.length) &&
        t.relocs.any fun r => decide (r.offset.val = rtAddr x.1 x.2.2.1 + 1) &&
          r.symbol == "beamrt_yield_thunk" && decide (r.addend.val = -4) &&
          (match r.kind with | .X86PcRel32 => true | _ => false)) &&
      decide (rtAddr x.1 x.2.2.2 = rtAddr x.1 x.2.2.1 + 5)) = true := by decide +kernel
  intro x hx
  have h := List.all_eq_true.1 table x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hop, himg⟩, hnext⟩ := h
  refine ⟨?_, fun t ht => ?_, hnext⟩
  · split at hop
    · next sp hs => exact ⟨sp, hs, yield_symbol sp⟩
    · exact absurd hop (by simp)
  · have hi := List.all_eq_true.1 himg t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨hb, hl⟩, r, hr, ⟨⟨ho, hs⟩, ha⟩, hk⟩ := hi
    refine ⟨SiteWitnessData.x86BytesAt_of_take (by rw [call32Bytes_length]; exact hb) hl, r, hr, ho, hs, ?_, ha⟩
    split at hk
    · assumption
    · exact absurd hk (by simp)

/-- **`F0-RT-STEP-BYTES-X86` on the image, with no premise**: the conclusion of
`layout_rtCall_certified` (the `call rel32` bytes with field 0 at the step's address, the field's
relocation to the symbol of the op's runtime thunk, the next step 5 bytes on), in the same
predicates, for each `STEP_RT` step of F0, over the certified image's text and relocations
(`tablesF0`) and those read back from the written object (`tablesObjF0`). `rtAddr` is the trace's
address of a step (59 and 138, `rtStepsF0_eq`), where `layout_rtCall_certified` has the validator's. -/
theorem f0_x86_rtStep_bytes_image :
    ∀ i j (st : EncStep), (fnSteps stepsF0 i)[j]? = some st → st.kind.val = 4 →
      ((i = 1 ∧ j = 15) ∨ (i = 2 ∧ j = 18)) ∧ st.first.val = j ∧
      ∃ sym sp, (fnOps stF0.mach i)[j]? = some (.CallRt sym sp) ∧
        ∃ g S, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
          abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
          (∀ t ∈ [tablesF0, tablesObjF0], X86BytesAt t.text (rtAddr i st) (call32Bytes 0) ∧
            RelocAtX86 t.relocs (rtAddr i st + 1) S) ∧
          ∃ nx, (fnSteps stepsF0 i)[j + 1]? = some nx ∧ rtAddr i nx = rtAddr i st + 5 := by
  intro i j st hst hk
  have hi : i < 3 := by
    by_contra hge
    rw [fnSteps_stepsF0_ge (by omega)] at hst
    simp at hst
  have hj : j < (fnSteps stepsF0 i).length := (List.getElem?_eq_some_iff.mp hst).1
  have hrow := List.all_eq_true.1 (f0_x86_rtSteps_table i hi) j (List.mem_range.2 hj)
  rw [hst] at hrow
  simp only [hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hrow
  obtain ⟨⟨hij, hfirst⟩, -⟩ := hrow
  have hnx : ∃ nx, (fnSteps stepsF0 i)[j + 1]? = some nx := by
    apply Option.isSome_iff_exists.mp
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  obtain ⟨nx, hnx⟩ := hnx
  have hm : (i, j, st, nx) ∈ rtStepsF0 := by
    unfold rtStepsF0
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.2 ?_, List.mem_filterMap.mpr
      ⟨j, List.mem_range.2 hj, ?_⟩⟩
    · have : stepsF0.val.length = 3 := by decide +kernel
      omega
    · rw [hst, hnx]; simp [hk]
  obtain ⟨⟨sp, hop, g, hg, hS⟩, himg, hnext⟩ := f0_x86_rtStep_bytes_table _ hm
  exact ⟨hij, hfirst, .Yield, sp, by rw [← hfirst]; exact hop, g, _, hg, hS, himg, nx, hnx, hnext⟩

end BeamcProofs.Top.F0.RtStepBytesX86
