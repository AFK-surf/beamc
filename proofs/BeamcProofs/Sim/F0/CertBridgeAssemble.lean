/-
# The Bridge, assembled: what the certified build's strict check gives the native engine

From `check_program_strict` accepting the Mach program (and every Mach function sitting in the
Lean program, `MfIn`):

* `FRAME-DEPTH`: a frame-depth table (`FrameDepthOf`, K2's `FrameDepth` field for field);
* `PINNED-SAFE`: every local step keeps the pinned registers (x86-64 / AArch64 sets);
* `FrameOk`'s static part at every `FrameEnter fr` / `FrameExit fr`;
* the program side of `MovesJump`: a backward jump has a non-`Label` op between its target and
  itself.
-/
import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcProofs.Sim.F0.CertBridgeLocal
import BeamcProofs.Sim.F0.CertFrameDepth
import BeamcProofs.Sim.F0.CertPinned

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify

section

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target}
  {mach : BeamcCore.Mach.mach.PhysMachProgram} {ctx : Slice U64} {P : Prog}

/-- Every Mach function of an accepted program has a checked `Fx`: the facts of
`check_func_cert_ok` for function `g`. -/
theorem checked_fx
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {g : Nat} (hg : g < mach.functions.val.length) :
    ∃ x : RFx, x.mf = mach.functions.val[g] ∧ ArchRel x.a (archOfTarget target) ∧
      x.frame.val = mach.functions.val[g].frame_size.val ∧
      mach_verify.cert.save_bytes x.a mach.functions.val[g] = .ok x.save ∧
      LabelsOf (absFx x (archOfTarget target)).ops (absFx x (archOfTarget target)).labels ∧
      (absFx x (archOfTarget target)).ops.length + 3 ≤ NONE ∧
      (absFx x (archOfTarget target)).labels.length ≤ NONE ∧
      (∃ q kc, frameDepthB (absFx x (archOfTarget target)) q kc = true ∧
        csrMaskRootsB (absFx x (archOfTarget target)) q kc = true) ∧
      pinnedSafeB (absFx x (archOfTarget target)) = true ∧
      jumpDistanceB (absFx x (archOfTarget target)) = true ∧
      checkFunc (absFx x (archOfTarget target)) low.atom_table.val
        (low.functions.val.map (·.ssa)) = true := by
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf, x, -, -, hmf, -, ar, hframe, hsave, hlabels, -, hsmall, hnl, -, -, -, ⟨hfd, hcm⟩, hps, hjd,
    -, -, hcheck⟩ := check_func_cert_ok hc
  have hdepth : ∃ q kc, frameDepthB (absFx x (archOfTarget target)) q kc = true ∧
      csrMaskRootsB (absFx x (archOfTarget target)) q kc = true := by
    obtain ⟨q, kc, hq, hkc, hd⟩ := frame_depth_ok_ok' (arch := archOfTarget target) hfd
    exact ⟨q.val, kc.val, hd, csr_mask_roots_ok_ok hcm hq hkc⟩
  refine ⟨x, hmf, ar, hframe, hsave, ?_, ?_, ?_, hdepth,
    pinned_safe_ok_ok ar (archOfTarget_real target) hps, ?_, hcheck⟩
  · rw [absFx_labels, absFx_ops, hmf]; exact hlabels
  · rw [absFx_ops, hmf]; exact hsmall
  · rw [absFx_labels, List.length_map, hnl]
    have := (mach.functions.val[i.val]).num_labels.hBounds
    simp [NONE]
    scalar_tac
  · rw [← hmf] at hjd; exact jump_distance_ok_absFx hjd

/-- **`FRAME-DEPTH`** of the Lean program `P` whose functions are the accepted Mach functions. -/
theorem frameDepth_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length) :
    ∃ dep, FrameDepthOf P dep := by
  apply exists_frameDepthOf
  intro g ops hops
  have hg := hP g ops hops
  obtain ⟨x, hmf, -, -, -, hlab, hsmall, hnl, ⟨q, kc, hfd, -⟩, -⟩ := checked_fx h hg
  refine ⟨(absFx x (archOfTarget target), q, kc), ?_, hlab, hsmall, hnl, hfd⟩
  rw [absFx_ops, hmf]
  exact (hin g hg).hops

/-- **`PINNED-SAFE`** on x86-64 (`Top`'s `PinnedSafe pinnedX86`). -/
theorem pinnedSafe_x86_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86)
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length) :
    ∀ (f : Nat) ops (m m' : MState), P.funcs[f]? = some ops → MachStep ops m m' →
      ∀ r ∈ [4, 13, 15], m'.regs r = m.regs r := by
  apply pinnedSafe_x86
  intro g ops hops
  have hg := hP g ops hops
  obtain ⟨x, hmf, -, -, -, -, -, -, -, hps, -⟩ := checked_fx h hg
  refine ⟨absFx x (archOfTarget target), ?_, by rw [absFx_arch, hx], hps⟩
  rw [absFx_ops, hmf]
  have := (hin g hg).hops
  rw [hops] at this
  exact (Option.some.inj this).symm

/-- **`PINNED-SAFE`** on AArch64 (`Top`'s `PinnedSafe pinnedA64`). -/
theorem pinnedSafe_a64_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (ha : archOfTarget target = Arch.a64)
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length) :
    ∀ (f : Nat) ops (m m' : MState), P.funcs[f]? = some ops → MachStep ops m m' →
      ∀ r ∈ [26, 28, 30, 31], m'.regs r = m.regs r := by
  apply pinnedSafe_a64
  intro g ops hops
  have hg := hP g ops hops
  obtain ⟨x, hmf, -, -, -, -, -, -, -, hps, -⟩ := checked_fx h hg
  refine ⟨absFx x (archOfTarget target), ?_, by rw [absFx_arch, ha], hps⟩
  rw [absFx_ops, hmf]
  have := (hin g hg).hops
  rw [hops] at this
  exact (Option.some.inj this).symm

/-- **`FrameOk`** (`Top/NativeDispatchX86.lean`, static part) at every frame op of the program:
the op's frame is nonzero, below `2^31`, holds the saved CSRs, is the function's frame and a
multiple of 8. -/
theorem frameOk_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length)
    {f k : Nat} {fr : Std.U32}
    (hk : P.opAt f k = some (.FrameEnter fr) ∨ P.opAt f k = some (.FrameExit fr)) :
    fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧
      8 * (savedCsrs (archOfTarget target).csrs (P.savedCsrMask f)).length ≤ fr.val ∧
      P.frameSize f = fr.val ∧ fr.val % 8 = 0 := by
  have hk' : ∃ ops, P.funcs[f]? = some ops ∧
      (ops[k]? = some (.FrameEnter fr) ∨ ops[k]? = some (.FrameExit fr)) := by
    rcases hk with e | e
    · obtain ⟨ops, hf, hk⟩ := opAt_ops e; exact ⟨ops, hf, .inl hk⟩
    · obtain ⟨ops, hf, hk⟩ := opAt_ops e; exact ⟨ops, hf, .inr hk⟩
  obtain ⟨ops, hops, hop⟩ := hk'
  have hg := hP f ops hops
  obtain ⟨x, hmf, ar, hframe, hsave, -, -, -, ⟨q, kc, hfd, -⟩, -, -, hcheck⟩ := checked_fx h hg
  have hops' : (absFx x (archOfTarget target)).ops = ops := by
    rw [absFx_ops, hmf]
    have := (hin f hg).hops
    rw [hops] at this
    exact (Option.some.inj this).symm
  rw [← hops'] at hop
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    frameOk_of hcheck (by rw [absFx_arch]; exact archOfTarget_real target) hfd hop
  have hcsrs : x.a.csrs.val.length ≤ 8 := by
    have := congrArg List.length ar.csrs
    rw [List.length_map] at this
    rw [this]
    cases target <;> simp [archOfTarget, Arch.x86, Arch.a64]
  have hsv := save_bytes_ok ar hcsrs (hin f hg).mask hsave
  have hle := savedCsrs_le_saveBytes (archOfTarget target) P f
  refine ⟨h1, h2, ?_, ?_, h5⟩
  · have : (absFx x (archOfTarget target)).save = x.save.val := rfl
    rw [this, hsv] at h3
    omega
  · rw [(hin f hg).frame, ← hframe, h4]; rfl

/-- **`MovesJump`, program side**: a backward `Jmp` / `Jcc` of the program has a non-`Label` op
strictly between its target `Label` and itself. -/
theorem movesJump_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn (archOfTarget target).csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length)
    {f : Nat} {ops : List beamc_core.mach.MachOp} {k j : Nat} {l : Std.U32} (hf : P.funcs[f]? = some ops)
    (hk : ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l))
    (hj : ops[j]? = some (.Label l)) (hjk : j < k) :
    ∃ i op', j < i ∧ i < k ∧ ops[i]? = some op' ∧ isLabel op' = false := by
  have hg := hP f ops hf
  obtain ⟨x, hmf, -, -, -, hlab, hsmall, hnl, -, -, hjd, -⟩ := checked_fx h hg
  have hops' : (absFx x (archOfTarget target)).ops = ops := by
    rw [absFx_ops, hmf]
    have := (hin f hg).hops
    rw [hf] at this
    exact (Option.some.inj this).symm
  rw [← hops'] at hk hj ⊢
  rcases hk with hk | ⟨c, hk⟩
  · exact jumpDistance_at hjd hlab hsmall hnl hk rfl hj hjk
  · exact jumpDistance_at hjd hlab hsmall hnl hk rfl hj hjk

/-- **MACHEV-XENTRY-ARGS**: every accepted Mach function takes its entry block's parameters, all
in argument registers (check 64). -/
theorem nparams_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {g : Nat} (hg : g < mach.functions.val.length) :
    ∃ lf b0, low.functions.val[g]? = some lf ∧ lf.ssa.blocks.val[0]? = some b0 ∧
      mach.functions.val[g].nparams.val = b0.params.val.length ∧
      mach.functions.val[g].nparams.val ≤ (archOfTarget target).cArgs.length := by
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf, x, hlf, -, -, -, ar, -, -, -, -, -, -, -, ⟨b0, hb0, hn, -, -, -⟩, hle, -⟩ :=
    check_func_cert_ok hc
  refine ⟨lf, b0, hlf, hb0, hn, ?_⟩
  have := congrArg List.length ar.cArgs
  rw [List.length_map] at this
  rw [← this]
  exact hle

/-- **Entry parameters are `Term`** (reason 67) for every accepted Mach function's SSA. -/
theorem entryParamsTerm_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {g : Nat} (hg : g < mach.functions.val.length) :
    ∃ lf b0, low.functions.val[g]? = some lf ∧ lf.ssa.blocks.val[0]? = some b0 ∧
      ∀ v ∈ b0.params.val, lf.ssa.val_types.val[v.val]? = some .Term := by
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf, x, hlf, -, -, -, -, -, -, -, -, -, -, -, ⟨b0, hb0, -, hterm, -, -⟩, -⟩ :=
    check_func_cert_ok hc
  exact ⟨lf, b0, hlf, hb0, hterm⟩

/-- **Export arity** (reason 68, ENTRY-LINK): an export of an accepted program calls the
function it names with that function's entry block's arity. -/
theorem exportArity_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ e ∈ low.exports.val, ∀ (g : Nat) (lf : BeamcCore.Mach.lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      low.functions.val[g]? = some lf → lf.ssa.id = e.2.2.2 →
      lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length := by
  intro e he g lf b0 hlf hid hb0
  obtain ⟨-, hlen, -, acc⟩ := check_program_strict_ok h
  have hg : g < mach.functions.val.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hlf).1
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf', x, hlf', -, -, -, -, -, -, -, -, -, -, -, ⟨b0', hb0', -, -, hexp, -⟩, -⟩ :=
    check_func_cert_ok hc
  rw [hlf] at hlf'
  obtain rfl := Option.some.inj hlf'
  rw [hb0] at hb0'
  obtain rfl := Option.some.inj hb0'
  exact hexp e he hid.symm

/-- **Reason 69 on an accepted program** (`literal_lea_ok`): every literal-pool address
(`LeaSym _ (Literal l)`) is on x86-64 and its literal is admitted (`lit_admitted`, a pointer
literal of covered kinds). -/
theorem litAdmitted_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some f →
      ∀ (k : Nat) d l, f.ops.val[k]? = some (.LeaSym d (.Literal l)) →
        target = .LinuxX86_64 ∧
          mach_verify.cert.lit_admitted (alloc.vec.Vec.deref low.literals) l = .ok 0#u16 := by
  intro g f hf
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  have hg : g < mach.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf, x, -, -, hmf, -, -, -, -, -, -, -, -, -, ⟨b0, -, -, -, -, hlit⟩, -⟩ :=
    check_func_cert_ok hc
  have e : mach.functions.val[i.val] = f := by
    rw [List.getElem?_eq_getElem hg] at hf; exact Option.some.inj hf
  rw [← e]
  exact hlit

/-- **Reason 71 on an accepted function** (`R-GC-CSR` (c), the row mask the collector reads): every
StackMap row of an accepted Mach function carries the `SavedCsrMask` entries `[saved_csr_mask]` when
the mask is nonzero and none when it is zero (`csr_mask_rows_ok`). -/
theorem csr_mask_rows_of_check {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ())) :
    ∀ s (hs : s < mf.safepoints.val.length),
      (maskEntries mf.safepoints.val[s].roots.val).map (·.reg_or_slot.val) =
        (if mf.saved_csr_mask.val ≠ 0 then [(mf.saved_csr_mask.val : Int)] else []) := by
  obtain ⟨lf, x, -, -, hmf, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hcm⟩, -⟩ := check_func_cert_ok h
  subst hmf
  exact csr_mask_rows_ok hcm

/-- **Reason 71 on every accepted function** (`R-GC-CSR` (c)): each StackMap row's `SavedCsrMask`
entries are `[saved_csr_mask]` when the mask is nonzero and none otherwise, and a function with a
mask has a frame (reason 65). -/
theorem csr_mask_rows_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some f →
      (∀ s (hs : s < f.safepoints.val.length),
        (f.safepoints.val[s].roots.val.filter isCsrMask).map (·.reg_or_slot.val) =
          (if f.saved_csr_mask.val ≠ 0 then [(f.saved_csr_mask.val : Int)] else [])) ∧
      (f.saved_csr_mask.val ≠ 0 → f.frame_size.val ≠ 0) := by
  intro g f hf
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  have hg : g < mach.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have e : mach.functions.val[g] = f := by
    rw [List.getElem?_eq_getElem hg] at hf; exact Option.some.inj hf
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  rw [e] at hc
  refine ⟨csr_mask_rows_of_check hc, fun nz fz => ?_⟩
  obtain ⟨lf, x, -, -, hmf, -, -, hframe, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hz⟩, -⟩ :=
    check_func_cert_ok hc
  subst hmf
  exact nz (hz (by rw [hframe]; exact fz))

/-- `nparams ≤ |cArgs arch|` (x86-64: 6, AArch64: 8) for every accepted Mach function. -/
theorem nparams_le_cArgs_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {g : Nat} (hg : g < mach.functions.val.length) :
    mach.functions.val[g].nparams.val ≤ (archOfTarget target).cArgs.length := by
  obtain ⟨_, _, -, -, -, hle⟩ := nparams_of_strict h hg
  exact hle

end

end BeamcProofs.Sim.F0.CertBridge
