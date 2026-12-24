import BeamcProofs.Top.NativeRedsOpsX86
import BeamcProofs.Top.NativeFrameJumpX86
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Sim.MachToIsa.VerifyRedsAtX86
import BeamcProofs.Sim.MachToIsa.VerifyRedsStep

/-!
`redsAt` at `instX86` (x86-64, certified build), K2's `nativeMachEv_x86`'s `F` input sub-premise, with
`costs := siteCost reds`.

A reduction site at op `k`'s address, when op `k` has bytes, is op `k` itself: `sub r14, imm;
jle l` with cost `imm` inside `.text` (B3's `redsAt_ops`, from L1's `site_step`); the `jle`'s label
exists and is not inside the `jle`'s own bytes, and from the site's address the native machine
runs the reduction check (V1b's `reds_at`). Op `k` lies inside its function: past the last op the
address is the function's end and does not move.

The functions' text ranges (`hin`, `hdisj`) are #1438's `funcs_disjoint_of_layout`, named here
until it is in main.
-/

namespace BeamcProofs.Top.RedsAtInstX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top
open BeamcProofs.Sim.VerifyRedsSites (siteCost site_step)
open BeamcProofs.EncodeVerify.Certified (verify_certified_narrowKinds)

/-- Past its last op a function's address stays at its end. -/
theorem encAddr_past {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog w) {g : Nat} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[g]? = some f) {k : Nat} (hk : f.ops.val.length ≤ k) :
    VerifyLocalX86.encAddr out addrs g (k + 1) = VerifyLocalX86.encAddr out addrs g k := by
  have hgl : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hsl := OpFactsX86Cert.layout_steps_len h
  obtain ⟨fi, hfi⟩ := VerifyLocalX86.fn_usize hgl
  subst hfi
  have hgs : fi.val < w.steps.val.length := by omega
  obtain ⟨r, hr, hrl⟩ := VerifyLocalX86.layout_rows h fi.val hgs
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht h hw
  obtain ⟨hrun, -, -⟩ := H fi f hf
  have hv : w.steps.val[fi.val]? = some w.steps.val[fi.val] := List.getElem?_eq_getElem hgs
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), (w.steps.val[fi.val]).val[j]? = some st →
      st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ _ j st hv hst]; rfl
  obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
  have hvl := hlen f hf
  have hrow : (((addrs.val.map (·.val))[fi.val]?).getD []).length ≤ k := by
    simp only [List.getElem?_map, hr, Option.map_some, Option.getD_some]
    omega
  unfold VerifyLocalX86.encAddr
  rw [if_neg (by omega), if_neg (by omega)]

set_option maxHeartbeats 1600000 in
/-- **`redsAt` at `instX86`** (x86-64, certified build), `costs := siteCost reds`. -/
theorem redsAt_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)} {reds rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hin : ∀ j (hj : j < out.funcs.val.length),
      out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val ≤ out.text.val.length)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f ops k c, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[f]? = some ops →
      opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) ≠
        opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = some c →
      ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
        (∃ j, LabelAt ops l j) ∧
        (∀ j, LabelAt ops l j →
          ¬ (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) ≤
              opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f j ∧
            opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f j <
              opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1 + 1))) ∧
        opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k < out.text.val.length ∧
        ∀ x : X86St, x.pc = opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k →
          ∃ taken t, X86Reduction out.text.val x c taken t := by
  intro f ops k c hf hne hc
  simp only [instX86_opAddr_enc] at hne hc ⊢
  obtain ⟨hcs, hN⟩ := verify_certified_narrowKinds st.mach out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hg := funcs_lt_instX86 f ops hf
  have hff : st.mach.functions.val[f]? = some st.mach.functions.val[f] :=
    List.getElem?_eq_getElem hg
  have hops : ops = st.mach.functions.val[f].ops.val := by
    have := (mfIn_instX86 (st := st) (img := img) (out := out) (w := w) (addrs := addrs)
      (bootRet := bootRet) (literals := literals) (bifOfKey := bifOfKey) (dataAddr := dataAddr) f hg).hops
    rw [hf] at this; exact Option.some.inj this
  have hfo : fnOps st.mach f = ops := by rw [VerifyLocalX86.fnOps_of hff, hops]
  have hk : k < (fnOps st.mach f).length := by
    rw [hfo, hops]
    by_contra hk
    exact hne (encAddr_past ht hN hw hff (by omega))
  obtain ⟨imm, l, h1, h2, hcimm, hpos, -, htext⟩ :=
    RedsOpsX86.redsAt_ops ht h hin hdisj (fun p c hc => site_step ht h hc) hg hk hne hc
  -- the step kinds `reds_at` reads (`NarrowKinds` of the certified steps)
  have hnk := EncInX86.narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (s : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some s →
      VerifyLocalX86.NarrowKind s := by
    intro i v j s hv hst
    have := hnk i j s (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hN hw hnk'
  have hkE : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (s : encode.verify.Step) (op : mach.MachOp), st.mach.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some s → f.ops.val[s.first.val]? = some op →
      EffectOp op → s.kind = encode.verify.STEP_OP := by
    intro i f v j s op hf hv hst hop he
    exact hkop i f v j s op hf hv hst hop (EncInX86.effectOp_rule he).1
      (EncInX86.effectOp_rule he).2
  have hbk := VerifyLocalX86.branchKind_of_layout ht hN hw hnk'
  have himm : 0 < imm.val := by omega
  obtain ⟨hlab, hnin, hred⟩ :=
    VerifyRedsAtX86.reds_at ht hN hw hbk hkE hreg hg h1 himm h2
  rw [hfo] at h1 h2 hlab hnin
  refine ⟨imm, l, h1, h2, hlab, hnin, htext, fun x hx => ?_⟩
  obtain ⟨taken, t, hr⟩ := hred x hx
  exact ⟨taken, t, hcimm ▸ hr⟩

end BeamcProofs.Top.RedsAtInstX86
