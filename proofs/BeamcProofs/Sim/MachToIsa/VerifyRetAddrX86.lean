/-
Workflow E, E3-In (x86-64): return addresses inside one function. The step addresses of a
function are one cursor run (`verify_encoded_layout_cursor`), so `encAddr` is monotone over the
op indices; a call step has bytes, so two calls of one function return to different addresses.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEntryX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyCursorX86

/-- **`encAddr` is monotone** over a function's op indices (x86-64, narrow build). -/
theorem encAddr_mono {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      ∀ k k', k ≤ k' → k' ≤ f.ops.val.length → encAddr out addrs i k ≤ encAddr out addrs i k' := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i f hf k k' hkk hk'
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := fn_usize hi
  obtain ⟨hrun, henc, -⟩ := H fi f hf
  have hsl : wit.steps.val.length = prog.functions.val.length := by
    have := layout_fn_count h
    unfold encode.verify.verify_encoded_layout at h
    obtain ⟨all, _, ⟨val, chunks, t0, hwc, -, -, -⟩, -⟩ :=
      VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
        (by simp [alloc.vec.Vec.with_capacity]) h
    exact walk_chunk_steps_len hwc
  obtain ⟨v, hv⟩ : ∃ v, wit.steps.val[fi.val]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
  have hvl := hlen f hf
  rw [henc k (by omega), henc k' hk']
  exact hrun.cur_mono (by simpa [alloc.vec.Vec.deref] using hv) hkk (by omega)

/-- **Return addresses of one function are distinct** (x86-64, narrow build): two call ops
`k < k'` of a function whose steps have bytes (`encAddr k' < encAddr (k' + 1)`) return to
different addresses (`encAddr (k + 1) ≠ encAddr (k' + 1)`). -/
theorem retAddr_inj_fn {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) {i : Nat} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[i]? = some f) {k k' : Nat} (hkk : k < k')
    (hk' : k' < f.ops.val.length)
    (hpos : encAddr out addrs i k' < encAddr out addrs i (k' + 1)) :
    encAddr out addrs i (k + 1) ≠ encAddr out addrs i (k' + 1) := by
  have := encAddr_mono ht h hw i f hf (k + 1) k' (by omega) (by omega)
  omega

/-- A direct call or tail jump has bytes: its next op is 5 bytes on. -/
theorem funcSite_pos {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (htext : out.text.val.length ≤ U32.max)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some op → FuncSite op → st.kind = encode.verify.STEP_OP)
    {i : Nat} (hi : i < prog.functions.val.length) {k : Nat} {op : mach.MachOp}
    (hop : (BeamcProofs.Sim.fnOps prog i)[k]? = some op) (hp : FuncSite op) :
    encAddr out addrs i (k + 1) = encAddr out addrs i k + 5 := by
  obtain ⟨e', st', -, hb, -, -, hstep, -, -, -⟩ := site_func ht h hw htext hkind i hi k op hop hp
  rw [hstep, hb, funcSiteBytes_length hp]

/-- `call r64` has bytes. -/
theorem callInd_pos {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (r : Std.U8) (sp : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallInd r sp) → st.kind = encode.verify.STEP_OP)
    {i : Nat} (hi : i < prog.functions.val.length) {k : Nat} {r : Std.U8} {sp : Std.U32}
    (hop : (BeamcProofs.Sim.fnOps prog i)[k]? = some (.CallInd r sp)) :
    encAddr out addrs i k < encAddr out addrs i (k + 1) := by
  obtain ⟨e', st', h1, -, hstep, -⟩ := site_callInd ht h hw hkind i hi k r sp hop
  obtain ⟨e'', sps, h2, hb⟩ := emit_callInd_bytes ⟨alloc.vec.Vec.new _⟩
    (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
    (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _) (by simp [alloc.vec.Vec.new, U32.max_eq])
  rw [h1] at h2
  have := Result.ok_injective h2
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl, -⟩ := this
  rw [hstep, hb]
  simp [callIndBytes]
