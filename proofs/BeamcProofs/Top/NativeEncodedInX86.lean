import BeamcProofs.Top.NativeEncodedIn
import BeamcProofs.Sim.MachToIsa.VerifyBranchLayoutX86
import BeamcProofs.Sim.MachToIsa.VerifyKindX86
import BeamcProofs.Sim.MachToIsa.VerifyLocalStraightX86
import BeamcProofs.Sim.MachToIsa.VerifyLocalEnvX86
import BeamcProofs.Sim.MachToIsa.VerifyEnvSymX
import BeamcProofs.Sim.MachToIsa.VerifyLocalPrimX86
import BeamcProofs.Sim.MachToIsa.VerifySiteCallX86
import BeamcProofs.Sim.MachToIsa.VerifySiteFuncX86
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86

/-!
# `ENC-IN-X86` from `verify_encoded_layout` (Front B, E3-In x86)

`encodedInX86_of_layout`: an accepted x86-64 layout with `NarrowKinds` steps gives, for every
function, the four parts of `EncodedInX86`: the local layout (labels, straight ops, `Jmp` / `Jcc`),
the site clause and the step length of every `SiteOp`, and the env ops' layout.

It still takes named premises, each the statement of an open row, to be dropped when the row
lands:
- `NarrowWit`: every step has `out = OUT_NONE`, `count = 1`, and a `Label` step is an `OP` step
  (V1b, `verify_certified_narrowKinds`);
- `hreg` / `hfreg` / `hpreg`: the register classes (`ENCODE-ENV-REGCLASS`);
- `hmask` / `hfr`: the saved-CSR mask and the frame sizes (`FrameFits`, the cert check);
- `hpk`: a `PrimDesc` sits on a `PRIM` step (V1b, the certified build);
-/

namespace BeamcProofs.Top.EncInX86

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Top (encAddr fnMask x86OpsStateMask X86InField x86ReqPos X86SiteAt SiteOp
  NarrowKinds X86EnvOk x86XSymAddr x86FuncAddr)
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit NarrowKind NotRuleOp PlainSite FuncSite
  funcSiteCallee x86StMask)

theorem encAddr_eq : BeamcProofs.Top.encAddr = BeamcProofs.Sim.VerifyLocalX86.encAddr := rfl

theorem stMask_eq (m : Std.U8) : x86OpsStateMask m = x86StMask m := rfl

/-- Clause 5 (LV, `layout_code_noreloc`): no relocation lies on a site op's bytes outside its
fields. -/
def SiteNoReloc (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)) : Prop :=
  ∀ i < prog.functions.val.length, ∀ k op r, (fnOps prog i)[k]? = some op → SiteOp op →
    encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask prog i)) (oneOp op)
      0#usize 0#u32 = .ok r →
    ∀ q < r.2.1.buf.val.length,
      ¬ X86InField (r.2.2.func_fixups.val.map (fun x => x.pos.val) ++ r.2.2.relocs.val.map x86ReqPos) q →
      ∀ rr ∈ out.relocs.val, rr.offset.val ≠ encAddr out addrs i k + q

theorem bytesAt_get {code : List Std.U8} {addr : Nat} {bs : List Std.U8}
    (h : X86BytesAt code addr bs) :
    addr + bs.length ≤ code.length ∧ ∀ k < bs.length, code[addr + k]? = bs[k]? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  refine ⟨by simp only [List.length_append]; omega, fun k hk => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- A site op without fields: its emitted bytes at `addr`. -/
theorem siteAt_plain {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8}
    {r : Std.Usize × encode.x86_64.X86Emitter × encode.x86_64.OpsState}
    (hem : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op)
      0#usize 0#u32 = .ok r)
    (hb : X86BytesAt code addr r.2.1.buf.val)
    (hff : r.2.2.func_fixups.val = []) (hrl : r.2.2.relocs.val = [])
    (hnr : ∀ q < r.2.1.buf.val.length,
      ¬ X86InField (r.2.2.func_fixups.val.map (fun x => x.pos.val) ++ r.2.2.relocs.val.map x86ReqPos) q →
      ∀ rr ∈ relocs, rr.offset.val ≠ addr + q) :
    X86SiteAt prog code relocs funcAddr addr op mask := by
  obtain ⟨hlen, hget⟩ := bytesAt_get hb
  refine ⟨r, hem, hlen, fun k hk _ => hget k hk, ?_, ?_, hnr⟩
  · rw [hff]; simp
  · rw [hrl]; simp

/-- A direct call or tail jump: one function fixup at byte 1. -/
theorem siteAt_func {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8}
    {r : Std.Usize × encode.x86_64.X86Emitter × encode.x86_64.OpsState}
    (hem : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op)
      0#usize 0#u32 = .ok r)
    (hlen : addr + r.2.1.buf.val.length ≤ code.length)
    (hget : ∀ q < r.2.1.buf.val.length, ¬ (1 ≤ q ∧ q < 5) → code[addr + q]? = r.2.1.buf.val[q]?)
    (p g : Std.U32) (hp : p.val = 1)
    (hff : r.2.2.func_fixups.val = [⟨p, g⟩]) (hrl : r.2.2.relocs.val = [])
    (hsf : r.2.2.sym_fixups.val = [])
    (hth : ∀ S, abi_names.native_thunk.thunk_symbol g = .ok (some S) →
      RelocAtX86 relocs (addr + 1) S)
    (hdir : abi_names.native_thunk.thunk_symbol g = .ok none →
      ∃ d : BitVec 32, X86BytesAt code (addr + 1) (le32 d) ∧
        x86Target (addr + 1) 4 d = some (funcAddr g.val))
    (hnr : ∀ q < r.2.1.buf.val.length,
      ¬ X86InField (r.2.2.func_fixups.val.map (fun x => x.pos.val) ++ r.2.2.relocs.val.map x86ReqPos) q →
      ∀ rr ∈ relocs, rr.offset.val ≠ addr + q) :
    X86SiteAt prog code relocs funcAddr addr op mask := by
  refine ⟨r, hem, hlen, fun k hk hnf => hget k hk ?_, ?_, ?_, hnr⟩
  · rintro ⟨h1, h2⟩
    rw [hff, hrl, hsf] at hnf
    exact hnf ⟨p.val, by simp, by omega, by omega⟩
  · rw [hff]
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨fun S hS => ?_, fun hS => ?_⟩
    · show RelocAtX86 relocs (addr + p.val) S
      rw [hp]; exact hth S hS
    · show ∃ d : BitVec 32, X86BytesAt code (addr + p.val) (le32 d) ∧
        x86Target (addr + p.val) 4 d = some (funcAddr g.val)
      rw [hp]; exact hdir hS
  · rw [hrl]; simp

theorem siteOp_cases {op : mach.MachOp} (hs : SiteOp op) :
    PlainSite op ∨ FuncSite op ∨ ∃ r sp, op = .CallInd r sp := by
  cases op <;> simp_all [SiteOp, PlainSite, FuncSite]

theorem effectOp_rule {op : mach.MachOp} (h : EffectOp op) :
    (∀ l, op ≠ .Label l) ∧ NotRuleOp op := by
  cases op <;> simp_all [EffectOp, NotRuleOp]

theorem envOp_rule {op : mach.MachOp} (hn : ∀ d l, op ≠ .PrimDesc d l) (h : EnvEffectOp op) :
    (∀ l, op ≠ .Label l) ∧ NotRuleOp op := by
  cases op <;> simp_all [EnvEffectOp, NotRuleOp]

theorem plainSite_rule {op : mach.MachOp} (h : PlainSite op) :
    (∀ l, op ≠ .Label l) ∧ NotRuleOp op := by
  cases op <;> simp_all [PlainSite, NotRuleOp]

theorem funcSite_rule {op : mach.MachOp} (h : FuncSite op) :
    (∀ l, op ≠ .Label l) ∧ NotRuleOp op := by
  cases op <;> simp_all [FuncSite, NotRuleOp]

theorem callInd_rule (r : Std.U8) (sp : Std.U32) :
    (∀ l, mach.MachOp.CallInd r sp ≠ .Label l) ∧ NotRuleOp (.CallInd r sp) := by
  simp [NotRuleOp]

/-- **Every op is in one of `EncodedInX86`'s clauses** (or E4's): a local straight data op
(`EffectOp`, `X86LocalLayout.straight` when it has a `MachStep`; one without a `MachStep` has no
Mach step to simulate), an env op (`X86EnvLayout`), a label or local branch (`X86LocalLayout`),
a `SiteOp` (site clause and step length), or a runtime-call site (`CallRt` / `GrowStack`, E4's
`rtCallAt` / `growAt`). -/
theorem op_partition (op : mach.MachOp) :
    EffectOp op ∨ EnvEffectOp op ∨ (∃ l, op = .Label l) ∨ (∃ l, op = .Jmp l) ∨
      (∃ c l, op = .Jcc c l) ∨ SiteOp op ∨ (∃ s n, op = .CallRt s n) ∨
      ∃ fr, op = .GrowStack fr := by
  cases op <;> simp [EffectOp, EnvEffectOp, SiteOp]

/-- **Clause 5 wired** (`ENC-IN-SITE-NORELOC`): when `verify_encoded_layout` accepts (narrow
build), no relocation lies on a site op's bytes outside its fields. Each site lemma names the
op's prepared expectation; LV's `layout_code_noreloc` puts no relocation window on its bytes
outside the expectation's fields, which are the emitter's fixups. -/
theorem siteNoReloc_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog w)
    (hkP : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      PlainSite op → st.kind = encode.verify.STEP_OP)
    (hkF : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      FuncSite op → st.kind = encode.verify.STEP_OP)
    (hkC : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (r : Std.U8) (sp : Std.U32),
      prog.functions.val[i]? = some f → w.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallInd r sp) → st.kind = encode.verify.STEP_OP)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) :
    SiteNoReloc prog out addrs := by
  have htext := VerifyLocalX86.layout_text_len h
  have hno := VerifyLocalX86.layout_code_noreloc ht h hw
  -- a byte under no relocation window is no relocation's offset
  have hoff : ∀ p, VerifyLocalX86.NoRelocAt out.relocs.val p → ∀ rr ∈ out.relocs.val, rr.offset.val ≠ p :=
    fun p hn rr hrr he => hn rr hrr ⟨by omega, by
      have := BeamcProofs.Sim.relocWidth_pos rr.kind
      simp only [VerifyLocalX86.relocWidth]; omega⟩
  intro i hi k op r hop hs hem q hq hqf rr hrr
  rcases siteOp_cases hs with hp | hf | ⟨r0, sp, rfl⟩
  · obtain ⟨e', hem', hb, -, fi, pf, ex, rfl, hpf, hex, hexb, hexf⟩ :=
      VerifyLocalX86.site_plain ht h hw hkP hmask hfr i hi k op hop hp
    have he := Result.ok_injective (hem.symm.trans hem')
    subst he
    have hbl : ex.bytes.val.length ≤ U32.max := by
      rw [hexb]; have := (bytesAt_get hb).1; omega
    exact hoff _ (hno fi pf k ex hpf hex hbl q (by rw [hexb]; exact hq) (by rw [hexf]; simp)) rr hrr
  · obtain ⟨e', st', hem', -, hlen, -, -, -, -, fi, pf, ex, rfl, hpf, hex, hexb, hexf⟩ :=
      VerifyLocalX86.site_func ht h hw htext hkF i hi k op hop hf
    have he := Result.ok_injective (hem.symm.trans hem')
    subst he
    have hbl : ex.bytes.val.length ≤ U32.max := by rw [hexb]; omega
    refine hoff _ (hno fi pf k ex hpf hex hbl q (by rw [hexb]; exact hq) fun fl hfl hin => ?_) rr hrr
    obtain ⟨x, hx, hxp⟩ := hexf fl hfl
    exact hqf ⟨x.pos.val, List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩), by omega, by omega⟩
  · obtain ⟨e', st', hem', hb, -, fi, pf, ex, rfl, hpf, hex, hexb, hexf⟩ :=
      VerifyLocalX86.site_callInd ht h hw hkC i hi k r0 sp hop
    have he := Result.ok_injective (hem.symm.trans hem')
    subst he
    have hbl : ex.bytes.val.length ≤ U32.max := by
      rw [hexb]; have := (bytesAt_get hb).1; omega
    exact hoff _ (hno fi pf k ex hpf hex hbl q (by rw [hexb]; exact hq) (by rw [hexf]; simp)) rr hrr

/-- **`ENC-IN-X86`, assembled.** -/
theorem encodedInX86_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64) (hnk : NarrowKinds w)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog w)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hpk : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → w.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.PrimDesc d l) → st.kind = encode.verify.STEP_PRIM) :
    ∀ i < prog.functions.val.length,
      X86LocalLayout (fnOps prog i) out.text.val (encAddr out addrs i) (NotEnvAt (fnOps prog i)) ∧
      (∀ k op, (fnOps prog i)[k]? = some op → SiteOp op →
        X86SiteAt prog out.text.val out.relocs.val (x86FuncAddr out) (encAddr out addrs i k) op
          (fnMask prog i)) ∧
      (∀ k op r, (fnOps prog i)[k]? = some op → SiteOp op →
        encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask prog i)) (oneOp op)
          0#usize 0#u32 = .ok r →
        encAddr out addrs i (k + 1) = encAddr out addrs i k + r.2.1.buf.val.length) ∧
      X86EnvLayout (fnOps prog i) out.text.val out.relocs.val (encAddr out addrs i)
        (X86EnvOk prog out w i) (x86SymLitName prog) (x86XSymAddr out) := by
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st → NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht h hw hnk'
  have hkE : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      EffectOp op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (effectOp_rule he).1 (effectOp_rule he).2
  have hkEnv : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → EnvEffectOp op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop hnp he
    exact hkop i f v j st op hf hv hst hop (envOp_rule hnp he).1 (envOp_rule hnp he).2
  have hkP : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      PlainSite op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (plainSite_rule he).1 (plainSite_rule he).2
  have hkF : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      FuncSite op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (funcSite_rule he).1 (funcSite_rule he).2
  have hkC : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (r : Std.U8) (sp : Std.U32),
      prog.functions.val[i]? = some f → w.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallInd r sp) → st.kind = encode.verify.STEP_OP := by
    intro i f v j st r sp hf hv hst hop
    exact hkop i f v j st _ hf hv hst hop (callInd_rule r sp).1 (callInd_rule r sp).2
  have htext := VerifyLocalX86.layout_text_len h
  have hnr := siteNoReloc_of_layout ht h hw hkP hkF hkC hmask hfr
  have hbk := VerifyLocalX86.branchKind_of_layout ht h hw hnk'
  intro i hi
  -- every site op: its emitted bytes, their site clause and the next op's address
  have hS : ∀ k op, (fnOps prog i)[k]? = some op → SiteOp op → ∃ r,
      encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask prog i)) (oneOp op)
        0#usize 0#u32 = .ok r ∧
      encAddr out addrs i (k + 1) = encAddr out addrs i k + r.2.1.buf.val.length ∧
      X86SiteAt prog out.text.val out.relocs.val (x86FuncAddr out) (encAddr out addrs i k) op
        (fnMask prog i) := by
    intro k op hop hs
    rcases siteOp_cases hs with hp | hf | ⟨r, sp, rfl⟩
    · obtain ⟨e', hem, hb, hnx, -⟩ := VerifyLocalX86.site_plain ht h hw hkP hmask hfr i hi k op hop hp
      exact ⟨_, hem, hnx, siteAt_plain hem hb rfl rfl (hnr i hi k op _ hop hs hem)⟩
    · obtain ⟨e', st', hem, -, hlen, hget, hnx, hth, hdir, -⟩ :=
        VerifyLocalX86.site_func ht h hw htext hkF i hi k op hop hf
      obtain ⟨e2, st2, p, hem2, -, hp1, hff, hrl, hsf, -, -⟩ := VerifyLocalX86.emit_funcSite
        ⟨alloc.vec.Vec.new _⟩
        (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
        (oneOp op) 0#usize 0#u32 (oneOp_get _) hf (by simp [alloc.vec.Vec.new, U32.max_eq])
        (by simp [x86StMask, x86OpsState0, alloc.vec.Vec.new, U32.max_eq])
      rw [hem] at hem2
      have he := Result.ok_injective hem2
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      refine ⟨_, hem, hnx, siteAt_func hem hlen hget p (funcSiteCallee op)
        (by simpa [alloc.vec.Vec.new] using hp1) (by rw [hff]; rfl) (by rw [hrl]; rfl)
        (by rw [hsf]; rfl) hth hdir (hnr i hi k op _ hop hs hem)⟩
    · obtain ⟨e', st', hem, hb, hnx, -⟩ := VerifyLocalX86.site_callInd ht h hw hkC i hi k r sp hop
      obtain ⟨e2, sps, hem2, -⟩ := VerifyLocalX86.emit_callInd_bytes ⟨alloc.vec.Vec.new _⟩
        (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
        (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _)
        (by simp [alloc.vec.Vec.new, U32.max_eq])
      rw [hem] at hem2
      have he := Result.ok_injective hem2
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact ⟨_, hem, hnx, siteAt_plain hem hb rfl rfl (hnr i hi k _ _ hop hs hem)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · exact fun k l hl => VerifyLocalX86.local_label ht h hw i hi k l hl
  · intro k op hown hop hls
    exact VerifyLocalX86.local_straight ht h hw hkE hreg i hi k op
      (by simpa [NotEnvAt, hop] using hown) hop hls
  · exact fun k l _ hop => VerifyBranchLayoutX86.local_jmp ht h hw hbk htext i hi k l hop
  · exact fun k cc l _ hop => VerifyBranchLayoutX86.local_jcc ht h hw hbk htext i hi k cc l hop
  · intro k op hop hs
    obtain ⟨_, _, _, hsite⟩ := hS k op hop hs
    exact hsite
  · intro k op r hop hs hr
    obtain ⟨r0, hem, hnx, -⟩ := hS k op hop hs
    rw [hem] at hr
    rw [← Result.ok_injective hr]
    exact hnx
  · intro k op hop he hnl
    cases op <;> simp only [EnvEffectOp] at he
    case DivRem rem =>
      obtain ⟨bs, hb, hnx, hblk⟩ :=
        VerifyLocalX86.local_env_divNeg ht h hw hkEnv hfreg i hi k _ hop (Or.inl ⟨rem, rfl⟩)
      exact ⟨bs, hb, hnx, hblk.mono fun m hm => ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩
    case FloatNeg d s =>
      obtain ⟨bs, hb, hnx, hblk⟩ :=
        VerifyLocalX86.local_env_divNeg ht h hw hkEnv hfreg i hi k _ hop (Or.inr ⟨d, s, rfl⟩)
      exact ⟨bs, hb, hnx, hblk.mono fun m hm => ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩
    case PrimDesc d l =>
      obtain ⟨bs, hb, hnx, hblk, hlt⟩ :=
        VerifyLocalX86.local_env_primDesc ht h hw hpk hpreg i hi k d l hop
      exact ⟨bs, hb, hnx, hblk.mono fun m hm => ⟨hm.1, hm.2.2.2.2 l hlt⟩⟩
    case LeaSym d sym => exact absurd rfl (hnl d sym)
  · exact fun k d n hop => VerifyLocalX86.local_env_leaLit ht h hw hkEnv i hi k d n hop
  · exact VerifyLocalX86.local_env_leaX ht h hw hkEnv i hi

end BeamcProofs.Top.EncInX86
