import BeamcProofs.Top.NativeLeaSymX86
import BeamcProofs.Top.NativeLeaSymLitX86
import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Top.NativeFrameDepth
import BeamcProofs.Sim.MachToIsa.VerifyRedsSites

/-!
# `nativeMachEv_x86`'s `leaSym` input at `instX86` (B3, for K2)

At a certified x86-64 run, with the reduction-site table `siteCost reds` as the costs, a
`LeaSym d x` op at the running state runs as one lane to its step's exit (Front B's
`leaSymX_plan`):

* `d < 16` (`hlea`, `CertBridge.hleaSym_of_strict`);
* a literal (ISA-DATA-RELOC) runs as `x86LTSR`'s data step to its symbol's linked address
  (`leaSymLit_plan`), which is `instX86`'s `syms` of it (`x86SymAddrD`), given that its symbol is
  linked (`hlinked`) and its seven bytes carry no other relocation and no site (`litZone`);
* the env layout is ENC-IN's (`encodedInX86_of_certified`), at `instX86`'s op addresses, under
  `x86XSymAddr out`, which is `instX86`'s `syms` (definitionally);
* the step's bytes hold no reduction site: a site decodes to `sub r14, imm` (`83` / `81`,
  `site_debit`) and the op's bytes to `lea` (`8D`), and the decode at one address is unique;
* the named inputs are the plain zone (`zone`, LV's `leaSymXZone`) and, for a literal,
  `hlinked` and `litZone`.
-/

namespace BeamcProofs.Top.LeaSymInstX86

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach)

/-- **`nativeMachEv_x86`'s `leaSym` input at `instX86`** (x86-64, certified build). The strict-check facts (`hreg` ..
`hfr`, `hlea`), the code's quietness, the reds backend's `pc`, `PINNED-SAFE` and
`FRAME-DEPTH` are the statement's own; `zone` is LV's `leaSymXZone`. -/
theorem leaSym_instX86 {World : Type} {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    {abi : EventABI X86St World} {runtime : Runtime World} {redsB : RedsBackend X86St}
    {dep : Nat → Nat → Bool}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      st.mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hlea : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (sym : mach.SymRef),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.LeaSym d sym) → d.val < 16)
    (hlinked : ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
      ∀ (k : Nat) d n, f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
        ∃ a, dataAddr (symRefName st.mach (.Literal n)) = some a)
    (quiet : CodeQuietX86 out.text.val abi) (pcOf : ∀ s, redsB.pc s = s.pc)
    (P : PinnedSafe pinnedX86Cut (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
    (D : FrameDepth (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog dep)
    (zone : ∀ f k d x,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.LeaSym d x) →
      (∀ n, x ≠ .Literal n) →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = none →
      X86PlainZone out.text.val out.relocs.val (siteCost reds)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) k))
    (litZone : ∀ f k d n,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k =
        some (.LeaSym d (.Literal n)) →
      X86DataLeaZone out.relocs.val (siteCost reds) (symRefName st.mach (.Literal n))
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)) :
    ∀ (t : EventState X86St World) (ms : MachEv.State World) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world →
      IsaMachEvRelX86 Sim.F0.AbiWitness.abiReal
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms t.cpu →
      TopRet Sim.F0.AbiWitness.abiReal dep (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms →
      TopFacts dep (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms →
      Guard Arch.x86 Sim.F0.AbiWitness.abiReal (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog
        ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).tbl World) ms →
      HeapRegOk Sim.F0.AbiWitness.abiReal (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms →
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt ms.func ms.m.pc =
        some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge out.text.val out.relocs.val dataAddr abi runtime redsB (siteCost reds))
          (EventFinal abi) n t u ∧
        X86Exit out.text.val out.relocs.val dataAddr abi runtime redsB (siteCost reds) Sim.F0.AbiWitness.abiReal
          (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog
          ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).tbl World)
          bootRet.toNat dep (fun _ _ => true) ms u := by
  intro t ms d sym running pending hw rel top facts guard hb hop
  obtain ⟨hlt, hopF⟩ := opAt_mach (P := (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
    (mp := st.mach) rfl hop
  have hf : st.mach.functions.val[ms.func]? = some st.mach.functions.val[ms.func] :=
    List.getElem?_eq_getElem hlt
  have hfo := VerifyLocalX86.fnOps_of hf
  have fn : (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[ms.func]? =
      some (fnOps st.mach ms.func) := by
    simp [instX86, hfo, hf]
  have hopO : st.mach.functions.val[ms.func].ops.val[ms.m.pc]? = some (.LeaSym d sym) := by
    rw [← hfo]; exact hopF
  -- ENC-IN's env layout at the instance's op addresses
  obtain ⟨-, -, -, envL0⟩ :=
    EncInX86.encodedInX86_of_certified ht h hreg hfreg hpreg hmask hfr ms.func hlt
  have ea : opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms.func =
      encAddr out addrs ms.func := funext fun k => instX86_opAddr_enc _ _
  rw [← ea] at envL0
  have hd : d.val < 16 := hlea _ _ _ _ _ hf hopO
  have mstep : MachStep (fnOps st.mach ms.func) ms.m (ms.m.set d.val (ms.m.env.syms sym)).adv :=
    MachStep.leaSym hopF (by unfold IsGpr; omega)
  have depth : dep ms.func (ms.m.set d.val (ms.m.env.syms sym)).adv.pc = dep ms.func ms.m.pc := by
    have := D.next _ _ _ hop (by unfold DepthKeeping; simp)
    simpa [MState.adv, MState.set] using this
  -- a literal: the data step to its linked address (ISA-DATA-RELOC)
  by_cases hlit : ∃ n, sym = .Literal n
  · obtain ⟨n, rfl⟩ := hlit
    obtain ⟨a, ha⟩ := hlinked _ _ hf _ _ _ hopO
    exact leaSymLit_plan (tbl := (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).tbl World)
      (ret := bootRet.toNat) (start := fun _ _ => true) (runtime := runtime)
      quiet pcOf running pending hw rel top facts guard fn envL0 ha
      (by simp [instX86, x86ConstsOf, x86SymAddrD, ha]) P hb (fun _ _ => rfl) hopF hd
      mstep depth (litZone _ _ _ _ hop)
  have hx : ∀ n, sym ≠ .Literal n := fun n hn => hlit ⟨n, hn⟩
  -- no reduction site on the `lea`'s bytes
  have nosite : siteCost reds
      (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms.func ms.m.pc) = none := by
    cases hc : siteCost reds
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog ms.func ms.m.pc) with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨disp, hcode, -, -⟩ := envL0.leaSymX ms.m.pc d sym hopF hx
      obtain ⟨imm, bs, hat, -, -, hdec⟩ := VerifyRedsSites.site_debit ht h hc
      obtain ⟨-, he⟩ := x86_decode_boundary hat hdec hcode (lea_rip_decode d disp)
      unfold immForm at he
      split at he <;> simp at he
  exact leaSymX_plan (tbl := (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).tbl World)
    (ret := bootRet.toNat) (start := fun _ _ => true) (runtime := runtime)
    quiet pcOf running pending hw rel top facts guard fn envL0 (by cases sym <;> first | rfl | exact absurd rfl (hx _)) P hb (fun _ _ => rfl) hopF hx hd
    mstep depth (zone _ _ _ _ hop hx nosite).body

end BeamcProofs.Top.LeaSymInstX86
