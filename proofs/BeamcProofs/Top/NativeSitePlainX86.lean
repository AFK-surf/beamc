import BeamcProofs.Top.NativeLeaSymXZoneX86
import BeamcProofs.Top.NativeOpFacts
import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Sim.MachToIsa.VerifySiteX86
import BeamcProofs.Sim.MachToIsa.VerifySiteCallX86
import BeamcProofs.Sim.MachToIsa.VerifySiteFuncX86

/-!
# The plain zone of a site op (x86-64, certified build; B3 for LV's `sitePlain`)

A site op (`SiteOp`: the calls and tail jumps through a function or a register, the frame ops,
`Ret`, `Trap`) at op `k` of function `f`, with a nonzero frame and a direct callee in range (so no
native thunk), has `L ≥ 1` bytes at `A = encAddr f k` and op `k + 1` at `A + L`; its zone
`[A, localEnd k) = [A, A + L)` is plain:

* **no relocation** on its bytes: the validator marks every byte of the expectation code
  (`layout_code_noreloc_fields`; the plain sites and `call r64` have no field), except a direct
  call's or tail jump's `rel32` (bytes 1–4), which is the named input `callField`;
* the instruction decoded at `A` is the op's first one (`ret`, `ud2`, `push` / `sub rsp`,
  `add rsp` / `pop`, `call` / `jmp r64`, `call` / `jmp rel32`), inside the op's bytes;
* **no reduction site**: a site is the address of some op `j` with bytes (L1's `site_step`); in
  `f`, `j < k` ends by `A`, `j = k` would make op `k` the debit (no site op), `j > k` starts at
  `A + L` or later; another function's text range is disjoint (`hdisj`).
-/

namespace BeamcProofs.Top.SitePlainX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach layout_funcs_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range noRelocAt_off noRelocIn_of_at)
open BeamcProofs.Sim.VerifyLocalX86 (PlainSite FuncSite x86StMask plainSiteBytes funcSiteBytes
  funcSiteCallee)

/-- An instruction whose first byte is `E8` / `E9` is `call` / `jmp rel32`: five bytes. -/
theorem decode_rel32_len {b : Std.U8} {rest : List Std.U8} {i : X86.Inst}
    (hb : b = 232#u8 ∨ b = 233#u8) (hd : decodeX86 ((b :: rest).map (·.bv)) = some i) :
    rest.length = 4 := by
  rcases hb with rfl | rfl <;>
    rcases rest with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, r⟩⟩⟩⟩⟩ <;>
    simp (config := { decide := true }) [decodeX86, kind] at hd ⊢

/-- **A plain zone from the op's bytes**: `L ≥ 1` bytes at `A`, under no relocation, with no
site, whose first instruction `bs0` lies inside them. -/
theorem zone_of_bytes {code : List Std.U8} {relocs : List encode.Relocation}
    {costs : Nat → Option Nat} {A L : Nat} {bs0 : List Std.U8} {i0 : X86.Inst}
    (hlen : A + L ≤ code.length) (hb0 : X86BytesAt code A bs0)
    (hd0 : decodeX86 (bs0.map (·.bv)) = some i0) (hb0L : bs0.length ≤ L)
    (hno : ∀ q < L, VerifyLocalX86.NoRelocAt relocs (A + q))
    (hcost : ∀ p, A ≤ p → p < A + L → costs p = none) :
    X86PlainZone code relocs costs A (A + L) := by
  have hnoIn : ∀ q n, 0 < n → A ≤ q → q + n ≤ A + L → NoRelocIn relocs q n := by
    intro q n hn0 hq hn
    exact noRelocIn_of_at hn0 fun y hy1 hy2 => by
      have := hno (y - A) (by omega)
      rwa [show A + (y - A) = y by omega] at this
  have hnoExt : ∀ q, VerifyLocalX86.NoRelocAt relocs (q + 1) → ¬ X86ExternAt code relocs q := by
    rintro q hq ⟨⟨S, r, hr, ho, -⟩, -⟩
    exact noRelocAt_off hq r hr ho
  have hpos : 0 < bs0.length := by
    cases bs0 with
    | nil => simp [decodeX86] at hd0
    | cons => simp
  refine ⟨hlen, ⟨fun hx => ?_, fun bs i hb hd => ?_⟩,
    fun p hp1 hp2 => ⟨hcost p hp1 hp2, fun h5 => ?_, fun bs i hb hd hle => ?_⟩⟩
  · -- an external branch at `A` is the op's first instruction (`call` / `jmp rel32`, 5 bytes)
    obtain ⟨hes, h5', hbyte⟩ := hx
    have h1 : 1 < L := by
      obtain ⟨pre, post, he, hpl⟩ := hb0
      rcases bs0 with _ | ⟨b, rest⟩
      · simp at hpos
      · have hcb : code[A]? = some b := by rw [he, ← hpl]; simp
        have hb : b = 232#u8 ∨ b = 233#u8 := by
          rcases hbyte with hb | hb <;> rw [hcb, Option.some.injEq] at hb <;> simp [hb]
        have := decode_rel32_len hb hd0
        simp at hb0L; omega
    exact hnoExt A (hno 1 h1) ⟨hes, h5', hbyte⟩
  · obtain ⟨rfl, -⟩ := x86_decode_boundary hb hd hb0 hd0
    exact hnoIn A bs.length hpos (le_refl _) (by omega)
  · refine hnoExt p ?_
    have := hno (p + 1 - A) (by omega)
    rwa [show A + (p + 1 - A) = p + 1 by omega] at this
  · refine hnoIn p bs.length ?_ hp1 hle
    cases bs with
    | nil => simp [decodeX86] at hd
    | cons => simp

/-- A dummy machine state (`rspImm_exec` reads none of it for the decode). -/
private def st0 : X86St := { pc := 0, r := fun _ => 0, flags := ⟨none, none, none, none, none⟩ }

theorem x86CsrSaved_stack (m r : Nat) (h : r ∈ x86CsrSaved m) : StackReg r := by
  unfold x86CsrSaved at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h <;> split at h <;> simp at h <;> subst h <;> simp [StackReg]

/-- **The first instruction of a nonzero frame op** lies inside its bytes. -/
theorem frame_first (enter : Bool) (fr m : Nat) (hfr : fr ≠ 0) (hlt : fr < 2 ^ 31) :
    ∃ bs0 rest i0, (if enter then frameEnterBytes fr m else frameExitBytes fr m) = bs0 ++ rest ∧
      decodeX86 (bs0.map (·.bv)) = some i0 := by
  have hrem : frameRem fr m ≤ fr := by unfold frameRem; omega
  cases enter with
  | true =>
    simp only [ite_true, frameEnterBytes, if_neg hfr]
    rcases hc : (x86CsrSaved m).reverse with _ | ⟨r, rs⟩
    · have h0 : x86CsrSaved m = [] := List.reverse_eq_nil_iff.mp hc
      have : frameRem fr m = fr := by simp [frameRem, h0]
      rw [this, if_neg hfr]
      obtain ⟨i, hi, -⟩ := rspImm_exec .Sub 236#u8 (.inl ⟨rfl, rfl⟩) fr hlt st0
      exact ⟨_, [], i, by simp, hi⟩
    · have hr : r ∈ x86CsrSaved m := by
        have : r ∈ (x86CsrSaved m).reverse := by rw [hc]; simp
        simpa using this
      refine ⟨pushBytes r, rs.flatMap pushBytes ++
        (if frameRem fr m = 0 then [] else rspImmBytes 236#u8 (frameRem fr m)), _, ?_,
        decode_pushBytes r (x86CsrSaved_stack m r hr)⟩
      simp [List.flatMap_cons, List.append_assoc]
  | false =>
    simp only [Bool.false_eq_true, ite_false, frameExitBytes, if_neg hfr]
    by_cases h0 : frameRem fr m = 0
    · rw [if_pos h0]
      rcases hc : x86CsrSaved m with _ | ⟨r, rs⟩
      · exfalso; simp [frameRem, hc] at h0; omega
      · have hr : r ∈ x86CsrSaved m := by rw [hc]; simp
        exact ⟨popBytes r, rs.flatMap popBytes, _, by simp [List.flatMap_cons],
          decode_popBytes r (x86CsrSaved_stack m r hr)⟩
    · rw [if_neg h0]
      obtain ⟨i, hi, -⟩ := rspImm_exec .Add 196#u8 (.inr ⟨rfl, rfl⟩) (frameRem fr m) (by omega) st0
      exact ⟨_, _, i, rfl, hi⟩

set_option maxHeartbeats 2000000 in
/-- **`sitePlain`** (x86-64, certified build): the zone of a site op with a nonzero frame and a
direct callee in range is plain. `callField` (named): no relocation over a direct call's or tail
jump's resolved `rel32`. -/
theorem sitePlain_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = VerifyLocalX86.encAddr out addrs g k)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), mp.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mp.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val))
    (callField : ∀ f k op, P.opAt f k = some op → FuncSite op →
      (funcSiteCallee op).val < P.funcs.length →
      ∀ q < 4, VerifyLocalX86.NoRelocAt out.relocs.val (opAddrOf P f k + 1 + q)) :
    ∀ f k op, P.opAt f k = some op → SiteOp op →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      (∀ g n, op = .CallFunc g n → reservedThunk g.val = none ∧ g.val < P.funcs.length) →
      (∀ g, op = .TailJmpFunc g → reservedThunk g.val = none ∧ g.val < P.funcs.length) →
      X86PlainZone out.text.val out.relocs.val (siteCost reds) (opAddrOf P f k)
        (localEnd (opAddrOf P f) k) := by
  obtain ⟨hcs, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hfl := layout_funcs_len hN
  have hmono := VerifyLocalX86.encAddr_mono ht hN hw
  have htext := VerifyLocalX86.layout_text_len hN
  have hnf := OpFactsX86Cert.verify_certified_nfuncs h
  -- the site ops' steps are `STEP_OP` (as `encodedInX86_of_layout`)
  have hnk := EncInX86.narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hN hw hnk'
  have hkP : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), mp.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      PlainSite op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (EncInX86.plainSite_rule he).1
      (EncInX86.plainSite_rule he).2
  have hkF : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), mp.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      FuncSite op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (EncInX86.funcSite_rule he).1
      (EncInX86.funcSite_rule he).2
  have hkC : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (r : Std.U8) (sp : Std.U32),
      mp.functions.val[i]? = some f → w.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallInd r sp) → st.kind = encode.verify.STEP_OP := by
    intro i f v j st r sp hf hv hst hop
    exact hkop i f v j st _ hf hv hst hop (EncInX86.callInd_rule r sp).1
      (EncInX86.callInd_rule r sp).2
  intro f k op hop hsite hfr0 hcall htail
  obtain ⟨hlt, hopF⟩ := opAt_mach hfuncs hop
  have hfun : opAddrOf P f = VerifyLocalX86.encAddr out addrs f := funext (haddr f)
  have hPl : P.funcs.length = mp.functions.val.length := by rw [hfuncs]; simp
  have hff : mp.functions.val[f]? = some mp.functions.val[f] := List.getElem?_eq_getElem hlt
  have hopk : mp.functions.val[f].ops.val[k]? = some op := by
    rw [← VerifyLocalX86.fnOps_of hff]; exact hopF
  have hkl : k < mp.functions.val[f].ops.val.length := (List.getElem?_eq_some_iff.mp hopk).1
  have hm8 := hmask f _ hff
  have hmg : ((mp.functions.val[f]?).map (·.saved_csr_mask)).getD 0#u8 =
      mp.functions.val[f].saved_csr_mask := by simp [hff]
  -- the op's bytes: `L ≥ 1` of them at `A`, the next op at `A + L`, all but a direct callee's
  -- `rel32` code, and the first instruction inside them
  obtain ⟨L, bs0, i0, hL, hnext, hlenL, hb0, hd0, hb0L, hnoL⟩ :
      ∃ L bs0 i0, 0 < L ∧
        VerifyLocalX86.encAddr out addrs f (k + 1) = VerifyLocalX86.encAddr out addrs f k + L ∧
        VerifyLocalX86.encAddr out addrs f k + L ≤ out.text.val.length ∧
        X86BytesAt out.text.val (VerifyLocalX86.encAddr out addrs f k) bs0 ∧
        decodeX86 (bs0.map (·.bv)) = some i0 ∧ bs0.length ≤ L ∧
        ∀ q < L, VerifyLocalX86.NoRelocAt out.relocs.val (VerifyLocalX86.encAddr out addrs f k + q) := by
    obtain ⟨fi, hfi⟩ := VerifyLocalX86.fn_usize hlt
    have hplain_noreloc : ∀ (pf : encode.verify.PreparedFunc) (ex : encode.verify.Expect),
        encode.verify.prepare_function mp w out.target fi = ok (.Ok pf) →
        pf.x86.val[k]? = some (some ex) → ex.fields.val = [] →
        VerifyLocalX86.encAddr out addrs f k + ex.bytes.val.length ≤ out.text.val.length →
        ∀ q < ex.bytes.val.length,
          VerifyLocalX86.NoRelocAt out.relocs.val (VerifyLocalX86.encAddr out addrs f k + q) := by
      intro pf ex hprep hej hfs hle q hq
      have := VerifyLocalX86.layout_code_noreloc_fields ht hN hw fi pf k ex hprep hej
        (by simp only [U32.max_eq] at htext ⊢; omega) q hq
        (by intro fl hfl; rw [hfs] at hfl; simp at hfl)
      rwa [hfi] at this
    by_cases hp : PlainSite op
    · -- `ret`, `ud2`, the frame ops, `jmp r64`
      obtain ⟨e', hem, hbytes, hnx, fi', pf, ex, hfi', hprep, hej, hbs, hfs⟩ :=
        VerifyLocalX86.site_plain ht hN hw hkP hmask hfr f hlt k op hopF hp
      have hfi'' : fi' = fi := UScalar.eq_of_val_eq (by rw [hfi', hfi])
      subst hfi''
      have hle : VerifyLocalX86.encAddr out addrs f k + e'.buf.val.length ≤ out.text.val.length := by
        have := hbytes.end_le; omega
      have hnoR := hplain_noreloc pf ex hprep hej hfs (by rw [hbs]; exact hle)
      rw [hbs] at hnoR
      obtain ⟨e'', hem', hbuf⟩ := VerifyLocalX86.emit_plainSite ⟨alloc.vec.Vec.new _⟩
        (x86StMask (((mp.functions.val[f]?).map (·.saved_csr_mask)).getD 0#u8)) (oneOp op) 0#usize 0#u32
        (oneOp_get op) hp (by simp only [x86StMask, hmg]; exact hm8)
        (fun fr hfr' => hfr f _ k fr hff (by rcases hfr' with rfl | rfl <;> simp [hopk]))
        (by simp; scalar_tac)
      have he := Result.ok_injective (hem.symm.trans hem')
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      simp only [show ((⟨alloc.vec.Vec.new _⟩ : encode.x86_64.X86Emitter).buf.val) = [] from rfl,
        List.nil_append] at hbuf
      rw [hbuf] at hbytes hnx hnoR hle
      simp only [x86StMask, hmg] at hbytes hnx hnoR hle
      -- the first instruction
      obtain ⟨bs0, rest, i0, hsplit, hd⟩ : ∃ bs0 rest i0,
          plainSiteBytes mp.functions.val[f].saved_csr_mask.val op = bs0 ++ rest ∧
          decodeX86 (bs0.map (·.bv)) = some i0 := by
        cases op with
        | Ret =>
          have hs : (decodeX86 (retBytes.map (·.bv))).isSome := by decide
          exact ⟨retBytes, [], _, by simp [plainSiteBytes], (Option.some_get hs).symm⟩
        | Trap =>
          have hs : (decodeX86 ([15#u8, 11#u8].map (·.bv))).isSome := by decide
          exact ⟨[15#u8, 11#u8], [], _, by simp [plainSiteBytes], (Option.some_get hs).symm⟩
        | FrameEnter fr =>
          have := frame_first true fr.val mp.functions.val[f].saved_csr_mask.val
            (hfr0 fr (.inl rfl)) (hfr f _ k fr hff (.inl hopk))
          simpa [plainSiteBytes] using this
        | FrameExit fr =>
          have := frame_first false fr.val mp.functions.val[f].saved_csr_mask.val
            (hfr0 fr (.inr rfl)) (hfr f _ k fr hff (.inr hopk))
          simpa [plainSiteBytes] using this
        | TailJmpInd r =>
          obtain ⟨e3, bs, hem3, hb3, -, hd3⟩ := x86_emit_tailJmpInd ⟨alloc.vec.Vec.new _⟩
            (x86StMask mp.functions.val[f].saved_csr_mask) (oneOp (.TailJmpInd r)) 0#usize 0#u32 r
            (oneOp_get _) (by simp; scalar_tac)
          obtain ⟨e4, hem4, hb4⟩ := VerifyLocalX86.emit_plainSite ⟨alloc.vec.Vec.new _⟩
            (x86StMask mp.functions.val[f].saved_csr_mask) (oneOp (.TailJmpInd r)) 0#usize 0#u32
            (oneOp_get _) trivial (by simp only [x86StMask]; exact hm8)
            (fun fr hfr' => by rcases hfr' with h | h <;> cases h) (by simp; scalar_tac)
          have he := Result.ok_injective (hem3.symm.trans hem4)
          simp only [Prod.mk.injEq] at he
          obtain ⟨-, rfl, -⟩ := he
          simp only [show ((⟨alloc.vec.Vec.new _⟩ : encode.x86_64.X86Emitter).buf.val) = [] from rfl,
            List.nil_append] at hb3 hb4
          simp only [x86StMask] at hb4
          exact ⟨bs, [], _, by rw [← hb4, hb3]; simp, hd3⟩
        | _ => exact hp.elim
      have hlenpos : 0 < (plainSiteBytes mp.functions.val[f].saved_csr_mask.val op).length := by
        rw [hsplit]
        cases bs0 with
        | nil => simp [decodeX86] at hd
        | cons => simp
      refine ⟨_, bs0, i0, hlenpos, hnx, hle, ?_, hd, by rw [hsplit]; simp, hnoR⟩
      refine x86BytesAt_of_prefix ?_ (by omega)
      obtain ⟨pre, post, he, hpl⟩ := hbytes
      refine ⟨rest ++ post, ?_⟩
      rw [he, ← hpl, List.append_assoc, List.drop_left, hsplit, List.append_assoc]
    by_cases hc : ∃ r sp, op = .CallInd r sp
    · -- `call r64`
      obtain ⟨r, sp, rfl⟩ := hc
      obtain ⟨e', st', hem, hbytes, hnx, fi', pf, ex, hfi', hprep, hej, hbs, hfs⟩ :=
        VerifyLocalX86.site_callInd ht hN hw hkC f hlt k r sp hopF
      have hfi'' : fi' = fi := UScalar.eq_of_val_eq (by rw [hfi', hfi])
      subst hfi''
      have hle : VerifyLocalX86.encAddr out addrs f k + e'.buf.val.length ≤ out.text.val.length := by
        have := hbytes.end_le; omega
      have hnoR := hplain_noreloc pf ex hprep hej hfs (by rw [hbs]; exact hle)
      rw [hbs] at hnoR
      obtain ⟨e3, bs, after, sps, hem3, hb3, -, hd3, -⟩ := x86_emit_callInd ⟨alloc.vec.Vec.new _⟩
        (x86StMask (((mp.functions.val[f]?).map (·.saved_csr_mask)).getD 0#u8))
        (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _) (by simp; scalar_tac)
      have he := Result.ok_injective (hem.symm.trans hem3)
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      simp only [show ((⟨alloc.vec.Vec.new _⟩ : encode.x86_64.X86Emitter).buf.val) = [] from rfl,
        List.nil_append] at hb3
      rw [hb3] at hbytes hnx hnoR hle
      have hpos : 0 < bs.length := by
        cases bs with
        | nil => simp [decodeX86] at hd3
        | cons => simp
      exact ⟨_, bs, _, hpos, hnx, hle, hbytes, hd3, le_refl _, hnoR⟩
    -- `call` / `jmp rel32`
    have hfs : FuncSite op := by
      cases op <;> first | trivial | exact absurd hsite id | exact absurd trivial hp |
        exact absurd ⟨_, _, rfl⟩ hc
    have hg : (funcSiteCallee op).val < mp.functions.val.length := by
      cases op with
      | CallFunc g n => have := (hcall g n rfl).2; simp only [funcSiteCallee]; omega
      | TailJmpFunc g => have := (htail g rfl).2; simp only [funcSiteCallee]; omega
      | _ => exact hfs.elim
    have hthn : abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok none :=
      thunk_symbol_none (by omega)
    obtain ⟨e', st', hem, hbuf, hle, hget, hnx, -, hres, fi', pf, ex, hfi', hprep, hej, hbs, hfld⟩ :=
      VerifyLocalX86.site_func ht hN hw htext hkF f hlt k op hopF hfs
    have hfi'' : fi' = fi := UScalar.eq_of_val_eq (by rw [hfi', hfi])
    subst hfi''
    have h5 : e'.buf.val.length = 5 := by rw [hbuf]; exact VerifyLocalX86.funcSiteBytes_length hfs
    obtain ⟨d, hbd, -⟩ := hres hthn
    -- the fields are at the emitter's one function fixup, byte 1
    obtain ⟨e3, st3, p3, hem3, -, hp3, hff3, -⟩ := VerifyLocalX86.emit_funcSite ⟨alloc.vec.Vec.new _⟩
      (x86StMask (((mp.functions.val[f]?).map (·.saved_csr_mask)).getD 0#u8)) (oneOp op) 0#usize
      0#u32 (oneOp_get op) hfs (by simp; scalar_tac) (by simp [x86StMask, x86OpsState0]; scalar_tac)
    have he := Result.ok_injective (hem.symm.trans hem3)
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    have hpos1 : ∀ fl ∈ ex.fields.val, (VerifyEnvField.fieldPos fl).val = 1 := by
      intro fl hfl
      obtain ⟨x, hx, hxp⟩ := hfld.1 fl hfl
      rw [hff3] at hx
      simp [x86StMask, x86OpsState0, alloc.vec.Vec.new] at hx
      rw [← hxp, hx]; simp at hp3 ⊢; omega
    have hnoR : ∀ q < 5, VerifyLocalX86.NoRelocAt out.relocs.val
        (VerifyLocalX86.encAddr out addrs f k + q) := by
      intro q hq
      by_cases hq1 : 1 ≤ q
      · have := callField f k op hop hfs (by rw [hPl]; exact hg) (q - 1) (by omega)
        rw [hfun, show VerifyLocalX86.encAddr out addrs f k + 1 + (q - 1) =
          VerifyLocalX86.encAddr out addrs f k + q by omega] at this
        exact this
      · have := VerifyLocalX86.layout_code_noreloc_fields ht hN hw fi' pf k ex hprep hej
          (by rw [hbs, h5]; simp only [U32.max_eq]; omega) q (by rw [hbs, h5]; omega)
          (by intro fl hfl h1 _; have := hpos1 fl hfl; omega)
        rwa [hfi'] at this
    -- the bytes: the opcode, then the resolved `rel32`
    have hop0 : out.text.val[VerifyLocalX86.encAddr out addrs f k]? =
        (funcSiteBytes op)[0]? := by
      have := hget 0 (by omega) (by omega); rw [hbuf] at this; simpa using this
    obtain ⟨i0, hd0⟩ : ∃ i0, decodeX86 (((funcSiteBytes op).take 1 ++ le32 d).map (·.bv)) = some i0 := by
      cases op with
      | CallFunc g n => exact ⟨_, by simpa [funcSiteBytes, call32Bytes] using decode_call32 d⟩
      | TailJmpFunc g => exact ⟨_, by simpa [funcSiteBytes, jmp32Bytes] using decode_jmp32 d⟩
      | _ => exact hfs.elim
    refine ⟨5, (funcSiteBytes op).take 1 ++ le32 d, i0, by omega, by rw [h5] at hnx; exact hnx,
      by rw [h5] at hle; exact hle, ?_, hd0, ?_, hnoR⟩
    · refine bytesAt_of_get (by
        have := hbd.end_le; simp [le32] at this ⊢; cases op <;> first | exact hfs.elim |
          simp [funcSiteBytes, call32Bytes, jmp32Bytes]; omega) fun q hq => ?_
      cases op with
      | CallFunc g n =>
        rcases q with _ | q
        · simpa [funcSiteBytes, call32Bytes] using hop0
        · have := get_of_bytesAt hbd q (by simp [funcSiteBytes, call32Bytes, le32] at hq; simp [le32]; omega)
          rw [show VerifyLocalX86.encAddr out addrs f k + (q + 1) =
            VerifyLocalX86.encAddr out addrs f k + 1 + q by omega, this]
          simp [funcSiteBytes, call32Bytes]
      | TailJmpFunc g =>
        rcases q with _ | q
        · simpa [funcSiteBytes, jmp32Bytes] using hop0
        · have := get_of_bytesAt hbd q (by simp [funcSiteBytes, jmp32Bytes, le32] at hq; simp [le32]; omega)
          rw [show VerifyLocalX86.encAddr out addrs f k + (q + 1) =
            VerifyLocalX86.encAddr out addrs f k + 1 + q by omega, this]
          simp [funcSiteBytes, jmp32Bytes]
      | _ => exact hfs.elim
    · cases op <;> first | exact hfs.elim | simp [funcSiteBytes, call32Bytes, jmp32Bytes, le32]
  -- the zone
  rw [hfun]
  set A := VerifyLocalX86.encAddr out addrs f k with hA
  have hend : localEnd (VerifyLocalX86.encAddr out addrs f) k = A + L := by unfold localEnd; omega
  rw [hend]
  refine zone_of_bytes hlenL hb0 hd0 hb0L hnoL fun p hp1 hp2 => ?_
  -- no reduction site in the op's bytes
  cases hc : siteCost reds p with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, hopj, hopj1, -, -, hsa1⟩ :=
      VerifyRedsSites.site_step ht h hc
    have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
    obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
    obtain ⟨fi', rfl⟩ := VerifyLocalX86.fn_usize hil
    have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st →
        st.count.val = 1 := by
      intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
    obtain ⟨hrun, -, -⟩ := H fi' f' hf'
    obtain ⟨-, -, hlenv⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
    have hvl := hlenv f' hf'
    have hjl : j' < v.val.length := (List.getElem?_eq_some_iff.mp hstv).1
    have hj1 : j' + 1 < f'.ops.val.length := (List.getElem?_eq_some_iff.mp hopj1).1
    have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = p := by
      rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
    have hp1 : p < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
      rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
    by_cases hfe : fi'.val = f
    · subst hfe
      rw [hff, Option.some.injEq] at hf'
      subst hf'
      rcases Nat.lt_trichotomy j' k with hjk | hjk | hjk
      · have := hmono _ _ hff (j' + 1) k (by omega) (by omega)
        omega
      · subst hjk; rw [hopk, Option.some.injEq] at hopj; subst hopj; exact hsite
      · have := hmono _ _ hff (k + 1) j' (by omega) (by omega)
        omega
    · obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
      obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
      refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) p ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · have := hmono _ _ hff 0 k (by omega) (by omega); omega
      · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
      · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
      · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega

/-- **`sitePlain` at `instX86`**: K2's `nativeMachEv_x86`'s `sitePlain` input shape. -/
theorem sitePlain_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      st.mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val))
    (callField : ∀ f k op,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some op → FuncSite op →
      (funcSiteCallee op).val < (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs.length →
      ∀ q < 4, VerifyLocalX86.NoRelocAt out.relocs.val
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k + 1 + q)) :
    ∀ f k op, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some op →
      SiteOp op →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      (∀ g n, op = .CallFunc g n → reservedThunk g.val = none ∧
        g.val < (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs.length) →
      (∀ g, op = .TailJmpFunc g → reservedThunk g.val = none ∧
        g.val < (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs.length) →
      X86PlainZone out.text.val out.relocs.val (siteCost reds)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) k) :=
  sitePlain_of_certified ht h rfl (fun g k => (instX86_opAddr_enc g k).trans rfl) hmask hfr hdisj
    callField

end BeamcProofs.Top.SitePlainX86
