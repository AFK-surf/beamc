import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.ProgOfImageInstX86
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86
import BeamcProofs.Sim.MachToIsa.X86RunPlan

/-!
# The `beamc_xret` stub from the certified validator (Front B, K2's `X86OpFacts.xretStub`)

When `verify_encoded_layout` accepts on x86-64 (narrow witness), the five bytes at `beamc_xret`
(`x86XRetAddr out`, the first `.text` symbol of that name) are `encode_xret`'s
`mov rax, [r15 + X_REGS]; ret` (`check_xret` → `check_entry_bytes`), inside `.text`, and under no
relocation (LV's `layout_xret_noreloc`).
-/

namespace BeamcProofs.Top.XRetX86Cert

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit)
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-- **An accepted `check_xret` on x86-64** compares `encode_xret`'s five bytes at the walk's
`beamc_xret`. -/
theorem check_xret_bytes {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {v : Std.U32 × Std.U32}
    (h : encode.verify.check_xret prog out prims w false = ok (.Ok v, w')) :
    w.xret.val + 5 ≤ out.text.val.length ∧
      ∀ q < 5, out.text.val[w.xret.val + q]? = (VerifyLocalX86.xretLoad ++ [195#u8])[q]? := by
  unfold encode.verify.check_xret at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨pmf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hbv, hfx⟩ := VerifyLocalX86.expected_xret hex
  obtain ⟨⟨r, w1⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with u | e
  rotate_left
  · branch_err e
  branch_ok u
  obtain ⟨hlen, hbytes, -⟩ := VerifyLocalX86.check_entry_bytes_spec hceb
  refine ⟨?_, fun q hq => ?_⟩
  · simp [alloc.vec.Vec.deref, hbv, VerifyLocalX86.xretLoad] at hlen
    omega
  · have := hbytes q (by simp [alloc.vec.Vec.deref, hbv, VerifyLocalX86.xretLoad]; omega) (by
      rintro ⟨ff, hff, -⟩
      simp [alloc.vec.Vec.deref, hfx] at hff)
    simpa [alloc.vec.Vec.deref, hbv] using this

/-- **`beamc_xret`'s bytes**: when `verify_encoded_layout` accepts on x86-64, `.text` holds
`mov rax, [r15 + X_REGS]; ret` at `x86XRetAddr out`, and the walk's `beamc_xret` is that offset. -/
theorem layout_xret_bytes {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hlay : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    x86XRetAddr out + 5 ≤ out.text.val.length ∧
      (∀ q < 5, out.text.val[x86XRetAddr out + q]? = (VerifyLocalX86.xretLoad ++ [195#u8])[q]?) ∧
      ∃ v, encode.verify.walk_bases out = ok (.Ok v) ∧ x86XRetAddr out = v.1.val := by
  have h0 := hlay
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, -, -, -, -, -, -, -, hxr, hxw, -, -, -⟩ :=
    VerifyLocalX86.layout_code_ctx ht hlay hw
  unfold encode.verify.verify_encoded_layout at h0
  obtain ⟨_, _, ⟨_, _, _, hwc, -, -, -⟩, _⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h0
  obtain ⟨v, hv⟩ := ProgOfImageX86.walk_chunk_walk_bases hwc
  have hx : x86XRetAddr out = v.1.val := by
    rw [x86XRetAddr_eq, ProgOfImageX86.walk_bases_xret hv]; rfl
  have hwx := hxw v hv
  obtain ⟨hlen, hbytes⟩ := check_xret_bytes hxr
  refine ⟨by rw [hx, ← hwx]; exact hlen, fun q hq => by rw [hx, ← hwx]; exact hbytes q hq, v, hv, hx⟩

/-- **No relocation over `beamc_xret`**: its five bytes as one window. -/
theorem layout_xret_noRelocIn {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    NoRelocIn out.relocs.val (x86XRetAddr out) 5 := by
  obtain ⟨-, -, v, hv, hx⟩ := layout_xret_bytes ht h hw
  have hn := VerifyLocalX86.layout_xret_noreloc ht h hw v hv
  intro rr hr
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  -- the overlap holds the byte `max off xret`
  by_cases hle : rr.offset.val ≤ x86XRetAddr out
  · exact hn 0 (by omega) rr hr ⟨by rw [← hx]; omega, by
      simp only [VerifyLocalX86.relocWidth]; rw [← hx]; omega⟩
  · exact hn (rr.offset.val - x86XRetAddr out) (by omega) rr hr ⟨by rw [← hx]; omega, by
      simp only [VerifyLocalX86.relocWidth]; have : 0 < relocWidth rr.kind := by
        cases rr.kind <;> simp [relocWidth]
      rw [← hx]; omega⟩

/-- The stub's bytes as the engine reads them: the load, then `ret` four bytes on. -/
theorem layout_xret_bytesAt {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    X86BytesAt out.text.val (x86XRetAddr out) xretLoadBytes ∧
      X86BytesAt out.text.val (x86XRetAddr out + 4) retBytes := by
  obtain ⟨hlen, hb, -⟩ := layout_xret_bytes ht h hw
  refine ⟨bytesAt_of_get (by simp [xretLoadBytes]; omega) (fun k hk => ?_),
    bytesAt_of_get (by simp [retBytes]; omega) (fun k hk => ?_)⟩
  · simp [xretLoadBytes] at hk
    rw [hb k (by omega)]
    rcases k with _ | _ | _ | _ | k <;> simp [VerifyLocalX86.xretLoad, xretLoadBytes] <;> omega
  · have hk0 : k = 0 := by simp [retBytes] at hk; omega
    subst hk0
    rw [hb 4 (by omega)]
    simp [VerifyLocalX86.xretLoad, retBytes]

/-- **No reduction site in `beamc_xret`'s five bytes**, from the two E7 facts (L1): a site decodes
to `sub r14, imm` (opcode `83` or `81`, `siteDebit`), and a byte outside `0x48..0x4F` starts no
site (`notDebit`). At `xret + 1 .. xret + 4` the bytes `8B 47 68 C3` start no site; at `xret` the
only decode is the load (`x86_decode_boundary`), whose opcode is `8B`. -/
theorem xret_costs_none {code : List Std.U8} {costs : Nat → Option Nat} {x : Nat}
    (hb : ∀ q < 5, code[x + q]? = (VerifyLocalX86.xretLoad ++ [195#u8])[q]?)
    (hat : X86BytesAt code x xretLoadBytes)
    (siteDebit : ∀ p c, costs p = some c → ∃ (bs : List Std.U8) (i : X86.Inst), X86BytesAt code p bs ∧
      X86.decodeX86 (bs.map (·.bv)) = some i ∧ (i.op = [0x83] ∨ i.op = [0x81]))
    (notDebit : ∀ p (b : Std.U8), code[p]? = some b → ¬ (0x48 ≤ b.val ∧ b.val ≤ 0x4F) →
      costs p = none) :
    ∀ p, x ≤ p → p < x + 5 → costs p = none := by
  intro p hlo hhi
  obtain ⟨q, rfl⟩ : ∃ q, p = x + q := ⟨p - x, by omega⟩
  have hq : q < 5 := by omega
  rcases q with _ | _ | _ | _ | _ | q
  · cases hc : costs (x + 0) with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨bs, i, hbs, hdec, hop⟩ := siteDebit _ c hc
      have dload : X86.decodeX86 (xretLoadBytes.map (·.bv)) =
          some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
      obtain ⟨-, he⟩ := x86_decode_boundary hbs hdec (by simpa using hat) dload
      subst he
      simp at hop
  all_goals first
    | omega
    | exact notDebit _ _ (by rw [hb _ (by omega)]; rfl) (by decide)

private theorem noRelocIn_sub {relocs : List Reloc} {a n b m : Nat} (h : NoRelocIn relocs a n)
    (hab : a ≤ b) (hend : b + m ≤ a + n) (hm : 0 < m) : NoRelocIn relocs b m := by
  intro r hr
  rcases h r hr with h1 | h1 <;> [left; right] <;> omega

/-- **`beamc_xret`'s stub as `X86OpFacts.xretStub` asks it** (x86-64, narrow witness): the load and
`ret` bytes at `x86XRetAddr out`, a plain zone over its five bytes, and `X_REGS = 104`. The
reduction-check half of the zone comes from L1's E7 facts (`siteDebit`, `notDebit`). -/
theorem xretStub_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (siteDebit : ∀ p c, costs p = some c → ∃ (bs : List Std.U8) (i : X86.Inst), X86BytesAt out.text.val p bs ∧
      X86.decodeX86 (bs.map (·.bv)) = some i ∧ (i.op = [0x83] ∨ i.op = [0x81]))
    (notDebit : ∀ p (b : Std.U8), out.text.val[p]? = some b → ¬ (0x48 ≤ b.val ∧ b.val ≤ 0x4F) →
      costs p = none) :
    X86BytesAt out.text.val (x86XRetAddr out) xretLoadBytes ∧
      X86BytesAt out.text.val (x86XRetAddr out + 4) retBytes ∧
      X86PlainZone out.text.val out.relocs.val costs (x86XRetAddr out) (x86XRetAddr out + 5) ∧
      F0.AbiWitness.abiReal.ctxOff (.xReg 0) = 104 := by
  obtain ⟨hlen, hb, -⟩ := layout_xret_bytes ht h hw
  obtain ⟨hload, hret⟩ := layout_xret_bytesAt ht h hw
  have hnr := layout_xret_noRelocIn ht h hw
  have hcost := xret_costs_none hb hload siteDebit notDebit
  set x := x86XRetAddr out
  have dload : X86.decodeX86 (xretLoadBytes.map (·.bv)) =
      some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
  have hx0 : out.text.val[x]? = some 73#u8 := by
    have := hb 0 (by omega)
    simpa [VerifyLocalX86.xretLoad] using this
  refine ⟨hload, hret, ⟨hlen, ⟨fun ⟨_, _, hop⟩ => ?_, fun bs i hbs hd => ?_⟩, fun p hlo hhi => ?_⟩, rfl⟩
  · rw [hx0] at hop; simp at hop
  · obtain ⟨rfl, -⟩ := x86_decode_boundary hbs hd hload dload
    exact noRelocIn_sub hnr le_rfl (by simp [xretLoadBytes]) (by simp [xretLoadBytes])
  · refine ⟨hcost p hlo hhi, fun h5 ⟨_, _, hop⟩ => ?_, fun bs i hbs hd hend => ?_⟩
    · have : p = x := by omega
      subst this
      rw [hx0] at hop; simp at hop
    · have hpos : 0 < bs.length := by
        rcases bs with _ | _
        · simp [X86.decodeX86] at hd
        · simp
      exact noRelocIn_sub hnr hlo hend hpos

end BeamcProofs.Top.XRetX86Cert
