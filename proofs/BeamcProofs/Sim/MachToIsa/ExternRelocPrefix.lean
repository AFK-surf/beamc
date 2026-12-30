import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.X86DecodeBoundary

/-!
# The relocation-aware x86-64 machine on a code buffer with bytes appended (owner Front B)

The loaded object's text is the validated image's text followed by the driver's entry glue
(`DriverAgrees`: `obj.text = img.text ++ pad`, `obj.relocs = img.relocs ++ extra` with every
`extra` relocation at or past `img.text.length`). `x86LTSR_prefix_step`: at a state whose `pc`
starts an instruction inside the image's text, the two machines have the same steps: any decode
there is that instruction (`x86_decode_boundary`), its bytes lie in the image, the appended
relocations lie past it, and an external branch's `E8` / `E9` there decodes to five image bytes.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

theorem X86BytesAt.append_right {code pad bs : List Std.U8} {p : Nat}
    (h : X86BytesAt code p bs) : X86BytesAt (code ++ pad) p bs := by
  obtain ⟨pre, post, rfl, hp⟩ := h
  exact ⟨pre, post ++ pad, by simp [List.append_assoc], hp⟩

theorem X86BytesAt.end_le {code bs : List Std.U8} {p : Nat} (h : X86BytesAt code p bs) :
    p + bs.length ≤ code.length := by
  obtain ⟨pre, post, rfl, hp⟩ := h
  simp only [List.length_append]; omega

theorem X86BytesAt.head {code : List Std.U8} {p : Nat} {b : Std.U8} {rest : List Std.U8}
    (h : X86BytesAt code p (b :: rest)) : code[p]? = some b := by
  obtain ⟨pre, post, rfl, hp⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (by omega), hp, Nat.sub_self]
  rfl

/-- A `call rel32` / `jmp rel32` opcode byte decodes only with its four field bytes. -/
theorem decode_e8e9_length {b : BitVec 8} {rest : List (BitVec 8)} {i : X86.Inst}
    (hb : b = 0xE8#8 ∨ b = 0xE9#8) (h : X86.decodeX86 (b :: rest) = some i) : rest.length = 4 := by
  rcases hb with rfl | rfl <;>
  · cases rest with
    | nil =>
      simp [X86.decodeX86, show X86.kind false [0xE8#8] = some (.plain 4) by decide,
        show X86.kind false [0xE9#8] = some (.plain 4) by decide] at h
    | cons c r =>
      simp only [X86.decodeX86, X86.kind] at h
      revert h
      simp
      intro h _
      exact h

theorem noRelocIn_append {relocs extra : List Reloc} {pc len n : Nat}
    (hextra : ∀ r ∈ extra, n ≤ r.offset.val) (hfit : pc + len ≤ n) :
    NoRelocIn (relocs ++ extra) pc len ↔ NoRelocIn relocs pc len := by
  constructor
  · intro h r hr; exact h r (List.mem_append_left _ hr)
  · intro h r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h r hr
    · exact Or.inr (by have := hextra r hr; omega)

theorem externSite_append {relocs extra : List Reloc} {off n : Nat}
    (hextra : ∀ r ∈ extra, n ≤ r.offset.val) (hoff : off < n) :
    ExternSiteX86 (relocs ++ extra) off ↔ ExternSiteX86 relocs off := by
  constructor
  · rintro ⟨S, r, hr, ho, hs, hk, ha⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨S, r, hr, ho, hs, hk, ha⟩
    · exact absurd (hextra r hr) (by omega)
  · rintro ⟨S, r, hr, ho, hs, hk, ha⟩
    exact ⟨S, r, List.mem_append_left _ hr, ho, hs, hk, ha⟩

/-- A literal's `lea` at an image instruction start is the same on the image and on the padded
buffer with the extra relocations past the image. -/
theorem dataLea_append {code pad : List Std.U8} {relocs extra : List Reloc}
    (hextra : ∀ r ∈ extra, code.length ≤ r.offset.val) {pc : Nat} {bs0 : List Std.U8}
    {i0 : X86.Inst} (hb0 : X86BytesAt code pc bs0)
    (hd0 : X86.decodeX86 (bs0.map (·.bv)) = some i0) (r : Std.U8) (a : BitVec 64) :
    X86DataLeaAt (code ++ pad) (relocs ++ extra) dataAddr pc r a ↔
      X86DataLeaAt code relocs dataAddr pc r a := by
  constructor
  · rintro ⟨hr, disp, S, hb, ⟨q, hq, hoff, hsym, hk, hadd⟩, ha, hall⟩
    obtain ⟨rfl, -⟩ := x86_decode_boundary hb0.append_right hd0 hb (lea_rip_decode r disp)
    have hend := hb0.end_le
    rw [leaRipBytes_length] at hend
    refine ⟨hr, disp, S, hb0, ⟨q, ?_, hoff, hsym, hk, hadd⟩, ha, fun rr hrr =>
      hall rr (List.mem_append_left _ hrr)⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hq
    · exact absurd (hextra q hq) (by omega)
  · rintro ⟨hr, disp, S, hb, ⟨q, hq, hoff, hsym, hk, hadd⟩, ha, hall⟩
    have hend := hb.end_le
    rw [leaRipBytes_length] at hend
    refine ⟨hr, disp, S, hb.append_right, ⟨q, List.mem_append_left _ hq, hoff, hsym, hk, hadd⟩, ha,
      fun rr hrr => ?_⟩
    rcases List.mem_append.mp hrr with hrr | hrr
    · exact hall rr hrr
    · exact Or.inr (Or.inr (by have := hextra rr hrr; omega))

/-- **The machines agree at an instruction start of the image** (both directions). -/
theorem x86LTSR_prefix_step {code pad : List Std.U8} {relocs extra : List Reloc}
    (hextra : ∀ r ∈ extra, code.length ≤ r.offset.val) {s : X86St} {bs0 : List Std.U8}
    {i0 : X86.Inst} (hb0 : X86BytesAt code s.pc bs0)
    (hd0 : X86.decodeX86 (bs0.map (·.bv)) = some i0) (e : Option Obs) (s' : X86St) :
    (x86LTSR (code ++ pad) (relocs ++ extra) dataAddr).step s e s' ↔ (x86LTSR code relocs dataAddr).step s e s' := by
  have hend := hb0.end_le
  have hpos : 0 < bs0.length := by
    rcases bs0 with _ | ⟨b, r⟩
    · revert hd0; simp [X86.decodeX86]
    · simp
  have hget : (code ++ pad)[s.pc]? = code[s.pc]? :=
    List.getElem?_append_left (by omega)
  -- an external branch at an image instruction start has its five bytes in the image
  have five : (code[s.pc]? = some 232#u8 ∨ code[s.pc]? = some 233#u8) → s.pc + 5 ≤ code.length := by
    intro hc
    rcases bs0 with _ | ⟨b, rest⟩
    · simp at hpos
    have hh := hb0.head
    have hbe : b.bv = 0xE8#8 ∨ b.bv = 0xE9#8 := by
      rcases hc with hc | hc <;> rw [hh] at hc <;> cases Option.some.inj hc
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hl := decode_e8e9_length hbe (by simpa using hd0)
    simp only [List.length_map] at hl
    have := hb0.end_le
    simp only [List.length_cons, hl] at this
    omega
  have hext : X86ExternAt (code ++ pad) (relocs ++ extra) s.pc ↔ X86ExternAt code relocs s.pc := by
    unfold X86ExternAt
    rw [hget]
    constructor
    · rintro ⟨hs, -, hc⟩
      have h5 := five hc
      exact ⟨(externSite_append hextra (by omega)).mp hs, h5, hc⟩
    · rintro ⟨hs, h5, hc⟩
      exact ⟨(externSite_append hextra (by omega)).mpr hs, by simp; omega, hc⟩
  have hxs : ∀ t, X86ExternStep (code ++ pad) s t ↔ X86ExternStep code s t := by
    intro t
    constructor
    · rintro (⟨h⟩ | ⟨h⟩)
      · rw [hget] at h; exact .call h
      · rw [hget] at h; exact .jmp h
    · rintro (⟨h⟩ | ⟨h⟩)
      · exact .call (by rw [hget]; exact h)
      · exact .jmp (by rw [hget]; exact h)
  -- any decode at the start is the image instruction
  have same : ∀ bs i, X86BytesAt (code ++ pad) s.pc bs → X86.decodeX86 (bs.map (·.bv)) = some i →
      bs = bs0 := fun bs i hb hd =>
    (x86_decode_boundary hb0.append_right hd0 hb hd).1.symm
  simp only [x86LTSR]
  constructor
  · rintro ⟨he, ⟨hx, hst⟩ | ⟨hx, bs, i, hb, hd, hn, hexec⟩ | ⟨r, a, hl, rfl⟩⟩
    · exact ⟨he, Or.inl ⟨hext.mp hx, (hxs s').mp hst⟩⟩
    · obtain rfl := same bs i hb hd
      exact ⟨he, Or.inr (Or.inl ⟨fun h => hx (hext.mpr h), bs, i, hb0, hd,
        (noRelocIn_append hextra hend).mp hn, hexec⟩)⟩
    · exact ⟨he, Or.inr (Or.inr ⟨r, a, (dataLea_append hextra hb0 hd0 r a).mp hl, rfl⟩)⟩
  · rintro ⟨he, ⟨hx, hst⟩ | ⟨hx, bs, i, hb, hd, hn, hexec⟩ | ⟨r, a, hl, rfl⟩⟩
    · exact ⟨he, Or.inl ⟨hext.mpr hx, (hxs s').mpr hst⟩⟩
    · have hbend := hb.end_le
      exact ⟨he, Or.inr (Or.inl ⟨fun h => hx (hext.mp h), bs, i, hb.append_right, hd,
        (noRelocIn_append hextra hbend).mpr hn, hexec⟩)⟩
    · exact ⟨he, Or.inr (Or.inr ⟨r, a, (dataLea_append hextra hb0 hd0 r a).mpr hl, rfl⟩)⟩

end BeamcProofs.Sim
