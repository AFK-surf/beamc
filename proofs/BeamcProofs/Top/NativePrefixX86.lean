import BeamcProofs.Top.NativeMachEv
import BeamcProofs.Sim.MachToIsa.ExternRelocPrefix
import BeamcProofs.Sim.MachToIsa.X86Reds

/-!
# The native conclusion on the loaded object's text (owner Front B, for K2)

The engine proves `NativeMachEvConcl` on the machine over the validated image's text and
relocations (`code`, `relocs`); the loaded object's text is `code ++ pad` (the driver's entry
glue) with `relocs ++ extra`, every `extra` relocation at or past `code.length` (`DriverAgrees`).
`nativeMachEvConcl_prefix` moves the conclusion to the longer text: at every related state the
native edges of the two machines are the same (`eventEdge_prefix_iff`), given the engine's
invariant that a related state stands at an instruction starting inside `code` or past the whole
object text (`StartsIn`), and that each reduction site's two instructions lie inside `code`.
-/

namespace BeamcProofs.Top.PrefixX86

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

/-- An instruction decodes at `pc` inside `code`. -/
def DecodesAt (code : List Std.U8) (pc : Nat) : Prop :=
  ∃ bs i, X86BytesAt code pc bs ∧ X86.decodeX86 (bs.map (·.bv)) = some i

/-- The engine's invariant at a related state: an instruction of `code` starts at `pc`, or `pc`
is past the object's whole text (`lim = (code ++ pad).length`). -/
def StartsIn (code : List Std.U8) (lim pc : Nat) : Prop := DecodesAt code pc ∨ lim ≤ pc

/-- At a reduction site `p`, the second instruction (`jle`) decodes inside `code` after the first. -/
def SiteNext (code : List Std.U8) (costs : Nat → Option Nat) (p : Nat) : Prop :=
  ∀ c, costs p = some c → ∀ bs i, X86BytesAt code p bs →
    X86.decodeX86 (bs.map (·.bv)) = some i → DecodesAt code (p + bs.length)

theorem decode_nonempty {bs : List Std.U8} {i : X86.Inst}
    (h : X86.decodeX86 (bs.map (·.bv)) = some i) : 0 < bs.length := by
  rcases bs with _ | ⟨b, r⟩
  · revert h; simp [X86.decodeX86]
  · simp

/-- Past the text, the machine has no step. -/
theorem x86LTSR_no_step_past {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    (hpc : code.length ≤ s.pc) {e : Option BeamcProofs.Spec.Mach.Obs} {s' : X86St} :
    ¬ (x86LTSR code relocs dataAddr).step s e s' := by
  rintro ⟨-, ⟨⟨-, h5, -⟩, -⟩ | ⟨-, bs, i, hb, hd, -, -⟩ | ⟨r, a, hl, -⟩⟩
  · omega
  rotate_left
  · obtain ⟨-, -, -, -, hlen, -⟩ := dataLea_decodes hl; omega
  · have := hb.end_le; have := decode_nonempty hd; omega

theorem reduction_no_past {code : List Std.U8} {s : X86St} (hpc : code.length ≤ s.pc)
    {c : Nat} {taken : Bool} {s' : X86St} : ¬ X86Reduction code s c taken s' := by
  intro h
  rcases h with ⟨first, _, _, _, _, _, _, _, _, _, hb, hd, _⟩ | ⟨first, _, _, _, _, _, _, hb, hd, _⟩
  · have := hb.end_le; have := decode_nonempty hd; omega
  · have := hb.end_le; have := decode_nonempty hd; omega

/-- The reduction check reads the same instructions on both texts at an image site. -/
theorem reduction_prefix_iff {code pad : List Std.U8} {costs : Nat → Option Nat}
    {s : X86St} (sites : SiteNext code costs s.pc) {c : Nat} (hc : costs s.pc = some c)
    (hd : DecodesAt code s.pc) {cost : Nat} {taken : Bool} {s' : X86St} :
    X86Reduction (code ++ pad) s cost taken s' ↔ X86Reduction code s cost taken s' := by
  obtain ⟨bs0, i0, hb0, hd0⟩ := hd
  have pin : ∀ {p bs b0 i j}, X86BytesAt code p b0 → X86.decodeX86 (b0.map (·.bv)) = some j →
      X86BytesAt (code ++ pad) p bs → X86.decodeX86 (bs.map (·.bv)) = some i → bs = b0 :=
    fun h0 d0 h d => (x86_decode_boundary h0.append_right d0 h d).1.symm
  obtain ⟨bs1, i1, hb1, hd1⟩ := sites _ hc bs0 i0 hb0 hd0
  constructor
  · rintro (⟨f, sc, op, imm, d0, d1, d2, d3, hlt, himm, hf, hfd, hs, hsd, hcond, hx⟩ |
        ⟨f, sc, op, imm, d0, hlt, himm, hf, hfd, hs, hsd, hcond, hx⟩)
    · obtain rfl := pin hb0 hd0 hf hfd
      obtain rfl := pin hb1 hd1 hs hsd
      exact Or.inl ⟨_, _, op, imm, d0, d1, d2, d3, hlt, himm, hb0, hfd, hb1, hsd, hcond, hx⟩
    · obtain rfl := pin hb0 hd0 hf hfd
      obtain rfl := pin hb1 hd1 hs hsd
      exact Or.inr ⟨_, _, op, imm, d0, hlt, himm, hb0, hfd, hb1, hsd, hcond, hx⟩
  · rintro (⟨f, sc, op, imm, d0, d1, d2, d3, hlt, himm, hf, hfd, hs, hsd, hcond, hx⟩ |
        ⟨f, sc, op, imm, d0, hlt, himm, hf, hfd, hs, hsd, hcond, hx⟩)
    · exact Or.inl ⟨f, sc, op, imm, d0, d1, d2, d3, hlt, himm, hf.append_right, hfd,
        hs.append_right, hsd, hcond, hx⟩
    · exact Or.inr ⟨f, sc, op, imm, d0, hlt, himm, hf.append_right, hfd, hs.append_right, hsd,
        hcond, hx⟩

/-- **The native edges agree at a state of the invariant.** -/
theorem eventEdge_prefix_iff {World : Type} {code pad : List Std.U8} {relocs extra : List Reloc}
    (hextra : ∀ r ∈ extra, code.length ≤ r.offset.val)
    {abi : EventABI X86St World} {runtime : Runtime World} {costs : Nat → Option Nat}
    {t : EventState X86St World} (inv : StartsIn code (code ++ pad).length t.cpu.pc)
    (sites : SiteNext code costs t.cpu.pc)
    {o : Trace} {t' : EventState X86St World} :
    EventEdge (x86LTSR (code ++ pad) (relocs ++ extra) dataAddr) abi runtime (x86RedsBackend (code ++ pad))
        costs t o t' ↔
      EventEdge (x86LTSR code relocs dataAddr) abi runtime (x86RedsBackend code) costs t o t' := by
  have hlen : code.length ≤ (code ++ pad).length := by simp
  constructor
  · intro h
    revert inv sites
    match h with
    | .instruction hc hs =>
      intro inv sites
      refine .instruction hc ?_
      rcases inv with ⟨bs0, i0, hb0, hd0⟩ | past
      · exact (x86LTSR_prefix_step hextra hb0 hd0 _ _).mp hs
      · exact absurd hs (x86LTSR_no_step_past past)
    | .reduction hc hr =>
      intro inv sites
      refine .reduction hc ?_
      rcases inv with hd | past
      · exact (reduction_prefix_iff (pad := pad) sites hc hd).mp hr
      · exact absurd hr (reduction_no_past past)
    | .bif h1 h2 h3 => intro _ _; exact .bif h1 h2 h3
    | .gc h1 => intro _ _; exact .gc h1
    | .observable h1 h2 => intro _ _; exact .observable h1 h2
  · intro h
    revert inv sites
    match h with
    | .instruction hc hs =>
      intro inv sites
      refine .instruction hc ?_
      rcases inv with ⟨bs0, i0, hb0, hd0⟩ | past
      · exact (x86LTSR_prefix_step hextra hb0 hd0 _ _).mpr hs
      · exact absurd hs (x86LTSR_no_step_past (le_trans hlen past))
    | .reduction hc hr =>
      intro inv sites
      refine .reduction hc ?_
      rcases inv with hd | past
      · exact (reduction_prefix_iff (pad := pad) sites hc hd).mpr hr
      · exact absurd hr (reduction_no_past (le_trans hlen past))
    | .bif h1 h2 h3 => intro _ _; exact .bif h1 h2 h3
    | .gc h1 => intro _ _; exact .gc h1
    | .observable h1 h2 => intro _ _; exact .observable h1 h2

/-- The states the transfer keeps: an instruction of `code` starts at `pc` (or `pc` is past the
object's whole text `lim`), and at a reduction site the `jle` after it decodes in `code` too. -/
def Good {World : Type} (code : List Std.U8) (lim : Nat) (costs : Nat → Option Nat)
    (t : EventState X86St World) : Prop :=
  StartsIn code lim t.cpu.pc ∧ SiteNext code costs t.cpu.pc

/-- `E8` / `E9` and any four bytes decode (`call rel32` / `jmp rel32`). -/
theorem decode_e8e9 {b : BitVec 8} (hb : b = 0xE8#8 ∨ b = 0xE9#8) (b1 b2 b3 b4 : BitVec 8) :
    ∃ i, X86.decodeX86 [b, b1, b2, b3, b4] = some i := by
  rcases hb with rfl | rfl <;>
  · simp [X86.decodeX86, show X86.kind false [0xE8#8] = some (.plain 4) by decide,
      show X86.kind false [0xE9#8] = some (.plain 4) by decide]

/-- An external branch's five bytes decode inside `code`. -/
theorem decodesAt_of_extern {code : List Std.U8} {relocs : List Reloc} {pc : Nat}
    (h : X86ExternAt code relocs pc) : DecodesAt code pc := by
  obtain ⟨-, h5, hc⟩ := h
  have hat : X86BytesAt code pc ((code.drop pc).take 5) := by
    refine ⟨code.take pc, code.drop (pc + 5), ?_, by simp; omega⟩
    have hd : code.drop (pc + 5) = (code.drop pc).drop 5 := by simp [List.drop_drop, Nat.add_comm]
    rw [List.append_assoc, hd, List.take_append_drop, List.take_append_drop]
  have hlen : ((code.drop pc).take 5).length = 5 := by simp; omega
  have hhead : ((code.drop pc).take 5)[0]? = code[pc]? := by simp
  generalize hbs : (code.drop pc).take 5 = bs at hat hlen hhead
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  have ha : a.bv = 0xE8#8 ∨ a.bv = 0xE9#8 := by
    simp only [List.getElem?_cons_zero] at hhead
    rcases hc with hc | hc <;> rw [← hhead] at hc <;> have := Option.some.inj hc <;> rw [this]
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨i, hi⟩ := decode_e8e9 ha b.bv c.bv d.bv e.bv
  exact ⟨_, i, hat, by simpa using hi⟩

/-- **The engine's position facts at a related state give `Good`** (K2's `x86_related_starts`,
with `lim` the quiet text's length). -/
theorem good_of_related_starts {World : Type} {code : List Std.U8} {relocs : List Reloc}
    {lim : Nat} {costs : Nat → Option Nat} {t : EventState X86St World}
    (hlim : code.length ≤ lim)
    (h : lim ≤ t.cpu.pc ∨
      (costs t.cpu.pc = none ∧ DecodesAt code t.cpu.pc) ∨
      (costs t.cpu.pc = none ∧ X86ExternAt code relocs t.cpu.pc) ∨
      (∃ c taken t', costs t.cpu.pc = some c ∧ X86Reduction code t.cpu c taken t')) :
    Good code lim costs t := by
  rcases h with past | ⟨hc, hd⟩ | ⟨hc, hx⟩ | ⟨c, taken, t', hc, hr⟩
  · exact ⟨Or.inr past, fun c hc' bs i hb hd => by
      have := hb.end_le; have := decode_nonempty hd
      omega⟩
  · exact ⟨Or.inl hd, fun c hc' => by rw [hc] at hc'; cases hc'⟩
  · exact ⟨Or.inl (decodesAt_of_extern hx), fun c hc' => by rw [hc] at hc'; cases hc'⟩
  · have both : ∃ f i s j, X86BytesAt code t.cpu.pc f ∧ X86.decodeX86 (f.map (·.bv)) = some i ∧
        X86BytesAt code (t.cpu.pc + f.length) s ∧ X86.decodeX86 (s.map (·.bv)) = some j := by
      rcases hr with ⟨f, s, _, _, _, _, _, _, _, _, hf, hfd, hs, hsd, _⟩ |
        ⟨f, s, _, _, _, _, _, hf, hfd, hs, hsd, _⟩
      · exact ⟨f, _, s, _, hf, hfd, hs, hsd⟩
      · exact ⟨f, _, s, _, hf, hfd, hs, hsd⟩
    obtain ⟨f, i, s, j, hf, hfd, hs, hsd⟩ := both
    refine ⟨Or.inl ⟨f, i, hf, hfd⟩, fun c' _ bs i' hb hd => ?_⟩
    obtain ⟨rfl, -⟩ := x86_decode_boundary hf hfd hb hd
    exact ⟨s, j, hs, hsd⟩

/-- `NativeMachEvConclFor` on the image's text (`code`, `relocs`) with the engine's invariant: every
related state under the guard is `Good`. -/
def NativeMachEvConclX86In {World : Type} (code : List Std.U8) (relocs : List Reloc) (dataAddr : String → Option (BitVec 64)) (lim : Nat)
    (model : NativeModel X86St World) (target : BeamcCore.Opt.Target) (st : Stages)
    (img obj : Image) (bootRet : BitVec 64) (literals : ConstArea)
    (i : MachEvInst) (G : MachEvInst → MachEv.State World → Prop)
    (Start : Nat → List FullVal → Process World → EventState X86St World → Prop) : Prop :=
  InstanceOf target st img i ∧ i.prog.entryRet = bootRet ∧
    i.prog.literals = literals ∧ ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) ∧
    LitSees st i.prog ∧
  ∃ outer : NativeHopAt (x86LTSR code relocs dataAddr) (x86RedsBackend code) model obj i (G i),
    (∀ call process native, model.boot obj call process native →
      ∀ (lowered : FullSsa.Program) point,
        Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
          (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∃ s0, outer.related native s0 [] ∧ MachBoot i st call process s0) ∧
    (∀ g args process native, Start g args process native →
      ∃ s0, outer.related native s0 [] ∧ MachBootAt i g args process s0) ∧
    (∀ {t m owed}, outer.related t m owed →
      G i m →
      (∀ k tr m', RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) m k tr m' →
        m'.outcome ≠ .fault) →
      ((∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime m trace m') ∨
        (∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) ∨
        Halts i.arch i.abi i.prog (i.tbl World) m ∨
        (∃ trace, StackExit i.arch i.abi i.prog (i.tbl World) m trace) ∨
        (∃ trace, MachEv.Killed i.arch i.abi i.prog (i.tbl World) m trace)) →
      (∃ events t', NativeEdge (x86LTSR code relocs dataAddr) (x86RedsBackend code) model obj t events t') ∨
        (∃ last final, EventFinal model.abi t last final) ∨ model.abi.failStopAt t.cpu ∨
          ∃ e, model.abi.envEndAt t.cpu t.world e) ∧
    (∀ {t m owed}, outer.related t m owed → G i m →
      Good code lim obj.redsSites t) ∧
    (∀ {t m owed}, outer.related t m owed → t.world = m.proc.world)

/-- **`nativeMachEvConcl_prefix`**: the engine's conclusion on the image's text and relocations,
with its `Good` closure, is the conclusion on the object's text `code ++ pad` and relocations
`relocs ++ extra` (the simulation related only at `Good` states). -/
theorem nativeMachEvConcl_prefix {World : Type} {code pad : List Std.U8}
    {relocs extra : List Reloc} (hextra : ∀ r ∈ extra, code.length ≤ r.offset.val)
    {model : NativeModel X86St World} {target : BeamcCore.Opt.Target} {st : Stages}
    {img obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {i : MachEvInst} {G : MachEvInst → MachEv.State World → Prop}
    {Start : Nat → List FullVal → Process World → EventState X86St World → Prop}
    (h : NativeMachEvConclX86In code relocs dataAddr (code ++ pad).length model target st img obj bootRet
      literals i G Start) :
    NativeMachEvConclFor (x86LTSR (code ++ pad) (relocs ++ extra) dataAddr) (x86RedsBackend (code ++ pad))
      model target st img obj bootRet literals i G Start := by
  obtain ⟨hinst, hret, hlit, hpo, hsees, outer, hboot, hstart, hprog, good, worlds⟩ := h
  have edges : ∀ {t : EventState X86St World}, Good code (code ++ pad).length obj.redsSites t →
      ∀ {o t'}, NativeEdge (x86LTSR (code ++ pad) (relocs ++ extra) dataAddr) (x86RedsBackend (code ++ pad))
        model obj t o t' ↔ NativeEdge (x86LTSR code relocs dataAddr) (x86RedsBackend code) model obj t o t' :=
    fun g => eventEdge_prefix_iff hextra g.1 g.2
  let outer' : NativeHopAt (x86LTSR (code ++ pad) (relocs ++ extra) dataAddr) (x86RedsBackend (code ++ pad))
      model obj i (G i) :=
    { outer with
      continuing := fun {_ _ _} r g {_ _} e => outer.continuing r g ((edges (good r g)).mp e) }
  refine ⟨hinst, hret, hlit, hpo, hsees, outer', hboot, hstart, ?_, fun rel => worlds rel⟩
  intro t m owed r g nofault progress
  rcases hprog r g nofault progress with ⟨events, t', e⟩ | fin | stop
  · exact Or.inl ⟨events, t', (edges (good r g)).mpr e⟩
  · exact Or.inr (Or.inl fin)
  · exact Or.inr (Or.inr stop)

end BeamcProofs.Top.PrefixX86
