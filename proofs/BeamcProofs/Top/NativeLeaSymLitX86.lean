import BeamcProofs.Top.NativeLeaSymX86

/-!
# `LeaSym` of a literal on x86-64 (ISA-DATA-RELOC, cert-69)

ENC-IN's env layout (`X86EnvLayout.leaSym`) puts a literal's `lea dst, [rip + disp]` at the op's
address with an `X86Pc32` data relocation (addend −4) to the literal's symbol `S` at its
displacement field, and the next op seven bytes on. On the linked image the instruction loads
`S`'s linked address (`x86LTSR`'s data step, `X86DataLeaAt`): when `S` is linked at `a`
(`dataAddr S = some a`, `TCB-LINK` `LINK-DATA`) and no other relocation patches the seven bytes, the
`lea` is one native step writing `a` to `dst`. Under the function's constants whose `syms` of the
literal is `a` (`instX86`'s `x86SymAddrD`), that step is the op's `MachStep`: one block, one
`localOp` edge (`single_exit`).
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

/-- **The zone of a literal's `lea`** at `lo` (to `S`): no reduction site at its address and no
relocation patches its seven bytes other than its own `X86Pc32` field (`X86DataLeaAt`'s last
clause; the literal counterpart of `X86PlainBody`). -/
def X86DataLeaZone (relocs : List Reloc) (costs : Nat → Option Nat) (S : String) (lo : Nat) :
    Prop :=
  costs lo = none ∧ ∀ rr ∈ relocs,
    (rr.offset.val = lo + 3 ∧ rr.symbol = S ∧ rr.kind = .X86Pc32 ∧ rr.addend.val = -4) ∨
      rr.offset.val + relocWidth rr.kind ≤ lo ∨ lo + 7 ≤ rr.offset.val

/-- A literal's `lea` is not the NaN case: `x86LTSR` is deterministic there. -/
theorem not_nanSelfAt_of_dataLea {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    {r : Std.U8} {a : BitVec 64} (h : X86DataLeaAt code relocs dataAddr s.pc r a) :
    ¬ X86NanSelfAt code s := by
  obtain ⟨-, disp, S, hb, -⟩ := h
  rintro ⟨bs, i, hb', hd', nan⟩
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb (lea_rip_decode r disp) hb' hd'
  exact x86_not_nanSelf_of_pfx_ne (by simp) nan

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **A literal's `LeaSym`** starts a block whose exit is the next op's block (the `leaSym`
field's shape for a literal): its `lea` is one data step of `x86LTSR` to the literal's linked
address, which is the function's `syms` of the literal. -/
theorem leaSymLit_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {d : Std.U8}
    {n : Std.U32} {m' : MState} {envOk : MachConsts → Prop}
    {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat} {a : BitVec 64}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (envL : X86EnvLayout ops code relocs (opAddrOf prog ms.func) envOk symName xsym)
    (linked : dataAddr (symName (.Literal n)) = some a)
    (hsyms : (prog.consts ms.func).syms (.Literal n) = a)
    (P : PinnedSafe pinnedX86Cut prog) (hb : HeapRegOk mabi prog ms) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some (.LeaSym d (.Literal n))) (hd : d.val < 16)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : X86DataLeaZone relocs costs (symName (.Literal n)) (opAddrOf prog ms.func ms.m.pc)) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at hw rel
  have keepAll : ∀ r ∈ pinnedX86Cut, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl) <;> exact keepAll _ (by simp [pinnedX86Cut])
  have heap : HeapStep mabi ms m' := hb ops m' fn mstep
  have top' : TopRet mabi dep prog { ms with m := m' } := top.keepSp (keep 4 (.inl rfl)) depth
  have facts' : TopFacts dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (.inl rfl)) depth
  have hsym : ms.m.env.syms (.Literal n) = a := by rw [facts.1]; exact hsyms
  have heapLimit := heapLimit_of_guard guard fn hop (fun l h => by cases h) mstep
  have hpc : x.pc = opAddrOf prog ms.func ms.m.pc := rel.match_.1
  obtain ⟨disp, hcode, hreloc, hnext⟩ := envL.leaSym ms.m.pc d n hop
  have hl : X86DataLeaAt code relocs dataAddr x.pc d a := by
    rw [hpc]; exact ⟨hd, disp, _, hcode, hreloc, linked, zone.2⟩
  have step : (x86LTSR code relocs dataAddr).step x none ((x.write (d.bv.setWidth 4) a).adv 7) :=
    ⟨rfl, Or.inr (Or.inr ⟨d, a, hl, rfl⟩)⟩
  have det : ∀ e₁ e₂ u₁ u₂, (x86LTSR code relocs dataAddr).step x e₁ u₁ →
      (x86LTSR code relocs dataAddr).step x e₂ u₂ → u₁ = u₂ :=
    fun _ _ _ _ h₁ h₂ => x86LTSR_step_det h₁ h₂ (not_nanSelfAt_of_dataLea hl)
  have inText : x.pc < code.length := by
    obtain ⟨-, -, -, -, hlen, -⟩ := dataLea_decodes hl; omega
  have matched : X86Match (opAddrOf prog ms.func) m' ((x.write (d.bv.setWidth 4) a).adv 7) := by
    rw [machStep_leaSym_eq mstep hop, hsym]
    refine ⟨?_, ?_⟩
    · simp only [MState.adv, X86St.adv]
      simp [X86St.write, MState.set, hnext, hpc]
    · simp only [MState.adv]
      exact ⟨x86_write_regs rel.match_.2 d _ hd, rel.match_.2.cmp, rel.match_.2.mem,
        rel.match_.2.overflow, rel.match_.2.xflags⟩
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m' } :=
    .localOp running fn mstep heapLimit
  have block : X86Block code relocs costs mabi prog ret dep start
      ⟨(x.write (d.bv.setWidth 4) a).adv 7, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel.keepH matched keep heap heapLimit, top', facts', allStart _ _, hw⟩⟩
  exact ⟨0, ⟨x, world⟩, .zero _,
    single_exit quiet pcOf inText (by rw [hpc]; exact zone.1) det step (k := 1) (by omega)
      (RelSeg.cons edge (.nil _)) block⟩

end BeamcProofs.Top
