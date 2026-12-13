import BeamcProofs.Top.NativeRunPlanA64
import BeamcProofs.Top.NativeEncodedIn

/-!
# The env ops on AArch64 (`DivRem`, `FloatNeg`, `PrimDesc`)

As on x86-64 (`NativeEnvX86.lean`): ENC-IN-A64 states the env ops apart (`A64EnvLayout`), a block
under `EffPre ∧ envOk m.env`; at a block start `m.env = prog.consts f` (`TopFactsA64`). `LeaSym`
(every symbol a linker relocation on AArch64) is ISA-DATA-RELOC's.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

/-- **An env op's step** (not `LeaSym`, AArch64) runs inside its words to the op's result. -/
theorem a64_env_step {ops : List mach.MachOp} {code : List Std.U8} {relocs : List Reloc}
    {addr : Nat → Nat} {envOk : MachConsts → Prop} {symName : mach.SymRef → String}
    (h : A64EnvLayout ops code relocs addr envOk symName) {op : mach.MachOp} {m m' : MState}
    {s : A64St} (hop : ops[m.pc]? = some op) (env : EnvEffectOp op)
    (notLea : ∀ d sym, op ≠ .LeaSym d sym) (ok : envOk m.env) (hs : A64Match addr m s)
    (step : MachStep ops m m') :
    ∃ s', RunWithin (a64LTS code) A64St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      A64Match addr m' s' := by
  have hpc : s.pc = addr m.pc := hs.1
  have run : ∀ op', ops[m.pc]? = some op' → EffPre op' m → m' = (effOp op' m).adv →
      ∃ s', RunWithin (a64LTS code) A64St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
        A64Match addr m' s' := by
    intro op' hop' hen hm
    obtain rfl : op' = op := Option.some.inj (hop'.symm.trans hop)
    obtain ⟨ws, hcode, hlen, hblock⟩ := h.block _ _ hop env notLea
    obtain ⟨s', hrun, hpc', hr⟩ := hblock code (addr m.pc) s m hcode hpc hs.2 ⟨hen, ok⟩
    refine ⟨s', hrun.mono (Nat.le_refl _) (by unfold localEnd; omega), ?_, ?_⟩
    · have hp : ((effOp op' m).adv).pc = m.pc + 1 := by simp [MState.adv]
      rw [hm, hp, hpc', hlen]
    · rw [hm]; exact hr
  have notEnv : ∀ op', ops[m.pc]? = some op' → ¬ EnvEffectOp op' → False := fun op' h' hn =>
    hn (Option.some.inj (h'.symm.trans hop) ▸ env)
  cases step with
  | divRem hl hdef => exact run _ hl hdef rfl
  | floatNeg hl _ _ hdef => exact run _ hl hdef rfl
  | primDesc hl _ => exact run _ hl trivial rfl
  | leaSym hl _ => exact absurd (Option.some.inj (hl.symm.trans hop)).symm (notLea _ _)
  | _ => exact (notEnv _ (by assumption) (by simp [EnvEffectOp])).elim

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **An env op** (`DivRem`, `FloatNeg`, `PrimDesc`; AArch64) starts a block whose exit is the next
op's block. -/
theorem envOp_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} {envOk : MachConsts → Prop} {symName : mach.SymRef → String}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu)
    (top : TopRetA64 mabi dep prog ms) (facts : TopFactsA64 dep prog ms)
    (guard : Guard Arch.a64 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (envL : A64EnvLayout ops code relocs (opAddrOf prog ms.func) envOk symName)
    (ok : envOk (prog.consts ms.func))
    (P : PinnedSafe pinnedA64 prog) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (env : EnvEffectOp op) (notLea : ∀ d sym, op ≠ .LeaSym d sym)
    (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : A64PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedA64, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 31 ∨ r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl | rfl) <;> exact keepAll _ (by simp [pinnedA64])
  have top' : TopRetA64 mabi dep prog { ms with m := m' } := top.keepSp (keep 31 (.inl rfl)) depth
  have facts' : TopFactsA64 dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 31 (.inl rfl)) depth
  have ok' : envOk ms.m.env := by rw [facts.1]; exact ok
  obtain ⟨y, run, matched⟩ := a64_env_step envL hop env notLea ok' rel.match_ mstep
  have heapLimit := heapLimit_of_guardA64 guard fn hop nl mstep
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] { ms with m := m' } :=
    .localOp running fn mstep heapLimit
  have block : A64Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel.keep matched keep heapLimit, top', facts', allStart _ _, hw⟩⟩
  rcases quiet_of_runWithinA64 quiet pcOf zone run with rfl | ⟨n, u, qrun, here, last⟩
  · exact absurd (matched.1.symm.trans rel.match_.1) moves
  · have ex := exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block
    exact ⟨n, ⟨u, world⟩, ex⟩

end BeamcProofs.Top
