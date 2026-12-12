import BeamcProofs.Top.NativeRunPlanX86
import BeamcProofs.Top.Obligations
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Top.NativeEncodedIn

/-!
# The env ops on x86-64 (`DivRem`, `FloatNeg`, `PrimDesc`, `LeaSym`)

An env op's effect reads the function's constants (`m.env`): its bytes implement it only under
the target's configuration (`envOk`: `div`, `fneg`, the primitive ids of `wit.prims`). ENC-IN
leaves them out of the local layout (`own`: not an env op) and states them apart
(`X86EnvLayout`): a block under `EffPre ∧ envOk m.env` for `DivRem` / `FloatNeg` / `PrimDesc`, the
`lea r64, [rip + disp32]` bytes with their `X86Pc32` relocation for `LeaSym` (run by
ISA-DATA-RELOC). At a block start `m.env = prog.consts f` (`TopFacts`), and the instance's
constants satisfy `envOk` (`X86OpFacts.envConsts`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

/-- Op `k` is not an env op (ENC-IN's local layout owns it). -/
def NotEnvAt (ops : List mach.MachOp) (k : Nat) : Prop := ¬ EnvEffectOp (ops[k]?.getD .Trap)

/-- **The env ops' layout** (ENC-IN, third part; E5's `x86EnvBlock`, In version). -/
structure X86EnvLayout (ops : List mach.MachOp) (code : List Std.U8) (relocs : List Reloc)
    (addr : Nat → Nat) (envOk : MachConsts → Prop) (symName : mach.SymRef → String) : Prop where
  block : ∀ k op, ops[k]? = some op → EnvEffectOp op → (∀ d sym, op ≠ .LeaSym d sym) → ∃ bs,
    X86BytesAt code (addr k) bs ∧ addr (k + 1) = addr k + bs.length ∧
      BlockInX86 bs (effOp op) (fun m => EffPre op m ∧ envOk m.env)
  leaSym : ∀ k d sym, ops[k]? = some (.LeaSym d sym) → ∃ disp,
    X86BytesAt code (addr k) (leaRipBytes d disp) ∧
      RelocAtX86Pc32 relocs (addr k + 3) (symName sym) ∧ addr (k + 1) = addr k + 7

/-- **An env op's step** (not `LeaSym`) runs inside its bytes to the op's result. -/
theorem x86_env_step {ops : List mach.MachOp} {code : List Std.U8} {relocs : List Reloc}
    {addr : Nat → Nat} {envOk : MachConsts → Prop} {symName : mach.SymRef → String}
    (h : X86EnvLayout ops code relocs addr envOk symName) {op : mach.MachOp} {m m' : MState}
    {s : X86St} (hop : ops[m.pc]? = some op) (env : EnvEffectOp op)
    (notLea : ∀ d sym, op ≠ .LeaSym d sym) (ok : envOk m.env) (hs : X86Match addr m s)
    (step : MachStep ops m m') :
    ∃ s', RunWithin (x86LTS code) X86St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      X86Match addr m' s' := by
  have hpc : s.pc = addr m.pc := hs.1
  have run : ∀ op', ops[m.pc]? = some op' → EffPre op' m → m' = (effOp op' m).adv →
      ∃ s', RunWithin (x86LTS code) X86St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
        X86Match addr m' s' := by
    intro op' hop' hen hm
    obtain rfl : op' = op := Option.some.inj (hop'.symm.trans hop)
    obtain ⟨bs, hcode, hlen, hblock⟩ := h.block _ _ hop env notLea
    obtain ⟨s', hrun, hpc', hr⟩ := hblock code s m (hpc.symm ▸ hcode) hs.2 ⟨hen, ok⟩
    refine ⟨s', ?_, ?_, ?_⟩
    · rw [← hpc]; exact hrun.mono (Nat.le_refl _) (by unfold localEnd; omega)
    · have hp : ((effOp op' m).adv).pc = m.pc + 1 := by simp [MState.adv]
      rw [hm, hp, hpc', hpc, hlen]
    · rw [hm]; exact hr
  have notEnv : ∀ op', ops[m.pc]? = some op' → ¬ EnvEffectOp op' → False := fun op' h' hn =>
    hn (Option.some.inj (h'.symm.trans hop) ▸ env)
  cases step with
  | divRem hl hdef => exact run _ hl hdef rfl
  | floatNeg hl _ _ hdef => exact run _ hl hdef rfl
  | primDesc hl _ => exact run _ hl trivial rfl
  | leaSym hl _ => exact absurd (Option.some.inj (hl.symm.trans hop)).symm (notLea _ _)
  | _ => exact (notEnv _ (by assumption) (by simp [EnvEffectOp])).elim

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **`local_plan` from the op's forced run**: a local step whose native run stays inside the op's
plain bytes and moves the address is a lane to the step's exit. -/
theorem local_plan_run (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ops : List mach.MachOp} {x : X86St} {ms : State W} {m' : MState}
    {world : W} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : world = ms.proc.world) (rel : IsaMachEvRelX86 mabi prog ms x)
    (fn : prog.funcs[ms.func]? = some ops)
    (sim : ∃ y, RunWithin (x86LTS code) X86St.pc (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc) x y ∧ X86Match (opAddrOf prog ms.func) m' y)
    (mstep : MachStep ops ms.m m') (top' : TopRet mabi dep prog { ms with m := m' })
    (facts' : TopFacts dep prog { ms with m := m' }) (start' : start ms.func m'.pc = true)
    (zone : X86PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (keep : ∀ r, r = 4 ∨ r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r)
    (heapLimit : HeapLimitKept mabi ms m')
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨y, run, matched⟩ := sim
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m' } :=
    .localOp running fn mstep heapLimit
  have block : X86Block code mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel.keep matched keep heapLimit, top', facts', start', hw⟩⟩
  rcases quiet_of_runWithin quiet pcOf zone run with rfl | ⟨n, u, qrun, here, last⟩
  · exact absurd (matched.1.symm.trans rel.match_.1) moves
  · exact ⟨n, ⟨u, world⟩, exit_of_quiet (runtime := runtime)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (Block := X86Block code mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block⟩

/-- **An env op** (`DivRem`, `FloatNeg`, `PrimDesc`) starts a block whose exit is the next op's
block: its bytes run under the function's constants (`TopFacts`: `m.env = prog.consts f`, which
satisfy `envOk`). -/
theorem envOp_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} {envOk : MachConsts → Prop} {symName : mach.SymRef → String}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (envL : X86EnvLayout ops code relocs (opAddrOf prog ms.func) envOk symName)
    (ok : envOk (prog.consts ms.func))
    (P : PinnedSafe pinnedX86 prog) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (env : EnvEffectOp op) (notLea : ∀ d sym, op ≠ .LeaSym d sym)
    (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : X86PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedX86, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 4 ∨ r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl | rfl) <;> exact keepAll _ (by simp [pinnedX86])
  have top' : TopRet mabi dep prog { ms with m := m' } := top.keepSp (keep 4 (.inl rfl)) depth
  have facts' : TopFacts dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (.inl rfl)) depth
  have ok' : envOk ms.m.env := by rw [facts.1]; exact ok
  exact local_plan_run (tbl := tbl) quiet pcOf running pending hw rel fn
    (x86_env_step envL hop env notLea ok' rel.match_ mstep) mstep top' facts' (allStart _ _) zone
    keep (heapLimit_of_guard guard fn hop nl mstep) moves

end BeamcProofs.Top
