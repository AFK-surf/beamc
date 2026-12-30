/-
# F0 templates: shared definitions

Definitions and small lemmas several F0 template files use, kept apart from the templates so that a
template compiles without the others. Moved without change from `Raise.lean` (`state_eta`,
`bv_ofNat_toNat`), `TailMfa.lean` (`RootsInFrame`, `not_root`) and `Entry.lean` (`PreCheck`,
`PreFrame`), and `charge_spec` (from `Jump.lean` and `Reds.lean`).
-/
import BeamcProofs.Sim.F0.Boundary
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.F0.Frame
import BeamcProofs.Opt.FullPassSound.Trace

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open MachEv MachRel
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type}

/-- No word represents a match context: its offset word carries `MATCH_CTX_FLAG`, which `FullRepr` rejects. -/
theorem FullRepr.not_matchCtx {h : HeapView} {w : BitVec 64} {address : Nat} :
    ¬ FullRepr h w (.matchCtx address) := by
  intro r
  cases r with
  | legacy r _ =>
    obtain ⟨old, -, same⟩ := r
    cases old <;> simp [FullVal.ofVal] at same
  | entity _ _ entity => cases entity

/-- The arguments words represent hold no match context. -/
theorem argsRepr_no_ctx {h : HeapView} :
    ∀ {ws : List (BitVec 64)} {vs : List FullVal}, ArgsRepr h ws vs →
      ∀ address, FullVal.matchCtx address ∉ vs
  | [], _, .nil, _ => by simp
  | _ :: _, _ :: _, .cons r rs, address => by
    intro member
    rcases List.mem_cons.mp member with rfl | member
    · exact FullRepr.not_matchCtx r
    · exact argsRepr_no_ctx rs address member

/-- Charging reductions emits at most `evYield`, which `eraseInternalEvents` drops. -/
theorem charge_spec (slice budget cost : Nat) :
    ∃ tr reds, Spec.charge slice budget cost = (tr, reds) ∧ eraseInternalEvents tr = [] := by
  unfold Spec.charge
  split <;> simp [yieldTrace, eraseInternalEvents]

/-- A state that differs from `s` only in its machine and process parts. -/
theorem state_eta {u s : MachEv.State W} (func : u.func = s.func) (frames : u.frames = s.frames)
    (outcome : u.outcome = s.outcome) (top : u.stackTop = s.stackTop) (lo : u.stackLo = s.stackLo)
    (entered : u.entered = s.entered) : u = { s with m := u.m, proc := u.proc } := by
  cases u; cases s; simp_all

theorem bv_ofNat_toNat (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt])

/-- **Before the stack check.** The state `u` of the entry function at op `q`, from the boot state
`s0`: SP, the arguments, the return address, `ctx` and the process part as at boot (the
representations may only grow, `stack_limit` may only decrease), and the frame fits above
`stackLo`. -/
structure PreCheck (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (s0 u : MachEv.State W) : Prop where
  func : u.func = s0.func
  frames : u.frames = []
  running : u.outcome = .running
  notEntered : u.entered = false
  stackTop : u.stackTop = s0.stackTop
  stackLo : u.stackLo = s0.stackLo
  env : u.m.env = prog.consts u.func
  sp : u.m.regs arch.spReg = s0.m.regs arch.spReg
  ctx : u.m.regs arch.ctxReg = u.proc.ctxAddr
  args : ∀ r ∈ arch.cArgs, u.m.regs r = s0.m.regs r
  /-- The x registers (the entry's parameters past `cArgs`) are as at the boot. -/
  xwords : ∀ i, i < abi.xMax → xWord abi u i = xWord abi s0 i
  ra : raOf arch u.m = prog.entryRet
  repr : ∀ w v, FullRepr (heapView arch prog s0) w v → FullRepr (heapView arch prog u) w v
  /-- Signals may arrive at the entry template's runtime call (`GrowStack`): the world moved by
  fetches of `pending` and the mailbox kept the boot words and gained theirs (no exit). -/
  arrived : ∃ pending, runtime.Fetches s0.proc.pid s0.proc.world pending none u.proc.world ∧
    u.proc.mailbox.take s0.proc.mailbox.length = s0.proc.mailbox ∧
    ArgsRepr (heapView arch prog u) (u.proc.mailbox.drop s0.proc.mailbox.length) (pending.map (·.2))
  pid : u.proc.pid = s0.proc.pid
  pending : u.proc.pendingExit = none
  sep : Separated arch abi u
  xplace : XExtraPlaced abi u
  aligned : ((u.m.regs arch.spReg).toNat + arch.raPush) % 16 = 0
  lo : u.stackLo.toNat ≤ (u.m.regs arch.spReg).toNat
  hi : (u.m.regs arch.spReg).toNat + arch.raPush ≤ u.stackTop.toNat
  limitLo : u.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi u .stackLimit).toNat
  limitHi : (ctxWord abi u .stackLimit).toNat ≤ (u.m.regs arch.spReg).toNat
  bigLo : 2 ^ 31 + 64 ≤ u.stackLo.toNat

/-- The boot state's `x_extra` placement. -/
theorem _root_.BeamcProofs.Sim.MachEv.Init.xplace {arch : Arch} {abi : Abi} {prog : Prog} {f : Nat}
    {s : MachEv.State W} (init : MachEv.Init arch abi prog f s) : XExtraPlaced abi s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x⟩ := init
  exact x.placed

/-- `PreCheck` and the frame fits above `stackLo`. -/
structure PreFrame (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (s0 u : MachEv.State W) : Prop
    extends PreCheck arch abi prog runtime s0 u where
  /-- The frame and a call's return address (`raPush`, R-RT-STACK-LIMIT) fit above `stackLo`. -/
  fits : u.stackLo.toNat + prog.frameSize u.func + arch.raPush ≤ (u.m.regs arch.spReg).toNat

/-- The StackMap rows of function `g` name frame slots below the save area, or registers. -/
def RootsInFrame (arch : Arch) (prog : Prog) (g : Nat) : Prop :=
  ∀ p rs, prog.stackRoots g p = some rs → ∀ fl ∈ rs, ∀ off, fl = .slot off →
    off + 8 + saveBytes arch prog g ≤ prog.frameSize g

variable {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}

/-- A word of the live stack above the frame's slot area is no root of a call at the top level:
the StackMap slots lie in the slot area and the `ctx` words outside the stack. -/
theorem not_root {lim : Nat} (env : MoveEnv arch abi prog s lim) (roots : RootsInFrame arch prog s.func)
    (top : s.frames = []) {k liveX : Nat} {a : BitVec 64}
    (above : (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤
      a.toNat)
    (below : a.toNat + 8 ≤ s.stackTop.toNat) :
    Loc.slot a ∉ machRoots arch abi prog s k liveX := by
  have room := env.room
  have lo := env.lo
  intro mem
  simp only [machRoots, top, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_map] at mem
  have ctxOut : ∀ f, CtxReal abi f → ¬ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f) = a) := by
    intro f hf e
    obtain ⟨_, _, outside⟩ := env.ctxw f hf
    simp only [ctxA, e] at outside
    omega
  rcases mem with (⟨fl, hfl, e⟩ | ⟨f, hf, e⟩) | ⟨i, hi, e⟩
  · cases fl with
    | reg r => cases e
    | slot off =>
      simp only [FLoc.at, Loc.slot.injEq] at e
      cases hrs : prog.stackRoots s.func k with
      | none => rw [hrs] at hfl; cases hfl
      | some rs =>
        rw [hrs] at hfl
        have bound := roots k rs hrs _ hfl off rfl
        have lt : (s.m.regs arch.spReg).toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.stackTop.isLt; omega)]
          have := s.stackTop.isLt; omega
        have := toNat_add_small _ _ lt
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.stackTop.isLt; omega)] at this
        omega
  · have hr : CtxReal abi f := by
      have hf' : f = .excReason ∨ f = .excTrace := by simp [List.mem_filter] at hf; tauto
      rcases hf' with rfl | rfl <;> trivial
    exact ctxOut f hr (Loc.slot.inj e)
  · exact ctxOut (.xReg i) (show i < abi.xRegs by simp at hi; omega) (Loc.slot.inj e)

end BeamcProofs.Sim.F0
