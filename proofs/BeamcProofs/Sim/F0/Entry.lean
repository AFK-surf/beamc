/-
# F0 templates: `entry`

Table entry `entry: [unless leaf, FRAME <= 512: Lea S0,[SP-n] (n >= FRAME+slack); Load
S1,[CTX+STACK_LIMIT]; CmpRR S0,S1; Jcc Ult -> cold_grow; Label back]?; FrameEnter FRAME (iff
FRAME != 0); Moves | from A(i) = param i, CSR(i) = entry words, CTX pinned` and `cold_grow:
GrowStack g (g >= FRAME); Jmp back | A(*), X(*), CTX, CSRs preserved` (`table.rs`).

The entry template runs from the entry function's first op (`MachEv.Init`) to the first row's
boundary, where it establishes `MachRel` with the initial source state (`State.initial`): the
source does not move. It is split at the frame:

* `PreFrame`: before `FrameEnter`, what the boot state gives and the stack check (or the leaf
  bound) adds: the frame fits above `stackLo`;
* `entry_body`: from `PreFrame`, `FrameEnter` (for **every** post-state the relation allows) and
  the moves, `MachRel` holds at the first row (and with it `entered`).

The stack check and `cold_grow` (`GrowStack`, with `MachEv.StackExit` when the reservation is
exhausted) establish `PreFrame` (`Sim/F0/EntryProbe.lean`).
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Boundary
import BeamcProofs.Sim.F0.Frame

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-- A word outside a byte range that does not wrap keeps its value when only the range changes. -/
theorem read64_outside_range {m m' : Memory} {lo : BitVec 64} {len : Nat}
    (same : ∀ b, ¬ (b - lo).toNat < len → m' b = m b) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hlo : lo.toNat + len ≤ 2 ^ 64)
    (sep : a.toNat + 8 ≤ lo.toNat ∨ lo.toNat + len ≤ a.toNat) :
    m'.read64 a = m.read64 a := by
  have keep : ∀ i, i < 8 → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := by
    intro i hi
    apply same
    have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    rw [BitVec.toNat_sub, hai]
    have := lo.isLt
    rcases sep with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 ^ 64 - lo.toNat + (a.toNat + i) = (a.toNat + i - lo.toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have k0 : m' a = m a := by simpa using keep 0 (by decide)
  change m' (a + BitVec.ofNat 64 7) ++ m' (a + BitVec.ofNat 64 6) ++
    m' (a + BitVec.ofNat 64 5) ++ m' (a + BitVec.ofNat 64 4) ++
    m' (a + BitVec.ofNat 64 3) ++ m' (a + BitVec.ofNat 64 2) ++
    m' (a + BitVec.ofNat 64 1) ++ m' a =
    m (a + BitVec.ofNat 64 7) ++ m (a + BitVec.ofNat 64 6) ++ m (a + BitVec.ofNat 64 5) ++
    m (a + BitVec.ofNat 64 4) ++ m (a + BitVec.ofNat 64 3) ++ m (a + BitVec.ofNat 64 2) ++
    m (a + BitVec.ofNat 64 1) ++ m a
  rw [k0, keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), keep 4 (by decide),
    keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

/-- A change confined to a range of the stack keeps the heap view. -/
theorem heapView_stackRange {arch : Arch} {prog : Prog} {s : MachEv.State W} {m' : MState}
    {lo : BitVec 64} {len lim : Nat} (same : ∀ b, ¬ (b - lo).toNat < len → m'.mem b = s.m.mem b)
    (heap : m'.regs arch.heapReg = s.m.regs arch.heapReg)
    (hlo : s.stackLo.toNat ≤ lo.toNat) (hhi : lo.toNat + len ≤ s.stackTop.toNat)
    (hheap : (s.m.regs arch.heapReg).toNat ≤ lim)
    (young : s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨ lim ≤ s.stackLo.toNat) :
    heapView arch prog { s with m := m' } = heapView arch prog s := by
  have top := s.stackTop.isLt
  have key : ∀ a, s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat →
      Memory.words m'.mem a = Memory.words s.m.mem a := by
    intro a ⟨h1, h2⟩
    unfold Memory.words
    split
    · rename_i h
      have ea : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2]
      rw [read64_outside_range same (by rw [ea]; omega) (by omega) (by rw [ea]; omega)]
    · rfl
  simp only [heapView, heap]
  congr 1
  funext a
  split
  · rfl
  · split
    · rename_i h; exact key a h
    · rfl

/-- **The certificate of the entry template from the frame on**, at op `q` of function `g`:
`FrameEnter FRAME` iff the frame is nonzero, then moves to the first row's boundary that put each
entry parameter's location from its argument register.

A hand-written Lean mirror of the linear checker's entry `Form::Entry` (`table.rs:260`), from the
frame on (`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting
implies it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure EntryBodyOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert)
    (ops moves : List mach.MachOp) (q : Nat) : Prop where
  funcs : prog.funcs[g]? = some ops
  frame : (prog.frameSize g = 0 ∧ fc.opAt fc.base = some (q + moves.length) ∧
      ∀ i (h : i < moves.length), ops[q + i]? = some moves[i]) ∨
    (prog.frameSize g ≠ 0 ∧ (∃ fr : Std.U32, fr.val = prog.frameSize g ∧
      ops[q]? = some (.FrameEnter fr)) ∧ fc.opAt fc.base = some (q + 1 + moves.length) ∧
      ∀ i (h : i < moves.length), ops[q + 1 + i]? = some moves[i])
  movesOk : MovesOk arch abi prog g moves
  locs : ∀ (j : Nat) id l, fc.entry[j]? = some id → fc.loc fc.base id = some l → j < arch.cArgs.length + abi.xMax ∧
    SrcOk arch abi prog g (Src.ofVLoc l) ∧ movesSrc arch moves (Src.ofVLoc l) = argSrc arch abi j

/-- The frame step of the entry template from `u`: nothing (zero frame), or `FrameEnter` to any
post-state the relation allows. -/
def EnterStep (arch : Arch) (prog : Prog) (ops : List mach.MachOp) (u : MachEv.State W)
    (m' : MState) (ent : Bool) : Prop :=
  (prog.frameSize u.func = 0 ∧ m' = u.m ∧ ent = u.entered) ∨
  (prog.frameSize u.func ≠ 0 ∧ ent = true ∧ ∃ fr : Std.U32, fr.val = prog.frameSize u.func ∧
    ops[u.m.pc]? = some (.FrameEnter fr) ∧
    FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')

/-- The frame step is nothing (zero frame) or a `MachEv` step (`FrameEnter`, not determined:
the spill area it leaves is any). -/
theorem enterStep_step {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ops : List mach.MachOp} {u : MachEv.State W} {m' : MState} {ent : Bool}
    (running : u.outcome = .running) (hops : prog.funcs[u.func]? = some ops)
    (fits : u.stackLo.toNat + prog.frameSize u.func ≤ (u.m.regs arch.spReg).toNat)
    (step : EnterStep arch prog ops u m' ent) :
    (m' = u.m ∧ ent = u.entered) ∨
      MachEvStep arch abi prog tbl runtime u [] { u with m := m', entered := ent } := by
  rcases step with ⟨-, rfl, rfl⟩ | ⟨hf, rfl, fr, hfr, hop, post⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.frameEnter running (opAt_of hops hop) (by rw [hfr]; exact hf) (by rw [hfr]; exact fits)
      post)

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
  {s0 u : MachEv.State W} {fc : FuncCert}

/-- The `x_extra` fields of `MoveEnv` after the frame is entered: the `x_extra` pointer word lies
outside the stack, so the entry's stack writes keep it (`PreCheck.xplace`). -/
theorem moveEnvX_of_pre {s0 u : MachEv.State W} (pre : PreCheck arch abi prog runtime s0 u) {m' : MState}
    {ent : Bool} (lo' : u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat)
    (hi : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat)
    (mem' : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ (m'.regs arch.spReg).toNat ∨ (u.m.regs arch.spReg).toNat ≤ a.toNat) →
      m'.mem.read64 a = u.m.mem.read64 a) :
    let s : MachEv.State W := { u with m := m', entered := ent }
    (ctxWord abi s .xExtra).toNat + 8 * xExtraCap abi = s.stackLo.toNat ∧
    (∀ f, CtxReal abi f → (ctxA abi s f).toNat + 8 ≤ (ctxWord abi s .xExtra).toNat ∨
      s.stackLo.toNat ≤ (ctxA abi s f).toNat) ∧
    (s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨
      (ctxWord abi u .heapLimit).toNat ≤ (ctxWord abi s .xExtra).toNat) := by
  intro s
  have xE : ctxWord abi s .xExtra = ctxWord abi u .xExtra := by
    obtain ⟨fit, -, outside⟩ := pre.sep.2.2.1 .xExtra (ctxReal_of_notX (fun _ h => by cases h))
    show m'.mem.read64 (ctxA abi u .xExtra) = u.m.mem.read64 (ctxA abi u .xExtra)
    apply mem' _ fit
    rcases outside with h | h
    · exact .inl (by show (ctxA abi u .xExtra).toNat + 8 ≤ _; unfold ctxA; omega)
    · exact .inr (by show _ ≤ (ctxA abi u .xExtra).toNat; unfold ctxA; omega)
  obtain ⟨xp, xy, xc⟩ := pre.xplace
  exact ⟨by rw [xE]; exact xp, fun f hf => by rw [xE]; exact xc f hf, by rw [xE]; exact xy⟩

/-- The entry's arguments survive the frame step: the argument registers are not SP, and the
x registers (`ctx` words, the `x_extra` buffer below `stackLo`) lie outside the new frame. -/
theorem argWord_after (archOk : ArchOk arch) {s0 u : MachEv.State W}
    (pre : PreCheck arch abi prog runtime s0 u) {m' : MState} {ent : Bool}
    (lo' : u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat)
    (hi : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat)
    (regs' : ∀ r, r ≠ arch.spReg → m'.regs r = u.m.regs r)
    (mem' : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ (m'.regs arch.spReg).toNat ∨ (u.m.regs arch.spReg).toNat ≤ a.toNat) →
      m'.mem.read64 a = u.m.mem.read64 a)
    {j : Nat} (hj : j < arch.cArgs.length + abi.xMax) :
    argWord arch abi ({ u with m := m', entered := ent } : MachEv.State W) j =
      argWord arch abi s0 j := by
  have ctxW : ∀ f, CtxReal abi f →
      ctxWord abi ({ u with m := m', entered := ent } : MachEv.State W) f = ctxWord abi u f := by
    intro f hf
    obtain ⟨fit, -, outside⟩ := pre.sep.2.2.1 f hf
    show m'.mem.read64 (ctxA abi u f) = u.m.mem.read64 (ctxA abi u f)
    apply mem' _ fit
    rcases outside with h | h
    · exact .inl (by show (ctxA abi u f).toNat + 8 ≤ _; unfold ctxA; omega)
    · exact .inr (by show _ ≤ (ctxA abi u f).toNat; unfold ctxA; omega)
  unfold argWord
  cases h : arch.cArgs[j]? with
  | some r =>
    simp only
    have rArg : r ∈ arch.cArgs := List.mem_of_getElem? h
    rw [show ({ u with m := m', entered := ent } : MachEv.State W).m.regs r = m'.regs r from rfl,
      regs' r (fun e => archOk.args_sp (e ▸ rArg)), pre.args r rArg]
  | none =>
    simp only
    have hge : arch.cArgs.length ≤ j := by
      by_contra hc
      rw [List.getElem?_eq_getElem (by omega)] at h; cases h
    rw [← pre.xwords _ (by omega)]
    unfold xWord
    split
    · rename_i hx
      exact ctxW _ hx
    · rename_i hx
      have xE := ctxW .xExtra trivial
      unfold xExtraWord
      rw [xE]
      obtain ⟨pin, -, -⟩ := pre.xplace
      have lt := u.stackLo.isLt
      have xm := abi.xRegs_le
      have hk : 8 * (j - arch.cArgs.length - abi.xRegs) + 8 ≤ 8 * xExtraCap abi := by
        simp only [xExtraCap]; omega
      have ea : (ctxWord abi u .xExtra + BitVec.ofNat 64 (8 * (j - arch.cArgs.length - abi.xRegs))).toNat =
          (ctxWord abi u .xExtra).toNat + 8 * (j - arch.cArgs.length - abi.xRegs) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * _) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      show m'.mem.read64 _ = u.m.mem.read64 _
      apply mem' _ (by rw [ea]; omega)
      left; rw [ea]; omega

/-- **After the frame step.** The moves to the first row's boundary and `MachRel` there, from
what the frame step leaves: SP lowered by the frame (or not), the other registers, the words
outside the new frame and the heap view kept, and the return address where `MachRel` looks. -/
theorem entry_after {tbl : AbiTable W} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (pre : PreFrame arch abi prog runtime s0 u)
    (hfc : cert.funcs u.func = some fc) {ops moves : List mach.MachOp}
    (hops : prog.funcs[u.func]? = some ops) (movesOk : MovesOk arch abi prog u.func moves)
    (locs : ∀ (j : Nat) id l, fc.entry[j]? = some id → fc.loc fc.base id = some l → j < arch.cArgs.length + abi.xMax ∧
      SrcOk arch abi prog u.func (Src.ofVLoc l) ∧ movesSrc arch moves (Src.ofVLoc l) = argSrc arch abi j)
    (process : Process W) (args : List FullVal) (count : args.length = fc.entry.length)
    (argsRepr : ∀ (j : Nat) id v, fc.entry[j]? = some id → args[j]? = some v →
      ∃ ty, SsaSym.TyIs fc.fn id ty ∧ LaneRepr (heapView arch prog s0) ty (argWord arch abi s0 j) v)
    (typed0 : SsaSym.RegsTyped fc.fn fc.entry (fun n => args[n]?))
    (ahead0 : ∃ pending, runtime.Fetches s0.proc.pid process.world pending none s0.proc.world ∧
      ArgsRepr (heapView arch prog s0) s0.proc.mailbox
        (process.mailbox.messages.map (·.value) ++ pending.map (·.2)))
    {m' : MState} {ent : Bool}
    (spf : (m'.regs arch.spReg).toNat + prog.frameSize u.func = (u.m.regs arch.spReg).toNat)
    (spEq : m'.regs arch.spReg =
      if ent then bodySp prog u.func (u.m.regs arch.spReg) else u.m.regs arch.spReg)
    (regs' : ∀ r, r ≠ arch.spReg → m'.regs r = u.m.regs r)
    (mem' : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ (m'.regs arch.spReg).toNat ∨ (u.m.regs arch.spReg).toNat ≤ a.toNat) →
      m'.mem.read64 a = u.m.mem.read64 a)
    (env' : m'.env = u.m.env) (ent' : ent = true ∨ prog.frameSize u.func = 0)
    (view' : heapView arch prog { u with m := m', entered := ent } = heapView arch prog u)
    (laid : ∀ i (h : i < moves.length), ops[m'.pc + i]? = some moves[i])
    (kb : fc.opAt fc.base = some (m'.pc + moves.length))
    (raKeep : ∀ m2 : MState, (∀ r ∈ pinned arch, m2.regs r = m'.regs r) →
      (∀ a, Untouched arch abi prog { u with m := m', entered := ent } a →
        m2.mem.read64 a = m'.mem.read64 a) →
      ({ u with m := m2, entered := ent } : MachEv.State W).read
        (raLoc arch prog { u with m := m2, entered := ent } (s0.m.regs arch.spReg) 0) =
        prog.entryRet) :
    ∃ sb, Run arch abi prog tbl runtime { u with m := m', entered := ent } [] sb ∧
      MachRel arch abi prog cert runtime (s0.m.regs arch.spReg) sb
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) := by
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have fitsU := pre.fits
  have hiU := pre.hi
  have loU := pre.lo
  have topLt := u.stackTop.isLt
  obtain ⟨sep1, sep2, sep3, sep4, sep5, sep6⟩ := pre.sep
  have env1lo : u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat := by omega
  have hiU' : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat := by omega
  have env1 : MoveEnv arch abi prog ({ u with m := m', entered := ent } : MachEv.State W)
      (ctxWord abi u .heapLimit).toNat := {
    ctx := by
      show m'.regs arch.ctxReg = u.proc.ctxAddr
      rw [regs' _ (Ne.symm archOk.sp_ctx)]; exact pre.ctx,
    lo := by show u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat; omega,
    room := by show (m'.regs arch.spReg).toNat + prog.frameSize u.func ≤ u.stackTop.toNat; omega,
    heap := by show (m'.regs arch.heapReg).toNat ≤ _; rw [regs' _ archOk.heap_sp]; exact sep1,
    stackYoung := sep2,
    ctxw := sep3,
    ent := ent',
    xpin := (moveEnvX_of_pre pre.toPreCheck env1lo hiU' mem').1,
    xctx := (moveEnvX_of_pre pre.toPreCheck env1lo hiU' mem').2.1,
    xyoung := (moveEnvX_of_pre pre.toPreCheck env1lo hiU' mem').2.2 }
  obtain ⟨m2, run2, pc2, env2, keep2, view2, untouched2, words2⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves
      ({ u with m := m', entered := ent } : MachEv.State W) pre.running hops laid movesOk env1
  -- `ctx` words other than the x registers are kept.
  have ctxKept : ∀ f, (∀ i, f ≠ .xReg i) →
      ctxWord abi ({ u with m := m2, entered := ent } : MachEv.State W) f = ctxWord abi u f := by
    intro f notX
    have h2 := untouched2 _ (untouched_ctx abiOk env1 notX)
    obtain ⟨fit, -, outside⟩ := sep3 f (ctxReal_of_notX notX)
    have lo1 : u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat := env1.lo
    have h1 : m'.mem.read64 (ctxA abi u f) = u.m.mem.read64 (ctxA abi u f) := by
      apply mem' _ fit
      rcases outside with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    exact h2.trans h1
  have notXsl : ∀ i, CtxField.stackLimit ≠ .xReg i := fun _ h => by cases h
  have notXhl : ∀ i, CtxField.heapLimit ≠ .xReg i := fun _ h => by cases h
  have slKept := ctxKept _ notXsl
  have hlKept := ctxKept _ notXhl
  have viewB : heapView arch prog ({ u with m := m2, entered := ent } : MachEv.State W) =
      heapView arch prog u := view2.trans view'
  have reprB : ∀ w v, FullRepr (heapView arch prog s0) w v →
      FullRepr (heapView arch prog ({ u with m := m2, entered := ent } : MachEv.State W)) w v := by
    intro w v h; rw [viewB]; exact pre.repr w v h
  have eB : entrySpAt ({ u with m := m2, entered := ent } : MachEv.State W)
      (s0.m.regs arch.spReg) 0 = u.m.regs arch.spReg := by
    simp only [entrySpAt, pre.frames, List.getElem?_nil, Option.map_none, Option.getD_none, pre.sp]
  refine ⟨_, run2, ?_⟩
  refine
    { running := pre.running
      here := ⟨fc, hfc, rfl, by show fc.opAt fc.base = some m2.pc; rw [pc2]; exact kb,
        by show m2.env = _; rw [env2]; show m'.env = _; rw [env']; exact pre.env, ?_, typed0⟩
      sp := by
        show m2.regs arch.spReg = _
        rw [keep2 _ spP, spEq, eB]
      ras := by
        intro d hd
        have d0 : d = 0 := by simpa [pre.frames] using hd
        subst d0
        rw [raKeep m2 keep2 untouched2]
        simp [retAddrAt, pre.frames]
      frames := by
        show FramesRel arch abi prog cert _ _ 0 u.frames []
        rw [pre.frames]; trivial
      entry := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [eB]; exact pre.aligned
        · rw [eB]; exact pre.lo
        · rw [eB]; exact pre.hi
        · rw [eB, slKept]; exact pre.limitHi
        · intro _; rw [eB]; exact pre.fits
      ctx := ⟨by show m2.regs arch.ctxReg = _; rw [keep2 _ ctxP]; exact env1.ctx,
        by rw [slKept]; exact pre.limitLo, pre.bigLo⟩
      entered := ent'
      sep := by
        refine ⟨?_, ?_, ?_, ?_, by rw [hlKept]; exact sep5, fun a ha hlim => ?_⟩
        · show (m2.regs arch.heapReg).toNat ≤ _
          rw [keep2 _ heapP, hlKept, regs' _ archOk.heap_sp]; exact sep1
        · rw [hlKept]; exact sep2
        · intro f hf
          obtain ⟨f1, f2, f3⟩ := sep3 f hf
          exact ⟨f1, by rw [hlKept]; exact f2, f3⟩
        · show _ ≤ (m2.regs arch.heapReg).toNat
          rw [keep2 _ heapP, regs' _ archOk.heap_sp]; exact sep4
        · show u.proc.ctxAddrs a = false
          exact sep6 a ha (by rwa [hlKept] at hlim)
      xplace := by
        have h := pre.xplace
        simp only [XExtraPlaced, ctxKept .xExtra (fun _ h => by cases h), hlKept] at h ⊢
        exact h
      plain := ⟨rfl, rfl⟩
      ahead := by
        obtain ⟨pending0, hf0, mail0⟩ := ahead0
        obtain ⟨pending, hf, htake, hdrop⟩ := pre.arrived
        refine ⟨pending0 ++ pending, ?_, ?_⟩
        · show runtime.Fetches u.proc.pid _ (pending0 ++ pending) none u.proc.world
          rw [pre.pid]; exact Runtime.Fetches.trans hf0 hf
        · show ArgsRepr _ u.proc.mailbox _
          rw [List.map_append, ← List.append_assoc,
            ← List.take_append_drop s0.proc.mailbox.length u.proc.mailbox]
          refine List.rel_append ?_ ?_
          · rw [htake]; exact mail0.imp (fun _ _ h => reprB _ _ h)
          · rw [viewB]; exact hdrop
      noExit := pre.pending }
  -- The values of the first row: the arguments.
  intro id x l read hl
  change args[slot fc.entry id]? = some x at read
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.slot at read
  cases hidx : fc.entry.idxOf? id with
  | none =>
    simp only [hidx] at read
    have := (List.getElem?_eq_some_iff.mp read).1
    omega
  | some j =>
    simp only [hidx] at read
    obtain ⟨inside, atJ, -⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hentry : fc.entry[j]? = some id := List.getElem?_eq_some_iff.mpr ⟨inside, atJ⟩
    obtain ⟨hjb, srcOk, hsrc⟩ := locs j id l hentry hl
    obtain ⟨ty, hty, lane⟩ := argsRepr j id x hentry read
    have word : vlocWord arch ({ u with m := m2, entered := ent } : MachEv.State W) l =
        argWord arch abi s0 j := by
      rw [← srcWord_ofVLoc]
      show srcWord arch m2 _ = _
      rw [words2 _ srcOk (by rw [hsrc]; exact argSrc_ne_none _ _ _), hsrc]
      rw [show srcWord arch m' (argSrc arch abi j) =
          argWord arch abi ({ u with m := m', entered := ent } : MachEv.State W) j from
        srcWord_argSrc abiOk (s := ({ u with m := m', entered := ent } : MachEv.State W))
          (by show m'.regs arch.ctxReg = u.proc.ctxAddr
              rw [regs' _ (Ne.symm archOk.sp_ctx)]; exact pre.ctx) j]
      exact argWord_after archOk pre.toPreCheck env1lo hiU' regs' mem' hjb
    refine ⟨ty, hty, ?_⟩
    rw [word]
    cases ty with
    | Term => exact reprB _ _ lane
    | _ => exact lane

/-- **The entry template from the frame on.** From `PreFrame`, after the frame step (for every
`FrameEnter` post-state) and the moves, `MachRel` holds between the first row's boundary and the
initial source state, with the boot SP as the entry SP. -/
theorem entry_body {tbl : AbiTable W} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (pre : PreFrame arch abi prog runtime s0 u)
    (hfc : cert.funcs u.func = some fc) {ops moves : List mach.MachOp}
    (ok : EntryBodyOk arch abi prog u.func fc ops moves u.m.pc)
    (process : Process W) (args : List FullVal) (count : args.length = fc.entry.length)
    (argsRepr : ∀ (j : Nat) id v, fc.entry[j]? = some id → args[j]? = some v →
      ∃ ty, SsaSym.TyIs fc.fn id ty ∧ LaneRepr (heapView arch prog s0) ty (argWord arch abi s0 j) v)
    (typed0 : SsaSym.RegsTyped fc.fn fc.entry (fun n => args[n]?))
    (ahead0 : ∃ pending, runtime.Fetches s0.proc.pid process.world pending none s0.proc.world ∧
      ArgsRepr (heapView arch prog s0) s0.proc.mailbox
        (process.mailbox.messages.map (·.value) ++ pending.map (·.2)))
    {m' : MState} {ent : Bool} (enter : EnterStep arch prog ops u m' ent) :
    ∃ sb, Run arch abi prog tbl runtime { u with m := m', entered := ent } [] sb ∧
      MachRel arch abi prog cert runtime (s0.m.regs arch.spReg) sb
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) := by
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have spLt := (u.m.regs arch.spReg).isLt
  have topLt := u.stackTop.isLt
  have fitsU := pre.fits
  have hiU := pre.hi
  have loU := pre.lo
  have alU := pre.aligned
  have ra0 := pre.ra
  have spS0 := pre.sp
  rcases enter with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, fr, hfr, hop, post⟩
  · -- No frame.
    rcases ok.frame with ⟨-, hkb, laid⟩ | ⟨hf', -⟩
    swap; · exact absurd hf hf'
    refine entry_after archOk abiOk hv pok pre hfc ok.funcs ok.movesOk ok.locs process args count
      argsRepr typed0 ahead0 (m' := u.m) (ent := u.entered) (by rw [hf]; rfl)
      (by rw [pre.notEntered]; rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl (.inr hf) rfl laid hkb ?_
    intro m2 keep2 untouched2
    have env1 : MoveEnv arch abi prog ({ u with m := u.m, entered := u.entered } : MachEv.State W)
        (ctxWord abi u .heapLimit).toNat :=
      { ctx := pre.ctx, lo := pre.lo,
        room := by show (u.m.regs arch.spReg).toNat + prog.frameSize u.func ≤ u.stackTop.toNat; omega,
        heap := pre.sep.1, stackYoung := pre.sep.2.1, ctxw := pre.sep.2.2.1, ent := .inr hf,
        xpin := pre.xplace.1, xctx := pre.xplace.2.2, xyoung := pre.xplace.2.1 }
    have eB : entrySpAt ({ u with m := m2, entered := u.entered } : MachEv.State W)
        (s0.m.regs arch.spReg) 0 = u.m.regs arch.spReg := by
      simp only [entrySpAt, pre.frames, List.getElem?_nil, Option.map_none, Option.getD_none, spS0]
    rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, hslot, hpush⟩
    · have loc : raLoc arch prog ({ u with m := m2, entered := u.entered } : MachEv.State W)
          (s0.m.regs arch.spReg) 0 = .slot (u.m.regs arch.spReg) := by
        simp only [raLoc, hra, eB]
      rw [loc]
      show m2.mem.read64 _ = _
      rw [untouched2 _ (untouched_of_stack env1
        (by
          show (u.m.regs arch.spReg).toNat + (prog.frameSize u.func - saveBytes arch prog u.func) ≤
            (u.m.regs arch.spReg).toNat
          omega)
        (by show (u.m.regs arch.spReg).toNat + 8 ≤ u.stackTop.toNat; omega))]
      simpa only [raOf, hra] using ra0
    · have loc : raLoc arch prog ({ u with m := m2, entered := u.entered } : MachEv.State W)
          (s0.m.regs arch.spReg) 0 = .reg r := by
        simp only [raLoc, hra, hlr, calleeAt, hf]
        simp
      rw [loc]
      have rP : r ∈ pinned arch := by simp [pinned, hra]
      show m2.regs r = _
      rw [keep2 r rP]
      simpa only [raOf, hra] using ra0
  · -- `FrameEnter FRAME`.
    rcases ok.frame with ⟨hf', -⟩ | ⟨-, -, hkb, laid⟩
    · exact absurd hf' hf
    obtain ⟨psp, pregs, -, plr, pmem, ppc, penv, -⟩ := post
    rw [hfr] at psp pmem plr
    have spNat : (m'.regs arch.spReg).toNat = (u.m.regs arch.spReg).toNat - prog.frameSize u.func := by
      rw [psp, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show prog.frameSize u.func < 2 ^ 64 by omega),
        show 2 ^ 64 - prog.frameSize u.func + (u.m.regs arch.spReg).toNat =
          ((u.m.regs arch.spReg).toNat - prog.frameSize u.func) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have same : ∀ b, ¬ (b - m'.regs arch.spReg).toNat < prog.frameSize u.func →
        m'.mem b = u.m.mem b := by
      intro b hb; exact pmem b (by rw [← psp]; exact hb)
    have mem' : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 →
        (a.toNat + 8 ≤ (m'.regs arch.spReg).toNat ∨ (u.m.regs arch.spReg).toNat ≤ a.toNat) →
        m'.mem.read64 a = u.m.mem.read64 a := by
      intro a fit sep
      apply read64_outside_range same fit (by rw [spNat]; omega)
      rcases sep with h | h
      · exact .inl h
      · exact .inr (by rw [spNat]; omega)
    have bigFits := (fits u.func).resolve_left hf
    refine entry_after archOk abiOk hv pok pre hfc ok.funcs ok.movesOk ok.locs process args count
      argsRepr typed0 ahead0 (m' := m') (ent := true) (by rw [spNat]; omega)
      (by rw [if_pos rfl, psp]; rfl) pregs mem' (by rw [penv]) (.inl rfl)
      (by
        obtain ⟨s1, s2, -⟩ := pre.sep
        exact heapView_stackRange same (pregs _ archOk.heap_sp) (by rw [spNat]; omega)
          (by rw [spNat]; omega) s1 s2)
      (by rw [ppc]; exact laid) (by rw [ppc]; exact hkb) ?_
    intro m2 keep2 untouched2
    have env1 : MoveEnv arch abi prog ({ u with m := m', entered := true } : MachEv.State W)
        (ctxWord abi u .heapLimit).toNat :=
      { ctx := by show m'.regs _ = _; rw [pregs _ (Ne.symm archOk.sp_ctx)]; exact pre.ctx,
        lo := by show u.stackLo.toNat ≤ (m'.regs arch.spReg).toNat; rw [spNat]; omega,
        room := by
          show (m'.regs arch.spReg).toNat + prog.frameSize u.func ≤ u.stackTop.toNat
          rw [spNat]; omega,
        heap := by show (m'.regs _).toNat ≤ _; rw [pregs _ archOk.heap_sp]; exact pre.sep.1,
        stackYoung := pre.sep.2.1, ctxw := pre.sep.2.2.1, ent := .inl rfl,
        xpin := (moveEnvX_of_pre pre.toPreCheck (by rw [spNat]; omega) (by omega) mem').1,
        xctx := (moveEnvX_of_pre pre.toPreCheck (by rw [spNat]; omega) (by omega) mem').2.1,
        xyoung := (moveEnvX_of_pre pre.toPreCheck (by rw [spNat]; omega) (by omega) mem').2.2 }
    have eB : entrySpAt ({ u with m := m2, entered := true } : MachEv.State W)
        (s0.m.regs arch.spReg) 0 = u.m.regs arch.spReg := by
      simp only [entrySpAt, pre.frames, List.getElem?_nil, Option.map_none, Option.getD_none, spS0]
    rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, hslot, hpush⟩
    · have loc : raLoc arch prog ({ u with m := m2, entered := true } : MachEv.State W)
          (s0.m.regs arch.spReg) 0 = .slot (u.m.regs arch.spReg) := by
        simp only [raLoc, hra, eB]
      rw [loc]
      show m2.mem.read64 _ = _
      rw [untouched2 _ (untouched_of_stack env1
        (by
          show (m'.regs arch.spReg).toNat + (prog.frameSize u.func - saveBytes arch prog u.func) ≤
            (u.m.regs arch.spReg).toNat
          rw [spNat]; omega)
        (by show (u.m.regs arch.spReg).toNat + 8 ≤ u.stackTop.toNat; omega)),
        mem' _ (by omega) (.inr (le_refl _))]
      simpa only [raOf, hra] using ra0
    · have lrSave : 8 ≤ saveBytes arch prog u.func := by simp [saveBytes, hlr]
      have save := bigFits.1
      have lt := bigFits.2
      have loc : raLoc arch prog ({ u with m := m2, entered := true } : MachEv.State W)
          (s0.m.regs arch.spReg) 0 =
          .slot (m'.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize u.func - 8)) := by
        simp only [raLoc, hra, hlr, calleeAt, enteredAt, eB]
        split
        · rw [hslot, psp]; rfl
        · rename_i h; exfalso; revert h; simp [hf]
      rw [loc]
      show m2.mem.read64 _ = _
      have aNat : (m'.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize u.func - 8)).toNat =
          (m'.regs arch.spReg).toNat + (prog.frameSize u.func - 8) := by
        rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), spNat]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have saveLe : saveBytes arch prog u.func ≤ prog.frameSize u.func := save
      rw [untouched2 _ (untouched_of_stack env1
        (by
          show (m'.regs arch.spReg).toNat + (prog.frameSize u.func - saveBytes arch prog u.func) ≤
            (m'.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize u.func - 8)).toNat
          rw [aNat]; omega)
        (by
          show (m'.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize u.func - 8)).toNat + 8 ≤
            u.stackTop.toNat
          rw [aNat, spNat]; omega))]
      have plr' := plr r slot hlr
      rw [← psp] at plr'
      rw [← hslot, plr']
      simpa only [raOf, hra] using ra0

end BeamcProofs.Sim.F0
