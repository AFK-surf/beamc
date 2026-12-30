/-
# F0 templates: re-establishing a boundary after local ops

A template that ends at the next boundary (`jump`, `reds_check`, `entry`) runs moves and other
local ops from a boundary of the entry function (F0: no caller frames). `machRel_after` collects
what `MachRel` needs at the new boundary besides the template's own work (the values and their
typing at the new row): the pinned registers, the return address, the `ctx` words
(`stack_limit`, `heap_limit`) and the heap view are kept.
-/
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}


/-- The return address of the entry function is kept by moves (F0: no caller frames). -/
theorem ras_kept {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} (archOk : ArchOk arch)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    {m' : MState} (pinned' : ∀ r ∈ pinned arch, m'.regs r = s.m.regs r)
    (untouched' : ∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) :
    ∀ d, d ≤ ({ s with m := m' } : MachEv.State W).frames.length →
      ({ s with m := m' } : MachEv.State W).read (raLoc arch prog { s with m := m' } bootSp d) =
        retAddrAt prog { s with m := m' } d := by
  intro d hd
  have d0 : d = 0 := by simpa [top] using hd
  subst d0
  have ra0 := rel.ras 0 (Nat.zero_le _)
  have env := machRel_moveEnv rel
  obtain ⟨spf, -⟩ := machRel_spFrame rel
  obtain ⟨_, _, topE, _⟩ := rel.entry
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  show ({ s with m := m' } : MachEv.State W).read (raLoc arch prog s bootSp 0) = retAddrAt prog s 0
  rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, hslot, hpush⟩
  · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by simp [raLoc, hra]
    rw [loc] at ra0 ⊢
    have u : Untouched arch abi prog s (entrySpAt s bootSp 0) :=
      untouched_of_stack env (by omega) (by omega)
    show m'.mem.read64 _ = _
    rw [untouched' _ u]
    exact ra0
  · by_cases big : s.entered = true ∧ prog.frameSize s.func ≠ 0
    · have loc : raLoc arch prog s bootSp 0 = .slot (bodySp prog s.func (entrySpAt s bootSp 0) +
          BitVec.ofNat 64 (slot (prog.frameSize s.func))) := by
        simp [raLoc, hra, hlr, calleeAt, enteredAt, big.1, big.2]
      have spBody : s.m.regs arch.spReg = bodySp prog s.func (entrySpAt s bootSp 0) := by
        rw [rel.sp, if_pos big.1]
      rw [loc] at ra0 ⊢
      rw [← spBody, hslot] at ra0 ⊢
      have bigFits := (fits s.func).resolve_left big.2
      have lrSave : 8 ≤ saveBytes arch prog s.func := by simp [saveBytes, hlr]
      have save := bigFits.1
      have lt := bigFits.2
      have u : Untouched arch abi prog s
          (s.m.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize s.func - 8)) := by
        apply untouched_of_stack env
        · rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          unfold saveBytes at lrSave ⊢
          omega
        · rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          unfold saveBytes at lrSave
          omega
      show m'.mem.read64 _ = _
      rw [untouched' _ u]
      exact ra0
    · have loc : raLoc arch prog s bootSp 0 = .reg r := by
        simp only [raLoc, hra, hlr, calleeAt]
        exact if_neg big
      rw [loc] at ra0 ⊢
      have rP : r ∈ pinned arch := by simp [pinned, hra]
      show m'.regs r = _
      rw [pinned' _ rP]
      exact ra0

/-- Separation survives local ops that keep the pinned registers and the untouched words. -/
theorem sep_after {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} (abiOk : AbiOk abi)
    (rel : MachRel arch abi prog cert runtime bootSp s t)
    {m' : MState} (pinned' : ∀ r ∈ pinned arch, m'.regs r = s.m.regs r)
    (untouched' : ∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) :
    Separated arch abi { s with m := m' } := by
  have env := machRel_moveEnv rel
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have notXhl : ∀ i, CtxField.heapLimit ≠ .xReg i := fun _ h => by cases h
  have hlKept : ctxWord abi { s with m := m' } .heapLimit = ctxWord abi s .heapLimit :=
    untouched' _ (untouched_ctx abiOk env notXhl)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := rel.sep
  refine ⟨?_, ?_, ?_, ?_, by rw [hlKept]; exact s5, fun a ha hlim => ?_⟩
  · show (m'.regs arch.heapReg).toNat ≤ _
    rw [pinned' _ heapP, hlKept]; exact s1
  · rw [hlKept]; exact s2
  · intro f hf
    obtain ⟨f1, f2, f3⟩ := s3 f hf
    exact ⟨f1, by rw [hlKept]; exact f2, f3⟩
  · show _ ≤ (m'.regs arch.heapReg).toNat
    rw [pinned' _ heapP]; exact s4
  · show s.proc.ctxAddrs a = false
    exact s6 a ha (by rwa [hlKept] at hlim)

/-- The `x_extra` placement survives moves that keep the untouched words: the pointer and
`heap_limit` words are `ctx` words apart from what moves write. -/
theorem xplace_kept {arch : Arch} {abi : Abi} {prog : Prog} {u : MachEv.State W} {lim : Nat}
    (abiOk : AbiOk abi) (env : MoveEnv arch abi prog u lim) (xp : XExtraPlaced abi u)
    {m' : MState}
    (untouched' : ∀ a, Untouched arch abi prog u a → m'.mem.read64 a = u.m.mem.read64 a) :
    XExtraPlaced abi { u with m := m' } := by
  have hl : ctxWord abi { u with m := m' } .heapLimit = ctxWord abi u .heapLimit :=
    untouched' _ (untouched_ctx abiOk env (fun _ h => by cases h))
  have hx : ctxWord abi { u with m := m' } .xExtra = ctxWord abi u .xExtra :=
    untouched' _ (untouched_ctx abiOk env (fun _ h => by cases h))
  simp only [XExtraPlaced, hl, hx] at xp ⊢
  exact xp

/-- `xplace_kept` from `MachRel`. -/
theorem xplace_after {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} (abiOk : AbiOk abi)
    (rel : MachRel arch abi prog cert runtime bootSp s t) {m' : MState}
    (untouched' : ∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) :
    XExtraPlaced abi { s with m := m' } :=
  xplace_kept abiOk (machRel_moveEnv rel) rel.xplace untouched'

/-- Separation survives moves that keep the pinned registers and the untouched words (any start
state with a move environment). -/
theorem sep_kept {arch : Arch} {abi : Abi} {prog : Prog} {u : MachEv.State W} {lim : Nat}
    (abiOk : AbiOk abi) (env : MoveEnv arch abi prog u lim) (sep : Separated arch abi u)
    {m' : MState} (pinned' : ∀ r ∈ pinned arch, m'.regs r = u.m.regs r)
    (untouched' : ∀ a, Untouched arch abi prog u a → m'.mem.read64 a = u.m.mem.read64 a) :
    Separated arch abi { u with m := m' } := by
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have notXhl : ∀ i, CtxField.heapLimit ≠ .xReg i := fun _ h => by cases h
  have hlKept : ctxWord abi { u with m := m' } .heapLimit = ctxWord abi u .heapLimit :=
    untouched' _ (untouched_ctx abiOk env notXhl)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sep
  refine ⟨?_, ?_, ?_, ?_, by rw [hlKept]; exact s5, fun a ha hlim => ?_⟩
  · show (m'.regs arch.heapReg).toNat ≤ _
    rw [pinned' _ heapP, hlKept]; exact s1
  · rw [hlKept]; exact s2
  · intro f hf
    obtain ⟨f1, f2, f3⟩ := s3 f hf
    exact ⟨f1, by rw [hlKept]; exact f2, f3⟩
  · show _ ≤ (m'.regs arch.heapReg).toNat
    rw [pinned' _ heapP]; exact s4
  · show u.proc.ctxAddrs a = false
    exact s6 a ha (by rwa [hlKept] at hlim)

/-- Where `MachRel` keeps the entry function's return address, when the function has a frame on
AArch64: a stack word above the frame's slot area. -/
theorem raLoc_slot {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} (archOk : ArchOk arch)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (raFrame : ∀ r, arch.raReg = some r → prog.frameSize s.func ≠ 0) :
    ∃ a, raLoc arch prog s bootSp 0 = .slot a ∧
      (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤
        a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat ∧ a.toNat % 8 = 0 := by
  obtain ⟨spf, -⟩ := machRel_spFrame rel
  obtain ⟨aligned, _, topE, _⟩ := rel.entry
  have elt := (entrySpAt s bootSp 0).isLt
  rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, hslot, hpush⟩
  · refine ⟨entrySpAt s bootSp 0, by simp [raLoc, hra], by omega, by omega, by omega⟩
  · have hf := raFrame r hra
    have hent : s.entered = true := rel.entered.resolve_right hf
    have bigFits := (fits s.func).resolve_left hf
    have lrSave : 8 ≤ saveBytes arch prog s.func := by simp [saveBytes, hlr]
    have saveLe : saveBytes arch prog s.func ≤ prog.frameSize s.func := bigFits.1
    have lt := bigFits.2
    have spBody : s.m.regs arch.spReg = bodySp prog s.func (entrySpAt s bootSp 0) := by
      rw [rel.sp, if_pos hent]
    have topLt := s.stackTop.isLt
    have f8 : (BitVec.ofNat 64 (prog.frameSize s.func - 8)).toNat = prog.frameSize s.func - 8 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have aNat : (s.m.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize s.func - 8)).toNat =
        (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - 8) := by
      rw [toNat_add_small _ _ (by rw [f8]; omega), f8]
    refine ⟨s.m.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize s.func - 8), ?_, ?_, ?_, ?_⟩
    · simp [raLoc, hra, hlr, calleeAt, enteredAt, hent, hf, hslot, spBody]
    all_goals
      rw [aNat]
      omega

/-- **A boundary after local ops.** From a boundary of the entry function, after local ops that
kept the pinned registers, the untouched words, the heap view and the constants, `MachRel` holds
at a new source state of the same frame and process whose row's boundary is the new op, given its
values and their typing. -/
theorem machRel_after {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (fits : prog.FrameFits arch)
    (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (hfc : cert.funcs s.func = some fc)
    {m' : MState} (pinned' : ∀ r ∈ pinned arch, m'.regs r = s.m.regs r)
    (untouched' : ∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a)
    (view' : heapView arch prog { s with m := m' } = heapView arch prog s)
    (env' : m'.env = s.m.env)
    {t' : FullMachine.State W} (mod' : t'.frame.point.modAtom = t.frame.point.modAtom)
    (stack' : t'.stack = t.stack) (handlers' : t'.frame.handlers = t.frame.handlers)
    (caught' : t'.frame.caught = t.frame.caught)
    (world' : t'.process.world = t.process.world)
    (mailbox' : t'.process.mailbox = t.process.mailbox)
    (op' : fc.opAt t'.frame.point.pc = some m'.pc)
    (vals' : ValsRel fc t'.frame.regs (fc.loc t'.frame.point.pc)
      (vlocWord arch { s with m := m' }) (heapView arch prog s))
    (typed' : SsaSym.RegsTyped fc.fn fc.entry t'.frame.regs) :
    MachRel arch abi prog cert runtime bootSp { s with m := m' } t' := by
  obtain ⟨fc0, hfc0, hmod, -, henv, -, -⟩ := rel.here
  have efc : fc0 = fc := Option.some.inj (hfc0.symm.trans hfc)
  subst fc0
  have env := machRel_moveEnv rel
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have notXsl : ∀ i, CtxField.stackLimit ≠ .xReg i := fun _ h => by cases h
  have notXhl : ∀ i, CtxField.heapLimit ≠ .xReg i := fun _ h => by cases h
  have slKept : ctxWord abi { s with m := m' } .stackLimit = ctxWord abi s .stackLimit :=
    untouched' _ (untouched_ctx abiOk env notXsl)
  have hlKept : ctxWord abi { s with m := m' } .heapLimit = ctxWord abi s .heapLimit :=
    untouched' _ (untouched_ctx abiOk env notXhl)
  have frames' : FramesRel arch abi prog cert bootSp { s with m := m' } 0
      ({ s with m := m' } : MachEv.State W).frames t'.stack := by
    have fr := rel.frames
    rw [top] at fr ⊢
    rw [stack']
    cases hst : t.stack with
    | nil => trivial
    | cons c cs => rw [hst] at fr; simp [FramesRel] at fr
  refine
    { running := rel.running
      here := ⟨fc, hfc, by rw [mod']; exact hmod, op', by rw [env']; exact henv,
        by rw [view']; exact vals', typed'⟩
      sp := by
        show m'.regs arch.spReg = _
        rw [pinned' _ spP]; exact rel.sp
      ras := ras_kept archOk fits rel top pinned' untouched'
      frames := frames'
      entry := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := rel.entry
        exact ⟨a1, a2, a3, by rw [slKept]; exact a4, a5⟩
      ctx := by
        obtain ⟨c1, c2, c3⟩ := rel.ctx
        refine ⟨?_, by rw [slKept]; exact c2, c3⟩
        show m'.regs arch.ctxReg = _
        rw [pinned' _ ctxP]; exact c1
      entered := rel.entered
      sep := by
        obtain ⟨s1, s2, s3, s4, s5, s6⟩ := rel.sep
        refine ⟨?_, ?_, ?_, ?_, by rw [hlKept]; exact s5, fun a ha hlim => ?_⟩
        · show (m'.regs arch.heapReg).toNat ≤ _
          rw [pinned' _ heapP, hlKept]; exact s1
        · rw [hlKept]; exact s2
        · intro f hf
          obtain ⟨f1, f2, f3⟩ := s3 f hf
          exact ⟨f1, by rw [hlKept]; exact f2, f3⟩
        · show _ ≤ (m'.regs arch.heapReg).toNat
          rw [pinned' _ heapP]; exact s4
        · show s.proc.ctxAddrs a = false
          exact s6 a ha (by rwa [hlKept] at hlim)
      xplace := xplace_after abiOk rel untouched'
      plain := by rw [handlers', caught']; exact rel.plain
      ahead := by
        obtain ⟨pending, hf, hm⟩ := rel.ahead
        exact ⟨pending, by rw [world']; exact hf, by rw [view', mailbox']; exact hm⟩
      noExit := rel.noExit }

/-- **A boundary after a runtime call.** `MachRel` at a new source state of the same frame, for a
Mach state that differs from the boundary's in its machine and process parts, given each clause's
ingredients. -/
theorem machRel_rebuild {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (hfc : cert.funcs s.func = some fc) {m' : MState} {p' : Proc W}
    (sp' : m'.regs arch.spReg = s.m.regs arch.spReg)
    (ctx' : m'.regs arch.ctxReg = s.m.regs arch.ctxReg) (ctxAddr' : p'.ctxAddr = s.proc.ctxAddr)
    (raSlot : ∀ a, raLoc arch prog s bootSp 0 = .slot a → m'.mem.read64 a = s.m.mem.read64 a)
    (raReg : ∀ r, raLoc arch prog s bootSp 0 = .reg r → m'.regs r = s.m.regs r)
    (limit' : ctxWord abi ({ s with m := m', proc := p' } : MachEv.State W) .stackLimit =
      ctxWord abi s .stackLimit)
    (sep' : Separated arch abi ({ s with m := m', proc := p' } : MachEv.State W))
    (xplace' : XExtraPlaced abi ({ s with m := m', proc := p' } : MachEv.State W))
    (env' : m'.env = s.m.env)
    {t' : FullMachine.State W} (mod' : t'.frame.point.modAtom = t.frame.point.modAtom)
    (stack' : t'.stack = t.stack) (handlers' : t'.frame.handlers = t.frame.handlers)
    (caught' : t'.frame.caught = t.frame.caught)
    (ahead' : ∃ pending, runtime.Fetches p'.pid t'.process.world pending none p'.world ∧
      ArgsRepr (heapView arch prog ({ s with m := m', proc := p' } : MachEv.State W))
        p'.mailbox (t'.process.mailbox.messages.map (·.value) ++ pending.map (·.2)))
    (noExit' : p'.pendingExit = none)
    (op' : fc.opAt t'.frame.point.pc = some m'.pc)
    (vals' : ValsRel fc t'.frame.regs (fc.loc t'.frame.point.pc)
      (vlocWord arch ({ s with m := m', proc := p' } : MachEv.State W))
      (heapView arch prog ({ s with m := m', proc := p' } : MachEv.State W)))
    (typed' : SsaSym.RegsTyped fc.fn fc.entry t'.frame.regs) :
    MachRel arch abi prog cert runtime bootSp ({ s with m := m', proc := p' } : MachEv.State W) t' := by
  obtain ⟨fc0, hfc0, hmod, -, henv, -, -⟩ := rel.here
  have efc : fc0 = fc := Option.some.inj (hfc0.symm.trans hfc)
  subst fc0
  have frames' : FramesRel arch abi prog cert bootSp ({ s with m := m', proc := p' } : MachEv.State W)
      0 s.frames t'.stack := by
    have fr := rel.frames
    rw [top] at fr ⊢
    rw [stack']
    cases hst : t.stack with
    | nil => trivial
    | cons c cs => rw [hst] at fr; simp [FramesRel] at fr
  refine
    { running := rel.running
      here := ⟨fc, hfc, by rw [mod']; exact hmod, op', env'.trans henv, vals', typed'⟩
      sp := by
        show m'.regs arch.spReg = _
        rw [sp']; exact rel.sp
      ras := ?_
      frames := frames'
      entry := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := rel.entry
        exact ⟨a1, a2, a3, by rw [limit']; exact a4, a5⟩
      ctx := by
        obtain ⟨c1, c2, c3⟩ := rel.ctx
        refine ⟨?_, by rw [limit']; exact c2, c3⟩
        show m'.regs arch.ctxReg = p'.ctxAddr
        rw [ctx', ctxAddr']; exact c1
      entered := rel.entered
      sep := sep'
      xplace := xplace'
      plain := by rw [handlers', caught']; exact rel.plain
      ahead := ahead'
      noExit := noExit' }
  intro d hd
  have d0 : d = 0 := by simpa [top] using hd
  subst d0
  have ra0 := rel.ras 0 (Nat.zero_le _)
  show ({ s with m := m', proc := p' } : MachEv.State W).read (raLoc arch prog s bootSp 0) =
    retAddrAt prog s 0
  rw [← ra0]
  cases hloc : raLoc arch prog s bootSp 0 with
  | slot a => exact raSlot a hloc
  | reg r => exact raReg r hloc

end BeamcProofs.Sim.F0
