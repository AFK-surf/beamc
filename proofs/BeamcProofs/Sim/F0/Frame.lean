/-
# F0 templates: leaving a top-level frame

The common tail of the templates that leave the entry function (`return`, `raise`,
`cold_propagate`, `tail_mfa`): after a run of moves, `FrameExit FRAME` when the frame is nonzero.
`exit_frame` runs it and shows that SP is back at the entry SP and the return address is the
boot trampoline's (`MachRel.ras`), with the heap top, the return register and every other
register outside the CSRs / link register kept.
-/
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}


theorem savedCsrs_sublist : ∀ (rs : List Nat) (mask : Nat), (savedCsrs rs mask).Sublist rs
  | [], _ => by simp [savedCsrs]
  | r :: rs, mask => by
    unfold savedCsrs
    split
    · simpa using (savedCsrs_sublist rs (mask / 2)).cons_cons r
    · simpa using (savedCsrs_sublist rs (mask / 2)).cons r

/-! ## `FrameExit` -/

/-- The registers after `FrameExit frame`: SP up by `frame`, the saved CSRs and the link register
reloaded from their slots. -/
def exitRegs (arch : Arch) (saved : List Nat) (frame : Nat) (m : MState) (r : Nat) : BitVec 64 :=
  if r = arch.spReg then m.regs arch.spReg + BitVec.ofNat 64 frame
  else match saved.idxOf? r with
    | some k => m.mem.read64
        (m.regs arch.spReg + BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k))
    | none =>
      match arch.lr with
      | some (lr, slot) =>
        if r = lr then m.mem.read64 (m.regs arch.spReg + BitVec.ofNat 64 (slot frame))
        else m.regs r
      | none => m.regs r

/-- The machine state after `FrameExit frame`. -/
def exitState (arch : Arch) (saved : List Nat) (frame : Nat) (m : MState) : MState :=
  { m with regs := exitRegs arch saved frame m, pc := m.pc + 1, flags := none,
           mulOverflow := none, xflags := none }

theorem exitRegs_other {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState} {r : Nat}
    (sp : r ≠ arch.spReg) (notSaved : r ∉ saved)
    (notLr : ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) :
    exitRegs arch saved frame m r = m.regs r := by
  unfold exitRegs
  rw [if_neg sp, List.idxOf?_eq_none_iff.mpr notSaved]
  cases hlr : arch.lr with
  | none => rfl
  | some p =>
    obtain ⟨lr, slot⟩ := p
    simp only
    rw [if_neg (notLr lr slot hlr)]

/-- `exitState` is a `FrameExit` post-state. -/
theorem exitState_post {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState}
    (nodup : saved.Nodup) (spNotSaved : arch.spReg ∉ saved)
    (lrOk : ∀ lr slot, arch.lr = some (lr, slot) → lr ∉ saved ∧ lr ≠ arch.spReg) :
    FrameExitPost arch saved frame m (exitState arch saved frame m) := by
  unfold FrameExitPost
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [exitState, exitRegs]
  · intro k hk
    have ne : saved[k] ≠ arch.spReg := fun e => spNotSaved (e ▸ List.getElem_mem hk)
    have idx : saved.idxOf? saved[k] = some k := by
      refine List.idxOf?_eq_some_iff.mpr ⟨hk, rfl, fun j hj e => ?_⟩
      have := (List.Nodup.getElem_inj_iff nodup).mp e
      omega
    simp only [exitState, exitRegs, if_neg ne, idx]
  · intro lr slot hlr
    obtain ⟨notSaved, ne⟩ := lrOk lr slot hlr
    simp only [exitState, exitRegs, if_neg ne, List.idxOf?_eq_none_iff.mpr notSaved, hlr, if_true]
  · intro r sp notSaved notLr
    exact exitRegs_other sp notSaved notLr


theorem opAt_of {prog : Prog} {g pc : Nat} {ops : List mach.MachOp} {op : mach.MachOp}
    (hops : prog.funcs[g]? = some ops) (h : ops[pc]? = some op) : prog.opAt g pc = some op := by
  simp [Prog.opAt, hops, h]

/-- The ops that leave a frame: `FrameExit FRAME` iff the frame is nonzero, ending at op `k`. -/
def ExitOps (prog : Prog) (g : Nat) (ops : List mach.MachOp) (pc k : Nat) : Prop :=
  (prog.frameSize g = 0 ∧ k = pc) ∨
  (prog.frameSize g ≠ 0 ∧ ∃ fr : Std.U32, fr.val = prog.frameSize g ∧
    ops[pc]? = some (.FrameExit fr) ∧ k = pc + 1)

/-- **Leaving the entry function's frame.** From a boundary of the entry function, after moves
(and possibly runtime calls, which change the process part to `p`) that kept SP, the return
address and the stack words above the frame's slot area, the frame exit runs to op `k` with SP
at the entry SP and the boot return address in place. -/
theorem exit_frame {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
    {tbl : AbiTable W} {runtime : Runtime W} {s : MachEv.State W} {t : FullMachine.State W}
    (archOk : ArchOk arch) (fits : prog.FrameFits arch)
    (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (p : Proc W) {m1 : MState} (sp1 : m1.regs arch.spReg = s.m.regs arch.spReg)
    (ra1 : ∀ r, arch.raReg = some r → prog.frameSize s.func = 0 → m1.regs r = s.m.regs r)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (untouched1 : ∀ a, Untouched arch abi prog s a → (s.m.regs arch.spReg).toNat ≤ a.toNat →
      a.toNat + 8 ≤ s.stackTop.toNat → a.toNat % 8 = 0 → m1.mem.read64 a = s.m.mem.read64 a)
    {ops : List mach.MachOp} (hops : prog.funcs[s.func]? = some ops) {k : Nat}
    (exitOps : ExitOps prog s.func ops m1.pc k) :
    ∃ m2, Run arch abi prog tbl runtime { s with m := m1, proc := p } []
        { s with m := m2, proc := p } ∧
      m2.pc = k ∧ raOf arch m2 = prog.entryRet ∧ m2.mem = m1.mem ∧ m2.env = m1.env ∧
      m2.regs arch.spReg = entrySpAt s bootSp 0 ∧
      ∀ r, r ≠ arch.spReg → r ∉ arch.csrs → (∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) →
        m2.regs r = m1.regs r := by
  have env := machRel_moveEnv rel
  obtain ⟨spf, lof⟩ := machRel_spFrame rel
  obtain ⟨aligned, _, top', _⟩ := rel.entry
  have elt := (entrySpAt s bootSp 0).isLt
  have ra0 : s.read (raLoc arch prog s bootSp 0) = prog.entryRet := by
    rw [rel.ras 0 (Nat.zero_le _)]
    simp [retAddrAt, top]
  have sub := savedCsrs_sublist arch.csrs (prog.savedCsrMask s.func)
  have savedSub : ∀ r, r ∈ prog.saved arch s.func → r ∈ arch.csrs := fun r h => sub.subset h
  rcases exitOps with ⟨hf0, rfl⟩ | ⟨hf, fr, hfr, hexit, rfl⟩
  · -- No frame: nothing runs.
    have spE : s.m.regs arch.spReg = entrySpAt s bootSp 0 :=
      BitVec.eq_of_toNat_eq (by rw [hf0] at spf; omega)
    refine ⟨m1, Run.refl _, rfl, ?_, rfl, rfl, by rw [sp1, spE],
      fun _ _ _ _ => rfl⟩
    rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, -, -⟩
    · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by
        simp [raLoc, hra]
      rw [loc] at ra0
      have u : Untouched arch abi prog s (entrySpAt s bootSp 0) :=
        untouched_of_stack env (by omega) (by omega)
      simp only [raOf, hra, sp1, spE, untouched1 _ u (by omega) (by omega) (by omega)]
      exact ra0
    · have loc : raLoc arch prog s bootSp 0 = .reg r := by
        simp [raLoc, hra, hlr, calleeAt, hf0]
      rw [loc] at ra0
      simp only [raOf, hra, ra1 r hra hf0]
      exact ra0
  · -- A frame: `FrameExit FRAME`.
    have hent : s.entered = true := rel.entered.resolve_right hf
    have spBody : s.m.regs arch.spReg = bodySp prog s.func (entrySpAt s bootSp 0) := by
      rw [rel.sp, if_pos hent]
    have bigFits := (fits s.func).resolve_left hf
    let saved := prog.saved arch s.func
    have nodup : saved.Nodup := archOk.csr_nodup.sublist sub
    have spNot : arch.spReg ∉ saved := fun h => archOk.sp_csr (savedSub _ h)
    have lrOk : ∀ lr slot, arch.lr = some (lr, slot) → lr ∉ saved ∧ lr ≠ arch.spReg := by
      intro lr slot hlr
      rcases archOk.ra with ⟨-, hnone, -⟩ | ⟨r, slot', -, hlr', notCsr, ne, -, -, -, -, -⟩
      · rw [hnone] at hlr; cases hlr
      · rw [hlr'] at hlr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlr)
        exact ⟨fun h => notCsr (savedSub _ h), ne⟩
    let m2 := exitState arch saved fr.val m1
    have post : FrameExitPost arch saved fr.val m1 m2 := exitState_post nodup spNot lrOk
    have frNe : fr.val ≠ 0 := by rw [hfr]; exact hf
    have eExit : MachEvStep arch abi prog tbl runtime { s with m := m1, proc := p } []
        { s with m := m2, proc := p } :=
      .frameExit rel.running (opAt_of hops (by show ops[m1.pc]? = _; exact hexit)) frNe post
    have spM2 : m2.regs arch.spReg = entrySpAt s bootSp 0 := by
      rw [post.1, sp1, hfr]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have dExit : Det arch abi prog tbl runtime { s with m := m1, proc := p } []
        { s with m := m2, proc := p } :=
      step_frameExit (s := { s with m := m1, proc := p }) rel.running
        (opAt_of hops (by show ops[m1.pc]? = _; exact hexit)) frNe post
    refine ⟨m2, Run.single eExit dExit, rfl, ?_, rfl, rfl, spM2,
      fun r sp notCsr notLr => exitRegs_other sp (fun h => notCsr (savedSub _ h)) notLr⟩
    rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, hslot, hpush⟩
    · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by
        simp [raLoc, hra]
      rw [loc] at ra0
      have u : Untouched arch abi prog s (entrySpAt s bootSp 0) :=
        untouched_of_stack env (by omega) (by omega)
      simp only [raOf, hra]
      rw [spM2, show m2.mem = m1.mem from rfl, untouched1 _ u (by omega) (by omega) (by omega)]
      exact ra0
    · have loc : raLoc arch prog s bootSp 0 = .slot (bodySp prog s.func (entrySpAt s bootSp 0) +
          BitVec.ofNat 64 (slot (prog.frameSize s.func))) := by
        simp [raLoc, hra, hlr, calleeAt, enteredAt, hent, hf]
      rw [loc, ← spBody] at ra0
      have lrSave : 8 ≤ saveBytes arch prog s.func := by
        simp [saveBytes, hlr]
      have save := bigFits.1
      have lt := bigFits.2
      rw [hslot] at ra0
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
      have r2 := post.2.2.1 r slot hlr
      simp only [raOf, hra]
      have uNat : (s.m.regs arch.spReg + BitVec.ofNat 64 (prog.frameSize s.func - 8)).toNat =
          (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - 8) := by
        rw [toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [r2, sp1, hfr, hslot, untouched1 _ u (by omega) (by unfold saveBytes at lrSave; omega)
        (by rcases parity with h | h <;> omega)]
      exact ra0

end BeamcProofs.Sim.F0
