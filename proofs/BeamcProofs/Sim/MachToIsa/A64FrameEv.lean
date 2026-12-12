/-
`MachEv` bridges for the AArch64 frame words: the production `FrameEnter` / `FrameExit` words
(`A64Frame`), run from a state related (`RegsRel`) to a Mach state, end in a state related to a
Mach state satisfying `MachEv.FrameEnterPost` / `MachEv.FrameExitPost` for `Arch.a64`.
-/
import BeamcProofs.Sim.MachToIsa.A64Frame
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach MachEv

theorem savedCsrs_eq_selCsrs : ∀ (l : List Nat) (mask : Nat), savedCsrs l mask = selCsrs l mask
  | [], _ => rfl
  | r :: rs, mask => by simp only [savedCsrs, selCsrs, savedCsrs_eq_selCsrs rs (mask / 2)]

theorem a64_saved_eq (mask : Nat) : savedCsrs Arch.a64.csrs mask = selCsrs a64CsrList mask :=
  savedCsrs_eq_selCsrs _ _

theorem a64FrameSaves_nodup (mask : Nat) : (a64FrameSaves mask).Nodup := by
  unfold a64FrameSaves
  rw [List.nodup_append]
  refine ⟨(selCsrs_sublist a64CsrList mask).nodup (by decide), by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact selCsrs_ne30 mask a ha

theorem a64FrameSaves_getElem (mask k : Nat) (hk : k < (selCsrs a64CsrList mask).length) :
    (a64FrameSaves mask)[k]'(by simp [a64FrameSaves]; omega) = (selCsrs a64CsrList mask)[k] := by
  simp [a64FrameSaves, List.getElem_append_left hk]

theorem a64FrameSaves_last (mask : Nat) :
    (a64FrameSaves mask)[(selCsrs a64CsrList mask).length]'(by simp [a64FrameSaves]) = 30 := by
  simp [a64FrameSaves]

theorem a64_slot_offset (frame mask k : Nat) (hf : A64FrameOk frame mask)
    (hk : k ≤ (selCsrs a64CsrList mask).length) :
    frame - 8 * ((selCsrs a64CsrList mask).length + 1 - k) = a64SlotBase frame mask + 8 * k := by
  have := hf.room
  simp only [a64SlotBase]
  omega

theorem csr_tracked (mask r : Nat) (h : r ∈ selCsrs a64CsrList mask) : A64Tracked r := by
  have := selCsrs_mem _ _ _ h
  simp [a64CsrList] at this
  left; refine ⟨by omega, by omega, by omega⟩

theorem lr_tracked : A64Tracked 30 := .inl ⟨by decide, by decide, by decide⟩

theorem a64_sp : Arch.a64.spReg = 31 := rfl
theorem a64_off : Arch.a64.csrSaveSlotOffset = fun frame n k => frame - 8 * (n + 1 - k) := rfl
theorem a64_lr : Arch.a64.lr = some (30, fun frame => frame - 8) := rfl

theorem tracked_ne31 {r : Nat} (h : A64Tracked r) : r ≠ 31 := by
  rcases h with h | h
  · have := h.1; omega
  · have := h.1; omega

/-- The state after the `FrameEnter` words (`n` bytes). -/
def a64EnterState (frame mask n : Nat) (s : A64St) : A64St :=
  { s with pc := s.pc + n, sp := s.sp - BitVec.ofNat 64 frame,
           mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame) (a64SlotBase frame mask)
             ((a64FrameSaves mask).map s.x) }

/-- The state after the `FrameExit` words (`n` bytes). -/
def a64ExitState (frame mask n : Nat) (s : A64St) : A64St :=
  { s with pc := s.pc + n,
           x := loadSeq s.x s.mem s.sp (a64SlotBase frame mask) (a64FrameSaves mask),
           sp := s.sp + BitVec.ofNat 64 frame }

/-- The `FrameEnter` words' end state is related to a `MachEv.FrameEnterPost` state. -/
theorem a64_frameEnter_postAt {frame mask : Nat} (n : Nat) (hf : A64FrameOk frame mask)
    (s : A64St) (m : MState) (hr : RegsRel m s) :
    ∃ m', FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame m m' ∧
      RegsRel m' (a64EnterState frame mask n s) := by
  unfold a64EnterState
  have hn7 := selCsrs_len7 mask
  have hsp : m.regs 31 = s.sp := hr.sp.symm
  let sp' := s.sp - BitVec.ofNat 64 frame
  let mem' := storeSeq s.mem sp' (a64SlotBase frame mask) ((a64FrameSaves mask).map s.x)
  let m' : MState := { m with pc := m.pc + 1, regs := Function.update m.regs 31 sp', mem := mem', flags := none, mulOverflow := none, xflags := none }
  have hR : m'.regs = Function.update m.regs 31 sp' := rfl
  have hM : m'.mem = mem' := rfl
  refine ⟨m', ?_, ?_⟩
  · rw [a64_saved_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [a64_sp, hR, Function.update_self, hsp]
    · intro r hr31; rw [a64_sp] at hr31; rw [hR, Function.update_of_ne hr31]
    · intro k hk
      rw [a64_off, a64_sp, hsp, hM]
      dsimp only
      rw [a64_slot_offset frame mask k hf (by omega)]
      have := frameEnter_slot s.mem sp' s.x frame mask hf k (by simp [a64FrameSaves]; omega)
      rw [this, a64FrameSaves_getElem mask k hk]
      exact hr.tracked _ (csr_tracked mask _ (List.getElem_mem _))
    · intro lr slot hlr
      rw [a64_lr, Option.some.injEq, Prod.mk.injEq] at hlr
      obtain ⟨rfl, rfl⟩ := hlr
      rw [a64_sp, hsp, hM]
      have h8 : frame - 8 = a64SlotBase frame mask + 8 * (selCsrs a64CsrList mask).length := by
        have := hf.room; simp only [a64SlotBase]; omega
      dsimp only
      rw [h8]
      have := frameEnter_slot s.mem sp' s.x frame mask hf (selCsrs a64CsrList mask).length
        (by simp [a64FrameSaves])
      rw [this, a64FrameSaves_last]
      exact hr.tracked _ lr_tracked
    · intro a ha
      rw [a64_sp, hsp] at ha
      rw [hM]
      exact (frameEnter_outside s.mem sp' s.x frame mask hf a ha).trans (by rw [hr.mem])
  · refine ⟨fun r htr => ?_, fun a b h => by simp [m'] at h, ?_, rfl, fun ov h => by simp [m'] at h,
      fun src h => by simp [m'] at h, ?_, hr.flagless⟩
    · rw [hR, Function.update_of_ne (tracked_ne31 htr), hr.tracked r htr]
    · rw [hR, Function.update_self]
    · rw [hR, Function.update_of_ne (show (17 : Nat) ≠ 31 by decide), hr.x17]

/-- The `FrameExit` words' end state is related to a `MachEv.FrameExitPost` state. -/
theorem a64_frameExit_postAt {frame mask : Nat} (n : Nat) (hf : A64FrameOk frame mask)
    (s : A64St) (m : MState) (hr : RegsRel m s) :
    ∃ m', FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame m m' ∧
      RegsRel m' (a64ExitState frame mask n s) := by
  unfold a64ExitState
  have hn7 := selCsrs_len7 mask
  have hsp : m.regs 31 = s.sp := hr.sp.symm
  have hmem : m.mem = s.mem := hr.mem.symm
  have hnd := a64FrameSaves_nodup mask
  let L := loadSeq m.regs m.mem (m.regs 31) (a64SlotBase frame mask) (a64FrameSaves mask)
  let m' : MState := { m with pc := m.pc + 1, regs := Function.update L 31 (m.regs 31 + BitVec.ofNat 64 frame), flags := none, mulOverflow := none, xflags := none }
  have hR : m'.regs = Function.update L 31 (m.regs 31 + BitVec.ofNat 64 frame) := rfl
  refine ⟨m', ?_, ?_⟩
  · rw [a64_saved_eq]
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [a64_sp, hR, Function.update_self]
    · intro k hk
      have hne : (selCsrs a64CsrList mask)[k] ≠ 31 :=
        tracked_ne31 (csr_tracked mask _ (List.getElem_mem hk))
      rw [a64_off, a64_sp, hR, Function.update_of_ne hne]
      dsimp only
      rw [a64_slot_offset frame mask k hf (by omega), ← a64FrameSaves_getElem mask k hk]
      exact loadSeq_get _ _ _ _ _ k _ hnd
    · intro lr slot hlr
      rw [a64_lr, Option.some.injEq, Prod.mk.injEq] at hlr
      obtain ⟨rfl, rfl⟩ := hlr
      have h8 : frame - 8 = a64SlotBase frame mask + 8 * (selCsrs a64CsrList mask).length := by
        have := hf.room; simp only [a64SlotBase]; omega
      rw [a64_sp, hR, Function.update_of_ne (show (30 : Nat) ≠ 31 by decide)]
      dsimp only
      rw [h8]
      conv_lhs => rw [← a64FrameSaves_last mask]
      exact loadSeq_get _ _ _ _ _ _ _ hnd
    · intro r hr31 hns hlr
      rw [a64_sp] at hr31
      have h30 := hlr 30 (fun frame => frame - 8) rfl
      rw [hR, Function.update_of_ne hr31]
      apply loadSeq_not_mem
      simp only [a64FrameSaves, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hns, h30⟩
  · have hagree : ∀ r, A64Tracked r ∨ r = 17 →
        loadSeq s.x s.mem s.sp (a64SlotBase frame mask) (a64FrameSaves mask) r = L r := by
      intro r hr'
      simp only [L, hsp, hmem]
      apply loadSeq_congr
      rcases hr' with h | h
      · exact hr.tracked r h
      · subst h; exact hr.x17
    refine ⟨fun r htr => ?_, fun a b h => by simp [m'] at h, ?_, hr.mem,
      fun ov h => by simp [m'] at h, fun src h => by simp [m'] at h, ?_, hr.flagless⟩
    · rw [hR, Function.update_of_ne (tracked_ne31 htr)]
      exact hagree r (.inl htr)
    · rw [hR, Function.update_self, hsp]
    · rw [hR, Function.update_of_ne (show (17 : Nat) ≠ 31 by decide)]
      exact hagree 17 (.inr rfl)


/-- **`FrameEnter` refines `MachEv.FrameEnterPost`** (AArch64). -/
theorem a64_frameEnter_post {code : List Std.U8} {ws : List (BitVec 32)} {frame mask : Nat}
    (hf : A64FrameOk frame mask)
    (hrun : ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length, sp := s.sp - BitVec.ofNat 64 frame,
                 mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame) (a64SlotBase frame mask)
                   ((a64FrameSaves mask).map s.x) })
    (s : A64St) (m : MState) (hc : CodeAt code s.pc ws) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = s.pc + 4 * ws.length ∧
      FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame m m' ∧ RegsRel m' s' := by
  obtain ⟨m', post, rel⟩ := a64_frameEnter_postAt (4 * ws.length) hf s m hr
  exact ⟨_, m', hrun code s hc, rfl, post, rel⟩

/-- **`FrameExit` refines `MachEv.FrameExitPost`** (AArch64). -/
theorem a64_frameExit_post {code : List Std.U8} {ws : List (BitVec 32)} {frame mask : Nat}
    (hf : A64FrameOk frame mask)
    (hrun : ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length,
                 x := loadSeq s.x s.mem s.sp (a64SlotBase frame mask) (a64FrameSaves mask),
                 sp := s.sp + BitVec.ofNat 64 frame })
    (s : A64St) (m : MState) (hc : CodeAt code s.pc ws) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = s.pc + 4 * ws.length ∧
      FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame m m' ∧ RegsRel m' s' := by
  obtain ⟨m', post, rel⟩ := a64_frameExit_postAt (4 * ws.length) hf s m hr
  exact ⟨_, m', hrun code s hc, rfl, post, rel⟩

/-- The production `FrameEnter` words (`a64_emit_frameEnter`) implement the `MachEv`
`frameEnter` edge for the function's `saved_csr_mask`. -/
theorem a64_emit_frameEnter_machEv (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameEnter frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧
      ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = s.pc + 4 * ws.length ∧
          FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs st.saved_csr_mask.val) frame.val m m' ∧
          RegsRel m' s' := by
  obtain ⟨e', ws, he, hb, hl, -, hr⟩ := a64_emit_frameEnter e st ops i pb frame hop hf hbuf
  exact ⟨e', ws, he, hb, hl, fun code s m hc hrel => a64_frameEnter_post hf hr s m hc hrel⟩

/-- The production `FrameExit` words (`a64_emit_frameExit`) implement the `MachEv`
`frameExit` edge for the function's `saved_csr_mask`. -/
theorem a64_emit_frameExit_machEv (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameExit frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧
      ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = s.pc + 4 * ws.length ∧
          FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs st.saved_csr_mask.val) frame.val m m' ∧
          RegsRel m' s' := by
  obtain ⟨e', ws, he, hb, hl, -, hr⟩ := a64_emit_frameExit e st ops i pb frame hop hf hbuf
  exact ⟨e', ws, he, hb, hl, fun code s m hc hrel => a64_frameExit_post hf hr s m hc hrel⟩


end BeamcProofs.Sim
