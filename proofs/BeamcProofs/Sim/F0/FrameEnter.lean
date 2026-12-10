/-
# F0: `FrameEnter` has a post-state

`MachEv.FrameEnterPost` constrains a nonzero `FrameEnter`: SP lowered by the frame, each saved CSR
(and on AArch64 the link register) in its slot, memory outside the frame unchanged. Its slots are
distinct words inside the frame on `Arch.x86` and `Arch.a64` when the frame holds them
(`Prog.FrameFits`), so writing the registers into their slots in turn is a post-state
(`frameEnterTotal_x86`, `frameEnterTotal_a64`). Row 22 (`FrameEnterTotal`, `Sim/F0/Hop.lean`)
needs it: a state at `FrameEnter` steps.
-/
import BeamcProofs.Sim.F0.Moves

namespace BeamcProofs.Sim.F0

open MachEv

/-- Write the words `ws` (offset from `base`, value) in turn. -/
def writeAll (base : BitVec 64) : Memory → List (Nat × BitVec 64) → Memory
  | mem, [] => mem
  | mem, (o, v) :: rest => writeAll base (mem.write64 (base + BitVec.ofNat 64 o) v) rest

theorem ofNat_toNat_small {o : Nat} (h : o < 2 ^ 64) : (BitVec.ofNat 64 o).toNat = o := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A word is kept by writes elsewhere, and rewritten with its own value. -/
theorem writeAll_read_keep (base : BitVec 64) (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ 2 ^ 62) :
    ∀ (ws : List (Nat × BitVec 64)) (mem : Memory),
      mem.read64 (base + BitVec.ofNat 64 o) = v →
      (∀ x ∈ ws, (x.1 = o ∧ x.2 = v) ∨ ((x.1 + 8 ≤ o ∨ o + 8 ≤ x.1) ∧ x.1 + 8 ≤ 2 ^ 62)) →
      (writeAll base mem ws).read64 (base + BitVec.ofNat 64 o) = v
  | [], _, h, _ => h
  | (o', v') :: rest, mem, h, hws => by
    apply writeAll_read_keep base o v ho rest
    · rcases hws (o', v') (List.mem_cons_self ..) with ⟨e1, e2⟩ | ⟨apart, small⟩
      · simp only at e1 e2
        subst e1 e2
        exact Memory.read64_write64_same _ _ _
      · simp only at apart small
        rw [read64_write64_apart _ _ _ _ (apart_offsets base _ _
          (by rw [ofNat_toNat_small (by omega)]; omega) (by rw [ofNat_toNat_small (by omega)]; omega)
          (by rw [ofNat_toNat_small (by omega), ofNat_toNat_small (by omega)]; omega))]
        exact h
    · exact fun x hx => hws x (List.mem_cons_of_mem _ hx)

/-- **Reading a written word.** -/
theorem writeAll_read (base : BitVec 64) (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ 2 ^ 62) :
    ∀ (ws : List (Nat × BitVec 64)) (mem : Memory), (o, v) ∈ ws →
      (∀ x ∈ ws, (x.1 = o ∧ x.2 = v) ∨ ((x.1 + 8 ≤ o ∨ o + 8 ≤ x.1) ∧ x.1 + 8 ≤ 2 ^ 62)) →
      (writeAll base mem ws).read64 (base + BitVec.ofNat 64 o) = v
  | [], _, hin, _ => absurd hin List.not_mem_nil
  | (o', v') :: rest, mem, hin, hws => by
    rcases hws (o', v') (List.mem_cons_self ..) with ⟨e1, e2⟩ | ⟨apart, small⟩
    · simp only at e1 e2
      subst e1 e2
      exact writeAll_read_keep base o' v' ho rest _ (Memory.read64_write64_same _ _ _)
        (fun x hx => hws x (List.mem_cons_of_mem _ hx))
    · have hin' : (o, v) ∈ rest := by
        rcases List.mem_cons.mp hin with e | h
        · simp only [Prod.mk.injEq] at e
          omega
        · exact h
      exact writeAll_read base o v ho rest _ hin' (fun x hx => hws x (List.mem_cons_of_mem _ hx))

/-- **Bytes outside the frame are kept.** -/
theorem writeAll_outside (base : BitVec 64) (frame : Nat) (hf : frame < 2 ^ 31) :
    ∀ (ws : List (Nat × BitVec 64)) (mem : Memory), (∀ x ∈ ws, x.1 + 8 ≤ frame) →
      ∀ a, ¬ (a - base).toNat < frame → writeAll base mem ws a = mem a
  | [], _, _, _, _ => rfl
  | (o, v) :: rest, mem, hws, a, ha => by
    have ho : o + 8 ≤ frame := hws (o, v) (List.mem_cons_self ..)
    rw [writeAll, writeAll_outside base frame hf rest _
      (fun x hx => hws x (List.mem_cons_of_mem _ hx)) a ha]
    apply mem_write_byte_outside
    intro i hi e
    apply ha
    have : a - base = BitVec.ofNat 64 o + BitVec.ofNat 64 i := by rw [e]; abel
    rw [this, BitVec.toNat_add, ofNat_toNat_small (by omega), ofNat_toNat_small (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The post-state that writes the words `ws` below SP lowered by `frame`. -/
def enterState (arch : Arch) (frame : Nat) (ws : List (Nat × BitVec 64)) (m : MState) : MState :=
  let sp' := m.regs arch.spReg - BitVec.ofNat 64 frame
  { m with regs := Function.update m.regs arch.spReg sp', mem := writeAll sp' m.mem ws,
           pc := m.pc + 1, flags := none, mulOverflow := none, xflags := none }

/-- **`enterState` is a `FrameEnter` post-state** when its words are the save slots, distinct and
inside the frame. -/
theorem enterState_post {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState}
    (hf : frame < 2 ^ 31) (ws : List (Nat × BitVec 64))
    (inFrame : ∀ x ∈ ws, x.1 + 8 ≤ frame)
    (apart : ∀ x ∈ ws, ∀ y ∈ ws, x.1 = y.1 ∧ x.2 = y.2 ∨ x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1)
    (csrs : ∀ k (h : k < saved.length),
      (arch.csrSaveSlotOffset frame saved.length k, m.regs saved[k]) ∈ ws)
    (lrIn : ∀ lr slot, arch.lr = some (lr, slot) → (slot frame, m.regs lr) ∈ ws) :
    FrameEnterPost arch saved frame m (enterState arch frame ws m) := by
  have read : ∀ o v, (o, v) ∈ ws → (enterState arch frame ws m).mem.read64
      (m.regs arch.spReg - BitVec.ofNat 64 frame + BitVec.ofNat 64 o) = v := by
    intro o v hin
    have ho := inFrame _ hin
    apply writeAll_read _ o v (by omega) ws m.mem hin
    intro x hx
    rcases apart x hx (o, v) hin with e | e | e
    · exact .inl e
    · exact .inr ⟨.inl e, by have := inFrame x hx; omega⟩
    · exact .inr ⟨.inr e, by have := inFrame x hx; omega⟩
  refine ⟨by simp [enterState], fun r hr => by simp [enterState, Function.update_of_ne hr],
    fun k hk => read _ _ (csrs k hk), fun lr slot hlr => read _ _ (lrIn lr slot hlr),
    fun a ha => writeAll_outside _ frame hf ws m.mem inFrame a ha, rfl, rfl, rfl, rfl, rfl⟩

/-- The save words of a frame: the saved CSRs in their slots, then the link register. -/
def saveWords (arch : Arch) (saved : List Nat) (frame : Nat) (m : MState) :
    List (Nat × BitVec 64) :=
  (List.range saved.length).map (fun k =>
      (arch.csrSaveSlotOffset frame saved.length k, m.regs (saved.getD k 0))) ++
    (match arch.lr with
     | some (lr, slot) => [(slot frame, m.regs lr)]
     | none => [])

theorem saveWords_csr {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState} (k : Nat)
    (hk : k < saved.length) :
    (arch.csrSaveSlotOffset frame saved.length k, m.regs saved[k]) ∈
      saveWords arch saved frame m := by
  unfold saveWords
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- **x86-64**: a nonzero frame that holds its saved CSRs has a `FrameEnter` post-state. -/
theorem frameEnter_x86 {saved : List Nat} {frame : Nat} (m : MState)
    (fits : 8 * saved.length ≤ frame) (hf : frame < 2 ^ 31) :
    ∃ m', FrameEnterPost Arch.x86 saved frame m m' := by
  refine ⟨_, enterState_post hf (saveWords Arch.x86 saved frame m) ?_ ?_
    (fun k hk => saveWords_csr k hk) (fun lr slot h => by cases h)⟩
  · intro x hx
    simp only [saveWords, Arch.x86, List.append_nil, List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only
    omega
  · intro x hx y hy
    simp only [saveWords, Arch.x86, List.append_nil, List.mem_map, List.mem_range] at hx hy
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', hk', rfl⟩ := hy
    simp only
    rcases Nat.lt_trichotomy k k' with h | rfl | h
    · exact .inr (.inl (by omega))
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inr (by omega))

/-- **AArch64**: a nonzero frame that holds its saved CSRs and the link register has a
`FrameEnter` post-state. -/
theorem frameEnter_a64 {saved : List Nat} {frame : Nat} (m : MState)
    (fits : 8 * (saved.length + 1) ≤ frame) (hf : frame < 2 ^ 31) :
    ∃ m', FrameEnterPost Arch.a64 saved frame m m' := by
  refine ⟨_, enterState_post hf (saveWords Arch.a64 saved frame m) ?_ ?_
    (fun k hk => saveWords_csr k hk) (fun lr slot h => ?_)⟩
  · intro x hx
    simp only [saveWords, Arch.a64, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hx
    rcases hx with ⟨k, hk, rfl⟩ | rfl
    · simp only; omega
    · simp only; omega
  · intro x hx y hy
    simp only [saveWords, Arch.a64, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hx hy
    rcases hx with ⟨k, hk, rfl⟩ | rfl <;> rcases hy with ⟨k', hk', rfl⟩ | rfl
    · simp only
      rcases Nat.lt_trichotomy k k' with h | rfl | h
      · exact .inr (.inl (by omega))
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (by omega))
    · simp only; exact .inr (.inl (by omega))
    · simp only; exact .inr (.inr (by omega))
    · exact .inl ⟨rfl, rfl⟩
  · simp only [Arch.a64, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [saveWords, Arch.a64]

end BeamcProofs.Sim.F0
