import BeamcProofs.Sim.MachToIsa.X86FrameMachEv
import BeamcProofs.Sim.MachToIsa.X86RunWithin

/-!
# `FrameEnter` / `FrameExit` on x86-64, forced (`RunWithin`)

The In versions of `X86Frame.lean`'s runs (`x86_pushes_run`, `x86_pops_run`,
`x86_frameEnter_run`, `x86_frameExit_run`) and of `X86FrameMachEv.lean`'s `MachEv` bridges: the
same proofs with `x86_run_one` / `Star.trans` replaced by `x86_within_one` / `RunWithin.append`
(lead ruling 12-12 09:09). Every instruction (`push`, `pop`, `add`/`sub rsp, imm`) has no `F2`
prefix, so it is outside the NaN case. The `Star` lemmas stay (Front B's; `ENCODE` uses them).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach MachEv

/-- An instruction without the `F2` prefix is outside the NaN case. -/
theorem nanSelf_pfx {s : X86St} {i : Inst} (h : i.pfx ≠ 0xF2) : ¬ X86NanSelf s i := by
  rintro ⟨d, r, rfl, -⟩; exact h rfl

/-- `run_cons`, forced. -/
theorem within_cons {code : List Std.U8} {s t u : X86St} {bs rest : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc (bs ++ rest)) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t) (ht : t.pc = s.pc + bs.length) (nonan : ¬ X86NanSelf s i)
    (pos : 0 < bs.length)
    (hrest : X86BytesAt code t.pc rest →
      RunWithin (x86LTS code) X86St.pc t.pc (t.pc + rest.length) t u) :
    RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (bs ++ rest).length) s u := by
  have h1 := x86_within_one (bytesAt_left hb) hd hx nonan pos
  have h2 := hrest (by rw [ht]; exact bytesAt_right hb)
  rw [ht] at h2
  rw [List.length_append, ← Nat.add_assoc]
  exact RunWithin.append h1 h2 (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- `x86_rspImm_run`, forced. -/
theorem x86_rspImm_within (code : List Std.U8) (op : mach.AluOp) (c : Std.U8)
    (hop : op = .Sub ∧ c = 236#u8 ∨ op = .Add ∧ c = 196#u8) (n : Nat) (hn : n < 2 ^ 31)
    (s : X86St) (hb : X86BytesAt code s.pc (rspImmBytes c n)) :
    RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (rspImmBytes c n).length) s
      ((s.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length) := by
  obtain ⟨i, hd, hx, hp⟩ := rspImm_exec op c hop n hn s
  exact x86_within_one hb hd hx (nanSelf_pfx (by rw [hp]; decide))
    (by unfold rspImmBytes; split <;> simp)

theorem x86_pushes_within (code : List Std.U8) (rs : List Nat) (hrs : ∀ r ∈ rs, StackReg r) :
    ∀ s : X86St, X86BytesAt code s.pc (rs.flatMap pushBytes) →
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (rs.flatMap pushBytes).length) s t ∧ t.pc = s.pc + (rs.flatMap pushBytes).length ∧
      t.r = Function.update s.r 4 (s.r 4 - BitVec.ofNat 64 (8 * rs.length)) ∧
      t.mem = pushMem s.mem (s.r 4) (rs.map s.r) ∧ t.flags = s.flags := by
  induction rs with
  | nil =>
    intro s _
    refine ⟨s, RunWithin.refl (L := x86LTS code) (pcOf := X86St.pc) (lo := s.pc) (hi := _) s, by simp, ?_, rfl, rfl⟩
    funext k; by_cases hk : k = 4 <;> simp [Function.update, hk]
  | cons r rs ih =>
    intro s hb
    have hr := hrs r (by simp)
    have hrs' : ∀ x ∈ rs, StackReg x := fun x hx => hrs x (by simp [hx])
    let s1 := (s.push (s.r (BitVec.ofNat 4 r).toNat)).adv (pushBytes r).length
    have hb' : X86BytesAt code s.pc (pushBytes r ++ rs.flatMap pushBytes) := by simpa using hb
    have hs1r : s1.r = Function.update s.r 4 (s.r 4 - 8) := by
      simp [s1, X86St.adv, X86St.push, X86St.write]
    obtain ⟨t, ht, hpc, hreg, hmem, hfl⟩ := ih hrs' s1 (bytesAt_right hb')
    refine ⟨t, within_cons hb' (decode_pushBytes r hr) ExecX86.push rfl (nanSelf_pfx (by simp)) (by unfold pushBytes; split <;> simp) (fun _ => ht), ?_, ?_, ?_, ?_⟩
    · rw [hpc]; simp [s1, X86St.adv, X86St.push, X86St.write]; omega
    · rw [hreg, hs1r]
      funext k
      by_cases hk : k = 4
      · subst hk
        simp only [Function.update_self, List.length_cons]
        exact ofNat_mul8_succ _ _
      · simp [Function.update, hk]
    · rw [hmem]
      have hmap : rs.map s1.r = rs.map s.r := by
        apply List.map_congr_left
        intro x hx
        rw [hs1r, Function.update_of_ne (stackReg_ne4 x (hrs' x hx))]
      rw [hmap]
      simp [s1, X86St.adv, X86St.push, X86St.write, pushMem, ofNat4_toNat r (stackReg_lt r hr)]
    · rw [hfl]; simp [s1, X86St.adv, X86St.push, X86St.write]

theorem x86_pops_within (code : List Std.U8) (rs : List Nat) (hrs : ∀ r ∈ rs, StackReg r) :
    ∀ s : X86St, X86BytesAt code s.pc (rs.flatMap popBytes) →
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (rs.flatMap popBytes).length) s t ∧ t.pc = s.pc + (rs.flatMap popBytes).length ∧
      t.r = Function.update (popRegs s.r s.mem (s.r 4) rs) 4
        (s.r 4 + BitVec.ofNat 64 (8 * rs.length)) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  induction rs with
  | nil =>
    intro s _
    refine ⟨s, RunWithin.refl (L := x86LTS code) (pcOf := X86St.pc) (lo := s.pc) (hi := _) s, by simp, ?_, rfl, rfl⟩
    funext k; by_cases hk : k = 4 <;> simp [Function.update, hk, popRegs]
  | cons r rs ih =>
    intro s hb
    have hr := hrs r (by simp)
    have hrs' : ∀ x ∈ rs, StackReg x := fun x hx => hrs x (by simp [hx])
    have h4 : (4 : Nat) ∉ rs := fun h => stackReg_ne4 4 (hrs' 4 h) rfl
    let s1 := (s.pop (BitVec.ofNat 4 r)).adv (popBytes r).length
    have hb' : X86BytesAt code s.pc (popBytes r ++ rs.flatMap popBytes) := by simpa using hb
    have hrn := ofNat4_toNat r (stackReg_lt r hr)
    have hs1r : s1.r = Function.update (Function.update s.r r (s.mem.read64 (s.r 4))) 4 (s.r 4 + 8) := by
      simp only [s1, X86St.adv, X86St.pop, X86St.write, hrn, toNat_four4]
      rw [Function.update_comm (stackReg_ne4 r hr)]
    have hs1m : s1.mem = s.mem := by simp [s1, X86St.adv, X86St.pop, X86St.write]
    have hs14 : s1.r 4 = s.r 4 + 8 := by rw [hs1r]; simp
    obtain ⟨t, ht, hpc, hreg, hmem, hfl⟩ := ih hrs' s1 (bytesAt_right hb')
    refine ⟨t, within_cons hb' (decode_popBytes r hr) ExecX86.pop rfl (nanSelf_pfx (by simp)) (by unfold popBytes; split <;> simp) (fun _ => ht), ?_, ?_, ?_, ?_⟩
    · rw [hpc]; simp [s1, X86St.adv, X86St.pop, X86St.write]; omega
    · rw [hreg, hs14, hs1m, hs1r, popRegs_update_comm _ _ _ _ _ _ h4]
      simp only [popRegs, Function.update_idem, List.length_cons, ofNat_mul8_succ_add]
    · rw [hmem, hs1m]
    · rw [hfl]; simp [s1, X86St.adv, X86St.pop, X86St.write]

theorem x86_frameEnter_within (code : List Std.U8) (s : X86St) (frame m : Nat) (hf0 : frame ≠ 0)
    (hf : frame < 2 ^ 31) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameEnterBytes frame m)) :
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (frameEnterBytes frame m).length) s t ∧ t.pc = s.pc + (frameEnterBytes frame m).length ∧
      t.r = Function.update s.r 4 (s.r 4 - BitVec.ofNat 64 frame) ∧
      t.mem = pushMem s.mem (s.r 4) ((x86CsrSaved m).reverse.map s.r) ∧
      t.flags = (if frameRem frame m = 0 then s.flags else
        x86AluFlags .Sub (s.r 4 - BitVec.ofNat 64 (8 * (x86CsrSaved m).length))
          (BitVec.ofNat 64 (frameRem frame m))) := by
  simp only [frameEnterBytes, hf0, ite_false] at hb ⊢
  have hst : ∀ r ∈ (x86CsrSaved m).reverse, StackReg r := fun r hr =>
    csrSaved_stack m r (List.mem_reverse.mp hr)
  obtain ⟨t1, h1, pc1, r1, mem1, fl1⟩ := x86_pushes_within code _ hst s (bytesAt_left hb)
  have hb2 := bytesAt_right hb
  rw [← pc1] at hb2
  rw [List.length_reverse] at r1
  by_cases hr0 : frameRem frame m = 0
  · simp only [hr0, ite_true, List.append_nil] at hb2 ⊢
    have : 8 * (x86CsrSaved m).length = frame := by unfold frameRem at hr0; omega
    refine ⟨t1, h1, by rw [pc1], by rw [r1, this], mem1, fl1⟩
  · simp only [hr0, ite_false] at hb2 ⊢
    have h2 := x86_rspImm_within code .Sub 236#u8 (.inl ⟨rfl, rfl⟩) _
      (by unfold frameRem; omega) t1 hb2
    rw [pc1] at h2
    refine ⟨_, (RunWithin.append h1 h2 (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mono
      (Nat.le_refl _) (by rw [List.length_append]; omega), ?_, ?_, ?_, ?_⟩
    · simp [X86St.adv, X86St.alu, X86St.write, pc1]; omega
    · simp only [X86St.adv, X86St.alu, X86St.write, toNat_four4, r1, Function.update_idem,
        Function.update_self, aluVal]
      congr 1
      rw [sub_sub, ← BitVec.ofNat_add]
      congr 2
      unfold frameRem; omega
    · simp [X86St.adv, X86St.alu, X86St.write, mem1]
    · simp [X86St.adv, X86St.alu, X86St.write, toNat_four4, r1]

theorem x86_frameExit_within (code : List Std.U8) (s : X86St) (frame m : Nat) (hf0 : frame ≠ 0)
    (hf : frame < 2 ^ 31) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameExitBytes frame m)) :
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (frameExitBytes frame m).length) s t ∧ t.pc = s.pc + (frameExitBytes frame m).length ∧
      t.r = Function.update
        (popRegs s.r s.mem (s.r 4 + BitVec.ofNat 64 (frameRem frame m)) (x86CsrSaved m)) 4
        (s.r 4 + BitVec.ofNat 64 frame) ∧
      t.mem = s.mem ∧
      t.flags = (if frameRem frame m = 0 then s.flags else
        x86AluFlags .Add (s.r 4) (BitVec.ofNat 64 (frameRem frame m))) := by
  simp only [frameExitBytes, hf0, ite_false] at hb ⊢
  have hfr : frameRem frame m + 8 * (x86CsrSaved m).length = frame := by unfold frameRem; omega
  by_cases hr0 : frameRem frame m = 0
  · simp only [hr0, ite_true, List.nil_append] at hb ⊢
    obtain ⟨t, h, pc, r, mem, fl⟩ := x86_pops_within code _ (csrSaved_stack m) s hb
    refine ⟨t, h, pc, ?_, mem, fl⟩
    rw [r, show frame = 8 * (x86CsrSaved m).length by unfold frameRem at hr0; omega]
    have : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
    rw [this, add_zero]
  · simp only [hr0, ite_false] at hb ⊢
    have h1 := x86_rspImm_within code .Add 196#u8 (.inr ⟨rfl, rfl⟩) _ (by unfold frameRem; omega) s
      (bytesAt_left hb)
    set t1 := (s.alu .Add 4 (BitVec.ofNat 64 (frameRem frame m))).adv
      (rspImmBytes 196#u8 (frameRem frame m)).length with ht1
    have hb2 : X86BytesAt code t1.pc ((x86CsrSaved m).flatMap popBytes) := by
      have := bytesAt_right hb; simpa [ht1, X86St.adv, X86St.alu, X86St.write] using this
    obtain ⟨t, h, pc, r, mem, fl⟩ := x86_pops_within code _ (csrSaved_stack m) t1 hb2
    have r1 : t1.r = Function.update s.r 4 (s.r 4 + BitVec.ofNat 64 (frameRem frame m)) := by
      simp [ht1, X86St.adv, X86St.alu, X86St.write, toNat_four4, aluVal]
    have hpc1 : t1.pc = s.pc + (rspImmBytes 196#u8 (frameRem frame m)).length := by
      simp [ht1, X86St.adv, X86St.alu, X86St.write]
    rw [hpc1] at h
    refine ⟨t, (RunWithin.append h1 h (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mono
      (Nat.le_refl _) (by rw [List.length_append]; omega), ?_, ?_, ?_, ?_⟩
    · rw [pc]; simp [ht1, X86St.adv, X86St.alu, X86St.write]; omega
    · have hsp1 : t1.r 4 = s.r 4 + BitVec.ofNat 64 (frameRem frame m) := by rw [r1]; simp
      have hm1 : t1.mem = s.mem := by simp [ht1, X86St.adv, X86St.alu, X86St.write]
      rw [r, hsp1, hm1, r1, popRegs_update_comm _ _ _ _ _ _ (csrSaved_ne4 m), Function.update_idem,
        add_assoc, ← BitVec.ofNat_add, hfr]
    · rw [mem]; simp [ht1, X86St.adv, X86St.alu, X86St.write]
    · rw [fl]; simp [ht1, X86St.adv, X86St.alu, X86St.write, toNat_four4]

theorem x86_frameEnter_machEvIn (code : List Std.U8) (s : X86St) (m : MState) (frame mask : Nat)
    (hf0 : frame ≠ 0) (hf : frame < 2 ^ 31)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameEnterBytes frame mask)) (hr : RegsRelX86 m s) :
    ∃ s' m', RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (frameEnterBytes frame mask).length) s s' ∧ s'.pc = s.pc + (frameEnterBytes frame mask).length ∧
      FrameEnterPost Arch.x86 (savedCsrs Arch.x86.csrs mask) frame m m' ∧ RegsRelX86 m' s' := by
  rw [savedCsrs_x86] at hN ⊢
  obtain ⟨t, ht, pc, r, mem, -⟩ := x86_frameEnter_within code s frame mask hf0 hf hN hb
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  let m' : MState :=
    { m with
      pc := m.pc + 1
      regs := Function.update m.regs 4 (m.regs 4 - BitVec.ofNat 64 frame)
      mem := t.mem
      flags := none
      mulOverflow := none
      xflags := none }
  refine ⟨t, m', ht, pc, ?_, ?_⟩
  · refine ⟨by simp [m', Arch.x86], fun q hq => ?_, fun k hk => ?_, fun lr slot h => ?_,
      fun a ha => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp [m', Function.update_of_ne (show q ≠ 4 from hq)]
    · have hlen := x86_csrSaved_length mask
      have hsl := x86_frameEnter_slot s t frame mask hN r mem k hk
      have hlt : (x86CsrSaved mask)[k] < 16 :=
        stackReg_lt _ (csrSaved_stack mask _ (List.getElem_mem hk))
      simp only [Arch.x86, m']
      rw [← hr.regs _ hlt, ← hsl, r, Function.update_self, h4]
    · simp [Arch.x86] at h
    · simp only [Arch.x86, m'] at ha ⊢
      rw [mem, x86_frameEnter_outside s frame mask hf hN a (by rw [h4]; exact ha), hr.mem]
  · refine ⟨fun q hq => ?_, fun a b hab => ?_, rfl, fun ov hov => ?_, fun src hs => ?_⟩
    · rw [r]
      by_cases h : q = 4
      · subst h; simp [m', h4]
      · simp [m', Function.update_of_ne h, hr.tracked q hq]
    · simp [m'] at hab
    · simp [m'] at hov
    · simp [m'] at hs

theorem x86_frameExit_machEvIn (code : List Std.U8) (s : X86St) (m : MState) (frame mask : Nat)
    (hf0 : frame ≠ 0) (hf : frame < 2 ^ 31)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameExitBytes frame mask)) (hr : RegsRelX86 m s) :
    ∃ s' m', RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (frameExitBytes frame mask).length) s s' ∧ s'.pc = s.pc + (frameExitBytes frame mask).length ∧
      FrameExitPost Arch.x86 (savedCsrs Arch.x86.csrs mask) frame m m' ∧ RegsRelX86 m' s' := by
  rw [savedCsrs_x86] at hN ⊢
  obtain ⟨t, ht, pc, r, mem, -⟩ := x86_frameExit_within code s frame mask hf0 hf hN hb
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  let m' : MState :=
    { m with
      pc := m.pc + 1
      regs := Function.update
        (popRegs m.regs m.mem (m.regs 4 + BitVec.ofNat 64 (frameRem frame mask)) (x86CsrSaved mask))
        4 (m.regs 4 + BitVec.ofNat 64 frame)
      flags := none
      mulOverflow := none
      xflags := none }
  have tracked : ∀ q, X86Tracked q → t.r q = m'.regs q := by
    intro q hq
    rw [r]
    by_cases h : q = 4
    · subst h; simp [m', h4]
    · simp only [m', Function.update_of_ne h]
      rw [h4, hr.mem]
      exact popRegs_congr _ _ _ _ _ X86Tracked (fun x hx => hr.tracked x hx) q hq
  refine ⟨t, m', ht, pc, ?_, ?_⟩
  · refine ⟨by simp [m', Arch.x86], fun k hk => ?_, fun lr slot h => ?_, fun q hq4 hq _ => ?_,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hlt : (x86CsrSaved mask)[k] < 16 :=
        stackReg_lt _ (csrSaved_stack mask _ (List.getElem_mem hk))
      simp only [Arch.x86]
      rw [← tracked _ (.inl hlt), x86_frameExit_slot s t frame mask hN r k hk, h4, hr.mem]
    · simp [Arch.x86] at h
    · simp only [Arch.x86] at hq4
      simp [m', Function.update_of_ne hq4, popRegs_not_mem _ _ _ _ _ hq]
  · refine ⟨tracked, fun a b hab => ?_, by rw [mem, hr.mem], fun ov hov => ?_, fun src hs => ?_⟩
    · simp [m'] at hab
    · simp [m'] at hov
    · simp [m'] at hs


end BeamcProofs.Sim
