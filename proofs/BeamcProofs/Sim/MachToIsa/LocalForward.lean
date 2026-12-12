/-
**One local step from a local layout** (B2): `x86_local_step_of_localLayout` /
`a64_local_step_of_localLayout`.

A local `MachStep` of the running function (a `LocalStraight` op, a label, a local jump or a
conditional branch), from a state matched to the native state, is a native run to a state matched
to the step's result. The run is `RunWithin` the op's code: every step of it starts at a pc in
`[addr i, localEnd addr i)` and is the only step from its state, where
`localEnd addr i = max (addr (i + 1)) (addr i + 1)` (the op's bytes end at `addr (i + 1)` for a
straight op; a branch is one instruction at `addr i`; a label runs nothing).

This is the per-step form of `sim_x86_of_layout` / `sim_a64_of_layout` for functions that also
contain call, return, frame and runtime ops: those are not `MachStep`s, so a local layout says
nothing about them, and their `MachEv` edges take their own byte premises.
-/
import BeamcProofs.Sim.MachToIsa.LocalLayout
import BeamcProofs.Sim.MachToIsa.X86Det
import BeamcProofs.Sim.MachToIsa.A64Det
import BeamcProofs.Sim.MachToIsa.X86DecodeBoundary

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The end of op `i`'s code for `RunWithin`: its bytes end at `addr (i + 1)`; a branch, whose
next address a layout does not fix, is one instruction at `addr i`. -/
def localEnd (addr : Nat → Nat) (i : Nat) : Nat := max (addr (i + 1)) (addr i + 1)

theorem RunWithin.single {L : LTS} {pcOf : L.St → Nat} {lo hi : Nat} {s s1 : L.St}
    (hlo : lo ≤ pcOf s) (hhi : pcOf s < hi) (hstep : L.step s none s1)
    (hdet : ∀ e u, L.step s e u → u = s1) : RunWithin L pcOf lo hi s s1 :=
  .step hlo hhi hstep hdet (.refl s1)

/-! ## AArch64 -/

/-- A step at a fetched, decoded instruction that is not the arbitrary-NaN case is the only one. -/
theorem a64_step_only {code : List Std.U8} {s s1 : A64St} {w : BitVec 32} {i : A64.Inst}
    (hf : fetch32 code s.pc = some w) (hd : decodeA64 w = some i) (hn : ¬ A64NanSelf s i)
    (hstep : (a64LTS code).step s none s1) : ∀ e u, (a64LTS code).step s e u → u = s1 := by
  intro e u hu
  refine a64_step_det hu hstep ?_
  rintro ⟨w', i', hf', hd', hns⟩
  rw [hf] at hf'
  cases hf'
  rw [hd] at hd'
  cases hd'
  exact hn hns

private theorem a64_run_straight_in {code p ws op before after m s}
    (h : A64StraightEffectIn op before after ws) (hc : CodeAt code p ws) (hp : s.pc = p)
    (hr : A64RegsAt before m s) (hen : EffPre op m) :
    ∃ s', RunWithin (a64LTS code) A64St.pc p (p + 4 * ws.length) s s' ∧
      s'.pc = p + 4 * ws.length ∧ A64RegsAt after ((effOp op m).adv) s' := by
  cases h with
  | ordinary h => exact h code p s m hc hp hr hen
  | defer => exact ⟨s, RunWithin.refl _, by simpa using hp, m.adv, hr, rfl⟩
  | fused h =>
    obtain ⟨pre, hpre, rfl⟩ := hr
    exact h code p s pre hc hp hpre hen

private theorem a64_local_straight {ops code addr pending own} (h : A64LocalLayout ops code addr pending own)
    {op m s} (ho : own m.pc) (hi : ops[m.pc]? = some op) (hop : LocalStraight op)
    (hs : A64FusedMatch addr pending m s) (hen : EffPre op m) :
    ∃ s', RunWithin (a64LTS code) A64St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      A64FusedMatch addr pending ((effOp op m).adv) s' := by
  obtain ⟨ws, hcode, hlen, hblock, _⟩ := h.straight _ _ ho hi hop
  obtain ⟨s', hrun, hpc, hr⟩ := a64_run_straight_in hblock hcode hs.1 hs.2 hen
  have hp : ((effOp op m).adv).pc = m.pc + 1 := by simp [MState.adv]
  refine ⟨s', hrun.mono (Nat.le_refl _) ?_, hp.symm ▸ hpc.trans hlen.symm, hp.symm ▸ hr⟩
  unfold localEnd
  omega

/-- **A local step on AArch64.** From a local layout and a matched state, a local `MachStep`
runs, inside the op's code and one deterministic step at a time, to a state matched to the
step's result. -/
theorem a64_local_step_of_localLayout {ops code addr pending own}
    (h : A64LocalLayout ops code addr pending own) {m m' : MState} {s : A64St}
    (ho : own m.pc) (hs : A64FusedMatch addr pending m s) (step : MachStep ops m m') :
    ∃ s', RunWithin (a64LTS code) A64St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      A64FusedMatch addr pending m' s' := by
  have loc : ∀ op, ops[m.pc]? = some op → Straight op → LocalStraight op := fun op hop hs =>
    localStraight_of_step hop hs step
  cases step with
  | label hl =>
    obtain ⟨hb, ha, haddr⟩ := h.label _ _ hl
    have hr := (a64_fused_match_boundary hb).mp hs
    exact ⟨s, RunWithin.refl _, (a64_fused_match_boundary ha).mpr ⟨hr.1.trans haddr.symm, hr.2⟩⟩
  | movRR hl _ _ | movFF hl _ _ | movFG hl _ _ | movGF hl _ _
  | movRI hl _ | aluRR hl _ _ | aluRI hl _ | shift hl _ | load hl _ _ | store hl _ _ | loadF hl _ _
  | storeF hl _ _ | lea hl _ _
  | cmpRR hl _ _ | cmpRI hl _ | mulOvf hl _ _ | bswap hl _ | rorRI hl _ | leaSym hl _ | primDesc hl _ =>
    exact a64_local_straight h ho hl (loc _ hl trivial) hs trivial
  | divRem hl hdef => exact a64_local_straight h ho hl (loc _ hl trivial) hs hdef
  | loadIdx hl _ _ _ hsz => exact a64_local_straight h ho hl (loc _ hl trivial) hs hsz
  | floatNeg hl _ _ hdef => exact a64_local_straight h ho hl (loc _ hl trivial) hs hdef
  | floatCmp hl _ _ => exact a64_local_straight h ho hl (loc _ hl trivial) hs trivial
  | floatBin hl _ _ _ hen => exact a64_local_straight h ho hl (loc _ hl trivial) hs hen
  | floatSqrt hl _ _ hen => exact a64_local_straight h ho hl (loc _ hl trivial) hs hen
  | intToFloat hl _ _ => exact a64_local_straight h ho hl (loc _ hl trivial) hs trivial
  | floatToInt hl _ _ hvalid => exact a64_local_straight h ho hl (loc _ hl trivial) hs hvalid
  | setCC hl _ hc =>
    obtain ⟨s', run, rel⟩ := a64_local_straight h ho hl (loc _ hl trivial) hs (by simp [EffPre, hc])
    simp only [effOp, hc] at rel
    exact ⟨s', run, rel⟩
  | jmp hj ht =>
    obtain ⟨hb, w, d, hf, hd, htgt⟩ := h.jmp _ _ ho hj
    have hr := (a64_fused_match_boundary hb).mp hs
    have hpc := hr.1
    have hstep := a64_step (s' := { s with pc := _ }) (hpc.symm ▸ hf) hd
      (ExecA64.branch (hpc.symm ▸ htgt _ ht))
    refine ⟨_, RunWithin.single (by rw [hpc]) (by rw [hpc]; unfold localEnd; omega) hstep
      (a64_step_only (hpc.symm ▸ hf) hd (by rintro ⟨_, _, heq, _⟩; cases heq) hstep),
      (a64_fused_match_boundary (h.label _ _ ht).1).mpr ⟨rfl, hr.2⟩⟩
  | jccTaken hj hc ht =>
    obtain ⟨hb, _, hjcc⟩ := h.jcc _ _ _ ho hj
    have hr := (a64_fused_match_boundary hb).mp hs
    have hpc := hr.1
    have hc' := a64_condition hr.2 hc
    have hlt : addr m.pc < localEnd addr m.pc := by unfold localEnd; omega
    cases hjcc with
    | short hf hd _ htgt =>
      have hstep := a64_step (s' := { s with pc := _ }) (hpc.symm ▸ hf) hd
        (ExecA64.bcondTaken hc' (hpc.symm ▸ htgt _ ht))
      refine ⟨_, RunWithin.single (by rw [hpc]) (by rw [hpc]; exact hlt) hstep
        (a64_step_only (hpc.symm ▸ hf) hd (by rintro ⟨_, _, heq, _⟩; cases heq) hstep),
        (a64_fused_match_boundary (h.label _ _ ht).1).mpr ⟨rfl, hr.2⟩⟩
    | relaxed hf hd hf' hd' hnext htgt =>
      have h1 := a64_step (hpc.symm ▸ hf) hd
        (ExecA64.bcondNot (by rw [a64_condition_flip, hc']; rfl))
      have hpc' : s.adv.pc = addr m.pc + 4 := by simp [A64St.adv, hpc]
      have h2 := a64_step (s := s.adv) (s' := { s.adv with pc := _ }) (hpc'.symm ▸ hf') hd'
        (ExecA64.branch (hpc'.symm ▸ htgt _ ht))
      have hend : addr m.pc + 4 < localEnd addr m.pc := by unfold localEnd; omega
      refine ⟨_, .step (by rw [hpc]) (by rw [hpc]; exact hlt) h1
        (a64_step_only (hpc.symm ▸ hf) hd (by rintro ⟨_, _, heq, _⟩; cases heq) h1)
        (RunWithin.single (by rw [hpc']; omega) (by rw [hpc']; exact hend) h2
          (a64_step_only (hpc'.symm ▸ hf') hd' (by rintro ⟨_, _, heq, _⟩; cases heq) h2)),
        (a64_fused_match_boundary (h.label _ _ ht).1).mpr ⟨rfl, hr.2⟩⟩
  | jccNot hj hc =>
    obtain ⟨hb, ha, hjcc⟩ := h.jcc _ _ _ ho hj
    have hr := (a64_fused_match_boundary hb).mp hs
    have hpc := hr.1
    have hc' := a64_condition hr.2 hc
    have hlt : addr m.pc < localEnd addr m.pc := by unfold localEnd; omega
    cases hjcc with
    | short hf hd hnext _ =>
      have hstep := a64_step (hpc.symm ▸ hf) hd (ExecA64.bcondNot hc')
      refine ⟨s.adv, RunWithin.single (by rw [hpc]) (by rw [hpc]; exact hlt) hstep
        (a64_step_only (hpc.symm ▸ hf) hd (by rintro ⟨_, _, heq, _⟩; cases heq) hstep),
        (a64_fused_match_boundary ha).mpr
          ⟨by change s.pc + 4 = addr (m.pc + 1); rw [hpc, hnext], hr.2⟩⟩
    | relaxed hf hd _ _ hnext _ =>
      have hb8 : brTarget s.pc (2 : BitVec 19).toInt = some (addr (m.pc + 1)) := by
        unfold brTarget
        rw [show (2 : BitVec 19).toInt = 2 from by decide, hpc, hnext, if_pos (by omega)]
        congr 1
        omega
      have hstep := a64_step (s' := { s with pc := _ }) (hpc.symm ▸ hf) hd
        (ExecA64.bcondTaken (by rw [a64_condition_flip, hc']; rfl) hb8)
      refine ⟨_, RunWithin.single (by rw [hpc]) (by rw [hpc]; exact hlt) hstep
        (a64_step_only (hpc.symm ▸ hf) hd (by rintro ⟨_, _, heq, _⟩; cases heq) hstep),
        (a64_fused_match_boundary ha).mpr ⟨rfl, hr.2⟩⟩

/-! ## x86-64 -/

theorem x86_step_only {code : List Std.U8} {s s1 : X86St} {bs : List Std.U8} {i : X86.Inst}
    (hf : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i) (hn : ¬ X86NanSelf s i)
    (hstep : (x86LTS code).step s none s1) : ∀ e u, (x86LTS code).step s e u → u = s1 := by
  intro e u hu
  refine x86_step_det hu hstep ?_
  rintro ⟨bs', i', hf', hd', hns⟩
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary hf hd hf' hd'
  exact hn hns

/-- A local branch (prefix `0`) is never the arbitrary-NaN `SUBSD` (prefix `F2`). -/
private theorem x86_branch_not_nanSelf {s : X86St} {cc : Option mach.Cond} {bs : List (BitVec 8)}
    {disp : BitVec 32} (hd : X86BranchDecode cc bs disp) :
    ∃ i, decodeX86 bs = some i ∧ ¬ X86NanSelf s i := by
  cases hd with
  | rel32 hd =>
    refine ⟨_, hd, ?_⟩
    rintro ⟨_, _, heq, _⟩
    have := (X86.Inst.mk.inj heq).1
    exact absurd this (by decide)
  | rel8 hd =>
    refine ⟨_, hd, ?_⟩
    rintro ⟨_, _, heq, _⟩
    have := (X86.Inst.mk.inj heq).1
    exact absurd this (by decide)

private theorem x86_cc_bound (c : mach.Cond) : (condX86 c).toNat < 16 := by cases c <;> decide

private theorem x86_local_straight {ops code addr own} (h : X86LocalLayout ops code addr own)
    {op m s} (ho : own m.pc) (hi : ops[m.pc]? = some op) (hop : LocalStraight op)
    (hs : X86Match addr m s) (hen : EffPre op m) :
    ∃ s', RunWithin (x86LTS code) X86St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      X86Match addr ((effOp op m).adv) s' := by
  have hpc : s.pc = addr m.pc := hs.1
  obtain ⟨bs, hcode, hlen, hblock, _⟩ := h.straight _ _ ho hi hop
  obtain ⟨s', hrun, hpc', hr⟩ := hblock code s m (hpc.symm ▸ hcode) hs.2 hen
  have hp : ((effOp op m).adv).pc = m.pc + 1 := by simp [MState.adv]
  refine ⟨s', ?_, ?_, hr⟩
  · rw [← hpc]
    refine hrun.mono (Nat.le_refl _) ?_
    unfold localEnd
    omega
  · rw [hp, hpc', hpc, hlen]

/-- **A local step on x86-64**, as `a64_local_step_of_localLayout`. -/
theorem x86_local_step_of_localLayout {ops code addr own} (h : X86LocalLayout ops code addr own)
    {m m' : MState} {s : X86St} (ho : own m.pc) (hs : X86Match addr m s) (step : MachStep ops m m') :
    ∃ s', RunWithin (x86LTS code) X86St.pc (addr m.pc) (localEnd addr m.pc) s s' ∧
      X86Match addr m' s' := by
  have loc : ∀ op, ops[m.pc]? = some op → Straight op → LocalStraight op := fun op hop hs =>
    localStraight_of_step hop hs step
  have hpc : s.pc = addr m.pc := hs.1
  cases step with
  | label hl =>
    exact ⟨s, RunWithin.refl _, hpc.trans (h.label _ _ hl).symm, hs.2⟩
  | movRR hl _ _ | movFF hl _ _ | movFG hl _ _ | movGF hl _ _
  | movRI hl _ | aluRR hl _ _ | aluRI hl _ | shift hl _ | load hl _ _ | store hl _ _ | loadF hl _ _
  | storeF hl _ _ | lea hl _ _
  | cmpRR hl _ _ | cmpRI hl _ | mulOvf hl _ _ | bswap hl _ | rorRI hl _ | leaSym hl _ | primDesc hl _ =>
    exact x86_local_straight h ho hl (loc _ hl trivial) hs trivial
  | divRem hl hdef => exact x86_local_straight h ho hl (loc _ hl trivial) hs hdef
  | loadIdx hl _ _ _ hsz => exact x86_local_straight h ho hl (loc _ hl trivial) hs hsz
  | floatNeg hl _ _ hdef => exact x86_local_straight h ho hl (loc _ hl trivial) hs hdef
  | floatCmp hl _ _ => exact x86_local_straight h ho hl (loc _ hl trivial) hs trivial
  | floatBin hl _ _ _ hen => exact x86_local_straight h ho hl (loc _ hl trivial) hs hen
  | floatSqrt hl _ _ hen => exact x86_local_straight h ho hl (loc _ hl trivial) hs hen
  | intToFloat hl _ _ => exact x86_local_straight h ho hl (loc _ hl trivial) hs trivial
  | floatToInt hl _ _ hvalid => exact x86_local_straight h ho hl (loc _ hl trivial) hs hvalid
  | setCC hl _ hc =>
    obtain ⟨s', run, rel⟩ := x86_local_straight h ho hl (loc _ hl trivial) hs (by simp [EffPre, hc])
    simp only [effOp, hc] at rel
    exact ⟨s', run, rel⟩
  | @jmp _ k hj ht =>
    obtain ⟨bs, disp, hf, hd, hb⟩ := h.jmp _ _ ho hj
    have hf' : X86BytesAt code s.pc bs := hpc.symm ▸ hf
    have hstep : (x86LTS code).step s none { s with pc := addr k } := by
      cases hd with
      | rel32 hd => exact x86_step hf' hd (ExecX86.jmp (hpc.symm ▸ hb _ ht))
      | rel8 hd => exact x86_step hf' hd (ExecX86.jmp8 (hpc.symm ▸ hb _ ht))
    obtain ⟨i, hdi, hni⟩ := x86_branch_not_nanSelf (s := s) hd
    refine ⟨_, RunWithin.single (by rw [hpc]) (by rw [hpc]; unfold localEnd; omega) hstep
      (x86_step_only hf' hdi hni hstep), rfl, hs.2⟩
  | @jccTaken _ _ k hj hc ht =>
    obtain ⟨bs, disp, hf, hd, _, hb⟩ := h.jcc _ _ _ ho hj
    have hf' : X86BytesAt code s.pc bs := hpc.symm ▸ hf
    have hc' := x86_condition hs.2 hc
    have hstep : (x86LTS code).step s none { s with pc := addr k } := by
      cases hd with
      | rel32 hd => exact x86_step hf' hd (ExecX86.jccTaken (x86_cc_bound _) hc' (hpc.symm ▸ hb _ ht))
      | rel8 hd => exact x86_step hf' hd (ExecX86.jcc8Taken (x86_cc_bound _) hc' (hpc.symm ▸ hb _ ht))
    obtain ⟨i, hdi, hni⟩ := x86_branch_not_nanSelf (s := s) hd
    refine ⟨_, RunWithin.single (by rw [hpc]) (by rw [hpc]; unfold localEnd; omega) hstep
      (x86_step_only hf' hdi hni hstep), rfl, hs.2⟩
  | jccNot hj hc =>
    obtain ⟨bs, disp, hf, hd, hnext, _⟩ := h.jcc _ _ _ ho hj
    have hf' : X86BytesAt code s.pc bs := hpc.symm ▸ hf
    have hc' := x86_condition hs.2 hc
    have hstep : (x86LTS code).step s none (s.adv bs.length) := by
      cases hd with
      | rel32 hd => exact x86_step hf' hd (ExecX86.jccNot (x86_cc_bound _) hc')
      | rel8 hd => exact x86_step hf' hd (ExecX86.jcc8Not (x86_cc_bound _) hc')
    obtain ⟨i, hdi, hni⟩ := x86_branch_not_nanSelf (s := s) hd
    refine ⟨s.adv bs.length, RunWithin.single (by rw [hpc]) (by rw [hpc]; unfold localEnd; omega)
      hstep (x86_step_only hf' hdi hni hstep), ?_, hs.2⟩
    change s.pc + bs.length = addr (m.pc + 1)
    rw [hpc, hnext]

end BeamcProofs.Sim
