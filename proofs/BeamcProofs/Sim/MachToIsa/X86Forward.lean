/- Forward simulation from the byte layout of the x86-64 integer fragment. -/
import BeamcProofs.Sim.MachToIsa.X86Cond

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

def x86BranchOpcode : Option mach.Cond → List (BitVec 8)
  | none => [0xE9]
  | some cc => [0x0F, 0x80 ||| condX86 cc]

/-- `JMP rel8` / `Jcc rel8` opcodes (`EB`, `70+cc`), the short forms `x86_relax` emits. -/
def x86Branch8Opcode : Option mach.Cond → List (BitVec 8)
  | none => [0xEB]
  | some cc => [0x70 ||| condX86 cc]

/-- A decoded local branch with displacement `disp`: the `rel32` form `emit_op` writes or
the `rel8` form relaxation shrinks it to (V1.R1). -/
inductive X86BranchDecode : Option mach.Cond → List (BitVec 8) → BitVec 32 → Prop
  | rel32 {cc bs a b c d} :
      decodeX86 bs = some ⟨0, false, x86BranchOpcode cc, 0, none, [a, b, c, d]⟩ →
      X86BranchDecode cc bs (le32val a b c d)
  | rel8 {cc bs a} : decodeX86 bs = some ⟨0, false, x86Branch8Opcode cc, 0, none, [a]⟩ →
      X86BranchDecode cc bs (a.signExtend 32)

/-- The exact decoded instruction at a pinned reduction-counter debit. -/
def X86DebitEncoding (op : mach.MachOp) (bytes : List U8) : Prop :=
  ∀ imm, op = .AluRI .Sub 14#u8 imm →
    decodeX86 (bytes.map (·.bv)) = some ⟨0, true, [(immForm imm).1], 5, some (.reg 14), (immForm imm).2⟩

/-- Only satisfiable for op lists without call, return, frame or runtime ops: `straight` covers
every `Straight` op and asks its bytes for the effect `effOp op`, the identity on those ops.
For functions with such ops use the local layout (`LocalLayout.lean`). -/
structure X86Layout (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat) : Prop where
  label : ∀ i l, LabelAt ops l i → addr (i + 1) = addr i
  straight : ∀ i op, ops[i]? = some op → Straight op → ∃ bs,
    X86BytesAt code (addr i) bs ∧ addr (i + 1) = addr i + bs.length ∧
      BlockX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs
  jmp : ∀ i l, ops[i]? = some (.Jmp l) → ∃ bs disp,
    X86BytesAt code (addr i) bs ∧ X86BranchDecode none (bs.map (·.bv)) disp ∧
    ∀ k, LabelAt ops l k → x86Target (addr i) bs.length disp = some (addr k)
  jcc : ∀ i cc l, ops[i]? = some (.Jcc cc l) → ∃ bs disp,
    X86BytesAt code (addr i) bs ∧ X86BranchDecode (some cc) (bs.map (·.bv)) disp ∧
    addr (i + 1) = addr i + bs.length ∧
    ∀ k, LabelAt ops l k → x86Target (addr i) bs.length disp = some (addr k)

def X86Match (addr : Nat → Nat) (m : MState) (s : X86St) : Prop :=
  s.pc = addr m.pc ∧ RegsRelX86 m s

private theorem x86_straight_match {ops code addr} (h : X86Layout ops code addr)
    {op m s} (hi : ops[m.pc]? = some op) (hop : Straight op)
    (hs : X86Match addr m s) (hen : EffPre op m) :
    ∃ s', Star (x86LTS code) s [] s' ∧ X86Match addr ((effOp op m).adv) s' := by
  have hpc : s.pc = addr m.pc := hs.1
  obtain ⟨bs, hcode, hlen, hblock, _⟩ := h.straight _ _ hi hop
  obtain ⟨s', hstep, hpc', hr⟩ := hblock code s m (hpc.symm ▸ hcode) hs.2 hen
  have hp : ((effOp op m).adv).pc = m.pc + 1 := by simp [MState.adv]
  refine ⟨s', hstep, ?_, hr⟩
  rw [hp, hpc', hpc, hlen]

private theorem cc_bound (c : mach.Cond) : (condX86 c).toNat < 16 := by cases c <;> decide

private theorem x86_branch_jmp {code s bs disp t} (hf : X86BytesAt code s.pc bs)
    (hd : X86BranchDecode none (bs.map (·.bv)) disp) (ht : x86Target s.pc bs.length disp = some t) :
    (x86LTS code).step s none { s with pc := t } := by
  cases hd with
  | rel32 hd => exact x86_step hf hd (ExecX86.jmp ht)
  | rel8 hd => exact x86_step hf hd (ExecX86.jmp8 ht)

private theorem x86_branch_taken {code s bs disp t c} (hf : X86BytesAt code s.pc bs)
    (hd : X86BranchDecode (some c) (bs.map (·.bv)) disp)
    (hc : x86CondHolds s.flags (condX86 c) = some true) (ht : x86Target s.pc bs.length disp = some t) :
    (x86LTS code).step s none { s with pc := t } := by
  cases hd with
  | rel32 hd => exact x86_step hf hd (ExecX86.jccTaken (cc_bound _) hc ht)
  | rel8 hd => exact x86_step hf hd (ExecX86.jcc8Taken (cc_bound _) hc ht)

private theorem x86_branch_not {code s bs disp c} (hf : X86BytesAt code s.pc bs)
    (hd : X86BranchDecode (some c) (bs.map (·.bv)) disp)
    (hc : x86CondHolds s.flags (condX86 c) = some false) :
    (x86LTS code).step s none (s.adv bs.length) := by
  cases hd with
  | rel32 hd => exact x86_step hf hd (ExecX86.jccNot (cc_bound _) hc)
  | rel8 hd => exact x86_step hf hd (ExecX86.jcc8Not (cc_bound _) hc)

theorem sim_x86_of_layout {ops code addr} (h : X86Layout ops code addr) :
    SimMachToIsa (machLTS ops) (x86LTS code) (X86Match addr) := by
  constructor
  · intro m s hs e m' he
    obtain ⟨rfl, hstep⟩ := he
    cases hstep with
    | label hl =>
      exact ⟨s, Star.refl _, hs.1.trans (h.label _ _ hl).symm, hs.2⟩
    | movRR hl _ _ | movFF hl _ _ | movFG hl _ _ | movGF hl _ _
    | movRI hl _ | aluRR hl _ _ | aluRI hl _ | shift hl _ | load hl _ _ | store hl _ _ | loadF hl _ _ | storeF hl _ _ | lea hl _ _
    | cmpRR hl _ _ | cmpRI hl _ | mulOvf hl _ _ | bswap hl _ | rorRI hl _ | leaSym hl _ | primDesc hl _ =>
      exact x86_straight_match h hl trivial hs trivial
    | divRem hl hdef =>
      exact x86_straight_match h hl trivial hs hdef
    | loadIdx hl _ _ _ hsz =>
      exact x86_straight_match h hl trivial hs hsz
    | floatNeg hl _ _ hdef =>
      exact x86_straight_match h hl trivial hs hdef
    | floatCmp hl _ _ =>
      exact x86_straight_match h hl trivial hs trivial
    | floatBin hl _ _ _ hen =>
      exact x86_straight_match h hl trivial hs hen
    | floatSqrt hl _ _ hen =>
      exact x86_straight_match h hl trivial hs hen
    | intToFloat hl _ _ =>
      exact x86_straight_match h hl trivial hs trivial
    | floatToInt hl _ _ hvalid =>
      exact x86_straight_match h hl trivial hs hvalid
    | setCC hl _ hc =>
      obtain ⟨s', run, hm⟩ := x86_straight_match h hl trivial hs (by simp [EffPre, hc])
      simp only [effOp, hc] at hm
      exact ⟨s', run, hm⟩
    | jmp hj ht =>
      obtain ⟨bs, disp, hf, hd, hb⟩ := h.jmp _ _ hj
      have hpc := hs.1
      refine ⟨{ s with pc := _ }, ?_, rfl, hs.2⟩
      have hex := x86_branch_jmp (hpc.symm ▸ hf) hd (hpc.symm ▸ hb _ ht)
      simpa [MState.goto] using Star.single hex
    | jccTaken hj hc ht =>
      obtain ⟨bs, disp, hf, hd, _, hb⟩ := h.jcc _ _ _ hj
      have hpc := hs.1
      have hc' := x86_condition hs.2 hc
      refine ⟨{ s with pc := _ }, ?_, rfl, hs.2⟩
      have hex := x86_branch_taken (hpc.symm ▸ hf) hd hc' (hpc.symm ▸ hb _ ht)
      simpa [MState.goto] using Star.single hex
    | jccNot hj hc =>
      obtain ⟨bs, disp, hf, hd, hnext, _⟩ := h.jcc _ _ _ hj
      have hpc := hs.1
      have hc' := x86_condition hs.2 hc
      refine ⟨s.adv bs.length, ?_, ?_, hs.2⟩
      · have hex := x86_branch_not (hpc.symm ▸ hf) hd hc'
        simpa [MState.goto] using Star.single hex
      · change s.pc + bs.length = addr (m.pc + 1)
        rw [hpc, hnext]
  · intro _ _ _ _ hfin
    exact False.elim hfin

end BeamcProofs.Sim
