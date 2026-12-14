/-
**A computable checker for `X86LocalLayout`** (B2): `checkX86LocalLayout ops code addr own` and its
soundness `x86LocalLayout_of_check`.

For each op index the checker reads the bytes `[addr i, addr (i + 1))` of `code` and decodes them
with `decodeX86`, the decoder of the ISA semantics itself (`x86LTS` / `x86LTSR` step through
`decodeX86`, `X86Isa.lean`): there is no second decoder. Then:

* a label: `addr (i + 1) = addr i`;
* an owned local op of the supported kinds (`MovRR`, `MovRI`, `AluRI` other than `Mul`, `CmpRI`,
  `Load`, `Store` on general registers): the decoded instruction is the one whose execution is the
  op's effect (the shapes of `x86_movRR_block` ... `x86_store_block`), and the pinned debit
  `AluRI Sub r14` has the exact `X86DebitEncoding`;
* an owned `Jmp` / `Jcc`: the bytes decode to a `rel32` or `rel8` branch whose target is the
  address of every index holding the label;
* an op that no `MachStep` executes (call, return, frame, runtime ops): nothing (a local layout
  does not speak about it);
* any other owned local op: `false` (sound, not complete).

This is a decoded-instruction comparison. The Rust validator (`verify_encoded`, STEP_OP) is to do
the same decoded comparison (alignment pending); it currently re-emits the op with `emit_op` and
compares bytes, which a kernel evaluation cannot do here (`Result` is a coinductive tree, and
evaluating extracted code needs `cbv`).
-/
import BeamcProofs.Sim.MachToIsa.LocalForward
import BeamcProofs.Sim.MachToIsa.X86BlockMemory

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-! ## One-instruction blocks inside their bytes -/

theorem x86_not_nanSelf_of_pfx {s : X86St} {i : Inst} (h : i.pfx = 0) : ¬ X86NanSelf s i := by
  rintro ⟨_, _, rfl, _⟩
  simp at h

/-- One straight instruction run as a `BlockInX86`: the only step from the start, ending at the
end of its bytes. -/
theorem x86_blockIn_one {bs : List Std.U8} {i : Inst} {eff : MState → MState}
    {enabled : MState → Prop} (hdec : decodeX86 (bs.map (·.bv)) = some i) (hpfx : i.pfx = 0)
    (hne : 0 < bs.length)
    (hex : ∀ (s : X86St) m, RegsRelX86 m s → enabled m →
      ∃ s', ExecX86 bs.length s i s' ∧ s'.pc = s.pc + bs.length ∧ RegsRelX86 (eff m) s') :
    BlockInX86 bs eff enabled := by
  intro code s m hf hm he
  obtain ⟨s', hx, hpc, hr⟩ := hex s m hm he
  have hstep := x86_step hf hdec hx
  exact ⟨s', RunWithin.single (Nat.le_refl _) (by omega) hstep
    (x86_step_only hf hdec (x86_not_nanSelf_of_pfx hpfx) hstep), hpc, hr⟩

private theorem x86_cmp_rel' {m s} (h : RegsRelX86 m s) (a : Std.U8)
    (ha : a.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 (effCmp a.val b m)
      (({ s with flags := x86SubFlags (s.r (a.bv.setWidth 4).toNat) b }).adv n) := by
  refine ⟨h.tracked, ?_, h.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags]⟩
  intro u v hv
  change some (m.regs a.val, b) = some (u, v) at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  simp only [X86St.adv, x86_reg4 a ha, h.regs a.val ha]

private theorem x86_addr_rel' {m s} (h : RegsRelX86 m s) (b : Std.U8) (off : Std.I32)
    (hb : b.val < 16) : s.addr (b.bv.setWidth 4) off.bv = m.addr b.val off := by
  rw [X86St.addr, MState.addr, x86_reg4 b hb, h.regs _ hb]

theorem x86_movRR_blockIn {bs d r} (hd : d.val < 16) (hr : r.val < 16) (hne : 0 < bs.length)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], r.bv.setWidth 4,
      some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.MovRR d r)) := by
  refine x86_blockIn_one hdec rfl hne ?_
  intro s m hm _
  refine ⟨_, ExecX86.movRR, rfl, ?_, ?_, hm.mem, hm.overflow, hm.xflags⟩
  · intro k hk
    simpa only [X86St.adv, effOp, x86_reg4 r hr, hm.regs r.val hr] using
      x86_write_regs hm d (m.regs r.val) hd k hk
  · exact hm.cmp

theorem x86_movRI_blockIn {bs i d v} (hd : d.val < 16) (hne : 0 < bs.length)
    (hdec : decodeX86 (bs.map (·.bv)) = some i) (hpfx : i.pfx = 0)
    (himm : movImm i = some (d.bv.setWidth 4, v.bv)) :
    BlockInX86 bs (effOp (.MovRI d v)) := by
  refine x86_blockIn_one hdec hpfx hne ?_
  intro s m hm _
  exact ⟨_, ExecX86.movRI hpfx himm, rfl, x86_write_regs hm d v.bv hd, hm.cmp, hm.mem,
    hm.overflow, hm.xflags⟩

theorem x86_aluRI_blockIn {bs op d imm opcode bytes} (hd : d.val < 16) (hop : op ≠ .Mul)
    (hne : 0 < bs.length)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockInX86 bs (effOp (.AluRI op d imm)) := by
  refine x86_blockIn_one hdec rfl hne ?_
  intro s m hm _
  exact ⟨_, ExecX86.aluRI hop himm, rfl, x86_alu_rel hm op d hd _ _⟩

theorem x86_cmpRI_blockIn {bs a imm opcode bytes} (ha : a.val < 16) (hne : 0 < bs.length)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], 7, some (.reg (a.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockInX86 bs (effOp (.CmpRI a imm)) := by
  refine x86_blockIn_one hdec rfl hne ?_
  intro s m hm _
  exact ⟨_, ExecX86.cmpRI himm, rfl, x86_cmp_rel' hm a ha _ _⟩

theorem x86_load_blockIn {bs d b off} (hd : d.val < 16) (hb : b.val < 16) (hne : 0 < bs.length)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x8B], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Load d b off)) := by
  refine x86_blockIn_one dec rfl hne ?_
  intro s m h _
  refine ⟨_, ExecX86.load64, rfl, ?_⟩
  change RegsRelX86 (m.load64 d.val b.val off)
    (s.write (d.bv.setWidth 4) (s.mem.read64 (s.addr (b.bv.setWidth 4) off.bv)))
  rw [x86_addr_rel' h b off hb, h.mem]
  exact x86_write_keep h d _ hd

theorem x86_store_blockIn {bs r b off} (hr : r.val < 16) (hb : b.val < 16) (hne : 0 < bs.length)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x89], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Store r b off)) := by
  refine x86_blockIn_one dec rfl hne ?_
  intro s m h _
  refine ⟨_, ExecX86.store64, rfl, h.tracked, h.cmp, ?_, h.overflow, h.xflags⟩
  simp only [effOp, MState.store64, X86St.adv, x86_addr_rel' h b off hb, x86_reg4 r hr,
    h.regs _ hr, h.mem]

/-! ## Ops no `MachStep` executes -/

/-- Call, return, frame and runtime ops: no `MachStep` constructor executes them. -/
def nonLocalOp : mach.MachOp → Bool
  | .CallFunc _ _ | .CallRt _ _ | .TailJmpFunc _ | .GrowStack _ | .FrameEnter _ | .FrameExit _
  | .Ret | .Trap | .CallInd _ _ | .TailJmpInd _ => true
  | _ => false

theorem not_localStraight_of_nonLocal {op : mach.MachOp} (h : nonLocalOp op = true) :
    ¬ LocalStraight op := by
  rintro ⟨_, ops, m, m', hop, step⟩
  cases step <;> simp_all [nonLocalOp] <;> (subst_vars; simp [nonLocalOp] at h)

/-! ## The checker -/

/-- The bytes `[a, b)` of `code`. -/
def codeSlice (code : List Std.U8) (a b : Nat) : List Std.U8 := (code.drop a).take (b - a)

theorem codeSlice_at {code : List Std.U8} {a b : Nat} (hab : a ≤ b) (hb : b ≤ code.length) :
    X86BytesAt code a (codeSlice code a b) ∧ (codeSlice code a b).length = b - a := by
  refine ⟨⟨code.take a, code.drop b, ?_, by simp; omega⟩, by simp [codeSlice]; omega⟩
  have e2 : code.drop a = (code.drop a).take (b - a) ++ (code.drop a).drop (b - a) :=
    (List.take_append_drop _ _).symm
  have e3 : (code.drop a).drop (b - a) = code.drop b := by
    rw [List.drop_drop]; congr 1; omega
  calc code = code.take a ++ code.drop a := (List.take_append_drop a code).symm
    _ = code.take a ++ codeSlice code a b ++ code.drop b := by
      rw [List.append_assoc]; unfold codeSlice; rw [← e3]; exact congrArg _ e2

/-- The debit `AluRI Sub r14 imm` has the exact decoded form `X86DebitEncoding` asks. -/
def debitOk (op : mach.MachOp) (i : Inst) : Bool :=
  match op with
  | .AluRI .Sub d imm =>
    if d = 14#u8 then decide (i = ⟨0, true, [(immForm imm).1], 5, some (.reg 14), (immForm imm).2⟩)
    else true
  | _ => true

def aluIsMul : mach.AluOp → Bool
  | .Mul => true
  | _ => false

theorem ne_mul_of {op : mach.AluOp} (h : aluIsMul op = false) : op ≠ .Mul := by
  rintro rfl; simp [aluIsMul] at h

/-- A supported local op and the instruction its bytes decode to. -/
def straightInstOk (op : mach.MachOp) (i : Inst) : Bool :=
  match op with
  | .MovRR d r => decide (d.val < 16) && decide (r.val < 16) &&
      decide (i = ⟨0, true, [0x89], r.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩)
  | .MovRI d v => decide (d.val < 16) && decide (i.pfx = 0) &&
      decide (movImm i = some (d.bv.setWidth 4, v.bv))
  | .AluRI op d imm =>
    decide (d.val < 16) && !(aluIsMul op) && decide (i.pfx = 0) && i.w &&
      decide (i.reg = (aluDigit op).bv.setWidth 4) && decide (i.rm = some (.reg (d.bv.setWidth 4))) &&
      (match i.op with
        | [opcode] => decide (x86Imm opcode i.imm = some (imm.bv.signExtend 64))
        | _ => false)
  | .CmpRI a imm =>
    decide (a.val < 16) && decide (i.pfx = 0) && i.w && decide (i.reg = 7) &&
      decide (i.rm = some (.reg (a.bv.setWidth 4))) &&
      (match i.op with
        | [opcode] => decide (x86Imm opcode i.imm = some (imm.bv.signExtend 64))
        | _ => false)
  | .Load d b off => decide (d.val < 16) && decide (b.val < 16) &&
      decide (i = ⟨0, true, [0x8B], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩)
  | .Store r b off => decide (r.val < 16) && decide (b.val < 16) &&
      decide (i = ⟨0, true, [0x89], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩)
  | _ => false

/-- The displacement of a decoded local branch (`rel32` or `rel8` form). -/
def branchDisp (cc : Option mach.Cond) (i : Inst) : Option (BitVec 32) :=
  match i with
  | ⟨pfx, w, op, reg, none, [a, b, c, d]⟩ =>
    if pfx = 0 ∧ w = false ∧ op = x86BranchOpcode cc ∧ reg = 0 then some (le32val a b c d) else none
  | ⟨pfx, w, op, reg, none, [a]⟩ =>
    if pfx = 0 ∧ w = false ∧ op = x86Branch8Opcode cc ∧ reg = 0 then some (a.signExtend 32) else none
  | _ => none

/-- Every index holding label `l` is the target `t`. -/
def targetsAt (ops : List mach.MachOp) (addr : Nat → Nat) (l : Std.U32) (t : Option Nat) : Bool :=
  (List.range ops.length).all fun k =>
    match ops[k]? with
    | some (.Label l') => !(decide (l' = l)) || decide (t = some (addr k))
    | _ => true

/-- The check at one owned op index, with its bytes `bs` and their decoding. -/
def ownedOk (ops : List mach.MachOp) (addr : Nat → Nat) (i : Nat) (op : mach.MachOp)
    (bs : List Std.U8) : Bool :=
  if nonLocalOp op then true else
  match op with
  | .Label _ => true
  | .Jmp l =>
    match decodeX86 (bs.map (·.bv)) with
    | some inst =>
      match branchDisp none inst with
      | some disp => targetsAt ops addr l (x86Target (addr i) bs.length disp)
      | none => false
    | none => false
  | .Jcc c l =>
    match decodeX86 (bs.map (·.bv)) with
    | some inst =>
      match branchDisp (some c) inst with
      | some disp => targetsAt ops addr l (x86Target (addr i) bs.length disp)
      | none => false
    | none => false
  | _ =>
    match decodeX86 (bs.map (·.bv)) with
    | some inst => decide (0 < bs.length) && straightInstOk op inst && debitOk op inst
    | none => false

/-- **The checker.** Labels advance nothing; every owned op passes `ownedOk` on the bytes
`[addr i, addr (i + 1))`, which lie inside `code`. -/
def checkX86LocalLayout (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat)
    (own : Nat → Bool) : Bool :=
  (List.range ops.length).all fun i =>
    match ops[i]? with
    | some (.Label _) => decide (addr (i + 1) = addr i)
    | some op =>
      !(own i) || (decide (addr i ≤ addr (i + 1)) && decide (addr (i + 1) ≤ code.length) &&
        ownedOk ops addr i op (codeSlice code (addr i) (addr (i + 1))))
    | none => true

/-! ## Soundness -/

private theorem straight_of_ok {op : mach.MachOp} {bs : List Std.U8} {inst : Inst}
    (hdec : decodeX86 (bs.map (·.bv)) = some inst) (hne : 0 < bs.length)
    (hok : straightInstOk op inst = true) (hdeb : debitOk op inst = true) :
    BlockInX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs := by
  have nodebit : (∀ d imm, op ≠ .AluRI .Sub d imm) → X86DebitEncoding op bs := by
    intro hn imm heq
    exact absurd heq (hn _ _)
  cases op with
  | MovRR d r =>
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd, hr⟩, rfl⟩ := hok
    exact ⟨x86_movRR_blockIn hd hr hne hdec, nodebit (by intros; simp)⟩
  | MovRI d v =>
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd, hp⟩, hm⟩ := hok
    exact ⟨x86_movRI_blockIn hd hne hdec hp hm, nodebit (by intros; simp)⟩
  | Load d b off =>
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd, hb⟩, rfl⟩ := hok
    exact ⟨x86_load_blockIn hd hb hne hdec, nodebit (by intros; simp)⟩
  | Store r b off =>
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hr, hb⟩, rfl⟩ := hok
    exact ⟨x86_store_blockIn hr hb hne hdec, nodebit (by intros; simp)⟩
  | AluRI aop d imm =>
    obtain ⟨pfx, w, opl, reg, rm, bytes⟩ := inst
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨hd, hmul⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hmatch⟩ := hok
    rcases opl with _ | ⟨opcode, _ | ⟨_, _⟩⟩ <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hmatch
    refine ⟨x86_aluRI_blockIn hd (ne_mul_of hmul) hne hdec hmatch, ?_⟩
    intro imm' heq
    simp only [mach.MachOp.AluRI.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [debitOk, if_true, decide_eq_true_eq] at hdeb
    rw [hdec, hdeb]
  | CmpRI a imm =>
    obtain ⟨pfx, w, opl, reg, rm, bytes⟩ := inst
    simp only [straightInstOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hmatch⟩ := hok
    rcases opl with _ | ⟨opcode, _ | ⟨_, _⟩⟩ <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hmatch
    exact ⟨x86_cmpRI_blockIn ha hne hdec hmatch, nodebit (by intros; simp)⟩
  | _ => simp [straightInstOk] at hok

private theorem branch_of_disp {cc : Option mach.Cond} {bs : List Std.U8} {inst : Inst}
    {disp : BitVec 32} (hdec : decodeX86 (bs.map (·.bv)) = some inst)
    (hb : branchDisp cc inst = some disp) : X86BranchDecode cc (bs.map (·.bv)) disp := by
  obtain ⟨pfx, w, op, reg, rm, imm⟩ := inst
  rcases rm with _ | _ <;> simp only [branchDisp] at hb
  · rcases imm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp only [branchDisp] at hb <;>
      first | cases hb | skip
    · split at hb
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        cases hb
        exact .rel8 hdec
      · cases hb
    · split at hb
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        cases hb
        exact .rel32 hdec
      · cases hb
  all_goals cases hb

private theorem targets_of {ops : List mach.MachOp} {addr : Nat → Nat} {l : Std.U32} {t : Option Nat}
    (h : targetsAt ops addr l t = true) : ∀ k, LabelAt ops l k → t = some (addr k) := by
  intro k hk
  have klt : k < ops.length := (List.getElem?_eq_some_iff.mp hk).1
  have := List.all_eq_true.mp h k (List.mem_range.mpr klt)
  unfold LabelAt at hk
  simpa [hk] using this

private theorem check_at {ops : List mach.MachOp} {code : List Std.U8} {addr : Nat → Nat}
    {own : Nat → Bool} (h : checkX86LocalLayout ops code addr own = true) {i : Nat}
    {op : mach.MachOp} (hop : ops[i]? = some op) :
    (∀ l, op = .Label l → addr (i + 1) = addr i) ∧
    ((∀ l, op ≠ .Label l) → own i = true → addr i ≤ addr (i + 1) ∧ addr (i + 1) ≤ code.length ∧
      ownedOk ops addr i op (codeSlice code (addr i) (addr (i + 1))) = true) := by
  have hi : i < ops.length := (List.getElem?_eq_some_iff.mp hop).1
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [hop] at hc
  constructor
  · rintro l rfl
    simpa using hc
  · intro hnl ho
    cases op
    case Label l => exact absurd rfl (hnl l)
    all_goals
      simp only [ho, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- **Soundness of the checker.** -/
theorem x86LocalLayout_of_check {ops : List mach.MachOp} {code : List Std.U8} {addr : Nat → Nat}
    {own : Nat → Bool} (h : checkX86LocalLayout ops code addr own = true) :
    X86LocalLayout ops code addr (fun i => own i = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i l hl
    exact (check_at h hl).1 l rfl
  · intro i op ho hi hloc
    have hnl : ∀ l, op ≠ .Label l := by
      rintro l rfl; exact hloc.1
    obtain ⟨hab, hb, hown⟩ := (check_at h hi).2 hnl ho
    obtain ⟨hat, hlen⟩ := codeSlice_at (code := code) hab hb
    have hnot : nonLocalOp op = false := by
      cases hn : nonLocalOp op
      · rfl
      · exact absurd hloc (not_localStraight_of_nonLocal hn)
    unfold ownedOk at hown
    rw [hnot] at hown
    simp only [Bool.false_eq_true, ite_false] at hown
    have hj : ∀ l, op ≠ .Jmp l := by rintro l rfl; exact hloc.1
    have hc : ∀ c l, op ≠ .Jcc c l := by rintro c l rfl; exact hloc.1
    cases op
    case Label l => exact absurd rfl (hnl l)
    case Jmp l => exact absurd rfl (hj l)
    case Jcc c l => exact absurd rfl (hc c l)
    all_goals
      dsimp only at hown
      split at hown
      · rename_i inst hdec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hown
        obtain ⟨⟨hne, hok⟩, hdeb⟩ := hown
        obtain ⟨block, debit⟩ := straight_of_ok hdec hne hok hdeb
        exact ⟨_, hat, by omega, block, debit⟩
      · cases hown
  · intro i l ho hi
    have hnl : ∀ l', mach.MachOp.Jmp l ≠ .Label l' := by intros; simp
    obtain ⟨hab, hb, hown⟩ := (check_at h hi).2 hnl ho
    obtain ⟨hat, hlen⟩ := codeSlice_at (code := code) hab hb
    simp only [ownedOk, nonLocalOp, Bool.false_eq_true, ite_false] at hown
    split at hown
    · rename_i inst hdec
      split at hown
      · rename_i disp hdisp
        exact ⟨_, disp, hat, branch_of_disp hdec hdisp, by omega, targets_of hown⟩
      · cases hown
    · cases hown
  · intro i c l ho hi
    have hnl : ∀ l', mach.MachOp.Jcc c l ≠ .Label l' := by intros; simp
    obtain ⟨hab, hb, hown⟩ := (check_at h hi).2 hnl ho
    obtain ⟨hat, hlen⟩ := codeSlice_at (code := code) hab hb
    simp only [ownedOk, nonLocalOp, Bool.false_eq_true, ite_false] at hown
    split at hown
    · rename_i inst hdec
      split at hown
      · rename_i disp hdisp
        exact ⟨_, disp, hat, branch_of_disp hdec hdisp, by omega, targets_of hown⟩
      · cases hown
    · cases hown

end BeamcProofs.Sim
