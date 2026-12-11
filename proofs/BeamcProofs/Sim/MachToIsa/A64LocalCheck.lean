/-
**A computable checker for `A64LocalLayout`** (B2, AArch64): `checkA64LocalLayout ops code addr own`
and its soundness `a64LocalLayout_of_check`, with no deferred moves (`pending = fun _ => none`:
the checker does not accept fused pairs).

For each owned op the checker reads the bytes `[addr i, addr (i + 1))` of `code` as little-endian
words and decodes them with `decodeA64`, the decoder `a64LTS` / `a64LTSR` step through (no second
decoder), then compares with the instruction whose execution is the op's effect. Supported local
ops: `MovRI` as one `movz`, `AluRI Add|Sub` as one flag-setting `adds`/`subs #imm12` (the pinned
debit's `A64DebitEncoding` form), `Load` / `Store` as one scaled `ldr`/`str #imm12`; `Jmp` / `Jcc`
decode to `b` / `b.cond` whose target is the address of every index of its label; ops no
`MachStep` executes are not checked; any other owned local op fails (sound, not complete).

As for x86-64, this is a decoded-instruction comparison; the Rust validator (`verify_encoded`,
STEP_OP) is to do the same decoded comparison (alignment pending).
-/
import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachToIsa.A64BlockMemory
import BeamcProofs.Sim.MachToIsa.A64BlockAlu

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## One-word blocks inside their bytes -/

theorem a64_blockIn_one {w : BitVec 32} {i : Inst} {eff : MState → MState}
    {enabled : MState → Prop} (hdec : decodeA64 w = some i) (hn : ∀ s, ¬ A64NanSelf s i)
    (hex : ∀ (s : A64St) m, RegsRel m s → enabled m →
      ∃ s', ExecA64 s i s' ∧ s'.pc = s.pc + 4 ∧ RegsRel (eff m) s') :
    BlockInA64 [w] eff enabled := by
  intro code p s m hc hp hr he
  obtain ⟨s', hx, hpc, hr'⟩ := hex s m hr he
  have hf : fetch32 code s.pc = some w := hp ▸ codeAt_head hc
  have hstep := a64_step hf hdec hx
  refine ⟨s', RunWithin.single (by omega) (by simp; omega) hstep
    (a64_step_only hf hdec (hn s) hstep), by rw [hpc, hp]; simp, hr'⟩

theorem a64_movRI_blockIn {w : BitVec 32} {d : Std.U8} {v : Std.U64} {imm : BitVec 16}
    {hw : BitVec 2} (hd : A64Reg d.val)
    (hdec : decodeA64 w = some (.movWide 2 (d.bv.setWidth 5) imm hw))
    (hv : imm.setWidth 64 <<< (16 * hw.toNat) = v.bv) :
    BlockInA64 [w] (effOp (.MovRI d v)) (EffPre (.MovRI d v)) := by
  refine a64_blockIn_one hdec (fun s => by rintro ⟨_, _, h, _⟩; cases h) ?_
  intro s m hr _
  refine ⟨_, ExecA64.movWide (Or.inl ⟨rfl, hv.symm⟩), by simp [A64St.adv, wz_r5 s d hd.1], ?_⟩
  simp only [A64St.adv, wz_r5 s d hd.1]
  exact rel_congr (rel_write_keep hr (.inl hd) _) rfl rfl

theorem a64_aluRI_blockIn {w : BitVec 32} {sub : Bool} {d : Std.U8} {imm : Std.I32}
    (hd : A64Reg d.val) (h0 : 0 ≤ imm.val) (h1 : imm.val < 4096)
    (hdec : decodeA64 w = some (.addSubImm sub true false (d.bv.setWidth 5) (d.bv.setWidth 5)
      (imm.bv.setWidth 12))) :
    BlockInA64 [w] (effOp (.AluRI (addSubOp sub) d imm)) (EffPre (.AluRI (addSubOp sub) d imm)) := by
  refine a64_blockIn_one hdec (fun s => by rintro ⟨_, _, h, _⟩; cases h) ?_
  intro s m hr _
  obtain ⟨s', hx, hpc, hxs, hn, hsp, hmem⟩ := exec_addsub_imm3 s m hr sub d d hd hd (imm.bv.setWidth 12)
  rw [imm12_pos imm h0 h1] at hxs hn
  refine ⟨s', hx, hpc, rel_congr (rel_alu hr hd (addSubOp sub) _ _ s'.nzcv ?_) ?_ rfl hsp hmem⟩
  · rw [hn]; cases sub
    · exact addFlags_ok _ _
    · rfl
  · rw [hxs]; cases sub <;> simp [aluVal, addSubOp]

theorem a64_ldst_blockIn {w : BitVec 32} {load : Bool} {t b : Std.U8} {off : Std.I32}
    (ht : A64Reg t.val) (hb : A64Base b.val) (hs : ScaledOff off)
    (hdec : decodeA64 w = some (.ldStImm load false (t.bv.setWidth 5) (b.bv.setWidth 5)
      (BitVec.ofNat 12 (off.val.toNat / 8)))) :
    BlockInA64 [w] (memEffect load t.val b.val off) := by
  refine a64_blockIn_one hdec (fun s => by rintro ⟨_, _, h, _⟩; cases h) ?_
  intro s m hr _
  exact ⟨_, ExecA64.ldStImm, transfer_rel hr load t b ht off _ (by
    rw [rsp_rel hr b hb, scaled_sext off hs]; rfl)⟩

/-! ## The checker -/

/-- The little-endian 32-bit words of a byte list (a trailing partial word is dropped; the
checker compares the words' bytes back with the slice). -/
def wordsOf : List Std.U8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => (b3.bv ++ b2.bv ++ b1.bv ++ b0.bv) :: wordsOf rest
  | _ => []

def a64RegB (r : Nat) : Bool := decide (r < 31) && decide (r ≠ 16) && decide (r ≠ 17)
def a64BaseB (r : Nat) : Bool := a64RegB r || decide (r = 31)
def scaledOffB (off : Std.I32) : Bool :=
  decide (0 ≤ off.val) && decide (off.val % 8 = 0) && decide (off.val / 8 < 4096)

theorem a64Reg_of {r : Nat} (h : a64RegB r = true) : A64Reg r := by
  simp only [a64RegB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem a64Base_of {r : Nat} (h : a64BaseB r = true) : A64Base r := by
  simp only [a64BaseB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl (a64Reg_of h)
  · exact .inr h

theorem scaledOff_of {off : Std.I32} (h : scaledOffB off = true) : ScaledOff off := by
  simp only [scaledOffB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `aop` is the add/sub of the `sub` bit. -/
def aluSubB : mach.AluOp → Bool → Bool
  | .Add, false => true
  | .Sub, true => true
  | _, _ => false

theorem aluSub_of {aop : mach.AluOp} {sub : Bool} (h : aluSubB aop sub = true) :
    aop = addSubOp sub := by
  cases aop <;> cases sub <;> simp_all [aluSubB, addSubOp]

/-- A supported local op and its one decoded word. -/
def a64StraightOk (op : mach.MachOp) (i : Inst) : Bool :=
  match op, i with
  | .MovRI d v, .movWide opc rd imm hw =>
    a64RegB d.val && decide (opc = 2) && decide (rd = d.bv.setWidth 5) &&
      decide (imm.setWidth 64 <<< (16 * hw.toNat) = v.bv)
  | .AluRI aop d imm, .addSubImm sub flags lsl rd rn imm12 =>
    a64RegB d.val && aluSubB aop sub && flags && !lsl && decide (rd = d.bv.setWidth 5) &&
      decide (rn = d.bv.setWidth 5) && decide (0 ≤ imm.val) && decide (imm.val < 4096) &&
      decide (imm12 = imm.bv.setWidth 12)
  | .Load t b off, .ldStImm load fp rt rn o =>
    load && !fp && a64RegB t.val && a64BaseB b.val && scaledOffB off &&
      decide (rt = t.bv.setWidth 5) && decide (rn = b.bv.setWidth 5) &&
      decide (o = BitVec.ofNat 12 (off.val.toNat / 8))
  | .Store t b off, .ldStImm load fp rt rn o =>
    !load && !fp && a64RegB t.val && a64BaseB b.val && scaledOffB off &&
      decide (rt = t.bv.setWidth 5) && decide (rn = b.bv.setWidth 5) &&
      decide (o = BitVec.ofNat 12 (off.val.toNat / 8))
  | _, _ => false

/-- The check at one owned op index, with its bytes `bs`. -/
def ownedOkA64 (ops : List mach.MachOp) (addr : Nat → Nat) (i : Nat) (op : mach.MachOp)
    (bs : List Std.U8) : Bool :=
  if nonLocalOp op then true else
  match op with
  | .Label _ => true
  | .Jmp l =>
    match wordsOf bs with
    | [w] => decide (le32 w = bs) &&
      match decodeA64 w with
      | some (.branch false d) => targetsAt ops addr l (brTarget (addr i) d.toInt)
      | _ => false
    | _ => false
  | .Jcc c l =>
    match wordsOf bs with
    | [w] => decide (le32 w = bs) &&
      match decodeA64 w with
      | some (.bcond cc d) => decide (cc = condBits c) && targetsAt ops addr l (brTarget (addr i) d.toInt)
      | _ => false
    | _ => false
  | _ =>
    match wordsOf bs with
    | [w] => decide (le32 w = bs) &&
      match decodeA64 w with
      | some inst => a64StraightOk op inst
      | none => false
    | _ => false

/-- **The checker** (AArch64, no fused pairs). -/
def checkA64LocalLayout (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat)
    (own : Nat → Bool) : Bool :=
  (List.range ops.length).all fun i =>
    match ops[i]? with
    | some (.Label _) => decide (addr (i + 1) = addr i)
    | some op =>
      !(own i) || (decide (addr i ≤ addr (i + 1)) && decide (addr (i + 1) ≤ code.length) &&
        ownedOkA64 ops addr i op (codeSlice code (addr i) (addr (i + 1))))
    | none => true

/-! ## Soundness -/

theorem codeAt_of_slice {code : List Std.U8} {a b : Nat} {w : BitVec 32} (hab : a ≤ b)
    (hb : b ≤ code.length) (hw : le32 w = codeSlice code a b) :
    CodeAt code a [w] ∧ b - a = 4 := by
  obtain ⟨⟨pre, post, hcode, hpre⟩, hlen⟩ := codeSlice_at (code := code) hab hb
  refine ⟨⟨pre, post, by simpa [hw] using hcode, hpre⟩, ?_⟩
  rw [← hlen, ← hw]; rfl

private theorem straight_of_okA64 {op : mach.MachOp} {w : BitVec 32} {inst : Inst}
    (hdec : decodeA64 w = some inst) (hok : a64StraightOk op inst = true) :
    A64StraightEffectIn op none none [w] ∧ A64DebitEncoding op [w] := by
  have nodebit : (∀ d imm, op ≠ .AluRI .Sub d imm) → A64DebitEncoding op [w] := by
    intro hn imm heq
    exact absurd heq (hn _ _)
  cases op <;> cases inst <;> simp only [a64StraightOk, Bool.false_eq_true] at hok
  case MovRI.movWide d v opc rd imm hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hd, rfl⟩, rfl⟩, hv⟩ := hok
    exact ⟨.ordinary (a64_movRI_blockIn (a64Reg_of hd) hdec hv), nodebit (by intros; simp)⟩
  case AluRI.addSubImm aop d imm sub flags lsl rd rn imm12 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, haop⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h0⟩, h1⟩, rfl⟩ := hok
    obtain rfl := aluSub_of haop
    refine ⟨.ordinary (a64_aluRI_blockIn (a64Reg_of hd) h0 h1 hdec), ?_⟩
    intro imm' heq _ _
    simp only [mach.MachOp.AluRI.injEq] at heq
    obtain ⟨hsub, rfl, rfl⟩ := heq
    have : sub = true := by cases sub <;> simp_all [addSubOp]
    subst this
    exact ⟨w, rfl, by rw [hdec]; rfl⟩
  case Load.ldStImm t b off load fp rt rn o =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, hb⟩, hs⟩, rfl⟩, rfl⟩, rfl⟩ := hok
    exact ⟨.ordinary (a64_ldst_blockIn (a64Reg_of ht) (a64Base_of hb) (scaledOff_of hs) hdec),
      nodebit (by intros; simp)⟩
  case Store.ldStImm t b off load fp rt rn o =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, hb⟩, hs⟩, rfl⟩, rfl⟩, rfl⟩ := hok
    exact ⟨.ordinary (a64_ldst_blockIn (a64Reg_of ht) (a64Base_of hb) (scaledOff_of hs) hdec),
      nodebit (by intros; simp)⟩

private theorem check_atA64 {ops : List mach.MachOp} {code : List Std.U8} {addr : Nat → Nat}
    {own : Nat → Bool} (h : checkA64LocalLayout ops code addr own = true) {i : Nat}
    {op : mach.MachOp} (hop : ops[i]? = some op) :
    (∀ l, op = .Label l → addr (i + 1) = addr i) ∧
    ((∀ l, op ≠ .Label l) → own i = true → addr i ≤ addr (i + 1) ∧ addr (i + 1) ≤ code.length ∧
      ownedOkA64 ops addr i op (codeSlice code (addr i) (addr (i + 1))) = true) := by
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

private theorem targets_ofA64 {ops : List mach.MachOp} {addr : Nat → Nat} {l : Std.U32} {t : Option Nat}
    (h : targetsAt ops addr l t = true) : ∀ k, LabelAt ops l k → t = some (addr k) := by
  intro k hk
  have klt : k < ops.length := (List.getElem?_eq_some_iff.mp hk).1
  have := List.all_eq_true.mp h k (List.mem_range.mpr klt)
  unfold LabelAt at hk
  simpa [hk] using this

/-- **Soundness of the AArch64 checker**, with no deferred moves. -/
theorem a64LocalLayout_of_check {ops : List mach.MachOp} {code : List Std.U8} {addr : Nat → Nat}
    {own : Nat → Bool} (h : checkA64LocalLayout ops code addr own = true) :
    A64LocalLayout ops code addr (fun _ => none) (fun i => own i = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i l hl
    exact ⟨rfl, rfl, (check_atA64 h hl).1 l rfl⟩
  · intro i op ho hi hloc
    have hnl : ∀ l, op ≠ .Label l := by
      rintro l rfl; exact hloc.1
    obtain ⟨hab, hb, hown⟩ := (check_atA64 h hi).2 hnl ho
    have hnot : nonLocalOp op = false := by
      cases hn : nonLocalOp op
      · rfl
      · exact absurd hloc (not_localStraight_of_nonLocal hn)
    unfold ownedOkA64 at hown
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
      · rename_i w hws
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hown
        obtain ⟨hle, hrest⟩ := hown
        obtain ⟨hcode, hlen⟩ := codeAt_of_slice hab hb hle
        split at hrest
        · rename_i inst hdec
          obtain ⟨eff, debit⟩ := straight_of_okA64 hdec hrest
          exact ⟨[w], hcode, by simp; omega, eff, fun _ => debit⟩
        · cases hrest
      · cases hown
  · intro i l ho hi
    have hnl : ∀ l', mach.MachOp.Jmp l ≠ .Label l' := by intros; simp
    obtain ⟨hab, hb, hown⟩ := (check_atA64 h hi).2 hnl ho
    simp only [ownedOkA64, nonLocalOp, Bool.false_eq_true, ite_false] at hown
    split at hown
    · rename_i w hws
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hown
      obtain ⟨hle, hrest⟩ := hown
      obtain ⟨hcode, _⟩ := codeAt_of_slice hab hb hle
      split at hrest
      · rename_i d hdec
        exact ⟨rfl, w, d, codeAt_head hcode, hdec, targets_ofA64 hrest⟩
      · cases hrest
    · cases hown
  · intro i c l ho hi
    have hnl : ∀ l', mach.MachOp.Jcc c l ≠ .Label l' := by intros; simp
    obtain ⟨hab, hb, hown⟩ := (check_atA64 h hi).2 hnl ho
    simp only [ownedOkA64, nonLocalOp, Bool.false_eq_true, ite_false] at hown
    split at hown
    · rename_i w hws
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hown
      obtain ⟨hle, hrest⟩ := hown
      obtain ⟨hcode, hlen⟩ := codeAt_of_slice hab hb hle
      split at hrest
      · rename_i cc d hdec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨rfl, ht⟩ := hrest
        exact ⟨rfl, rfl, w, d, codeAt_head hcode, hdec, by omega, targets_ofA64 ht⟩
      · cases hrest
    · cases hown

end BeamcProofs.Sim
