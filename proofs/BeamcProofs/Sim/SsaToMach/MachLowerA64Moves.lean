import BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
import BeamcProofs.Sim.MachToIsa.A64Forward

namespace BeamcProofs.Sim.SsaToMach.MachLowerA64Moves

open Aeneas Aeneas.Std Result ControlFlow
open BeamcProofs.A64 BeamcProofs.Spec.Mach
open beamc_core
open encode.aarch64 (A64Emitter OpsState)
open MachLowerMoveEffects MachLowerMoves

/-- Local moves track Mach's x17 temporary. x16 belongs to the encoder and
SP has its own address-register encoding. -/
def MoveGpr (r : Nat) : Prop := r < 31 ∧ r ≠ 16

def MoveTracked (r : Nat) : Prop := MoveGpr r ∨ A64Fpr r

def MoveBase (r : Nat) : Prop := MoveGpr r ∨ r = 31

def MoveFragment : mach.MachOp → Prop
  | .MovRR d s => MoveTracked d.val ∧ MoveTracked s.val
  | .Load r b off | .Store r b off => MoveTracked r.val ∧ MoveBase b.val ∧ ScaledOff off
  | _ => False

/-- Agreement needed while executing the mover's straight-line fragment. -/
structure MoveRegsRel (m : MState) (s : A64St) : Prop where
  tracked : ∀ r, MoveTracked r → s.x r = m.regs r
  sp : s.sp = m.regs 31
  mem : s.mem = m.mem

private theorem reg_rel {m s} (h : MoveRegsRel m s) {r : U8} (hr : MoveGpr r.val) :
    s.rz (r.bv.setWidth 5) = m.regs r.val := by
  rw [rz_r5 s r hr.1, h.tracked _ (.inl hr)]

private theorem fp_rel {m s} (h : MoveRegsRel m s) {r : U8} (hr : A64Fpr r.val) :
    s.d (r.bv.setWidth 5) = m.regs r.val := by
  rw [A64St.d, d_reg5 r hr, h.tracked _ (.inr hr)]

private theorem base_rel {m s} (h : MoveRegsRel m s) (r : U8) (hr : MoveBase r.val) :
    s.rsp (r.bv.setWidth 5) = m.regs r.val := by
  rcases hr with gpr | sp
  · rw [rsp_r5 s r gpr.1, h.tracked _ (.inl gpr)]
  · have code : r.bv.setWidth 5 = 31 := BitVec.eq_of_toNat_eq
        (by rw [r5_toNat r (by omega), sp]; rfl)
    simp [code, A64St.rsp, sp, h.sp]

private theorem update_rel {m s} (h : MoveRegsRel m s) {r : Nat}
    (tracked : MoveTracked r) (v : BitVec 64) :
    MoveRegsRel (m.set r v) { s with pc := s.pc + 4, x := Function.update s.x r v } := by
  have noSp : 31 ≠ r := by
    rcases tracked with gpr | fpr
    · have := gpr.1
      omega
    · have := fpr.1
      omega
  refine ⟨fun k reg => ?_, by simpa [MState.set, noSp] using h.sp, h.mem⟩
  by_cases atReg : k = r
  · simp [MState.set, atReg]
  · simp [MState.set, atReg, h.tracked k reg]

private theorem scaled_offset (off : I32) (valid : ScaledOff off) :
    (BitVec.ofNat 12 (off.val.toNat / 8)).setWidth 64 * 8 = off.bv.signExtend 64 := by
  obtain ⟨nonnegative, aligned, small⟩ := valid
  have natural : (off.val.toNat : Int) = off.val := Int.toNat_of_nonneg nonnegative
  have scaled : off.val.toNat / 8 < 4096 := by omega
  apply sext_eq_of_toInt
  have value : ((BitVec.ofNat 12 (off.val.toNat / 8)).setWidth 64 * 8).toNat = off.val.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt scaled, Nat.mod_eq_of_lt (by omega : off.val.toNat / 8 < 2 ^ 64)]
    change off.val.toNat / 8 * 8 % 2 ^ 64 = off.val.toNat
    omega
  rw [toInt_cond, value]
  split <;> omega

def MoveWord (op : mach.MachOp) (word : BitVec 32) : Prop :=
  ∀ m s, MoveRegsRel m s →
    ∃ inst next, decodeA64 word = some inst ∧ ExecA64 s inst next ∧
      next.pc = s.pc + 4 ∧ next.nzcv = s.nzcv ∧ MoveRegsRel (effOp op m) next

private theorem emit_mem (e : A64Emitter) (load : Bool) (r b : U8) (off : I32)
    (reg : MoveTracked r.val) (base : MoveBase b.val) (scaled : ScaledOff off)
    (room : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, (if load then e.load r b off else e.store r b off) = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ MoveWord (if load then .Load r b off else .Store r b off) w := by
  let imm := BitVec.ofNat 12 (off.val.toNat / 8)
  have addr (m : MState) (s : A64St) (same : MoveRegsRel m s) :
      s.rsp (b.bv.setWidth 5) + imm.setWidth 64 * 8 = m.addr b.val off := by
    rw [base_rel same b base, scaled_offset off scaled]
    rfl
  rcases reg with gpr | fpr
  · have emitted : ∃ e' w, (if load then e.load r b off else e.store r b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStImm load false (r.bv.setWidth 5) (b.bv.setWidth 5) imm) := by
      have hr := gpr.1
      cases load
      · exact store_scaled_spec e r b off (by omega) scaled room
      · exact load_scaled_spec e r b off (by omega) scaled room
    obtain ⟨e', w, run, bytes, decoded⟩ := emitted
    refine ⟨e', w, run, bytes, fun m s same => ⟨_, _, decoded, ExecA64.ldStImm, ?_, ?_, ?_⟩⟩
    · cases load <;> simp [A64St.transfer64, A64St.adv, wz_r5 s r gpr.1]
    · cases load <;> simp [A64St.transfer64, A64St.adv, wz_r5 s r gpr.1]
    · rw [addr m s same]
      cases load
      · exact ⟨same.tracked, same.sp, by
          simp [A64St.transfer64, A64St.adv, effOp, MState.store64, same.mem, reg_rel same gpr]⟩
      · simpa only [A64St.transfer64, A64St.adv, ↓reduceIte, wz_r5 s r gpr.1, same.mem,
          effOp, MState.load64] using update_rel same (.inl gpr) (m.mem.read64 (m.addr b.val off))
  · have emitted : ∃ e' w, (if load then e.load r b off else e.store r b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStImm load true (r.bv.setWidth 5) (b.bv.setWidth 5) imm) := by
      cases load
      · exact store_d_scaled_spec e r b off fpr.1 scaled room
      · exact load_d_scaled_spec e r b off fpr.1 scaled room
    obtain ⟨e', w, run, bytes, decoded⟩ := emitted
    refine ⟨e', w, run, bytes, fun m s same => ⟨_, _, decoded, ExecA64.ldStImmD, ?_, ?_, ?_⟩⟩
    · cases load <;> simp [A64St.transferD, A64St.adv, A64St.wd]
    · cases load <;> simp [A64St.transferD, A64St.adv, A64St.wd]
    · rw [addr m s same]
      cases load
      · exact ⟨same.tracked, same.sp, by
          simp [A64St.transferD, A64St.adv, effOp, MState.store64, same.mem, fp_rel same fpr]⟩
      · simpa only [A64St.transferD, A64St.adv, ↓reduceIte, A64St.wd, d_reg5 r fpr, same.mem,
          effOp, MState.load64] using update_rel same (.inr fpr) (m.mem.read64 (m.addr b.val off))

/-- The follower cannot consume the preceding register move. This includes
calls, unconditional and conditional branches, and tail jumps. -/
def NoMoveFusion : mach.MachOp → Prop
  | .AluRR _ _ _ | .AluRI _ _ _ | .Shift _ _ _ => False
  | _ => True

theorem fuse_mov_at_boundary (e : A64Emitter) (d s : U8) {op : mach.MachOp}
    (boundary : NoMoveFusion op) : A64Emitter.fuse_mov e d s op = ok (false, e) := by
  cases op <;> try contradiction
  all_goals
    simp only [A64Emitter.fuse_mov]
    split <;> first | rfl | (split <;> first | rfl |
      (split <;> first | rfl | (split <;> rfl)))

private theorem move_cannot_fuse {op : mach.MachOp} (fragment : MoveFragment op) :
    NoMoveFusion op := by
  cases op <;> first | exact trivial | contradiction


private theorem emit_move_reg (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Usize) (pb : U32) (d s : U8) (atI : ops.val[i.val]? = some (.MovRR d s))
    (dst : MoveTracked d.val) (src : MoveTracked s.val)
    (following : ∀ next, ops.val[i.val + 1]? = some next →
      e.fuse_mov d s next = ok (false, e))
    (room : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ MoveWord (.MovRR d s) w := by
  rcases dst with dg | df <;> rcases src with sg | sf
  · obtain ⟨w, word, decoded⟩ := mov_reg_spec d s
    obtain ⟨e', written, bytes⟩ := w_spec e w room
    refine ⟨e', w.bv, ?_, bytes, ?_⟩
    · have inside := getSome_lt atI
      obtain ⟨next, add, nextVal⟩ := uadd_ok i 1#usize (by
        have := ops.property
        rw [show (1#usize : Usize).val = 1 from rfl, UScalar.max_USize_eq]
        omega)
      change next.val = i.val + 1 at nextVal
      have noFprD := fpr_lt d dg.1
      have noFprS := fpr_lt s sg.1
      simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ atI, bind_ok, noFprD, noFprS,
        ite_false, add]
      by_cases hasNext : next < ops.len
      · have nextInside : next.val < ops.val.length := hasNext
        have nextOp := List.getElem?_eq_getElem nextInside
        rw [ite_eq_left hasNext, slice_index_ok' ops next _ nextOp, bind_ok,
          following _ (by rwa [← nextVal])]
        simp [word, written]
      · simp [hasNext, word, written]
    · intro m cpu same
      refine ⟨_, _, decoded, ExecA64.logicReg, ?_, ?_, ?_⟩
      · simp [A64St.adv, wz_r5 cpu d dg.1]
      · simp [A64St.adv, wz_r5 cpu d dg.1]
      · rw [ite_eq_right (by decide)]
        have zero : cpu.rz 31 = 0 := by simp [A64St.rz]
        simp only [A64St.adv, wz_r5 cpu d dg.1, shiftReg_zero, reg_rel same sg, zero, effOp]
        have logic : logicOp 1 0 (m.regs s.val) = m.regs s.val := by simp [logicOp]
        rw [logic]
        exact update_rel same (.inl dg) (m.regs s.val)
  · have inst : floatInst (.MovRR d s) = some (.fmovXD (d.bv.setWidth 5) (s.bv.setWidth 5)) := by
      simp [floatInst, fpr_lt d dg.1, a64_fpr_tag s sf]
    obtain ⟨e', w, run, bytes, decoded⟩ := float_emit_op_spec e st ops i pb _ _ atI inst room
    refine ⟨e', w, run, bytes, fun m cpu same => ⟨_, _, decoded, ExecA64.fmovXD,
      by simp [A64St.adv, wz_r5 cpu d dg.1], by simp [A64St.adv, wz_r5 cpu d dg.1], ?_⟩⟩
    simpa only [A64St.adv, wz_r5 cpu d dg.1, fp_rel same sf, effOp] using
      update_rel same (.inl dg) (m.regs s.val)
  · have inst : floatInst (.MovRR d s) = some (.fmovDX (d.bv.setWidth 5) (s.bv.setWidth 5)) := by
      simp [floatInst, a64_fpr_tag d df, fpr_lt s sg.1]
    obtain ⟨e', w, run, bytes, decoded⟩ := float_emit_op_spec e st ops i pb _ _ atI inst room
    refine ⟨e', w, run, bytes, fun m cpu same => ⟨_, _, decoded, ExecA64.fmovDX, rfl, rfl, ?_⟩⟩
    simpa only [A64St.adv, A64St.wd, d_reg5 d df, reg_rel same sg, effOp] using
      update_rel same (.inr df) (m.regs s.val)
  · have inst : floatInst (.MovRR d s) = some (.fmovDD (d.bv.setWidth 5) (s.bv.setWidth 5)) := by
      simp [floatInst, a64_fpr_tag d df, a64_fpr_tag s sf]
    obtain ⟨e', w, run, bytes, decoded⟩ := float_emit_op_spec e st ops i pb _ _ atI inst room
    refine ⟨e', w, run, bytes, fun m cpu same => ⟨_, _, decoded, ExecA64.fmovDD, rfl, rfl, ?_⟩⟩
    simpa only [A64St.adv, A64St.wd, d_reg5 d df, fp_rel same sf, effOp] using
      update_rel same (.inr df) (m.regs s.val)

private theorem emit_one (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Usize) (pb : U32) (op : mach.MachOp) (atI : ops.val[i.val]? = some op)
    (valid : MoveFragment op)
    (following : ∀ d s next, op = .MovRR d s → ops.val[i.val + 1]? = some next →
      e.fuse_mov d s next = ok (false, e))
    (room : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ MoveWord op w := by
  cases op <;> try contradiction
  case MovRR d s => exact emit_move_reg e st ops i pb d s atI valid.1 valid.2 (fun next found => following d s next rfl found) room
  case Load r b off =>
    obtain ⟨e', w, run, bytes, sound⟩ := emit_mem e true r b off valid.1 valid.2.1 valid.2.2 room
    change e.load r b off = ok e' at run
    exact ⟨e', w, by simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ atI, run, bind_ok],
      bytes, sound⟩
  case Store r b off =>
    obtain ⟨e', w, run, bytes, sound⟩ := emit_mem e false r b off valid.1 valid.2.1 valid.2.2 room
    change e.store r b off = ok e' at run
    exact ⟨e', w, by simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ atI, run, bind_ok],
      bytes, sound⟩

/-- The function emitter consumes one operation per move and appends its
verified word. A following instruction, when present, cannot absorb the
last move. -/
theorem emit_move_window {ops : Slice mach.MachOp} {earlier moved tail : List mach.MachOp}
    (embedded : ops.val = earlier ++ moved ++ tail)
    (valid : ∀ (k : Nat) op, moved[k]? = some op → MoveFragment op)
    {i : Usize} {k : Nat} (atIndex : i.val = earlier.length + k)
    (boundary : i.val + 1 = earlier.length + moved.length →
      ∀ next, tail.head? = some next → NoMoveFusion next)
    (inWindow : k < moved.length) (e : A64Emitter) (st : OpsState) (pb : U32)
    (room : e.buf.val.length + 4 ≤ U32.max) :
    ∃ op e' word, moved[k]? = some op ∧
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 word ∧ MoveWord op word := by
  have inMove := List.getElem?_eq_getElem inWindow
  have earlierIndex (p : Nat) : (earlier.length + p) - earlier.length = p := by omega
  have here : ops.val[i.val]? = some moved[k] := by
    rw [embedded, List.append_assoc, atIndex, List.getElem?_append_right (by omega), earlierIndex,
      List.getElem?_append_left inWindow]
    exact inMove
  have safeNext : ∀ op, ops.val[i.val + 1]? = some op → NoMoveFusion op := by
    intro op found
    have adjacent : i.val + 1 = earlier.length + (k + 1) := by omega
    rw [embedded, List.append_assoc, adjacent, List.getElem?_append_right (by omega), earlierIndex] at found
    by_cases inMove : k + 1 < moved.length
    · rw [List.getElem?_append_left inMove] at found
      exact move_cannot_fuse (valid _ _ found)
    · have last : k + 1 = moved.length := by omega
      rw [last, List.getElem?_append_right (by omega), Nat.sub_self] at found
      apply boundary (by omega) op
      cases tail <;> exact found
  obtain ⟨e', word, emitted, bytes, sound⟩ := emit_one e st ops i pb _ here
    (valid _ _ inMove) (fun d s next _ found => fuse_mov_at_boundary e d s (safeNext next found)) room
  exact ⟨_, e', word, inMove, emitted, bytes, sound⟩

/-- At a boundary with a supported ALU successor, the actual emitter either
writes the move alone or consumes the two operations in the deferred-move
phases used by the function layout proof. -/
theorem emit_move_with_successor (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Usize) (pb : U32) (d s : U8) (next : mach.MachOp)
    (atMove : ops.val[i.val]? = some (.MovRR d s)) (atNext : ops.val[i.val + 1]? = some next)
    (dst : A64Tracked d.val) (src : A64Tracked s.val) (nextValid : FragA64 next)
    (room : e.buf.val.length + 20 ≤ U32.max) :
    (e.fuse_mov d s next = ok (false, e) ∧
      ∃ e' word, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
        e'.buf.val = e.buf.val ++ le32 word ∧ MoveWord (.MovRR d s) word) ∨
    (∃ e', e.fuse_mov d s next = ok (true, e') ∧
      encode.aarch64.emit_op e st ops i pb = ok (2#usize, e', st) ∧
      A64Emission (.MovRR d s) e st e st none (some (d, s)) ∧
      A64Emission next e st e' st (some (d, s)) none) := by
  have tracked {r : Nat} (valid : A64Tracked r) : MoveTracked r :=
    valid.imp (fun general => ⟨general.1, general.2.1⟩) id
  have standalone (no : e.fuse_mov d s next = ok (false, e)) :
      e.fuse_mov d s next = ok (false, e) ∧
      ∃ e' word, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
        e'.buf.val = e.buf.val ++ le32 word ∧ MoveWord (.MovRR d s) word := by
    refine ⟨no, emit_move_reg e st ops i pb d s atMove (tracked dst) (tracked src) ?_ (by omega)⟩
    intro op atOp
    rw [atNext] at atOp
    cases atOp
    exact no
  have fpr_no_fuse (r : U8) (valid : A64Fpr r.val) : r ≥ 31#u8 := by
    have := valid.1
    change 31 ≤ r.val
    omega
  rcases dst with dgpr | dfpr
  · rcases src with sgpr | sfpr
    · rcases a64_fuse_mov e d s next dgpr sgpr nextValid room with no | ⟨e', ws, yes, bytes, len, straight, block⟩
      · exact .inl (standalone no)
      · refine .inr ⟨e', yes, a64_emit_fused e e' st ops i pb d s next dgpr sgpr atMove atNext yes, ?_, ?_⟩
        · exact .straight (by trivial) .defer (by decide) (by simp) (by intro _ imm impossible; cases impossible)
        · exact .straight straight (.fused (fun code pc cpu m atCode atPC regs _ =>
            block code pc cpu m atCode atPC regs trivial)) len bytes (by intro impossible; cases impossible)
    · exact .inl (standalone (by simp [A64Emitter.fuse_mov, fpr_no_fuse s sfpr]))
  · exact .inl (standalone (by simp [A64Emitter.fuse_mov, fpr_no_fuse d dfpr]))

/-- The source may advance over the move while the ISA remains at the start
of the fused pair. The layout uses its deferred move to relate these states. -/
theorem fused_move_at_successor {addr : Nat → Nat} {pending : Nat → A64PendingMove}
    {m : MState} {cpu : A64St} {d s : U8} (entry : A64Match addr m cpu)
    (samePC : addr (m.pc + 1) = addr m.pc) (deferred : pending (m.pc + 1) = some (d, s)) :
    A64FusedMatch addr pending ((effOp (.MovRR d s) m).adv) cpu := by
  change cpu.pc = addr (m.pc + 1) ∧ A64RegsAt (pending (m.pc + 1)) ((effOp (.MovRR d s) m).adv) cpu
  refine ⟨entry.1.trans samePC.symm, ?_⟩
  rw [deferred]
  exact ⟨m.adv, entry.2, rfl⟩

private theorem move_words_snoc {ops : List mach.MachOp} {ws : List (BitVec 32)}
    (before : List.Forall₂ MoveWord ops ws) (next : MoveWord op w) :
    List.Forall₂ MoveWord (ops ++ [op]) (ws ++ [w]) := by
  induction before with
  | nil => exact .cons next .nil
  | cons paired _ ih => exact .cons paired ih

private theorem emit_loop (e0 : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp) (pb : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → MoveFragment op)
    (room : e0.buf.val.length + 4 * ops.val.length ≤ U32.max) :
    ∃ e ws, encode.aarch64.emit_ops_loop0 e0 ops pb st 0#usize = ok (e, st) ∧
      e.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧ List.Forall₂ MoveWord ops.val ws := by
  let I (s : A64Emitter × OpsState × Usize) : Prop :=
    s.2.2.val ≤ ops.val.length ∧ s.2.1 = st ∧ ∃ ws,
      s.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      List.Forall₂ MoveWord (ops.val.take s.2.2.val) ws
  let Q (s : A64Emitter × OpsState) : Prop :=
    s.2 = st ∧ ∃ ws, s.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      List.Forall₂ MoveWord ops.val ws
  have loopSpec : WP.spec (encode.aarch64.emit_ops_loop0 e0 ops pb st 0#usize) Q := by
    unfold encode.aarch64.emit_ops_loop0
    apply loop.spec_decr_nat (fun x : A64Emitter × OpsState × Usize => ops.val.length - x.2.2.val) I
    · rintro ⟨e, state, i⟩ h
      obtain ⟨inside, same, ws, bytes, paired⟩ := h
      dsimp only at inside same bytes paired
      subst state
      by_cases next : i < ops.len
      · have index : i.val < ops.val.length := next
        have atI := List.getElem?_eq_getElem index
        have prefixLength := paired.length_eq
        rw [List.length_take, Nat.min_eq_left inside] at prefixLength
        have byteLength : e.buf.val.length = e0.buf.val.length + 4 * i.val := by
          rw [bytes, List.length_append, flat_len, ← prefixLength]
        obtain ⟨e', w, emitted, expanded, word⟩ :=
          emit_one e st ops i pb _ atI (fragment _ _ atI)
            (fun d s _ _ found => fuse_mov_at_boundary e d s (move_cannot_fuse (fragment _ _ found))) (by omega)
        obtain ⟨j, add, atJ⟩ := uadd_ok i 1#usize (by
          have := ops.property
          rw [show (1#usize : Usize).val = 1 from rfl, UScalar.max_USize_eq]
          omega)
        simp only [encode.aarch64.emit_ops_loop0.body, ite_eq_left next, emitted, bind_ok]
        change WP.spec (Aeneas.Std.bind (i + 1#usize) (fun next => ok (cont (e', st, next)))) _
        simp only [add, bind_ok, WP.spec_ok, I]
        change j.val = i.val + 1 at atJ
        refine ⟨⟨by omega, trivial, ws ++ [w], by simp [expanded, bytes], ?_⟩, by omega⟩
        rw [atJ, List.take_succ_eq_append_getElem index]
        exact move_words_snoc paired word
      · have finished : ops.val.length ≤ i.val := Nat.le_of_not_gt next
        simp only [encode.aarch64.emit_ops_loop0.body, ite_eq_right next, WP.spec_ok, Q]
        exact ⟨trivial, ws, bytes, by simpa only [List.take_of_length_le finished] using paired⟩
    · exact ⟨Nat.zero_le _, rfl, [], by simp, .nil⟩
  obtain ⟨⟨e, _⟩, emitted, rfl, ws, bytes, paired⟩ := result_spec_ok loopSpec
  exact ⟨e, ws, emitted, bytes, paired⟩

private theorem run_words {ops : List mach.MachOp} {ws : List (BitVec 32)}
    (paired : List.Forall₂ MoveWord ops ws) {code : List U8} {m : MState} {s : A64St}
    (bytes : CodeAt code s.pc ws) (entry : MoveRegsRel m s) :
    ∃ last, Star (a64LTS code) s [] last ∧ last.pc = s.pc + 4 * ws.length ∧
      last.nzcv = s.nzcv ∧ MoveRegsRel (applyMoveOps m ops) last := by
  induction paired generalizing m s with
  | nil => exact ⟨s, .refl _, by simp, rfl, entry⟩
  | cons word _ ih =>
    obtain ⟨_, middle, decoded, stepped, pc, flags, next⟩ := word m s entry
    have first := star_one (a64_step (codeAt_head bytes) decoded stepped)
    obtain ⟨last, rest, atLast, lastFlags, agreed⟩ := ih (pc ▸ codeAt_tail bytes) next
    exact ⟨last, star_trans0 first rest, by rw [atLast, pc]; simp; omega, lastFlags.trans flags, agreed⟩

/-- The actual AArch64 emitter produces one instruction per local move.
Loads and stores use the scaled immediate forms. Every word is tied to its
decoded transition and the initial/final byte positions. -/
theorem emit_moves (e0 : A64Emitter) (ops : Slice mach.MachOp) (labels : U32) (safepoints : Usize) (pb : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → MoveFragment op)
    (room : e0.buf.val.length + 4 * ops.val.length ≤ U32.max)
    {m : MState} {cpu : A64St} (pc : cpu.pc = e0.buf.val.length) (initial : MoveRegsRel m cpu) :
    ∃ out e cpu', encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧ Star (a64LTS e.buf.val) cpu [] cpu' ∧ cpu'.pc = e0.buf.val.length + 4 * ops.val.length ∧
      cpu'.nzcv = cpu.nzcv ∧ MoveRegsRel (applyMoveOps m ops.val) cpu' := by
  obtain ⟨ls, labelsRun, _⟩ := result_spec_ok (alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new U32) (UScalar.cast .Usize labels) core.num.U32.MAX rfl)
  obtain ⟨sp, safepointsRun, _⟩ := result_spec_ok (alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new U32) safepoints core.num.U32.MAX rfl)
  let st : OpsState :=
    { labels := ls, fix_pos := alloc.vec.Vec.new _, fix_label := alloc.vec.Vec.new _,
      fix_kind := alloc.vec.Vec.new _, sp_pcs := sp, relocs := alloc.vec.Vec.new _,
      func_fixups := alloc.vec.Vec.new _, saved_csr_mask := 0#u8, bad := false }
  obtain ⟨e, ws, emitted, bytes, paired⟩ := emit_loop e0 st ops pb fragment room
  have patch : encode.aarch64.emit_ops_loop1 e st 0#usize =
      ok (e, st.sp_pcs, st.relocs, st.func_fixups, st.bad) := by
    rw [encode.aarch64.emit_ops_loop1, loop.eq_def]
    simp [encode.aarch64.emit_ops_loop1.body, st, alloc.vec.Vec.len, alloc.vec.Vec.new]
  obtain ⟨cpu', trace, last, flags, agreement⟩ :=
    run_words paired ⟨e0.buf.val, [], by simpa using bytes, pc.symm⟩ initial
  refine ⟨⟨st.sp_pcs, st.relocs, st.func_fixups, st.bad⟩, e, cpu', ?_, rfl, trace, ?_, flags, agreement⟩
  · unfold encode.aarch64.emit_ops
    simp only [lift, bind_ok, labelsRun, safepointsRun]
    change Aeneas.Std.bind (encode.aarch64.emit_ops_loop0 e0 ops pb st 0#usize) _ = _
    rw [emitted, bind_ok]
    change Aeneas.Std.bind (encode.aarch64.emit_ops_loop1 e st 0#usize) _ = _
    rw [patch, bind_ok]
    rfl
  · rw [last, pc, paired.length_eq]

end BeamcProofs.Sim.SsaToMach.MachLowerA64Moves
