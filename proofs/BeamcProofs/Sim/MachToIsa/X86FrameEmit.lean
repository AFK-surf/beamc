/- Byte-level emission facts for the x86-64 frame ops of the extracted per-op emitter
`encode.x86_64.emit_op`: `FrameEnter`, `FrameExit`, `Ret` and `GrowStack`
(`crates/beamc-core/src/encode/x86_64.rs`, `emit_op` and `emit_frame_exit`). -/
import BeamcProofs.EncodeX86.DivRem
import BeamcProofs.EncodeX86.MovImm
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace BeamcProofs.X86

open beamc_core BeamcProofs


def rspImmBytes (modrm : Std.U8) (n : Nat) : List Std.U8 :=
  if n ≤ 127 then [72#u8, 131#u8, modrm, ⟨BitVec.ofNat 8 n⟩]
  else [72#u8, 129#u8, modrm] ++ le32 (BitVec.ofNat 32 n)

theorem hcast_i32_val (x : Std.U32) (hx : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I32_numBits_eq]
  apply Int.bmod_eq_of_le <;> omega

theorem hcast_i32_bv (x : Std.U32) : I32.bv (UScalar.hcast .I32 x) = BitVec.ofNat 32 x.val := by
  simp only [UScalar.hcast, IScalarTy.I32_numBits_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  change (BitVec.zeroExtend 32 x.bv).toNat = x.bv.toNat % 2 ^ 32
  simp

theorem alu_digit_rsp_emits (e : Em) (d c : Std.U8) (hrex : rexBytes true d 0#u8 4#u8 false = [72#u8])
    (hm : modrmRR d 4#u8 = c.bv) (x : Std.U32)
    (hx : x.val < 2 ^ 31) (h : e.buf.val.length + 7 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.alu_digit_ri e d 4#u8 (UScalar.hcast .I32 x)) e
      (rspImmBytes c x.val) := by
  unfold encode.x86_64.X86Emitter.alu_digit_ri
  simp only [lift, bind_ok, fits_i8_spec]
  have hv := hcast_i32_val x hx
  have hl : (rexBytes true d 0#u8 4#u8 false).length = 1 := by rw [hrex]; rfl
  by_cases hf : x.val ≤ 127
  · have hfi : fitsI8 (UScalar.hcast .I32 x) := by unfold fitsI8; rw [hv]; omega
    simp only [hfi, decide_true, ite_true]
    refine emits_congr (emits_bind (op_rr1_emits e true 131#u8 d 4#u8 false (by omega))
      (fun e1 he1 => b_emits e1 (IScalar.hcast .U8 (UScalar.hcast .I32 x)) (by rw [he1]; simp; omega))) ?_
    rw [hrex]
    simp only [rspImmBytes, hf, ite_true, List.cons_append, List.nil_append, hm]
    congr 4
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change U8.bv (IScalar.hcast .U8 _) = U8.bv _
    rw [hcast_u8_bv, hcast_i32_bv]
    apply BitVec.eq_of_toNat_eq
    simp
  · have hfi : ¬ fitsI8 (UScalar.hcast .I32 x) := by unfold fitsI8; rw [hv]; omega
    simp only [hfi, decide_false, Bool.false_eq_true, ite_false]
    refine emits_congr (emits_bind (op_rr1_emits e true 129#u8 d 4#u8 false (by omega))
      (fun e1 he1 => put_u32_emits e1 (IScalar.hcast .U32 (UScalar.hcast .I32 x)) (by rw [he1]; simp; omega))) ?_
    rw [hrex, hcast_u32_bv, hcast_i32_bv]
    simp only [rspImmBytes, hf, ite_false, List.cons_append, List.nil_append, hm]
  done


def csrRegN : Nat → Nat
  | 0 => 3 | 1 => 5 | _ => 12

theorem csr_index (k : Std.Usize) (hk : k.val < 3) :
    mach.X86_CSR.index_usize k = ok ⟨BitVec.ofNat 8 (csrRegN k.val)⟩ := by
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  rcases this with h | h | h <;>
    simp [mach.X86_CSR, Array.index_usize, Array.make, h, csrRegN] <;> rfl

theorem bit_test (mask : Std.U8) (n : Nat) (hn : n < 8) :
    ((mask &&& (⟨1#8 <<< n⟩ : Std.U8)) != 0#u8) = mask.val.testBit n := by
  have hv : (mask &&& (⟨1#8 <<< n⟩ : Std.U8)).val = mask.val &&& 2 ^ n := by
    rw [UScalar.val_and]
    congr 1
    show (1#8 <<< n).toNat = 2 ^ n
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.one_shiftLeft]
    interval_cases n <;> rfl
  rw [Nat.and_two_pow] at hv
  cases hb : mask.val.testBit n
  · simp only [hb, Bool.toNat_false, zero_mul] at hv
    simp only [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by rw [hv]; rfl)
  · simp only [hb, Bool.toNat_true, one_mul] at hv
    simp only [bne_iff_ne, ne_eq]
    intro hc
    have := congrArg UScalar.val hc
    rw [hv] at this
    have : (0#u8 : Std.U8).val = 0 := rfl
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega

theorem shl_one (k : Std.Usize) (hk : k.val < 8) :
    (1#u8 <<< k : Result Std.U8) = ok ⟨1#8 <<< k.val⟩ := by
  rw [ushl_u_ok _ _ hk]; rfl

theorem push_reg_emits' (e : Em) (r c : Std.U8)
    (hc : (80#u8 + (r &&& 7#u8) : Result Std.U8) = ok c) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.push_reg e r) e (rexBytes false 0#u8 0#u8 r false ++ [c]) := by
  unfold encode.x86_64.X86Emitter.push_reg
  have hl := rexBytes_length false 0#u8 0#u8 r false
  refine emits_bind (rex_emits e false 0#u8 0#u8 r false (by omega)) (fun e1 he1 => ?_)
  simp only [lift, bind_ok, hc]
  exact b_emits e1 c (by rw [he1]; simp; omega)

theorem pop_reg_emits' (e : Em) (r c : Std.U8)
    (hc : (88#u8 + (r &&& 7#u8) : Result Std.U8) = ok c) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.pop_reg e r) e (rexBytes false 0#u8 0#u8 r false ++ [c]) := by
  unfold encode.x86_64.X86Emitter.pop_reg
  have hl := rexBytes_length false 0#u8 0#u8 r false
  refine emits_bind (rex_emits e false 0#u8 0#u8 r false (by omega)) (fun e1 he1 => ?_)
  simp only [lift, bind_ok, hc]
  exact b_emits e1 c (by rw [he1]; simp; omega)

/-- `PUSH r64` bytes: `50+r`, or `41 50+(r-8)` for `r8`–`r15`. -/
def pushBytes (r : Nat) : List Std.U8 :=
  if r < 8 then [⟨BitVec.ofNat 8 (80 + r)⟩] else [65#u8, ⟨BitVec.ofNat 8 (72 + r)⟩]

/-- `POP r64` bytes: `58+r`, or `41 58+(r-8)`. -/
def popBytes (r : Nat) : List Std.U8 :=
  if r < 8 then [⟨BitVec.ofNat 8 (88 + r)⟩] else [65#u8, ⟨BitVec.ofNat 8 (80 + r)⟩]

/-- The registers `FrameEnter`/`FrameExit`/`GrowStack` push and pop. -/
def StackReg (r : Nat) : Prop := r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 12

theorem push_reg_bytes (e : Em) (r : Std.U8) (n : Nat) (hr : r = ⟨BitVec.ofNat 8 n⟩)
    (hn : StackReg n) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.push_reg e r) e (pushBytes n) := by
  subst hr
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact emits_congr (push_reg_emits' e _ _ rfl h) (by decide)

theorem pop_reg_bytes (e : Em) (r : Std.U8) (n : Nat) (hr : r = ⟨BitVec.ofNat 8 n⟩)
    (hn : StackReg n) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.pop_reg e r) e (popBytes n) := by
  subst hr
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact emits_congr (pop_reg_emits' e _ _ rfl h) (by decide)

theorem csrRegN_stack (n : Nat) : StackReg (csrRegN n) := by
  unfold csrRegN StackReg; split <;> simp

/-- The pushes of `FrameEnter`'s loop from CSR index `n - 1` down to `0`. -/
def csrPushUpTo (m : Nat) : Nat → List Std.U8
  | 0 => []
  | n + 1 => (if m.testBit n then pushBytes (csrRegN n) else []) ++ csrPushUpTo m n

theorem csrPushUpTo_length (m n : Nat) : (csrPushUpTo m n).length ≤ 2 * n := by
  induction n with
  | zero => simp [csrPushUpTo]
  | succ n ih =>
    simp only [csrPushUpTo, List.length_append]
    have : (if m.testBit n then pushBytes (csrRegN n) else []).length ≤ 2 := by
      split <;> simp [pushBytes] <;> split <;> simp
    omega

theorem loop2_eq (e : Em) (mask : Std.U8) (csrs : Array Std.U8 3#usize) (k : Std.Usize) :
    encode.x86_64.emit_op_loop2 e mask csrs k = (do
      let r ← encode.x86_64.emit_op_loop2.body mask csrs e k
      match r with
      | ControlFlow.cont (e1, k1) => encode.x86_64.emit_op_loop2 e1 mask csrs k1
      | ControlFlow.done e1 => ok e1) := by
  conv => lhs; unfold encode.x86_64.emit_op_loop2; rw [loop]
  change Std.bind (encode.x86_64.emit_op_loop2.body mask csrs e k) _ = _
  congr 1
  funext r
  rcases r with ⟨e1, k1⟩ | e1 <;> rfl

theorem loop2_emits (mask : Std.U8) : ∀ (n : Nat) (k : Std.Usize) (e : Em), k.val = n → n ≤ 3 →
    e.buf.val.length + 2 * n ≤ U32.max →
    Emits (encode.x86_64.emit_op_loop2 e mask mach.X86_CSR k) e (csrPushUpTo mask.val n) := by
  intro n
  induction n with
  | zero =>
    intro k e hk _ _
    rw [loop2_eq]
    have : ¬ (k > 0#usize) := by intro hc; have : (0#usize : Std.Usize).val < k.val := hc; omega
    simp only [encode.x86_64.emit_op_loop2.body, this, ite_false, bind_ok, csrPushUpTo]
    exact emits_ok e
  | succ n ih =>
    intro k e hk hn h
    rw [loop2_eq]
    have hpos : k > 0#usize := by show (0#usize : Std.Usize).val < k.val; simp; omega
    obtain ⟨k1, hk1, hv1⟩ := usub_ok k 1#usize (by simp; omega)
    have hv1' : k1.val = n := by simp at hv1; omega
    simp only [encode.x86_64.emit_op_loop2.body, hpos, ite_true, bind_ok, hk1,
      shl_one k1 (by omega), lift, bit_test mask k1.val (by omega), csr_index k1 (by omega), hv1']
    simp only [csrPushUpTo, bit_test mask n (by omega)]
    by_cases hb : mask.val.testBit n
    · simp only [hb, ite_true, bind_ok]
      simp only [Std.bind_assoc, bind_ok]
      refine emits_bind (push_reg_bytes e _ _ rfl (csrRegN_stack n) (by omega)) (fun e1 he1 => ?_)
      exact ih k1 e1 hv1' (by omega) (by rw [he1]; simp [pushBytes]; split <;> simp <;> omega)
    · simp only [hb, ite_false, Bool.false_eq_true, bind_ok, List.nil_append]
      exact ih k1 e hv1' (by omega) (by omega)

theorem csr_len : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := by
  simp [mach.X86_CSR, Array.to_slice, Slice.len, Array.make]

theorem args_len : (Slice.len (Array.to_slice encode.X86_ARGS)).val = 6 := by
  simp [encode.X86_ARGS, Array.to_slice, Slice.len, Array.make]

/-- `X86_ARGS = [rdi, rsi, rdx, rcx, r8, r9]`. -/
def argRegN : Nat → Nat
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 1 | 4 => 8 | _ => 9

theorem argRegN_stack (n : Nat) : StackReg (argRegN n) := by
  unfold argRegN StackReg; split <;> simp

theorem args_index (k : Std.Usize) (hk : k.val < 6) :
    encode.X86_ARGS.index_usize k = ok ⟨BitVec.ofNat 8 (argRegN k.val)⟩ := by
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases this with h | h | h | h | h | h <;>
    simp [encode.X86_ARGS, Array.index_usize, Array.make, h, argRegN] <;> rfl

/-- The pops of `emit_frame_exit`'s loop from CSR index `k` up to `2`. -/
def csrPopFrom (m k : Nat) : List Std.U8 :=
  (List.range' k (3 - k)).flatMap fun i => if m.testBit i then popBytes (csrRegN i) else []

theorem exit_loop_eq (e : Em) (mask : Std.U8) (csrs : Array Std.U8 3#usize) (k : Std.Usize) :
    encode.x86_64.emit_frame_exit_loop e mask csrs k = (do
      let r ← encode.x86_64.emit_frame_exit_loop.body mask csrs e k
      match r with
      | ControlFlow.cont x => encode.x86_64.emit_frame_exit_loop x.1 mask csrs x.2
      | ControlFlow.done e1 => ok e1) := by
  conv => lhs; unfold encode.x86_64.emit_frame_exit_loop; rw [loop]
  change Std.bind (encode.x86_64.emit_frame_exit_loop.body mask csrs e k) _ = _
  congr 1
  funext r
  rcases r with ⟨e1, k1⟩ | e1 <;> rfl

theorem exit_loop_emits (mask : Std.U8) : ∀ (d : Nat) (k : Std.Usize) (e : Em), k.val + d = 3 →
    e.buf.val.length + 2 * d ≤ U32.max →
    Emits (encode.x86_64.emit_frame_exit_loop e mask mach.X86_CSR k) e (csrPopFrom mask.val k.val) := by
  intro d
  induction d with
  | zero =>
    intro k e hk _
    rw [exit_loop_eq]
    have : ¬ (k < Slice.len (Array.to_slice mach.X86_CSR)) := by
      intro hc; have : k.val < (Slice.len (Array.to_slice mach.X86_CSR)).val := hc
      rw [csr_len] at this; omega
    simp only [encode.x86_64.emit_frame_exit_loop.body, lift, bind_ok, this, ite_false]
    have : csrPopFrom mask.val k.val = [] := by simp [csrPopFrom, show 3 - k.val = 0 by omega]
    rw [this]
    exact emits_ok e
  | succ d ih =>
    intro k e hk h
    rw [exit_loop_eq]
    have hlt : k < Slice.len (Array.to_slice mach.X86_CSR) := by
      show k.val < (Slice.len (Array.to_slice mach.X86_CSR)).val
      rw [csr_len]; omega
    obtain ⟨k1, hk1, hv1⟩ := uadd_ok k 1#usize (by have := usize_max_ge; simp; omega)
    have hv1' : k1.val = k.val + 1 := by simp at hv1; omega
    have hsplit : csrPopFrom mask.val k.val =
        (if mask.val.testBit k.val then popBytes (csrRegN k.val) else []) ++
          csrPopFrom mask.val k1.val := by
      simp only [csrPopFrom, hv1', show 3 - k.val = (3 - (k.val + 1)) + 1 by omega,
        List.range'_succ, List.flatMap_cons]
    rw [hsplit]
    simp only [encode.x86_64.emit_frame_exit_loop.body, lift, bind_ok, hlt, ite_true,
      shl_one k (by omega), bit_test mask k.val (by omega), csr_index k (by omega)]
    by_cases hb : mask.val.testBit k.val
    · simp only [hb, ite_true, Std.bind_assoc, bind_ok, hk1]
      refine emits_bind (pop_reg_bytes e _ _ rfl (csrRegN_stack k.val) (by omega)) (fun e1 he1 => ?_)
      exact ih k1 e1 (by omega) (by rw [he1]; simp [popBytes]; split <;> simp <;> omega)
    · simp only [hb, ite_false, Bool.false_eq_true, bind_ok, hk1, List.nil_append]
      exact ih k1 e (by omega) (by omega)

theorem grow0_eq (e : Em) (a : Std.Usize) :
    encode.x86_64.emit_op_loop0 e a = (do
      let r ← encode.x86_64.emit_op_loop0.body e a
      match r with
      | ControlFlow.cont x => encode.x86_64.emit_op_loop0 x.1 x.2
      | ControlFlow.done e1 => ok e1) := by
  conv => lhs; unfold encode.x86_64.emit_op_loop0; rw [loop]
  change Std.bind (encode.x86_64.emit_op_loop0.body e a) _ = _
  congr 1
  funext r
  rcases r with ⟨e1, k1⟩ | e1 <;> rfl

theorem grow1_eq (e : Em) (a : Std.Usize) :
    encode.x86_64.emit_op_loop1 e a = (do
      let r ← encode.x86_64.emit_op_loop1.body e a
      match r with
      | ControlFlow.cont x => encode.x86_64.emit_op_loop1 x.1 x.2
      | ControlFlow.done e1 => ok e1) := by
  conv => lhs; unfold encode.x86_64.emit_op_loop1; rw [loop]
  change Std.bind (encode.x86_64.emit_op_loop1.body e a) _ = _
  congr 1
  funext r
  rcases r with ⟨e1, k1⟩ | e1 <;> rfl

def argPushFrom (a : Nat) : List Std.U8 :=
  (List.range' a (6 - a)).flatMap fun i => pushBytes (argRegN i)

theorem grow0_emits : ∀ (d : Nat) (a : Std.Usize) (e : Em), a.val + d = 6 →
    e.buf.val.length + 2 * d ≤ U32.max →
    Emits (encode.x86_64.emit_op_loop0 e a) e (argPushFrom a.val) := by
  intro d
  induction d with
  | zero =>
    intro a e ha _
    rw [grow0_eq]
    have : ¬ (a < Slice.len (Array.to_slice encode.X86_ARGS)) := by
      intro hc; have : a.val < (Slice.len (Array.to_slice encode.X86_ARGS)).val := hc
      rw [args_len] at this; omega
    simp only [encode.x86_64.emit_op_loop0.body, lift, bind_ok, this, ite_false]
    have : argPushFrom a.val = [] := by simp [argPushFrom, show 6 - a.val = 0 by omega]
    rw [this]
    exact emits_ok e
  | succ d ih =>
    intro a e ha h
    rw [grow0_eq]
    have hlt : a < Slice.len (Array.to_slice encode.X86_ARGS) := by
      show a.val < (Slice.len (Array.to_slice encode.X86_ARGS)).val
      rw [args_len]; omega
    obtain ⟨a1, ha1, hv1⟩ := uadd_ok a 1#usize (by have := usize_max_ge; simp; omega)
    have hv1' : a1.val = a.val + 1 := by simp at hv1; omega
    have hsplit : argPushFrom a.val = pushBytes (argRegN a.val) ++ argPushFrom a1.val := by
      simp only [argPushFrom, hv1', show 6 - a.val = (6 - (a.val + 1)) + 1 by omega,
        List.range'_succ, List.flatMap_cons]
    rw [hsplit]
    simp only [encode.x86_64.emit_op_loop0.body, lift, bind_ok, hlt, ite_true,
      args_index a (by omega), Std.bind_assoc]
    refine emits_bind (push_reg_bytes e _ _ rfl (argRegN_stack a.val) (by omega)) (fun e1 he1 => ?_)
    simp only [ha1, bind_ok]
    exact ih a1 e1 (by omega) (by rw [he1]; simp [pushBytes]; split <;> simp <;> omega)

def argPopUpTo : Nat → List Std.U8
  | 0 => []
  | n + 1 => popBytes (argRegN n) ++ argPopUpTo n

theorem grow1_emits : ∀ (n : Nat) (a : Std.Usize) (e : Em), a.val = n → n ≤ 6 →
    e.buf.val.length + 2 * n ≤ U32.max →
    Emits (encode.x86_64.emit_op_loop1 e a) e (argPopUpTo n) := by
  intro n
  induction n with
  | zero =>
    intro a e ha _ _
    rw [grow1_eq]
    have : ¬ (a > 0#usize) := by intro hc; have : (0#usize : Std.Usize).val < a.val := hc; omega
    simp only [encode.x86_64.emit_op_loop1.body, this, ite_false, bind_ok, argPopUpTo]
    exact emits_ok e
  | succ n ih =>
    intro a e ha hn h
    rw [grow1_eq]
    have hpos : a > 0#usize := by show (0#usize : Std.Usize).val < a.val; simp; omega
    obtain ⟨a1, ha1, hv1⟩ := usub_ok a 1#usize (by simp; omega)
    have hv1' : a1.val = n := by simp at hv1; omega
    simp only [encode.x86_64.emit_op_loop1.body, hpos, ite_true, bind_ok, ha1,
      args_index a1 (by omega), hv1', argPopUpTo, Std.bind_assoc]
    refine emits_bind (pop_reg_bytes e _ _ rfl (argRegN_stack n) (by omega)) (fun e1 he1 => ?_)
    exact ih a1 e1 hv1' (by omega) (by rw [he1]; simp [popBytes]; split <;> simp <;> omega)

theorem store_rsp_r15_emits (e : Em) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.store e encode.x86_64.RSP encode.x86_64.R15
      encode.CTX_OFF_SAVED_SP) e [73#u8, 137#u8, 103#u8, 88#u8] := by
  unfold encode.x86_64.X86Emitter.store encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.RSP, encode.x86_64.R15, encode.CTX_OFF_SAVED_SP, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 4#u8 0#u8 15#u8 false = [73#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 4#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 137#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 he3 =>
    b_emits e3 _ (by rw [he3, he2, he1, hl]; simp; omega))))) ?_
  rw [hl]
  decide

theorem load_rsp_r15_emits (e : Em) (disp : Std.I32) (db : Std.U8)
    (hd : disp = 24#i32 ∧ db = 24#u8 ∨ disp = 88#i32 ∧ db = 88#u8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.load e encode.x86_64.RSP encode.x86_64.R15 disp) e
      [73#u8, 139#u8, 103#u8, db] := by
  have hl : rexBytes true 4#u8 0#u8 15#u8 false = [73#u8] := by decide
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold encode.x86_64.X86Emitter.load encode.x86_64.X86Emitter.op_mem
    simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
      encode.x86_64.RSP, encode.x86_64.R15, fits_i8_spec, ite_true, ite_false]
    refine emits_congr (emits_bind (rex_emits e true 4#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
      emits_bind (opcode1_emits e1 139#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
      emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 he3 =>
      b_emits e3 _ (by rw [he3, he2, he1, hl]; simp; omega))))) ?_
    rw [hl]
    decide

/-- `mov esi, imm32` (`BE id`) for the frame size of `GrowStack`. -/
theorem mov_ri_rsi_emits (e : Em) (frame : Std.U32) (h : e.buf.val.length + 5 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.mov_ri e encode.x86_64.RSI (UScalar.cast .U64 frame)) e
      ([190#u8] ++ le32 (BitVec.ofNat 32 frame.val)) := by
  have hle : UScalar.cast .U64 frame ≤ 4294967295#u64 := by
    show (UScalar.cast .U64 frame).val ≤ (4294967295#u64 : Std.U64).val
    have := frame.hBounds
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    simp at this ⊢
    omega
  have hr : rexBytes false 0#u8 0#u8 6#u8 false = [] := by decide
  unfold encode.x86_64.X86Emitter.mov_ri
  simp only [hle, ite_true, lift, bind_ok, encode.x86_64.RSI]
  obtain ⟨e1, h1, he1⟩ := rex_emits e false 0#u8 0#u8 6#u8 false (by omega)
  rw [hr, List.append_nil] at he1
  rw [h1, bind_ok, show (184#u8 + (6#u8 &&& 7#u8) : Result Std.U8) = ok 190#u8 from rfl, bind_ok]
  obtain ⟨e3, h3, he3⟩ := emits_bind (b_emits e1 190#u8 (by rw [he1]; omega)) (fun e2 he2 =>
    put_u32_emits e2 (UScalar.cast .U32 (UScalar.cast .U64 frame)) (by rw [he2, he1]; simp; omega))
  refine ⟨e3, h3, ?_⟩
  rw [he3, he1]
  congr 3

theorem alu_sub_rsp_emits (e : Em) (x : Std.U32) (hx : x.val < 2 ^ 31)
    (h : e.buf.val.length + 7 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.alu_ri e .Sub encode.x86_64.RSP (UScalar.hcast .I32 x)) e
      (rspImmBytes 236#u8 x.val) := by
  have he : encode.x86_64.X86Emitter.alu_ri e .Sub encode.x86_64.RSP (UScalar.hcast .I32 x) =
      encode.x86_64.X86Emitter.alu_digit_ri e 5#u8 4#u8 (UScalar.hcast .I32 x) := by
    simp (config := {decide := true}) [encode.x86_64.X86Emitter.alu_ri, encode.x86_64.RSP]
  rw [he]
  exact alu_digit_rsp_emits e 5#u8 236#u8 (by decide) (by decide) x hx h

theorem alu_add_rsp_emits (e : Em) (x : Std.U32) (hx : x.val < 2 ^ 31)
    (h : e.buf.val.length + 7 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.alu_ri e .Add encode.x86_64.RSP (UScalar.hcast .I32 x)) e
      (rspImmBytes 196#u8 x.val) := by
  have he : encode.x86_64.X86Emitter.alu_ri e .Add encode.x86_64.RSP (UScalar.hcast .I32 x) =
      encode.x86_64.X86Emitter.alu_digit_ri e 0#u8 4#u8 (UScalar.hcast .I32 x) := by
    simp (config := {decide := true}) [encode.x86_64.X86Emitter.alu_ri, encode.x86_64.RSP]
  rw [he]
  exact alu_digit_rsp_emits e 0#u8 196#u8 (by decide) (by decide) x hx h

theorem eight_i32 : (8#i32 : Std.I32) = UScalar.hcast .I32 (8#u32 : Std.U32) := by
  apply IScalar.eq_of_val_eq
  rw [hcast_i32_val _ (by decide)]
  rfl

/-- `mov rdi, r15` (`REX.W 89 /r`). -/
theorem mov_rdi_r15_emits (e : Em) (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.mov_rr e encode.x86_64.RDI encode.x86_64.R15) e
      [76#u8, 137#u8, 255#u8] := by
  simp only [encode.x86_64.RDI, encode.x86_64.R15]
  refine emits_congr (mov_rr_emits e 7#u8 15#u8 h) ?_
  have h1 : rexBytes true 15#u8 0#u8 7#u8 false = [76#u8] := by decide
  have h2 : modrmRR 15#u8 7#u8 = 255#8 := by decide
  rw [h1, h2]
  rfl

end BeamcProofs.X86


namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 Result

/-! ## Byte functions of the four frame ops -/

/-- The CSRs (`mach::X86_CSR = [rbx, rbp, r12]`) selected by bits 0–2 of `saved_csr_mask`, in
ascending CSR slot order. -/
def x86CsrSaved (m : Nat) : List Nat :=
  (if m.testBit 0 then [3] else []) ++ (if m.testBit 1 then [5] else []) ++
    (if m.testBit 2 then [12] else [])

/-- `frame.saturating_sub(mask.count_ones() * 8)`: the `sub`/`add rsp` immediate. -/
def frameRem (frame m : Nat) : Nat := frame - 8 * (x86CsrSaved m).length

/-- `FrameEnter frame`: nothing when `frame = 0`; otherwise `push` of each saved CSR in
descending CSR order, then `sub rsp, rem` when `rem ≠ 0`. -/
def frameEnterBytes (frame m : Nat) : List Std.U8 :=
  if frame = 0 then [] else
    (x86CsrSaved m).reverse.flatMap pushBytes ++
      (if frameRem frame m = 0 then [] else rspImmBytes 236#u8 (frameRem frame m))

/-- `FrameExit frame` (`emit_frame_exit`): nothing when `frame = 0`; otherwise `add rsp, rem`
when `rem ≠ 0`, then `pop` of each saved CSR in ascending CSR order. -/
def frameExitBytes (frame m : Nat) : List Std.U8 :=
  if frame = 0 then [] else
    (if frameRem frame m = 0 then [] else rspImmBytes 196#u8 (frameRem frame m)) ++
      (x86CsrSaved m).flatMap popBytes

/-- `Ret`: `C3`. -/
def retBytes : List Std.U8 := [195#u8]

/-- `GrowStack frame` up to (not including) the call: `mov [r15+88], rsp; mov rsp, [r15+24];
push rdi; push rsi; push rdx; push rcx; push r8; push r9; sub rsp, 8; mov rdi, r15;
mov esi, frame`. -/
def growPrefixBytes (frame : Nat) : List Std.U8 :=
  [73#u8, 137#u8, 103#u8, 88#u8, 73#u8, 139#u8, 103#u8, 24#u8] ++
    [7, 6, 2, 1, 8, 9].flatMap pushBytes ++
    [72#u8, 131#u8, 236#u8, 8#u8, 76#u8, 137#u8, 255#u8, 190#u8] ++ le32 (BitVec.ofNat 32 frame)

/-- `call rel32` (`E8 d`); the emitter writes `d = 0` and a `RelocReq::GrowStack` at its
offset. -/
def growCallBytes (d : BitVec 32) : List Std.U8 := [232#u8] ++ le32 d

/-- After the call: `add rsp, 8; pop r9; pop r8; pop rcx; pop rdx; pop rsi; pop rdi;
mov rsp, [r15+88]`. -/
def growSuffixBytes : List Std.U8 :=
  [72#u8, 131#u8, 196#u8, 8#u8] ++ [9, 8, 1, 2, 6, 7].flatMap popBytes ++
    [73#u8, 139#u8, 103#u8, 88#u8]

def growStackBytes (frame : Nat) : List Std.U8 :=
  growPrefixBytes frame ++ growCallBytes 0 ++ growSuffixBytes

theorem growPrefixBytes_length (frame : Nat) : (growPrefixBytes frame).length = 28 := by
  simp [growPrefixBytes, pushBytes, le32]

/-! ## Emission -/

theorem csrPushUpTo_three (m : Nat) : csrPushUpTo m 3 = (x86CsrSaved m).reverse.flatMap pushBytes := by
  simp only [csrPushUpTo, x86CsrSaved]
  cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;> rfl

theorem csrPopFrom_zero (m : Nat) : csrPopFrom m 0 = (x86CsrSaved m).flatMap popBytes := by
  simp only [csrPopFrom, x86CsrSaved]
  cases h0 : m.testBit 0 <;> cases h1 : m.testBit 1 <;> cases h2 : m.testBit 2 <;>
    simp [List.range', csrRegN, h0, h1, h2]

theorem count_ones_spec (mask : Std.U8) (hm : mask.val < 8) :
    core.num.U8.count_ones mask = ok ⟨BitVec.ofNat 32 (x86CsrSaved mask.val).length⟩ := by
  unfold core.num.U8.count_ones
  have hb : mask.bv = BitVec.ofNat 8 mask.val := by
    apply BitVec.eq_of_toNat_eq
    show mask.bv.toNat = (BitVec.ofNat 8 mask.bv.toNat).toNat
    simp
  rw [hb]
  generalize mask.val = n at hm ⊢
  interval_cases n <;> rfl

theorem u32_mk_val (n : Nat) : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n % 2 ^ 32 := by
  show (BitVec.ofNat 32 n).toNat = _
  simp

theorem u32_lt (x : Std.U32) : x.val < 2 ^ 32 := x.bv.isLt

theorem x86_csrSaved_length (m : Nat) : (x86CsrSaved m).length ≤ 3 := by
  simp only [x86CsrSaved]; split <;> split <;> split <;> simp

/-- `FrameEnter frame` appends exactly `frameEnterBytes frame mask`. -/
theorem x86_emit_frameEnter (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb frame : Std.U32) (hop : ops.val[i.val]? = some (.FrameEnter frame))
    (hm : st.saved_csr_mask.val < 8) (hf : frame.val < 2 ^ 31)
    (h : e.buf.val.length + 13 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ frameEnterBytes frame.val st.saved_csr_mask.val := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only []
  by_cases hf0 : frame.val = 0
  · have : (frame != 0#u32) = false := by
      have : frame = 0#u32 := UScalar.eq_of_val_eq (by rw [hf0]; rfl)
      rw [this]; rfl
    simp only [this, Bool.false_eq_true, ite_false]
    exact ⟨e, rfl, by simp [frameEnterBytes, hf0]⟩
  · have : (frame != 0#u32) = true := by
      apply bne_iff_ne.mpr; intro hc; apply hf0; rw [hc]; rfl
    simp only [this, ite_true, lift, bind_ok]
    have hk : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := csr_len
    obtain ⟨e1, he1, hb1⟩ := loop2_emits st.saved_csr_mask 3 _ e hk (by omega) (by omega)
    rw [he1, bind_ok, count_ones_spec _ hm, bind_ok]
    have hN := x86_csrSaved_length st.saved_csr_mask.val
    obtain ⟨z, hz, hzv⟩ := umul_ok (⟨BitVec.ofNat 32 (x86CsrSaved st.saved_csr_mask.val).length⟩ : Std.U32)
      8#u32 (by rw [u32_mk_val, Nat.mod_eq_of_lt (by omega)]
                simp only [UScalar.max_UScalarTy_U32_eq, u32_max_eq]; simp; omega)
    rw [hz, bind_ok]
    have hzv' : z.val = 8 * (x86CsrSaved st.saved_csr_mask.val).length := by
      rw [hzv, u32_mk_val, Nat.mod_eq_of_lt (by omega)]; simp; ring
    have hpl := csrPushUpTo_length st.saved_csr_mask.val 3
    set rem := core.num.U32.saturating_sub frame z with hrem
    have hremv : rem.val = frameRem frame.val st.saved_csr_mask.val := by
      rw [hrem]
      simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, frameRem, ← hzv']
      show (BitVec.ofNat 32 (max 0 (frame.val - z.val))).toNat = _
      have := u32_lt frame
      simp only [BitVec.toNat_ofNat]
      omega
    by_cases hr0 : rem.val = 0
    · have : (rem != 0#u32) = false := by
        have : rem = 0#u32 := UScalar.eq_of_val_eq (by rw [hr0]; rfl)
        rw [this]; rfl
      simp only [this, Bool.false_eq_true, ite_false]
      refine ⟨e1, rfl, ?_⟩
      rw [hb1, csrPushUpTo_three]
      simp [frameEnterBytes, hf0, ← hremv, hr0]
    · have : (rem != 0#u32) = true := by
        apply bne_iff_ne.mpr; intro hc; apply hr0; rw [hc]; rfl
      simp only [this, ite_true]
      obtain ⟨e2, he2, hb2⟩ := alu_sub_rsp_emits e1 rem (by rw [hremv, frameRem]; omega)
        (by rw [hb1]; simp; omega)
      rw [he2, bind_ok]
      refine ⟨e2, rfl, ?_⟩
      rw [hb2, hb1, csrPushUpTo_three, hremv]
      simp [frameEnterBytes, hf0, ← hremv, hr0]

/-- `emit_frame_exit e frame mask` appends exactly `frameExitBytes frame mask`. -/
theorem emit_frame_exit_emits (e : Em) (frame : Std.U32) (mask : Std.U8)
    (hm : mask.val < 8) (hf : frame.val < 2 ^ 31) (h : e.buf.val.length + 13 ≤ U32.max) :
    Emits (encode.x86_64.emit_frame_exit e frame mask) e (frameExitBytes frame.val mask.val) := by
  unfold encode.x86_64.emit_frame_exit
  by_cases hf0 : frame.val = 0
  · have : (frame != 0#u32) = false := by
      have : frame = 0#u32 := UScalar.eq_of_val_eq (by rw [hf0]; rfl)
      rw [this]; rfl
    simp only [this, Bool.false_eq_true, ite_false]
    exact emits_congr (emits_ok e) (by simp [frameExitBytes, hf0])
  · have : (frame != 0#u32) = true := by
      apply bne_iff_ne.mpr; intro hc; apply hf0; rw [hc]; rfl
    simp only [this, ite_true, lift, bind_ok, count_ones_spec _ hm]
    have hN := x86_csrSaved_length mask.val
    obtain ⟨z, hz, hzv⟩ := umul_ok (⟨BitVec.ofNat 32 (x86CsrSaved mask.val).length⟩ : Std.U32)
      8#u32 (by rw [u32_mk_val, Nat.mod_eq_of_lt (by omega)]
                simp only [UScalar.max_UScalarTy_U32_eq, u32_max_eq]; simp; omega)
    rw [hz, bind_ok]
    have hzv' : z.val = 8 * (x86CsrSaved mask.val).length := by
      rw [hzv, u32_mk_val, Nat.mod_eq_of_lt (by omega)]; simp; ring
    set rem := core.num.U32.saturating_sub frame z with hrem
    have hremv : rem.val = frameRem frame.val mask.val := by
      rw [hrem]
      simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, frameRem, ← hzv']
      show (BitVec.ofNat 32 (max 0 (frame.val - z.val))).toNat = _
      have := u32_lt frame
      simp only [BitVec.toNat_ofNat]
      omega
    have hk : (0#usize : Std.Usize).val + 3 = 3 := rfl
    have hpl : (csrPopFrom mask.val 0).length ≤ 6 := by
      rw [csrPopFrom_zero]
      simp only [x86CsrSaved]; split <;> split <;> split <;> simp [popBytes]
    by_cases hr0 : rem.val = 0
    · have : (rem != 0#u32) = false := by
        have : rem = 0#u32 := UScalar.eq_of_val_eq (by rw [hr0]; rfl)
        rw [this]; rfl
      simp only [this, Bool.false_eq_true, ite_false, bind_ok]
      refine emits_congr (exit_loop_emits mask 3 0#usize e hk (by omega)) ?_
      rw [show (0#usize : Std.Usize).val = 0 from rfl, csrPopFrom_zero]
      simp [frameExitBytes, hf0, ← hremv, hr0]
    · have : (rem != 0#u32) = true := by
        apply bne_iff_ne.mpr; intro hc; apply hr0; rw [hc]; rfl
      simp only [this, ite_true]
      refine emits_congr (emits_bind (alu_add_rsp_emits e rem (by rw [hremv, frameRem]; omega) (by omega))
        (fun e1 he1 => exit_loop_emits mask 3 0#usize e1 hk
          (by rw [he1]; simp [rspImmBytes]; split <;> simp [le32] <;> omega))) ?_
      rw [show (0#usize : Std.Usize).val = 0 from rfl, csrPopFrom_zero, hremv]
      simp [frameExitBytes, hf0, ← hremv, hr0]

/-- `FrameExit frame` appends exactly `frameExitBytes frame mask`. -/
theorem x86_emit_frameExit (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb frame : Std.U32) (hop : ops.val[i.val]? = some (.FrameExit frame))
    (hm : st.saved_csr_mask.val < 8) (hf : frame.val < 2 ^ 31)
    (h : e.buf.val.length + 13 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ frameExitBytes frame.val st.saved_csr_mask.val := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := emit_frame_exit_emits e frame st.saved_csr_mask hm hf h
  simp only []
  rw [he1, bind_ok]
  exact ⟨e1, rfl, hb1⟩

/-- `Ret` appends `C3`. -/
theorem x86_emit_ret (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (hop : ops.val[i.val]? = some .Ret)
    (h : e.buf.val.length + 1 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ retBytes := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := (ret_spec e h).1
  simp only []
  rw [he1, bind_ok]
  exact ⟨e1, rfl, hb1⟩

theorem argPushFrom_zero : argPushFrom 0 = [7, 6, 2, 1, 8, 9].flatMap pushBytes := rfl
theorem argPopUpTo_six : argPopUpTo 6 = [9, 8, 1, 2, 6, 7].flatMap popBytes := rfl

/-- `GrowStack frame` appends exactly `growStackBytes frame` (rel32 placeholder `0` at offset
29 of the expansion) and records `RelocReq::GrowStack` at that offset. -/
theorem x86_emit_growStack (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb frame : Std.U32) (hop : ops.val[i.val]? = some (.GrowStack frame))
    (h : e.buf.val.length + 53 ≤ U32.max) (hr : st.relocs.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (pos : Std.U32) (relocs' : alloc.vec.Vec encode.x86_64.RelocReq), encode.x86_64.emit_op e st ops i pb =
        ok (1#usize, e', { st with relocs := relocs' }) ∧
      relocs'.val = st.relocs.val ++ [.GrowStack pos] ∧
      pos.val = e.buf.val.length + (growPrefixBytes frame.val).length + 1 ∧
      e'.buf.val = e.buf.val ++ growStackBytes frame.val := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨e1, h1, b1⟩ := store_rsp_r15_emits e (by omega)
  rw [h1, bind_ok]
  obtain ⟨e2, h2, b2⟩ := load_rsp_r15_emits e1 encode.CTX_OFF_SCHED_OS_SP 24#u8
    (.inl ⟨by simp [encode.CTX_OFF_SCHED_OS_SP], rfl⟩) (by rw [b1]; simp; omega)
  rw [h2, bind_ok]
  obtain ⟨e3, h3, b3⟩ := grow0_emits 6 0#usize e2 rfl (by rw [b2, b1]; simp; omega)
  rw [h3, bind_ok, eight_i32]
  have l3 : (argPushFrom (0#usize : Std.Usize).val).length = 8 := by decide
  obtain ⟨e4, h4, b4⟩ := alu_sub_rsp_emits e3 8#u32 (by decide)
    (by rw [b3, b2, b1]; simp only [List.length_append, l3]; simp; omega)
  rw [h4, bind_ok]
  have l4 : (rspImmBytes 236#u8 (8#u32 : Std.U32).val) = [72#u8, 131#u8, 236#u8, 8#u8] := by
    decide
  rw [l4] at b4
  obtain ⟨e5, h5, b5⟩ := mov_rdi_r15_emits e4
    (by rw [b4, b3, b2, b1]; simp only [List.length_append, l3]; simp; omega)
  rw [h5, bind_ok]
  obtain ⟨e6, h6, b6⟩ := mov_ri_rsi_emits e5 frame
    (by rw [b5, b4, b3, b2, b1]; simp only [List.length_append, l3]; simp; omega)
  rw [h6, bind_ok]
  obtain ⟨p, e7, h7, hp, b7, -⟩ := call32_spec e6
    (by rw [b6, b5, b4, b3, b2, b1]; simp only [List.length_append, l3]; simp [le32]; omega)
  simp only [h7, bind_ok]
  have hl6 : e6.buf.val.length = e.buf.val.length + 28 := by
    rw [b6, b5, b4, b3, b2, b1]; simp only [List.length_append, l3]; simp [le32]
  have hpos : (UScalar.cast .U32 p).val = e.buf.val.length + 29 := by
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.U32_numBits_eq, hp, hl6]
    have : e.buf.val.length + 29 < 2 ^ 32 := by rw [u32_max_eq] at h; omega
    exact Nat.mod_eq_of_lt this
  obtain ⟨e8, h8, b8⟩ := alu_add_rsp_emits e7 8#u32 (by decide)
    (by rw [b7]; simp [le32, hl6]; rw [u32_max_eq] at h ⊢; omega)
  have l8 : (rspImmBytes 196#u8 (8#u32 : Std.U32).val) = [72#u8, 131#u8, 196#u8, 8#u8] := by
    decide
  rw [l8] at b8
  have ha : (Slice.len (Array.to_slice encode.X86_ARGS)).val = 6 := args_len
  obtain ⟨e9, h9, b9⟩ := grow1_emits 6 _ e8 ha (by omega)
    (by rw [b8, b7]; simp [le32, hl6]; rw [u32_max_eq] at h ⊢; omega)
  obtain ⟨e10, h10, b10⟩ := load_rsp_r15_emits e9 encode.CTX_OFF_SAVED_SP 88#u8
    (.inr ⟨by simp [encode.CTX_OFF_SAVED_SP], rfl⟩)
    (by rw [b9, b8, b7]; simp [le32, argPopUpTo_six, popBytes, hl6]; rw [u32_max_eq] at h ⊢; omega)
  refine ⟨e10, UScalar.cast .U32 p,
    alloc.vec.Vec.from (st.relocs.val ++ [.GrowStack (UScalar.cast .U32 p)])
      (vec_len_ok _ (by simpa using hr)), ?_, by simp [alloc.vec.Vec.from_val], by rw [hpos, growPrefixBytes_length], ?_⟩
  · show Std.bind
      (alloc.vec.Vec.push st.relocs (encode.x86_64.RelocReq.GrowStack (UScalar.cast .U32 p)))
      (fun v => Std.bind (encode.x86_64.X86Emitter.alu_ri e7 mach.AluOp.Add encode.x86_64.RSP
        (UScalar.hcast .I32 8#u32)) (fun e8 => Std.bind
      (encode.x86_64.emit_op_loop1 e8 (Slice.len (Array.to_slice encode.X86_ARGS))) (fun e9 =>
      Std.bind (encode.x86_64.X86Emitter.load e9 encode.x86_64.RSP encode.x86_64.R15
        encode.CTX_OFF_SAVED_SP) (fun e10 =>
      ok (1#usize, e10, { st with relocs := v }))))) = _
    rw [push_ok _ _ hr, bind_ok, h8, bind_ok, h9, bind_ok, h10, bind_ok]
  · rw [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, argPopUpTo_six,
      show (0#usize : Std.Usize).val = 0 from rfl, argPushFrom_zero]
    simp only [growStackBytes, growPrefixBytes, growCallBytes, growSuffixBytes, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

end BeamcProofs.Sim
