/-
  Proofs about the Aeneas-extracted V1 frontend (`beamc_core::beam`), directly against the
  generated definitions in `BeamcCore/Beam/Funs.lean`.
-/
import BeamcCore.Beam.Funs
open Aeneas Aeneas.Std Result
set_option maxHeartbeats 3000000

namespace beamc_core

/-! ## Models of `alloc::string::String` never fail -/

@[step]
theorem string_push.spec (s : String) (c : Char) :
    alloc.string.String.push s c ⦃ (r : String) => r = s.push c ⦄ := by
  simp [alloc.string.String.push]

@[step]
theorem string_push_str.spec (s : String) (t : Str) :
    alloc.string.String.push_str s t ⦃ (r : String) => r = s ++ strText t ⦄ := by
  simp [alloc.string.String.push_str]

@[step]
theorem string_from_str.spec (t : Str) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from t ⦃ (r : String) => r = strText t ⦄ := by
  simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]

@[step]
theorem CompileError.new.spec (stage : Str) (message : String) :
    CompileError.new stage message ⦃ (e : CompileError) => e = { stage, message } ⦄ := by
  simp [CompileError.new]

namespace beam.reader

@[step]
theorem digit_char.spec (d : U8) : digit_char d ⦃ (_ : Char) => True ⦄ := by
  unfold digit_char
  split <;> simp

theorem pow10_step (x n : Nat) (hn : n < 20) (h : x < 10 ^ (20 - n)) :
    x / 10 < 10 ^ (20 - (n + 1)) := by
  have : 20 - n = (20 - (n + 1)) + 1 := by omega
  rw [this, Nat.pow_succ] at h
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- The digit loop of `push_u64` writes at most 20 digits (`u64::MAX < 10^20`). -/
@[step]
theorem push_u64_loop0.spec (digits : Array U8 20#usize) (n : Usize) (x : U64)
    (hn : n.val ≤ 20) (hx : x.val < 10 ^ (20 - n.val)) :
    push_u64_loop0 digits n x ⦃ (_ : Array U8 20#usize) (m : Usize) => m.val ≤ 20 ⦄ := by
  unfold push_u64_loop0
  split
  · have hn' : n.val < 20 := by
      rcases Nat.lt_or_ge n.val 20 with h | h
      · exact h
      · exfalso
        have : 20 - n.val = 0 := by omega
        rw [this] at hx
        have : (0 : Nat) < x.val := by scalar_tac
        omega
    step*
    · have := pow10_step x.val n.val hn' hx
      scalar_tac
  · simp; scalar_tac
termination_by 20 - n.val
decreasing_by scalar_decr_tac

@[step]
theorem push_u64_loop1.spec (s : String) (digits : Array U8 20#usize) (n : Usize)
    (hn : n.val ≤ 20) :
    push_u64_loop1 s digits n ⦃ (_ : String) => True ⦄ := by
  unfold push_u64_loop1
  split
  · step*
  · simp
termination_by n.val
decreasing_by scalar_decr_tac

/-- `push_u64` (decimal rendering used in error messages) never panics. -/
@[step]
theorem push_u64.spec (s : String) (v : U64) : push_u64 s v ⦃ (_ : String) => True ⦄ := by
  unfold push_u64
  split
  · step*
  · have hv : v.val < 10 ^ (20 - 0) := by
      have := v.hBounds
      scalar_tac
    step*

/-- Building a decoder error never panics. -/
@[step]
theorem rd_err.spec (msg : Str) (at_ : Usize) : rd_err msg at_ ⦃ (_ : CompileError) => True ⦄ := by
  unfold rd_err
  step*

/-! ## `Reader`: cursor safety and exact big-endian decoding -/

/-- The cursor invariant: the position never exceeds the slice. -/
def Wf (r : Reader) : Prop := r.pos.val ≤ r.data.length

theorem new_wf (data : Slice U8) : Reader.new data ⦃ (r : Reader) => Wf r ∧ r.data = data ∧ r.pos.val = 0 ⦄ := by
  simp [Reader.new, Wf]

@[step]
theorem Reader.remaining.spec (r : Reader) (h : Wf r) :
    Reader.remaining r ⦃ (k : Usize) => k.val = r.data.length - r.pos.val ⦄ := by
  unfold Reader.remaining Wf at *
  step*

@[step]
theorem Reader.at_end.spec (r : Reader) :
    Reader.at_end r ⦃ (b : Bool) => b = decide (r.data.length ≤ r.pos.val) ⦄ := by
  unfold Reader.at_end
  simp

/-- **`Reader::u8`** never panics on any input (even an ill-formed cursor): either it returns
the byte at the cursor and advances by exactly one, or it returns `Err` and leaves the reader
unchanged (exactly when the cursor is at or past the end). -/
@[step]
theorem Reader.u8.spec (self : Reader) :
    Reader.u8 self ⦃ (res : core.result.Result U8 CompileError) (r' : Reader) =>
      r'.data = self.data ∧
      ((res = .Ok self.data.val[self.pos.val]! ∧ self.pos.val < self.data.length ∧
          r'.pos.val = self.pos.val + 1) ∨
       (∃ e, res = .Err e ∧ r' = self ∧ self.data.length ≤ self.pos.val)) ⦄ := by
  unfold Reader.u8
  dsimp only
  split
  · step*
  · step*
    have hlt : self.pos.val < self.data.length := by scalar_tac
    left
    refine ⟨?_, hlt, i1_post⟩
    rw [b_post, getElem!_pos self.data.val self.pos.val hlt]

theorem u32_size_eq : U32.size = 4294967296 := by
  simp [U32.size, U32.numBits]

/-- `(a << 8) | b` on `u32` with byte-sized operands is `a * 256 + b`. -/
theorem or_shl8 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    ((a <<< 8) % U32.size) ||| b = a * 256 + b := by
  have hs : a <<< 8 = a * 256 := by rw [Nat.shiftLeft_eq]
  have hlt : a <<< 8 < U32.size := by rw [hs, u32_size_eq]; omega
  have h2 := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show b < 2 ^ 8 by omega) a
  rw [Nat.mod_eq_of_lt hlt, ← h2, hs]

/-- `(a << 16) | b` on `u32` with 16-bit operands is `a * 65536 + b`. -/
theorem or_shl16 (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    ((a <<< 16) % U32.size) ||| b = a * 65536 + b := by
  have hs : a <<< 16 = a * 65536 := by rw [Nat.shiftLeft_eq]
  have hlt : a <<< 16 < U32.size := by rw [hs, u32_size_eq]; omega
  have h2 := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (show b < 2 ^ 16 by omega) a
  rw [Nat.mod_eq_of_lt hlt, ← h2, hs]

/-- **`Reader::u16`** (big-endian) never panics; on success it consumed exactly two bytes
and returns `b0 * 2^8 + b1`. -/
@[step]
theorem Reader.u16.spec (self : Reader) :
    Reader.u16 self ⦃ (res : core.result.Result U32 CompileError) (r' : Reader) =>
      r'.data = self.data ∧ self.pos.val ≤ r'.pos.val ∧ (Wf self → Wf r') ∧
      ((∃ v, res = .Ok v ∧ self.pos.val + 2 ≤ self.data.length ∧
          r'.pos.val = self.pos.val + 2 ∧
          v.val = self.data.val[self.pos.val]!.val * 256 + self.data.val[self.pos.val + 1]!.val) ∨
       (∃ e, res = .Err e)) ⦄ := by
  unfold Reader.u16
  step as ⟨res0, r1, hd1, h1⟩
  rcases h1 with ⟨rfl, hlt0, hp1⟩ | ⟨e, rfl, rfl, hle0⟩
  · step*
    · rcases r1_post1 with ⟨rfl, hlt1, hp2⟩ | ⟨e, rfl, rfl, hle1⟩
      · simp only [cf_post, cf1_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        subst_vars
        rw [hd1] at hlt1 r1_post
        refine ⟨r1_post, by omega, fun _ => by unfold Wf; rw [r1_post]; omega,
          Or.inl ⟨_, rfl, by omega, by omega, ?_⟩⟩
        rw [i1_post, UScalar.val_or, i_post, U8.cast_U32_val_eq, U8.cast_U32_val_eq,
          or_shl8 _ _ (by scalar_tac) (by scalar_tac), hd1, hp1]
      · simp_all
    · rcases r1_post1 with ⟨rfl, hlt1, hp2⟩ | ⟨e, rfl, rfl, hle1⟩
      · simp_all
      · exact ⟨hd1, by omega, fun _ => by unfold Wf; rw [hd1]; omega, Or.inr ⟨_, r2_post⟩⟩
  · step*
    trace_state

/-- **`Reader::u32`** (big-endian) never panics; on success it consumed exactly four bytes
and returns `b0 * 2^24 + b1 * 2^16 + b2 * 2^8 + b3`. -/
@[step]
theorem Reader.u32.spec (self : Reader) :
    Reader.u32 self ⦃ (res : core.result.Result U32 CompileError) (r' : Reader) =>
      r'.data = self.data ∧ self.pos.val ≤ r'.pos.val ∧ (Wf self → Wf r') ∧
      ((∃ v, res = .Ok v ∧ self.pos.val + 4 ≤ self.data.length ∧
          r'.pos.val = self.pos.val + 4 ∧
          v.val = self.data.val[self.pos.val]!.val * 16777216 +
            self.data.val[self.pos.val + 1]!.val * 65536 +
            self.data.val[self.pos.val + 2]!.val * 256 + self.data.val[self.pos.val + 3]!.val) ∨
       (∃ e, res = .Err e)) ⦄ := by
  unfold Reader.u32
  step as ⟨res0, r1, hd1, hle1, hwf1, h1⟩
  rcases h1 with ⟨a, rfl, hlt1, hp1, ha⟩ | ⟨e, rfl⟩
  · step as ⟨cf, hcf⟩
    simp only [hcf]
    step as ⟨res1, r2, hd2, hle2, hwf2, h2⟩
    rcases h2 with ⟨b, rfl, hlt2, hp2, hb⟩ | ⟨e, rfl⟩
    · have ha' : a.val < 65536 := by
        rw [ha]; have := (self.data.val[self.pos.val]!).hBounds; have := (self.data.val[self.pos.val + 1]!).hBounds; scalar_tac
      have hb' : b.val < 65536 := by
        rw [hb]; have := (r1.data.val[r1.pos.val]!).hBounds; have := (r1.data.val[r1.pos.val + 1]!).hBounds; scalar_tac
      step*
      simp only [cf1_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
      subst_vars
      rw [hd1] at hlt2 hd2 hb
      rw [hp1] at hb hlt2 hp2
      refine ⟨hd2, by omega, fun hw => hwf2 (hwf1 hw), Or.inl ⟨_, rfl, by omega, by omega, ?_⟩⟩
      rw [i1_post, UScalar.val_or, i_post, or_shl16 _ _ ha' hb', ha, hb]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega
    · step*
      exact ⟨hd2.trans hd1, by omega, fun hw => hwf2 (hwf1 hw), Or.inr (by simp_all)⟩
  · step*
    exact ⟨hd1, hle1, hwf1, Or.inr (by simp_all)⟩

/-- **`Reader::take`** never panics on a well-formed reader: it returns exactly the next `n`
bytes and advances by `n`, or (when fewer than `n` bytes remain) returns `Err` and leaves the
reader unchanged. -/
@[step]
theorem Reader.take.spec (self : Reader) (n : Usize) (h : Wf self) :
    Reader.take self n ⦃ (res : core.result.Result (Slice U8) CompileError) (r' : Reader) =>
      r'.data = self.data ∧ Wf r' ∧
      ((∃ s, res = .Ok s ∧ self.pos.val + n.val ≤ self.data.length ∧
          r'.pos.val = self.pos.val + n.val ∧
          s.val = self.data.val.slice self.pos.val (self.pos.val + n.val)) ∨
       (∃ e, res = .Err e ∧ r' = self ∧ self.data.length < self.pos.val + n.val)) ⦄ := by
  unfold Reader.take
  have h' : self.pos.val ≤ self.data.length := h
  step*
  · exact ⟨h, Or.inr ⟨_, rfl, by scalar_tac⟩⟩
  · refine ⟨show i1.val ≤ self.data.length by scalar_tac,
      Or.inl ⟨s, rfl, by scalar_tac, i1_post, by rw [s_post, i1_post]⟩⟩

end beam.reader

/-! ## `beam::opcodes`: opcode table lookup -/

namespace beam.opcodes

/- Every entry of the OTP 29 opcode table has exactly one operand-kind byte per operand
(the validator relies on it to index operands by spec position). Checked by the kernel. -/
set_option maxRecDepth 100000 in
theorem OPCODES_spec_len :
    ∀ k : Fin 192, ∀ h : k.val < OPCODES.val.length,
      (OPCODES.val[k.val]'h).spec.length = (OPCODES.val[k.val]'h).arity.val := by
  have checked : OPCODES.val.all (fun op => decide (op.spec.length = op.arity.val)) = true := by
    decide +kernel
  intro k h
  exact of_decide_eq_true (List.all_eq_true.mp checked _ (List.getElem_mem h))

theorem OPCODES_length : OPCODES.val.length = 192 := by
  simp

/-- **`opcodes::op_info`** never panics: it returns `None` exactly for opcode 0 and opcodes
newer than OTP 29 (`> 191`), and otherwise the table entry, whose operand-kind spec has one
byte per operand. -/
@[step]
theorem op_info.spec (opcode : U32) :
    op_info opcode ⦃ (r : Option OpInfo) =>
      (r = none ↔ (opcode.val = 0 ∨ 191 < opcode.val)) ∧
      ∀ i, r = some i → ∃ h : opcode.val < OPCODES.val.length,
        i = OPCODES.val[opcode.val]'h ∧ i.spec.length = i.arity.val ⦄ := by
  unfold op_info
  split
  · rename_i h0
    simp only [WP.spec_ok]
    refine ⟨by simp [h0], fun i hi => by simp at hi⟩
  · rename_i h0
    split
    · rename_i h1
      simp only [WP.spec_ok]
      have : 191 < opcode.val := by simp [MAX_GENERIC_OPCODE] at h1; scalar_tac
      exact ⟨by simp [this], fun i hi => by simp at hi⟩
    · rename_i h1
      have hle : opcode.val ≤ 191 := by simp [MAX_GENERIC_OPCODE] at h1; scalar_tac
      have hne : opcode.val ≠ 0 := by intro h; apply h0; scalar_tac
      step*
      refine ⟨⟨fun h => by simp at h, fun h => by omega⟩, ?_⟩
      intro info hinfo
      simp only [Option.some.injEq] at hinfo
      have hlt : opcode.val < OPCODES.val.length := by rw [OPCODES_length]; omega
      have hidx : i.val = opcode.val := by scalar_tac
      refine ⟨hlt, ?_, ?_⟩
      · rw [← hinfo, oi_post]; simp only [hidx]
      · rw [← hinfo, oi_post]
        have := OPCODES_spec_len ⟨opcode.val, by omega⟩ hlt
        simp only [hidx]
        exact this

end beam.opcodes

/-! ## `beam::validate`: hostile-input safety and soundness of the operand checks -/

namespace beam

@[step]
theorem derr.spec (msg : Str) : derr msg ⦃ (_ : CompileError) => True ⦄ := by
  unfold derr
  step*

@[step]
theorem derr_n.spec (msg : Str) (n : U64) : derr_n msg n ⦃ (_ : CompileError) => True ⦄ := by
  unfold derr_n
  step*

namespace validate

mutual
/-- **`validate::check_arg_ranges`** never panics, for every operand (including hostile
nested extended lists) at every depth. -/
@[step]
theorem check_arg_ranges.spec (m : BeamModule) (defined : Slice Bool) (a : BeamArg)
    (depth : U32) :
    check_arg_ranges m defined a depth ⦃ (_ : core.result.Result Unit CompileError) => True ⦄ := by
  unfold check_arg_ranges
  split
  · simp
  · step*
  · step*
  · step*
  · step*
  · step*
  · step*
  · step*
  · simp
  · split
    · step*
    · rename_i items hd
      have : depth.val ≤ 2 := by scalar_tac
      step*
  · simp
  · step*
  · simp
  · simp
  · simp
termination_by (4 - depth.val, 0, 0)
decreasing_by simp_wf; scalar_decr_tac

@[step]
theorem check_args_ranges.spec (m : BeamModule) (defined : Slice Bool) (args : Slice BeamArg)
    (depth : U32) (hd : depth.val ≤ 3) :
    check_args_ranges m defined args depth
      ⦃ (_ : core.result.Result Unit CompileError) => True ⦄ := by
  unfold check_args_ranges
  step*
termination_by (4 - depth.val, 2, 0)
decreasing_by simp_wf

@[step]
theorem check_args_ranges_loop.spec (m : BeamModule) (defined : Slice Bool)
    (args : Slice BeamArg) (depth : U32) (err : Option CompileError) (k : Usize)
    (hd : depth.val ≤ 3) :
    check_args_ranges_loop m defined args depth err k ⦃ (_ : Option CompileError) => True ⦄ := by
  unfold check_args_ranges_loop
  step*
termination_by (4 - depth.val, 1, args.length - k.val)
decreasing_by all_goals (simp_wf; try scalar_decr_tac)
end

/-! ### Soundness of the per-operand range checks -/

/-- Registers (`x`, `y`, `fr`) accepted by the validator are below `MAX_REG` = 1024. -/
theorem check_arg_ranges_xreg (m : BeamModule) (d : Slice Bool) (r depth : U32) :
    check_arg_ranges m d (.XReg r) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → r.val < 1024 ⦄ := by
  unfold check_arg_ranges
  step*
  intro _
  have hm : ¬ r ≥ MAX_REG := by assumption
  simp only [MAX_REG] at hm
  scalar_tac

theorem check_arg_ranges_yreg (m : BeamModule) (d : Slice Bool) (r depth : U32) :
    check_arg_ranges m d (.YReg r) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → r.val < 1024 ⦄ := by
  unfold check_arg_ranges
  step*
  intro _
  have hm : ¬ r ≥ MAX_REG := by assumption
  simp only [MAX_REG] at hm
  scalar_tac

theorem check_arg_ranges_freg (m : BeamModule) (d : Slice Bool) (r depth : U32) :
    check_arg_ranges m d (.FReg r) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → r.val < 1024 ⦄ := by
  unfold check_arg_ranges
  step*
  intro _
  have hm : ¬ r ≥ MAX_REG := by assumption
  simp only [MAX_REG] at hm
  scalar_tac

theorem check_arg_ranges_typedreg (m : BeamModule) (d : Slice Bool) (r : U32) (y : Bool)
    (t depth : U32) :
    check_arg_ranges m d (.TypedReg r y t) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → r.val < 1024 ⦄ := by
  unfold check_arg_ranges
  step*
  intro _
  have hm : ¬ r ≥ MAX_REG := by assumption
  simp only [MAX_REG] at hm
  scalar_tac

/-- Atom operands accepted by the validator index the module's atom table. -/
theorem check_arg_ranges_atom (m : BeamModule) (d : Slice Bool) (i depth : U32) :
    check_arg_ranges m d (.Atom i) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → i.val < m.atoms.length ⦄ := by
  unfold check_arg_ranges
  step*

/-- Literal operands accepted by the validator index the module's literal table. -/
theorem check_arg_ranges_literal (m : BeamModule) (d : Slice Bool) (i depth : U32) :
    check_arg_ranges m d (.LiteralRef i) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → i.val < m.literals.length ⦄ := by
  unfold check_arg_ranges
  step*

/-- Label operands accepted by the validator are `0` ("no fail label") or **defined**. -/
theorem check_arg_ranges_label (m : BeamModule) (d : Slice Bool) (l depth : U32) :
    check_arg_ranges m d (.Label l) depth ⦃ (res : core.result.Result Unit CompileError) =>
      res = .Ok () → l.val = 0 ∨ ∃ h : l.val < d.length, d.val[l.val]'h = true ⦄ := by
  unfold check_arg_ranges
  step*

end validate
end beam
end beamc_core
