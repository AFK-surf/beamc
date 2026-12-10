/- Instruction-level runs of the x86-64 frame ops (`FrameEnter`, `FrameExit`, `Ret`,
`GrowStack`) over the bytes `X86FrameEmit` proves the production emitter appends. Stated on
`X86St` / `x86LTS`, parameterized by the frame size and the saved-CSR mask. -/
import BeamcProofs.Sim.MachToIsa.X86FrameEmit
import BeamcProofs.Sim.MachToIsa.X86Block
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-! ## Decoding -/

theorem decode_pushBytes (n : Nat) (hn : StackReg n) :
    decodeX86 ((pushBytes n).map (·.bv)) = some ⟨0, false, [0x50], BitVec.ofNat 4 n, none, []⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem decode_popBytes (n : Nat) (hn : StackReg n) :
    decodeX86 ((popBytes n).map (·.bv)) = some ⟨0, false, [0x58], BitVec.ofNat 4 n, none, []⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pushBytes_length (n : Nat) : (pushBytes n).length ≤ 2 := by
  unfold pushBytes; split <;> simp

theorem popBytes_length (n : Nat) : (popBytes n).length ≤ 2 := by
  unfold popBytes; split <;> simp

theorem stackReg_lt (n : Nat) (hn : StackReg n) : n < 16 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem stackReg_ne4 (n : Nat) (hn : StackReg n) : n ≠ 4 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ofNat4_toNat (n : Nat) (hn : n < 16) : (BitVec.ofNat 4 n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

/-- An empty emitter, to read off the decoded form of emitted bytes. -/
def emptyEm : Em := { buf := alloc.vec.Vec.from [] (vec_len_ok [] (by simp)) }

theorem emits_unique {m : Result Em} {e : Em} {bs bs' : List Std.U8} (h : Emits m e bs)
    (h' : Emits m e bs') : bs = bs' := by
  obtain ⟨e1, hm, hb⟩ := h
  obtain ⟨e2, hm', hb'⟩ := h'
  rw [hm] at hm'
  have := Result.ok_injective hm'
  subst this
  rw [hb] at hb'
  exact List.append_cancel_left hb'

theorem sext_ofNat_small (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [BitVec.msb_eq_decide, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
    omega

theorem u32_of_small_val (n : Nat) (hn : n < 2 ^ 32) : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
  rw [u32_mk_val, Nat.mod_eq_of_lt hn]

theorem emptyEm_len : emptyEm.buf.val.length = 0 := rfl

/-- `sub rsp, n` / `add rsp, n` as emitted decode to `ALU r/m64, imm` on `rsp` with the
immediate `n`. -/
theorem rspImm_exec (op : mach.AluOp) (c : Std.U8) (hop : op = .Sub ∧ c = 236#u8 ∨ op = .Add ∧ c = 196#u8)
    (n : Nat) (hn : n < 2 ^ 31) (s : X86St) :
    ∃ i, decodeX86 ((rspImmBytes c n).map (·.bv)) = some i ∧
      ExecX86 (rspImmBytes c n).length s i ((s.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length) := by
  let x : Std.U32 := ⟨BitVec.ofNat 32 n⟩
  have hx : x.val = n := u32_of_small_val n (by omega)
  have hl : emptyEm.buf.val.length + 7 ≤ U32.max := by rw [emptyEm_len, u32_max_eq]; omega
  have hemit : Emits (encode.x86_64.X86Emitter.alu_ri emptyEm op encode.x86_64.RSP
      (UScalar.hcast .I32 x)) emptyEm (rspImmBytes c n) := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := alu_sub_rsp_emits emptyEm x (by omega) hl; rwa [hx] at this
    · have := alu_add_rsp_emits emptyEm x (by omega) hl; rwa [hx] at this
  have hmul : op ≠ .Mul := by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> intro h <;> cases h
  obtain ⟨bs, hbs, -, hdec⟩ := alu_ri_spec emptyEm op encode.x86_64.RSP (UScalar.hcast .I32 x) hmul hl
  have heq := emits_unique hbs hemit
  subst heq
  refine ⟨_, hdec, ?_⟩
  have himm := x86_immForm (UScalar.hcast .I32 x)
  rw [hcast_i32_bv, hx, sext_ofNat_small n hn] at himm
  have hrsp : (U8.bv encode.x86_64.RSP).setWidth 4 = 4 := by simp [encode.x86_64.RSP]
  rw [hrsp]
  exact ExecX86.aluRI hmul himm

theorem decode_call (d : BitVec 32) :
    decodeX86 ((growCallBytes d).map (·.bv)) =
      some ⟨0, false, [0xE8], 0, none, (le32 d).map (·.bv)⟩ := by
  simp [growCallBytes, le32, decodeX86, kind]

/-! ## Memory -/

/-- The 8-byte words at `a` and `b` do not overlap (`a - b` is in `[8, 2^64 - 8]`). -/
def Far (a b : BitVec 64) : Prop := 8 ≤ (a - b).toNat ∧ (a - b).toNat ≤ 2 ^ 64 - 8

theorem write64_byte_outside (m : Memory) (b w a : BitVec 64)
    (h : ∀ i < 8, a ≠ b + BitVec.ofNat 64 i) : (m.write64 b w) a = m a := by
  unfold Memory.write64
  have outside : ∀ i ∈ List.range 8, a ≠ b + BitVec.ofNat 64 i :=
    fun i hi => h i (List.mem_range.mp hi)
  clear h
  generalize List.range 8 = l at *
  induction l generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => outside j (List.mem_cons_of_mem _ hj))]
    exact Function.update_of_ne (outside i (List.mem_cons_self ..)) _ m

theorem far_byte (a b : BitVec 64) (h : Far a b) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro he
  have ha : a = b + BitVec.ofNat 64 j - BitVec.ofNat 64 i := eq_sub_of_add_eq he
  have : a - b = BitVec.ofNat 64 j - BitVec.ofNat 64 i := by rw [ha]; abel
  unfold Far at h
  rw [this, BitVec.toNat_sub] at h
  simp only [BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at h
  have : (2 ^ 64 - i + j) % 2 ^ 64 = if i ≤ j then j - i else 2 ^ 64 - i + j := by
    split
    · rw [show 2 ^ 64 - i + j = (j - i) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [this] at h
  split at h <;> omega

theorem read64_write64_far (m : Memory) (a b w : BitVec 64) (h : Far a b) :
    (m.write64 b w).read64 a = m.read64 a := by
  have keep (i : Nat) (hi : i < 8) : (m.write64 b w) (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) :=
    write64_byte_outside m b w _ (fun j hj => far_byte a b h i j hi hj)
  have k0 : (m.write64 b w) a = m a := by simpa using keep 0 (by decide)
  change (m.write64 b w) (a + BitVec.ofNat 64 7) ++ (m.write64 b w) (a + BitVec.ofNat 64 6) ++
    (m.write64 b w) (a + BitVec.ofNat 64 5) ++ (m.write64 b w) (a + BitVec.ofNat 64 4) ++
    (m.write64 b w) (a + BitVec.ofNat 64 3) ++ (m.write64 b w) (a + BitVec.ofNat 64 2) ++
    (m.write64 b w) (a + BitVec.ofNat 64 1) ++ (m.write64 b w) a =
    m (a + BitVec.ofNat 64 7) ++ m (a + BitVec.ofNat 64 6) ++ m (a + BitVec.ofNat 64 5) ++
    m (a + BitVec.ofNat 64 4) ++ m (a + BitVec.ofNat 64 3) ++ m (a + BitVec.ofNat 64 2) ++
    m (a + BitVec.ofNat 64 1) ++ m a
  rw [k0, keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), keep 4 (by decide),
    keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

/-- `Far` for two addresses `x` and `y` bytes below a common base. -/
theorem far_below (sp : BitVec 64) (x y : Nat) (hx : x < 2 ^ 40) (hy : y < 2 ^ 40)
    (h : 8 ≤ x - y ∨ 8 ≤ y - x) :
    Far (sp - BitVec.ofNat 64 x) (sp - BitVec.ofNat 64 y) := by
  have e : sp - BitVec.ofNat 64 x - (sp - BitVec.ofNat 64 y) = BitVec.ofNat 64 y - BitVec.ofNat 64 x := by
    abel
  unfold Far
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - x + y = (y - x) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem toNat_eight : (8 : BitVec 64).toNat = 8 := rfl

theorem toNat_four4 : (4 : BitVec 4).toNat = 4 := rfl

/-- The memory after pushing `vs` (in push order) below `sp`. -/
def pushMem (m : Memory) (sp : BitVec 64) : List (BitVec 64) → Memory
  | [] => m
  | v :: vs => pushMem (m.write64 (sp - 8) v) (sp - 8) vs

theorem sub_ofNat_succ (sp : BitVec 64) (j : Nat) :
    sp - 8 - BitVec.ofNat 64 (8 * (j + 1)) = sp - BitVec.ofNat 64 (8 * (j + 1 + 1)) := by
  rw [sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_eight]
  omega

/-- Reads of a word away from every pushed slot see the memory before the pushes. -/
theorem pushMem_read_far (m : Memory) (sp a : BitVec 64) (vs : List (BitVec 64))
    (h : ∀ i < vs.length, Far a (sp - BitVec.ofNat 64 (8 * (i + 1)))) :
    (pushMem m sp vs).read64 a = m.read64 a := by
  induction vs generalizing m sp with
  | nil => rfl
  | cons v vs ih =>
    simp only [pushMem]
    rw [ih]
    · exact read64_write64_far m a _ v (by simpa using h 0 (by simp))
    · intro i hi
      rw [sub_ofNat_succ]
      exact h (i + 1) (by simp; omega)

theorem pushMem_slot (m : Memory) (sp : BitVec 64) (vs : List (BitVec 64)) (hl : vs.length ≤ 16)
    (j : Nat) (hj : j < vs.length) :
    (pushMem m sp vs).read64 (sp - BitVec.ofNat 64 (8 * (j + 1))) = vs[j] := by
  induction vs generalizing m sp j with
  | nil => simp at hj
  | cons v vs ih =>
    simp only [pushMem]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [pushMem_read_far]
      · simpa using Memory.read64_write64_same m (sp - 8) v
      · intro i hi
        rw [sub_ofNat_succ]
        exact far_below sp _ _ (by omega) (by simp at hl; omega) (.inr (by omega))
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [← sub_ofNat_succ]
      exact ih _ _ (by simp at hl; omega) j (by simp at hj; omega)

/-- Bytes outside `[sp - 8 * |vs|, sp)` are untouched by the pushes. -/
theorem pushMem_byte_outside (m : Memory) (sp a : BitVec 64) (vs : List (BitVec 64))
    (hl : vs.length ≤ 16)
    (h : 8 * vs.length ≤ (a - (sp - BitVec.ofNat 64 (8 * vs.length))).toNat) :
    pushMem m sp vs a = m a := by
  induction vs generalizing m sp with
  | nil => rfl
  | cons v vs ih =>
    simp only [pushMem]
    simp only [List.length_cons] at hl h
    have hbase : sp - 8 - BitVec.ofNat 64 (8 * vs.length) = sp - BitVec.ofNat 64 (8 * (vs.length + 1)) := by
      rw [sub_sub]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_eight]
      omega
    rw [ih _ _ (by omega) (by rw [hbase]; omega)]
    apply write64_byte_outside
    intro i hi he
    have : a - (sp - BitVec.ofNat 64 (8 * (vs.length + 1))) = BitVec.ofNat 64 (8 * vs.length + i) := by
      rw [he]
      apply BitVec.eq_of_toNat_eq
      have e : sp - 8 + BitVec.ofNat 64 i - (sp - BitVec.ofNat 64 (8 * (vs.length + 1))) =
          BitVec.ofNat 64 (8 * (vs.length + 1)) - 8 + BitVec.ofNat 64 i := by abel
      rw [e]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, toNat_eight]
      omega
    rw [this] at h
    simp only [BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The registers after popping `rs` (in pop order) from `sp` upwards (RSP itself excluded). -/
def popRegs (f : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) : List Nat → Nat → BitVec 64
  | [] => f
  | x :: xs => popRegs (Function.update f x (mem.read64 sp)) mem (sp + 8) xs

theorem popRegs_not_mem (f : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) (rs : List Nat)
    (k : Nat) (hk : k ∉ rs) : popRegs f mem sp rs k = f k := by
  induction rs generalizing f sp with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hk
    simp only [popRegs]
    rw [ih _ _ hk.2, Function.update_of_ne hk.1]

theorem popRegs_nth (f : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) (rs : List Nat)
    (hnd : rs.Nodup) (j : Nat) (hj : j < rs.length) :
    popRegs f mem sp rs rs[j] = mem.read64 (sp + BitVec.ofNat 64 (8 * j)) := by
  induction rs generalizing f sp j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [popRegs]
    have hnd' := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [popRegs_not_mem _ _ _ _ _ hnd'.1]
      simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [ih _ _ hnd'.2 j (by simp at hj; omega)]
      congr 1
      rw [add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_eight]
      omega

theorem popRegs_update_comm (f : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) (rs : List Nat)
    (r : Nat) (v : BitVec 64) (hr : r ∉ rs) :
    popRegs (Function.update f r v) mem sp rs = Function.update (popRegs f mem sp rs) r v := by
  induction rs generalizing f sp with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hr
    simp only [popRegs]
    rw [Function.update_comm hr.1, ih _ _ hr.2]

theorem popRegs_congr (f g : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) (rs : List Nat)
    (P : Nat → Prop) (hfg : ∀ x, P x → f x = g x) (k : Nat) (hk : P k) :
    popRegs f mem sp rs k = popRegs g mem sp rs k := by
  induction rs generalizing f g sp with
  | nil => exact hfg k hk
  | cons x xs ih =>
    simp only [popRegs]
    apply ih
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]; exact hfg y hy

/-! ## Straight-line runs -/

theorem run_cons {code : List Std.U8} {s t u : X86St} {bs rest : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc (bs ++ rest)) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t) (ht : t.pc = s.pc + bs.length)
    (hrest : X86BytesAt code t.pc rest → Star (x86LTS code) t [] u) :
    Star (x86LTS code) s [] u := by
  obtain ⟨pre, post, hc, hl⟩ := hb
  have h1 : X86BytesAt code s.pc bs := ⟨pre, rest ++ post, by simp [hc], hl⟩
  have h2 : X86BytesAt code t.pc rest := ⟨pre ++ bs, post, by simp [hc], by simp [ht, hl]⟩
  exact (x86_run_one h1 hd hx).trans (hrest h2)

theorem bytesAt_left {code : List Std.U8} {pc : Nat} {a b : List Std.U8}
    (h : X86BytesAt code pc (a ++ b)) : X86BytesAt code pc a := by
  obtain ⟨pre, post, hc, hl⟩ := h
  exact ⟨pre, b ++ post, by simp [hc], hl⟩

theorem bytesAt_right {code : List Std.U8} {pc : Nat} {a b : List Std.U8}
    (h : X86BytesAt code pc (a ++ b)) : X86BytesAt code (pc + a.length) b := by
  obtain ⟨pre, post, hc, hl⟩ := h
  exact ⟨pre ++ a, post, by simp [hc], by simp [hl]⟩

theorem ofNat_mul8_succ (sp : BitVec 64) (n : Nat) :
    sp - 8 - BitVec.ofNat 64 (8 * n) = sp - BitVec.ofNat 64 (8 * (n + 1)) := by
  rw [sub_sub]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_eight]
  omega

theorem ofNat_mul8_succ_add (sp : BitVec 64) (n : Nat) :
    sp + 8 + BitVec.ofNat 64 (8 * n) = sp + BitVec.ofNat 64 (8 * (n + 1)) := by
  rw [add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_eight]
  omega

/-- `push r` for each `r ∈ rs` in order: RSP drops by `8 * |rs|`, the values land below the
old RSP (`pushMem`), all other registers and the flags are unchanged. -/
theorem x86_pushes_run (code : List Std.U8) (rs : List Nat) (hrs : ∀ r ∈ rs, StackReg r) :
    ∀ s : X86St, X86BytesAt code s.pc (rs.flatMap pushBytes) →
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (rs.flatMap pushBytes).length ∧
      t.r = Function.update s.r 4 (s.r 4 - BitVec.ofNat 64 (8 * rs.length)) ∧
      t.mem = pushMem s.mem (s.r 4) (rs.map s.r) ∧ t.flags = s.flags := by
  induction rs with
  | nil =>
    intro s _
    refine ⟨s, Star.refl (L := x86LTS code) s, by simp, ?_, rfl, rfl⟩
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
    refine ⟨t, run_cons hb' (decode_pushBytes r hr) ExecX86.push rfl (fun _ => ht), ?_, ?_, ?_, ?_⟩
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

/-- `pop r` for each `r ∈ rs` in order: each register takes the word at the current RSP, RSP
rises by `8 * |rs|`, memory and flags are unchanged. -/
theorem x86_pops_run (code : List Std.U8) (rs : List Nat) (hrs : ∀ r ∈ rs, StackReg r) :
    ∀ s : X86St, X86BytesAt code s.pc (rs.flatMap popBytes) →
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (rs.flatMap popBytes).length ∧
      t.r = Function.update (popRegs s.r s.mem (s.r 4) rs) 4
        (s.r 4 + BitVec.ofNat 64 (8 * rs.length)) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  induction rs with
  | nil =>
    intro s _
    refine ⟨s, Star.refl (L := x86LTS code) s, by simp, ?_, rfl, rfl⟩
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
    refine ⟨t, run_cons hb' (decode_popBytes r hr) ExecX86.pop rfl (fun _ => ht), ?_, ?_, ?_, ?_⟩
    · rw [hpc]; simp [s1, X86St.adv, X86St.pop, X86St.write]; omega
    · rw [hreg, hs14, hs1m, hs1r, popRegs_update_comm _ _ _ _ _ _ h4]
      simp only [popRegs, Function.update_idem, List.length_cons, ofNat_mul8_succ_add]
    · rw [hmem, hs1m]
    · rw [hfl]; simp [s1, X86St.adv, X86St.pop, X86St.write]

theorem x86_rspImm_run (code : List Std.U8) (op : mach.AluOp) (c : Std.U8)
    (hop : op = .Sub ∧ c = 236#u8 ∨ op = .Add ∧ c = 196#u8) (n : Nat) (hn : n < 2 ^ 31)
    (s : X86St) (hb : X86BytesAt code s.pc (rspImmBytes c n)) :
    Star (x86LTS code) s [] ((s.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length) := by
  obtain ⟨i, hd, hx⟩ := rspImm_exec op c hop n hn s
  exact x86_run_one hb hd hx

theorem csrSaved_stack (m : Nat) : ∀ r ∈ x86CsrSaved m, StackReg r := by
  intro r hr
  simp only [x86CsrSaved, List.mem_append] at hr
  rcases hr with (hr | hr) | hr <;> split at hr <;> simp at hr <;> subst hr <;> simp [StackReg]

theorem csrSaved_nodup (m : Nat) : (x86CsrSaved m).Nodup := by
  simp only [x86CsrSaved]
  cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;> decide

theorem csrSaved_ne4 (m : Nat) : (4 : Nat) ∉ x86CsrSaved m :=
  fun h => stackReg_ne4 4 (csrSaved_stack m 4 h) rfl

theorem ofNat_split (a b : Nat) (h : b ≤ a) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-! ## `FrameEnter` -/

/-- `FrameEnter frame` (`frame ≠ 0`): RSP drops by exactly `frame` (this needs
`8 * N ≤ frame`, `N` the number of saved CSRs: otherwise `rem` saturates at 0 and RSP drops by
`8 * N`), every other register is unchanged, the CSRs are pushed below the entry RSP
(descending CSR order), and the flags are those of `sub rsp, rem` (unchanged when `rem = 0`,
i.e. when no `sub` is emitted). -/
theorem x86_frameEnter_run (code : List Std.U8) (s : X86St) (frame m : Nat) (hf0 : frame ≠ 0)
    (hf : frame < 2 ^ 31) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameEnterBytes frame m)) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (frameEnterBytes frame m).length ∧
      t.r = Function.update s.r 4 (s.r 4 - BitVec.ofNat 64 frame) ∧
      t.mem = pushMem s.mem (s.r 4) ((x86CsrSaved m).reverse.map s.r) ∧
      t.flags = (if frameRem frame m = 0 then s.flags else
        x86AluFlags .Sub (s.r 4 - BitVec.ofNat 64 (8 * (x86CsrSaved m).length))
          (BitVec.ofNat 64 (frameRem frame m))) := by
  simp only [frameEnterBytes, hf0, ite_false] at hb ⊢
  have hst : ∀ r ∈ (x86CsrSaved m).reverse, StackReg r := fun r hr =>
    csrSaved_stack m r (List.mem_reverse.mp hr)
  obtain ⟨t1, h1, pc1, r1, mem1, fl1⟩ := x86_pushes_run code _ hst s (bytesAt_left hb)
  have hb2 := bytesAt_right hb
  rw [← pc1] at hb2
  rw [List.length_reverse] at r1
  by_cases hr0 : frameRem frame m = 0
  · simp only [hr0, ite_true, List.append_nil] at hb2 ⊢
    have : 8 * (x86CsrSaved m).length = frame := by unfold frameRem at hr0; omega
    refine ⟨t1, h1, by rw [pc1], by rw [r1, this], mem1, fl1⟩
  · simp only [hr0, ite_false] at hb2 ⊢
    refine ⟨_, h1.trans (x86_rspImm_run code .Sub 236#u8 (.inl ⟨rfl, rfl⟩) _
      (by unfold frameRem; omega) t1 hb2), ?_, ?_, ?_, ?_⟩
    · simp [X86St.adv, X86St.alu, X86St.write, pc1]; omega
    · simp only [X86St.adv, X86St.alu, X86St.write, toNat_four4, r1, Function.update_idem,
        Function.update_self, aluVal]
      congr 1
      rw [sub_sub, ← BitVec.ofNat_add]
      congr 2
      unfold frameRem; omega
    · simp [X86St.adv, X86St.alu, X86St.write, mem1]
    · simp [X86St.adv, X86St.alu, X86St.write, toNat_four4, r1]

theorem pushMem_rev_slot (mem : Memory) (sp : BitVec 64) (l : List Nat) (f : Nat → BitVec 64)
    (hl : l.length ≤ 16) (k : Nat) (hk : k < l.length) :
    (pushMem mem sp (l.reverse.map f)).read64 (sp - BitVec.ofNat 64 (8 * (l.length - k))) = f l[k] := by
  have h := pushMem_slot mem sp (l.reverse.map f) (by simpa using hl) (l.length - 1 - k)
    (by simp; omega)
  rw [show l.length - 1 - k + 1 = l.length - k by omega] at h
  rw [h]
  simp only [List.getElem_map, List.getElem_reverse]
  congr 2
  omega

/-- The CSR slot facts after `FrameEnter`: saved CSR of ascending rank `k` (of `N`) is at
`[rsp' + frame - 8 * (N - k)]` (`beamrt::gc::csr_save_slot_offset`). -/
theorem x86_frameEnter_slot (s t : X86St) (frame m : Nat) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hr : t.r = Function.update s.r 4 (s.r 4 - BitVec.ofNat 64 frame))
    (hmem : t.mem = pushMem s.mem (s.r 4) ((x86CsrSaved m).reverse.map s.r))
    (k : Nat) (hk : k < (x86CsrSaved m).length) :
    t.mem.read64 (t.r 4 + BitVec.ofNat 64 (frame - 8 * ((x86CsrSaved m).length - k))) =
      s.r (x86CsrSaved m)[k] := by
  have hlen := x86_csrSaved_length m
  have haddr : t.r 4 + BitVec.ofNat 64 (frame - 8 * ((x86CsrSaved m).length - k)) =
      s.r 4 - BitVec.ofNat 64 (8 * ((x86CsrSaved m).length - k)) := by
    rw [hr, Function.update_self, ofNat_split frame (frame - 8 * ((x86CsrSaved m).length - k)) (by omega),
      show frame - (frame - 8 * ((x86CsrSaved m).length - k)) = 8 * ((x86CsrSaved m).length - k) by omega]
    abel
  rw [haddr, hmem]
  exact pushMem_rev_slot _ _ _ _ (by omega) k hk

/-- Memory outside `[rsp', rsp' + frame)` is unchanged by `FrameEnter`. -/
theorem x86_frameEnter_outside (s : X86St) (frame m : Nat) (hf : frame < 2 ^ 31)
    (hN : 8 * (x86CsrSaved m).length ≤ frame) (a : BitVec 64)
    (ha : ¬ (a - (s.r 4 - BitVec.ofNat 64 frame)).toNat < frame) :
    pushMem s.mem (s.r 4) ((x86CsrSaved m).reverse.map s.r) a = s.mem a := by
  have hlen := x86_csrSaved_length m
  apply pushMem_byte_outside _ _ _ _ (by simp; omega)
  simp only [List.length_map, List.length_reverse]
  set N := (x86CsrSaved m).length
  have e : a - (s.r 4 - BitVec.ofNat 64 (8 * N)) =
      (a - (s.r 4 - BitVec.ofNat 64 frame)) - BitVec.ofNat 64 (frame - 8 * N) := by
    rw [ofNat_split frame (frame - 8 * N) (by omega), show frame - (frame - 8 * N) = 8 * N by omega]
    abel
  rw [e, BitVec.toNat_sub]
  set T := (a - (s.r 4 - BitVec.ofNat 64 frame)).toNat
  have hT : T < 2 ^ 64 := BitVec.isLt _
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show frame - 8 * N < 2 ^ 64 by omega),
    show 2 ^ 64 - (frame - 8 * N) + T = (T - (frame - 8 * N)) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## `FrameExit` -/

/-- `FrameExit frame` (`frame ≠ 0`): `add rsp, rem` (if `rem ≠ 0`) then the CSRs are popped in
ascending order starting at `rsp + rem`; RSP ends at `rsp + frame`, memory is unchanged and the
flags are those of `add rsp, rem` (unchanged when `rem = 0`). -/
theorem x86_frameExit_run (code : List Std.U8) (s : X86St) (frame m : Nat) (hf0 : frame ≠ 0)
    (hf : frame < 2 ^ 31) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameExitBytes frame m)) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (frameExitBytes frame m).length ∧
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
    obtain ⟨t, h, pc, r, mem, fl⟩ := x86_pops_run code _ (csrSaved_stack m) s hb
    refine ⟨t, h, pc, ?_, mem, fl⟩
    rw [r, show frame = 8 * (x86CsrSaved m).length by unfold frameRem at hr0; omega]
    have : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
    rw [this, add_zero]
  · simp only [hr0, ite_false] at hb ⊢
    have h1 := x86_rspImm_run code .Add 196#u8 (.inr ⟨rfl, rfl⟩) _ (by unfold frameRem; omega) s
      (bytesAt_left hb)
    set t1 := (s.alu .Add 4 (BitVec.ofNat 64 (frameRem frame m))).adv
      (rspImmBytes 196#u8 (frameRem frame m)).length with ht1
    have hb2 : X86BytesAt code t1.pc ((x86CsrSaved m).flatMap popBytes) := by
      have := bytesAt_right hb; simpa [ht1, X86St.adv, X86St.alu, X86St.write] using this
    obtain ⟨t, h, pc, r, mem, fl⟩ := x86_pops_run code _ (csrSaved_stack m) t1 hb2
    have r1 : t1.r = Function.update s.r 4 (s.r 4 + BitVec.ofNat 64 (frameRem frame m)) := by
      simp [ht1, X86St.adv, X86St.alu, X86St.write, toNat_four4, aluVal]
    refine ⟨t, h1.trans h, ?_, ?_, ?_, ?_⟩
    · rw [pc]; simp [ht1, X86St.adv, X86St.alu, X86St.write]; omega
    · have hsp1 : t1.r 4 = s.r 4 + BitVec.ofNat 64 (frameRem frame m) := by rw [r1]; simp
      have hm1 : t1.mem = s.mem := by simp [ht1, X86St.adv, X86St.alu, X86St.write]
      rw [r, hsp1, hm1, r1, popRegs_update_comm _ _ _ _ _ _ (csrSaved_ne4 m), Function.update_idem,
        add_assoc, ← BitVec.ofNat_add, hfr]
    · rw [mem]; simp [ht1, X86St.adv, X86St.alu, X86St.write]
    · rw [fl]; simp [ht1, X86St.adv, X86St.alu, X86St.write, toNat_four4]

/-- After `FrameExit`, saved CSR of ascending rank `k` holds the word that was at
`[rsp + frame - 8 * (N - k)]`. -/
theorem x86_frameExit_slot (s t : X86St) (frame m : Nat) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hr : t.r = Function.update
        (popRegs s.r s.mem (s.r 4 + BitVec.ofNat 64 (frameRem frame m)) (x86CsrSaved m)) 4
        (s.r 4 + BitVec.ofNat 64 frame))
    (k : Nat) (hk : k < (x86CsrSaved m).length) :
    t.r (x86CsrSaved m)[k] =
      s.mem.read64 (s.r 4 + BitVec.ofNat 64 (frame - 8 * ((x86CsrSaved m).length - k))) := by
  have hne : (x86CsrSaved m)[k] ≠ 4 := fun h =>
    csrSaved_ne4 m (h ▸ List.getElem_mem hk)
  rw [hr, Function.update_of_ne hne, popRegs_nth _ _ _ _ (csrSaved_nodup m) k hk, add_assoc,
    ← BitVec.ofNat_add]
  congr 3
  unfold frameRem; omega

/-! ## `Ret` -/

theorem x86_ret_run (code : List Std.U8) (s : X86St) (hb : X86BytesAt code s.pc retBytes) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = (s.mem.read64 (s.r 4)).toNat ∧
      t.r = Function.update s.r 4 (s.r 4 + 8) ∧ t.mem = s.mem ∧ t.flags = s.flags := by
  refine ⟨s.ret, x86_run_one hb (by decide) ExecX86.ret, rfl, ?_, rfl, rfl⟩
  simp [X86St.ret, X86St.write, toNat_four4]

/-- `FrameEnter` then `FrameExit` with RSP and the CSR slots as `FrameEnter` left them restores
RSP and every saved CSR to its entry value. -/
theorem x86_frame_enter_exit (code : List Std.U8) (s : X86St) (frame m : Nat) (hf0 : frame ≠ 0)
    (hf : frame < 2 ^ 31) (hN : 8 * (x86CsrSaved m).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameEnterBytes frame m)) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (frameEnterBytes frame m).length ∧
      t.r 4 = s.r 4 - BitVec.ofNat 64 frame ∧
      ∀ u : X86St, X86BytesAt code u.pc (frameExitBytes frame m) → u.r 4 = t.r 4 →
        (∀ k (hk : k < (x86CsrSaved m).length),
          u.mem.read64 (u.r 4 + BitVec.ofNat 64 (frame - 8 * ((x86CsrSaved m).length - k))) =
          t.mem.read64 (t.r 4 + BitVec.ofNat 64 (frame - 8 * ((x86CsrSaved m).length - k)))) →
        ∃ v, Star (x86LTS code) u [] v ∧ v.pc = u.pc + (frameExitBytes frame m).length ∧
          v.r 4 = s.r 4 ∧ (∀ k (hk : k < (x86CsrSaved m).length),
            v.r (x86CsrSaved m)[k] = s.r (x86CsrSaved m)[k]) ∧
          (∀ r, r ≠ 4 → r ∉ x86CsrSaved m → v.r r = u.r r) ∧ v.mem = u.mem := by
  obtain ⟨t, ht, pc, r, mem, -⟩ := x86_frameEnter_run code s frame m hf0 hf hN hb
  refine ⟨t, ht, pc, by rw [r]; simp, fun u hu h4 hslots => ?_⟩
  obtain ⟨v, hv, vpc, vr, vmem, -⟩ := x86_frameExit_run code u frame m hf0 hf hN hu
  refine ⟨v, hv, vpc, ?_, fun k hk => ?_, fun q hq4 hq => ?_, vmem⟩
  · rw [vr, Function.update_self, h4, r, Function.update_self, sub_add_cancel]
  · rw [x86_frameExit_slot u v frame m hN vr k hk, hslots k hk,
      x86_frameEnter_slot s t frame m hN r mem k hk]
  · rw [vr, Function.update_of_ne hq4, popRegs_not_mem _ _ _ _ _ hq]

/-! ## `GrowStack` -/

theorem decode_store_rsp_r15 :
    decodeX86 [73#8, 137#8, 103#8, 88#8] = some ⟨0, true, [0x89], 4, some (.mem 15 88), []⟩ := by
  decide
theorem decode_load_rsp_r15_24 :
    decodeX86 [73#8, 139#8, 103#8, 24#8] = some ⟨0, true, [0x8B], 4, some (.mem 15 24), []⟩ := by
  decide
theorem decode_load_rsp_r15_88 :
    decodeX86 [73#8, 139#8, 103#8, 88#8] = some ⟨0, true, [0x8B], 4, some (.mem 15 88), []⟩ := by
  decide
theorem decode_mov_rdi_r15 :
    decodeX86 [76#8, 137#8, 255#8] = some ⟨0, true, [0x89], 15, some (.reg 7), []⟩ := by
  decide

/-- `mov esi, frame` (`BE id`) decodes to a `movImm` writing `frame` into RSI. -/
theorem mov_esi_exec (frame : Nat) (hf : frame < 2 ^ 31) (n : Nat) (s : X86St) :
    ∃ i, decodeX86 (([190#u8] ++ le32 (BitVec.ofNat 32 frame)).map (·.bv)) = some i ∧
      ExecX86 n s i ((s.write 6 (BitVec.ofNat 64 frame)).adv n) := by
  let x : Std.U32 := ⟨BitVec.ofNat 32 frame⟩
  have hx : x.val = frame := u32_of_small_val frame (by omega)
  have hl : emptyEm.buf.val.length + 10 ≤ U32.max := by rw [emptyEm_len, u32_max_eq]; omega
  have hemit := mov_ri_rsi_emits emptyEm x (by omega)
  rw [hx] at hemit
  obtain ⟨bs, i, hbs, -, hdec, hpfx, himm⟩ := mov_ri_spec emptyEm encode.x86_64.RSI
    (UScalar.cast .U64 x) hl
  have heq := emits_unique hbs hemit
  subst heq
  refine ⟨i, hdec, ?_⟩
  have hv : U64.bv (UScalar.cast .U64 x) = BitVec.ofNat 64 frame := by
    apply BitVec.eq_of_toNat_eq
    show (UScalar.cast .U64 x).val = _
    rw [UScalar.cast_val_eq, hx]
    simp [Nat.mod_eq_of_lt (show frame < 2 ^ 64 by omega)]
  have hd : (U8.bv encode.x86_64.RSI).setWidth 4 = 6 := by simp [encode.x86_64.RSI]
  rw [hv, hd] at himm
  exact ExecX86.movRI hpfx himm

theorem growPrefix_split (frame : Nat) (d : BitVec 32) :
    growPrefixBytes frame ++ growCallBytes d =
      [73#u8, 137#u8, 103#u8, 88#u8] ++ ([73#u8, 139#u8, 103#u8, 24#u8] ++
      ([7, 6, 2, 1, 8, 9].flatMap pushBytes ++ (rspImmBytes 236#u8 8 ++
      ([76#u8, 137#u8, 255#u8] ++ (([190#u8] ++ le32 (BitVec.ofNat 32 frame)) ++
      growCallBytes d))))) := by
  simp [growPrefixBytes, rspImmBytes]
  rfl

theorem sext88 : (88 : BitVec 32).signExtend 64 = 88 := by decide
theorem sext24 : (24 : BitVec 32).signExtend 64 = 24 := by decide
theorem toNat_fifteen4 : (15 : BitVec 4).toNat = 15 := rfl
theorem toNat_seven4 : (7 : BitVec 4).toNat = 7 := rfl
theorem toNat_six4 : (6 : BitVec 4).toNat = 6 := rfl

/-- `GrowStack frame` up to and including the call (rel32 patched to any `d` whose target is
`tgt`): the entry RSP is stored at `[r15 + CTX_OFF_SAVED_SP]` (88), RSP is loaded from
`[r15 + CTX_OFF_SCHED_OS_SP]` (24) = `os`, the six SysV argument registers are pushed
(`rdi, rsi, rdx, rcx, r8, r9`, below `os`), RSP drops 8 more, `rdi := r15`, `rsi := frame`
(`mov esi, imm32`, zero-extended), and the call pushes the return address at `os - 64`. -/
theorem x86_growStack_prefix_run (code : List Std.U8) (s : X86St) (frame : Nat) (d : BitVec 32)
    (tgt : Nat) (hf : frame < 2 ^ 31)
    (hb : X86BytesAt code s.pc (growPrefixBytes frame ++ growCallBytes d))
    (ht : x86Target (s.pc + 28) 5 d = some tgt) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = tgt ∧
      t.r = Function.update (Function.update (Function.update s.r 4
        (s.mem.read64 (s.r 15 + 24) - 64)) 7 (s.r 15)) 6 (BitVec.ofNat 64 frame) ∧
      t.mem = (pushMem (s.mem.write64 (s.r 15 + 88) (s.r 4)) (s.mem.read64 (s.r 15 + 24))
          ([7, 6, 2, 1, 8, 9].map s.r)).write64 (s.mem.read64 (s.r 15 + 24) - 64)
          (BitVec.ofNat 64 (s.pc + 33)) ∧
      t.flags = x86AluFlags .Sub (s.mem.read64 (s.r 15 + 24) - BitVec.ofNat 64 48) 8 := by
  rw [growPrefix_split] at hb
  set os := s.mem.read64 (s.r 15 + 24) with hos
  let s1 : X86St := ({ s with mem := s.mem.write64 (s.addr 15 88) (s.r (4 : BitVec 4).toNat) }).adv 4
  let s2 : X86St := (s1.write 4 (s1.mem.read64 (s1.addr 15 24))).adv 4
  have hs1pc : s1.pc = s.pc + 4 := rfl
  have hs2pc : s2.pc = s.pc + 8 := rfl
  have hs2r : s2.r = Function.update s.r 4 os := by
    have : s1.mem.read64 (s1.addr 15 24) = os := by
      simp only [s1, X86St.adv, X86St.addr, sext88, sext24, toNat_four4, toNat_fifteen4]
      rw [hos]
      apply read64_write64_far
      unfold Far
      have e : s.r 15 + 24 - (s.r 15 + 88) = (24 : BitVec 64) - 88 := by abel
      rw [e]; decide
    simp only [s2, X86St.adv, X86St.write, toNat_four4, this]
    rfl
  have hs2m : s2.mem = s.mem.write64 (s.r 15 + 88) (s.r 4) := by
    simp [s2, s1, X86St.adv, X86St.write, X86St.addr, sext88, toNat_four4, toNat_fifteen4]
  have hst : ∀ r ∈ [7, 6, 2, 1, 8, 9], StackReg r := by
    intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [StackReg]
  have hb2 : X86BytesAt code s2.pc ([7, 6, 2, 1, 8, 9].flatMap pushBytes ++ (rspImmBytes 236#u8 8 ++
      ([76#u8, 137#u8, 255#u8] ++ (([190#u8] ++ le32 (BitVec.ofNat 32 frame)) ++
      growCallBytes d)))) := by
    have := bytesAt_right (bytesAt_right hb); simpa [hs2pc] using this
  obtain ⟨t3, h3, pc3, r3, mem3, fl3⟩ := x86_pushes_run code _ hst s2 (bytesAt_left hb2)
  have hb4 := bytesAt_right hb2
  rw [← pc3] at hb4
  have h4 := x86_rspImm_run code .Sub 236#u8 (.inl ⟨rfl, rfl⟩) 8 (by decide) t3 (bytesAt_left hb4)
  set t4 := (t3.alu .Sub 4 (BitVec.ofNat 64 8)).adv (rspImmBytes 236#u8 8).length with ht4
  have hb5 : X86BytesAt code t4.pc ([76#u8, 137#u8, 255#u8] ++ (([190#u8] ++
      le32 (BitVec.ofNat 32 frame)) ++ growCallBytes d)) := by
    have := bytesAt_right hb4; simpa [ht4, X86St.adv, X86St.alu, X86St.write] using this
  let t5 : X86St := (t4.write 7 (t4.r (15 : BitVec 4).toNat)).adv 3
  obtain ⟨i6, hd6, hx6⟩ := mov_esi_exec frame hf (([190#u8] ++ le32 (BitVec.ofNat 32 frame)).length) t5
  let t6 : X86St := (t5.write 6 (BitVec.ofNat 64 frame)).adv
    ([190#u8] ++ le32 (BitVec.ofNat 32 frame)).length
  have hl6 : ([190#u8] ++ le32 (BitVec.ofNat 32 frame)).length = 5 := by simp [le32]
  have hlen4 : (rspImmBytes 236#u8 8).length = 4 := by decide
  have hpush : ([7, 6, 2, 1, 8, 9].flatMap pushBytes).length = 8 := by decide
  have t6pc : t6.pc = s.pc + 28 := by
    simp only [t6, t5, X86St.adv, X86St.write, ht4, X86St.alu, pc3, hs2pc, hl6, hlen4, hpush]
  have hcall : ExecX86 (growCallBytes d).length t6 ⟨0, false, [0xE8], 0, none, (le32 d).map (·.bv)⟩
      (t6.call 5 tgt) := by
    have hl : (growCallBytes d).length = 5 := by simp [growCallBytes, le32]
    rw [hl]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.call
    rw [t6pc]
    convert ht using 2
    exact le32val_le32 d
  refine ⟨t6.call 5 tgt, ?_, ?_, ?_, ?_, ?_⟩
  · have hb' : X86BytesAt code s.pc ([73#u8, 137#u8, 103#u8, 88#u8] ++ ([73#u8, 139#u8, 103#u8, 24#u8] ++
        ([7, 6, 2, 1, 8, 9].flatMap pushBytes ++ (rspImmBytes 236#u8 8 ++
        ([76#u8, 137#u8, 255#u8] ++ (([190#u8] ++ le32 (BitVec.ofNat 32 frame)) ++
        growCallBytes d)))))) := hb
    refine run_cons hb' decode_store_rsp_r15 ExecX86.store64 rfl fun _ => ?_
    refine run_cons (bytesAt_right hb') decode_load_rsp_r15_24 ExecX86.load64 rfl fun _ => ?_
    refine h3.trans (h4.trans ?_)
    refine run_cons hb5 decode_mov_rdi_r15 ExecX86.movRR rfl fun hb6 => ?_
    refine run_cons hb6 hd6 hx6 rfl fun hb7 => ?_
    exact x86_run_one hb7 (decode_call d) hcall
  · rfl
  · have r6 : t6.r = Function.update (Function.update (Function.update s.r 4
        (os - BitVec.ofNat 64 48 - 8)) 7 (s.r 15)) 6 (BitVec.ofNat 64 frame) := by
      funext k
      simp only [t6, t5, X86St.adv, X86St.write, ht4, X86St.alu, r3, hs2r, toNat_four4,
        toNat_fifteen4, toNat_seven4, toNat_six4, aluVal, Function.update_idem, Function.update_self]
      simp only [Function.update, List.length_cons, List.length_nil]
      split_ifs <;> first | rfl | omega
    show Function.update t6.r 4 (t6.r 4 - 8) = _
    rw [r6]
    funext k
    by_cases k4 : k = 4
    · subst k4; simp [Function.update]; rw [sub_sub, sub_sub]; rfl
    · by_cases k7 : k = 7 <;> by_cases k6 : k = 6 <;> simp [Function.update, k4, k7, k6]
  · have r64 : t6.r 4 = os - 56 := by
      simp only [t6, t5, X86St.adv, X86St.write, ht4, X86St.alu, r3, hs2r, toNat_four4,
        toNat_fifteen4, toNat_seven4, toNat_six4, aluVal, Function.update_self]
      simp [Function.update]
      rw [sub_sub]; rfl
    have m6 : t6.mem = t3.mem := by simp [t6, t5, X86St.adv, X86St.write, ht4, X86St.alu]
    show (t6.mem).write64 (t6.r 4 - 8) (BitVec.ofNat 64 (t6.pc + 5)) = _
    rw [m6, mem3, r64, t6pc, hs2m, hs2r]
    have hmap : [7, 6, 2, 1, 8, 9].map (Function.update s.r 4 os) = [7, 6, 2, 1, 8, 9].map s.r := by
      simp [Function.update]
    rw [hmap]
    simp only [Function.update_self]
    congr 1
    rw [sub_sub]; rfl
  · show t6.flags = _
    simp only [t6, t5, X86St.adv, X86St.write, ht4, X86St.alu, r3, hs2r, toNat_four4]
    simp [Function.update]

theorem sub_ofNat_add_ofNat (sp : BitVec 64) (a b : Nat) (h : b ≤ a) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a - b) := by
  rw [ofNat_split a (a - b) (by omega), show a - (a - b) = b by omega]
  abel

/-- The six argument words `GrowStack` pushed below `os` (`rdi` at `os - 8`, …, `r9` at
`os - 48`), whatever the call wrote at `os - 64`. -/
theorem x86_growStack_arg_slot (mem0 : Memory) (os ret : BitVec 64) (f : Nat → BitVec 64)
    (i : Nat) (hi : i < 6) :
    ((pushMem mem0 os ([7, 6, 2, 1, 8, 9].map f)).write64 (os - 64) ret).read64
      (os - BitVec.ofNat 64 (8 * (i + 1))) = f [7, 6, 2, 1, 8, 9][i] := by
  rw [show (os - 64 : BitVec 64) = os - BitVec.ofNat 64 64 from rfl,
    read64_write64_far _ _ _ _ (far_below os _ _ (by omega) (by omega) (.inr (by omega))),
    pushMem_slot _ _ _ (by simp) i (by simp; omega)]
  interval_cases i <;> rfl

/-- The saved-SP field `[r15 + 88]` still holds the entry RSP after the `GrowStack` prefix,
provided it does not overlap the eight words below `os` that the prefix writes. -/
theorem x86_growStack_saved_sp (s : X86St) (ret : BitVec 64)
    (hsep : ∀ j, 1 ≤ j → j ≤ 8 → Far (s.r 15 + 88) (s.mem.read64 (s.r 15 + 24) - BitVec.ofNat 64 (8 * j))) :
    ((pushMem (s.mem.write64 (s.r 15 + 88) (s.r 4)) (s.mem.read64 (s.r 15 + 24))
      ([7, 6, 2, 1, 8, 9].map s.r)).write64 (s.mem.read64 (s.r 15 + 24) - 64) ret).read64
      (s.r 15 + 88) = s.r 4 := by
  rw [show (s.mem.read64 (s.r 15 + 24) - 64 : BitVec 64) =
      s.mem.read64 (s.r 15 + 24) - BitVec.ofNat 64 (8 * 8) from rfl,
    read64_write64_far _ _ _ _ (hsep 8 (by decide) (by decide)),
    pushMem_read_far _ _ _ _ (fun i hi => hsep (i + 1) (by omega) (by simp at hi; omega)),
    Memory.read64_write64_same]

theorem growSuffix_split :
    growSuffixBytes = rspImmBytes 196#u8 8 ++ ([9, 8, 1, 2, 6, 7].flatMap popBytes ++
      [73#u8, 139#u8, 103#u8, 88#u8]) := by
  simp [growSuffixBytes, rspImmBytes]
  rfl

/-- The `GrowStack` bytes after the call, run from the return address: `add rsp, 8`, the six
argument registers popped (`r9` … `rdi`) from `rsp + 8` upwards, then RSP reloaded from
`[r15 + CTX_OFF_SAVED_SP]`. Memory is unchanged; flags are those of `add rsp, 8`. -/
theorem x86_growStack_suffix_run (code : List Std.U8) (u : X86St)
    (hb : X86BytesAt code u.pc growSuffixBytes) :
    ∃ v, Star (x86LTS code) u [] v ∧ v.pc = u.pc + growSuffixBytes.length ∧
      v.r = Function.update (popRegs u.r u.mem (u.r 4 + 8) [9, 8, 1, 2, 6, 7]) 4
        (u.mem.read64 (u.r 15 + 88)) ∧
      v.mem = u.mem ∧ v.flags = x86AluFlags .Add (u.r 4) 8 := by
  rw [growSuffix_split] at hb
  have h1 := x86_rspImm_run code .Add 196#u8 (.inr ⟨rfl, rfl⟩) 8 (by decide) u (bytesAt_left hb)
  set u1 := (u.alu .Add 4 (BitVec.ofNat 64 8)).adv (rspImmBytes 196#u8 8).length with hu1
  have hb2 : X86BytesAt code u1.pc ([9, 8, 1, 2, 6, 7].flatMap popBytes ++
      [73#u8, 139#u8, 103#u8, 88#u8]) := by
    have := bytesAt_right hb; simpa [hu1, X86St.adv, X86St.alu, X86St.write] using this
  have hst : ∀ r ∈ [9, 8, 1, 2, 6, 7], StackReg r := by
    intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [StackReg]
  obtain ⟨u2, h2, pc2, r2, mem2, fl2⟩ := x86_pops_run code _ hst u1 (bytesAt_left hb2)
  have hb3 := bytesAt_right hb2
  rw [← pc2] at hb3
  have u1r : u1.r = Function.update u.r 4 (u.r 4 + 8) := by
    simp [hu1, X86St.adv, X86St.alu, X86St.write, toNat_four4, aluVal]
  have u1m : u1.mem = u.mem := by simp [hu1, X86St.adv, X86St.alu, X86St.write]
  have h4 : (15 : Nat) ∉ [9, 8, 1, 2, 6, 7] := by decide
  have hnot4 : (4 : Nat) ∉ [9, 8, 1, 2, 6, 7] := by decide
  have u2r15 : u2.r 15 = u.r 15 := by
    rw [r2, Function.update_of_ne (by decide), popRegs_not_mem _ _ _ _ _ h4, u1r,
      Function.update_of_ne (by decide)]
  refine ⟨_, h1.trans (h2.trans (x86_run_one hb3 decode_load_rsp_r15_88 ExecX86.load64)), ?_, ?_, ?_, ?_⟩
  · simp [X86St.adv, X86St.write, pc2, hu1, X86St.alu, growSuffixBytes, rspImmBytes, popBytes]
  · simp only [X86St.adv, X86St.write, X86St.addr, toNat_four4, toNat_fifteen4, sext88, u2r15, mem2, u1m]
    rw [r2, u1r, popRegs_update_comm _ _ _ _ _ _ hnot4, Function.update_idem,
      Function.update_idem, u1m]
    simp only [Function.update_self]
  · simp [X86St.adv, X86St.write, mem2, u1m]
  · simp [X86St.adv, X86St.write, fl2, hu1, X86St.alu, toNat_four4]

/-- Resuming `GrowStack` as the thunk contract promises (RSP back to its value before the call,
`os - 56`, and the six argument slots intact): each argument register gets its pushed value,
and RSP gets the current `[r15 + CTX_OFF_SAVED_SP]`. -/
theorem x86_growStack_resume (code : List Std.U8) (u : X86St) (os : BitVec 64)
    (args : Nat → BitVec 64) (hb : X86BytesAt code u.pc growSuffixBytes)
    (hsp : u.r 4 = os - BitVec.ofNat 64 56)
    (hslots : ∀ i < 6, u.mem.read64 (os - BitVec.ofNat 64 (8 * (i + 1))) = args [7, 6, 2, 1, 8, 9][i]!) :
    ∃ v, Star (x86LTS code) u [] v ∧ v.pc = u.pc + growSuffixBytes.length ∧
      v.r 4 = u.mem.read64 (u.r 15 + 88) ∧
      (∀ i < 6, v.r [7, 6, 2, 1, 8, 9][i]! = args [7, 6, 2, 1, 8, 9][i]!) ∧
      (∀ k, k ≠ 4 → k ∉ [7, 6, 2, 1, 8, 9] → v.r k = u.r k) ∧ v.mem = u.mem := by
  obtain ⟨v, hv, pc, r, mem, -⟩ := x86_growStack_suffix_run code u hb
  refine ⟨v, hv, pc, by rw [r]; simp, fun i hi => ?_, fun k hk4 hk => ?_, mem⟩
  · have hnd : ([9, 8, 1, 2, 6, 7] : List Nat).Nodup := by decide
    have key : ∀ j (hj : j < 6), v.r [9, 8, 1, 2, 6, 7][j] =
        u.mem.read64 (os - BitVec.ofNat 64 (8 * (6 - j))) := by
      intro j hj
      have hne : [9, 8, 1, 2, 6, 7][j] ≠ 4 := by interval_cases j <;> simp
      rw [r, Function.update_of_ne hne, popRegs_nth _ _ _ _ hnd j (by simpa using hj), hsp,
        show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_ofNat_add_ofNat _ _ _ (by omega),
        sub_ofNat_add_ofNat _ _ _ (by omega), show 56 - 8 - 8 * j = 8 * (6 - j) by omega]
    have := key (5 - i) (by omega)
    rw [show 6 - (5 - i) = i + 1 by omega, hslots i hi] at this
    rw [← this]
    interval_cases i <;> rfl
  · have hk' : k ∉ [9, 8, 1, 2, 6, 7] := by simp at hk ⊢; omega
    rw [r, Function.update_of_ne hk4, popRegs_not_mem _ _ _ _ _ hk']

/-- `MachEv` (G1) ops whose production bytes have their ISA-level facts here: `x86_emit_frameEnter` + `x86_frameEnter_run`, `x86_emit_frameExit` + `x86_frameExit_run`, `x86_emit_ret` + `x86_ret_run`, `x86_emit_growStack` + `x86_growStack_prefix_run` / `x86_growStack_suffix_run`, `x86_emit_trap` + `ud2_no_step` (`Trap.lean`).
V1.5 (`X86CallEmit`, `X86Call`, `X86CallMachEv`): `CallFunc`, `CallInd` (via `ExecX86.callReg`),
`TailJmpFunc`, `TailJmpInd` (B3's `x86_emit_tailJmpInd`) and `CallRt` (prefix up to the call; its
`MachEv` edge is the trusted `rtCall` row). The bridges to `MachEv`'s posts are in
`X86FrameMachEv` / `X86CallMachEv`. Read by `top-obligations.sh`. -/
def EncodedEvX86 : beamc_core.mach.MachOp → Prop
  | .FrameEnter _ | .FrameExit _ | .Ret | .GrowStack _ | .Trap => True
  | .CallFunc _ _ | .CallInd _ _ | .TailJmpFunc _ | .TailJmpInd _ | .CallRt _ _ => True
  | _ => False

end BeamcProofs.Sim
