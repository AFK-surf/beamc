/- Instruction-level runs of the x86-64 frame ops (`FrameEnter`, `FrameExit`, `Ret`) over the bytes `X86FrameEmit` proves the production emitter appends. Stated on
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
      ExecX86 (rspImmBytes c n).length s i ((s.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length) ∧
      i.pfx = 0 := by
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
  refine ⟨_, hdec, ?_, rfl⟩
  have himm := x86_immForm (UScalar.hcast .I32 x)
  rw [hcast_i32_bv, hx, sext_ofNat_small n hn] at himm
  have hrsp : (U8.bv encode.x86_64.RSP).setWidth 4 = 4 := by simp [encode.x86_64.RSP]
  rw [hrsp]
  exact ExecX86.aluRI hmul himm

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
  obtain ⟨i, hd, hx, -⟩ := rspImm_exec op c hop n hn s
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

/-- `MachEv` (G1) ops whose production bytes have their ISA-level facts: `FrameEnter`, `FrameExit`,
`Ret` (here), `Trap` (`Trap.lean`), `CallFunc`, `CallInd`, `TailJmpFunc` (`X86CallEmit`, `X86Call`),
`TailJmpInd` (B3's `x86_emit_tailJmpInd`), and `CallRt`, which production `encode_function` emits
as a `CallFunc` to its native thunk (`x86_64.rs:1081-1085`, `native::runtime_call`), so its facts
are the `CallFunc` ones. `GrowStack`: `encode_function` sends it to a shared setup stub
(`cold_copies::Sites`), never to `emit_op`'s own arm; its facts are on that production path
(`X86GrowSite`, `X86GrowMachEv`, V1.6b). The bridges to
`MachEv` are in `X86FrameMachEv` / `X86CallMachEv` / `RetTrapMachEv`. Read by `top-obligations.sh`. -/
def EncodedEvX86 : beamc_core.mach.MachOp → Prop
  | .FrameEnter _ | .FrameExit _ | .Ret | .Trap | .GrowStack _ => True
  | .CallFunc _ _ | .CallInd _ _ | .TailJmpFunc _ | .TailJmpInd _ | .CallRt _ _ => True
  | _ => False

end BeamcProofs.Sim
