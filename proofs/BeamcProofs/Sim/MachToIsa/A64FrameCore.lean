/-
AArch64 frame words on the ISA model (shared part): runs of slot stores/loads relative to `SP`,
the `SP` adjustment, the `STP`/`LDP` pair forms (`ExecA64.pair`) and the saved-CSR selection loop.
`A64Frame.lean` uses them for `FrameEnter` / `FrameExit` / `Ret`.
-/
import BeamcProofs.Sim.MachToIsa.A64BlockSym
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.Sim.MachToIsa.A64Falls

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## Slot sequences -/

/-- Store `vs` at the consecutive 8-byte slots `sp + off`, `sp + off + 8`, … (in order). -/
def storeSeq (m : Memory) (sp : BitVec 64) (off : Nat) : List (BitVec 64) → Memory
  | [] => m
  | v :: vs => storeSeq (m.write64 (sp + BitVec.ofNat 64 off) v) sp (off + 8) vs

/-- Load the registers `rs` from the consecutive 8-byte slots `sp + off`, `sp + off + 8`, …
(in order, all reading the memory `m`). -/
def loadSeq (x : Nat → BitVec 64) (m : Memory) (sp : BitVec 64) (off : Nat) :
    List Nat → Nat → BitVec 64
  | [] => x
  | r :: rs => loadSeq (Function.update x r (m.read64 (sp + BitVec.ofNat 64 off))) m sp (off + 8) rs

theorem storeSeq_append (m : Memory) (sp : BitVec 64) :
    ∀ (off : Nat) (a b : List (BitVec 64)),
      storeSeq m sp off (a ++ b) = storeSeq (storeSeq m sp off a) sp (off + 8 * a.length) b
  | off, [], b => by simp [storeSeq]
  | off, v :: a, b => by
    simp only [List.cons_append, storeSeq, List.length_cons]
    rw [storeSeq_append _ sp (off + 8) a b,
      show off + 8 + 8 * a.length = off + 8 * (a.length + 1) by ring]

theorem loadSeq_append (m : Memory) (sp : BitVec 64) :
    ∀ (x : Nat → BitVec 64) (off : Nat) (a b : List Nat),
      loadSeq x m sp off (a ++ b) = loadSeq (loadSeq x m sp off a) m sp (off + 8 * a.length) b
  | x, off, [], b => by simp [loadSeq]
  | x, off, r :: a, b => by
    simp only [List.cons_append, loadSeq, List.length_cons]
    rw [loadSeq_append m sp _ (off + 8) a b,
      show off + 8 + 8 * a.length = off + 8 * (a.length + 1) by ring]

/-- Words that, run from any state at their address, store the registers `rs` at the slots
`sp + off + 8k` and change nothing else. -/
def StoresRun (ws : List (BitVec 32)) (off : Nat) (rs : List Nat) : Prop :=
  (∀ w ∈ ws, A64Falls w) ∧ ∀ code (s : A64St), CodeAt code s.pc ws →
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * ws.length, mem := storeSeq s.mem s.sp off (rs.map s.x) }

/-- Words that, run from any state at their address, load the registers `rs` from the slots
`sp + off + 8k` and change nothing else. -/
def LoadsRun (ws : List (BitVec 32)) (off : Nat) (rs : List Nat) : Prop :=
  (∀ w ∈ ws, A64Falls w) ∧ ∀ code (s : A64St), CodeAt code s.pc ws →
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * ws.length, x := loadSeq s.x s.mem s.sp off rs }

theorem storesRun_nil (off : Nat) : StoresRun [] off [] := by
  refine ⟨by simp, ?_⟩
  intro code s _
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.map_nil, storeSeq]
  exact Star.refl _

theorem loadsRun_nil (off : Nat) : LoadsRun [] off [] := by
  refine ⟨by simp, ?_⟩
  intro code s _
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, loadSeq]
  exact Star.refl _

theorem storesRun_append {ws1 ws2 : List (BitVec 32)} {off : Nat} {rs1 rs2 : List Nat}
    (h1 : StoresRun ws1 off rs1) (h2 : StoresRun ws2 (off + 8 * rs1.length) rs2) :
    StoresRun (ws1 ++ ws2) off (rs1 ++ rs2) := by
  refine ⟨a64Falls_append h1.1 h2.1, ?_⟩
  intro code s hc
  obtain ⟨hc1, hc2⟩ := codeAt_append hc
  have r1 := h1.2 code s hc1
  let s1 : A64St := { s with pc := s.pc + 4 * ws1.length, mem := storeSeq s.mem s.sp off (rs1.map s.x) }
  have r2 := h2.2 code s1 hc2
  suffices e :
      ({ s with pc := s.pc + 4 * (ws1 ++ ws2).length,
                mem := storeSeq s.mem s.sp off ((rs1 ++ rs2).map s.x) } : A64St) =
      { s1 with pc := s1.pc + 4 * ws2.length,
                mem := storeSeq s1.mem s1.sp (off + 8 * rs1.length) (rs2.map s1.x) } by
    rw [e]; exact star_trans0 r1 r2
  simp only [s1, List.length_append, List.map_append, storeSeq_append, List.length_map]
  congr 1; ring

theorem loadsRun_append {ws1 ws2 : List (BitVec 32)} {off : Nat} {rs1 rs2 : List Nat}
    (h1 : LoadsRun ws1 off rs1) (h2 : LoadsRun ws2 (off + 8 * rs1.length) rs2) :
    LoadsRun (ws1 ++ ws2) off (rs1 ++ rs2) := by
  refine ⟨a64Falls_append h1.1 h2.1, ?_⟩
  intro code s hc
  obtain ⟨hc1, hc2⟩ := codeAt_append hc
  have r1 := h1.2 code s hc1
  let s1 : A64St := { s with pc := s.pc + 4 * ws1.length, x := loadSeq s.x s.mem s.sp off rs1 }
  have r2 := h2.2 code s1 hc2
  suffices e :
      ({ s with pc := s.pc + 4 * (ws1 ++ ws2).length,
                x := loadSeq s.x s.mem s.sp off (rs1 ++ rs2) } : A64St) =
      { s1 with pc := s1.pc + 4 * ws2.length,
                x := loadSeq s1.x s1.mem s1.sp (off + 8 * rs1.length) rs2 } by
    rw [e]; exact star_trans0 r1 r2
  simp only [s1, List.length_append, loadSeq_append]
  congr 1; ring

/-! ## Single words -/

theorem r5_of_lt (r : Nat) (h : r < 31) : (BitVec.ofNat 5 r) ≠ 31 := by
  intro h'; have := congrArg BitVec.toNat h'; simp at this; omega

theorem r5_ofNat_toNat (r : Nat) (h : r < 32) : (BitVec.ofNat 5 r).toNat = r := by
  simp; omega

theorem scaled_addr (sp : BitVec 64) (off : Nat) (h8 : off % 8 = 0) (h : off < 32768) :
    sp + (BitVec.ofNat 12 (off / 8)).setWidth 64 * 8 = sp + BitVec.ofNat 64 off := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth]
  omega

theorem str_one {w : BitVec 32} {r off : Nat} (hr : r < 31) (h8 : off % 8 = 0) (h : off < 32768)
    (hd : decodeA64 w = some (.ldStImm false false (BitVec.ofNat 5 r) 31
      (BitVec.ofNat 12 (off / 8)))) : StoresRun [w] off [r] := by
  refine ⟨a64Falls_cons (a64Falls_ldStImm hd) (by simp), ?_⟩
  intro code s hc
  have he := ExecA64.ldStImm (s := s) (load := false) (rt := BitVec.ofNat 5 r) (rn := 31)
    (off := BitVec.ofNat 12 (off / 8))
  have hst := a64_step (codeAt_head hc) hd he
  refine star_one ?_
  convert hst using 1
  simp only [A64St.transfer64, A64St.rsp, A64St.rz, A64St.adv, Bool.false_eq_true, ite_false,
    ite_true, r5_of_lt r hr, r5_ofNat_toNat r (by omega), scaled_addr _ _ h8 h]
  simp [storeSeq]

theorem ldr_one {w : BitVec 32} {r off : Nat} (hr : r < 31) (h8 : off % 8 = 0) (h : off < 32768)
    (hd : decodeA64 w = some (.ldStImm true false (BitVec.ofNat 5 r) 31
      (BitVec.ofNat 12 (off / 8)))) : LoadsRun [w] off [r] := by
  refine ⟨a64Falls_cons (a64Falls_ldStImm hd) (by simp), ?_⟩
  intro code s hc
  have he := ExecA64.ldStImm (s := s) (load := true) (rt := BitVec.ofNat 5 r) (rn := 31)
    (off := BitVec.ofNat 12 (off / 8))
  have hst := a64_step (codeAt_head hc) hd he
  refine star_one ?_
  convert hst using 1
  simp only [A64St.transfer64, A64St.rsp, A64St.wz, A64St.adv, ite_true,
    r5_of_lt r hr, r5_ofNat_toNat r (by omega), scaled_addr _ _ h8 h, ite_false]
  simp [loadSeq]

theorem pair_addr (sp : BitVec 64) (off : Nat) (h8 : off % 8 = 0) (h : off ≤ 504) :
    sp + (BitVec.ofNat 7 (off / 8)).signExtend 64 <<< 3 = sp + BitVec.ofNat 64 off := by
  congr 1
  have hlt : off / 8 < 64 := by omega
  have hm : (BitVec.ofNat 7 (off / 8)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem stp_one {w : BitVec 32} {r1 r2 off : Nat} (hr1 : r1 < 31) (hr2 : r2 < 31)
    (h8 : off % 8 = 0) (h : off ≤ 504)
    (hd : decodeA64 w = some (.pair false 2 (BitVec.ofNat 5 r1) (BitVec.ofNat 5 r2) 31
      (BitVec.ofNat 7 (off / 8)))) : StoresRun [w] off [r1, r2] := by
  refine ⟨a64Falls_cons (a64Falls_pair hd) (by simp), ?_⟩
  intro code s hc
  have he := ExecA64.pair (s := s) (load := false) (mode := 2) (rt1 := BitVec.ofNat 5 r1)
    (rt2 := BitVec.ofNat 5 r2) (rn := 31) (imm7 := BitVec.ofNat 7 (off / 8)) (by decide)
    (by simp) (by decide)
  have hst := a64_step (codeAt_head hc) hd he
  refine star_one ?_
  convert hst using 1
  simp only [A64St.pairExec, A64St.rsp, A64St.rz, A64St.adv, Bool.false_eq_true, ite_false,
    ite_true, r5_of_lt r1 hr1, r5_of_lt r2 hr2, r5_ofNat_toNat r1 (by omega),
    r5_ofNat_toNat r2 (by omega), pair_addr _ _ h8 h, show (2 : BitVec 2) ≠ 1 by decide]
  simp [storeSeq, add_assoc, BitVec.ofNat_add]

theorem ldp_one {w : BitVec 32} {r1 r2 off : Nat} (hr1 : r1 < 31) (hr2 : r2 < 31) (hne : r1 ≠ r2)
    (h8 : off % 8 = 0) (h : off ≤ 504)
    (hd : decodeA64 w = some (.pair true 2 (BitVec.ofNat 5 r1) (BitVec.ofNat 5 r2) 31
      (BitVec.ofNat 7 (off / 8)))) : LoadsRun [w] off [r1, r2] := by
  refine ⟨a64Falls_cons (a64Falls_pair hd) (by simp), ?_⟩
  intro code s hc
  have hne5 : BitVec.ofNat 5 r1 ≠ BitVec.ofNat 5 r2 := by
    intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
  have he := ExecA64.pair (s := s) (load := true) (mode := 2) (rt1 := BitVec.ofNat 5 r1)
    (rt2 := BitVec.ofNat 5 r2) (rn := 31) (imm7 := BitVec.ofNat 7 (off / 8)) (by decide)
    (fun _ => hne5) (by decide)
  have hst := a64_step (codeAt_head hc) hd he
  refine star_one ?_
  convert hst using 1
  simp only [A64St.pairExec, A64St.rsp, A64St.wz, A64St.adv, ite_false,
    ite_true, r5_of_lt r1 hr1, r5_of_lt r2 hr2, r5_ofNat_toNat r1 (by omega),
    r5_ofNat_toNat r2 (by omega), pair_addr _ _ h8 h, show (2 : BitVec 2) ≠ 1 by decide]
  simp [loadSeq, add_assoc, BitVec.ofNat_add]

/-! ## Scalar and loop helpers -/

theorem isub_ok {ty} (x y : IScalar ty) (h : IScalar.inBounds ty (x.val - y.val)) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have e := IScalar.sub_equiv x y
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.2.1⟩
  · exact absurd h e
  · exact e.elim

/-- Total correctness of an Aeneas `loop` from an invariant and a decreasing measure. -/
theorem loop_tot {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∃ y, body x = ok (.done y) ∧ Q y) ∨
      (∃ x', body x = ok (.cont x') ∧ I x' ∧ μ x' < μ x)) :
    ∀ x, I x → ∃ y, loop body x = ok y ∧ Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rw [loop.eq_1]
    rcases hstep x hx with ⟨y, hb, hq⟩ | ⟨x', hb, hi, hμ⟩
    · exact ⟨y, by rw [hb, bind_ok], hq⟩
    · obtain ⟨y, hl, hq⟩ := ih (μ x') (h ▸ hμ) x' rfl hi
      exact ⟨y, by rw [hb, bind_ok]; exact hl, hq⟩

theorem u8_r5 (t : Std.U8) (h : t.val < 32) : t.bv.setWidth 5 = BitVec.ofNat 5 t.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

theorem sp_r5 : encode.aarch64.SP.bv.setWidth 5 = 31 := by
  rw [encode.aarch64.SP]; decide

theorem lr_val : (encode.aarch64.LR).val = 30 := by rw [encode.aarch64.LR]; rfl

theorem i32_sdiv8_field (off : Std.I32) (h0 : 0 ≤ off.val) (h : off.val < 1024) :
    (off.bv.sdiv 8#32).setWidth 7 = BitVec.ofNat 7 (off.val.toNat / 8) := by
  obtain ⟨q, hq, vq⟩ := i32_div8_val off
  have hq' : q = ⟨off.bv.sdiv 8#32⟩ := by rw [i32_div8] at hq; simpa using hq.symm
  subst hq'
  have hv : (off.bv.sdiv 8#32).toInt = off.val.tdiv 8 := vq
  rw [Int.tdiv_eq_ediv_of_nonneg h0] at hv
  apply BitVec.eq_of_toNat_eq
  have c := BitVec.toInt_eq_toNat_cond (off.bv.sdiv 8#32)
  have b := (off.bv.sdiv 8#32).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  split at c <;> omega

/-! ## Slot transfers emitted by `store` / `load` / `stp_off` / `ldp_off` (base `SP`) -/

/-- Offsets of the frame slots: non-negative multiples of 8 whose `ldr`/`str` scaled field
fits. -/
def SlotOff (off : Std.I32) : Prop := 0 ≤ off.val ∧ off.val % 8 = 0 ∧ off.val ≤ 32760

theorem slotOff_scaled {off : Std.I32} (h : SlotOff off) : ScaledOff off :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem store_slot (e : encode.aarch64.A64Emitter) (t : Std.U8) (off : Std.I32) (ht : t.val < 31)
    (hs : SlotOff off) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.store e t encode.aarch64.SP off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ StoresRun [w] off.val.toNat [t.val] := by
  obtain ⟨e', w, he, hb, hd⟩ := store_scaled_spec e t encode.aarch64.SP off (by omega)
    (slotOff_scaled hs) h
  rw [u8_r5 t (by omega), sp_r5] at hd
  exact ⟨e', w, he, hb, str_one ht (by have := hs.2.1; omega) (by have := hs.2.2; omega) hd⟩

theorem load_slot (e : encode.aarch64.A64Emitter) (t : Std.U8) (off : Std.I32) (ht : t.val < 31)
    (hs : SlotOff off) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.load e t encode.aarch64.SP off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ LoadsRun [w] off.val.toNat [t.val] := by
  obtain ⟨e', w, he, hb, hd⟩ := load_scaled_spec e t encode.aarch64.SP off (by omega)
    (slotOff_scaled hs) h
  rw [u8_r5 t (by omega), sp_r5] at hd
  exact ⟨e', w, he, hb, ldr_one ht (by have := hs.2.1; omega) (by have := hs.2.2; omega) hd⟩

theorem stp_slot (a b : Std.U8) (off : Std.I32) (ha : a.val < 31) (hb : b.val < 31)
    (h0 : 0 ≤ off.val) (h8 : off.val % 8 = 0) (h : off.val ≤ 504) :
    ∃ w, encode.aarch64.stp_off a b encode.aarch64.SP off = ok w ∧
      StoresRun [w.bv] off.val.toNat [a.val, b.val] := by
  obtain ⟨w, hw, hd⟩ := stp_off_spec a b encode.aarch64.SP off
  rw [u8_r5 a (by omega), u8_r5 b (by omega), sp_r5, i32_sdiv8_field off h0 (by omega)] at hd
  exact ⟨w, hw, stp_one ha hb (by omega) (by omega) hd⟩

theorem ldp_slot (a b : Std.U8) (off : Std.I32) (ha : a.val < 31) (hb : b.val < 31)
    (hab : a.val ≠ b.val) (h0 : 0 ≤ off.val) (h8 : off.val % 8 = 0) (h : off.val ≤ 504) :
    ∃ w, encode.aarch64.ldp_off a b encode.aarch64.SP off = ok w ∧
      LoadsRun [w.bv] off.val.toNat [a.val, b.val] := by
  obtain ⟨w, hw, hd⟩ := ldp_off_spec a b encode.aarch64.SP off
  rw [u8_r5 a (by omega), u8_r5 b (by omega), sp_r5, i32_sdiv8_field off h0 (by omega)] at hd
  exact ⟨w, hw, ldp_one ha hb hab (by omega) (by omega) hd⟩

theorem hcast_i32_small {ty} (x : UScalar ty) (h : x.val < 2 ^ 31) :
    (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  show Int.bmod (x.val : Int) (2 ^ 32) = x.val
  apply Int.bmod_eq_of_le <;> omega

theorem take_add_two {α} (L : List α) (k : Nat) (h : k + 1 < L.length) :
    L.take (k + 2) = L.take k ++ [L[k], L[k + 1]] := by
  have h1 := List.take_succ_eq_append_getElem (l := L) (i := k + 1) h
  have h2 := List.take_succ_eq_append_getElem (l := L) (i := k) (by omega)
  rw [h2] at h1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1
  exact h1

theorem take_add_one {α} (L : List α) (k : Nat) (h : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := List.take_succ_eq_append_getElem h

theorem flat_append2 (ws : List (BitVec 32)) (a b : List (BitVec 32)) :
    ((ws ++ a ++ b).map le32).flatten = (ws.map le32).flatten ++ (a.map le32).flatten ++
      (b.map le32).flatten := by simp

theorem arr7_len {α} (a : Std.Array α 7#usize) : a.val.length = 7 := by
  rw [Std.Array.length_eq]; rfl

/-- Frame-slot layout facts the store/load loops rely on: `csrs[j]` holds `L[j]` (registers
below 31, pairwise distinct), the slots `base + 8j` are scaled-encodable. -/
structure SlotLayout (csrs : Std.Array Std.U8 7#usize) (n : Std.Usize) (base : Std.I32)
    (L : List Nat) : Prop where
  len : L.length = n.val
  n7 : n.val ≤ 7
  get : ∀ j (h : j < n.val), (csrs.val[j]'(by rw [arr7_len]; omega)).val =
    L[j]'(by omega)
  lt : ∀ r ∈ L, r < 31
  nodup : L.Nodup
  b0 : 0 ≤ base.val
  b8 : base.val % 8 = 0
  top : base.val + 8 * n.val ≤ 32760

theorem csrs_index (csrs : Std.Array Std.U8 7#usize) (n : Std.Usize) (base : Std.I32)
    (L : List Nat) (hl : SlotLayout csrs n base L) (k : Std.Usize) (hk : k.val < n.val) :
    ∃ c, Std.Array.index_usize csrs k = ok c ∧ c.val = L[k.val]'(by rw [hl.len]; exact hk) ∧
      c.val < 31 := by
  have hlen : k.val < csrs.val.length := by rw [arr7_len]; have := hl.n7; omega
  have hk' : k.val < L.length := by rw [hl.len]; exact hk
  refine ⟨csrs.val[k.val], ?_, hl.get k.val hk, ?_⟩
  swap
  · rw [hl.get k.val hk]; exact hl.lt _ (List.getElem_mem hk')
  unfold Std.Array.index_usize
  rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlen]

theorem i32_ge0 (x : Std.I32) (h : 0 ≤ x.val) : x >= 0#i32 := by
  show (0#i32 : Std.I32).val ≤ x.val; simpa using h

theorem i32_le504 (x : Std.I32) : x <= 504#i32 ↔ x.val ≤ 504 := by
  show x.val ≤ (504#i32 : Std.I32).val ↔ _; simp

/-- The pair step of the `FrameEnter` store loop: `k + 1 < n` stores `L[k]`, `L[k+1]` at
`base + 8k` with one `stp` or two `str`. -/
theorem enter_pair (e : encode.aarch64.A64Emitter) (csrs : Std.Array Std.U8 7#usize)
    (n : Std.Usize) (base : Std.I32) (L : List Nat) (hl : SlotLayout csrs n base L)
    (k i : Std.Usize) (hi : i.val = k.val + 1) (hin : i.val < n.val)
    (hbuf : e.buf.val.length + 8 ≤ U32.max) (off : Std.I32) (hoff : off.val = base.val + k.val * 8) :
    ∃ e1 ws, (if off >= 0#i32 then
        if off <= 504#i32 then do
          let i3 ← Std.Array.index_usize csrs k
          let i4 ← Std.Array.index_usize csrs i
          let i5 ← encode.aarch64.stp_off i3 i4 encode.aarch64.SP off
          encode.aarch64.A64Emitter.w e i5
        else do
          let i3 ← Std.Array.index_usize csrs k
          let e2 ← encode.aarch64.A64Emitter.store e i3 encode.aarch64.SP off
          let i4 ← Std.Array.index_usize csrs i
          let i5 ← off + 8#i32
          encode.aarch64.A64Emitter.store e2 i4 encode.aarch64.SP i5
      else do
        let i3 ← Std.Array.index_usize csrs k
        let e2 ← encode.aarch64.A64Emitter.store e i3 encode.aarch64.SP off
        let i4 ← Std.Array.index_usize csrs i
        let i5 ← off + 8#i32
        encode.aarch64.A64Emitter.store e2 i4 encode.aarch64.SP i5) = ok e1 ∧
      e1.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 2 ∧
      StoresRun ws off.val.toNat [L[k.val]'(by rw [hl.len]; omega),
        L[k.val + 1]'(by rw [hl.len]; omega)] := by
  have hb0 := hl.b0; have hb8 := hl.b8; have htop := hl.top; have hn7 := hl.n7
  obtain ⟨a, ha, hav, ha31⟩ := csrs_index csrs n base L hl k (by omega)
  obtain ⟨b, hb, hbv, hb31⟩ := csrs_index csrs n base L hl i hin
  simp only [hi] at hbv
  rw [if_pos (i32_ge0 off (by omega))]
  by_cases h504 : off.val ≤ 504
  · rw [if_pos ((i32_le504 off).2 h504)]
    obtain ⟨w, hw, hrun⟩ := stp_slot a b off ha31 hb31 (by omega) (by omega) h504
    obtain ⟨e1, he1, hb1⟩ := w_spec e w (by omega)
    refine ⟨e1, [w.bv], by simp only [ha, hb, hw, bind_ok, he1], by simp [hb1], by simp, ?_⟩
    rw [hav, hbv] at hrun; exact hrun
  · rw [if_neg (fun h => h504 ((i32_le504 off).1 h))]
    obtain ⟨o8, ho8, vo8⟩ := iadd_ok off 8#i32 (by
      simp only [IScalar.inBounds]; simp; omega)
    obtain ⟨e1, w1, he1, hb1, hr1⟩ := store_slot e a off ha31 ⟨by omega, by omega, by omega⟩
      (by omega)
    obtain ⟨e2, w2, he2, hb2, hr2⟩ := store_slot e1 b o8 hb31
      ⟨by simp at vo8; omega, by simp at vo8; omega, by simp at vo8; omega⟩
      (by rw [hb1]; simp [le32]; omega)
    refine ⟨e2, [w1, w2], by simp only [ha, hb, he1, ho8, he2, bind_ok], by
      rw [hb2, hb1]; simp, by simp, ?_⟩
    rw [hav] at hr1; rw [hbv] at hr2
    have := storesRun_append (ws1 := [w1]) (ws2 := [w2]) hr1
      (by convert hr2 using 2; simp at vo8 ⊢; omega)
    simpa using this

theorem pair_offset (base : Std.I32) (k : Std.Usize) (hb0 : 0 ≤ base.val)
    (hk : k.val ≤ 7) (htop : base.val + 8 * k.val ≤ 32760) :
    ∃ c i2 off, lift (UScalar.hcast .I32 k) = ok c ∧ c * 8#i32 = ok i2 ∧ base + i2 = ok off ∧
      off.val = base.val + k.val * 8 := by
  have hc : (UScalar.hcast .I32 k).val = k.val := hcast_i32_small k (by omega)
  obtain ⟨i2, h2, v2⟩ := imul_ok (UScalar.hcast .I32 k) 8#i32 (by
    rw [hc]; simp [I32.min, I32.numBits]; omega) (by rw [hc]; simp [I32.max, I32.numBits]; omega)
  obtain ⟨off, h3, v3⟩ := iadd_ok base i2 (by
    simp only [IScalar.inBounds, v2, hc]; simp; omega)
  refine ⟨_, i2, off, rfl, h2, h3, ?_⟩
  rw [v3, v2, hc]; simp

/-- The `FrameEnter` pair loop (`emit_op_loop1`): stores `L[0..k)` at `base + 8j`, ending
with `k ≤ n ≤ k + 1`. -/
theorem enter_loop1 (e0 : encode.aarch64.A64Emitter) (csrs : Std.Array Std.U8 7#usize)
    (n : Std.Usize) (base : Std.I32) (L : List Nat) (hl : SlotLayout csrs n base L)
    (hbuf : e0.buf.val.length + 64 ≤ U32.max) :
    ∃ e2 k ws, encode.aarch64.emit_op_loop1 e0 csrs n base 0#usize = ok (e2, k) ∧
      k.val ≤ n.val ∧ n.val ≤ k.val + 1 ∧
      e2.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ k.val ∧
      StoresRun ws base.val.toNat (L.take k.val) := by
  have hb0 := hl.b0; have htop := hl.top; have hn7 := hl.n7
  let I : encode.aarch64.A64Emitter × Std.Usize → Prop := fun x =>
    x.2.val ≤ n.val ∧ ∃ ws, x.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      ws.length ≤ x.2.val ∧ StoresRun ws base.val.toNat (L.take x.2.val)
  let Q : encode.aarch64.A64Emitter × Std.Usize → Prop := fun x =>
    x.2.val ≤ n.val ∧ n.val ≤ x.2.val + 1 ∧ ∃ ws, x.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      ws.length ≤ x.2.val ∧ StoresRun ws base.val.toNat (L.take x.2.val)
  have H := loop_tot (fun (p : encode.aarch64.A64Emitter × Std.Usize) =>
      encode.aarch64.emit_op_loop1.body csrs n base p.1 p.2) (fun p => n.val + 2 - p.2.val) I Q
    (by
      rintro ⟨e1, k1⟩ ⟨hk, ws, hb, hwl, hrun⟩
      dsimp only at hk hb hwl hrun ⊢
      obtain ⟨i, hi, vi⟩ := uadd_ok k1 1#usize (by
        have := usize_max_ge; simp; omega)
      have vi' : i.val = k1.val + 1 := by simpa using vi
      simp only [encode.aarch64.emit_op_loop1.body, hi, bind_ok]
      by_cases hin : i < n
      · have hin' : i.val < n.val := hin
        rw [if_pos hin]
        obtain ⟨c, i2, off, hc, h2, h3, voff⟩ := pair_offset base k1 hb0 (by omega) (by omega)
        have hbuf1 : e1.buf.val.length + 8 ≤ U32.max := by
          rw [hb, List.length_append, flat_len]; omega
        obtain ⟨e2, ws2, he2, hb2, hl2, hr2⟩ :=
          enter_pair e1 csrs n base L hl k1 i vi' hin' hbuf1 off voff
        obtain ⟨k2, hk2, vk2⟩ := uadd_ok k1 2#usize (by
          have := usize_max_ge; simp; omega)
        have hk2' : k2.val = k1.val + 2 := by simpa using vk2
        simp only [hc, h2, h3, bind_ok, he2, hk2]
        right
        refine ⟨(e2, k2), rfl, ⟨by dsimp only; omega, ws ++ ws2, by rw [hb2, hb]; simp, by
          dsimp only; simp only [List.length_append]; omega, ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [hk2', take_add_two L k1.val (by rw [hl.len]; omega)]
        refine storesRun_append hrun ?_
        convert hr2 using 2
        rw [voff, List.length_take, hl.len, Nat.min_eq_left hk]; omega
      · rw [if_neg hin]
        left
        refine ⟨(e1, k1), rfl, hk, ?_, ws, hb, hwl, hrun⟩
        have : ¬ (i.val < n.val) := hin
        dsimp only; omega)
    (e0, 0#usize) ⟨by simp, [], by simp, by simp, by simpa using storesRun_nil _⟩
  obtain ⟨⟨e2, k⟩, hloop, hk1, hk2, ws, hb, hwl, hrun⟩ := H
  exact ⟨e2, k, ws, hloop, hk1, hk2, hb, hwl, hrun⟩

/-- The pair step of the `FrameExit` load loop: `k + 1 < n` loads `L[k]`, `L[k+1]` at
`base + 8k` with one `ldp` or two `ldr`. -/
theorem exit_pair (e : encode.aarch64.A64Emitter) (csrs : Std.Array Std.U8 7#usize)
    (n : Std.Usize) (base : Std.I32) (L : List Nat) (hl : SlotLayout csrs n base L)
    (k i : Std.Usize) (hi : i.val = k.val + 1) (hin : i.val < n.val)
    (hbuf : e.buf.val.length + 8 ≤ U32.max) (off : Std.I32) (hoff : off.val = base.val + k.val * 8) :
    ∃ e1 ws, (if off >= 0#i32 then
        if off <= 504#i32 then do
          let i3 ← Std.Array.index_usize csrs k
          let i4 ← Std.Array.index_usize csrs i
          let i5 ← encode.aarch64.ldp_off i3 i4 encode.aarch64.SP off
          encode.aarch64.A64Emitter.w e i5
        else do
          let i3 ← Std.Array.index_usize csrs k
          let e2 ← encode.aarch64.A64Emitter.load e i3 encode.aarch64.SP off
          let i4 ← Std.Array.index_usize csrs i
          let i5 ← off + 8#i32
          encode.aarch64.A64Emitter.load e2 i4 encode.aarch64.SP i5
      else do
        let i3 ← Std.Array.index_usize csrs k
        let e2 ← encode.aarch64.A64Emitter.load e i3 encode.aarch64.SP off
        let i4 ← Std.Array.index_usize csrs i
        let i5 ← off + 8#i32
        encode.aarch64.A64Emitter.load e2 i4 encode.aarch64.SP i5) = ok e1 ∧
      e1.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 2 ∧
      LoadsRun ws off.val.toNat [L[k.val]'(by rw [hl.len]; omega),
        L[k.val + 1]'(by rw [hl.len]; omega)] := by
  have hb0 := hl.b0; have hb8 := hl.b8; have htop := hl.top; have hn7 := hl.n7
  obtain ⟨a, ha, hav, ha31⟩ := csrs_index csrs n base L hl k (by omega)
  obtain ⟨b, hb, hbv, hb31⟩ := csrs_index csrs n base L hl i hin
  simp only [hi] at hbv
  rw [if_pos (i32_ge0 off (by omega))]
  by_cases h504 : off.val ≤ 504
  · rw [if_pos ((i32_le504 off).2 h504)]
    obtain ⟨w, hw, hrun⟩ := ldp_slot a b off ha31 hb31 (by
      rw [hav, hbv]; intro heq
      have := (List.Nodup.getElem_inj_iff hl.nodup).1 heq; omega) (by omega) (by omega) h504
    obtain ⟨e1, he1, hb1⟩ := w_spec e w (by omega)
    refine ⟨e1, [w.bv], by simp only [ha, hb, hw, bind_ok, he1], by simp [hb1], by simp, ?_⟩
    rw [hav, hbv] at hrun; exact hrun
  · rw [if_neg (fun h => h504 ((i32_le504 off).1 h))]
    obtain ⟨o8, ho8, vo8⟩ := iadd_ok off 8#i32 (by
      simp only [IScalar.inBounds]; simp; omega)
    obtain ⟨e1, w1, he1, hb1, hr1⟩ := load_slot e a off ha31 ⟨by omega, by omega, by omega⟩
      (by omega)
    obtain ⟨e2, w2, he2, hb2, hr2⟩ := load_slot e1 b o8 hb31
      ⟨by simp at vo8; omega, by simp at vo8; omega, by simp at vo8; omega⟩
      (by rw [hb1]; simp [le32]; omega)
    refine ⟨e2, [w1, w2], by simp only [ha, hb, he1, ho8, he2, bind_ok], by
      rw [hb2, hb1]; simp, by simp, ?_⟩
    rw [hav] at hr1; rw [hbv] at hr2
    have := loadsRun_append (ws1 := [w1]) (ws2 := [w2]) hr1
      (by convert hr2 using 2; simp at vo8 ⊢; omega)
    simpa using this

/-- The `FrameExit` pair loop (`emit_frame_exit_loop1`): loads `L[0..k)` at `base + 8j`, ending
with `k ≤ n ≤ k + 1`. -/
theorem exit_loop1 (e0 : encode.aarch64.A64Emitter) (csrs : Std.Array Std.U8 7#usize)
    (n : Std.Usize) (base : Std.I32) (L : List Nat) (hl : SlotLayout csrs n base L)
    (hbuf : e0.buf.val.length + 64 ≤ U32.max) :
    ∃ e2 k ws, encode.aarch64.emit_frame_exit_loop1 e0 csrs n base 0#usize = ok (e2, k) ∧
      k.val ≤ n.val ∧ n.val ≤ k.val + 1 ∧
      e2.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ k.val ∧
      LoadsRun ws base.val.toNat (L.take k.val) := by
  have hb0 := hl.b0; have htop := hl.top; have hn7 := hl.n7
  let I : encode.aarch64.A64Emitter × Std.Usize → Prop := fun x =>
    x.2.val ≤ n.val ∧ ∃ ws, x.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      ws.length ≤ x.2.val ∧ LoadsRun ws base.val.toNat (L.take x.2.val)
  let Q : encode.aarch64.A64Emitter × Std.Usize → Prop := fun x =>
    x.2.val ≤ n.val ∧ n.val ≤ x.2.val + 1 ∧ ∃ ws, x.1.buf.val = e0.buf.val ++ (ws.map le32).flatten ∧
      ws.length ≤ x.2.val ∧ LoadsRun ws base.val.toNat (L.take x.2.val)
  have H := loop_tot (fun (p : encode.aarch64.A64Emitter × Std.Usize) =>
      encode.aarch64.emit_frame_exit_loop1.body csrs n base p.1 p.2) (fun p => n.val + 2 - p.2.val) I Q
    (by
      rintro ⟨e1, k1⟩ ⟨hk, ws, hb, hwl, hrun⟩
      dsimp only at hk hb hwl hrun ⊢
      obtain ⟨i, hi, vi⟩ := uadd_ok k1 1#usize (by
        have := usize_max_ge; simp; omega)
      have vi' : i.val = k1.val + 1 := by simpa using vi
      simp only [encode.aarch64.emit_frame_exit_loop1.body, hi, bind_ok]
      by_cases hin : i < n
      · have hin' : i.val < n.val := hin
        rw [if_pos hin]
        obtain ⟨c, i2, off, hc, h2, h3, voff⟩ := pair_offset base k1 hb0 (by omega) (by omega)
        have hbuf1 : e1.buf.val.length + 8 ≤ U32.max := by
          rw [hb, List.length_append, flat_len]; omega
        obtain ⟨e2, ws2, he2, hb2, hl2, hr2⟩ :=
          exit_pair e1 csrs n base L hl k1 i vi' hin' hbuf1 off voff
        obtain ⟨k2, hk2, vk2⟩ := uadd_ok k1 2#usize (by
          have := usize_max_ge; simp; omega)
        have hk2' : k2.val = k1.val + 2 := by simpa using vk2
        simp only [hc, h2, h3, bind_ok, he2, hk2]
        right
        refine ⟨(e2, k2), rfl, ⟨by dsimp only; omega, ws ++ ws2, by rw [hb2, hb]; simp, by
          dsimp only; simp only [List.length_append]; omega, ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [hk2', take_add_two L k1.val (by rw [hl.len]; omega)]
        refine loadsRun_append hrun ?_
        convert hr2 using 2
        rw [voff, List.length_take, hl.len, Nat.min_eq_left hk]; omega
      · rw [if_neg hin]
        left
        refine ⟨(e1, k1), rfl, hk, ?_, ws, hb, hwl, hrun⟩
        have : ¬ (i.val < n.val) := hin
        dsimp only; omega)
    (e0, 0#usize) ⟨by simp, [], by simp, by simp, by simpa using loadsRun_nil _⟩
  obtain ⟨⟨e2, k⟩, hloop, hk1, hk2, ws, hb, hwl, hrun⟩ := H
  exact ⟨e2, k, ws, hloop, hk1, hk2, hb, hwl, hrun⟩


/-! ## The saved-CSR selection loop (`saved_csr_mask` → `csrs[0..n)`) -/

/-- The CSRs of `rs` selected by `mask` (bit `i` selects `rs[i]`), in ascending slot order
(the same recursion as `MachEv.savedCsrs`). -/
def selCsrs : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, mask => (if mask % 2 = 1 then [r] else []) ++ selCsrs rs (mask / 2)

/-- `mach::A64_CSR`. -/
def a64CsrList : List Nat := [19, 20, 21, 22, 23, 24, 25]

theorem selCsrs_snoc : ∀ (l : List Nat) (r mask : Nat),
    selCsrs (l ++ [r]) mask = selCsrs l mask ++ (if mask / 2 ^ l.length % 2 = 1 then [r] else [])
  | [], r, mask => by simp [selCsrs]
  | q :: l, r, mask => by
    simp only [List.cons_append, selCsrs, List.length_cons, List.append_assoc]
    rw [selCsrs_snoc l r (mask / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem selCsrs_length_le : ∀ (l : List Nat) (mask : Nat), (selCsrs l mask).length ≤ l.length
  | [], _ => by simp [selCsrs]
  | q :: l, mask => by
    have := selCsrs_length_le l (mask / 2)
    simp only [selCsrs, List.length_append, List.length_cons]; split <;> simp <;> omega

theorem selCsrs_mem : ∀ (l : List Nat) (mask r : Nat), r ∈ selCsrs l mask → r ∈ l
  | [], _, r, h => by simp [selCsrs] at h
  | q :: l, mask, r, h => by
    simp only [selCsrs, List.mem_append] at h
    rcases h with h | h
    · split at h <;> simp_all
    · exact List.mem_cons_of_mem _ (selCsrs_mem l _ r h)

theorem selCsrs_sublist : ∀ (l : List Nat) (mask : Nat), (selCsrs l mask).Sublist l
  | [], _ => by simp [selCsrs]
  | q :: l, mask => by
    simp only [selCsrs]
    split
    · exact (selCsrs_sublist l _).cons₂ q
    · exact (selCsrs_sublist l _).cons q

theorem u8_bit (mask : Std.U8) (c : Nat) (hc : c < 8) :
    ((mask &&& (⟨(1#u8 : Std.U8).bv <<< c⟩ : Std.U8)) != 0#u8) =
      decide (mask.val / 2 ^ c % 2 = 1) := by
  rw [show (1#u8 : Std.U8).bv = 1#8 from rfl]
  have hv : (⟨1#8 <<< c⟩ : Std.U8).val = 2 ^ c := by
    show (1#8 <<< c).toNat = 2 ^ c
    rw [BitVec.toNat_shiftLeft]; simp
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hc)]
  have hne : ((mask &&& (⟨1#8 <<< c⟩ : Std.U8)) != 0#u8) =
      decide ((mask &&& (⟨1#8 <<< c⟩ : Std.U8)).val ≠ 0) := by
    by_cases h : (mask &&& (⟨1#8 <<< c⟩ : Std.U8)) = 0#u8
    · rw [h]; simp
    · have : (mask &&& (⟨1#8 <<< c⟩ : Std.U8)).val ≠ 0 := by
        intro h0; apply h; apply UScalar.eq_of_val_eq; rw [h0]; rfl
      rw [bne_iff_ne.mpr h, decide_eq_true this]
  rw [hne, UScalar.val_and, hv, Nat.and_two_pow]
  have hp : 0 < 2 ^ c := Nat.pow_pos (by omega)
  have ht : mask.val.testBit c = decide (mask.val / 2 ^ c % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    by_cases h : mask.val / 2 ^ c % 2 = 1 <;> simp [h]
  rw [ht]
  by_cases h : mask.val / 2 ^ c % 2 = 1 <;> simp [h] <;> omega

theorem set_pad (l : List Std.U8) (m : Nat) (b : Std.U8) :
    (l ++ List.replicate (m + 1) 0#u8).set l.length b = l ++ b :: List.replicate m 0#u8 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ]; rfl


theorem arr_update_ok {α} {N : Std.Usize} (a : Std.Array α N) (i : Std.Usize) (x : α)
    (h : i.val < a.val.length) : Std.Array.update a i x = ok (a.set i x) := by
  unfold Std.Array.update
  rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rfl

theorem arr_index_ok {α} {N : Std.Usize} (a : Std.Array α N) (i : Std.Usize)
    (h : i.val < a.val.length) : Std.Array.index_usize a i = ok (a.val[i.val]) := by
  unfold Std.Array.index_usize
  rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem a64_csr_val : mach.A64_CSR.val = [19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8] := by
  rw [mach.A64_CSR]; rfl

theorem a64_csr_map : mach.A64_CSR.val.map (fun c : Std.U8 => c.val) = a64CsrList := by
  rw [a64_csr_val]; rfl

/-- The CSR selection loop (`emit_op_loop0`): `csrs[0..n)` are the masked CSRs in ascending
order, the rest stay `0`. -/
theorem csr_loop0 (mask : Std.U8) :
    ∃ csrs n, encode.aarch64.emit_op_loop0 mask mach.A64_CSR (Std.Array.repeat 7#usize 0#u8)
        0#usize 0#usize = ok (csrs, n) ∧
      n.val = (selCsrs a64CsrList mask.val).length ∧
      csrs.val.map (fun c : Std.U8 => c.val) = selCsrs a64CsrList mask.val ++
        List.replicate (7 - n.val) 0 := by
  let I : Std.Array Std.U8 7#usize × Std.Usize × Std.Usize → Prop := fun x =>
    x.2.2.val ≤ 7 ∧ x.2.1.val = (selCsrs (a64CsrList.take x.2.2.val) mask.val).length ∧
      x.1.val.map (fun c : Std.U8 => c.val) = selCsrs (a64CsrList.take x.2.2.val) mask.val ++
        List.replicate (7 - x.2.1.val) 0
  let Q : Std.Array Std.U8 7#usize × Std.Usize → Prop := fun x =>
    x.2.val = (selCsrs a64CsrList mask.val).length ∧
      x.1.val.map (fun c : Std.U8 => c.val) = selCsrs a64CsrList mask.val ++
        List.replicate (7 - x.2.val) 0
  have H := loop_tot (fun (p : Std.Array Std.U8 7#usize × Std.Usize × Std.Usize) =>
      encode.aarch64.emit_op_loop0.body mask mach.A64_CSR p.1 p.2.1 p.2.2) (fun p => 7 - p.2.2.val)
      I Q (by
    rintro ⟨csrs, n, ci⟩ ⟨hci, hn, hmap⟩
    dsimp only at hci hn hmap ⊢
    have hlen7 : (Slice.len (Std.Array.to_slice mach.A64_CSR)).val = 7 := by
      rw [Slice.len_val]; simp [Std.Array.to_slice, a64_csr_val]
    have hnle : n.val ≤ ci.val := by
      have := selCsrs_length_le (a64CsrList.take ci.val) mask.val
      have h2 : (a64CsrList.take ci.val).length ≤ ci.val := List.length_take_le _ _
      omega
    simp only [encode.aarch64.emit_op_loop0.body, lift, bind_ok]
    by_cases hlt : ci < Slice.len (Std.Array.to_slice mach.A64_CSR)
    · have hlt' : ci.val < 7 := by rw [← hlen7]; exact hlt
      rw [if_pos hlt]
      right
      rw [ushl_u_ok 1#u8 ci (by simp; omega), bind_ok]
      obtain ⟨ci1, hci1, vci1⟩ := uadd_ok ci 1#usize (by have := usize_max_ge; simp; omega)
      have vci1' : ci1.val = ci.val + 1 := by simpa using vci1
      have hbit : (1#8 <<< ci.val : BitVec 8) = 1#8 <<< ci.val := rfl
      have hsel := selCsrs_snoc (a64CsrList.take ci.val) (a64CsrList[ci.val]'(by
        simp [a64CsrList]; omega)) mask.val
      rw [← List.take_succ_eq_append_getElem (by simp [a64CsrList]; omega)] at hsel
      simp only [List.length_take, show a64CsrList.length = 7 from rfl,
        Nat.min_eq_left (by omega : ci.val ≤ 7)] at hsel
      have hb := u8_bit mask ci.val (by omega)
      by_cases hm : mask.val / 2 ^ ci.val % 2 = 1
      · have hb' : (mask &&& (⟨(1#u8 : Std.U8).bv <<< ci.val⟩ : Std.U8)) != 0#u8 := by rw [hb]; simp [hm]
        rw [if_pos hb']
        have hcl : ci.val < mach.A64_CSR.val.length := by rw [a64_csr_val]; simp; omega
        have hnl : n.val < csrs.val.length := by rw [arr7_len]; omega
        obtain ⟨n2, hn2, vn2⟩ := uadd_ok n 1#usize (by have := usize_max_ge; simp; omega)
        have vn2' : n2.val = n.val + 1 := by simpa using vn2
        simp only [arr_index_ok _ _ hcl, arr_update_ok _ _ _ hnl, hn2, hci1, bind_ok]
        refine ⟨_, rfl, ⟨by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only; rw [vci1', vn2', hsel, if_pos hm, hn]; simp
        · dsimp only
          rw [vci1', vn2', hsel, if_pos hm, Std.Array.set_val_eq]
          have hgx : (mach.A64_CSR.val[ci.val]).val = a64CsrList[ci.val]'(by
              simp [a64CsrList]; omega) := by
            have := congrArg (fun l => l[ci.val]?) a64_csr_map
            simp only [List.getElem?_map, List.getElem?_eq_getElem hcl] at this
            rw [List.getElem?_eq_getElem (by simp [a64CsrList]; omega)] at this
            simpa using this
          have hlist : csrs.val = (csrs.val.take n.val) ++ List.replicate (7 - n.val) 0#u8 := by
            apply List.ext_getElem
            · rw [arr7_len]; simp; omega
            · intro j h1 h2
              by_cases hj : j < n.val
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.getElem_replicate]
                have := congrArg (fun l => l[j]?) hmap
                simp only [List.getElem?_map, List.getElem?_eq_getElem h1] at this
                rw [List.getElem?_append_right (by rw [← hn]; omega)] at this
                simp only [List.getElem?_replicate] at this
                have h0 : (csrs.val[j]).val = 0 := by
                  split at this <;> simp_all
                exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
          have hpre : (csrs.val.take n.val).map (fun c : Std.U8 => c.val) =
              selCsrs (a64CsrList.take ci.val) mask.val := by
            have := congrArg (List.take n.val) hmap
            rw [← List.map_take, hn, List.take_left' (by simp)] at this
            rw [hn]; exact this
          have hl : (csrs.val.take n.val).length = n.val := by simp [arr7_len]; omega
          have key := set_pad (csrs.val.take n.val) (7 - (n.val + 1)) (mach.A64_CSR.val[ci.val])
          rw [hl] at key
          rw [hlist, show 7 - n.val = (7 - (n.val + 1)) + 1 by omega, key]
          simp only [List.map_append, List.map_cons, hpre, hgx, List.map_replicate,
            List.append_assoc, List.cons_append, List.nil_append]
          rfl
      · have hb' : ¬ ((mask &&& (⟨(1#u8 : Std.U8).bv <<< ci.val⟩ : Std.U8)) != 0#u8) := by rw [hb]; simp [hm]
        rw [if_neg hb']
        simp only [hci1, bind_ok]
        refine ⟨_, rfl, ⟨by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only; rw [vci1', hsel, if_neg hm, hn]; simp
        · dsimp only; rw [vci1', hsel, if_neg hm, hmap]; simp
    · rw [if_neg hlt]
      left
      have hci7 : ci.val = 7 := by
        have : ¬ (ci.val < 7) := by rw [← hlen7]; exact hlt
        omega
      refine ⟨(csrs, n), rfl, ?_, ?_⟩ <;> dsimp only
      · rw [hn, hci7]; rfl
      · rw [hmap, hci7]; rfl)
    (Std.Array.repeat 7#usize 0#u8, 0#usize, 0#usize) ⟨by simp, by simp [selCsrs], by
      simp [selCsrs]⟩
  obtain ⟨⟨csrs, n⟩, hl, hn, hmap⟩ := H
  exact ⟨csrs, n, hl, hn, hmap⟩

theorem exit_loop0_eq : encode.aarch64.emit_frame_exit_loop0 = encode.aarch64.emit_op_loop0 := by
  funext mask all csrs n ci
  unfold encode.aarch64.emit_frame_exit_loop0 encode.aarch64.emit_op_loop0
    encode.aarch64.emit_frame_exit_loop0.body encode.aarch64.emit_op_loop0.body
  rfl


/-! ## `sp_adjust` -/

/-- `SP ± frame`. -/
def spMove (sub : Bool) (sp : BitVec 64) (frame : Nat) : BitVec 64 :=
  if sub then sp - BitVec.ofNat 64 frame else sp + BitVec.ofNat 64 frame

theorem star_eq {L : LTS} {s t t' : L.St} (h : Star L s [] t) (e : t = t') : Star L s [] t' :=
  e ▸ h

theorem sp_word_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {sub lsl : Bool}
    {imm12 : BitVec 12} (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.addSubImm sub false lsl 31 31 imm12)) :
    (a64LTS code).step s none
      { s with pc := s.pc + 4,
               sp := spMove sub s.sp (imm12.toNat * (if lsl then 4096 else 1)) } := by
  have he := ExecA64.addSubImm (s := s) (sub := sub) (flags := false) (lsl := lsl) (rd := 31)
    (rn := 31) (imm12 := imm12)
  have hb : imm12.setWidth 64 <<< (if lsl then 12 else 0) =
      BitVec.ofNat 64 (imm12.toNat * (if lsl then 4096 else 1)) := by
    apply BitVec.eq_of_toNat_eq
    have := imm12.isLt
    cases lsl <;> simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega
  convert a64_step hc hd he using 1
  simp only [A64St.wsp, A64St.rsp, A64St.adv, Bool.false_eq_true, ite_false, ite_true, hb, spMove]

theorem sp_adjust_run (e : encode.aarch64.A64Emitter) (sub : Bool) (frame : Std.U32)
    (h0 : frame.val ≠ 0) (h24 : frame.val < 2 ^ 24) (hbuf : e.buf.val.length + 8 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.sp_adjust e sub frame = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 2 ∧ (∀ w ∈ ws, A64Falls w) ∧
      ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length, sp := spMove sub s.sp frame.val } := by
  have hlo : (frame &&& 4095#u32).val = frame.val % 4096 := by
    rw [UScalar.val_and]
    show frame.val &&& (2 ^ 12 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (⟨frame.bv >>> 12⟩ : Std.U32).val = frame.val / 4096 := by
    show (frame.bv >>> 12).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨wl, hwl, hdl⟩ := addsub_imm_spec sub false encode.aarch64.SP encode.aarch64.SP
    (frame &&& 4095#u32) false
  rw [sp_r5] at hdl
  have hlo12 : ((frame &&& 4095#u32).bv.setWidth 12).toNat = frame.val % 4096 := by
    rw [BitVec.toNat_setWidth]; show (frame &&& 4095#u32).val % 2 ^ 12 = _
    rw [hlo]; omega
  have spm : ∀ (sp : BitVec 64) (a b : Nat), spMove sub (spMove sub sp a) b = spMove sub sp (a + b) := by
    intro sp a b; cases sub <;> simp [spMove, BitVec.ofNat_add] <;> ring
  unfold encode.aarch64.A64Emitter.sp_adjust
  by_cases hbig : frame >= 4096#u32
  · have hbig' : 4096 ≤ frame.val := hbig
    obtain ⟨wh, hwh, hdh⟩ := addsub_imm_spec sub false encode.aarch64.SP encode.aarch64.SP
      ⟨frame.bv >>> 12⟩ true
    rw [sp_r5] at hdh
    have hhi12 : ((⟨frame.bv >>> 12⟩ : Std.U32).bv.setWidth 12).toNat = frame.val / 4096 := by
      rw [BitVec.toNat_setWidth]; show (⟨frame.bv >>> 12⟩ : Std.U32).val % 2 ^ 12 = _
      rw [hhi]; omega
    obtain ⟨e1, he1, hb1⟩ := w_spec e wh (by omega)
    simp (disch := decide) only [hbig, ite_true, ushr_lit, bind_ok, hwh, he1, lift]
    by_cases hz : (frame &&& 4095#u32) != 0#u32
    · obtain ⟨e2, he2, hb2⟩ := w_spec e1 wl (by rw [hb1]; simp [le32]; omega)
      simp only [hz, ite_true, hwl, bind_ok, he2]
      refine ⟨e2, [wh.bv, wl.bv], rfl, by rw [hb2, hb1]; simp, by simp,
        a64Falls_cons (a64Falls_addSubImm hdh) (a64Falls_cons (a64Falls_addSubImm hdl) (by simp)), ?_⟩
      intro code s hc
      have s1 := sp_word_step (codeAt_head hc) hdh
      let t : A64St := { s with pc := s.pc + 4, sp := spMove sub s.sp (((⟨frame.bv >>> 12⟩ : Std.U32).bv.setWidth 12).toNat * (if true then 4096 else 1)) }
      have s2 := sp_word_step (s := t) (codeAt_head (codeAt_tail hc)) hdl
      have := star_trans0 (star_one s1) (star_one s2)
      refine star_eq this ?_
      simp only [t, ite_true, ite_false, Bool.false_eq_true, hhi12, hlo12, spm, List.length_cons,
        List.length_nil]
      congr 2 <;> omega
    · have hz' : frame.val % 4096 = 0 := by
        rw [← hlo]; by_contra hc; apply hz
        simp only [bne_iff_ne, ne_eq]; intro h; apply hc; rw [h]; rfl
      simp only [hz, Bool.false_eq_true, ite_false]
      have hf0 : ¬ (frame = 0#u32) := fun h => h0 (by rw [h]; rfl)
      simp only [hf0, ite_false]
      refine ⟨e1, [wh.bv], rfl, by rw [hb1]; simp, by simp,
        a64Falls_cons (a64Falls_addSubImm hdh) (by simp), ?_⟩
      intro code s hc
      have s1 := sp_word_step (codeAt_head hc) hdh
      refine star_eq (star_one s1) ?_
      simp only [ite_true, hhi12, List.length_cons, List.length_nil]
      congr 2; omega
  · have hsmall : frame.val < 4096 := by
      have : ¬ (4096 ≤ frame.val) := hbig
      omega
    have hz : (frame &&& 4095#u32) != 0#u32 := by
      simp only [bne_iff_ne, ne_eq]; intro h
      have := congrArg UScalar.val h; rw [hlo] at this; simp at this; omega
    obtain ⟨e1, he1, hb1⟩ := w_spec e wl (by omega)
    simp only [hbig, ite_false, hz, ite_true, hwl, bind_ok, he1, lift]
    refine ⟨e1, [wl.bv], rfl, by rw [hb1]; simp, by simp,
      a64Falls_cons (a64Falls_addSubImm hdl) (by simp), ?_⟩
    intro code s hc
    have s1 := sp_word_step (codeAt_head hc) hdl
    refine star_eq (star_one s1) ?_
    simp only [Bool.false_eq_true, ite_false, hlo12, List.length_cons, List.length_nil]
    congr 2; omega



end BeamcProofs.Sim
