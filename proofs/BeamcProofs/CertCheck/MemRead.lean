import BeamcCore.CertCheck.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Sim.MachToIsa.Memory

/-!
# Calibration sample: versioned memory, `certcheck_mach.mem_read` (rule 5)

Two parts (V2, widening calibration 12-13):

* **The memory arithmetic** (`bytes_disjoint`, `write64_readSized_of_disjoint`): `disjoint`'s
  same-base test — `kb - ka ≥ wa` and `ka - kb ≥ wb`, both mod 2^64 — makes the byte ranges
  `A + [0, wa)` and `B + [0, wb)` disjoint mod 2^64, so a 64-bit store at `A` leaves the
  `wb`-byte read at `B` unchanged (`Memory.write64` / `readSized`, the model MachEv uses).
* **The extracted loop** (`mem_read_loop_spec`): when `mem_read`'s backward scan stops on a write
  (`done`), the value it returns is the value of a write `k` whose address node is the read's or
  has the same `base_off`, with the same width, and every later write was found `disjoint` from
  the read; when it runs off the front, every write was `disjoint` (the read sees the epoch's
  entry memory).

Joining the two (a `DenoteW` statement of `mem_read`'s result) needs a functional valuation of
the address nodes (one word per node on the path) and the semantics of `base_off`; see the
calibration notes.
-/

namespace BeamcProofs.CertCheck.MemRead

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim

/-! ## Memory arithmetic -/

/-- **Modular byte-range disjointness**: with `B - A ≥ wa` and `A - B ≥ wb` (mod 2^64), no byte
`A + i` (`i < wa`) is a byte `B + j` (`j < wb`). -/
theorem bytes_disjoint {A B : BitVec 64} {wa wb : Nat} (hab : wa ≤ (B - A).toNat)
    (hba : wb ≤ (A - B).toNat) {i j : Nat} (hi : i < wa) (hj : j < wb) :
    A + BitVec.ofNat 64 i ≠ B + BitVec.ofNat 64 j := by
  intro h
  have hi' : i < 2 ^ 64 := by
    have := (B - A).isLt; omega
  have hj' : j < 2 ^ 64 := by
    have := (A - B).isLt; omega
  have e1 : (B - A).toNat = (2 ^ 64 + B.toNat - A.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; congr 1; omega
  have e2 : (A - B).toNat = (2 ^ 64 + A.toNat - B.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; congr 1; omega
  have hh := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hh
  have ha := A.isLt
  have hb := B.isLt
  omega

/-- A byte `write64` does not touch. -/
theorem write64_apply_of_ne (m : Memory) (p v q : BitVec 64)
    (hne : ∀ i < 8, q ≠ p + BitVec.ofNat 64 i) : m.write64 p v q = m q := by
  unfold Memory.write64
  have key : ∀ (l : List Nat) (b : Memory), (∀ i ∈ l, i < 8) →
      (l.foldl (fun bytes i => Function.update bytes (p + BitVec.ofNat 64 i)
        (v.extractLsb' (8 * i) 8)) b) q = b q := by
    intro l
    induction l with
    | nil => intro b _; rfl
    | cons i rest ih =>
      intro b hl
      rw [List.foldl_cons, ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
      exact Function.update_of_ne (hne i (hl i (List.mem_cons_self))) _ _
  exact key _ _ (fun i hi => List.mem_range.mp hi)

/-- **A disjoint 64-bit store keeps a read**: `B - A ≥ 8` and `A - B ≥ wb` (mod 2^64), `wb` one
of the read widths. -/
theorem write64_readSized_of_disjoint (m : Memory) {A B v : BitVec 64} {wb : Nat}
    (hwb : wb = 1 ∨ wb = 2 ∨ wb = 4 ∨ wb = 8)
    (hab : 8 ≤ (B - A).toNat) (hba : wb ≤ (A - B).toNat) :
    (m.write64 A v).readSized B wb = m.readSized B wb := by
  have keep : ∀ j < wb, (m.write64 A v) (B + BitVec.ofNat 64 j) = m (B + BitVec.ofNat 64 j) := by
    intro j hj
    apply write64_apply_of_ne
    intro i hi h
    exact bytes_disjoint hab hba hi hj h.symm
  have kk : ∀ j < wb, ∀ q, q = B + BitVec.ofNat 64 j → (m.write64 A v) q = m q := by
    intro j hj q hq; subst hq; exact keep j hj
  have k0 : (m.write64 A v) B = m B := kk 0 (by omega) _ (by simp)
  rcases hwb with rfl | rfl | rfl | rfl
  · simp only [Memory.readSized, Memory.read8, k0]
  · simp only [Memory.readSized, Memory.read16, k0, kk 1 (by omega) (B + 1) (by simp)]
  · simp only [Memory.readSized, Memory.read32, k0, kk 1 (by omega) (B + 1) (by simp),
      kk 2 (by omega) (B + 2) (by simp), kk 3 (by omega) (B + 3) (by simp)]
  · simp only [Memory.readSized, Memory.read64, k0, kk 1 (by omega) (B + 1) (by simp),
      kk 2 (by omega) (B + 2) (by simp), kk 3 (by omega) (B + 3) (by simp),
      kk 4 (by omega) (B + 4) (by simp), kk 5 (by omega) (B + 5) (by simp),
      kk 6 (by omega) (B + 6) (by simp), kk 7 (by omega) (B + 7) (by simp)]

/-! ## The extracted backward scan -/

abbrev Write := Std.U32 × Std.U8 × Std.U32
abbrev MState := certcheck_mach.MState

/-- Write `j` was found disjoint from the read; an entry-memory fact (`j < st.mem_facts`, #1754)
is no write and is not checked. -/
def Disj (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : MState) (mem : List Write) (addr : Std.U32)
    (width : Std.U8) (lo : Nat) : Prop :=
  ∀ j (hj : j < mem.length), lo ≤ j → st.mem_facts.val ≤ j →
    certcheck_mach.disjoint_in ar st mem[j].1 mem[j].2.1 addr width = ok true

/-- Write `(a, w, _)` is the read's: the same address node, or the same `base_off`; same width. -/
def Same (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (addr : Std.U32) (width : Std.U8)
    (a : Std.U32) (w : Std.U8) : Prop :=
  w = width ∧ (a = addr ∨ ∃ p p1, certcheck_mach.base_off ar a = ok p ∧
    certcheck_mach.base_off ar addr = ok p1 ∧
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI64 p p1 = ok true)

/-- What the scan establishes. -/
def ScanPost (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : MState) (mem : List Write) (addr : Std.U32)
    (width : Std.U8) (out : Std.U32) (done : Bool) : Prop :=
  (done = true → out ≠ ssa_sym.sym.NONE → ∃ k, ∃ hk : k < mem.length,
      mem[k].2.2 = out ∧ Same ar addr width mem[k].1 mem[k].2.1 ∧ Disj ar st mem addr width (k + 1)) ∧
    (done = false → out = ssa_sym.sym.NONE ∧ Disj ar st mem addr width 0)

/-- The loop invariant at cursor `i`. -/
def ScanInv (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : MState) (mem : List Write) (addr : Std.U32)
    (width : Std.U8) (x : Std.Usize × Std.U32 × Bool) : Prop :=
  x.1.val ≤ mem.length ∧
    (x.2.2 = true → x.2.1 ≠ ssa_sym.sym.NONE → ∃ k, ∃ hk : k < mem.length,
      mem[k].2.2 = x.2.1 ∧ Same ar addr width mem[k].1 mem[k].2.1 ∧
      Disj ar st mem addr width (k + 1)) ∧
    (x.2.2 = false → x.2.1 = ssa_sym.sym.NONE ∧ Disj ar st mem addr width x.1.val)

theorem disj_extend {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : MState} {mem : List Write} {addr : Std.U32}
    {width : Std.U8} {i : Nat} (hi : i < mem.length) (h : Disj ar st mem addr width (i + 1))
    (hd : certcheck_mach.disjoint_in ar st mem[i].1 mem[i].2.1 addr width = ok true) :
    Disj ar st mem addr width i := by
  intro j hj hij hf
  rcases Nat.lt_or_eq_of_le hij with lt | rfl
  · exact h j hj lt hf
  · exact hd

/-- The body of `mem_read`'s scan once the write `(a, w, v1)` at `i1` is read (the extracted
`let (a, w, v1) ← …` continuation, spelled out so `split` sees its `if`s). -/
def scanBody (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : MState) (addr : Std.U32) (width : Std.U8)
    (i1 : Std.Usize) (out : Std.U32) (dn : Bool) (a : Std.U32) (w : Std.U8) (v1 : Std.U32) :
    Result (ControlFlow (Std.Usize × Std.U32 × Bool) (Std.U32 × Bool)) :=
  if a = addr then
    if w = width then ok (cont (i1, v1, true))
    else if i1 >= st.mem_facts then do
      let b ← certcheck_mach.disjoint_in ar st a w addr width
      if b then ok (cont (i1, out, dn)) else ok (cont (i1, out, true))
    else ok (cont (i1, out, dn))
  else do
    let p ← certcheck_mach.base_off ar a
    let p1 ← certcheck_mach.base_off ar addr
    let b ← Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI64 p p1
    if b then
      if w = width then ok (cont (i1, v1, true))
      else if i1 >= st.mem_facts then do
        let b1 ← certcheck_mach.disjoint_in ar st a w addr width
        if b1 then ok (cont (i1, out, dn)) else ok (cont (i1, out, true))
      else ok (cont (i1, out, dn))
    else if i1 >= st.mem_facts then do
      let b1 ← certcheck_mach.disjoint_in ar st a w addr width
      if b1 then ok (cont (i1, out, dn)) else ok (cont (i1, out, true))
    else ok (cont (i1, out, dn))

theorem scan_step {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : MState}
    {addr : Std.U32} {width : Std.U8} (x x' : Std.Usize × Std.U32 × Bool)
    (inv : ScanInv ar st st.mem.val addr width x)
    (step : certcheck_mach.mem_read_loop.body ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr width x.1 x.2.1 x.2.2 = ok (cont x')) :
    ScanInv ar st st.mem.val addr width x' := by
  obtain ⟨i, out, dn⟩ := x
  obtain ⟨hle, hdone, hnot⟩ := inv
  unfold certcheck_mach.mem_read_loop.body at step
  try dsimp only at step
  split at step
  · rename_i hpos
    split at step
    · okc step
    · rename_i hdn
      have hdn' : dn = false := by simpa using hdn
      obtain ⟨hout, hdisj⟩ := hnot hdn'
      obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi1v : i1.val = i.val - 1 := by
        have := UScalar.sub_equiv i 1#usize
        rw [hi1] at this; simp at this; omega
      have hipos : 0 < i.val := by simpa [UScalar.lt_equiv] using hpos
      obtain ⟨⟨a, w, v1⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, hav⟩ := vidx_ok _ _ _ hidx
      replace step : scanBody ar st addr width i1 out dn a w v1 = ok (cont x') := step
      unfold scanBody at step
      have hlen : i1.val < st.mem.val.length := hlt
      -- the read write, as a list element
      have hk : st.mem.val[i1.val] = (a, w, v1) := hav.symm
      -- the three outcomes of one write
      have found : ∀ i' out' dn', (i', out', dn') = (i1, v1, true) →
          ScanInv ar st st.mem.val addr width (i', out', dn') → True := fun _ _ _ _ _ => trivial
      clear found
      -- helper: a `disjoint` result
      have onDisj : ∀ b, certcheck_mach.disjoint_in ar st a w addr width = ok b →
          (b = true → Disj ar st st.mem.val addr width i1.val) := by
        intro b hb hbt
        subst hbt
        refine disj_extend hlen ?_ (by rw [hk]; exact hb)
        rw [show i1.val + 1 = i.val by omega]; exact hdisj
      have onFound : Same ar addr width a w →
          ScanInv ar st st.mem.val addr width (i1, v1, true) := by
        intro same
        unfold ScanInv; dsimp only
        refine ⟨by omega, fun _ _ => ⟨i1.val, hlen, by rw [hk], by rw [hk]; exact same, ?_⟩,
          fun h => by cases h⟩
        rw [show i1.val + 1 = i.val by omega]; exact hdisj
      have onStop : ScanInv ar st st.mem.val addr width (i1, out, true) := by
        unfold ScanInv; dsimp only
        exact ⟨by omega, fun _ hne => absurd hout hne, fun h => by cases h⟩
      have onGo : Disj ar st st.mem.val addr width i1.val → ScanInv ar st st.mem.val addr width (i1, out, dn) := by
        intro hd
        unfold ScanInv; dsimp only
        exact ⟨by omega, (fun h => by rw [hdn'] at h; cases h), fun _ => ⟨hout, hd⟩⟩
      -- an entry-memory fact (`i1 < mem_facts`) is skipped: it never stops the scan
      have onSkip : ¬ (i1 >= st.mem_facts) → ScanInv ar st st.mem.val addr width (i1, out, dn) := by
        intro hlt
        have hlt' : i1.val < st.mem_facts.val := by
          have h2 : ¬ (st.mem_facts.val ≤ i1.val) := by
            first
              | simpa [UScalar.le_equiv, GE.ge] using hlt
              | (intro h3; exact hlt (by simpa [UScalar.le_equiv, GE.ge] using h3))
              | scalar_tac
          omega
        refine onGo (fun j hj hle hf => ?_)
        rcases Nat.lt_or_eq_of_le hle with lt | rfl
        · exact hdisj j hj (by dsimp only; omega) hf
        · omega
      split at step
      · rename_i haddr
        split at step
        · rename_i hw
          okc step; exact onFound ⟨hw, Or.inl haddr⟩
        · split at step
          · obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · rename_i hbt; okc step; exact onGo (onDisj b hb (by simpa using hbt))
            · okc step; exact onStop
          · rename_i hlt; okc step; exact onSkip hlt
      · obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨p1, hp1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · rename_i hbt
          have hb' : b = true := by simpa using hbt
          subst hb'
          split at step
          · rename_i hw
            okc step; exact onFound ⟨hw, Or.inr ⟨p, p1, hp, hp1, hb⟩⟩
          · split at step
            · obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
              split at step
              · rename_i hbt1; okc step; exact onGo (onDisj b1 hb1 (by simpa using hbt1))
              · okc step; exact onStop
            · rename_i hlt; okc step; exact onSkip hlt
        · split at step
          · obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · rename_i hbt1; okc step; exact onGo (onDisj b1 hb1 (by simpa using hbt1))
            · okc step; exact onStop
          · rename_i hlt; okc step; exact onSkip hlt
  · okc step

/-- **The backward scan of `mem_read`**: stopped on a write, the result is a same-address write
with every later write disjoint; run off the front, every write is disjoint. -/
theorem mem_read_loop_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : MState}
    {addr : Std.U32} {width : Std.U8} {out : Std.U32} {dn : Bool}
    (h : certcheck_mach.mem_read_loop ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
      st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr width
      (alloc.vec.Vec.len st.mem) ssa_sym.sym.NONE false = ok (out, dn)) :
    ScanPost ar st st.mem.val addr width out dn := by
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Std.Usize × Std.U32 × Bool) =>
      certcheck_mach.mem_read_loop.body ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr width x.1 x.2.1 x.2.2)
    (ScanInv ar st st.mem.val addr width)
    (fun (y : Std.U32 × Bool) => ScanPost ar st st.mem.val addr width y.1 y.2)
    (fun x x' inv step => scan_step x x' inv step)
    (by
      rintro ⟨i, o, d⟩ ⟨o', d'⟩ ⟨hle, hdone, hnot⟩ step
      unfold certcheck_mach.mem_read_loop.body at step
      try dsimp only at step
      split at step
      · split at step
        · okc step
          refine ⟨hdone, fun hd => ?_⟩
          simp_all
        · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨a, w, v1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          replace step : scanBody ar st addr width i1 o d a w v1 = ok (done (o', d')) := step
          unfold scanBody at step
          split at step
          · split at step
            · okc step
            · split at step
              · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                split at step <;> okc step
              · okc step
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · split at step
              · okc step
              · split at step
                · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                  split at step <;> okc step
                · okc step
            · split at step
              · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                split at step <;> okc step
              · okc step
      · rename_i hzero
        okc step
        have hi0 : i.val = 0 := by
          have : ¬ (0 < i.val) := by simpa [UScalar.lt_equiv] using hzero
          omega
        refine ⟨hdone, fun hd => ?_⟩
        obtain ⟨ho, hdj⟩ := hnot hd
        exact ⟨ho, by rw [hi0] at hdj; exact hdj⟩)
  unfold certcheck_mach.mem_read_loop at h
  refine post (alloc.vec.Vec.len st.mem, ssa_sym.sym.NONE, false) (out, dn) ?_ h
  unfold ScanInv
  dsimp only
  refine ⟨by simp, fun h => by simp at h, fun _ => ⟨rfl, fun j hj hle _ => ?_⟩⟩
  simp at hle
  omega

end BeamcProofs.CertCheck.MemRead
