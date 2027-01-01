import BeamcProofs.CertCheck.ViewGrow
import BeamcProofs.CertCheck.BootMax
import BeamcProofs.Sim.F0.Witness

/-!
# Witness: a cell is written at the heap register and the register is bumped over it (STORE-REGION)

One instance of every premise of `ViewGrow.heapView_le_step` together (R10): a machine state `s` with 4 KB of young
heap free above the heap register `r13`, and the step `[r13] := 7; r13 := r13 + 16` after a heap check that gave
64 bytes. The extracted `apply_writes` accepts it (`run`, evaluated), the walk's state is coherent with the machine's
zones (`coh`), and the view grows by the written word: `s` does not read it, `s'` does (`view_grows`).

Hand-written checker state and machine step (the state is `Sim.F0.Witness.s0` with a higher heap limit); it exercises
the lemma, not a row of the compiler. The same store without a heap check is refused (`no_room_refused`).
-/

namespace BeamcProofs.CertCheck.ViewGrowWitness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness (vec none32)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.EvalStable (kidsW MachTree)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (apart_of_sep read64_write64_apart)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.Witness (sp0 ctx0 young0 proc0 prog0 s0 mem0 regs0 off_le)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

theorem none_eq : none32 = ssa_sym.sym.NONE := by unfold ssa_sym.sym.NONE; rfl

/-! ## The machine -/

def limV : BitVec 64 := young0 + 0x1000

def memV : BeamcProofs.Sim.Memory := mem0.write64 (ctx0 + BitVec.ofNat 64 8) limV

def s : MachEv.State Unit := { s0 with m := { s0.m with mem := memV } }

/-- After `[r13] := 7; r13 := r13 + 16`. -/
def s' : MachEv.State Unit :=
  { s with m := { s.m with
      mem := memV.write64 young0 7, regs := fun r => if r = 13 then young0 + 16 else regs0 r } }

theorem limit : ctxWord abiReal s .heapLimit = limV := Memory.read64_write64_same _ _ _

theorem ctxOff_nat {f : CtxField} (hf : CtxReal abiReal f) :
    (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat = 0x10000000000 + abiReal.ctxOff f ∧
      abiReal.ctxOff f ≤ 232 := by
  have hle : abiReal.ctxOff f ≤ 232 := off_le hf
  refine ⟨?_, hle⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show abiReal.ctxOff f < 2 ^ 64 by omega),
    show ctx0.toNat = 0x10000000000 by decide]
  exact Nat.mod_eq_of_lt (by omega)

theorem sep : Separated Arch.x86 abiReal s := by
  have hy : young0.toNat = 0x20000000000 := by decide
  have hl : limV.toNat = 0x20000001000 := by decide
  have ht : (sp0 + 8).toNat = 4296015872 := by decide
  refine ⟨?_, ?_, ?_, ?_, by rw [limit]; omega, fun _ _ _ => rfl⟩
  · rw [limit]; show (regs0 13).toNat ≤ _; decide
  · left; show (sp0 + 8).toNat ≤ young0.toNat; omega
  · intro f hf
    obtain ⟨e, hle⟩ := ctxOff_nat hf
    rw [limit]
    show (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
      ((ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ young0.toNat ∨
        limV.toNat ≤ (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat) ∧
      ((ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ (0x100000000 : BitVec 64).toNat ∨
        (sp0 + 8).toNat ≤ (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat)
    rw [e]
    omega
  · show young0.toNat ≤ (regs0 13).toNat; decide

theorem off : OffSeparated abiReal prog0 s := fun _ h => by simp [s, s0, proc0, prog0, ConstArea.empty] at h

/-! ## The checker's run -/

/-- `Fresh 0` (the heap register's node, the allocation base), and the segment's nodes `r13`, `16`, `r13 + 16`, `7`. -/
def ar : Arena where
  nodes := vec [.Fresh 0#u32, .Opaque 509607949#u32 none32 none32, .Imm 16#u64, .Add 1#u32 2#u32, .Imm 7#u64]
  table := vec [4#u32, none32, 1#u32, none32, none32, none32, none32, 2#u32, none32, none32, none32, none32, 3#u32,
    none32, none32, none32]
  fresh := 1#u32
  overflow := false

/-- After the step: `heap0 + 16` is interned. -/
def ar' : Arena where
  nodes := vec [.Fresh 0#u32, .Opaque 509607949#u32 none32 none32, .Imm 16#u64, .Add 1#u32 2#u32, .Imm 7#u64,
    .Add 0#u32 2#u32]
  table := vec [4#u32, none32, 1#u32, none32, none32, none32, 5#u32, 2#u32, none32, none32, none32, none32, 3#u32,
    none32, none32, none32]
  fresh := 1#u32
  overflow := false

/-- A state of an epoch whose heap check gave `room` bytes above `Fresh 0`, held by `r13`. -/
def stOf (room : I64) : Coh.MState where
  regs := vec [(13#u32, 0#u32)]
  flags := none32
  mem := vec []
  epoch := 0#u32
  epoch_regs := vec []
  stack_lo := 0#i64
  stack_hi := 0#i64
  terms := vec []
  unboxed := vec []
  raw := vec []
  tags := vec []
  sizes := vec []
  heap_reg := 13#u32
  heap0 := 0#u32
  room := room
  csr_homes := vec []
  mem_facts := 0#usize
  moved := vec []
  past := vec []
  ctx_slots := vec []
  ctx_rem_bounds := vec []

def st : Coh.MState := stOf 64#i64

def st' : Coh.MState := { st with regs := vec [(13#u32, 5#u32)], mem := vec [(0#u32, 8#u8, 4#u32)] }

/-- `[r13] := 7; r13 := r13 + 16`. -/
def ws : Slice SegWrite :=
  Slice.from [{ loc := .Mem 1#u32 8#u8, val := 4#u32 }, { loc := .Reg 13#u32, val := 3#u32 }] (by scalar_tac)

/-- **The checker accepts the step.** -/
theorem run : certcheck_mach.apply_writes ar st ws = ok (true, ar', st') := by
  certcheck_eval

/-- **Without a heap check the same step is refused**: the store has no known region. -/
theorem no_room_refused : ∃ a b, certcheck_mach.apply_writes ar (stOf 0#i64) ws = ok (false, a, b) := by
  refine ⟨ar, stOf 0#i64, ?_⟩
  certcheck_eval

/-! ## Coherence -/

def rd (x : MachEv.State Unit) : Reads := ⟨x.m.regs, x.m.mem, none, none, none⟩

def view : BeamcProofs.Sim.HeapView := heapView Arch.x86 prog0 s

def E : WEnv where
  valNode := fun _ => none
  view := view
  epoch := 0
  memAt := ⟨fun _ => some memV, fun _ => view⟩
  spEntry := sp0
  ctx := ctx0
  csr := fun _ => none
  fresh := fun _ => some young0
  callRet := fun _ _ => none
  callExc := fun _ => none
  literal := fun _ => none
  xentry := fun _ => none
  xret := 0
  primDesc := fun _ => none
  opaqueOp := fun _ _ _ => none

def ρ : Nat → BitVec 64
  | 0 => young0
  | 2 => 16#64
  | 3 => 16#64
  | 4 => 7#64
  | _ => 0#64

def φ (_ : Nat) : FlagState := (none, some (.add 0#64 16#64))

def lits : certcheck_word.Lits := ⟨vec []⟩

theorem w_ar : wArena ar = [.Fresh 0#u32, .InReg 13#u32, .Imm 16#u64, .Add 1#u32 2#u32, .Imm 7#u64] := rfl

theorem w_cases {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) :
    (i = 0 ∧ w = .Fresh 0#u32) ∨ (i = 1 ∧ w = .InReg 13#u32) ∨ (i = 2 ∧ w = .Imm 16#u64) ∨
      (i = 3 ∧ w = .Add 1#u32 2#u32) ∨ (i = 4 ∧ w = .Imm 7#u64) := by
  rw [w_ar] at h
  rcases i with _ | _ | _ | _ | _ | i <;> simp_all

theorem noVal {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) : isValueNode w = false := by
  rcases w_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem pathVal : PathVal (wArena ar) E ρ := by
  constructor
  · intro i hl hv
    cases h : (wArena ar)[i]? with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; simp [noVal h] at hv
  all_goals
    intros
    first
    | (rename_i h
       rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e <;> rfl)
    | (rename_i h _
       rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _
       rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _ _ _
       rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)

theorem flagsVal : FlagsVal (wArena ar) ρ φ := by
  constructor
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
    rfl
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
  · intro i k ci fl c cond h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e

theorem w_ar' : wArena ar' =
    [.Fresh 0#u32, .InReg 13#u32, .Imm 16#u64, .Add 1#u32 2#u32, .Imm 7#u64, .Add 0#u32 2#u32] := rfl

theorem w_cases' {i : Nat} {w : WNode} (h : (wArena ar')[i]? = some w) :
    (i = 0 ∧ w = .Fresh 0#u32) ∨ (i = 1 ∧ w = .InReg 13#u32) ∨ (i = 2 ∧ w = .Imm 16#u64) ∨
      (i = 3 ∧ w = .Add 1#u32 2#u32) ∨ (i = 4 ∧ w = .Imm 7#u64) ∨ (i = 5 ∧ w = .Add 0#u32 2#u32) := by
  rw [w_ar'] at h
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp_all

theorem facts : Facts ar' := by
  refine ⟨?_, ?_, rfl, by simp [ar', vec], ?_⟩
  · intro i w h
    rcases w_cases' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [u]
  · intro i j k h h'
    rcases w_cases' h with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rcases w_cases' h' with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rfl
  · intro i o a b
    have hn : ar'.nodes.val = [.Fresh 0#u32, .Opaque 509607949#u32 none32 none32, .Imm 16#u64, .Add 1#u32 2#u32,
      .Imm 7#u64, .Add 0#u32 2#u32] := rfl
    rw [hn]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

theorem mem_regs {e : U32 × U32} (h : e ∈ st.regs.val) : e = (13#u32, 0#u32) := by
  simpa [st, stOf, vec] using h

theorem inArena : InArena (ar, st) := by
  refine ⟨⟨by simp [BeamcProofs.CertCheck.RegFile.Sorted, st, stOf, vec], ?_, .inl none_eq⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro r x ⟨e, he, -, rfl⟩
    rw [mem_regs he]; simp [ar, vec]
  · intro e he; cases he
  · intro _; simp [ar, vec, st, stOf]
  · constructor <;> intro t ht <;> cases ht

/-- The machine's zones, the epoch opened at the heap register. -/
def Zn : BeamcProofs.CertCheck.Region.Zones :=
  BeamcProofs.CertCheck.ZonesOf.zonesOf Arch.x86 abiReal prog0 s sep off young0.toNat le_rfl
    (by rw [limit]; decide)

theorem regions : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st := by
  refine ⟨?_, ?_, ?_, ?_, BeamcProofs.CertCheck.Region.cursor_of_nil rfl⟩
  · -- the stack window is empty
    rintro k w hw ⟨guard, nl, hgd, hn, hk, hs⟩
    exfalso
    obtain ⟨i1, hi1, hg2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hgd
    change ok _ = ok _ at hi1
    have e1 := Result.ok_injective hi1
    have hi1v : i1.val = 18544 := by rw [← e1, UScalar.hcast_val_eq]; decide +kernel
    have hgv : guard.val = i1.val + 16 := by
      have proof := IScalar.add_equiv i1 16#i64
      rw [hg2] at proof
      simp only [Result.match.ok] at proof
      scalar_tac
    have hlt : st.stack_lo < guard := by
      show (0#i64 : I64).val < guard.val
      scalar_tac
    rw [if_pos hlt] at hn
    obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (IScalar.neg_step (0#i64 : I64) (by scalar_tac))
    have enl : nl = r := Result.ok_injective (hn.symm.trans hr)
    have hk' : 0 ≤ k.val := by
      have h1 : nl.val ≤ k.val := hk
      have h2 : nl.val = 0 := by rw [enl, hrv]; scalar_tac
      omega
    have hs' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ 0 := hs
    have hw' : 0 < (UScalar.hcast .I64 w).val := by
      have hw8 : w.val < 256 := by scalar_tac
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.I64_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    have := BeamcProofs.CertCheck.BootMax.sat_add_pos hk' hw'
    omega
  · intro k hk
    obtain ⟨f, hf, hkf⟩ := BeamcProofs.CertCheck.BootRegion.ctx_real_offset_field hk
    obtain ⟨e, hle⟩ := ctxOff_nat hf
    have hkb : k.bv = BitVec.ofNat 64 (abiReal.ctxOff f) := by
      apply BitVec.eq_of_toNat_eq
      have hv : k.val = k.bv.toInt := rfl
      have hc := BitVec.toInt_eq_toNat_cond k.bv
      have hlt := k.bv.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split at hc <;> omega
    show (ctx0 + k.bv).toNat + 8 ≤ 2 ^ 64 ∧ BeamcProofs.CertCheck.ZonesOf.ctxZ abiReal s (ctx0 + k.bv).toNat 8
    rw [hkb]
    exact ⟨by omega, by decide, f, hf, le_rfl, le_rfl⟩
  · rintro b k w hw ⟨rfl, -, h0, hs⟩
    have k0 : 0 ≤ k.val := h0
    have hw8 : w.val < 256 := w.bv.isLt
    have hwv : (UScalar.hcast .I64 w).val = w.val := by
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.I64_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have hs' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ 64 := hs
    rw [BeamcProofs.CertCheck.GcOpening.sat_val, hwv] at hs'
    have hy : young0.toNat = 0x20000000000 := by decide
    have hl : limV.toNat = 0x20000001000 := by decide
    have e := BeamcProofs.CertCheck.BootRegion.toNat_add_int (x := young0) (k := k) (by omega) (by omega)
    show (young0 + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
      BeamcProofs.CertCheck.ZonesOf.allocZ abiReal s young0.toNat (young0 + k.bv).toNat w.val
    refine ⟨by omega, hw, by omega, ?_⟩
    rw [limit]; omega
  · rintro b k w hw ht
    exact absurd ht (BeamcProofs.CertCheck.BootRegion.not_termWord rfl)

theorem coh : CohAtP (fun E => E.ctx = ctx0) Zn (rd s) view (fun _ _ => none) ⟨fun _ => some memV, fun _ => view⟩ (fun _ => none)
    (fun _ => none) lits (ar, st) := by
  obtain ⟨b1, b2, b3⟩ := inArena
  refine ⟨b1, b2, b3, fun p hp => (by cases hp), E, ρ, φ,
    ⟨pathVal, flagsVal, ⟨?_, fun h => absurd rfl h, ⟨memV, rfl, rfl⟩, ⟨Nat.zero_le _, ?_⟩, rfl⟩, rfl,
      by simp [ar, vec], ?_, regions⟩, fun _ _ _ _ => rfl, ?_, fun p hp => (by cases hp),
    fun p hp => (by cases hp), BeamcProofs.Sim.HeapView.Le.refl _, ⟨?_, fun _ _ _ _ => rfl⟩, rfl, rfl,
    rfl, fun x w h => (by cases h), rfl⟩
  · rintro r x ⟨e, he, rfl, rfl⟩
    rw [mem_regs he]; rfl
  · intro M _ j hj; exact absurd hj (by simp [st, stOf, vec])
  · intro e he; cases he
  · -- the register's node is a leaf and no value node is in the arena
    intro x hx T gT noT smT wfT y hy hv
    exfalso
    have preT := wArena_prefix gT.1
    have hx0 : x = 0 := by
      rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩) | ⟨h, -⟩
      · rw [mem_regs he]; rfl
      all_goals first | cases he | exact absurd none_eq h
    have back : ∀ y, BeamcProofs.CertCheck.Live.Reaches (wArena T) x y → y = 0 := by
      intro y hy
      induction hy with
      | refl => exact hx0
      | tail _ k ih =>
        rename_i b c _
        obtain ⟨w, hw, -, kk, hk, rfl⟩ := k
        subst ih
        have hb : (wArena ar)[0]? = some w := by
          rw [← BeamcProofs.CertCheck.Extend.old_at preT (by rw [w_ar]; decide)]; exact hw
        rcases w_cases hb with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · simp [kidsW] at hk
        all_goals cases h
    have h0 := back y hy
    subst h0
    have hw : (wArena T)[0]? = (wArena ar)[0]? :=
      BeamcProofs.CertCheck.Extend.old_at preT (by rw [w_ar]; decide)
    rw [hw, w_ar] at hv
    simp [isValueNode] at hv
  · intro i k a b e n x h
    rcases w_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e

/-! ## The step -/

theorem noNew : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar') := by
  intro i w _ h
  rcases w_cases' h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem ws_val : ws.val = [{ loc := .Mem 1#u32 8#u8, val := 4#u32 }, { loc := .Reg 13#u32, val := 3#u32 }] := rfl

/-- The machine step has the segment step's effect. -/
theorem effect (E' : WEnv) : StepEffect (wArena ar) E' (rd s) (rd s') ws.val := by
  have e16 : ∀ {ρ}, PathVal (wArena ar) E' ρ → ρ 2 = 16#64 := fun pv => pv.imm 2 16#u64 rfl
  have e7 : ∀ {ρ}, PathVal (wArena ar) E' ρ → ρ 4 = 7#64 := fun pv => pv.imm 4 7#u64 rfl
  rw [ws_val]
  refine ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩
  · rintro r i ⟨k, hk, hl, hv, -, -⟩ ρ pv
    rcases k with _ | _ | k
    · cases hl
    · cases hl
      subst hv
      show young0 + 16 = regs0 13 + ρ 2
      rw [e16 pv]; rfl
    · simp at hk
  · intro r nw
    have hr : r.val ≠ 13 := fun h => nw _ (List.mem_cons_of_mem _ List.mem_cons_self) (by
      show opt_verify.seg.Loc.Reg 13#u32 = .Reg r
      congr 1; exact (UScalar.eq_of_val_eq h).symm)
    show (if r.val = 13 then young0 + 16 else regs0 r.val) = regs0 r.val
    rw [if_neg hr]
  · rintro i ⟨k, hk, hl, -⟩
    rcases k with _ | _ | k
    · cases hl
    · cases hl
    · simp at hk
  · intro ρ pv
    refine ⟨[7#64], rfl, ?_, rfl⟩
    intro k hk hv _
    rcases k with _ | k
    · exact (e7 pv).symm
    · simp at hv

theorem tree_reg : MachTree (wArena ar) 1 :=
  .mk (w := .InReg 13#u32) rfl rfl (fun _ h => by simp [kidsW] at h) (fun _ h => by simp [kidsW] at h)
    (fun _ h => by simp [kidsW] at h)

theorem tree_imm : MachTree (wArena ar) 2 :=
  .mk (w := .Imm 16#u64) rfl rfl (fun _ h => by simp [kidsW] at h) (fun _ h => by simp [kidsW] at h)
    (fun _ h => by simp [kidsW] at h)

theorem tree_val : MachTree (wArena ar) 4 :=
  .mk (w := .Imm 7#u64) rfl rfl (fun _ h => by simp [kidsW] at h) (fun _ h => by simp [kidsW] at h)
    (fun _ h => by simp [kidsW] at h)

theorem tree_add : MachTree (wArena ar) 3 := by
  refine .mk (w := .Add 1#u32 2#u32) rfl rfl ?_ ?_ ?_ <;> intro k hk <;>
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk <;> rcases hk with rfl | rfl
  · rfl
  · rfl
  · decide
  · decide
  · exact tree_reg
  · exact tree_imm

theorem segWF : SegWF (wArena ar) ws := by
  unfold SegWF
  rw [ws_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk _
    rcases k with _ | _ | k
    · exact .inl tree_val
    · exact .inl tree_add
    · simp at hk
  · intro k hk _ _
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp at hk
  · intro k hk a wd hl
    rcases k with _ | _ | k
    · cases hl; exact ⟨tree_reg, rfl⟩
    · cases hl
    · simp at hk
  · intro k hk hl
    rcases k with _ | _ | k
    · cases hl
    · cases hl
    · simp at hk

theorem noCmp : ¬ BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) ws.val := by
  rintro ⟨k, hk, -, h⟩
  rw [ws_val] at hk
  rcases k with _ | _ | k
  · exact h.not_tree tree_val
  · exact h.not_tree tree_add
  · simp at hk

theorem heapFrom : BeamcProofs.CertCheck.YoungBelowHeap0.HeapRegFrom ar st := by
  refine ⟨by decide, by decide, fun _ _ _ => ⟨⟨0, _, List.mem_cons_self, rfl, rfl⟩, ?_⟩⟩
  rintro x ⟨e, he, -, hx⟩
  rw [mem_regs he] at hx
  exact .inl (UScalar.eq_of_val_eq hx.symm)

/-- **`heapView_le_step` applies to the run.** -/
theorem view_le : (heapView Arch.x86 prog0 s).Le (heapView Arch.x86 prog0 s') :=
  ViewGrow.heapView_le_step (rd s) (rd s') run coh facts noNew (fun E' _ _ _ _ => effect E') segWF
    (fun h => absurd h noCmp) heapFrom (by unfold ssa_sym.sym.NONE; decide) rfl rfl rfl rfl rfl rfl (fun _ h => h)
    BeamcProofs.CertCheck.ZonesIn.zonesIn_zonesOf sep off

/-- **The view grows by the written cell**: before the step the word at the heap register is not in it, after it is. -/
theorem view_grows : (heapView Arch.x86 prog0 s).stable young0.toNat = none ∧
    (heapView Arch.x86 prog0 s').stable young0.toNat = some 7 := by
  have hy : young0.toNat = 0x20000000000 := by decide
  constructor
  · unfold heapView
    simp only
    rw [if_neg (show ¬ (s.proc.youngLo.toNat ≤ young0.toNat ∧
      young0.toNat + 8 ≤ (s.m.regs Arch.x86.heapReg).toNat) from
        (by decide : ¬ (young0.toNat ≤ young0.toNat ∧ young0.toNat + 8 ≤ (regs0 13).toNat)))]
    rfl
  · unfold heapView
    simp only
    rw [if_pos (show s'.proc.youngLo.toNat ≤ young0.toNat ∧
      young0.toNat + 8 ≤ (s'.m.regs Arch.x86.heapReg).toNat from
        (by decide : young0.toNat ≤ young0.toNat ∧ young0.toNat + 8 ≤ (young0 + 16 : BitVec 64).toNat))]
    unfold Memory.words
    rw [if_neg (by decide), if_pos (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show some (UInt64.ofNat ((memV.write64 young0 7).read64 young0).toNat) = _
    rw [Memory.read64_write64_same]
    rfl

end BeamcProofs.CertCheck.ViewGrowWitness
