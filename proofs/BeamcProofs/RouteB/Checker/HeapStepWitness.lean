import BeamcProofs.CertCheck.GcOpening
import BeamcProofs.CertCheck.HeapMove
import BeamcProofs.CertCheck.Witness
import BeamcProofs.CertCheck.ZonesInBoot
import BeamcProofs.RouteB.Checker.HeapWalk
import BeamcProofs.RouteB.Checker.MachStepEffect
import BeamcProofs.Top.F0.NestedHop

/-!
# Witness: the second bump of the heap register in one epoch (HEAP-BUMP-8, CUT-HEAP-BUMP)

The epoch opened with `r13` at `H = youngLo` and a heap check of 64 bytes; one bump has moved it to
`H + 16`. The step writes `r13 := r13 + 16`. The checker's `apply_writes` accepts (`run`, evaluated)
and leaves `r13` at `H + 32`; the walk is coherent before the step (`coh`), its zones are the
machine's (`zonesIn`), and `HeapMove.applyWrites_heapWord` gives `HeapRun.HeapMoves` with the register
moved (`second_bump`). So the premises that `HeapStepRun.heapMoves_of_invBody` hands that lemma (`Facts`,
`NoNewVal`, `InArena`, the step's effect, `SegWF`, `HeapRegFrom`, the zones) hold together, at a step where the
bound, not the kept register, is what is proved. `overrun` is the discriminating twin: the same write with 16
bytes of room is refused.

The machine memory, `ctx` and process are those of the `F0` boot state `NestedHop.sG` (a page of heap
room). The checker state is hand-written: the nodes the substitution builds are interned beforehand,
so the arena is the same before and after. It is no witness of `InvBody` nor of a produced segment.
-/

namespace BeamcProofs.RouteB.Checker.HeapStepWitness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness (vec none32)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.EvalStable (kidsW flagsPlaced MachTree)
open BeamcProofs.CertCheck.Region (Zones RegionFacts)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn zonesIn_zonesOf)
open BeamcProofs.RouteB.Checker.HeapRun (HeapMoves)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.Witness (sp0 ctx0 young0)
open BeamcProofs.Top.F0.NestedHop (sG memG limG initG readG_hl)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- `heap0`, `16`, `heap0 + 16`, the segment's leaf `InReg(r13)`, the segment's value
`InReg(r13) + 16`, `32`, `heap0 + 32`, with the hash table `intern` builds for them. -/
def ar : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [.Fresh 0#u32, .Imm 16#u64, .Add 0#u32 1#u32, .Opaque 509607949#u32 none32 none32,
    .Add 3#u32 1#u32, .Imm 32#u64, .Add 0#u32 5#u32]
  table := vec [none32, none32, 3#u32, 2#u32, none32, 5#u32, none32, 1#u32, 4#u32, 6#u32, none32,
    none32, none32, none32, none32, none32]
  fresh := 1#u32
  overflow := false

/-- `r13` holds node `x`; the epoch's allocation is `room` bytes at `heap0`. -/
def st (room : I64) (x : U32) : certcheck_mach.MState where
  regs := vec [(13#u32, x)]
  flags := none32
  mem := vec []
  epoch := 0#u32
  epoch_regs := vec [(13#u32, 0#u32)]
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

/-- The step's write: `r13 := r13 + 16`. -/
def ws : Slice SegWrite := Slice.from [⟨.Reg 13#u32, 4#u32⟩] (by scalar_tac)

/-- **The checker accepts the second bump**: `r13` goes from `heap0 + 16` to `heap0 + 32`. -/
theorem run : certcheck_mach.apply_writes ar (st 64#i64 2#u32) ws = ok (true, ar, st 64#i64 6#u32) := by
  certcheck_eval

/-- **With 16 bytes of room the same write is refused.** -/
theorem overrun : (do
    let (b, _, _) ← certcheck_mach.apply_writes ar (st 16#i64 2#u32) ws
    ok b) = ok false := by
  certcheck_eval

def E : WEnv where
  valNode := fun _ => none
  view := ⟨fun _ => none, fun _ => none, .empty⟩
  epoch := 0
  memAt := ⟨fun _ => some memG, fun _ => ⟨fun _ => none, fun _ => none, .empty⟩⟩
  spEntry := sp0
  ctx := ctx0
  csr := fun _ => some 0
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
  | 1 => 16#64
  | 2 => young0 + 16#64
  | 3 => young0 + 16#64
  | 4 => young0 + 16#64 + 16#64
  | 5 => 32#64
  | _ => young0 + 32#64

def φ : Nat → FlagState
  | 2 => (none, some (.add young0 16#64))
  | 4 => (none, some (.add (young0 + 16#64) 16#64))
  | _ => (none, some (.add young0 32#64))

def lits : certcheck_word.Lits := ⟨vec []⟩

theorem w_ar : wArena ar = [.Fresh 0#u32, .Imm 16#u64, .Add 0#u32 1#u32, .InReg 13#u32,
    .Add 3#u32 1#u32, .Imm 32#u64, .Add 0#u32 5#u32] := by
  with_unfolding_all rfl

theorem w_cases {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) :
    (i = 0 ∧ w = .Fresh 0#u32) ∨ (i = 1 ∧ w = .Imm 16#u64) ∨ (i = 2 ∧ w = .Add 0#u32 1#u32) ∨
      (i = 3 ∧ w = .InReg 13#u32) ∨ (i = 4 ∧ w = .Add 3#u32 1#u32) ∨ (i = 5 ∧ w = .Imm 32#u64) ∨
      (i = 6 ∧ w = .Add 0#u32 5#u32) := by
  rw [w_ar] at h
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp_all

theorem noVal {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) : isValueNode w = false := by
  rcases w_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    rfl

theorem pathVal : PathVal (wArena ar) E ρ := by
  constructor
  · intro i hl hv
    cases h : (wArena ar)[i]? with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; simp [noVal h] at hv
  all_goals
    intros
    first
    | (rename_i h; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e <;> rfl)
    | (rename_i h _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _ _ _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)

theorem flagsVal : FlagsVal (wArena ar) ρ φ := by
  constructor
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ <;> cases e
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ <;> cases e <;> rfl
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ <;> cases e
  · intro i k ci fl c cond h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ <;> cases e

theorem none_eq : none32 = ssa_sym.sym.NONE := by unfold ssa_sym.sym.NONE; rfl

theorem mem_regs {x : U32} {e : U32 × U32} (h : e ∈ (st 64#i64 x).regs.val) : e = (13#u32, x) := by
  simpa [st, vec] using h

/-! ## The zones -/

theorem top_le : young0.toNat ≤ (ctxWord abiReal sG .heapLimit).toNat := by
  show _ ≤ (memG.read64 (ctx0 + BitVec.ofNat 64 8)).toNat
  rw [readG_hl]; decide

/-- The machine's zones, the epoch opened at `youngLo`. -/
def Zn : Zones :=
  BeamcProofs.CertCheck.ZonesOf.zonesOf Arch.x86 abiReal _ sG
    initG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 initG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 young0.toNat
    (le_refl _) top_le

/-- The known regions lie in them: the 64 bytes of room at `heap0`, the `ctx` words. -/
theorem region (x : U32) : RegionFacts Zn E ρ (st 64#i64 x) := by
  have b : RegionFacts Zn E ρ (st 0#i64 x) :=
    BeamcProofs.CertCheck.BootRegion.entry_regionFacts_zonesOf initG (le_refl _) top_le rfl rfl rfl
      rfl rfl (le_refl (0 : Int)) (show (0 : Int) ≤ 8 by decide) (by decide)
  refine ⟨b.stack, b.ctx, ?_, ?_, BeamcProofs.CertCheck.Region.cursor_of_nil rfl⟩
  · rintro b k w hw ⟨rfl, -, h0, hr⟩
    have h0' : (0 : Int) ≤ k.val := h0
    have hr' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ 64 := hr
    have hw8 : w.val < 256 := by scalar_tac
    rw [BeamcProofs.CertCheck.GcOpening.sat_val,
      BeamcProofs.CertCheck.GcOpening.hcast_val _ (by omega)] at hr'
    have hk := BeamcProofs.CertCheck.HeapBump.i64_bv_toNat h0'
    have hy : young0.toNat = 0x20000000000 := by decide
    have e : (young0 + k.bv).toNat = young0.toNat + k.val.toNat := by
      rw [BitVec.toNat_add, hk, Nat.mod_eq_of_lt (by omega)]
    show (young0 + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ 0 < w.val ∧ young0.toNat ≤ (young0 + k.bv).toNat ∧
      (young0 + k.bv).toNat + w.val ≤ (memG.read64 (ctx0 + BitVec.ofNat 64 8)).toNat
    have hl : limG.toNat = 0x20000000000 + 4096 := by decide
    rw [readG_hl, e, hl]
    omega
  · rintro b k w _ ⟨hc, -⟩
    have := BeamcProofs.CertCheck.Region.contains_mem hc
    simp [st, vec, alloc.vec.Vec.deref] at this

/-! ## The machine states -/

def regsAt (w : BitVec 64) (r : Nat) : BitVec 64 := if r = 13 then w else sG.m.regs r

/-- Before the step: `sG` after the epoch's first bump. -/
def s : MachEv.State Bool := { sG with m := { sG.m with regs := regsAt (young0 + 16#64) } }

/-- After it. -/
def m' : BeamcProofs.Sim.MState := { s.m with pc := s.m.pc + 1, regs := regsAt (young0 + 32#64) }

theorem zonesIn : ZonesIn abiReal s Zn :=
  (zonesIn_zonesOf (s := sG)).congr rfl rfl rfl rfl rfl rfl

/-- **The walk is coherent** at a machine state whose `r13` is the word of the node the checker
has for it. -/
theorem coh {m : BeamcProofs.Sim.MState} {x : U32} (hx : x.val < 7) (hm : m.mem = memG)
    (hr : m.regs 13 = ρ x.val) :
    CohAtP (Frame (fun _ => 0) sp0 ctx0) Zn (Reads.ofState m) E.view (fun _ _ => none) E.memAt
      (fun _ => none) (fun _ => none) lits (ar, st 64#i64 x) := by
  have len : ar.nodes.val.length = 7 := rfl
  refine ⟨⟨by simp [BeamcProofs.CertCheck.RegFile.Sorted, st, vec], ?_, .inl none_eq⟩, ?_,
    ⟨fun _ => ?_, ?_⟩, fun p hp => (by cases hp), E, ρ, φ,
    ⟨pathVal, flagsVal, ⟨?_, fun h => absurd rfl h, ⟨memG, rfl, hm⟩, ⟨by simp [st, vec], ?_⟩, rfl⟩, rfl,
      by simp [ar, vec], ?_, region x⟩, fun _ _ _ _ => rfl, ?_, fun p hp => (by cases hp),
    fun p hp => (by cases hp), BeamcProofs.Sim.HeapView.Le.refl _, ⟨?_, fun _ _ _ _ => rfl⟩, rfl, rfl,
    rfl, fun x w h => (by cases h), rfl, rfl, rfl⟩
  · rintro r y ⟨e, he, -, rfl⟩
    cases mem_regs he; rw [len]; exact hx
  · intro e he; cases he
  · rw [len]; show (0#u32 : U32).val < 7; decide
  · constructor <;> intro t ht <;> cases ht
  · rintro r y ⟨e, he, rfl, rfl⟩
    cases mem_regs he; exact hr
  · intro M _ j hj; exact absurd hj (by simp [st, vec])
  · intro e he; cases he
  · -- no value node is in the arena, and the state's nodes reach only its nodes
    intro y hy T gT noT smT wfT z hz hv
    exfalso
    have preT := wArena_prefix gT.1
    have hy7 : y < 7 := by
      rcases hy with (⟨e, he, rfl⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨e, he, rfl⟩ | ⟨e, he, -⟩) | ⟨h, -⟩
      · cases mem_regs he; exact hx
      · cases he
      · cases he
      · have : e = (13#u32, 0#u32) := by simpa [st, vec] using he
        subst this; decide
      · cases he
      · exact absurd none_eq h
    have old : ∀ i < 7, (wArena T)[i]? = (wArena ar)[i]? := fun i hi =>
      BeamcProofs.CertCheck.Extend.old_at preT (by rw [w_ar]; exact hi)
    have hz7 : z < 7 := by
      clear hv
      induction hz with
      | refl => exact hy7
      | tail _ k ih =>
        obtain ⟨w, hw, -, kk, hk, rfl⟩ := k
        rw [old _ ih] at hw
        rcases w_cases hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
            ⟨-, rfl⟩ <;> simp [kidsW] at hk
        all_goals rcases hk with rfl | rfl <;> decide
    rw [old z hz7] at hv
    cases h : (wArena ar)[z]? with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; simp [noVal h] at hv
  · intro i k a b e n x h
    rcases w_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e

/-! ## The other premises of the step lemma -/

theorem facts : Facts ar := by
  refine ⟨?_, ?_, rfl, by simp [ar, vec], ?_⟩
  · intro i w h
    rcases w_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> simp [u]
  · intro i j k hi hj
    rcases w_cases hi with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rcases w_cases hj with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rfl
    all_goals cases e
  · intro i o a b
    have hn : ar.nodes.val = [.Fresh 0#u32, .Imm 16#u64, .Add 0#u32 1#u32,
        .Opaque 509607949#u32 none32 none32, .Add 3#u32 1#u32, .Imm 32#u64, .Add 0#u32 5#u32] := rfl
    rw [hn]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp

theorem noNewVal : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar) :=
  fun _ _ _ h => noVal h

theorem inArena {x : U32} (hx : x.val < 7) : InArena (ar, st 64#i64 x) := by
  refine ⟨⟨by simp [BeamcProofs.CertCheck.RegFile.Sorted, st, vec], ?_, .inl none_eq⟩, ?_,
    ⟨fun _ => ?_, ?_⟩⟩
  · rintro r y ⟨e, he, -, rfl⟩
    cases mem_regs he; exact hx
  · intro e he; cases he
  · show (0#u32 : U32).val < 7; decide
  · constructor <;> intro t ht <;> cases ht

theorem tree1 : MachTree (wArena ar) 1 := by
  refine .mk (w := .Imm 16#u64) rfl rfl ?_ ?_ ?_ <;> simp [flagsPlaced, kidsW]

theorem tree3 : MachTree (wArena ar) 3 := by
  refine .mk (w := .InReg 13#u32) rfl rfl ?_ ?_ ?_ <;> simp [flagsPlaced, kidsW]

theorem tree4 : MachTree (wArena ar) 4 := by
  refine .mk (w := .Add 3#u32 1#u32) rfl rfl ?_ ?_ ?_
  · show ∀ k ∈ kidsW (.Add 3#u32 1#u32), isFlagsLeaf (wArena ar)[k.val]? = false
    intro k hk
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  · intro k hk
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  · intro k hk
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact tree3
    · exact tree1

theorem ws_val : ws.val = [⟨.Reg 13#u32, 4#u32⟩] := rfl

theorem segWF : SegWF (wArena ar) ws := by
  have one : ∀ k (hk : k < ws.val.length), ws.val[k] = ⟨.Reg 13#u32, 4#u32⟩ := by
    intro k hk
    have : k = 0 := by rw [ws_val] at hk; simpa using hk
    subst this; rfl
  refine ⟨fun k hk _ => .inl ?_, fun k hk _ _ => ?_, fun k hk a wd hl => ?_, fun k hk hl => ?_⟩
  · rw [one k hk]; exact tree4
  · rw [one k hk]; rfl
  · rw [one k hk] at hl; cases hl
  · rw [one k hk] at hl; cases hl

/-- The write is no term comparison. -/
theorem noCmp : ¬ BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) ws.val := by
  rintro ⟨k, hk, -, c, a, b, x, hn, -⟩
  have : k = 0 := by rw [ws_val] at hk; simpa using hk
  subst this
  have h4 : (wArena ar)[4]? = some (.Opaque c a b) := hn
  rcases w_cases h4 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e

/-- **The machine step has the effect of the write**: `r13 := r13 + 16`, nothing else. -/
theorem effect (E' : WEnv) :
    StepEffect (wArena ar) E' (Reads.ofState s.m) (Reads.ofState m') ws.val := by
  rw [ws_val]
  have den : DenoteW (wArena ar) E' (Reads.ofState s.m) 4 (s.m.regs 13 + BitVec.ofNat 64 (16#u64 : U64).val) :=
    .add (a := 3#u32) (b := 1#u32) rfl ⟨by decide, by decide⟩ (.inReg (r := 13#u32) rfl) (.imm (c := 16#u64) rfl)
  refine MachStepEffect.StepEffect.reg (v := s.m.regs 13 + BitVec.ofNat 64 (16#u64 : U64).val)
    ⟨by unfold noneIdx; decide, tree4, den⟩ ?_ rfl rfl
  funext r
  show regsAt (young0 + 32#64) r = Function.update (regsAt (young0 + 16#64)) 13 _ r
  by_cases h : r = 13
  · subst h; rw [Function.update_self]; decide
  · rw [Function.update_of_ne h]; simp [regsAt, h]

/-- The register's node before the step is `heap0 + 16`. -/
theorem base : certcheck_mach.base_off ar 2#u32 = ok (0#u32, 16#i64) := by
  certcheck_eval

theorem heapRegFrom : BeamcProofs.CertCheck.YoungBelowHeap0.HeapRegFrom ar (st 64#i64 2#u32) := by
  refine ⟨by decide, by decide, fun _ _ _ => ⟨⟨2, (13#u32, 2#u32), by simp [st, vec], rfl, rfl⟩, ?_⟩⟩
  rintro x ⟨e, he, -, hx⟩
  cases mem_regs he
  obtain rfl : x = 2#u32 := UScalar.eq_of_val_eq hx.symm
  exact .inr ⟨16#i64, base, by decide, by decide, by decide⟩

/-- **The premises of the step lemma hold together at a step that moves the heap register**, and it
gives the bound there. -/
theorem second_bump :
    certcheck_mach.apply_writes ar (st 64#i64 2#u32) ws = ok (true, ar, st 64#i64 6#u32) ∧
    ZonesIn abiReal s Zn ∧ HeapMoves Arch.x86 abiReal s { s with m := m' } ∧
    m'.regs 13 ≠ s.m.regs 13 := by
  refine ⟨run, zonesIn, ?_, by decide⟩
  have w := BeamcProofs.CertCheck.HeapMove.applyWrites_heapWord (wordStable_frame _ _ _).frame
    (Reads.ofState s.m) (Reads.ofState m') run (coh (m := s.m) (x := 2#u32) (by decide) rfl rfl) facts
    noNewVal (inArena (by decide)) (fun E' _ _ _ _ => effect E') segWF (fun h => absurd h noCmp) heapRegFrom
    (by rw [← none_eq]; decide) (ctxWord abiReal s .heapLimit).isLt (HeapWalk.zone_bounds zonesIn)
  rcases w with e | ⟨_, hle, u, m⟩
  · exact .inl e
  · exact .inr ⟨hle, u, m.trans (show (young0 + 16#64).toNat % 8 = 0 by decide)⟩

end BeamcProofs.RouteB.Checker.HeapStepWitness
