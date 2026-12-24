import BeamcProofs.Sim.BeamToSsa.LiftTypeTransfer
import BeamcProofs.Sim.BeamToSsa.LiftFrameOps
import BeamcProofs.Sim.BeamToSsa.LiftHeldRegs
import BeamcProofs.Top.LiftBsMatchWrites
import BeamcProofs.Top.LiftDataOpcodes
import BeamcProofs.Top.LiftTestDecode
import BeamcProofs.Top.LiftHopShared

/-! # Registers that hold what the type bits say

`Typed` relates the lifter's type bits to the source machine's registers: a register with bit `k` holds a value of
kind `k`. This file proves the steps of that relation for one instruction: a write covered by the effect row, a
failure edge, a type test, a move, and `trim`. -/

namespace BeamcProofs.Top.LiftTypedRegs

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Layout)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
open BeamcProofs.Sim.BeamToSsa.LiftTypeWrites (effectTable effect_covers nil_dests pair_dests opcode_is)
open BeamcProofs.Sim.BeamToSsa.LiftSourceWrites (WriteListed slotOfArg slot_register)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle lowerStructured lowerComparison lowerBits lowerFloat lowerBitsExtra lowerRecords
  lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private mapGetMany evalIndependent from BeamcProofs.Spec.FullPrim

set_option maxHeartbeats 3000000

/-! ## What a type bit says -/

/-- The value has the kind of type bit `k` (`TY_MAP` 0, `TY_TUPLE` 1, `TY_LIST` 2, `TY_CONS` 3, `TY_BITSTR` 4,
`TY_BINARY` 5, `TY_NUMBER` 6, `TY_INT` 7, `TY_FLOAT` 8, `TY_ATOM` 9). -/
def Kind (k : Nat) : FullVal → Prop
  | .map _ => k = 0
  | .tuple _ => k = 1
  | .nil => k = 2
  | .cons _ _ => k = 2 ∨ k = 3
  | .bitstring slice => k = 4 ∨ (k = 5 ∧ slice.bits.length % 8 = 0)
  | .int _ => k = 6 ∨ k = 7
  | .floatBits _ => k = 6 ∨ k = 8
  | .atom _ => k = 9
  | _ => False

/-- A raw Boolean has no kind: a fact that holds of every value has no bit. -/
theorem no_kind {k : Nat} : ¬ Kind k (.bool true) := fun kind => kind

/-- The bits that the test of opcode `op` proves. -/
def TestBit (op k : Nat) : Prop :=
  (op = 156 ∧ k = 0) ∨ (op = 57 ∧ k = 1) ∨ (op = 56 ∧ (k = 2 ∨ k = 3)) ∨ (op = 55 ∧ k = 2) ∨
    (op = 53 ∧ (k = 4 ∨ k = 5)) ∨ (op = 129 ∧ k = 4) ∨ (op = 45 ∧ (k = 6 ∨ k = 7)) ∨
    (op = 46 ∧ (k = 6 ∨ k = 8)) ∨ (op = 47 ∧ k = 6) ∨ (op = 48 ∧ k = 9)

/-- The bits of a small constant. -/
theorem bits_within {w : BitVec 16} {P : Nat → Prop} (all : ∀ k, k < 16 → w.getLsbD k = true → P k) {k : Nat}
    (on : w.getLsbD k = true) : P k := all k (BitVec.lt_of_getLsbD on) on

private theorem or_run {r s : Result U16} {a b c : U16} (left : r = ok a) (right : s = ok b) (same : a ||| b = c) :
    (do
      let i ← r
      let i1 ← s
      ok (i ||| i1)) = ok c := by
  subst left right same
  simp only [bind_ok]

theorem ty_map : ssa.lift.TY_MAP = 1#u16 := by unfold ssa.lift.TY_MAP; rfl
theorem ty_tuple : ssa.lift.TY_TUPLE = ok 2#u16 := by unfold ssa.lift.TY_TUPLE; rfl
theorem ty_list : ssa.lift.TY_LIST = ok 4#u16 := by unfold ssa.lift.TY_LIST; rfl
theorem ty_cons : ssa.lift.TY_CONS = ok 12#u16 := by
  unfold ssa.lift.TY_CONS; exact or_run (a := 8#u16) rfl ty_list rfl
theorem ty_bitstr : ssa.lift.TY_BITSTR = ok 16#u16 := by unfold ssa.lift.TY_BITSTR; rfl
theorem ty_binary : ssa.lift.TY_BINARY = ok 48#u16 := by
  unfold ssa.lift.TY_BINARY; exact or_run (a := 32#u16) rfl ty_bitstr rfl
theorem ty_number : ssa.lift.TY_NUMBER = ok 64#u16 := by unfold ssa.lift.TY_NUMBER; rfl
theorem ty_int : ssa.lift.TY_INT = ok 192#u16 := by
  unfold ssa.lift.TY_INT; exact or_run (a := 128#u16) rfl ty_number rfl
theorem ty_float : ssa.lift.TY_FLOAT = ok 320#u16 := by
  unfold ssa.lift.TY_FLOAT; exact or_run (a := 256#u16) rfl ty_number rfl
theorem ty_atom : ssa.lift.TY_ATOM = ok 512#u16 := by unfold ssa.lift.TY_ATOM; rfl

/-- Every bit of the tested type is one of `TestBit`. -/
theorem tested_bit {op t : U16} (run : FnLift.tested_type op = ok t) {k : Nat} (on : t.bv.getLsbD k = true) :
    TestBit op.val k := by
  unfold FnLift.tested_type at run
  rw [ty_map, ty_tuple, ty_cons, ty_list, ty_binary, ty_bitstr, ty_int, ty_float, ty_number, ty_atom] at run
  split at run
  all_goals obtain rfl := Result.ok_injective run
  · exact .inl ⟨rfl, bits_within (w := 1#16) (P := fun k => k = 0) (by decide) on⟩
  · exact .inr (.inl ⟨rfl, bits_within (w := 2#16) (P := fun k => k = 1) (by decide) on⟩)
  · exact .inr (.inr (.inl ⟨rfl, bits_within (w := 12#16) (P := fun k => k = 2 ∨ k = 3) (by decide) on⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, bits_within (w := 4#16) (P := fun k => k = 2) (by decide) on⟩)))
  · exact .inr (.inr (.inr (.inr (.inl
      ⟨rfl, bits_within (w := 48#16) (P := fun k => k = 4 ∨ k = 5) (by decide) on⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl
      ⟨rfl, bits_within (w := 16#16) (P := fun k => k = 4) (by decide) on⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨rfl, bits_within (w := 192#16) (P := fun k => k = 6 ∨ k = 7) (by decide) on⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨rfl, bits_within (w := 320#16) (P := fun k => k = 6 ∨ k = 8) (by decide) on⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨rfl, bits_within (w := 64#16) (P := fun k => k = 6) (by decide) on⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨rfl, bits_within (w := 512#16) (P := fun k => k = 9) (by decide) on⟩))))))))
  · exact absurd on no_bit

/-! ## Registers of the two machines -/

/-- The machine slot of an analysis register. -/
def slotOf (lay : Layout) (id : Nat) : Option Nat :=
  if id < lay.nx.val then some id
  else if id < lay.nx.val + lay.ny.val then
    if id - lay.nx.val < 1024 then some (1024 + (id - lay.nx.val)) else none
  else some (2049 + (id - lay.nx.val - lay.ny.val))

/-- The layout's sizes, as `compute_layout` bounds them. -/
structure Small (lay : Layout) : Prop where
  x : lay.nx.val ≤ 1024
  y : lay.ny.val ≤ 1025

theorem slot_cases {lay : Layout} {id w : Nat} (at' : slotOf lay id = some w) :
    (id < lay.nx.val ∧ w = id) ∨
      (lay.nx.val ≤ id ∧ id < lay.nx.val + lay.ny.val ∧ id - lay.nx.val < 1024 ∧ w = 1024 + (id - lay.nx.val)) ∨
      (lay.nx.val + lay.ny.val ≤ id ∧ w = 2049 + (id - lay.nx.val - lay.ny.val)) := by
  unfold slotOf at at'
  split at at'
  · exact .inl ⟨by assumption, (Option.some.inj at').symm⟩
  · split at at'
    · split at at'
      · exact .inr (.inl ⟨by omega, by assumption, by assumption, (Option.some.inj at').symm⟩)
      · cases at'
    · exact .inr (.inr ⟨by omega, (Option.some.inj at').symm⟩)

theorem slot_x {lay : Layout} {id : Nat} (inside : id < lay.nx.val) : slotOf lay id = some id := by
  unfold slotOf
  rw [if_pos inside]

theorem slot_y {lay : Layout} {j : Nat} (inside : j < lay.ny.val) (window : j < 1024) :
    slotOf lay (lay.nx.val + j) = some (1024 + j) := by
  unfold slotOf
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  congr 2
  omega

/-- The scratch register of `bs_match` is no analysis register. -/
theorem slot_scratch {lay : Layout} (small : Small lay) {id : Nat} : slotOf lay id ≠ some 2048 := by
  intro at'
  have := small.x
  rcases slot_cases at' with ⟨inside, same⟩ | ⟨_, _, window, same⟩ | ⟨_, same⟩ <;> omega

theorem add_ok {x y : U32} (bound : x.val + y.val ≤ 5000) : ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  uadd_ok x y (by simp only [UScalar.max_UScalarTy_U32_eq]; have : U32.max = 4294967295 := U32.max_eq; omega)

/-- The lifter names the register of a written slot by its analysis register. -/
theorem rid_of_slot {s : FnLift} (small : Small s.lay) {b : beam.BeamArg} {w id : Nat}
    (slot : slotOfArg b = some w) (at' : slotOf s.lay id = some w) :
    ∃ r, FnLift.rid s b = ok (some r) ∧ r.val = id := by
  have xs := small.x
  have ys := small.y
  have onX : ∀ r : U32, r.val < 1024 → w = r.val → r.val = id := by
    intro r _ same
    rcases slot_cases at' with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega
  have onY : ∀ r : U32, r.val < 1024 → w = 1024 + r.val →
      ∃ i, s.lay.nx + r = ok i ∧ i.val = id := by
    intro r bound same
    obtain ⟨i, sum, value⟩ := add_ok (x := s.lay.nx) (y := r) (by omega)
    refine ⟨i, sum, ?_⟩
    rcases slot_cases at' with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega
  cases b with
  | XReg r =>
    have slot : (if r.val < 1024 then some r.val else none) = some w := by
      simp only [slotOfArg, Frontend.register, Frontend.floatRegister, Option.or_none] at slot
      exact slot
    split at slot
    · exact ⟨r, rfl, onX r (by assumption) (Option.some.inj slot).symm⟩
    · cases slot
  | YReg r =>
    have slot : (if r.val < 1024 then some (1024 + r.val) else none) = some w := by
      simp only [slotOfArg, Frontend.register, Frontend.floatRegister, Option.or_none] at slot
      exact slot
    split at slot
    · obtain ⟨i, sum, value⟩ := onY r (by assumption) (Option.some.inj slot).symm
      exact ⟨i, by simp only [FnLift.rid, sum, bind_ok], value⟩
    · cases slot
  | TypedReg r isY ty =>
    have slot : (if r.val < 1024 then some (if isY then 1024 + r.val else r.val) else none) = some w := by
      simp only [slotOfArg, Frontend.register, Frontend.floatRegister, Option.or_none] at slot
      exact slot
    split at slot
    · rename_i bound
      cases isY with
      | true =>
        obtain ⟨i, sum, value⟩ := onY r bound (Option.some.inj slot).symm
        exact ⟨i, by simp only [FnLift.rid, sum, bind_ok, ite_true], value⟩
      | false => exact ⟨r, rfl, onX r bound (Option.some.inj slot).symm⟩
    · cases slot
  | FReg r =>
    have slot : (if r.val < 1024 then some (2049 + r.val) else none) = some w := by
      simp only [slotOfArg, Frontend.register, Frontend.floatRegister, Option.none_or] at slot
      exact slot
    split at slot
    · rename_i bound
      have same := Option.some.inj slot
      obtain ⟨i, sum, value⟩ := add_ok (x := s.lay.nx) (y := s.lay.ny) (by omega)
      obtain ⟨j, sum', value'⟩ := add_ok (x := i) (y := r) (by omega)
      refine ⟨j, by simp only [FnLift.rid, sum, sum', bind_ok], ?_⟩
      rcases slot_cases at' with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega
    · cases slot
  | _ => simp [slotOfArg, Frontend.register, Frontend.floatRegister] at slot

/-- A register operand the front end reads is the machine slot of the lifter's register. -/
theorem slot_of_rid {s : FnLift} {b : beam.BeamArg} {r : U32} (named : FnLift.rid s b = ok (some r))
    {ctx : Frontend.Context} {src : FullBeam.Src} (source : ctx.src b = some src)
    (below : LiftHopGeneric.RegisterBelow s.lay b) :
    ∃ w, Frontend.register b = some w ∧ src = .reg w ∧ slotOf s.lay r.val = some w := by
  have of : ∀ {w : Nat}, Frontend.register b = some w → src = .reg w := by
    intro w reg
    have source : ((Frontend.register b).map FullBeam.Src.reg <|>
        (Frontend.immediate ctx.link ctx.module ctx.literals b).map FullBeam.Src.lit) = some src := source
    rw [reg] at source
    exact (Option.some.inj source).symm
  have onY : ∀ {q i : U32}, q.val < 1024 → q.val < s.lay.ny.val → s.lay.nx + q = ok i → r = i →
      slotOf s.lay r.val = some (1024 + q.val) := by
    intro q i window inside sum same
    have spec := UScalar.add_equiv s.lay.nx q
    rw [sum] at spec
    rw [same, spec.2.1]
    exact slot_y inside window
  cases b with
  | XReg q =>
    obtain rfl := Option.some.inj (Result.ok_injective named)
    by_cases bound : q.val < 1024
    · have reg : Frontend.register (.XReg q) = some q.val := by simp only [Frontend.register, if_pos bound]
      exact ⟨q.val, reg, of reg, slot_x below⟩
    · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, bound] at source
  | YReg q =>
    obtain ⟨i, sum, named⟩ := (bind_eq_ok _ _ _).mp named
    by_cases bound : q.val < 1024
    · have reg : Frontend.register (.YReg q) = some (1024 + q.val) := by simp only [Frontend.register, if_pos bound]
      exact ⟨_, reg, of reg, onY bound below sum (Option.some.inj (Result.ok_injective named)).symm⟩
    · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, bound] at source
  | TypedReg q isY ty =>
    by_cases bound : q.val < 1024
    · cases isY with
      | true =>
        have reg : Frontend.register (.TypedReg q true ty) = some (1024 + q.val) := by
          simp only [Frontend.register, if_pos bound, ite_true]
        have named : (do let i ← s.lay.nx + q; ok (some i)) = ok (some r) := named
        obtain ⟨i, sum, named⟩ := (bind_eq_ok _ _ _).mp named
        exact ⟨_, reg, of reg, onY bound (by simpa [LiftHopGeneric.RegisterBelow] using below) sum
          (Option.some.inj (Result.ok_injective named)).symm⟩
      | false =>
        have reg : Frontend.register (.TypedReg q false ty) = some q.val := by
          simp [Frontend.register, bound]
        have named : ok (some q) = ok (some r) := named
        obtain rfl := Option.some.inj (Result.ok_injective named)
        exact ⟨_, reg, of reg, slot_x (by simpa [LiftHopGeneric.RegisterBelow] using below)⟩
    · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, bound] at source
  | FReg q => simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at source
  | _ => cases Result.ok_injective named

/-! ## Typed registers -/

/-- Outside `skip`, every register holds a value of the kinds its type bits say. -/
def TypedExcept (lay : Layout) (skip : Nat → Prop) (types : List U16) (regs : RegFile) : Prop :=
  ∀ id k, Bit types id k → ¬ skip id → ∀ slot, slotOf lay id = some slot → ∀ v, regs slot = some v → Kind k v

/-- Every register holds a value of the kinds its type bits say. -/
abbrev Typed (lay : Layout) (types : List U16) (regs : RegFile) : Prop := TypedExcept lay (fun _ => False) types regs

/-- The row lists the register as written or cleared. -/
def Written (e : GuardEffect) (id : Nat) : Prop := (∃ r ∈ e.defs.val, r.val = id) ∨ ∃ r ∈ e.kills.val, r.val = id

theorem Typed.except {lay : Layout} {skip : Nat → Prop} {types : List U16} {regs : RegFile}
    (typed : Typed lay types regs) : TypedExcept lay skip types regs :=
  fun id k bit _ => typed id k bit fun none => none

/-- Facts that hold of any registers have no bit at a machine slot, and then hold after any write. -/
theorem free_bits {lay : Layout} {types : List U16} (free : ∀ regs, Typed lay types regs) {id k slot : Nat}
    (at' : slotOf lay id = some slot) : ¬ Bit types id k := fun bit =>
  no_kind (free (fun _ => some (.bool true)) id k bit (fun none => none) slot at' _ rfl)

theorem typed_free {lay : Layout} {types : List U16}
    (none' : ∀ id k slot, slotOf lay id = some slot → ¬ Bit types id k) (regs : RegFile) : Typed lay types regs :=
  fun id k bit _ slot at' => absurd bit (none' id k slot at')

theorem bit_zero {types : List U16} (zero : ∀ x ∈ types, x = 0#u16) {id k : Nat} : ¬ Bit types id k := by
  rintro ⟨x, found, on⟩
  rw [zero x (List.mem_of_getElem? found)] at on
  exact no_bit on

/-- Fewer facts hold of the same registers. -/
theorem Typed.fewer {lay : Layout} {a b : List U16} {regs : RegFile} (typed : Typed lay b regs)
    (fewer : Fewer a b) : Typed lay a regs := by
  rintro id k ⟨x, found, on⟩
  obtain ⟨y, found', has⟩ := fewer id x found
  exact typed id k ⟨y, found', has k on⟩

theorem writeMany_other : ∀ {ds : List Nat} {vs : List FullVal} {regs out : RegFile},
    regs.writeMany ds vs = some out → ∀ {slot : Nat}, slot ∉ ds → out slot = regs slot
  | [], [], _, _, written, _, _ => by cases written; rfl
  | [], _ :: _, _, _, written, _, _ => by cases written
  | _ :: _, [], _, _, written, _, _ => by cases written
  | d :: ds, v :: vs, regs, out, written, slot, outside => by
    have written : (regs.write d v).writeMany ds vs = some out := written
    rw [writeMany_other written fun member => outside (List.mem_cons_of_mem _ member)]
    show (if d = slot then some v else regs slot) = regs slot
    rw [if_neg fun same => outside (by rw [same]; exact List.mem_cons_self)]

/-- A write to registers in `skip` keeps the facts outside. -/
theorem TypedExcept.write {lay : Layout} {skip : Nat → Prop} {types : List U16} {regs out : RegFile} {ds : List Nat}
    {vs : List FullVal} (typed : TypedExcept lay skip types regs)
    (covered : ∀ w ∈ ds, ∀ id, slotOf lay id = some w → skip id) (written : regs.writeMany ds vs = some out) :
    TypedExcept lay skip types out := by
  intro id k bit outside slot at' v read
  rw [writeMany_other written fun member => outside (covered slot member id at')] at read
  exact typed id k bit outside slot at' v read

/-! ## The effect row covers a write -/

theorem low_small {op len n : Nat} (member : n ∈ (effectTable op len).2.1) : n ≤ 2 := by
  unfold effectTable at member
  split at member
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;> omega

/-- **Every written slot is in the row.** -/
theorem listed_written {s : FnLift} (small : Small s.lay) {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    {e : GuardEffect} (atIndex : input.m.code.val[j.val]? = some ins)
    (run : FnLift.effect_of s input j = ok (.Ok e)) {ctx : Frontend.Context} (same : ctx.module = input.m) {w : Nat}
    (listed : WriteListed ctx ins.opcode.val ins.args.val w) {id : Nat} (at' : slotOf s.lay id = some w) :
    Written e id := by
  refine .inl ?_
  have covers := effect_covers atIndex run
  have listOf : ∀ l : alloc.vec.Vec beam.BeamArg,
      ssa.lift.list_of (.List l) = ok (alloc.vec.Vec.deref l) := fun _ => rfl
  have derefVal : ∀ l : alloc.vec.Vec beam.BeamArg, (alloc.vec.Vec.deref l).val = l.val := fun l =>
    BeamcProofs.Ssa.deref_val l
  cases listed with
  | operand i b found slot listed =>
    obtain ⟨r, named, value⟩ := rid_of_slot small slot at'
    exact ⟨r, covers.dests i listed b r found named, value⟩
  | low listed =>
    obtain ⟨r, member, value⟩ := covers.low w listed
    refine ⟨r, member, ?_⟩
    have := low_small listed
    rcases slot_cases at' with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega
  | init op l found b member slot =>
    obtain ⟨r, named, value⟩ := rid_of_slot small (slot_register slot) at'
    exact ⟨r, nil_dests atIndex op run found (listOf l) (by rw [derefVal]; exact member) named, value⟩
  | pair op l found m b odd inList slot =>
    obtain ⟨r, named, value⟩ := rid_of_slot small (slot_register slot) at'
    exact ⟨r, (pair_dests atIndex op run).2 _ _ m b r found (listOf l) odd (by rw [derefVal]; exact inList) named,
      value⟩
  | scratch op slot =>
    subst slot
    exact absurd at' (slot_scratch small)
  | command op l found cs split c member b dst slot =>
    obtain ⟨r, named, value⟩ := rid_of_slot small (slot_register slot) at'
    exact ⟨r, (LiftBsMatchWrites.match_dests atIndex op run).2 _ _ cs found (listOf l)
      (by rw [derefVal, ← same]; exact split) c member b dst r named, value⟩

/-! ## The tested register and the move -/

/-- `ins` is no `move`: nothing is moved. -/
theorem no_move {s : FnLift} {ins : beam.BeamInstr} (other : ins.opcode.val ≠ 64) (d : U32) :
    FnLift.move_destination s ins ≠ ok (some d) := by
  intro run
  unfold FnLift.move_destination at run
  rw [if_neg (fun same => other (by rw [same]; simp [beam.opcodes.OP_MOVE]))] at run
  cases Result.ok_injective run

/-- The tested register is the second operand's, and its type is the opcode's. -/
theorem tested_parts {s : FnLift} {ins : beam.BeamInstr} {r : U32} {t : U16}
    (run : FnLift.tested_register s ins = ok (some (r, t))) :
    FnLift.tested_type ins.opcode = ok t ∧ ∃ b, ins.args.val[1]? = some b ∧ FnLift.rid s b = ok (some r) := by
  unfold FnLift.tested_register at run
  obtain ⟨tested, testedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases Result.ok_injective run
  · obtain ⟨b, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, named, run⟩ := (bind_eq_ok _ _ _).mp run
    cases o with
    | none =>
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
    | some q =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective run))
      exact ⟨testedRun, b, vec_read read, named⟩

/-! ## The facts after an instruction -/

/-- The facts on a failure edge hold of the registers the instruction left alone. -/
theorem typed_failure {lay : Layout} {e : GuardEffect} {types : Slice U16} {facts : List U16} {regs : RegFile}
    (typed : TypedExcept lay (Written e) types.val regs) (failure : FailureFacts e types facts) :
    Typed lay facts regs := by
  intro id k bit _
  rcases failure with ⟨defs, kills, rfl⟩ | ⟨after, forget, rfl⟩
  · refine typed id k bit ?_
    rintro (⟨r, member, _⟩ | ⟨r, member, _⟩)
    · rw [defs] at member; cases member
    · rw [kills] at member; cases member
  · obtain ⟨bit, kills, defs⟩ := forget_bits forget bit
    refine typed id k bit ?_
    rintro (⟨r, member, here⟩ | ⟨r, member, here⟩)
    · exact defs r member here
    · exact kills r member here

/-- **After an instruction without `trim`**: the tested register passed the test and the moved register holds the
moved value; every other fact was there before, in a register the row does not list. -/
theorem typed_next {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    {types out : Slice U16} (atIndex : input.m.code.val[j.val]? = some ins)
    (run : FnLift.transfer_types s input j e types = ok out) (still : e.trim.val = 0) {regs : RegFile}
    (typed : TypedExcept s.lay (Written e) types.val regs)
    (tested : ∀ r t, FnLift.tested_register s ins = ok (some (r, t)) → ∀ k, t.bv.getLsbD k = true →
      ∀ slot, slotOf s.lay r.val = some slot → ∀ v, regs slot = some v → Kind k v)
    (moved : ∀ d m, FnLift.move_destination s ins = ok (some d) → FnLift.move_source_type s ins types = ok m →
      ∀ k, m.bv.getLsbD k = true → ∀ slot, slotOf s.lay d.val = some slot → ∀ v, regs slot = some v → Kind k v) :
    Typed s.lay out.val regs := by
  intro id k bit _ slot at' v read
  obtain ⟨m, movedRun, origin⟩ := transfer_bits atIndex run bit
  rcases origin with ⟨r, t, test, rfl, on⟩ | ⟨d, dest, rfl, on⟩ | ⟨⟨carried, kills, defs⟩, _⟩
  · exact tested r t test k on slot at' v read
  · exact moved d m dest movedRun k on slot at' v read
  · have was : Bit types.val id k := by
      by_cases window : s.lay.nx.val ≤ id ∧ id < s.lay.nx.val + s.lay.ny.val
      · have bit := (carried.y window.1 window.2).2.2
        rw [still, Nat.add_zero] at bit
        exact bit
      · exact carried.others (by omega)
    refine typed id k was ?_ slot at' v read
    rintro (⟨r, member, here⟩ | ⟨r, member, here⟩)
    · exact defs r member here
    · exact kills r member here

/-- **After `trim`**: the Y facts move down with the Y registers. -/
theorem typed_trim {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    {types out : Slice U16} (atIndex : input.m.code.val[j.val]? = some ins) (op : ins.opcode = 136#u16)
    (run : FnLift.transfer_types s input j e types = ok out) (small : Small s.lay) {trim : LiftGuard.SourceTrim}
    (count : e.trim.val = trim.count) {regs : RegFile} (typed : Typed s.lay types.val regs) :
    Typed s.lay out.val (trim.regs regs) := by
  intro id k bit _ slot at' v read
  obtain ⟨m, movedRun, origin⟩ := transfer_bits atIndex run bit
  have xs := small.x
  rcases origin with ⟨r, t, test, rfl, on⟩ | ⟨d, dest, rfl, on⟩ | ⟨⟨carried, _, _⟩, _⟩
  · have none' := tested_bit (tested_parts test).1 on
    rw [op] at none'
    have value : (136#u16 : U16).val = 136 := rfl
    rw [value] at none'
    unfold TestBit at none'
    omega
  · exact absurd dest (no_move (by rw [op]; decide) d)
  · rcases slot_cases at' with ⟨inside, rfl⟩ | ⟨low, high, window, rfl⟩ | ⟨high, rfl⟩
    · rw [LiftGuard.SourceTrim.regs_other _ _ (.inl (by omega))] at read
      exact typed _ k (carried.others (.inl inside)) (fun none => none) _ at' v read
    · obtain ⟨_, inside, was⟩ := carried.y low high
      by_cases kept : id - s.lay.nx.val + trim.count < 1024
      · rw [LiftGuard.SourceTrim.regs_kept _ _ kept] at read
        refine typed _ k was (fun none => none) (1024 + (id - s.lay.nx.val + trim.count)) ?_ v read
        have position : id + e.trim.val = s.lay.nx.val + (id - s.lay.nx.val + trim.count) := by omega
        rw [position]
        exact slot_y (by omega) kept
      · rw [LiftGuard.SourceTrim.regs_dropped _ _ (by omega) window] at read
        cases read
    · rw [LiftGuard.SourceTrim.regs_other _ _ (.inr (by omega))] at read
      exact typed id k (carried.others (.inr high)) (fun none => none) _ at' v read

/-! ## The row's `trim` -/

/-- Only `trim` renumbers the Y registers. -/
theorem trim_zero {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    (atIndex : input.m.code.val[j.val]? = some ins) (other : ins.opcode.val ≠ 136)
    (run : FnLift.effect_of s input j = ok (.Ok e)) : e.trim.val = 0 := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code j ins atIndex
  by_cases handler : LiftEffectFields.handlerOpcode ins.opcode = false
  · have fields := LiftEffectFields.Worker.effect_of s input j indexed handler _ run
    have trim : e.trim = 0#u32 := (Prod.mk.inj (Prod.mk.inj fields).2).2
    rw [trim]
    rfl
  · by_cases ends : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16 ∨ ins.opcode = 106#u16
    · obtain ⟨_, _, _, _, _, _, trim⟩ := LiftFrame.handler_end_effect_fields atIndex ends run
      rw [trim]
      rfl
    · have push : ins.opcode = 104#u16 ∨ ins.opcode = 62#u16 := by
        have bits : ∀ {x : U16}, ins.opcode.bv = x.bv → ins.opcode = x := fun {x} same =>
          UScalar.eq_of_val_eq (show ins.opcode.val = x.val from congrArg BitVec.toNat same)
        have cases : ins.opcode.bv = 62#16 ∨ ins.opcode.bv = 63#16 ∨ ins.opcode.bv = 104#16 ∨
            ins.opcode.bv = 105#16 ∨ ins.opcode.bv = 106#16 ∨ ins.opcode.bv = 136#16 := by
          by_contra none'
          simp only [not_or] at none'
          exact handler (by simp [LiftEffectFields.handlerOpcode, none'])
        rcases cases with h | h | h | h | h | h
        · exact .inr (bits h)
        · exact absurd (.inl (bits h)) ends
        · exact .inl (bits h)
        · exact absurd (.inr (.inl (bits h))) ends
        · exact absurd (.inr (.inr (bits h))) ends
        · exact absurd (by rw [bits (x := 136#u16) h]; rfl) other
      unfold FnLift.effect_of at run
      rw [indexed, bind_ok] at run
      obtain ⟨e0, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
      have start : e0.trim = 0#u32 := (congrArg (fun e : GuardEffect => e.trim) (Result.ok_injective fresh)).symm
      rcases push with opcode | opcode
      all_goals
        rw [opcode] at run
        reduce_at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨e1, defined, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
        have kept := LiftEffectFields.Worker.def_arg s e0 _ _ defined
        have trim : e1.trim = e0.trim := (Prod.mk.inj (Prod.mk.inj kept).2).2
        show e1.trim.val = 0
        rw [trim, start]
        rfl

/-! ## Moves and tests -/

/-- A move's destination, and where its type comes from. -/
theorem move_parts {s : FnLift} {ins : beam.BeamInstr} (op : ins.opcode.val = 64) {a b : beam.BeamArg}
    (args : ins.args.val = [a, b]) {d : U32} {m : U16} {types : Slice U16}
    (dest : FnLift.move_destination s ins = ok (some d)) (source : FnLift.move_source_type s ins types = ok m) :
    FnLift.rid s b = ok (some d) ∧ ∀ k, m.bv.getLsbD k = true →
      ∃ r, FnLift.rid s a = ok (some r) ∧ Bit types.val r.val k := by
  have is : ins.opcode = beam.opcodes.OP_MOVE := opcode_is (by rw [op]; simp [beam.opcodes.OP_MOVE])
  unfold FnLift.move_destination at dest
  unfold FnLift.move_source_type at source
  rw [if_pos is] at dest source
  obtain ⟨b', readB, dest⟩ := (bind_eq_ok _ _ _).mp dest
  obtain ⟨a', readA, source⟩ := (bind_eq_ok _ _ _).mp source
  have atB := vec_read readB
  have atA := vec_read readA
  rw [args] at atB atA
  obtain rfl : b = b' := Option.some.inj atB
  obtain rfl : a = a' := Option.some.inj atA
  refine ⟨dest, fun k on => ?_⟩
  obtain ⟨o, named, source⟩ := (bind_eq_ok _ _ _).mp source
  cases o with
  | none =>
    obtain rfl := Result.ok_injective source
    exact absurd on no_bit
  | some r =>
    obtain ⟨i, cast, read⟩ := (bind_eq_ok _ _ _).mp source
    refine ⟨r, named, m, ?_, on⟩
    rw [← cast_usize r, Result.ok_injective cast]
    exact slice_read read

/-- A passed type test proves the kinds its opcode records. -/
theorem check_kind {T : TypeTest} {op : Nat} {v : FullVal}
    (same : (op = 45 ∧ T = .integer) ∨ (op = 46 ∧ T = .float) ∨ (op = 47 ∧ T = .number) ∨ (op = 53 ∧ T = .binary) ∨
      (op = 55 ∧ T = .list) ∨ (op = 129 ∧ T = .bitstring) ∨ (op = 48 ∧ T = .atom) ∨ (op = 56 ∧ T = .nonEmptyList) ∨
      (op = 57 ∧ T = .tuple))
    (passed : TypeTest.check T [v] = some true) {k : Nat} (bit : TestBit op k) : Kind k v := by
  unfold TestBit at bit
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    cases v <;> first
      | (simp [TypeTest.check, FullVal.typeTestOperand, TypeTest.nonTermAnswer] at passed; done)
      | (simp only [Kind]; omega)
      | (simp [TypeTest.check, FullVal.typeTestOperand] at passed
         simp only [Kind]
         omega)

/-- The primitives the later source tables never rename. -/
def Kept (prim : Prim) : Prop :=
  (∃ T, prim = .typeTest T) ∨ prim = .hasMapFields ∨ prim = .move ∨ prim = .reRaise

/-- What a passed test of the instruction proves of the tested register. -/
structure Tests (ctx : Frontend.Context) (ins : beam.BeamInstr) (x : LiftGuard.SourceInstruction) : Prop where
  operand : ∃ b src, ins.args.val[1]? = some b ∧ ctx.src b = some src ∧
    ((∃ prim fail, x = .reference (.exec prim [src] [] fail) ∧ Kept prim ∧
      ∀ {World : Type} (runtime : Runtime World) (m : Nat) (process process' : Process World) (v : FullVal)
        (results : List FullVal) (trace : Trace), prim.eval runtime m process [v] = .values results process' trace →
        ∀ k, TestBit ins.opcode.val k → Kind k v) ∨
    (∃ g, x = .guard g ∧ g.subject = src ∧ ∀ v, g.guard.test v = true → ∀ k, TestBit ins.opcode.val k → Kind k v))

/-- **`is_map` (156)** on one operand. -/
theorem lower_is_map {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 156) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ fail a src t, ins.args.val = [fail, a] ∧ ctx.src a = some src ∧
      l = [.exec .hasMapFields [src] [] (some t)] := by
  obtain ⟨i, single, rfl⟩ := LiftDataOpcodes.single_lowered (by omega) (by omega) low
  rw [op] at single
  generalize ins.args.val = args at single ⊢
  have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
  have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
  have cmp : lowerComparison ctx 156 args = none := by
    unfold lowerComparison
    split <;> rfl
  have bits : lowerBits ctx 156 args = none := by
    unfold lowerBits
    split <;> first | rfl | omega | simp_all
  have float : lowerFloat ctx 156 args = none := by
    unfold lowerFloat
    split <;> first | rfl | omega | simp_all
  have extra : lowerBitsExtra ctx 156 args = none := by
    unfold lowerBitsExtra
    dsimp only
    split <;> first | rfl | omega | simp_all
  have records : lowerRecords ctx 156 args = none := by
    unfold lowerRecords
    split <;> first | rfl | omega | simp_all
  have frame : lowerFrameAndTypes ctx 156 args = none := by
    unfold lowerFrameAndTypes
    split <;> first | rfl | omega | simp_all
  have groups : lowerSingle ctx pc 156 args = (lowerComparison ctx 156 args <|> lowerBits ctx 156 args <|>
      lowerStructured ctx 156 args <|> lowerFloat ctx 156 args <|> lowerBitsExtra ctx 156 args <|>
      lowerRecords ctx 156 args <|> lowerFrameAndTypes ctx 156 args) := rfl
  rw [groups, cmp, bits, float, extra, records, frame, none_left, none_left] at single
  simp only [none_right] at single
  unfold lowerStructured at single
  split at single <;> first | omega | (cases single; done) | skip
  rename_i fail a _
  obtain ⟨o, _, single⟩ := Option.bind_eq_some_iff.mp single
  obtain ⟨t, _, single⟩ := Option.bind_eq_some_iff.mp single
  obtain ⟨src, source, single⟩ := Option.bind_eq_some_iff.mp single
  exact ⟨fail, a, src, t, rfl, source, by rw [Option.some.inj single]⟩

/-- `is_tuple`, `is_nonempty_list` and `is_atom` are type guards, not reference instructions. -/
theorem guard_not_lowered {ctx : Frontend.Context} {pc op : Nat} {args : List beam.BeamArg}
    (guards : op = 57 ∨ op = 56 ∨ op = 48) : lowerSingle ctx pc op args = none := by
  have cmp : lowerComparison ctx op args = none := by
    unfold lowerComparison
    split
    · rcases guards with rfl | rfl | rfl <;> rfl
    · rfl
  have bits : lowerBits ctx op args = none := by
    unfold lowerBits
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have structured : lowerStructured ctx op args = none := by
    unfold lowerStructured
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have float : lowerFloat ctx op args = none := by
    unfold lowerFloat
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have extra : lowerBitsExtra ctx op args = none := by
    unfold lowerBitsExtra
    dsimp only
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have records : lowerRecords ctx op args = none := by
    unfold lowerRecords
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have frame : lowerFrameAndTypes ctx op args = none := by
    unfold lowerFrameAndTypes
    rcases guards with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
  have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
      lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
      lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
    rcases guards with rfl | rfl | rfl <;> rfl
  rw [groups, cmp, bits, structured, float, extra, records, frame]
  rfl

/-- `typeTest_parts` for the six unary tests the analysis records. -/
theorem lower_recorded_test {ctx : Frontend.Context} {op : Nat} {T : TypeTest} {args : List beam.BeamArg}
    {i : FullBeam.Instr}
    (same : (op = 45 ∧ T = .integer) ∨ (op = 46 ∧ T = .float) ∨ (op = 47 ∧ T = .number) ∨ (op = 53 ∧ T = .binary) ∨
      (op = 55 ∧ T = .list) ∨ (op = 129 ∧ T = .bitstring))
    (low : lowerFrameAndTypes ctx op args = some i) :
    ∃ fail src sv pc, args = [fail, src] ∧ ctx.src src = some sv ∧ i = .exec (.typeTest T) [sv] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    split at low <;> first | omega | (cases low; done) | skip
    obtain ⟨srcs, pc, hs, _, e⟩ := LiftTestDecode.typeTest_parts low
    obtain ⟨sv, source, rfl⟩ := LiftTestDecode.one_src hs
    exact ⟨_, _, sv, pc, rfl, source, e⟩

theorem typeTest_checked {World : Type} {runtime : Runtime World} {m : Nat} {process process' : Process World}
    {T : TypeTest} {args results : List FullVal} {trace : Trace}
    (run : (Prim.typeTest T).eval runtime m process args = .values results process' trace) :
    T.check args = some true := by
  have run : evalIndependent runtime process (.typeTest T) args = .values results process' trace := run
  simp only [evalIndependent] at run
  split at run
  · assumption
  · cases run
  · cases run

/-- **Every recorded test** is one instruction that continues only on a value of the recorded kinds. -/
theorem lowered_tests {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {pieces : List LiftGuard.SourceInstruction} (run : LiftGuard.lowerSource ctx pc ins = some pieces)
    {k : Nat} (bit : TestBit ins.opcode.val k) : ∃ x, pieces = [x] ∧ Tests ctx ins x := by
  have ops : ins.opcode.val = 156 ∨ ins.opcode.val = 57 ∨ ins.opcode.val = 56 ∨ ins.opcode.val = 48 ∨
      LiftTestDecode.TypeTestOpcode ins.opcode.val := by
    unfold TestBit at bit
    unfold LiftTestDecode.TypeTestOpcode
    omega
  unfold LiftGuard.lowerSource at run
  split at run
  · rename_i lowered low
    obtain rfl := Option.some.inj run
    rcases Classical.em (ins.opcode.val = 156) with isMap | notMap
    · obtain ⟨fail, a, src, t, args, source, rfl⟩ := lower_is_map isMap low
      refine ⟨_, rfl, a, src, by rw [args]; rfl, source, .inl ⟨_, _, rfl, .inr (.inl rfl), ?_⟩⟩
      intro World runtime m process process' v results trace ran k bit
      have ran : mapGetMany false process [v] = .values results process' trace := ran
      have zero : k = 0 := by unfold TestBit at bit; omega
      cases v with
      | map entries => exact zero
      | _ => simp [mapGetMany] at ran
    · by_cases guards : ins.opcode.val = 57 ∨ ins.opcode.val = 56 ∨ ins.opcode.val = 48
      · obtain ⟨i, single, _⟩ := LiftDataOpcodes.single_lowered (by omega) (by omega) low
        rw [guard_not_lowered guards] at single
        cases single
      · have tests : LiftTestDecode.TypeTestOpcode ins.opcode.val := by
          rcases ops with op | op | op | op | op
          · exact absurd op notMap
          · exact absurd (.inl op) guards
          · exact absurd (.inr (.inl op)) guards
          · exact absurd (.inr (.inr op)) guards
          · exact op
        obtain ⟨i, single, rfl⟩ := LiftTestDecode.lower_type_group tests low
        have recorded : ∃ T, (ins.opcode.val = 45 ∧ T = TypeTest.integer) ∨ (ins.opcode.val = 46 ∧ T = .float) ∨
            (ins.opcode.val = 47 ∧ T = .number) ∨ (ins.opcode.val = 53 ∧ T = .binary) ∨
            (ins.opcode.val = 55 ∧ T = .list) ∨ (ins.opcode.val = 129 ∧ T = .bitstring) := by
          have left : ins.opcode.val = 45 ∨ ins.opcode.val = 46 ∨ ins.opcode.val = 47 ∨ ins.opcode.val = 53 ∨
              ins.opcode.val = 55 ∨ ins.opcode.val = 129 := by
            unfold TestBit at bit
            omega
          rcases left with op | op | op | op | op | op
          · exact ⟨_, .inl ⟨op, rfl⟩⟩
          · exact ⟨_, .inr (.inl ⟨op, rfl⟩)⟩
          · exact ⟨_, .inr (.inr (.inl ⟨op, rfl⟩))⟩
          · exact ⟨_, .inr (.inr (.inr (.inl ⟨op, rfl⟩)))⟩
          · exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨op, rfl⟩))))⟩
          · exact ⟨_, .inr (.inr (.inr (.inr (.inr ⟨op, rfl⟩))))⟩
        obtain ⟨T, recorded⟩ := recorded
        obtain ⟨fail, src, sv, pc, args, source, rfl⟩ := lower_recorded_test recorded single
        refine ⟨_, rfl, src, sv, by rw [args]; rfl, source, .inl ⟨_, _, rfl, .inl ⟨T, rfl⟩, ?_⟩⟩
        intro World runtime m process process' v results trace ran k bit
        refine check_kind ?_ (typeTest_checked ran) bit
        rcases recorded with h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · split at run
    · rename_i g decoded
      obtain rfl := Option.some.inj run
      obtain ⟨opcode, fail, subject, rest, args, _, source, _⟩ := LiftTestDecode.guard_decoded decoded
      refine ⟨_, rfl, subject, g.subject, by rw [args]; rfl, source, .inr ⟨g, rfl, rfl, ?_⟩⟩
      intro v passed k bit
      have passed : TypeTest.check g.guard.toTest [v] = some true := by
        unfold LiftGuard.TypeGuard.test at passed
        cases answer : TypeTest.check g.guard.toTest [v] with
        | none => rw [answer] at passed; cases passed
        | some b => rw [answer] at passed; exact congrArg some passed
      rw [opcode] at bit
      cases kind : g.guard with
      | atom =>
        rw [kind] at bit passed
        exact check_kind (op := 48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))) passed bit
      | nil =>
        rw [kind] at bit
        have value : (LiftGuard.TypeGuard.nil.opcode).val = 52 := rfl
        rw [value] at bit
        unfold TestBit at bit
        omega
      | nonemptyList =>
        rw [kind] at bit passed
        exact check_kind (op := 56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))) passed bit
      | tuple =>
        rw [kind] at bit passed
        exact check_kind (op := 57) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))) passed bit
      | tupleArity arity =>
        rw [kind] at bit
        have value : (LiftGuard.TypeGuard.tupleArity arity).opcode.val = 58 := rfl
        rw [value] at bit
        unfold TestBit at bit
        omega
    · -- the other decoders take none of these opcodes
      exfalso
      rename_i noGuard
      have none' : LiftGuard.decodeData ctx ins = none ∧ LiftGuard.decodeSelect ctx ins = none ∧
          LiftGuard.decodeRaise ctx ins = none ∧ LiftGuard.decodeTrim ins = none := by
        unfold LiftTestDecode.TypeTestOpcode at ops
        rcases ops with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [LiftGuard.decodeData, LiftGuard.decodeSelect, LiftGuard.decodeRaise, LiftGuard.decodeTrim, h]
      rw [none'.1, none'.2.1, none'.2.2.1, none'.2.2.2] at run
      cases run

end BeamcProofs.Top.LiftTypedRegs
