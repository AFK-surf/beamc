import BeamcProofs.Sim.SsaToMach.LowerRtPreemption
import BeamcProofs.Sim.SsaToMach.LowerRtPlacement
import BeamcProofs.Sim.SsaToMach.CheckedControl
import BeamcProofs.Sim.MachToIsa.X86DecodeBoundary

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt beamc_core
open BeamcProofs.Spec
open BeamcProofs.Ssa (pp ppEdge ppReds)
open EndToEnd (PhaseProjection reachableQuietMachine)

/-- Entry checks the budget, then falls through to a latch with a backward
jump. The taken reduction branch leaves the quiet interval at the cold label. -/
def backedgeOps (reg : U8) (cost : U32) : Slice beamc_core.mach.MachOp :=
  Slice.from ([.Label 0#u32] ++ CheckedControl.reductionOps reg (ReductionPlacement.debitImmediate cost.val) 1#u32 ++
    [.Jmp 0#u32, .Label 1#u32]) (by change 5 ≤ Usize.max; scalar_tac)

def backedgeCosts (cost : U32) (pc : Nat) : Option Nat :=
  if pc = 0 then some (ReductionPlacement.emittedCost cost.val) else none

def backedgeBoundaries (latch : Nat) (pc : Nat) : Prop := pc = 0 ∨ pc = latch

private theorem costs_positive {cost : U32} (positive : 0 < cost.val) :
    ∀ pc k, backedgeCosts cost pc = some k → 1 ≤ k := by
  intro pc k h
  unfold backedgeCosts at h
  split at h
  · cases Option.some.inj h
    exact (ReductionPlacement.emittedCost_positive positive).1
  · cases h

private theorem backedge_labels (reg : U8) (cost : U32) : LocalLabels (backedgeOps reg cost).val 2 := by
  constructor
  · intro i l here
    have bounded : i < 5 := getSome_lt here
    interval_cases i <;> change some _ = some (beamc_core.mach.MachOp.Label l) at here <;> cases here <;> decide
  · intro i j l one two
    have iBound : i < 5 := getSome_lt one
    have jBound : j < 5 := getSome_lt two
    interval_cases i <;> change some _ = some (beamc_core.mach.MachOp.Label l) at one <;> cases one <;>
      interval_cases j <;> change some _ = some (beamc_core.mach.MachOp.Label _) at two <;> cases two <;> rfl
  · intro i cc l here
    have bounded : i < 5 := getSome_lt here
    interval_cases i <;> change some _ = some (localBranchOp cc l) at here <;>
      cases cc <;> change some _ = some _ at here <;> cases here <;>
      first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩

private theorem immediate_fits {cost : U32} (positive : 0 < cost.val) :
    0 < (ReductionPlacement.debitImmediate cost.val).val ∧
      (ReductionPlacement.debitImmediate cost.val).val < 4096 := by
  rw [ReductionPlacement.debitImmediate_val]
  obtain ⟨lo, hi⟩ := ReductionPlacement.emittedCost_positive positive
  omega

/-- Byte-level facts about the two quiet boundaries of the selected loop. -/
private structure BackedgeLayout {S : Type} (native : RedsBackend S) (cost : U32) (latch : Nat) : Prop where
  separated : latch ≠ 0
  continues : ∀ {s t}, native.pc s = 0 → native.check s (ReductionPlacement.emittedCost cost.val) false t →
    native.pc t = latch
  returns : ∀ {s t}, native.pc s = latch → native.ordinary s t → native.pc t = 0

private theorem BackedgeLayout.closed {S : Type} {native : RedsBackend S} {cost latch}
    (layout : BackedgeLayout native cost latch) {s t}
    (inside : backedgeBoundaries latch (native.pc s)) (step : RedsStep native (backedgeCosts cost) s none t) :
    backedgeBoundaries latch (native.pc t) := by
  generalize silent : (none : Option Mach.Obs) = ev at step
  cases step with
  | ordinary free moved =>
    rcases inside with entry | latchPc
    · simp [backedgeCosts, entry] at free
    · exact Or.inl (layout.returns latchPc moved)
  | @check _ k taken amount reduced =>
    cases taken
    · have entry : native.pc s = 0 := by
        by_contra away
        simp [backedgeCosts, away] at amount
      have exactCost : ReductionPlacement.emittedCost cost.val = k := by
        simpa [backedgeCosts, entry] using amount
      exact Or.inr (layout.continues entry (exactCost ▸ reduced))
    · cases silent

/-- The graph of CoreSSA instruction positions and positive charge sites. -/
def localPoints (f : ssa.SsaFunction) : Mach.RedsMachine where
  St := Unit
  step _ _ _ := False
  pc _ := 0
  reds _ := 0
  edge := ppEdge f
  isRedsNode := ppReds f

/-- The sole uncharged transfer is the latch's jump to the header.
The reduction check, including its fallthrough, is one charged group. -/
private def BackedgeLayout.project {S : Type} {native : RedsBackend S} {cost latch}
    (layout : BackedgeLayout native cost latch) {f : ssa.SsaFunction} {header tail : Nat}
    (back : ppEdge f (pp tail 0) (pp header 0)) (free : ¬ ppReds f (pp tail 0)) :
    PhaseProjection (localPoints f)
      (reachableQuietMachine (native.machine (backedgeCosts cost)) (backedgeBoundaries latch)) where
  width := 1
  positive := Nat.zero_lt_one
  point pc := if pc = 0 then pp header 0 else pp tail 0
  phase _ := 0
  bounded _ := Nat.zero_lt_one
  edges := by
    rintro _ _ ⟨s, t, rfl, rfl, inside, step⟩ uncharged
    have notEntry : native.pc s ≠ 0 := by
      intro atEntry
      apply uncharged
      change ((backedgeCosts cost) (native.pc s)).isSome = true
      simp [backedgeCosts, atEntry]
    have atLatch := inside.resolve_left notEntry
    change RedsStep native (backedgeCosts cost) s none t at step
    generalize silent : (none : Option Mach.Obs) = ev at step
    cases step with
    | ordinary _ moved =>
      have atEntry := layout.returns atLatch moved
      right
      change ppEdge f (if native.pc s = 0 then pp header 0 else pp tail 0)
        (if native.pc t = 0 then pp header 0 else pp tail 0) ∧
        ¬ ppReds f (if native.pc s = 0 then pp header 0 else pp tail 0)
      simpa only [notEntry, atEntry, ite_false, ite_true] using And.intro back free
    | check amount _ => simp [backedgeCosts, notEntry] at amount

theorem x86_jump_pc {n : Nat} {s t : X86St} {a b c d : BitVec 8} {target : Nat}
    (exec : ExecX86 n s ⟨0, false, [0xE9], 0, none, [a, b, c, d]⟩ t)
    (destination : x86Target s.pc n (X86.le32val a b c d) = some target) : t.pc = target := by
  generalize eq : (⟨0, false, [0xE9], 0, none, [a, b, c, d]⟩ : X86.Inst) = ins at exec
  cases exec <;> simp_all [x86RegAlu]
  · subst ins
    simp [X86.movImm] at *

theorem x86_check_pc {n : Nat} {s t : X86St} {a b c d : BitVec 8}
    (exec : ExecX86 n s ⟨0, false, [0x0F, 0x8E], 0, none, [a, b, c, d]⟩ t)
    (falls : x86CondHolds s.flags 14 = some false) : t.pc = s.pc + n := by
  generalize eq : (⟨0, false, [0x0F, 0x8E], 0, none, [a, b, c, d]⟩ : X86.Inst) = ins at exec
  cases exec <;> simp_all [x86RegAlu, X86St.adv]
  · subst ins
    simp [X86.movImm] at *
  · rename_i cc _ _ _ _ _ size taken _
    have mask := congrArg (fun x : BitVec 8 => x &&& 15#8) eq.1
    change 14#8 = (128#8 ||| cc) &&& 15#8 at mask
    rw [BitVec.and_or_distrib_right, show (128#8 &&& 15#8) = 0#8 from rfl, BitVec.zero_or] at mask
    have number := congrArg BitVec.toNat mask
    rw [BitVec.toNat_and] at number
    change 14 = cc.toNat &&& (2 ^ 4 - 1) at number
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow size] at number
    have same : cc = 14#8 := BitVec.eq_of_toNat_eq number.symm
    rw [same, falls] at taken
    cases taken

private theorem x86_layout {code addr cost}
    (origin : addr 0 = 0)
    (layout : X86Layout (backedgeOps 14#u8 cost).val code addr) :
    BackedgeLayout (x86RedsBackend code) cost (addr 3) := by
  have first : addr 1 = 0 := (layout.label 0 0#u32 rfl).trans origin
  let imm := ReductionPlacement.debitImmediate cost.val
  obtain ⟨sub, subAt, next, _, subDecode⟩ :=
    layout.straight 1 (.AluRI .Sub 14#u8 imm) rfl trivial
  change addr 2 = addr 1 + sub.length at next
  have subDecoded := subDecode imm rfl
  have subNonempty : sub ≠ [] := by
    rintro rfl
    cases subDecoded
  obtain ⟨branch, a, b, c, d, branchAt, branchDecode, afterBranch, _⟩ := layout.jcc 2 .Le 1#u32 rfl
  obtain ⟨jump, ja, jb, jc, jd, jumpAt, jumpDecode, target⟩ := layout.jmp 3 0#u32 rfl
  change addr 3 = addr 2 + branch.length at afterBranch
  have takenTarget := target 0 rfl
  rw [origin] at takenTarget
  refine ⟨?_, ?_, ?_⟩
  · have someBytes := List.length_pos_iff.mpr subNonempty
    omega
  · intro s t atEntry check
    change s.pc = 0 at atEntry
    change X86Reduction code s _ false t at check
    obtain ⟨s1, s2, opc, immBytes, x, y, z, w, _, _, gotSub, decodedSub, gotBranch,
      decodedBranch, falls, executed⟩ := check
    rw [atEntry, ← first] at gotSub
    obtain ⟨rfl, _⟩ := x86_decode_boundary gotSub decodedSub subAt subDecoded
    have branchPc : s.pc + s1.length = addr 2 := by omega
    rw [branchPc] at gotBranch
    obtain ⟨rfl, _⟩ := x86_decode_boundary gotBranch decodedBranch branchAt branchDecode
    have ended := x86_check_pc executed falls
    change t.pc = s.pc + s1.length + s2.length at ended
    change t.pc = addr 3
    omega
  · intro s t atLatch moved
    change s.pc = addr 3 at atLatch
    obtain ⟨bytes, ins, fetched, decoded, _, executed⟩ := moved
    rw [atLatch] at fetched
    obtain ⟨rfl, rfl⟩ := x86_decode_boundary fetched decoded jumpAt jumpDecode
    exact x86_jump_pc executed (atLatch.symm ▸ takenTarget)

private theorem a64_layout {code addr pending cost} (positive : 0 < cost.val)
    (origin : addr 0 = 0)
    (layout : A64Layout (backedgeOps 27#u8 cost).val code addr pending) :
    addr 3 = 8 ∧ BackedgeLayout (a64RedsBackend code) cost 8 := by
  obtain ⟨_, firstPhase, first⟩ := layout.label 0 0#u32 rfl
  change addr 1 = addr 0 at first
  let imm := ReductionPlacement.debitImmediate cost.val
  obtain ⟨words, _, next, _, decode⟩ := layout.straight 1 (.AluRI .Sub 27#u8 imm) rfl trivial
  have fits := immediate_fits positive
  obtain ⟨_, rfl, _⟩ := decode firstPhase imm rfl fits.1.le fits.2
  obtain ⟨_, _, _, _, _, _, afterBranch, _⟩ := layout.jcc 2 .Le 1#u32 rfl
  change addr 3 = addr 2 + 4 at afterBranch
  have latchPc : addr 3 = 8 := by
    change addr 2 = addr 1 + 4 at next
    omega
  obtain ⟨_, _, _, atJump, decodedJump, target⟩ := layout.jmp 3 0#u32 rfl
  have destination := target 0 rfl
  rw [origin] at destination
  rw [latchPc] at atJump destination
  refine ⟨latchPc, by decide, ?_, ?_⟩
  · intro s t entry check
    change A64Reduction code s _ false t at check
    obtain ⟨_, _, _, _, _, _, _, _, _, falls, exec⟩ := check
    cases exec with
    | bcondTaken yes _ => rw [yes] at falls; cases falls
    | bcondNot _ =>
      change s.pc + 4 + 4 = 8
      change s.pc = 0 at entry
      omega
  · intro s t atLatch moved
    change s.pc = 8 at atLatch
    obtain ⟨word, ins, fetched, decoded, _, executed⟩ := moved
    rw [atLatch, atJump] at fetched
    obtain rfl := Option.some.inj fetched
    rw [decodedJump] at decoded
    obtain rfl := Option.some.inj decoded
    cases executed
    rename_i actual
    rw [atLatch, destination] at actual
    exact Option.some.inj actual.symm


/-- The selected two-block CoreSSA region. The header has exactly the
positive check output by production hoisting, then jumps to an empty
latch. This slice implements the two branches with no argument copies. -/
structure HoistedBackedge (f : ssa.SsaFunction) (cost : U32) where
  header : U32
  latch : U32
  headerValid : header.val < f.blocks.val.length
  latchValid : latch.val < f.blocks.val.length
  positive : 0 < cost.val
  input : ssa.SsaBlock
  hoisted : lower_rt.hoist_reds input cost = ok f.blocks.val[header.val].instrs
  headerLength : f.blocks.val[header.val].instrs.val.length = 1
  headerJump : f.blocks.val[header.val].term = .Jump latch (alloc.vec.Vec.new _)
  latchEmpty : f.blocks.val[latch.val].instrs.val = []
  latchJump : f.blocks.val[latch.val].term = .Jump header (alloc.vec.Vec.new _)

theorem HoistedBackedge.header_rows {f cost} (region : HoistedBackedge f cost) :
    (f.blocks.val[region.header.val]'region.headerValid).instrs.val = [.RedsCheck cost] := by
  obtain ⟨row, singleton⟩ := List.length_eq_one_iff.mp region.headerLength
  have rows := LowerRtPlacement.hoist_reds_rows_of_ok region.hoisted
  rw [ite_eq_left region.positive, singleton] at rows
  have head : some row = some (.RedsCheck cost) :=
    congrArg (fun xs : List ssa.SsaInstr => xs[0]?) rows
  simpa only [Option.some.inj head] using singleton

private theorem HoistedBackedge.back {f cost} (region : HoistedBackedge f cost) :
    ppEdge f (pp region.latch.val 0) (pp region.header.val 0) := by
  refine ⟨_, _, region.latchValid, rfl, Or.inr (Or.inr ⟨?_, region.header, ?_, region.headerValid, rfl⟩)⟩
  · rw [region.latchEmpty]
    rfl
  · rw [region.latchJump]
    simp [BeamcProofs.Ssa.termTargets]

private theorem HoistedBackedge.free {f cost} (region : HoistedBackedge f cost) :
    ¬ ppReds f (pp region.latch.val 0) := by
  rintro ⟨b, i, valid, within, same, _⟩
  have eq := congrArg Nat.unpair same
  simp only [pp, Nat.unpair_pair, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rw [region.latchEmpty] at within
  exact Nat.not_lt_zero _ within

/-- The latch jump consumes the strict decrease from the checked cycle rank. -/
theorem HoistedBackedge.rank_decreases {f cost} (region : HoistedBackedge f cost)
    (certificate : Mach.ReductionCertificate (localPoints f) (functionRankBound f)) :
    certificate.rank (pp region.header.val 0) < certificate.rank (pp region.latch.val 0) :=
  certificate.decreasing _ _ region.back region.free

/-- The accepted CoreSSA path starts with the hoisted debit, branches to
the other block and returns via its uncharged terminator. -/
theorem HoistedBackedge.source_loop {f cost} (region : HoistedBackedge f cost) :
    ppReds f (pp region.header.val 0) ∧
    ppEdge f (pp region.header.val 0) (pp region.header.val 1) ∧
    ppEdge f (pp region.header.val 1) (pp region.latch.val 0) ∧
    ppEdge f (pp region.latch.val 0) (pp region.header.val 0) := by
  have rows := region.header_rows
  have within : 0 < (f.blocks.val[region.header.val]'region.headerValid).instrs.val.length := by
    rw [rows]
    exact Nat.zero_lt_one
  refine ⟨⟨_, _, region.headerValid, within, rfl, ?_⟩,
    ⟨_, _, region.headerValid, rfl, Or.inl ⟨within, rfl⟩⟩, ?_, region.back⟩
  · have head : (f.blocks.val[region.header.val]'region.headerValid).instrs.val[0]'within = .RedsCheck cost := by
      have atRow := congrArg (fun xs : List ssa.SsaInstr => xs[0]?) rows
      exact (List.getElem?_eq_some_iff.mp atRow).2
    exact ⟨cost, head, region.positive⟩
  · refine ⟨_, _, region.headerValid, rfl, Or.inr (Or.inr ⟨?_, region.latch, ?_, region.latchValid, rfl⟩)⟩
    · rw [rows]
      rfl
    · rw [region.headerJump]
      simp [BeamcProofs.Ssa.termTargets]

private theorem x86_frag (cost : U32) (i : Nat) (op : beamc_core.mach.MachOp)
    (found : (backedgeOps 14#u8 cost).val[i]? = some op) : FragX86 op := by
  have bounded : i < 5 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | trivial | exact (by decide : (14 : Nat) < 16) | exact (by exact Or.inr (fun _ _ => rfl) : MachIntCond .Le)

private theorem a64_frag (cost : U32) (i : Nat) (op : beamc_core.mach.MachOp)
    (found : (backedgeOps 27#u8 cost).val[i]? = some op) : FragA64 op := by
  have bounded : i < 5 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | trivial | exact (by exact Or.inr (fun _ _ => rfl) : MachIntCond .Le)

def X86BackedgeEmitted (f : ssa.SsaFunction) (cost : U32) : Prop :=
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (backedgeOps 14#u8 cost) 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 0 = 0 ∧ 0 < address 3 ∧
      X86Layout (backedgeOps 14#u8 cost).val e.buf.val address ∧
      ReachableBoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (backedgeCosts cost)
        (backedgeBoundaries (address 3)) (functionRankBound f)

/-- The real x86 emitter supplies the latch and the decoded backedge. The
constructed projection transfers the accepted function's rank to the two
reachable byte boundaries for every admissible counter value. -/
theorem x86_hoisted_backedge {f : ssa.SsaFunction} {cost : U32}
    (region : HoistedBackedge f cost)
    (certificate : Mach.ReductionCertificate (localPoints f) (functionRankBound f)) :
    X86BackedgeEmitted f cost := by
  unfold X86BackedgeEmitted
  obtain ⟨out, e, address, emitted, valid, origin, laidOut⟩ :=
    x86_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (backedgeOps 14#u8 cost) 2#u32 0#usize 0#u32
      (x86_frag cost) (backedge_labels _ _) (by change 50 < U32.max; scalar_tac)
      (by change 50 < 2147483648; decide)
  have layout := x86_layout origin laidOut
  let phase := layout.project region.back region.free
  have bounded : ReachableBoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
      (backedgeCosts cost) (backedgeBoundaries (address 3)) (phase.bound (functionRankBound f)) :=
    x86_reachable_preemption (fun seen stepped => layout.closed seen stepped)
      (costs_positive region.positive) (phase.liftCertificate certificate)
  have rank : phase.bound (functionRankBound f) = functionRankBound f := by
    simp [PhaseProjection.bound, phase, BackedgeLayout.project]
  exact ⟨out, e, address, emitted, valid, origin, Nat.pos_of_ne_zero layout.separated, laidOut, rank ▸ bounded⟩

def A64BackedgeEmitted (f : ssa.SsaFunction) (cost : U32) : Prop :=
    ∃ out e address pending,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (backedgeOps 27#u8 cost) 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 0 = 0 ∧ address 3 = 8 ∧
      A64Layout (backedgeOps 27#u8 cost).val e.buf.val address pending ∧
      ReachableBoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (backedgeCosts cost)
        (backedgeBoundaries 8) (functionRankBound f)

/-- AArch64 has the same two quiet boundaries, with the latch eight bytes
after entry. The phase projection comes from those decoded edges. -/
theorem a64_hoisted_backedge {f : ssa.SsaFunction} {cost : U32}
    (region : HoistedBackedge f cost)
    (certificate : Mach.ReductionCertificate (localPoints f) (functionRankBound f)) :
    A64BackedgeEmitted f cost := by
  unfold A64BackedgeEmitted
  obtain ⟨out, e, address, pending, emitted, valid, origin, _, _, laidOut⟩ :=
    a64_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (backedgeOps 27#u8 cost) 2#u32 0#usize 0#u32
      (a64_frag cost) (backedge_labels _ _) (by change 100 < U32.max; scalar_tac)
      (by change 100 < 1048576; decide)
  obtain ⟨latch, layout⟩ := a64_layout region.positive origin laidOut
  let phase := layout.project region.back region.free
  have bounded : ReachableBoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
      (backedgeCosts cost) (backedgeBoundaries 8) (phase.bound (functionRankBound f)) :=
    a64_reachable_preemption (fun seen stepped => layout.closed seen stepped)
      (costs_positive region.positive) (phase.liftCertificate certificate)
  have rank : phase.bound (functionRankBound f) = functionRankBound f := by
    simp [PhaseProjection.bound, phase, BackedgeLayout.project]
  exact ⟨out, e, address, pending, emitted, valid, origin, latch, laidOut, rank ▸ bounded⟩

end BeamcProofs.Sim.SsaToMach.CycleReductions
