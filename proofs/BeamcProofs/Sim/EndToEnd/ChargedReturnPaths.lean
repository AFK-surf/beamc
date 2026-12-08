import BeamcProofs.Sim.EndToEnd.ChargedEmitterWitness
import BeamcProofs.Sim.EndToEnd.ChargedSelection
import BeamcProofs.Sim.EndToEnd.ReachablePreemption

open Aeneas.Std

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open BeamcProofs.Spec
open beamc_core
open Mach (LTS Star)

set_option Elab.async false

def x86ReturnPCs (pc : Nat) : Prop := pc ∈ [0, 5, 9, 15, 20]
def a64ReturnPCs (pc : Nat) : Prop := pc ∈ [0, 4, 8, 12, 16]

instance (pc : Nat) : Decidable (x86ReturnPCs pc) := inferInstanceAs (Decidable (pc ∈ [0, 5, 9, 15, 20]))
instance (pc : Nat) : Decidable (a64ReturnPCs pc) := inferInstanceAs (Decidable (pc ∈ [0, 4, 8, 12, 16]))

private def x86Move : X86.Inst := ⟨0, false, [0xB8], 0, none, [27, 0, 0, 0]⟩
private def x86Debit : X86.Inst := ⟨0, true, [0x83], 5, some (.reg 14), [1]⟩
private def x86Branch : X86.Inst := ⟨0, false, [0x0F, 0x8E], 0, none, [5, 0, 0, 0]⟩
private def x86Jump : X86.Inst := ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩

private def readX86 (pc length : Nat) : Option X86.Inst :=
  X86.decodeX86 (((x86ReturnCode.drop pc).take length).map (·.bv))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem x86_table : ∀ (pc length : Fin 21), x86ReturnPCs pc.val →
    pc.val + length.val ≤ 20 →
    readX86 pc.val length.val = none ∨
      (pc.val = 0 ∧ length.val = 5 ∧ readX86 pc.val length.val = some x86Move) ∨
      (pc.val = 5 ∧ length.val = 4 ∧ readX86 pc.val length.val = some x86Debit) ∨
      (pc.val = 9 ∧ length.val = 6 ∧ readX86 pc.val length.val = some x86Branch) ∨
      (pc.val = 15 ∧ length.val = 5 ∧ readX86 pc.val length.val = some x86Jump) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem x86_debit_index : ∀ (pc length : Fin 21), pc.val + length.val ≤ 20 →
    readX86 pc.val length.val = some x86Debit → pc.val = 5 := by decide +kernel

private theorem fetched_x86 {pc bytes} (fetched : X86BytesAt x86ReturnCode pc bytes) :
    pc + bytes.length ≤ 20 ∧ readX86 pc bytes.length = X86.decodeX86 (bytes.map (·.bv)) := by
  obtain ⟨before, after, span, atPc⟩ := fetched
  rw [← atPc]
  have count : x86ReturnCode.length = 20 := rfl
  rw [span, List.length_append, List.length_append] at count
  refine ⟨by omega, ?_⟩
  simp [readX86, span, List.append_assoc]

theorem x86_return_debit_address {address}
    (layout : X86Layout (chargedReturnOps 14#u8).val x86ReturnCode address) : address 1 = 5 := by
  have op : (chargedReturnOps 14#u8).val[1]? = some (.AluRI .Sub 14#u8 1#i32) := rfl
  obtain ⟨bytes, fetched, _, _, decoded⟩ := layout.straight _ _ op trivial
  obtain ⟨bound, exactBytes⟩ := fetched_x86 fetched
  refine x86_debit_index ⟨address 1, by omega⟩ ⟨bytes.length, by omega⟩ bound ?_
  rw [exactBytes]
  exact decoded 1#i32 rfl

theorem x86_return_advances {s t : X86St} (inside : x86ReturnPCs s.pc)
    (step : (x86LTS x86ReturnCode).step s none t) : x86ReturnPCs t.pc ∧ s.pc < t.pc := by
  obtain ⟨_, bytes, op, fetched, decoded, executed⟩ := step
  obtain ⟨bound, exactBytes⟩ := fetched_x86 fetched
  have possible := x86_table ⟨s.pc, by omega⟩ ⟨bytes.length, by omega⟩ inside bound
  simp only [exactBytes, decoded, reduceCtorEq, Option.some.injEq, false_or] at possible
  generalize bytes.length = length at possible executed
  cases executed <;> (
    rcases possible with ⟨atPc, size, inst⟩ | ⟨atPc, size, inst⟩ | ⟨atPc, size, inst⟩ | ⟨atPc, size, inst⟩
    all_goals simp_all [x86ReturnPCs, X86St.adv, X86St.alu, X86St.write, x86Target,
      x86Move, x86Debit, x86Branch, x86Jump, X86.le32val])

private def a64Move : A64.Inst := .movWide 2 0 27 0
private def a64Debit : A64.Inst := .addSubImm true true false 27 27 1
private def a64Branch : A64.Inst := .bcond 13 2
private def a64Jump : A64.Inst := .branch false 1

private def readA64 (pc : Nat) : Option A64.Inst := (fetch32 a64ReturnCode pc).bind A64.decodeA64

private theorem a64_table : ∀ (pc : Fin 17), a64ReturnPCs pc.val →
    readA64 pc.val = none ∨
      (pc.val = 0 ∧ readA64 pc.val = some a64Move) ∨
      (pc.val = 4 ∧ readA64 pc.val = some a64Debit) ∨
      (pc.val = 8 ∧ readA64 pc.val = some a64Branch) ∨
      (pc.val = 12 ∧ readA64 pc.val = some a64Jump) := by decide

private theorem a64_debit_index : ∀ (pc : Fin 17), readA64 pc.val = some a64Debit → pc.val = 4 := by decide

private theorem mov_ri_phase {reg imm before after ws}
    (effect : A64StraightEffect (.MovRI reg imm) before after ws) : after = none := by
  cases effect <;> rfl

theorem a64_return_phase {code address pending}
    (layout : A64Layout (chargedReturnOps 27#u8).val code address pending) : pending 1 = none := by
  have op : (chargedReturnOps 27#u8).val[0]? = some (.MovRI 0#u8 27#u64) := rfl
  obtain ⟨_, _, _, effect, _⟩ := layout.straight _ _ op trivial
  exact mov_ri_phase effect

theorem a64_return_debit_address {address pending}
    (layout : A64Layout (chargedReturnOps 27#u8).val a64ReturnCode address pending) : address 1 = 4 := by
  have op : (chargedReturnOps 27#u8).val[1]? = some (.AluRI .Sub 27#u8 1#i32) := rfl
  obtain ⟨_, fetched, _, _, decoded⟩ := layout.straight _ _ op trivial
  obtain ⟨word, rfl, sub⟩ := decoded (a64_return_phase layout) 1#i32 rfl (by decide) (by decide)
  obtain ⟨before, after, span, atPc⟩ := fetched
  have codeLength : a64ReturnCode.length = 16 := rfl
  have bounded : address 1 ≤ 16 := by
    rw [span, List.length_append, List.length_append, atPc] at codeLength
    omega
  refine a64_debit_index ⟨address 1, by omega⟩ ?_
  simp only [readA64, codeAt_head ⟨before, after, span, atPc⟩, Option.bind_some]
  exact sub

theorem a64_return_advances {s t : A64St} (inside : a64ReturnPCs s.pc)
    (step : (a64LTS a64ReturnCode).step s none t) : a64ReturnPCs t.pc ∧ s.pc < t.pc := by
  obtain ⟨_, word, op, fetched, decoded, executed⟩ := step
  have bound : s.pc < 17 := by
    simp [a64ReturnPCs] at inside
    omega
  have possible := a64_table ⟨s.pc, bound⟩ inside
  simp only [readA64, fetched, Option.bind_some, decoded,
    reduceCtorEq, Option.some.injEq, false_or] at possible
  rcases possible with ⟨atPc, rfl⟩ | ⟨atPc, rfl⟩ | ⟨atPc, rfl⟩ | ⟨atPc, rfl⟩
  all_goals
    cases executed <;> simp_all [a64ReturnPCs, A64St.adv, A64St.wz, A64St.setF, brTarget]

/-- The return prefix comprises one ordinary move and one reduction check. -/
theorem x86_return_execution {first : X86St} {costs : Nat → Option Nat}
    (origin : first.pc = 0) (budget : first.r 14 = 2)
    (free : costs 0 = none) (charged : costs 5 = some 1) :
    ∃ last, EventReductionRun (x86RedsBackend x86ReturnCode) costs 2 first [] last ∧
      InstructionRun (x86LTS x86ReturnCode) 3 first last ∧ last.r 0 = 27 := by
  let move : List U8 := [0xB8#u8, 27#u8, 0#u8, 0#u8, 0#u8]
  let sub : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 1#u8]
  let branch : List U8 := [0x0F#u8, 0x8E#u8, 5#u8, 0#u8, 0#u8, 0#u8]
  let jump : List U8 := [0xE9#u8, 0#u8, 0#u8, 0#u8, 0#u8]
  let mid := (first.write 0 27).adv 5
  let debited := (mid.alu .Sub 14 1).adv 4
  let last := debited.adv 6
  have movedPc : mid.pc = 5 := by simp [mid, X86St.adv, X86St.write, origin]
  have kept : mid.r 14 = 2 := by simp [mid, X86St.adv, X86St.write, Function.update, budget]
  have readMove : X86BytesAt x86ReturnCode first.pc move := ⟨[], sub ++ branch ++ jump, rfl, origin.symm⟩
  have moveExec : ExecX86 move.length first x86Move mid :=
    .movRI (d := 0) (v := 27) rfl (by decide)
  have safeMove : ¬ X86Writes x86Move 14 := by
    intro writes
    generalize equation : x86Move = op at writes
    cases writes <;> simp_all [x86Move, X86.movImm, x86RegAlu, X86.aluOpcode]
    subst op
    simp_all
  have ordinary : X86Ordinary x86ReturnCode first mid :=
    ⟨move, x86Move, readMove, by decide, safeMove, moveExec⟩
  have readSub : X86BytesAt x86ReturnCode mid.pc sub := ⟨move, branch ++ jump, rfl, movedPc.symm⟩
  have readBranch : X86BytesAt x86ReturnCode (mid.pc + sub.length) branch :=
    ⟨move ++ sub, jump, rfl, by rw [movedPc]; rfl⟩
  have falls : x86CondHolds debited.flags 14 = some false := by
    change x86CondHolds (x86AluFlags .Sub (mid.r 14) 1) 14 = some false
    rw [kept]
    decide
  have spend : X86Reduction x86ReturnCode mid 1 false last := by
    refine ⟨sub, branch, 0x83, [1], 5, 0, 0, 0, by decide, by decide, readSub,
      by decide, readBranch, by decide, falls, ?_⟩
    exact ExecX86.jccNot (n := 6) (cc := 14) (by decide) falls
  have entryStep : RedsStep (x86RedsBackend x86ReturnCode) costs first none mid :=
    .ordinary (by change costs first.pc = none; rw [origin]; exact free) ordinary
  have reductionStep : RedsStep (x86RedsBackend x86ReturnCode) costs mid (redsEvent false) last :=
    .check (by change costs mid.pc = some 1; rw [movedPc]; exact charged) spend
  obtain ⟨afterSub, debit, continued⟩ := x86_reduction_steps spend
  refine ⟨last, .cons (taken := false) entryStep (.cons (taken := false) reductionStep (.nil _)),
    .step (x86_step readMove (by decide) moveExec) (.step debit (.step continued (.zero _))), ?_⟩
  simp [last, debited, mid, X86St.adv, X86St.alu, X86St.write, Function.update]

set_option maxRecDepth 4096 in
/-- The AArch64 move and the fused accounting step represent three raw instructions. -/
theorem a64_return_execution {first : A64St} {costs : Nat → Option Nat}
    (origin : first.pc = 0) (budget : first.x 27 = 2)
    (free : costs 0 = none) (charged : costs 4 = some 1) :
    ∃ last, EventReductionRun (a64RedsBackend a64ReturnCode) costs 2 first [] last ∧
      InstructionRun (a64LTS a64ReturnCode) 3 first last ∧ last.x 0 = 27 := by
  let mid := (first.wz 0 27).adv
  let debited := ((mid.wz 27 (mid.x 27 - 1)).setF (subFlags (mid.x 27) 1)).adv
  let last := debited.adv
  have movedPc : mid.pc = 4 := by simp [mid, A64St.adv, A64St.wz, origin]
  have kept : mid.x 27 = 2 := by simp [mid, A64St.adv, A64St.wz, Function.update, budget]
  have fetched : fetch32 a64ReturnCode first.pc = some 0xD2800360#32 := by rw [origin]; decide
  have decoded : A64.decodeA64 0xD2800360#32 = some a64Move := by decide
  have moveExec : ExecA64 first a64Move mid := .movWide (.inl ⟨rfl, rfl⟩)
  have ordinary : A64Ordinary a64ReturnCode first mid := ⟨_, _, fetched, decoded, by decide, moveExec⟩
  have falls : condHolds debited.nzcv 13 = false := by
    change condHolds (subFlags (mid.x 27) 1) 13 = false
    rw [kept]
    decide
  have spend : A64Reduction a64ReturnCode mid 1 false last := by
    refine ⟨1, 2, 0xF100077B, 0x5400004D, rfl, by rw [movedPc]; decide, by decide,
      by rw [movedPc]; decide, by decide, falls.symm, ?_⟩
    exact ExecA64.bcondNot (s := debited) (cond := 13) (imm19 := 2) falls
  have entryStep : RedsStep (a64RedsBackend a64ReturnCode) costs first none mid :=
    .ordinary (by change costs first.pc = none; rw [origin]; exact free) ordinary
  have reductionStep : RedsStep (a64RedsBackend a64ReturnCode) costs mid (redsEvent false) last :=
    .check (by change costs mid.pc = some 1; rw [movedPc]; exact charged) spend
  obtain ⟨afterSub, debit, continued⟩ := a64_reduction_steps spend
  refine ⟨last, .cons (taken := false) entryStep (.cons (taken := false) reductionStep (.nil _)),
    .step (a64_step fetched decoded moveExec) (.step debit (.step continued (.zero _))), ?_⟩
  simp [last, debited, mid, A64St.adv, A64St.wz, A64St.setF, Function.update]

theorem charged_return_prefix_quiet {I : LTS} (pc : I.St → Nat) {inside : Nat → Prop}
    (advances : ∀ {s t}, inside (pc s) → I.step s none t → inside (pc t) ∧ pc s < pc t)
    {start finish : I.St} (entry : inside (pc start)) (site : Nat) (arrives : pc finish = site) :
    QuietPrefix pc (fun p => if p = site then some 1 else none) start finish := by
  have forward {a b tr} (run : Star I a tr b) (silent : tr = []) (begin : inside (pc a)) :
      inside (pc b) ∧ pc a ≤ pc b := by
    induction run with
    | refl => exact ⟨begin, le_refl _⟩
    | @step _ _ _ event _ moved _ ih =>
      cases event with
      | some _ => simp at silent
      | none =>
        obtain ⟨mid, advanced⟩ := advances begin moved
        obtain ⟨last, ordered⟩ := ih silent mid
        exact ⟨last, advanced.le.trans ordered⟩
  intro before after path step rest
  obtain ⟨atBefore, _⟩ := forward path rfl entry
  obtain ⟨afterInside, increased⟩ := advances atBefore step
  have ordered := (forward rest rfl afterInside).2
  exact ite_eq_right (by omega)

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness
