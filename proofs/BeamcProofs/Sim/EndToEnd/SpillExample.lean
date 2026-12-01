/- A concrete BEAM stack-slot round trip over both extracted machine encoders. -/
import BeamcProofs.Sim.EndToEnd.X86
import BeamcProofs.Sim.EndToEnd.A64
import BeamcProofs.Sim.MachToIsa.Effects

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std beamc_core Spec
open Spec.Mach (CompilerCorrect LTS Star)

def spillBeam : Beam.Code := #[
  .allocate 1 0, .move (.int 42) (.y 0), .move (.int 7) (.x 0),
  .move (.reg (.y 0)) (.x 0), .deallocate 1, .ret]

def spillStart : Beam.State := ⟨0, fun _ => none, [], [], 4000⟩

/-- A source execution that performs only silent steps and returns the given outcome. -/
private inductive QuietReturn (code : Beam.Code) (o : Outcome) : Beam.State → Prop where
  | done {s} : Beam.stepBeam code s = .done o → QuietReturn code o s
  | next {s t} : Beam.stepBeam code s = .next none t → QuietReturn code o t → QuietReturn code o s

private theorem spillReturns : QuietReturn spillBeam (.val (.int 42)) spillStart :=
  .next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.done rfl)))))

private theorem quiet_correct {code : Beam.Code} {I : LTS} {k : Convention I}
    {s : Beam.State} {i : I.St} {o : Outcome} (hq : QuietReturn code o s)
    (hr : ∃ t, BytePath I k i [] t ∧ k.result t = some o) :
    CompilerCorrect code (observed I k) s i := by
  let R := fun (b : Beam.State) (j : I.St) =>
    QuietReturn code o b ∧ ∃ t, BytePath I k j [] t ∧ k.result t = some o
  refine ⟨R, ⟨?_, ?_⟩, hq, hr⟩
  · intro b j h e b' hstep
    obtain ⟨hrun, hpath⟩ := h
    obtain ⟨ev, he, rfl⟩ := hstep
    cases hrun with
    | done hd => rw [hd] at he; cases he
    | next hn ht =>
      rw [hn] at he
      cases he
      exact ⟨j, .refl _, ht, hpath⟩
  · intro b j result h hfinal
    obtain ⟨hqn, t, hpath, ht⟩ := h
    change Beam.stepBeam code b = .done result at hfinal
    cases hqn with
    | next hn _ => rw [hn] at hfinal; cases hfinal
    | done hd =>
      rw [hd] at hfinal
      cases hfinal
      exact ⟨t, hpath.observed, ht⟩

/-- At the example's exit, return the integer represented by the fixnum word.
The checked result word is 42 shifted left four bits with the small tag set. -/
def spillConvention {I : LTS} (pc : I.St → Nat) (result : I.St → BitVec 64)
    (exit : Nat) : Convention I :=
  ⟨pc, fun s => if pc s = exit ∧ result s = 687 then
    some (.val (.int ((result s).sshiftRight 4).toInt)) else none, fun _ _ => none⟩

private theorem spill_correct {I : LTS} (pc : I.St → Nat) (result : I.St → BitVec 64)
    {start finish : I.St} (h : Star I start [] finish) (hv : result finish = 687) :
    CompilerCorrect spillBeam (observed I (spillConvention pc result (pc finish))) spillStart start := by
  let k := spillConvention pc result (pc finish)
  have walk {a b tr} (run : Star I a tr b) :
      tr = [] → k.result b = some (.val (.int 42)) →
        ∃ t, BytePath I k a [] t ∧ k.result t = some (.val (.int 42)) := by
    induction run with
    | refl => exact fun _ hret => ⟨_, .nil _, hret⟩
    | @step a b _ ev tr he _ ih =>
      intro ht hret
      have htail := List.append_eq_nil_iff.mp ht
      by_cases hgood : pc a = pc finish ∧ result a = 687
      · refine ⟨a, .nil _, ?_⟩
        change (if pc a = pc finish ∧ result a = 687 then
          some (Outcome.val (Val.int ((result a).sshiftRight 4).toInt)) else none) = _
        rw [ite_eq_left hgood, hgood.2]
        rfl
      · have ha : k.result a = none := by simp only [k, spillConvention, ite_eq_right hgood]
        cases ev with
        | some => simp at htail
        | none =>
          obtain ⟨t, hpath, hreturn⟩ := ih htail.2 hret
          exact ⟨t, BytePath.cons ha he hpath, hreturn⟩
  have hf : k.result finish = some (.val (.int 42)) := by
    have hgood : pc finish = pc finish ∧ result finish = 687 := ⟨rfl, hv⟩
    change (if pc finish = pc finish ∧ result finish = 687 then
      some (Outcome.val (Val.int ((result finish).sshiftRight 4).toInt)) else none) = _
    rw [ite_eq_left hgood, hv]
    rfl
  exact quiet_correct spillReturns (walk h rfl hf)

def spillOps (base : U8) : Slice mach.MachOp := Slice.from [
  .MovRI 0#u8 687#u64, .Store 0#u8 base 8#i32,
  .MovRI 0#u8 127#u64, .Load 0#u8 base 8#i32] (by scalar_tac)

private theorem spill_op_cases {base : U8} {i : Nat} {op : mach.MachOp} (h : (spillOps base).val[i]? = some op) :
    op = .MovRI 0#u8 687#u64 ∨ op = .Store 0#u8 base 8#i32 ∨
    op = .MovRI 0#u8 127#u64 ∨ op = .Load 0#u8 base 8#i32 := by
  have hb := getSome_lt h
  change i < 4 at hb
  change ([mach.MachOp.MovRI 0#u8 687#u64, .Store 0#u8 base 8#i32,
    .MovRI 0#u8 127#u64, .Load 0#u8 base 8#i32] : List mach.MachOp)[i]? = some op at h
  interval_cases i <;> simp_all

private theorem spill_labels (base : U8) : LocalLabels (spillOps base).val 0 := by
  have hn : ∀ i l, ¬ LabelAt (spillOps base).val l i := by
    intro i l h
    rcases spill_op_cases h with hc | hc | hc | hc <;> cases hc
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  rcases spill_op_cases h with hc | hc | hc | hc <;> cases cc <;> cases hc

def spillMachine : MState := { pc := 0, regs := fun _ => 4096, flags := none }

private def spillAfterStore (base : U8) : MState :=
  ((spillMachine.set 0 687).adv.store64 0 base.val 8#i32).adv

def spillFinish (base : U8) : MState :=
  (((spillAfterStore base).set 0 127).adv.load64 0 base.val 8#i32).adv

private theorem spill_run (base : U8) (hb : IsGpr base) :
    Star (machLTS (spillOps base).val) spillMachine [] (spillFinish base) := by
  refine .step (e := none) ⟨rfl, MachStep.movRI (d := 0#u8) (imm := 687#u64) rfl (by unfold IsGpr; decide)⟩ ?_
  refine .step (e := none) ⟨rfl, MachStep.store (r := 0#u8) (b := base) (off := 8#i32) rfl (by unfold IsGpr; decide) hb⟩ ?_
  refine .step (e := none) ⟨rfl, MachStep.movRI (d := 0#u8) (imm := 127#u64) rfl (by unfold IsGpr; decide)⟩ ?_
  exact .step (e := none) ⟨rfl, MachStep.load (d := 0#u8) (b := base) (off := 8#i32) rfl (by unfold IsGpr; decide) hb⟩ (.refl _)

private theorem spill_x86_fragment {i : Nat} {op : mach.MachOp} (h : (spillOps 4#u8).val[i]? = some op) : FragX86 op := by
  rcases spill_op_cases h with rfl | rfl | rfl | rfl
  all_goals simp [FragX86, X86Tracked]

private theorem spill_a64_fragment {i : Nat} {op : mach.MachOp} (h : (spillOps 31#u8).val[i]? = some op) : FragA64 op := by
  rcases spill_op_cases h with rfl | rfl | rfl | rfl
  all_goals simp [FragA64, A64Tracked, A64Reg, A64Base]

/-- x86-64 stores the original tagged value, overwrites RAX, then reloads the value
from the slot based on RSP. The ISA run consumes bytes returned by the extracted emitter. -/
theorem spill_x86_correct :
    ∃ out e exit,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (spillOps 4#u8) 0#u32 0#usize 0#u32 = .ok (out, e) ∧
      out.bad = false ∧
      CompilerCorrect spillBeam (observed (x86LTS e.buf.val)
        (spillConvention X86St.pc (fun s => s.r 0) exit)) spillStart
        (x86Init (fun _ => 0) spillMachine) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  obtain ⟨out, e, addr, he, hb, hzero, hsim⟩ := x86_emit_ops_sim e0 (spillOps 4#u8) 0#u32 0#usize 0#u32
    (fun _ _ => spill_x86_fragment) (spill_labels _) (by change 40 < U32.max; scalar_tac) (by decide)
  let i0 := x86Init (fun _ => 0) spillMachine
  have hi : X86Match addr spillMachine i0 :=
    ⟨hzero.symm, (x86Init_match (fun _ => 0) spillMachine rfl).2⟩
  obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved (spill_run 4#u8 (by unfold IsGpr; decide)) i0 hi
  have hv : t.r 0 = 687 := (hreg.2.regs 0 (by decide)).trans (by decide)
  exact ⟨out, e, t.pc, he, hb, spill_correct (I := x86LTS e.buf.val) X86St.pc (fun s => s.r 0) ht hv⟩

/-- AArch64 performs the same stack-slot round trip using the SP register encoding. -/
theorem spill_a64_correct :
    ∃ out e exit,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (spillOps 31#u8) 0#u32 0#usize 0#u32 = .ok (out, e) ∧
      out.bad = false ∧
      CompilerCorrect spillBeam (observed (a64LTS e.buf.val)
        (spillConvention A64St.pc (fun s => s.x 0) exit)) spillStart
        (a64Init (fun _ => 0) spillMachine) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  obtain ⟨out, e, addr, pending, he, hb, hzero, hfirst, hlast, hsim⟩ :=
    a64_emit_ops_sim e0 (spillOps 31#u8) 0#u32 0#usize 0#u32 (fun _ _ => spill_a64_fragment)
      (spill_labels _) (by change 80 < U32.max; scalar_tac) (by decide)
  let i0 := a64Init (fun _ => 0) spillMachine
  have hi : A64FusedMatch addr pending spillMachine i0 :=
    (a64_fused_match_boundary hfirst).mpr ⟨hzero.symm, (a64Init_match (fun _ => 0) spillMachine rfl).2⟩
  obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved (spill_run 31#u8 (by unfold IsGpr; decide)) i0 hi
  have hout : A64Match addr (spillFinish 31#u8) t :=
    (a64_fused_match_boundary hlast).mp hreg
  have hv : t.x 0 = 687 := (hout.2.regs 0 (by unfold A64Reg; decide)).trans (by decide)
  exact ⟨out, e, t.pc, he, hb, spill_correct (I := a64LTS e.buf.val) A64St.pc (fun s => s.x 0) ht hv⟩

end BeamcProofs.Sim.EndToEnd
