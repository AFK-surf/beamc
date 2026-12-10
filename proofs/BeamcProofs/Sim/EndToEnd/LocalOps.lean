/- Locally checked integer operation selection and physical register agreement. -/
import BeamcProofs.Sim.EndToEnd.Selection
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std
open beamc_core
open Spec
open Spec.Mach (Star Loc)
open SsaToMach (writeOne)

theorem aligned_write {legal sel s m d v w}
    (h : @Aligned legal sel s m) (hreds : d ≠ sel.redsReg) (hv : integerBits v = some w)
    (hpc : m.pc + 1 = sel.index s.point.next)
    (hlive : ∀ r, sel.live s.point.next r → r ≠ d → sel.live s.point r)
    (hd : d < 32) (hfp : ∀ r, sel.liveFp s.point.next r → sel.liveFp s.point r)
    (hslots : ∀ k, sel.liveSlot s.point.next k → sel.liveSlot s.point k ∧
      sel.slotAddress (m.set d w).adv k = sel.slotAddress m k) :
    Aligned sel {s with point := s.point.next, bank := writeOne s.bank (.gpr d) v} (m.set d w).adv := by
  refine ⟨hpc, h.bounded, ?_, ?_, ?_, ?_⟩
  · simp [MState.adv, MState.set, Function.update, Ne.symm hreds, h.reds]
  · intro r hr vr hvr
    by_cases he : r = d
    · subst r
      have heq : v = vr := by simpa [writeOne] using hvr
      simpa [MState.adv, MState.set, ← heq] using hv
    · have hbank : s.bank (.gpr r) = some vr := by simpa [writeOne, he] using hvr
      simpa [MState.adv, MState.set, Function.update, he] using h.bank r (hlive r hr he) vr hbank

  · intro r hr vr hvr
    have hnum := (sel.fpLegal _ _ hr).1
    have hne : r ≠ d := by omega
    have hbank : s.bank (.fpr (r - 32)) = some vr := by simpa [writeOne] using hvr
    simpa [MState.adv, MState.set, Function.update, hne] using h.fp r (hfp r hr) vr hbank
  · intro k hk vr hvr
    obtain ⟨hbefore, haddr⟩ := hslots k hk
    have hbank : s.bank (.slot k) = some vr := by simpa [writeOne] using hvr
    rw [haddr]
    exact h.spill k hbefore vr hbank

theorem select_constant {ops : List mach.MachOp} {m : MState} {d : U8} {imm : U64}
    (h : ops[m.pc]? = some (mach.MachOp.MovRI d imm)) (hd : IsGpr d) :
    Star (machLTS ops) m [] (m.set d.val imm.bv).adv :=
  Star.single (e := none) ⟨rfl, .movRI h hd⟩

theorem select_move {ops : List mach.MachOp} {m : MState} {d a : U8}
    (h : ops[m.pc]? = some (mach.MachOp.MovRR d a)) (hd : IsGpr d) (ha : IsGpr a) :
    Star (machLTS ops) m [] (m.set d.val (m.regs a.val)).adv :=
  Star.single (e := none) ⟨rfl, .movRR h hd ha⟩

/-- The copy and two-address ALU sequence uses the original RHS. Allocation
must therefore keep the destination separate from the RHS. -/
theorem select_alu {ops : List mach.MachOp} {m : MState} {d a b : U8} {op : mach.AluOp}
    (h0 : ops[m.pc]? = some (.MovRR d a)) (h1 : ops[m.pc + 1]? = some (.AluRR op d b))
    (hd : IsGpr d) (ha : IsGpr a) (hb : IsGpr b) (hn : b.val ≠ d.val) :
    let x := m.regs a.val
    let y := m.regs b.val
    Star (machLTS ops) m [] ((m.alu op d.val x y).adv.adv) := by
  let mid := (m.set d.val (m.regs a.val)).adv
  have hm : (machLTS ops).step m none mid := ⟨rfl, .movRR h0 hd ha⟩
  have hh : MachStep ops mid _ := MachStep.aluRR h1 hd hb
  have e1 : mid.regs d.val = m.regs a.val := by simp [mid, MState.adv, MState.set]
  have e2 : mid.regs b.val = m.regs b.val := by
    simp [mid, MState.adv, MState.set, Function.update, hn]
  rw [e1, e2] at hh
  have e3 : (mid.alu op d.val (m.regs a.val) (m.regs b.val)).adv =
      (m.alu op d.val (m.regs a.val) (m.regs b.val)).adv.adv := by
    simp only [mid, MState.alu_adv, MState.alu_set_same]
  rw [e3] at hh
  exact Star.step (e := none) hm (Star.single (e := none) ⟨rfl, hh⟩)

theorem select_cmp_branch {ops : List mach.MachOp} {m : MState} {a b : U8}
    {c : mach.Cond} {label : U32} {target : Nat} {take : Bool}
    (h0 : ops[m.pc]? = some (.CmpRR a b)) (h1 : ops[m.pc + 1]? = some (.Jcc c label))
    (ha : IsGpr a) (hb : IsGpr b) (hl : LabelAt ops label target)
    (hc : cmpCond c (m.regs a.val) (m.regs b.val) = some take) :
    let mid := (m.setFlags (some (m.regs a.val, m.regs b.val))).adv
    Star (machLTS ops) m [] (if take then mid.goto target else mid.adv) := by
  let mid := (m.setFlags (some (m.regs a.val, m.regs b.val))).adv
  have hs : (machLTS ops).step m none mid := ⟨rfl, .cmpRR h0 ha hb⟩
  have hcmp : c ≠ .MulOvf := by
    intro h
    subst c
    cases hc
  have hcond : mid.condition c = some take := by
    rw [mid.condition_of_flags c hcmp (a := m.regs a.val) (b := m.regs b.val) rfl]
    exact hc
  cases take
  · exact Star.step (e := none) hs (Star.single (e := none) ⟨rfl, .jccNot h1 hcond⟩)
  · exact Star.step (e := none) hs (Star.single (e := none) ⟨rfl, .jccTaken h1 hcond hl⟩)


/-- A spill followed by a reload from the same slot preserves the source
word. Both word representations use the same frame memory. -/
theorem select_spill_reload {ops : List mach.MachOp} {m : MState}
    {d r b : U8} {off : I32}
    (hstore : ops[m.pc]? = some (.Store r b off))
    (hload : ops[m.pc + 1]? = some (.Load d b off))
    (hr : IsGpr r ∨ IsFpr r) (hd : IsGpr d ∨ IsFpr d) (hb : IsGpr b) :
    ∃ t, Star (machLTS ops) m [] t ∧ t.regs d.val = m.regs r.val ∧
      t.pc = m.pc + 2 := by
  let spilled := (m.store64 r.val b.val off).adv
  let reloaded := (spilled.load64 d.val b.val off).adv
  have hs : MachStep ops m spilled := hr.elim
    (fun hg => .store hstore hg hb) (fun hf => .storeF hstore hf hb)
  have hl : MachStep ops spilled reloaded := hd.elim
    (fun hg => .load hload hg hb) (fun hf => .loadF hload hf hb)
  refine ⟨reloaded, .step (e := none) ⟨rfl, hs⟩ (Star.single (e := none) ⟨rfl, hl⟩), ?_, rfl⟩
  simp only [reloaded, spilled, MState.load64, MState.store64, MState.adv,
    MState.set, Function.update_self]
  exact Memory.read64_write64_same _ _ _

end BeamcProofs.Sim.EndToEnd
