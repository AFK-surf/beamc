import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.CsrHomesWalk
import BeamcProofs.CertCheck.EdgeEnd
import BeamcProofs.CertCheck.PathWords

/-!
# At a raise the callee-saved registers' homes hold the entry words (CSR-HOMES-HELD, STEP-RAISED; LV; x86-64)

The machine unwinds to the propagation code of the frame that raised, whose `FrameExit` reads the saved registers back
from their slots. `path` accepts a `Raise` end only where `csr_raise_ok` finds each register's entry leaf at its home.

* `homes_end`: so in the end checks' valuation (`EndVal`) the machine's word at each home is the entry word, where a
  function that saves a register is in its frame (`SavedUp`);
* `raise_up`: which it is at a `CallRt Raise`, the frame entered.

The consumer is `RaiseVals.raise_vals`, whose last conclusion `RaiseHere` reads for `UnwStacked`'s entry words.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.RaiseHomes

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab homesAt_of_tab homeSlot_lt)
open BeamcProofs.CertCheck.CsrHomesOk (homes_ok_held reg_bound_holds)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt homesAt_nosave homeCsr_reg homeCsr_slot)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec slotsSpec_length)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.W
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type}

/-- **The save area at a state** whose entry SP is `sp`: the checker's table `slots` is the function's mask's, the area
fits the frame, and a function that saves a register is entered, SP its frame below `sp`. -/
structure SavedUp (slots : List (U32 × I64)) (P : MachEv.Prog) (s : MachEv.State World) (sp : BitVec 64) : Prop where
  slots : slots.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs (P.savedCsrMask s.func)
  fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func
  up : P.saved Arch.x86 s.func ≠ [] →
    s.entered = true ∧ sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)

/-- **Where `csr_homes_ok` accepted at a path's end the homes hold the entry words.** The check reads its arena `arF`,
the machine's slots are the table's in the src walk's first one, `arS0`: the two valuations agree there. -/
theorem homes_end {X : CutCtx World} {Es : Env} {hv : HeapView} {ma : Nat → Option Memory}
    {npin : Nat → Option (BitVec 64)} {eC : Nat → BitVec 64} {st4 : certcheck_mach.MState}
    {arS0 arF : BeamcCore.Opt.ssa_sym.sym.Arena} {psE : certcheck_mach.path_check.P} {E : WEnv} {ρ : Nat → BitVec 64}
    {pin : EntryPin} {P : MachEv.Prog} {s : MachEv.State World} {slots : List (U32 × I64)}
    (ev : EndVal X Es hv (Reads.ofState s.m) ma npin eC st4 arF psE E ρ)
    (ec : EndCoh (AtEntry pin) (Reads.ofState s.m) arS0 st4 ρ) (tab : HomesTab slots (arS0, st4))
    (ok : certcheck_mach.csr_homes_ok arF st4 true = ok true) (fa : Facts arS0) (up : SavedUp slots P s pin.sp) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P s r = eC r := by
  obtain ⟨Zn, E0, ρ0, φ0, hP, hc, old⟩ := ec
  have hm : HomesAt Arch.x86 P s true Zn arS0 st4 (AtEntry pin) := by
    by_cases hs : P.saved Arch.x86 s.func = []
    · refine homesAt_nosave true hs (List.eq_nil_of_length_eq_zero ?_)
      have h1 := congrArg List.length up.slots
      rw [List.length_map, slotsSpec_length] at h1
      have h2 : (MachEv.savedCsrs Arch.x86.csrs (P.savedCsrMask s.func)).length = 0 := congrArg List.length hs
      exact tab.1.trans (h1.trans h2)
    · exact homesAt_of_tab tab up.slots up.fit fa.1 fa.2.2.1 fa.2.2.2.1 (fun _ => (up.up hs).1) fun E' _ _ _ hE _ => by
        have e : E'.spEntry = pin.sp := hE.2
        rw [e]
        exact (up.up hs).2
  intro r hr
  obtain ⟨q, rfl⟩ : ∃ q : U32, q.val = r := by
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨3#u32, rfl⟩
    · exact ⟨5#u32, rfl⟩
    · exact ⟨12#u32, rfl⟩
  obtain ⟨a, v, k, ha, hv, hreg, hslot, hk, hrk⟩ := homes_ok_held ok q hr
  have e : q.val = k.val := by rw [hrk]; simp
  have leaf : ρ v.val = eC q.val := by
    rw [e]
    exact Option.some.inj ((ev.pv.csr _ k hk).symm.trans (ev.csr k.val))
  by_cases h0 : a = ssa_sym.sym.NONE
  · subst h0
    rw [homeCsr_reg ((hm.reg q hr).mp ha)]
    have hx : s.m.regs q.val = ρ v.val := ev.regs _ _ (reg_bound_holds (hreg rfl) hv)
    exact hx.trans leaf
  · obtain ⟨-, hent, hsl⟩ := hm.slot E0 ρ0 φ0 hc hP q a ha h0
    rw [homeCsr_slot hent hsl, ← old _ (homeSlot_lt tab fa.1 fa.2.2.1 ha h0)]
    have hx : s.m.mem.read64 (ρ a.val) = ρ v.val := ev.bound (hslot h0) hv
    exact hx.trans leaf

/-- **At a `CallRt Raise` in an entered frame** SP is the frame below the entry SP, if the function saves a register: the
walk's offset there is not `0` (`TgtPc`'s `Unent`). -/
theorem raise_up {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {s : MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (hT : TgtPc X W pin ci s y) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) {n : U32} (hop : cl.op = .CallRt .Raise n) (en : s.entered = true)
    (sp : cl.pB.ri.sp.val = Arch.x86.spReg) (x86 : X.arch = Arch.x86)
    (frame : X.prog.frameSize X.func = W.mf.frame_size.val) : X.prog.saved Arch.x86 s.func ≠ [] →
      s.entered = true ∧ pin.sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (X.prog.frameSize s.func) := by
  obtain ⟨hf, _, c, d, -, -, hc1, -, -, hsp, hen, hu⟩ := hT
  rw [hc] at hc1
  cases hc1
  intro hs
  have hd0 : d.val ≠ 0 := by
    intro h0
    rcases hu with h | h | h
    · rcases h h0 with h | h
      · rw [en] at h; cases h
      · rw [x86] at h
        exact hs (by rw [hf]; exact h)
    · rw [hop] at h
      exact h
    · rcases h.1.2.1 with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> cases hop.symm.trans h
  obtain ⟨hd, he⟩ := hen.resolve_left hd0
  refine ⟨he, ?_⟩
  have hdb : d.bv = -(BitVec.ofNat 64 W.mf.frame_size.val) := by
    have e : d.bv = BitVec.ofInt 64 d.val := (BitVec.ofInt_toInt).symm
    rw [e, hd, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [sp] at hsp
  rw [hsp, hf, frame, hdb, BitVec.add_assoc, BitVec.add_comm (-_), BitVec.add_neg_eq_sub, BitVec.sub_self,
    BitVec.add_zero]

end BeamcProofs.CertCheck.RaiseHomes
