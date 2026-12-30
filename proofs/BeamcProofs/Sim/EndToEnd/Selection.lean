/- Allocated values and local control at physical instruction boundaries. -/
import BeamcProofs.Sim.SsaToMach.Machine
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.EndToEnd.Observe

namespace BeamcProofs.Sim.EndToEnd

open Spec
open Spec.Mach (Loc Obs LTS Star ForwardSim)

/-- Values represented in the integer fragment: signed integers and two branch atoms. -/
def integerBits : Val → Option (BitVec 64)
  | .int n =>
    if -(2^63 : Int) ≤ n ∧ n < (2^63 : Int) then some (BitVec.ofInt 64 n) else none
  | .atom a => if a = atomTrue then some 1 else if a = atomFalse then some 0 else none
  | _ => none

/-- A floating lane stores the binary64 payload verbatim. -/
def floatingBits : Val → Option (BitVec 64)
  | .floatBits bits => some bits.toBitVec
  | _ => none

/-- The pinned register carries the budget plus one: the SSA check yields
below cost, whereas native subtraction branches at zero too. Floating
register numbers use the encoder's offset of 32. -/
structure Selection (legal : Nat → Prop) where
  index : SsaToMach.Point → Nat
  live : SsaToMach.Point → Nat → Prop
  redsReg : Nat
  redsLegal : legal redsReg
  liveLegal : ∀ pt r, live pt r → legal r ∧ r ≠ redsReg
  exit : Nat
  quietRange : Nat → Nat → Prop
  liveFp : SsaToMach.Point → Nat → Prop := fun _ _ => False
  fpLegal : ∀ pt r, liveFp pt r → 32 ≤ r ∧ r < 64 ∧ r ≠ redsReg := by
    intro _ _ h
    exact False.elim h
  liveSlot : SsaToMach.Point → Nat → Prop := fun _ _ => False
  slotAddress : MState → Nat → BitVec 64 := fun _ k => BitVec.ofNat 64 k
  slotBits : Val → Option (BitVec 64) := fun v => (integerBits v).orElse (fun _ => floatingBits v)
  entryMemory : SsaToMach.State → Memory := fun _ _ => 0

def initialMachine {legal} (sel : Selection legal) (s : SsaToMach.State) : MState :=
  { pc := sel.index s.point
    regs := fun r =>
      if r = sel.redsReg then BitVec.ofNat 64 (s.redsLeft + 1)
      else if r < 32 then ((s.bank (.gpr r)).bind integerBits).getD 0
      else ((s.bank (.fpr (r - 32))).bind floatingBits).getD 0
    flags := none
    mem := sel.entryMemory s }

def Representable {legal} (sel : Selection legal) (s : SsaToMach.State) : Prop :=
  s.redsLeft + 1 < 2^63 ∧
    (∀ r, sel.live s.point r → r < 32 ∧ ∀ v,
      s.bank (.gpr r) = some v → ∃ bits, integerBits v = some bits) ∧
    (∀ r, sel.liveFp s.point r → ∀ v,
      s.bank (.fpr (r - 32)) = some v → ∃ bits, floatingBits v = some bits) ∧
    (∀ k, sel.liveSlot s.point k → ∀ v, s.bank (.slot k) = some v →
      sel.slotBits v = some ((sel.entryMemory s).read64 (sel.slotAddress (initialMachine sel s) k)))

structure Aligned {legal} (sel : Selection legal) (s : SsaToMach.State) (m : MState) : Prop where
  pc : m.pc = sel.index s.point
  bounded : s.redsLeft + 1 < 2^63
  reds : m.regs sel.redsReg = BitVec.ofNat 64 (s.redsLeft + 1)
  bank : ∀ r, sel.live s.point r → ∀ v, s.bank (.gpr r) = some v →
    integerBits v = some (m.regs r)
  fp : ∀ r, sel.liveFp s.point r → ∀ v, s.bank (.fpr (r - 32)) = some v →
    floatingBits v = some (m.regs r)
  spill : ∀ k, sel.liveSlot s.point k → ∀ v, s.bank (.slot k) = some v →
    sel.slotBits v = some (m.mem.read64 (sel.slotAddress m k))

theorem initialMachine_aligned {legal} {sel : Selection legal} {s} (h : Representable sel s) :
    Aligned sel s (initialMachine sel s) := by
  refine ⟨rfl, h.1, ?_, ?_, ?_, h.2.2.2⟩
  · exact ite_eq_left rfl
  · intro r hr v hv
    obtain ⟨hg, hword⟩ := h.2.1 r hr
    obtain ⟨bits, hbits⟩ := hword v hv
    simp only [initialMachine, ite_eq_right (sel.liveLegal _ _ hr).2,
      ite_eq_left hg, hv, Option.bind_some, hbits, Option.getD_some]
  · intro r hr v hv
    obtain ⟨hlo, _, hred⟩ := sel.fpLegal _ _ hr
    obtain ⟨bits, hbits⟩ := h.2.2.1 r hr v hv
    have hg : ¬ r < 32 := by omega
    simp only [initialMachine, ite_eq_right hred, ite_eq_right hg, hv,
      Option.bind_some, hbits, Option.getD_some]

/-- A local certificate relates each reachable allocated step to concrete
physical ops. Its invariant can include reference-only entry and return administration. -/
structure Selected {legal} (p : SsaToMach.Program) (ops : List beamc_core.mach.MachOp)
    (sel : Selection legal) (inv : SsaToMach.State → Prop) : Prop where
  next : ∀ s m, inv s → Aligned sel s m → ∀ ev s',
    (SsaToMach.machLTS p).step s ev s' →
    ∃ m', Star (machLTS ops) m [] m' ∧ (ev = none → sel.quietRange m.pc m'.pc) ∧ inv s' ∧ Aligned sel s' m'
  finish : ∀ s m o, inv s → Aligned sel s m → (SsaToMach.machLTS p).final s o →
    ∃ m', Star (machLTS ops) m [] m' ∧ m'.pc = sel.exit ∧ sel.quietRange m.pc m'.pc ∧ o = .val (.int (m'.regs 0).toInt)

/-- Raw encoder execution reproduces the reference run with every event
erased. The observer and its extra premises are unnecessary for this theorem. -/
theorem selected_raw_trace {legal} {p : SsaToMach.Program} {ops}
    {sel : Selection legal} {inv} {I matchIsa}
    (chosen : Selected p ops sel inv) (emit : ForwardSim (machLTS ops) I matchIsa)
    {s t tr} (hs : Star (SsaToMach.machLTS p) s tr t) :
    ∀ m i, inv s → Aligned sel s m → matchIsa m i →
      ∃ it mt, Star I i [] it ∧ inv t ∧ Aligned sel t mt ∧ matchIsa mt it := by
  induction hs with
  | refl =>
    intro m i hstart hm hi
    exact ⟨i, m, .refl _, hstart, hm, hi⟩
  | step hstep _ ih =>
    intro m i hstart hm hi
    obtain ⟨m', hmr, _, hinv, hma⟩ := chosen.next _ m hstart hm _ _ hstep
    obtain ⟨i', hir, him⟩ := emit.trace_preserved hmr i hi
    obtain ⟨it, mt, hrun, hfinal⟩ := ih m' i' hinv hma him
    exact ⟨it, mt, hir.trans hrun, hfinal⟩

/-- Quiet groups reuse the raw encoder run under the byte-boundary condition.
Yield groups also certify the slow edge and its refill and resume steps. -/
structure Observations {legal} {p : SsaToMach.Program} {ops}
    {sel : Selection legal} {inv} (chosen : Selected p ops sel inv) (I : LTS) (k : Convention I)
    (matchIsa : MState → I.St → Prop) : Prop where
  quiet : ∀ m m' i i', matchIsa m i → matchIsa m' i' →
    sel.quietRange m.pc m'.pc → Star (machLTS ops) m [] m' → Star I i [] i' → BytePath I k i [] i'
  yields : ∀ s m i s', inv s → Aligned sel s m → matchIsa m i →
    (SsaToMach.machLTS p).step s (some .yield) s' →
    ∃ m' i', BytePath I k i [.yield] i' ∧ matchIsa m' i' ∧ inv s' ∧ Aligned sel s' m'
  returns : ∀ m i, m.pc = sel.exit → matchIsa m i → k.result i = some (.val (.int (m.regs 0).toInt))

theorem selected_observed_sim {legal} {p : SsaToMach.Program} {ops}
    {sel : Selection legal} {inv} {I k matchIsa}
    (chosen : Selected p ops sel inv) (emit : ForwardSim (machLTS ops) I matchIsa)
    (obs : Observations chosen I k matchIsa) :
    ForwardSim (SsaToMach.machLTS p) (observed I k)
      (fun s i => inv s ∧ ∃ m, Aligned sel s m ∧ matchIsa m i) := by
  constructor
  · rintro s i ⟨hinv, m, hs, hi⟩ e s' hstep
    cases e with
    | none =>
      obtain ⟨m', hm, hquiet, hinv', ha⟩ := chosen.next s m hinv hs none s' hstep
      obtain ⟨i', hr, hi'⟩ := emit.trace_preserved hm i hi
      exact ⟨i', (obs.quiet m m' i i' hi hi' (hquiet rfl) hm hr).observed, hinv', m', ha, hi'⟩
    | some ev =>
      cases ev with
      | ext id =>
        obtain ⟨l, e, _, he⟩ := hstep
        cases e <;> simp_all [SsaToMach.toObs]
      | yield =>
        obtain ⟨m', i', hr, hi', hinv', hm'⟩ := obs.yields s m i s' hinv hs hi hstep
        exact ⟨i', hr.observed, hinv', m', hm', hi'⟩
  · rintro s i o ⟨hinv, m, hs, hi⟩ hf
    obtain ⟨m', hm, he, hquiet, rfl⟩ := chosen.finish s m o hinv hs hf
    obtain ⟨i', hr, hi'⟩ := emit.trace_preserved hm i hi
    exact ⟨i', (obs.quiet m m' i i' hi hi' hquiet hm hr).observed, obs.returns m' i' he hi'⟩

end BeamcProofs.Sim.EndToEnd
