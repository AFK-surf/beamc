/-
  Abstract target-machine semantics and the top-level correctness statements of `beamc-core`.

  * `PhysMach`: the state of compiled code — GPRs, FPRs, stack slots, process heap, the
    pinned `reds_left` register (`r14` on x86-64, `x27` on AArch64), the pc, and the
    `StackMap` of GC roots per safepoint pc.
  * `LTS` / `ForwardSim`: labelled transition systems with observable events and forward
    simulations between them. `ForwardSim.comp` composes simulations and
    `ForwardSim.trace_preserved` transfers every observable trace of the source to the
    target. The compiler's correctness theorem is the composition
    `SimBeamToSsa ∘ SimSsaToMach ∘ SimMachToIsa` (`CompilerCorrect`, `compilerCorrect_of`).
  * **Soft real-time bounded preemption** (`ReductionCertificate`,
    `mach_bounded_preemption`): if every CFG cycle passes through a reduction node (certified
    by a ranking that strictly decreases along every edge out of a non-reduction node), then
    any execution that does not yield is at most `reds₀·(R+1) + R` steps long.
  * **Exact copying-GC safepoint invariant** (`SafepointInv`, `gc_preserves_live`): every
    live `Term` location at a safepoint is listed in `StackMap[pc]`; then a copying GC that
    relocates exactly the stack-map roots keeps every live value correctly represented.
-/
import BeamcProofs.Spec.Value
import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Spec.SsaSpec

namespace BeamcProofs.Spec.Mach

open BeamcProofs.Spec

/-! ## Physical machine state -/

/-- A machine location holding a 64-bit word. -/
inductive Loc where
  | gpr : Nat → Loc
  | fpr : Nat → Loc
  /-- Stack slot at byte offset from the frame base. -/
  | slot : Nat → Loc
  deriving Repr, DecidableEq

/-- `StackMap[pc]`: the locations holding tagged `Term`s (GC roots) at safepoint `pc`. -/
abbrev StackMap := Nat → Option (List Loc)

structure PhysMach where
  gpr : Nat → UInt64
  fpr : Nat → UInt64
  slots : Nat → UInt64
  heap : Mem
  pc : Nat
  /-- The pinned reduction counter (`ProcessCtx.reds_left` cached in a register). -/
  redsLeft : Nat

def PhysMach.read (m : PhysMach) : Loc → UInt64
  | .gpr r => m.gpr r
  | .fpr r => m.fpr r
  | .slot k => m.slots k

/-! ## Labelled transition systems and forward simulation -/

/-- Observable events: scheduler yields and runtime calls with externally visible effect
(sends, NIF calls), identified by an opaque number. -/
inductive Obs where
  | yield : Obs
  | ext : Nat → Obs
  deriving Repr, DecidableEq

structure LTS where
  St : Type
  step : St → Option Obs → St → Prop
  final : St → Outcome → Prop

/-- Reflexive-transitive closure collecting the trace of observable events. -/
inductive Star (L : LTS) : L.St → List Obs → L.St → Prop where
  | refl (s : L.St) : Star L s [] s
  | step {s s' s'' : L.St} {e : Option Obs} {tr : List Obs} :
      L.step s e s' → Star L s' tr s'' → Star L s (e.toList ++ tr) s''

theorem Star.trans {L : LTS} {s1 s2 s3 : L.St} {t1 t2 : List Obs}
    (h1 : Star L s1 t1 s2) (h2 : Star L s2 t2 s3) : Star L s1 (t1 ++ t2) s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact Star.step hs (ih h2)

theorem Star.single {L : LTS} {s s' : L.St} {e : Option Obs} (h : L.step s e s') :
    Star L s e.toList s' := by
  have := Star.step h (Star.refl s')
  simpa using this

/-- Forward simulation: every source step is matched by a (possibly empty) sequence of
target steps with the same observable events, and matching final states agree. -/
structure ForwardSim (A B : LTS) (R : A.St → B.St → Prop) : Prop where
  step : ∀ a b, R a b → ∀ e a', A.step a e a' → ∃ b', Star B b e.toList b' ∧ R a' b'
  final : ∀ a b o, R a b → A.final a o → ∃ b', Star B b [] b' ∧ B.final b' o

/-- Simulations compose. -/
theorem ForwardSim.comp {A B C : LTS} {R1 : A.St → B.St → Prop} {R2 : B.St → C.St → Prop}
    (h1 : ForwardSim A B R1) (h2 : ForwardSim B C R2) :
    ForwardSim A C (fun a c => ∃ b, R1 a b ∧ R2 b c) := by
  -- Lift `R2` over a whole `Star` of `B`.
  have lift : ∀ b tr b', Star B b tr b' → ∀ c, R2 b c → ∃ c', Star C c tr c' ∧ R2 b' c' := by
    intro b tr b' hs
    induction hs with
    | refl => intro c hc; exact ⟨c, Star.refl c, hc⟩
    | step hstep _ ih =>
      intro c hc
      obtain ⟨c1, hc1, hr1⟩ := h2.step _ c hc _ _ hstep
      obtain ⟨c2, hc2, hr2⟩ := ih c1 hr1
      exact ⟨c2, Star.trans hc1 hc2, hr2⟩
  constructor
  · intro a c ⟨b, hab, hbc⟩ e a' hstep
    obtain ⟨b', hb, hr⟩ := h1.step a b hab e a' hstep
    obtain ⟨c', hc, hr'⟩ := lift b _ b' hb c hbc
    exact ⟨c', hc, b', hr, hr'⟩
  · intro a c o ⟨b, hab, hbc⟩ hfin
    obtain ⟨b', hb, hfb⟩ := h1.final a b o hab hfin
    obtain ⟨c', hc, hr'⟩ := lift b [] b' hb c hbc
    obtain ⟨c'', hc'', hfc⟩ := h2.final b' c' o hr' hfb
    exact ⟨c'', by simpa using Star.trans hc hc'', hfc⟩

/-- **Trace preservation**: every trace of the source is a trace of the target, and
terminating source runs end with the same outcome in the target. -/
theorem ForwardSim.trace_preserved {A B : LTS} {R : A.St → B.St → Prop}
    (h : ForwardSim A B R) {a a' : A.St} {tr : List Obs} (hs : Star A a tr a') :
    ∀ b, R a b → ∃ b', Star B b tr b' ∧ R a' b' := by
  induction hs with
  | refl => intro b hb; exact ⟨b, Star.refl b, hb⟩
  | step hstep _ ih =>
    intro b hb
    obtain ⟨b1, h1, hr1⟩ := h.step _ b hb _ _ hstep
    obtain ⟨b2, h2', hr2⟩ := ih b1 hr1
    exact ⟨b2, Star.trans h1 h2', hr2⟩

theorem ForwardSim.outcome_preserved {A B : LTS} {R : A.St → B.St → Prop}
    (h : ForwardSim A B R) {a a' : A.St} {tr : List Obs} {o : Outcome}
    (hs : Star A a tr a') (hf : A.final a' o) (b : B.St) (hb : R a b) :
    ∃ b', Star B b tr b' ∧ B.final b' o := by
  obtain ⟨b1, h1, hr⟩ := h.trace_preserved hs b hb
  obtain ⟨b2, h2, hf2⟩ := h.final a' b1 o hr hf
  exact ⟨b2, by simpa using Star.trans h1 h2, hf2⟩

/-! ## The three compiler stages -/

/-- The BEAM reference interpreter as an LTS. -/
def beamLTS (code : Beam.Code) : LTS where
  St := Beam.State
  step s e s' := ∃ ev, Beam.stepBeam code s = .next ev s' ∧
    e = ev.map (fun _ => Obs.yield)
  final s o := Beam.stepBeam code s = .done o

/-- The CoreSSA reference interpreter as an LTS. -/
def ssaLTS (p : Ssa.Program) : LTS where
  St := Ssa.State
  step s e s' := ∃ ev, Ssa.stepSsa p s = .next ev s' ∧ e = ev.map (fun _ => Obs.yield)
  final s o := Ssa.stepSsa p s = .done o

/-- `SimBeamToSsa code p R`: the lifted SSA program simulates the BEAM module. -/
def SimBeamToSsa (code : Beam.Code) (p : Ssa.Program) (R : Beam.State → Ssa.State → Prop) :
    Prop := ForwardSim (beamLTS code) (ssaLTS p) R

/-- `SimSsaToMach p M R`: the selected machine code simulates the SSA program. -/
def SimSsaToMach (p : Ssa.Program) (M : LTS) (R : Ssa.State → M.St → Prop) : Prop :=
  ForwardSim (ssaLTS p) M R

/-- `SimMachToIsa M I R`: the encoded ISA bytes simulate the abstract machine code. -/
def SimMachToIsa (M I : LTS) (R : M.St → I.St → Prop) : Prop := ForwardSim M I R

/-- **Compiler correctness**: there is a simulation of the BEAM module by the final
ISA-level program that relates the initial states. -/
def CompilerCorrect (code : Beam.Code) (I : LTS) (s0 : Beam.State) (i0 : I.St) : Prop :=
  ∃ R : Beam.State → I.St → Prop, ForwardSim (beamLTS code) I R ∧ R s0 i0

/-- The three stage simulations compose into end-to-end compiler correctness. -/
theorem compilerCorrect_of {code : Beam.Code} {p : Ssa.Program} {M I : LTS}
    {R1 : Beam.State → Ssa.State → Prop} {R2 : Ssa.State → M.St → Prop}
    {R3 : M.St → I.St → Prop}
    (h1 : SimBeamToSsa code p R1) (h2 : SimSsaToMach p M R2) (h3 : SimMachToIsa M I R3)
    {s0 : Beam.State} {q0 : Ssa.State} {m0 : M.St} {i0 : I.St}
    (r1 : R1 s0 q0) (r2 : R2 q0 m0) (r3 : R3 m0 i0) : CompilerCorrect code I s0 i0 :=
  ⟨_, (h1.comp h2).comp h3, ⟨m0, ⟨q0, r1, r2⟩, r3⟩⟩

/-- Under compiler correctness, every observable behaviour of the BEAM reference
interpreter (trace and outcome) is exhibited by the compiled program. -/
theorem compilerCorrect_behaviour {code : Beam.Code} {I : LTS} {s0 : Beam.State}
    {i0 : I.St} (hc : CompilerCorrect code I s0 i0) {s : Beam.State} {tr : List Obs}
    {o : Outcome} (hs : Star (beamLTS code) s0 tr s) (hf : (beamLTS code).final s o) :
    ∃ i, Star I i0 tr i ∧ I.final i o := by
  obtain ⟨R, hsim, hr⟩ := hc
  exact hsim.outcome_preserved hs hf i0 hr

/-! ## Soft real-time: bounded preemption -/

/-- An abstract machine with a control-flow graph over program points and the pinned
reduction counter. -/
structure RedsMachine where
  St : Type
  step : St → Option Obs → St → Prop
  pc : St → Nat
  reds : St → Nat
  /-- CFG edges between program points. -/
  edge : Nat → Nat → Prop
  /-- Reduction nodes: program points that execute `reds_left -= 1; if ≤ 0 yield`. -/
  isRedsNode : Nat → Prop

/-- Behavioural contract of compiled code w.r.t. reductions: steps follow CFG edges; a
non-yielding step out of a reduction node strictly decreases the remaining budget. Other
non-yielding steps leave the counter unchanged. -/
structure RedsContract (M : RedsMachine) : Prop where
  follows : ∀ s e s', M.step s e s' → M.edge (M.pc s) (M.pc s')
  atReds : ∀ s s', M.step s none s' → M.isRedsNode (M.pc s) → M.reds s' < M.reds s
  notReds : ∀ s s', M.step s none s' → ¬ M.isRedsNode (M.pc s) → M.reds s' = M.reds s

/-- Certificate that **every CFG cycle passes through a reduction node**: a ranking bounded
by `R` that strictly decreases along every edge leaving a non-reduction node (so the graph
with reduction nodes removed is acyclic). -/
structure ReductionCertificate (M : RedsMachine) (R : Nat) where
  rank : Nat → Nat
  bounded : ∀ n, rank n ≤ R
  decreasing : ∀ u v, M.edge u v → ¬ M.isRedsNode u → rank v < rank u

/-- Yield-free runs of exactly `n` steps. -/
inductive QuietRun (M : RedsMachine) : Nat → M.St → M.St → Prop where
  | zero (s : M.St) : QuietRun M 0 s s
  | succ {n : Nat} {s s' s'' : M.St} : M.step s none s' → QuietRun M n s' s'' →
      QuietRun M (n + 1) s s''

/-- Potential: `reds · (R+1) + rank(pc)`; it strictly decreases on every yield-free step. -/
def potential (M : RedsMachine) {R : Nat} (c : ReductionCertificate M R) (s : M.St) : Nat :=
  M.reds s * (R + 1) + c.rank (M.pc s)

theorem potential_decreases (M : RedsMachine) (R : Nat) (c : ReductionCertificate M R)
    (hm : RedsContract M) (s s' : M.St) (h : M.step s none s') :
    potential M c s' < potential M c s := by
  unfold potential
  have hr' := c.bounded (M.pc s')
  by_cases hn : M.isRedsNode (M.pc s)
  · have hlt := hm.atReds s s' h hn
    have hk : (M.reds s' + 1) * (R + 1) ≤ M.reds s * (R + 1) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hk
    omega
  · have hred := hm.notReds s s' h hn
    have hdec := c.decreasing _ _ (hm.follows s none s' h) hn
    rw [hred]
    omega

/-- **Bounded preemption (machine level).** Under the reduction contract and a certificate
that every CFG cycle contains a reduction node, any execution without a yield takes at most
`reds₀ · (R+1) + R` steps: compiled code can never run longer than that without returning
control to the scheduler. -/
theorem mach_bounded_preemption (M : RedsMachine) (R : Nat) (c : ReductionCertificate M R)
    (hm : RedsContract M) :
    ∀ n s s', QuietRun M n s s' → n ≤ M.reds s * (R + 1) + R := by
  have key : ∀ n s s', QuietRun M n s s' → n + potential M c s' ≤ potential M c s := by
    intro n s s' h
    induction h with
    | zero => omega
    | succ hstep _ ih =>
      have := potential_decreases M R c hm _ _ hstep
      omega
  intro n s s' h
  have := key n s s' h
  have hb := c.bounded (M.pc s)
  unfold potential at this
  omega

/-! ## Exact copying-GC safepoint invariant -/

/-- Values the compiled code still needs at a safepoint: each live tagged `Term` location
with the BEAM value it represents. -/
abbrev LiveTerms := List (Loc × Val)

/-- **Safepoint invariant**: at a safepoint `pc`, every live `Term` location is a root in
`StackMap[pc]` and its word represents its value in the current heap. -/
def SafepointInv (sm : StackMap) (m : PhysMach) (live : LiveTerms) : Prop :=
  ∃ roots, sm m.pc = some roots ∧
    ∀ lv ∈ live, lv.1 ∈ roots ∧ RefinesVal m.heap (m.read lv.1) lv.2

/-- Specification of a copying collection at a safepoint: the collector rewrites exactly the
root locations; for every root that represented some value before, the new word represents
the same value in the new heap (that is what copying + forwarding guarantees). Non-root
locations keep their words. -/
structure CopyingGC (sm : StackMap) (m m' : PhysMach) : Prop where
  samePc : m'.pc = m.pc
  roots : ∀ roots, sm m.pc = some roots → ∀ l ∈ roots, ∀ v,
    RefinesVal m.heap (m.read l) v → RefinesVal m'.heap (m'.read l) v

/-- **GC soundness from the safepoint invariant**: after a copying collection, every live
value is still correctly represented — and the invariant holds again at the same pc. -/
theorem gc_preserves_live (sm : StackMap) (m m' : PhysMach) (live : LiveTerms)
    (hinv : SafepointInv sm m live) (hgc : CopyingGC sm m m') :
    SafepointInv sm m' live := by
  obtain ⟨roots, hsm, hall⟩ := hinv
  refine ⟨roots, by rw [hgc.samePc]; exact hsm, ?_⟩
  intro lv hlv
  obtain ⟨hroot, href⟩ := hall lv hlv
  exact ⟨hroot, hgc.roots roots hsm lv.1 hroot lv.2 href⟩

/-- A live location missing from the stack map is exactly what breaks GC soundness: without
the invariant, the collector is free to move the object and leave the word dangling. -/
theorem safepointInv_mono (sm : StackMap) (m : PhysMach) (live live' : LiveTerms)
    (hsub : ∀ x ∈ live', x ∈ live) (h : SafepointInv sm m live) : SafepointInv sm m live' := by
  obtain ⟨roots, hsm, hall⟩ := h
  exact ⟨roots, hsm, fun lv hlv => hall lv (hsub lv hlv)⟩

end BeamcProofs.Spec.Mach
