import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.FloatFiniteLowered
import BeamcProofs.Top.Boot
import BeamcProofs.Sim.FullRepr

/-!
# Every float of a certified run is finite (`FLOAT-FINITE`)

`run_floatFinite`: every state a certified run reaches, from a start whose arguments and mailbox hold no infinity
or NaN, holds none: no register of a frame, no caught exception, no message. What it rests on besides the
pipeline is one trusted clause, `StartsFloatFinite` (R-RT-FLOAT-FINITE, `TCB-ORACLE`), and that premise on the
start: for the root process the argv, for a spawned process or a user-I/O start what another process hands over.

What follows at such a state:
* the two rows of the source semantics that have no run on a float that is not finite do have one:
  `floatArith_runs`, `oversized_float`;
* the machine's words are finite too: the 64 bits of a value in a float register (`f64_word_finite`), and those
  a boxed float holds (`boxed_word_finite`).
  A certified program has no `FloatBox` row (`lowOf_noFloatBox`), so beamrt boxes no register of it.
-/

namespace BeamcProofs.Top.FloatFiniteReach

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.FloatFinite
open BeamcProofs.Top.General (lowOf)

open private floatArith evalIndependent from BeamcProofs.Spec.FullPrim

variable {World : Type}

/-- The states a run reaches. No step has a side condition: the clause covers every builtin. -/
inductive Reach (runtime : Runtime World) (p : Program) : State World → State World → Prop where
  | refl (s : State World) : Reach runtime p s s
  | step {s t u : State World} {tr : Trace} : FullSsa.step runtime p s = .next tr t →
      Reach runtime p t u → Reach runtime p s u
  | blocked {s t u : State World} {tr : Trace} : FullSsa.step runtime p s = .blocked tr t →
      Reach runtime p t u → Reach runtime p s u

/-- **Every reachable state is `FloatFinite`**, and its world keeps the invariant. -/
theorem reach_floatFinite {runtime : Runtime World} {ok : World → Prop}
    (hw : WorldStoreFloatFinite runtime ok) {p : Program} (hp : Program.FloatFinite p)
    {s u : State World} (h : State.FloatFinite ok s) (hr : Reach runtime p s u) : State.FloatFinite ok u := by
  induction hr with
  | refl => exact h
  | step hstep _ ih => exact ih (by have kept := step_ok hw hp h; rwa [hstep] at kept)
  | blocked hstep _ ih => exact ih (by have kept := step_ok hw hp h; rwa [hstep] at kept)

/-- The boot state on `FloatFinite` arguments, with a `FloatFinite` mailbox, none of it peeked. -/
theorem initial_floatFinite {ok : World → Prop} (point : Point) {process : Process World}
    {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite)
    (hm : ∀ m ∈ process.mailbox.messages, m.value.FloatFinite)
    (unpeeked : process.mailbox.peeked = none) (hok : ok process.world) :
    State.FloatFinite ok (State.initial point process args) := by
  refine ⟨⟨regs_ofList ha, (fun _ _ hc => by cases hc)⟩, (fun _ hc => by cases hc), ⟨hm, ?_⟩, hok⟩
  intro m hp
  simp [State.initial, unpeeked] at hp

/-- **A certified run keeps every float finite**, from a start whose arguments and unpeeked mailbox do. -/
theorem run_floatFinite {mode : Std.U64} [CertMode mode] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code) {runtime : Runtime World}
    {process : Process World} (starts : StartsFloatFinite runtime process.world)
    {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite)
    (hm : ∀ m ∈ process.mailbox.messages, m.value.FloatFinite) (unpeeked : process.mailbox.peeked = none)
    (point : Point) {u : State World} (hr : Reach runtime code (State.initial point process args) u) :
    ∃ ok, State.FloatFinite ok u := by
  obtain ⟨ok, hw, hok⟩ := starts
  exact ⟨ok, reach_floatFinite hw (FloatFiniteLowered.programExt_lowOf_floatFinite compiled built)
    (initial_floatFinite point ha hm unpeeked hok) hr⟩

/-- **From a `BootArgs` start** (the root process's argv): the mailbox is empty, so the start's premise is its
arguments' alone. -/
theorem run_floatFinite_of_bootArgs {mode : Std.U64} [CertMode mode] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code) {runtime : Runtime World}
    {funs : FunSignatures} {args : List FullVal} {process : Process World} (boot : BootArgs funs args process)
    (starts : StartsFloatFinite runtime process.world) (ha : ∀ a ∈ args, a.FloatFinite)
    (point : Point) {u : State World} (hr : Reach runtime code (State.initial point process args) u) :
    ∃ ok, State.FloatFinite ok u :=
  run_floatFinite compiled built starts ha
    (fun m hm => by rw [boot.2.2.2.1] at hm; cases hm) boot.2.2.2.2.1 point hr

/-- **From an `ExportBoot` entry** (a spawned or user-I/O start): `peeked = none` is META-LOAD `entered_fresh`. -/
theorem run_floatFinite_of_exportBoot {mode : Std.U64} [CertMode mode] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code) {runtime : Runtime World}
    {St : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa) {entry : Nat} {args : List FullVal}
    {process : Process World} {s : St} (hent : b.entered entry args process s)
    (starts : StartsFloatFinite runtime process.world) (ha : ∀ a ∈ args, a.FloatFinite)
    (hm : ∀ m ∈ process.mailbox.messages, m.value.FloatFinite)
    (point : Point) {u : State World} (hr : Reach runtime code (State.initial point process args) u) :
    ∃ ok, State.FloatFinite ok u :=
  run_floatFinite compiled built starts ha hm (b.entered_fresh hent).1 point hr

/-! ## What it gives -/

/-- A register a `FloatFinite` state holds a float in is finite. -/
theorem register_finite {ok : World → Prop} {s : State World} (h : State.FloatFinite ok s) {slot : Nat}
    {bits : UInt64} (hv : s.frame.regs slot = some (.f64 bits) ∨ s.frame.regs slot = some (.floatBits bits)) :
    FiniteBits bits := by
  rcases hv with hv | hv
  · have := h.1.1 _ _ hv
    simpa using this
  · have := h.1.1 _ _ hv
    simpa using this

/-- **Float arithmetic has a run** on finite operands: `floatArith` answers a value or raises `badarith`. -/
theorem floatArith_runs (runtime : Runtime World) (caller : Nat) (process : Process World) (op : FloatOp)
    {a b : UInt64} (ha : FiniteBits a) (hb : FiniteBits b) :
    Prim.eval runtime caller process (.floatArith op) [.f64 a, .f64 b] ≠ .malformed := by
  unfold FiniteBits at ha hb
  change floatArith op process a b ≠ .malformed
  unfold floatArith
  dsimp only
  rw [if_pos ⟨ha, hb⟩]
  repeat' split
  all_goals simp

/-- **`trunc/1`, `round/1`, `ceil/1`, `floor/1` have a run** on a finite double (`callSizeBif`). -/
theorem oversized_float (process : Process World) {bits : UInt64} (h : FiniteBits bits) :
    oversized process [.floatBits bits] = false := by
  unfold FiniteBits at h
  simp only [oversized, bitstringSizeArgs, decide_eq_false_iff_not]
  omega

open BeamcProofs.Sim in
/-- **The machine's float registers hold finite doubles**: a word that represents a value of a `FloatFinite` state
at type `F64` is finite. -/
theorem f64_word_finite {h : HeapView} {w : BitVec 64} {v : FullVal} (repr : LaneRepr h .F64 w v)
    (fine : v.FloatFinite) : Sim.F64.finite w := by
  have e : v = .f64 (wordU w) := repr
  subst e
  have := (ff_leaf_f64 _).mp fine
  unfold FiniteBits wordU at this
  rwa [Sim.F64.ofNat_ofNat_toNat] at this

open BeamcProofs.Sim in
/-- **The machine's float terms hold finite doubles**: a word that represents a boxed float of a `FloatFinite` state
points at a float header and a finite double. -/
theorem boxed_word_finite {h : HeapView} {w : BitVec 64} {bits : UInt64} (repr : FullRepr h w (.floatBits bits))
    (fine : FullVal.FloatFinite (.floatBits bits)) :
    ∃ p x, wordU w = UInt64.ofNat (p + 2) ∧ h.stable p = some (makeHeader hdrFloat 1) ∧
      h.stable (p + 8) = some x ∧ Sim.F64.finite (BitVec.ofNat 64 x.toNat) := by
  have fine := (ff_leaf_float _).mp fine
  cases repr with
  | legacy leaf _ =>
    obtain ⟨old, enc, e⟩ := leaf
    cases old <;> simp only [FullVal.ofVal] at e <;> cases e
    generalize wordU w = word at enc ⊢
    cases enc with
    | float _ _ head body => exact ⟨_, _, rfl, head, body, fine⟩
  | entity _ _ e => cases e

end BeamcProofs.Top.FloatFiniteReach
