import BeamcProofs.Sim.SsaToMach.LowerRtBackedge
import BeamcProofs.Sim.SsaToMach.CheckedBlockBytes

set_option maxHeartbeats 350000

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std
open BeamcProofs.Spec

def Site.byteCosts (site : Site p runtime entry) (address : Nat → Nat) (pc : Nat) : Option Nat :=
  if pc = address 0 then some site.nativeCost else none

structure QuietLayout {S : Type} (native : RedsBackend S) (costs : Nat → Option Nat)
    (origin width : Nat) where
  inside : Nat → Prop
  entry : inside origin
  rank : Nat → Nat
  bounded : ∀ pc, rank pc < width
  closed : ∀ {s t}, inside (native.pc s) → RedsStep native costs s none t → inside (native.pc t)
  decreases : ∀ {s t}, inside (native.pc s) → RedsStep native costs s none t →
    rank (native.pc t) + (if (costs (native.pc s)).isSome then 2 else 1) ≤ rank (native.pc s)

/-- The rank counts ISA instructions. An ordinary step costs one and a grouped
debit costs two. The remaining rank can also bound a suffix from any boundary. -/
theorem QuietLayout.instruction_bound {L : Mach.LTS} {native : RedsBackend L.St} {costs origin width}
    (layout : QuietLayout native costs origin width)
    (ordinary : ∀ {s t}, native.ordinary s t → L.step s none t)
    (debit : ∀ {s t cost}, native.check s cost false t →
      ∃ mid, L.step s none mid ∧ L.step mid none t)
    {n s t} (run : Mach.QuietRun (native.machine costs) n s t)
    (inside : layout.inside (native.pc s)) :
    ∃ insns, n ≤ insns ∧ insns + layout.rank (native.pc t) ≤ layout.rank (native.pc s) ∧
      InstructionRun L insns s t := by
  induction run with
  | zero s => exact ⟨0, Nat.le_refl _, by simp, .zero s⟩
  | @succ n s mid t step _ ih =>
    have decrease := layout.decreases inside step
    obtain ⟨count, lower, upper, tail⟩ := ih (layout.closed inside step)
    change RedsStep native costs s none mid at step
    generalize eq : (none : Option Mach.Obs) = event at step
    cases step with
    | ordinary free moved =>
      simp only [free, Option.isSome_none, Bool.false_eq_true, ite_false] at decrease
      exact ⟨count + 1, by omega, by omega, .step (ordinary moved) tail⟩
    | @check _ cost taken found checked =>
      cases taken
      · simp only [found, Option.isSome_some, ite_true] at decrease
        obtain ⟨branch, first, second⟩ := debit checked
        exact ⟨count + 1 + 1, by omega, by omega, .step first (.step second tail)⟩
      · cases eq

/-- Tight bounds from the hot comparison and from the entire region, which
also includes the restored cold path and the grouped debit at entry. -/
def SiteQuietBounds (L : Mach.LTS) (native : RedsBackend L.St) (costs : Nat → Option Nat)
    (inside : Nat → Prop) (compare hot total : Nat) : Prop :=
  ∀ {n s t}, inside (native.pc s) → Mach.QuietRun (native.machine costs) n s t →
    ∃ insns, n ≤ insns ∧ insns ≤ total ∧
      (native.pc s = compare → insns ≤ hot) ∧ InstructionRun L insns s t

theorem QuietLayout.site_bounds {L : Mach.LTS} {native : RedsBackend L.St} {costs origin width hot compare}
    (layout : QuietLayout native costs origin width) (rankAtCompare : layout.rank compare = hot)
    (ordinary : ∀ {s t}, native.ordinary s t → L.step s none t)
    (debit : ∀ {s t cost}, native.check s cost false t →
      ∃ mid, L.step s none mid ∧ L.step mid none t) :
    SiteQuietBounds L native costs layout.inside compare hot (width - 1) := by
  intro n s t inside run
  obtain ⟨insns, lower, upper, executed⟩ := layout.instruction_bound ordinary debit run inside
  refine ⟨insns, lower, by have := layout.bounded (native.pc s); omega, ?_, executed⟩
  intro atCompare
  rw [atCompare, rankAtCompare] at upper
  omega

/-- Treat a finite native site as phases at one checked source point.
Every quiet step stays within the site and spends at least one phase. -/
def QuietLayout.atSourcePoint {S : Type} {native : RedsBackend S}
    {costs origin width} (layout : QuietLayout native costs origin width)
    (source : Mach.RedsMachine) (point : Nat) :
    EndToEnd.PhaseProjection source (EndToEnd.reachableQuietMachine (native.machine costs) layout.inside) where
  width := width
  positive := Nat.zero_lt_of_lt (layout.bounded origin)
  point := fun _ => point
  phase := layout.rank
  bounded := layout.bounded
  edges := by
    rintro _ _ ⟨s, t, rfl, rfl, inside, step⟩ _
    have decreases := layout.decreases inside step
    refine Or.inl ⟨rfl, ?_⟩
    change layout.rank (native.pc t) < layout.rank (native.pc s)
    split at decreases <;> omega

theorem x86_linear_pc {n : Nat} {s t : X86St} {inst : X86.Inst}
    (decode : inst.op ≠ [0xE8] ∧ inst.op ≠ [0xE9] ∧ inst.op ≠ [0xC3] ∧
      ∀ cc, inst.op ≠ [0x0F, 0x80#8 ||| cc])
    (exec : ExecX86 n s inst t) : t.pc = s.pc + n := by
  cases exec <;> simp_all [X86St.adv, X86St.write, X86St.writeXmm, X86St.writeLow8, X86St.alu,
    X86St.shift]
  · split <;> rfl
  · exact (decode _ rfl).elim

theorem x86_mov_ordinary_pc {n : Nat} {s t : X86St} {inst : X86.Inst} {d : BitVec 4} {v : BitVec 64}
    (move : X86.movImm inst = some (d, v)) (exec : ExecX86 n s inst t) : t.pc = s.pc + n := by
  apply x86_linear_pc _ exec
  unfold X86.movImm at move
  split at move
  · rename_i same
    simp [same.1]
  · split at move
    · rename_i same
      simp [same.1]
    · cases move

theorem x86_jcc_targets {n : Nat} {s t : X86St} {a b c d cc : BitVec 8} {target : Nat}
    (exec : ExecX86 n s ⟨0, false, [0x0F, 0x80#8 ||| cc], 0, none, [a, b, c, d]⟩ t)
    (destination : x86Target s.pc n (X86.le32val a b c d) = some target) :
    t.pc = s.pc + n ∨ t.pc = target := by
  generalize same : (⟨0, false, [0x0F, 0x80#8 ||| cc], 0, none, [a, b, c, d]⟩ : X86.Inst) = inst at exec
  cases exec <;> simp_all [X86St.adv, x86RegAlu]
  · subst inst
    simp [X86.movImm] at *

theorem no_x86_end_step {code : List U8} {s t : X86St} (endPC : s.pc = code.length) :
    ¬ (x86LTS code).step s none t := by
  rintro ⟨_, bytes, _, ⟨pre, post, image, origin⟩, decoded, _⟩
  have sizes := congrArg List.length image
  simp only [List.length_append, origin, endPC] at sizes
  have empty : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst bytes
  cases decoded

theorem no_a64_end_step {code : List U8} {s t : A64St} (endPC : s.pc = code.length) :
    ¬ (a64LTS code).step s none t := by
  rintro ⟨_, word, _, fetched, _, _⟩
  rw [endPC] at fetched
  simp [fetch32] at fetched

end BeamcProofs.Sim.SsaToMach.CheckedBlock
