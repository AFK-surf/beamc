import BeamcProofs.Sim.SsaToMach.LowerRtBackedge
import BeamcProofs.Sim.SsaToMach.CheckedBlockBytes

set_option maxHeartbeats 350000

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std
open BeamcProofs.Spec
open EndToEnd (PhaseProjection reachableQuietMachine)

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
    costs (native.pc s) = none → rank (native.pc t) < rank (native.pc s)

def QuietLayout.project {S : Type} {native : RedsBackend S} {costs origin width}
    (layout : QuietLayout native costs origin width) (source : Mach.RedsMachine) :
    PhaseProjection source (reachableQuietMachine (native.machine costs) layout.inside) where
  width := width
  positive := (Nat.zero_le _).trans_lt (layout.bounded origin)
  point _ := 0
  phase := layout.rank
  bounded := layout.bounded
  edges := by
    rintro _ _ ⟨s, t, rfl, rfl, within, stepped⟩ uncharged
    have free : costs (native.pc s) = none := by
      change ¬ (costs (native.pc s)).isSome = true at uncharged
      cases given : costs (native.pc s) with
      | none => rfl
      | some _ => simp [given] at uncharged
    exact Or.inl ⟨rfl, layout.decreases within stepped free⟩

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
