import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachToIsa.X86RunWithin

/-!
# The x-entry stub on x86-64 (MACHEV-XENTRY-ARGS)

`encode_xentry` (`x86_64.rs:1475`) loads the first `nparams f` arguments from `ctx.x_regs` into
`X86_ARGS` and jumps to op 0 (the strict linear check rejects `ParamsBeyondArgRegs`, so
`nparams f ≤ 6`). The stub is a run of blocks laid end to end (`blocks_run`), each a `Load`
(`x86_load_blockIn`), then the `jmp rel32`.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim

theorem X86BytesAt.left {code xs ys : List Std.U8} {p : Nat} (h : X86BytesAt code p (xs ++ ys)) :
    X86BytesAt code p xs := by
  obtain ⟨pre, post, hc, hl⟩ := h
  exact ⟨pre, ys ++ post, by rw [hc]; simp, hl⟩

theorem X86BytesAt.right {code xs ys : List Std.U8} {p : Nat} (h : X86BytesAt code p (xs ++ ys)) :
    X86BytesAt code (p + xs.length) ys := by
  obtain ⟨pre, post, hc, hl⟩ := h
  exact ⟨pre ++ xs, post, by rw [hc]; simp, by simp; omega⟩

/-- **Blocks laid end to end run within their bytes**: each block's bytes implement its effect
(`BlockInX86`, always enabled), so the whole run stays inside the concatenated bytes, ends right
after them, and relates the composed effect. -/
theorem blocks_run {code : List Std.U8} :
    ∀ (blocks : List (List Std.U8 × (MState → MState))) (s : X86St) (m : MState),
      (∀ b ∈ blocks, BlockInX86 b.1 b.2) →
      X86BytesAt code s.pc (blocks.flatMap (·.1)) → RegsRelX86 m s →
      ∃ s', RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (blocks.flatMap (·.1)).length) s s' ∧
        s'.pc = s.pc + (blocks.flatMap (·.1)).length ∧
        RegsRelX86 (blocks.foldl (fun m b => b.2 m) m) s'
  | [], s, m, _, _, rel => ⟨s, by simpa using RunWithin.refl (L := x86LTS code) (pcOf := X86St.pc) (lo := s.pc) (hi := s.pc) s, by simp, rel⟩
  | b :: rest, s, m, hb, bytes, rel => by
    simp only [List.flatMap_cons] at bytes
    obtain ⟨s1, run1, pc1, rel1⟩ := hb b (List.mem_cons_self ..) code s m (X86BytesAt.left bytes) rel trivial
    have bytes' : X86BytesAt code s1.pc (rest.flatMap (·.1)) := by
      rw [pc1]; exact X86BytesAt.right bytes
    obtain ⟨s2, run2, pc2, rel2⟩ :=
      blocks_run rest s1 (b.2 m) (fun b' h => hb b' (List.mem_cons_of_mem _ h)) bytes' rel1
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.length_append]
      rw [pc1] at run2
      rw [← Nat.add_assoc]
      exact RunWithin.append run1 run2 (by omega) (by omega)
    · simp only [List.flatMap_cons, List.length_append]; rw [pc2, pc1]; omega
    · simpa [List.foldl_cons] using rel2

end BeamcProofs.Top
