import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachToIsa.X86RunWithin
import BeamcProofs.Sim.MachToIsa.X86CallEmit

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

/-- **The x-entry stub's run**: its `Load`s (`mov r, [r15 + off]`, each an `X86_ARGS` register from
`ctx.x_regs`) run within the stub, then its `jmp rel32` reaches `target` (op 0); the state relates
the loads' composed effect. -/
theorem xentry_run {code : List Std.U8} (stub : List (List Std.U8 × Std.U8 × Std.I32))
    (de : BitVec 32) (target : Nat) (s : X86St) (m : MState)
    (hs : ∀ e ∈ stub, e.2.1.val < 16 ∧ 0 < e.1.length ∧ decodeX86 (e.1.map (·.bv)) = some
      ⟨0, true, [0x8B], e.2.1.bv.setWidth 4, some (.mem ((15#u8).bv.setWidth 4) e.2.2.bv), []⟩)
    (bytes : X86BytesAt code s.pc (stub.flatMap (·.1) ++ jmp32Bytes de))
    (tgt : x86Target (s.pc + (stub.flatMap (·.1)).length) 5 de = some target)
    (rel : RegsRelX86 m s) :
    ∃ y, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (stub.flatMap (·.1)).length + 5) s y ∧
      y.pc = target ∧
      RegsRelX86 (stub.foldl (fun m e => effOp (.Load e.2.1 15#u8 e.2.2) m) m) y := by
  let blocks := stub.map (fun e => (e.1, effOp (.Load e.2.1 15#u8 e.2.2)))
  have hfm : blocks.flatMap (·.1) = stub.flatMap (·.1) := by
    simp [blocks, List.flatMap_map]
  have hfold : blocks.foldl (fun m b => b.2 m) m =
      stub.foldl (fun m e => effOp (.Load e.2.1 15#u8 e.2.2) m) m := by
    simp [blocks, List.foldl_map]
  have hb : ∀ b ∈ blocks, BlockInX86 b.1 b.2 := by
    intro b hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hd, hne, dec⟩ := hs e he
    exact x86_load_blockIn hd (by decide) hne dec
  obtain ⟨s1, run1, pc1, rel1⟩ := blocks_run blocks s m hb (by rw [hfm]; exact X86BytesAt.left bytes)
    rel
  rw [hfm] at run1 pc1
  rw [hfold] at rel1
  have hj : X86BytesAt code s1.pc (jmp32Bytes de) := by rw [pc1]; exact X86BytesAt.right bytes
  let y : X86St := { s1 with pc := target }
  have ex : ExecX86 (jmp32Bytes de).length s1
      ⟨0, false, [0xE9], 0, none, (le32 de).map (·.bv)⟩ y := by
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert (show x86Target s1.pc 5 de = some target by rw [pc1]; exact tgt) using 2
    exact le32val_le32 de
  have notNan : ¬ X86NanSelf s1 ⟨0, false, [0xE9], 0, none, (le32 de).map (·.bv)⟩ := by
    rintro ⟨d', r', heq, -⟩
    simp at heq
  have run2 := x86_within_one hj (decode_jmp32 de) ex notNan (by rw [jmp32Bytes_length]; omega)
  rw [jmp32Bytes_length, pc1] at run2
  exact ⟨y, RunWithin.append run1 run2 (by omega) (by omega), rfl, rel1⟩

end BeamcProofs.Top
