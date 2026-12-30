import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachToIsa.X86RunWithin
import BeamcProofs.Sim.MachToIsa.X86CallEmit
import BeamcProofs.Sim.MachEvXEntry
import BeamcProofs.Sim.MachEvXShiftOps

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

open BeamcProofs.Sim.MachEv in
/-- The registers after loading `cArgs[i]` from `x_regs[i]` for `i < n`. -/
theorem xentryRegs_succ (xWords : Nat → BitVec 64) (m : MState) {n : Nat} (hn : n < 6) :
    Function.update (xentryState Arch.x86 xWords n m).regs (Arch.x86.cArgs.getD n 0) (xWords n) =
      (xentryState Arch.x86 xWords (n + 1) m).regs := by
  have nd : Arch.x86.cArgs.Nodup := x86_cArgs_nodup
  have hlen : n < Arch.x86.cArgs.length := by simp [Arch.x86]; omega
  have htake : Arch.x86.cArgs.take (n + 1) = Arch.x86.cArgs.take n ++ [Arch.x86.cArgs.getD n 0] := by
    rw [List.take_succ, List.getElem?_eq_getElem hlen]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  have notIn : Arch.x86.cArgs.getD n 0 ∉ Arch.x86.cArgs.take n := by
    have h := nd.sublist (List.take_sublist (n + 1) _)
    rw [htake, List.nodup_append] at h
    intro hm; exact h.2.2 _ hm _ (List.mem_singleton_self _) rfl
  funext r
  simp only [xentryState]
  by_cases hr : r = Arch.x86.cArgs.getD n 0
  · subst hr
    rw [Function.update_self, if_pos (by rw [htake]; simp), htake,
      List.idxOf_append_of_notMem notIn]
    simp [Nat.min_eq_left hlen.le]
  · rw [Function.update_of_ne hr, htake]
    by_cases hm : r ∈ Arch.x86.cArgs.take n
    · rw [if_pos hm, if_pos (List.mem_append_left _ hm), List.idxOf_append_of_mem hm]
    · rw [if_neg hm, if_neg (by rw [List.mem_append, List.mem_singleton]; rintro (h | h); exact hm h; exact hr h)]

open BeamcProofs.Sim.MachEv in
/-- **The stub's loads are `XEntryPost`'s post-state**: loading `cArgs[i]` from
`[r15 + off i]` (`off i` the `ctx` offset of `x_regs[i]`) for `i < n` gives `xentryState`. -/
theorem loads_xentryState (regOf : Nat → Std.U8) (off : Nat → Std.I32) (xWords : Nat → BitVec 64) :
    ∀ n, n ≤ 6 → (∀ i < n, (regOf i).val = Arch.x86.cArgs.getD i 0) → ∀ m : MState,
      (∀ i < n, m.mem.read64 (m.regs 15 + (off i).bv.signExtend 64) = xWords i) →
      (List.range n).foldl (fun m i => effOp (.Load (regOf i) 15#u8 (off i)) m) m =
        xentryState Arch.x86 xWords n m
  | 0, _, _, m, _ => by
    simp only [List.range_zero, List.foldl_nil, xentryState, List.take_zero, List.not_mem_nil,
      if_false]
  | n + 1, hn, hreg, m, hx => by
    rw [List.range_succ, List.foldl_append,
      loads_xentryState regOf off xWords n (by omega) (fun i hi => hreg i (by omega)) m
        (fun i hi => hx i (by omega))]
    simp only [List.foldl_cons, List.foldl_nil, effOp, MState.load64, MState.set, MState.addr]
    have h15 : (xentryState Arch.x86 xWords n m).regs 15 = m.regs 15 := by
      simp only [xentryState]
      rw [if_neg]
      intro h
      have := List.mem_of_mem_take h
      simp [Arch.x86] at this
    have hmem : (xentryState Arch.x86 xWords n m).mem = m.mem := rfl
    rw [show ((15#u8 : Std.U8).val) = 15 from rfl, h15, hmem, hx n (by omega), hreg n (by omega),
      xentryRegs_succ xWords m (by omega)]
    rfl

open BeamcProofs.Sim.MachEv in
/-- `xentryState` loads only `cArgs`: past `|cArgs|` it no longer grows. -/
theorem xentryState_of_ge (arch : Arch) (xWords : Nat → BitVec 64) {n : Nat}
    (hn : arch.cArgs.length ≤ n) (m : MState) :
    xentryState arch xWords n m = xentryState arch xWords arch.cArgs.length m := by
  simp only [xentryState, List.take_of_length_le hn, List.take_length]

/-- **The x-entry stub's run past the argument registers** (x86-64, `6 ≤ n`): the six `Load`s,
then the shift loop's blocks (`sblocks`, each a `BlockInX86` of its op, the ops `shiftOps` with
`r15` / `r10` / `r11`), then the `jmp rel32` to `target`; the state relates `shiftRun` of the
loads' `xentryState`. -/
theorem xentry_run_shift {code : List Std.U8} (stub : List (List Std.U8 × Std.U8 × Std.I32))
    (sblocks : List (List Std.U8 × mach.MachOp)) (c : MachEv.ShiftCfg) (k : Nat)
    (de : BitVec 32) (target : Nat) (s : X86St) (m : MState)
    (hs : ∀ e ∈ stub, e.2.1.val < 16 ∧ 0 < e.1.length ∧ decodeX86 (e.1.map (·.bv)) = some
      ⟨0, true, [0x8B], e.2.1.bv.setWidth 4, some (.mem ((15#u8).bv.setWidth 4) e.2.2.bv), []⟩)
    (hsb : ∀ e ∈ sblocks, BlockInX86 e.1 (effOp e.2))
    (hops : sblocks.map (·.2) = MachEv.shiftOps c 15#u8 10#u8 11#u8 k)
    (hc : c.b = 15 ∧ c.s0 = 10 ∧ c.s1 = 11)
    (bytes : X86BytesAt code s.pc (stub.flatMap (·.1) ++ sblocks.flatMap (·.1) ++ jmp32Bytes de))
    (tgt : x86Target (s.pc + (stub.flatMap (·.1)).length + (sblocks.flatMap (·.1)).length) 5 de =
      some target)
    (rel : RegsRelX86 m s) :
    ∃ y, RunWithin (x86LTS code) X86St.pc s.pc
        (s.pc + (stub.flatMap (·.1)).length + (sblocks.flatMap (·.1)).length + 5) s y ∧
      y.pc = target ∧
      RegsRelX86 (MachEv.shiftRun c k
        (stub.foldl (fun m e => effOp (.Load e.2.1 15#u8 e.2.2) m) m)) y := by
  let blocks := stub.map (fun e => (e.1, effOp (.Load e.2.1 15#u8 e.2.2))) ++
    sblocks.map (fun e => (e.1, effOp e.2))
  have hfm : blocks.flatMap (·.1) = stub.flatMap (·.1) ++ sblocks.flatMap (·.1) := by
    simp [blocks, List.flatMap_append, List.flatMap_map]
  have hfold : blocks.foldl (fun m b => b.2 m) m = MachEv.shiftRun c k
      (stub.foldl (fun m e => effOp (.Load e.2.1 15#u8 e.2.2) m) m) := by
    simp only [blocks, List.foldl_append, List.foldl_map]
    rw [← MachEv.shiftOps_fold c (b := 15#u8) (s0 := 10#u8) (s1 := 11#u8) (by rw [hc.1]; rfl)
      (by rw [hc.2.1]; rfl) (by rw [hc.2.2]; rfl), ← hops, List.foldl_map]
  have hb : ∀ b ∈ blocks, BlockInX86 b.1 b.2 := by
    intro b hmem
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨hd, hne, dec⟩ := hs e he
      exact x86_load_blockIn hd (by decide) hne dec
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact hsb e he
  have bytes0 : X86BytesAt code s.pc (blocks.flatMap (·.1) ++ jmp32Bytes de) := by
    rw [hfm]; simpa [List.append_assoc] using bytes
  obtain ⟨s1, run1, pc1, rel1⟩ := blocks_run blocks s m hb (X86BytesAt.left bytes0) rel
  rw [hfm, List.length_append] at run1 pc1
  rw [hfold] at rel1
  have hj : X86BytesAt code s1.pc (jmp32Bytes de) := by
    have := X86BytesAt.right bytes0
    rw [hfm, List.length_append] at this; rw [pc1]; simpa [Nat.add_assoc] using this
  let y : X86St := { s1 with pc := target }
  have ex : ExecX86 (jmp32Bytes de).length s1
      ⟨0, false, [0xE9], 0, none, (le32 de).map (·.bv)⟩ y := by
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert (show x86Target s1.pc 5 de = some target by rw [pc1, ← Nat.add_assoc]; exact tgt) using 2
    exact le32val_le32 de
  have notNan : ¬ X86NanSelf s1 ⟨0, false, [0xE9], 0, none, (le32 de).map (·.bv)⟩ := by
    rintro ⟨d', r', heq, -⟩
    simp at heq
  have run2 := x86_within_one hj (decode_jmp32 de) ex notNan (by rw [jmp32Bytes_length]; omega)
  rw [jmp32Bytes_length, pc1] at run2
  refine ⟨y, ?_, rfl, rel1⟩
  have := RunWithin.append run1 run2 (by omega) (by omega)
  simpa [Nat.add_assoc] using this

end BeamcProofs.Top
