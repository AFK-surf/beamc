/-
`MachEv` bridges for the AArch64 call and tail words (V1.5): from a state related (`RegsRel`) to a
Mach state, the production words (`A64Call`, `A64BlockSym`'s `br`) end in a state related to a
Mach state satisfying `MachEv.CallPost` / `MachEv.TailPost` for `Arch.a64`.

Premises the layout witness discharges later:
* `hra`: the return address `ra` the `MachEv` edge pushes (`Prog.retAddr f (pc + 1)`) is the
  address right after the `bl` / `blr`;
* the branch target (`brTarget` of the patched `imm26`, or the register value) is the callee's
  entry address;
* `henv`: the callee's constants use AArch64's flag behaviour (`RegsRel.flagless`, which every
  function's `MachConsts` satisfies on this target).

`CallInd`: `a64_callInd_machEv` (through `a64_blr_run`, `ExecA64.blr`).
`CallRt`: production emits a `CallFunc` to the native thunk (`encode_function`), so
`a64_callFunc_machEv` reaches the thunk entry; the runtime call itself is the trusted `rtCall` row.
-/
import BeamcProofs.Sim.MachToIsa.A64Call
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach MachEv

/-- The Mach state after a call edge into op 0 with constants `env`: LR := `ra`, flags
forgotten, everything else kept. -/
def a64CallM (m : MState) (env : MachConsts) (ra : BitVec 64) : MState :=
  { m with pc := 0, env := env, regs := Function.update m.regs 30 ra, flags := none,
           mulOverflow := none, xflags := none }

/-- The Mach state after a tail edge into op 0 with constants `env`. -/
def a64TailM (m : MState) (env : MachConsts) : MState :=
  { m with pc := 0, env := env, flags := none, mulOverflow := none, xflags := none }

theorem a64CallM_post (m : MState) (env : MachConsts) (ra : BitVec 64) :
    CallPost Arch.a64 ra m env (a64CallM m env ra) := by
  simp only [CallPost, Arch.a64]
  refine ⟨?_, ⟨?_, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp [a64CallM, Function.update]
  · simp [a64CallM]
  · intro r _ _ h30
    have : r ≠ 30 := fun h => h30 (by rw [h])
    simp [a64CallM, Function.update_of_ne this]

theorem a64TailM_post (m : MState) (env : MachConsts) :
    TailPost Arch.a64 m env (a64TailM m env) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem a64CallM_rel {m : MState} {s : A64St} {env : MachConsts} {ra : BitVec 64} (t : Nat)
    (hr : RegsRel m s) (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    RegsRel (a64CallM m env ra) { s with pc := t, x := Function.update s.x 30 ra } := by
  refine ⟨fun r htr => ?_, fun a b h => by simp [a64CallM] at h, ?_, hr.mem,
    fun ov h => by simp [a64CallM] at h, fun src h => by simp [a64CallM] at h, ?_, henv⟩
  · by_cases h30 : r = 30
    · subst h30; simp [a64CallM]
    · simp [a64CallM, Function.update_of_ne h30, hr.tracked r htr]
  · simp [a64CallM, Function.update, hr.sp]
  · simp [a64CallM, Function.update, hr.x17]

theorem a64TailM_rel {m : MState} {s : A64St} {env : MachConsts} (t : Nat)
    (hr : RegsRel m s) (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    RegsRel (a64TailM m env) { s with pc := t } :=
  ⟨hr.tracked, fun a b h => by simp [a64TailM] at h, hr.sp, hr.mem,
    fun ov h => by simp [a64TailM] at h, fun src h => by simp [a64TailM] at h, hr.x17, henv⟩

/-- Any run that only sets LR to `ra` and jumps to `entry` refines `MachEv.CallPost`. -/
theorem a64_call_post_of_run {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {ra : BitVec 64} {entry : Nat}
    (hrun : Star (a64LTS code) s [] { s with pc := entry, x := Function.update s.x 30 ra })
    (hr : RegsRel m s) (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ CallPost Arch.a64 ra m env m' ∧
      RegsRel m' s' :=
  ⟨_, _, hrun, rfl, a64CallM_post m env ra, a64CallM_rel entry hr henv⟩

/-- Any run that only jumps to `entry` refines `MachEv.TailPost`. -/
theorem a64_tail_post_of_run {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {entry : Nat} (hrun : Star (a64LTS code) s [] { s with pc := entry })
    (hr : RegsRel m s) (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ TailPost Arch.a64 m env m' ∧
      RegsRel m' s' :=
  ⟨_, _, hrun, rfl, a64TailM_post m env, a64TailM_rel entry hr henv⟩

/-- **`CallFunc` refines `MachEv.CallPost`** (AArch64): the patched `bl` (any `imm26` whose target
is the callee entry `entry`) with `ra` the address after it. -/
theorem a64_callFunc_machEv {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {ra : BitVec 64} {entry : Nat} {w : BitVec 32} {imm26 : BitVec 26}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch true imm26))
    (htgt : brTarget s.pc imm26.toInt = some entry)
    (hra : BitVec.ofNat 64 (s.pc + 4 * 1) = ra)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ CallPost Arch.a64 ra m env m' ∧
      RegsRel m' s' := by
  subst hra
  exact a64_call_post_of_run (a64_bl_run hc hd htgt) hr henv

/-- `CallInd` refines `MachEv.CallPost` (AArch64) from any `blr`-shaped run. -/
theorem a64_callInd_machEv_of_run {code : List Std.U8} {s : A64St} {m : MState}
    {env : MachConsts} {ra : BitVec 64} {entry : Nat} {r : Std.U8}
    (hrun : Star (a64LTS code) s []
      { s with pc := (s.x r.val).toNat, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) })
    (hr31 : r.val < 31) (hr16 : r.val ≠ 16) (hentry : (m.regs r.val).toNat = entry)
    (hra : BitVec.ofNat 64 (s.pc + 4 * 1) = ra)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ CallPost Arch.a64 ra m env m' ∧
      RegsRel m' s' := by
  have hx : s.x r.val = m.regs r.val := by
    by_cases h17 : r.val = 17
    · rw [h17]; exact hr.x17
    · exact hr.tracked _ (.inl ⟨hr31, hr16, h17⟩)
  subst hra hentry
  rw [hx] at hrun
  exact a64_call_post_of_run hrun hr henv

/-- **`CallInd` refines `MachEv.CallPost`** (AArch64): `blr r` with the register holding the
callee entry and `ra` the address after the `blr`. -/
theorem a64_callInd_machEv {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {ra : BitVec 64} {entry : Nat} {w : BitVec 32} {r : Std.U8}
    (hc : CodeAt code s.pc [w]) (dec : decodeA64 w = some (.blr (r.bv.setWidth 5)))
    (hr31 : r.val < 31) (hr16 : r.val ≠ 16) (hentry : (m.regs r.val).toNat = entry)
    (hra : BitVec.ofNat 64 (s.pc + 4 * 1) = ra)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ CallPost Arch.a64 ra m env m' ∧
      RegsRel m' s' :=
  a64_callInd_machEv_of_run (a64_blr_run hr31 hc dec) hr31 hr16 hentry hra henv hr

/-- **`TailJmpFunc` refines `MachEv.TailPost`** (AArch64): the patched `b` to the callee entry. -/
theorem a64_tailJmpFunc_machEv {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {entry : Nat} {w : BitVec 32} {imm26 : BitVec 26}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch false imm26))
    (htgt : brTarget s.pc imm26.toInt = some entry)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ TailPost Arch.a64 m env m' ∧
      RegsRel m' s' :=
  a64_tail_post_of_run (a64_b_run hc hd htgt) hr henv

/-- **`TailJmpInd` refines `MachEv.TailPost`** (AArch64): B3's `br r` (`a64_emit_tailJmpInd`) with
the register holding the callee entry. -/
theorem a64_tailJmpInd_machEv {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    {entry : Nat} {w : BitVec 32} {r : Std.U8}
    (hc : CodeAt code s.pc [w]) (dec : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (hr31 : r.val < 31) (hr16 : r.val ≠ 16) (hentry : (m.regs r.val).toNat = entry)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) (hr : RegsRel m s) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = entry ∧ TailPost Arch.a64 m env m' ∧
      RegsRel m' s' := by
  have hx : s.x r.val = m.regs r.val := by
    by_cases h17 : r.val = 17
    · rw [h17]; exact hr.x17
    · exact hr.tracked _ (.inl ⟨hr31, hr16, h17⟩)
  have hrun := a64_tailJmpInd_run hr31 (codeAt_head hc) dec
  rw [hx, hentry] at hrun
  exact a64_tail_post_of_run hrun hr henv

end BeamcProofs.Sim
