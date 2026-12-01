/-
Running emitted AArch64 words in the ISA model (`A64Isa`): code-buffer containment, single
steps from decoded words, and the `mov_imm` materialisation sequence (`MovRun`) executed on
the machine.
-/
import BeamcProofs.Sim.MachToIsa.A64Isa

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The words `ws` sit (little-endian) at byte offset `p` of the code buffer. -/
def CodeAt (code : List Std.U8) (p : Nat) (ws : List (BitVec 32)) : Prop :=
  ∃ pre post, code = pre ++ (ws.map le32).flatten ++ post ∧ pre.length = p

theorem codeAt_head {code p w ws} (h : CodeAt code p (w :: ws)) : fetch32 code p = some w := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  have := fetch32_le32 pre ((ws.map le32).flatten ++ post) w
  simpa [List.append_assoc] using this

theorem codeAt_tail {code p w ws} (h : CodeAt code p (w :: ws)) : CodeAt code (p + 4) ws := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  refine ⟨pre ++ le32 w, post, by simp, by simp [le32]⟩

theorem codeAt_append {code p ws1 ws2} (h : CodeAt code p (ws1 ++ ws2)) :
    CodeAt code p ws1 ∧ CodeAt code (p + 4 * ws1.length) ws2 := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  refine ⟨⟨pre, (ws2.map le32).flatten ++ post, by simp, rfl⟩,
    ⟨pre ++ (ws1.map le32).flatten, post, by simp, ?_⟩⟩
  rw [List.length_append, flat_len]

theorem a64_step {code : List Std.U8} {s s' : A64St} {w : BitVec 32} {i : Inst}
    (hf : fetch32 code s.pc = some w) (hd : decodeA64 w = some i) (he : ExecA64 s i s') :
    (a64LTS code).step s none s' :=
  ⟨rfl, w, i, hf, hd, he⟩

theorem star_one {L : LTS} {s s' : L.St} (h : L.step s none s') : Star L s [] s' := by
  simpa using Star.single h

theorem star_trans0 {L : LTS} {s1 s2 s3 : L.St} (h1 : Star L s1 [] s2) (h2 : Star L s2 [] s3) :
    Star L s1 [] s3 := by
  simpa using Star.trans h1 h2

/-! ## `mov_imm` on the machine -/

theorem update_update (f : Nat → BitVec 64) (d : Nat) (a b : BitVec 64) :
    Function.update (Function.update f d a) d b = Function.update f d b := by
  funext k; by_cases h : k = d <;> simp [Function.update, h]

/-- Executing the `mov_imm` words (`movz`/`movn`/`movk`/`orr Xd, xzr, #bm`, all writing `Xd`,
`d ≠ 31`) leaves exactly the `MovRun` value in `Xd` and touches nothing else (no flags). -/
theorem movrun_exec (code : List Std.U8) (d : Reg) (hd31 : d ≠ 31) :
    ∀ (ws : List (BitVec 32)) (insts : List Inst) (s : A64St) (v : BitVec 64),
      CodeAt code s.pc ws → ws.map decodeA64 = insts.map some →
      (∀ i ∈ insts, instRd i = some d) → MovRun (s.x d.toNat) insts v →
      Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length, x := Function.update s.x d.toNat v }
  | [], insts, s, v, _, hdec, _, hrun => by
    cases insts with
    | nil =>
      simp only [MovRun] at hrun; subst hrun
      have : Function.update s.x d.toNat (s.x d.toNat) = s.x := by simp
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, this]
      exact Star.refl _
    | cons _ _ => simp at hdec
  | w :: ws, insts, s, v, hc, hdec, hrd, hrun => by
    cases insts with
    | nil => simp at hdec
    | cons i is =>
      simp only [List.map_cons, List.cons.injEq] at hdec
      obtain ⟨hdi, hdec⟩ := hdec
      obtain ⟨z, hz, hrest⟩ := hrun
      have hri := hrd i (by simp)
      have hrz : s.rz d = s.x d.toNat := by unfold A64St.rz; rw [ite_eq_right hd31]
      -- the first instruction leaves `z` in `Xd`
      have hstep : (a64LTS code).step s none
          { s with pc := s.pc + 4, x := Function.update s.x d.toNat z } := by
        apply a64_step (codeAt_head hc) hdi
        cases i with
        | movWide opc rd imm hw =>
          obtain rfl : rd = d := by simpa [instRd] using hri
          have := ExecA64.movWide (s := s) (by rw [hrz]; exact hz)
          simp only [A64St.wz, A64St.adv, ite_eq_right hd31] at this
          exact this
        | logicImm opc rd rn bm =>
          obtain rfl : rd = d := by simpa [instRd] using hri
          obtain ⟨ho, hn, hbm⟩ := hz
          subst ho hn
          have := ExecA64.logicImm (s := s) (opc := 1) (rd := rd) (rn := 31) hbm
          simp only [A64St.rz, A64St.wsp, A64St.adv, ite_eq_right hd31] at this
          simpa [logicOp] using this
        | _ => simp [MovStep] at hz
      have ih := movrun_exec code d hd31 ws is
        { s with pc := s.pc + 4, x := Function.update s.x d.toNat z } v (codeAt_tail hc) hdec
        (fun j hj => hrd j (by simp [hj])) (by simpa using hrest)
      have := star_trans0 (star_one hstep) ih
      simpa [update_update, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4] using this

end BeamcProofs.Sim
