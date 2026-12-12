import BeamcProofs.Sim.MachToIsa.A64Det
import BeamcProofs.Sim.MachToIsa.LocalLayout

/-!
# AArch64 straight words run within their bytes

A run of words each of which falls through (`A64Falls`: every execution of its instruction moves
the pc by 4, and it is not the NaN case) is forced: from a state at the first word, each step is the
only one and goes to the next word. So a `Star` run of such words given for every code buffer
(the frame lemmas' form, `A64Frame.lean`) is a `RunWithin` run inside the words
(`a64_runWithin_of_star`): run it in the buffer that ends with the words, where it cannot go past
them, and replay its steps in any buffer holding the words.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- Word `w` falls through: it decodes, every execution of it moves the pc by 4, and it is not
the NaN case. -/
def A64Falls (w : BitVec 32) : Prop :=
  ∃ i, decodeA64 w = some i ∧ (∀ t t', ExecA64 t i t' → t'.pc = t.pc + 4) ∧ ∀ t, ¬ A64NanSelf t i

/-- Word `k` of words at `p` is fetched at `p + 4k`. -/
theorem codeAt_get {code : List Std.U8} :
    ∀ {p : Nat} {ws : List (BitVec 32)} {k : Nat} {w : BitVec 32},
      CodeAt code p ws → ws[k]? = some w → fetch32 code (p + 4 * k) = some w
  | _, [], _, _, _, h => by simp at h
  | p, w' :: ws, 0, w, hc, h => by
    simp at h; subst h; simpa using codeAt_head hc
  | p, w' :: ws, k + 1, w, hc, h => by
    have := codeAt_get (codeAt_tail hc) (k := k) (by simpa using h)
    rwa [show p + 4 * (k + 1) = p + 4 + 4 * k by ring]

theorem fetch32_none {code : List Std.U8} {pc : Nat} (h : code.length ≤ pc) :
    fetch32 code pc = none := by
  unfold fetch32
  rw [List.getElem?_eq_none h]

/-- The forced run, replayed: a `Star` run in a buffer `code'` that ends right after the words
`ws` at `p`, from word `k` to the end of the words, is a `RunWithin` run in any buffer holding
them. -/
theorem a64_within_of_star' {ws : List (BitVec 32)} (falls : ∀ w ∈ ws, A64Falls w)
    {code code' : List Std.U8} {p : Nat} (hc : CodeAt code p ws) (hc' : CodeAt code' p ws)
    (len' : code'.length = p + 4 * ws.length) :
    ∀ {t u : A64St} {tr : List Obs}, Star (a64LTS code') t tr u → tr = [] →
      ∀ k, t.pc = p + 4 * k → k ≤ ws.length → u.pc = p + 4 * ws.length →
        RunWithin (a64LTS code) A64St.pc p (p + 4 * ws.length) t u
  | _, _, _, .refl s, _, _, _, _, _ => RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) s
  | s, _, _, .step (s' := s1) (e := e) (tr := tr') hstep rest, htr, k, hk, hle, hu => by
    have he : e = none := by cases e <;> simp_all
    subst he
    have htr' : tr' = [] := by simpa using htr
    obtain ⟨-, w, i, hf, hd, hex⟩ := hstep
    have hlt : k < ws.length := by
      rcases Nat.lt_or_ge k ws.length with h | h
      · exact h
      · exfalso
        have : k = ws.length := by omega
        rw [hk, this, fetch32_none (by rw [len'])] at hf
        cases hf
    have hw : ws[k]? = some ws[k] := List.getElem?_eq_getElem hlt
    have hf' := codeAt_get hc' hw
    rw [← hk, hf] at hf'
    cases hf'
    obtain ⟨i0, hd0, hpc, hnn⟩ := falls _ (List.getElem_mem hlt)
    rw [hd0] at hd; cases hd
    have hs1 : s1.pc = p + 4 * (k + 1) := by rw [hpc _ _ hex, hk]; ring
    have run' := a64_within_of_star' falls hc hc' len' rest htr' (k + 1) hs1 (by omega) hu
    have hfc : fetch32 code s.pc = some ws[k] := by rw [hk]; exact codeAt_get hc hw
    refine .step (by rw [hk]; omega) (by rw [hk]; omega) (a64_step hfc hd0 hex) ?_ run'
    rintro e' v ⟨-, w', i', hf'', hd'', hex'⟩
    rw [hfc] at hf''; cases hf''
    rw [hd0] at hd''; cases hd''
    exact a64_exec_det hex' hex (hnn _)

/-- **Straight words run within their bytes**: a `Star` run of falling-through words, given for
every buffer holding them and ending right after them, is the forced `RunWithin` run. -/
theorem a64_runWithin_of_star {ws : List (BitVec 32)} (falls : ∀ w ∈ ws, A64Falls w)
    {F : A64St → A64St}
    (hrun : ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s [] (F s))
    (hpc : ∀ s, (F s).pc = s.pc + 4 * ws.length) :
    ∀ code (s : A64St), CodeAt code s.pc ws →
      RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s (F s) := by
  intro code s hc
  let code' : List Std.U8 := List.replicate s.pc 0#u8 ++ (ws.map le32).flatten
  have hc' : CodeAt code' s.pc ws := ⟨List.replicate s.pc 0#u8, [], by simp [code'], by simp⟩
  have len' : code'.length = s.pc + 4 * ws.length := by
    simp only [code', List.length_append, List.length_replicate, flat_len]
  exact a64_within_of_star' falls hc hc' len' (hrun code' s hc') rfl 0 (by simp) (by omega)
    (hpc s)

end BeamcProofs.Sim
