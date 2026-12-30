import BeamcProofs.CertCheck.RegRoles
import BeamcProofs.RouteB.Checker.SideOf

/-! # LITS-IN: the literal addresses of the checked arena are the function's own (B3)

What `check_function_cut`'s last check (`certcheck_mach.rs` `lit_leaves_ok` on
`mach_verify::cert::literal_leas`) gives when it passes, read off `= ok true`:
* `lit_leaves_ok_sound`: every `Literal n` node of the arena is of the list;
* `literal_leas_sound`: every literal of the list is one a `LeaSym _ (Literal n)` of the function
  takes the address of;
* `litsIn_of_check`: `LitsIn S` of the final arena, and of its prefixes, for any `S` that holds of
  the literals the function's code takes the address of. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.LitLeaves

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.RegRoles (add1 find_loop Node)

/-- `lit_leaf_ok`'s search is `reg_leaves_ok`'s. -/
theorem lit_loop_eq :
    certcheck_mach.lit_leaf_ok_loop = certcheck_mach.reg_leaves_ok_loop0_loop0 := by
  funext lits l f j
  unfold certcheck_mach.lit_leaf_ok_loop certcheck_mach.reg_leaves_ok_loop0_loop0
    certcheck_mach.lit_leaf_ok_loop.body certcheck_mach.reg_leaves_ok_loop0_loop0.body
  rfl

theorem lit_leaf_ok_sound {l : Std.U32} {lits : Slice Std.U32}
    (h : certcheck_mach.lit_leaf_ok (.Literal l) lits = ok true) : l ∈ lits.val := by
  unfold certcheck_mach.lit_leaf_ok at h
  dsimp only at h
  rw [lit_loop_eq] at h
  exact find_loop h rfl

/-- **`lit_leaves_ok` passes only when every `Literal n` node of the arena is of `lits`.** -/
theorem lit_leaves_ok_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : Slice Std.U32}
    (h : certcheck_mach.lit_leaves_ok ar lits = ok true) :
    ∀ (k : Nat) (n : Std.U32), ar.nodes.val[k]? = some (.Literal n) → n ∈ lits.val := by
  unfold certcheck_mach.lit_leaves_ok certcheck_mach.lit_leaves_ok_loop at h
  refine (loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.lit_leaves_ok_loop.body ar lits y.1 y.2)
    (fun y => y.1 = true → ∀ (k : Nat) (n : Std.U32), k < y.2.val →
      ar.nodes.val[k]? = some (.Literal n) → n ∈ lits.val)
    (fun b => b = true → ∀ (k : Nat) (n : Std.U32), ar.nodes.val[k]? = some (.Literal n) →
      n ∈ lits.val)
    ?_ ?_ (true, 0#usize) true (fun _ k n hk _ => by simp at hk) h) rfl
  · rintro ⟨f, i⟩ ⟨f', i'⟩ hy hb ht k n hk hkn
    unfold certcheck_mach.lit_leaves_ok_loop.body at hb
    dsimp only at hb hy hk ht
    split at hb
    · obtain ⟨m, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, hbk, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ok2, hok, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨hlt, hm⟩ := vidx_ok _ _ _ hm
      cases b
      · rw [if_neg (by decide)] at hok
        rw [← Result.ok_injective hok] at ht; cases ht
      rw [if_pos rfl] at hok
      have hf : f = true := (Result.ok_injective hok).trans ht
      rw [add1 hi2] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | rfl
      · exact hy hf k n hlt' hkn
      · rw [List.getElem?_eq_getElem hlt, ← hm] at hkn
        cases hkn
        exact lit_leaf_ok_sound hbk
    · cases Result.ok_injective hb
  · rintro ⟨f, i⟩ b hy hb ht k n hkn
    unfold certcheck_mach.lit_leaves_ok_loop.body at hb
    dsimp only at hb hy
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rename_i hc
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hk : k < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hkn).1
      have hc' : ¬ i.val < (alloc.vec.Vec.len ar.nodes).val := hc
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hc'
      exact hy ht k n (by omega) hkn

/-- `mf`'s code takes the address of literal `n`. -/
def TakesLit (mf : BeamcCore.Mach.mach.PhysMachFunction) (n : Std.U32) : Prop :=
  ∃ d, beamc_core.mach.MachOp.LeaSym d (.Literal n) ∈ mf.ops.val

/-- Whether an op takes the address of a literal. -/
def litLea : beamc_core.mach.MachOp → Bool
  | .LeaSym _ (.Literal _) => true
  | _ => false

/-- A function of a program none of whose ops takes a literal's address. -/
theorem not_takesLit_of {fs : List BeamcCore.Mach.mach.PhysMachFunction}
    (h : ∀ f ∈ fs, ∀ op ∈ f.ops.val, litLea op = false) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hf : fs[g]? = some mf) (n : Std.U32) : ¬ TakesLit mf n := by
  rintro ⟨d, hm⟩
  have e : true = false := h mf (List.mem_of_getElem? hf) _ hm
  cases e

theorem push_literal_lea_sound {op : beamc_core.mach.MachOp} {out out' : alloc.vec.Vec Std.U32}
    (h : mach_verify.cert.push_literal_lea op out = ok out') :
    ∀ n ∈ out'.val, n ∈ out.val ∨ ∃ d, op = .LeaSym d (.Literal n) := by
  intro n hn
  unfold mach_verify.cert.push_literal_lea at h
  cases op
  case LeaSym d sr =>
    cases sr
    case Literal m =>
      dsimp only at h
      rw [BeamcProofs.Ssa.push_ok _ _ _ h, List.mem_append, List.mem_singleton] at hn
      rcases hn with hn | rfl
      · exact .inl hn
      · exact .inr ⟨d, rfl⟩
    all_goals
      dsimp only at h
      rw [← Result.ok_injective h] at hn; exact .inl hn
  all_goals
    dsimp only at h
    rw [← Result.ok_injective h] at hn; exact .inl hn

/-- **`literal_leas` lists only literals the function's code takes the address of.** -/
theorem literal_leas_sound {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32}
    (h : mach_verify.cert.literal_leas mf = ok v) : ∀ n ∈ v.val, TakesLit mf n := by
  unfold mach_verify.cert.literal_leas mach_verify.cert.literal_leas_loop at h
  refine loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      mach_verify.cert.literal_leas_loop.body mf y.1 y.2)
    (fun y => ∀ n ∈ y.1.val, TakesLit mf n) (fun v => ∀ n ∈ v.val, TakesLit mf n)
    ?_ ?_ (alloc.vec.Vec.new Std.U32, 0#usize) v (fun n hn => by simp at hn) h
  · rintro ⟨out, k⟩ ⟨out', k'⟩ hy hb n hn
    unfold mach_verify.cert.literal_leas_loop.body at hb
    dsimp only at hb hy hn
    split at hb
    · obtain ⟨op, hop, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨o1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨hlt, hop⟩ := vidx_ok _ _ _ hop
      rcases push_literal_lea_sound ho1 n hn with h0 | ⟨d, rfl⟩
      · exact hy n h0
      · exact ⟨d, by rw [hop]; exact List.getElem_mem hlt⟩
    · cases Result.ok_injective hb
  · rintro ⟨out, k⟩ v hy hb
    unfold mach_verify.cert.literal_leas_loop.body at hb
    dsimp only at hb hy
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hy

/-- **LITS-IN from the check**: `LitsIn S` of the final arena `ar` and of every prefix `a` of it. -/
theorem litsIn_of_check {ar a : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32} {S : Nat → Prop}
    (hv : mach_verify.cert.literal_leas mf = ok v)
    (h : certcheck_mach.lit_leaves_ok ar (alloc.vec.Vec.deref v) = ok true)
    (linked : ∀ n, TakesLit mf n → S n.val) (pre : a.nodes.val <+: ar.nodes.val) :
    BeamcProofs.RouteB.Cut.Word.LitsIn S a :=
  BeamcProofs.RouteB.Cut.Word.LitsIn.of_prefix pre fun i n hi => by
    have hm := lit_leaves_ok_sound h i n hi
    have hd : (alloc.vec.Vec.deref v).val = v.val := by
      simp [alloc.vec.Vec.deref]
    rw [hd] at hm
    exact linked n (literal_leas_sound hv n hm)

end BeamcProofs.RouteB.Checker.LitLeaves
