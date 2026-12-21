/-
`IMAGE-FUNS` (F-A, with V5's `IMAGE-DATA` `entries`): the local fun rows `finish_checked` links
into the program it returns are exactly the selected Mach program's closures.

A closure's identity at run time is the row of the reflection tail's local fun table keyed by its
code's x-entry (`beamrt` `program::local_fun`, a binary search by `(xentry, num_free)` over rows
the check requires strictly increasing). `tailFuns` reads that table the way the runtime does:
for `(module atom, function index)`, the row whose x-entry is the function's (`out.funcs`), if its
module is that module, gives the closure's free variable count. `MachClosure` is the Mach side:
the function has that module and some `beamrt_make_fun` call of the program (`Site`: the call and
the three argument loads `sel_make_fun` emits right before it) builds a closure of it with that
many free variables.

* `finish_checked_local_funs` (either build mode): every Mach closure has its row.
* `finish_checked_local_funs_certified` (certified build): the rows are exactly the closures.

Why it holds: `finish_checked` links the ends' reflection tail only after `reflection_agrees`
accepted it, which runs `closure_rows::check_local_funs` (fail closed): `make_fun_counts` maps
every `MakeFun` site's callee to its free count (`make_fun_counts_ok`); the functions' non-zero
x-entries increase with the index (`xentries_mono`), so an x-entry names at most one function;
each row, by strictly increasing x-entry, matched the function with its x-entry, its module, and
(certified) a `MakeFun` count equal to its own (`rows_ok`); every counted function has a row with
its count (`final_ok`).
-/
import BeamcProofs.Top.OrchExports

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.Top.Orch.LocalFuns
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top BeamcProofs.Top.Orch

/-! ## The statement -/

/-- `u32::MAX`: "no count" in `make_fun_counts` and the row matcher. -/
abbrev NO : Nat := 4294967295

/-- A `beamrt_make_fun` call of `prog` (`ops[k]` of some function), with the argument loads
`sel_make_fun` emits right before it (`closure_rows::make_fun_site`, registers `args`): code of
function `g`, user arity `u`, `n` free variables. -/
def Site (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8) (g u n : Std.U32) : Prop :=
  ∃ (fi : Nat) (pf : mach.PhysMachFunction) (k : Std.Usize) (op : beamc_core.mach.MachOp),
    prog.functions.val[fi]? = some pf ∧ pf.ops.val[k.val]? = some op ∧
    BeamcCore.Orch.closure_rows.is_make_fun op = ok true ∧
    BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) k args =
      ok (some (g, u, n))

/-- Function `fid` of `prog` is in module `m` and some `MakeFun` of `prog` (on `target`'s argument
registers) builds a closure of it with `n` free variables. -/
def MachClosure (prog : mach.PhysMachProgram) (target : Target) (m fid n : Nat) : Prop :=
  ∃ f, prog.functions.val[fid]? = some f ∧ f.mod_atom.val = m ∧
    ∃ (args : Std.U8 × Std.U8 × Std.U8) (g u c : Std.U32),
      BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      g.val = fid ∧ c.val = n ∧ Site prog args g u c

/-! ## Arithmetic and indexing -/

private theorem add_val {a b c : Std.Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; exact this.2.1

private theorem sub_val {a b c : Std.Usize} (h : a - b = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

private theorem mul_val {a b c : Std.Usize} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  have h' : UScalar.mul a b = ok c := h
  rw [h'] at e; simp at e; exact e.2.1

private theorem vidx {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok h
  rw [e]; exact List.getElem?_eq_getElem hi

private theorem vidx_lt {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    i.val < v.val.length :=
  (BeamcProofs.Lift.AtomTable.vec_index_ok h).1

/-- `closure_rows::rd32`: the little-endian `u32` at `pos`, `0` past the end. -/
theorem rd32_val {t : Slice Std.U8} {pos : Std.Usize} {v : Std.U32}
    (h : BeamcCore.Orch.closure_rows.rd32 t pos = ok v) : v.val = rdv t.val pos.val := by
  unfold BeamcCore.Orch.closure_rows.rd32 at h
  by_cases h1 : pos < Slice.len t
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v := sub_val hi2
    by_cases h2 : i2 ≥ 4#usize
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨p1, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨p2, hp2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨p3, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
      have hv : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = v := by
        simpa [lift] using h
      obtain ⟨_, e0⟩ := orch_slice_index_ok hb0
      obtain ⟨_, e1⟩ := orch_slice_index_ok hb1
      obtain ⟨_, e2⟩ := orch_slice_index_ok hb2
      obtain ⟨_, e3⟩ := orch_slice_index_ok hb3
      have v1 := add_val hp1
      have v2 := add_val hp2
      have v3 := add_val hp3
      have hl : pos.val + 4 ≤ t.val.length := by
        have : (4#usize : Std.Usize).val ≤ i2.val := h2
        simp [Slice.len] at hi2v this; omega
      rw [← hv, BeamcProofs.EncodeVerify.Exports.u32_from_le_bytes_val]
      have g0 : t.val[pos.val]? = some b0 := by
        rw [e0]; exact List.getElem?_eq_getElem (by omega)
      have g1 : t.val[pos.val + 1]? = some b1 := by
        rw [e1]; simp only [v1]; exact List.getElem?_eq_getElem (by simp at v1; omega)
      have g2 : t.val[pos.val + 2]? = some b2 := by
        rw [e2]; simp only [v2]; exact List.getElem?_eq_getElem (by simp at v2; omega)
      have g3 : t.val[pos.val + 3]? = some b3 := by
        rw [e3]; simp only [v3]; exact List.getElem?_eq_getElem (by simp at v3; omega)
      simp [rdv, rdLe32, g0, g1, g2, g3]
    · simp only [h2, ↓reduceIte] at h
      cases Result.ok_injective h
      have hl : t.val.length < pos.val + 4 := by
        have : ¬ (4 ≤ i2.val) := fun c => h2 (by simpa using c)
        simp [Slice.len] at hi2v; omega
      have : t.val[pos.val + 3]? = none := List.getElem?_eq_none (by omega)
      simp [rdv, rdLe32, this]
  · simp only [h1, ↓reduceIte] at h
    cases Result.ok_injective h
    have hl : t.val.length ≤ pos.val := by
      have : ¬ pos.val < t.val.length := fun c => h1 (by simpa [Slice.len] using c)
      omega
    have : t.val[pos.val]? = none := List.getElem?_eq_none (by omega)
    simp [rdv, rdLe32, this]

private theorem from_elem_u32 {x : Std.U32} {n : Std.Usize} {v : alloc.vec.Vec Std.U32}
    (h : alloc.vec.from_elem_global core.clone.CloneU32 x n = ok v) :
    v.val = List.replicate n.val x := by
  have s := alloc.vec.from_elem_global_spec core.clone.CloneU32 x n rfl
  rw [h] at s
  exact ((WP.spec_ok v).mp s).1

/-! ## `make_fun_counts` -/

/-- What `make_fun_counts` returns (`ok` ending `true`): `counts[g]` is the free count of the
`MakeFun` sites of `g` (all equal), `NO` when there is none. -/
def CountsOk (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8)
    (counts : List Std.U32) : Prop :=
  counts.length = prog.functions.val.length ∧
  (∀ g u n, Site prog args g u n → counts[g.val]? = some n ∧ n.val ≠ NO) ∧
  (∀ (gi : Nat) (c : Std.U32), counts[gi]? = some c → c.val ≠ NO → ∃ (g u : Std.U32), g.val = gi ∧ Site prog args g u c)

/-- The sites of the first `fi` functions, and of function `fi`'s first `k` ops. -/
def SiteBefore (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8) (fi k : Nat)
    (g u n : Std.U32) : Prop :=
  ∃ (fj : Nat) (pf : mach.PhysMachFunction) (j : Std.Usize) (op : beamc_core.mach.MachOp),
    prog.functions.val[fj]? = some pf ∧ pf.ops.val[j.val]? = some op ∧
    BeamcCore.Orch.closure_rows.is_make_fun op = ok true ∧
    BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) j args =
      ok (some (g, u, n)) ∧ (fj < fi ∨ (fj = fi ∧ j.val < k))

/-- The loop invariant of `make_fun_counts` at function `fi`, op `k`. -/
def CountsInv (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8) (fi k : Nat)
    (counts : List Std.U32) (ok1 : Bool) : Prop :=
  counts.length = prog.functions.val.length ∧
  (ok1 = true →
    (∀ g u n, SiteBefore prog args fi k g u n → counts[g.val]? = some n ∧ n.val ≠ NO) ∧
    (∀ (gi : Nat) (c : Std.U32), counts[gi]? = some c → c.val ≠ NO → ∃ (g u : Std.U32), g.val = gi ∧ Site prog args g u c))

private theorem no_val : (BeamcCore.Orch.closure_rows.NO_COUNT).val = NO := by
  simp [BeamcCore.Orch.closure_rows.NO_COUNT, core.num.U32.MAX]; rfl

/-- The inner loop of `make_fun_counts` (function `fi`'s ops). -/
theorem counts_inner (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8)
    (fi : Std.Usize) (pf : mach.PhysMachFunction) (hpf : prog.functions.val[fi.val]? = some pf)
    (counts : alloc.vec.Vec Std.U32) (ok1 : Bool) (counts' : alloc.vec.Vec Std.U32) (ok' : Bool)
    (hinv : CountsInv prog args fi.val 0 counts.val ok1)
    (h : BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0 prog.functions
      (alloc.vec.Vec.len prog.functions) args counts ok1 pf.ops 0#usize = ok (counts', ok')) :
    CountsInv prog args (fi.val + 1) 0 counts'.val ok' := by
  unfold BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Bool × Std.Usize) => pf.ops.val.length + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ pf.ops.val.length ∧ CountsInv prog args fi.val z.2.2.val z.1.val z.2.1)
    (fun y => CountsInv prog args (fi.val + 1) 0 y.1.val y.2)
    ?_ (counts, ok1, 0#usize) (counts', ok') ⟨by simp, hinv⟩ h
  rintro ⟨cs, o, k⟩ ⟨hk, hlen, hI⟩
  dsimp only at hk hlen hI
  simp only [BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0.body]
  constructor
  · intro y hy
    by_cases hlt : k < alloc.vec.Vec.len pf.ops
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      cases Result.ok_injective hy
      have hke : k.val = pf.ops.val.length := by
        have : ¬ k.val < pf.ops.val.length := fun c => hlt (by simpa [alloc.vec.Vec.len] using c)
        omega
      refine ⟨hlen, fun ho => ⟨fun g u n hs => ?_, (hI ho).2⟩⟩
      obtain ⟨fj, pf', j, op, h1, h2, h3, h4, hlt'⟩ := hs
      refine (hI ho).1 g u n ⟨fj, pf', j, op, h1, h2, h3, h4, ?_⟩
      rcases hlt' with h | ⟨-, _⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inl h
        · subst h
          rw [hpf] at h1; cases h1
          right; refine ⟨rfl, ?_⟩
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega
      · rename_i hj0; exact absurd hj0 (Nat.not_lt_zero _)
  · intro x' hx
    by_cases hlt : k < alloc.vec.Vec.len pf.ops
    · simp only [hlt, ↓reduceIte] at hx
      have hkv : k.val < pf.ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hmo' := vidx hmo
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨cs1, o1⟩, hstep, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      -- sites before `k + 1` are those before `k` and possibly `ops[k]`
      have before : ∀ g u n, SiteBefore prog args fi.val k1.val g u n →
          SiteBefore prog args fi.val k.val g u n ∨
          (BeamcCore.Orch.closure_rows.is_make_fun mo = ok true ∧
            BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) k args =
              ok (some (g, u, n))) := by
        intro g u n ⟨fj, pf', j, op, h1, h2, h3, h4, hlt'⟩
        rcases hlt' with h | ⟨hfj, hj⟩
        · exact Or.inl ⟨fj, pf', j, op, h1, h2, h3, h4, Or.inl h⟩
        · rw [hk1v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact Or.inl ⟨fj, pf', j, op, h1, h2, h3, h4, Or.inr ⟨hfj, hj⟩⟩
          · subst hfj
            rw [hpf] at h1; cases h1
            have hjk : j = k := by
              apply UScalar.eq_of_val_eq; exact hj
            subst hjk
            rw [hmo'] at h2; cases h2
            exact Or.inr ⟨h3, h4⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        cases Result.ok_injective hstep
        refine ⟨hlen, fun ho => ⟨fun g u n hs => ?_, (hI ho).2⟩⟩
        rcases before g u n hs with hs | ⟨hb', -⟩
        · exact (hI ho).1 g u n hs
        · rw [hb] at hb'; cases Result.ok_injective hb'
      | true =>
        simp only [↓reduceIte] at hstep
        obtain ⟨site, hsite, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases site with
        | none =>
          cases Result.ok_injective hstep
          exact ⟨hlen, fun ho => by cases ho⟩
        | some t =>
          obtain ⟨callee, user, free⟩ := t
          dsimp only at hstep
          obtain ⟨g, hg, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          have hgv : g.val = callee.val := by
            have e : UScalar.cast .Usize callee = g := by simpa [lift] using hg
            rw [← e]; scalar_tac
          have hsiteK : Site prog args callee user free :=
            ⟨fi.val, pf, k, mo, hpf, hmo', hb, hsite⟩
          by_cases hc : (g < alloc.vec.Vec.len prog.functions) && (free != BeamcCore.Orch.closure_rows.NO_COUNT)
          · simp only [hc, ↓reduceIte] at hstep
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
            obtain ⟨hgn, hfree⟩ := hc
            have hfreev : free.val ≠ NO := by
              intro e; apply hfree; apply UScalar.eq_of_val_eq; rw [e, no_val]
            obtain ⟨i1, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            obtain ⟨i2, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            obtain ⟨i3, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            obtain ⟨pmf, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            obtain ⟨i4, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            split at hstep
            · obtain ⟨i5, hi5, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              have hi5' := vidx hi5
              split at hstep
              · rename_i hno
                obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
                obtain ⟨hbl, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
                cases Result.ok_injective hstep
                refine ⟨by rw [hset]; simp [hlen], fun ho => ⟨fun g' u' n' hs => ?_, fun gi c hc hcn => ?_⟩⟩
                · rcases before g' u' n' hs with hs | ⟨-, hs⟩
                  · obtain ⟨h1, h2⟩ := (hI ho).1 g' u' n' hs
                    rw [hset]
                    by_cases hgi : g'.val = g.val
                    · exfalso
                      rw [hgi, hi5', hno] at h1
                      cases h1
                      exact h2 (by rw [no_val])
                    · rw [List.getElem?_set_ne (Ne.symm hgi)]; exact ⟨h1, h2⟩
                  · rw [hsite] at hs
                    have hs' := Result.ok_injective hs
                    simp only [Option.some.injEq, Prod.mk.injEq] at hs'
                    obtain ⟨e1, e2, e3⟩ := hs'
                    subst e1 e2 e3
                    rw [hset, ← hgv]
                    exact ⟨List.getElem?_set_self hbl, hfreev⟩
                · rw [hset] at hc
                  by_cases hgi : gi = g.val
                  · subst hgi
                    rw [List.getElem?_set_self hbl] at hc
                    cases hc
                    exact ⟨callee, user, hgv.symm, hsiteK⟩
                  · rw [List.getElem?_set_ne (Ne.symm hgi)] at hc
                    exact (hI ho).2 gi c hc hcn
              · rename_i hno
                cases Result.ok_injective hstep
                refine ⟨hlen, fun ho => ?_⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
                obtain ⟨ho, heq⟩ := ho
                refine ⟨fun g' u' n' hs => ?_, (hI ho).2⟩
                rcases before g' u' n' hs with hs | ⟨-, hs⟩
                · exact (hI ho).1 g' u' n' hs
                · rw [hsite] at hs
                  have hs' := Result.ok_injective hs
                  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
                  obtain ⟨e1, e2, e3⟩ := hs'
                  subst e1 e2 e3
                  rw [← hgv, hi5']
                  exact ⟨by rw [heq], hfreev⟩
            · cases Result.ok_injective hstep
              exact ⟨hlen, fun ho => by cases ho⟩
          · simp only [hc, ↓reduceIte] at hstep
            cases Result.ok_injective hstep
            exact ⟨hlen, fun ho => by cases ho⟩
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-- `make_fun_counts` returning `some counts`. -/
theorem make_fun_counts_ok (prog : mach.PhysMachProgram) (target : Target)
    (counts : alloc.vec.Vec Std.U32)
    (h : BeamcCore.Orch.closure_rows.make_fun_counts prog target = ok (some counts)) :
    ∃ args, BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      CountsOk prog args counts.val := by
  unfold BeamcCore.Orch.closure_rows.make_fun_counts at h
  obtain ⟨args, hargs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c1, o1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨args, hargs, ?_⟩
  change (if o1 = true then ok (some c1) else ok none) = ok (some counts) at h
  split at h
  · rename_i ho
    have e := Result.ok_injective h
    simp only [Option.some.injEq] at e
    subst e
    have hc0v : c0.val = List.replicate prog.functions.val.length BeamcCore.Orch.closure_rows.NO_COUNT := by
      rw [from_elem_u32 hc0]; simp [alloc.vec.Vec.len]
    unfold BeamcCore.Orch.closure_rows.make_fun_counts_loop0 at hl
    have hfin := loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
        prog.functions.val.length + 1 - z.2.2.val)
      (fun z => z.2.2.val ≤ prog.functions.val.length ∧ CountsInv prog args z.2.2.val 0 z.1.val z.2.1)
      (fun (y : alloc.vec.Vec Std.U32 × Bool) => CountsInv prog args prog.functions.val.length 0 y.1.val y.2)
      ?_ (c0, true, 0#usize) (c1, o1) ⟨by simp, ?_, ?_⟩ hl
    · obtain ⟨hlen, hI⟩ := hfin
      obtain ⟨hA, hB⟩ := hI ho
      refine ⟨hlen, fun g u n hs => hA g u n ?_, hB⟩
      obtain ⟨fj, pf, j, op, h1, h2, h3, h4⟩ := hs
      exact ⟨fj, pf, j, op, h1, h2, h3, h4, Or.inl (List.getElem?_eq_some_iff.mp h1).1⟩
    · rintro ⟨cs, o, fi⟩ ⟨hfi, hI⟩
      dsimp only at hfi hI
      simp only [BeamcCore.Orch.closure_rows.make_fun_counts_loop0.body]
      constructor
      · intro y hy
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · simp only [hlt, ↓reduceIte] at hy
          cases Result.ok_injective hy
          have hfe : fi.val = prog.functions.val.length := by
            have : ¬ fi.val < prog.functions.val.length :=
              fun c => hlt (by simpa [alloc.vec.Vec.len] using c)
            omega
          rw [← hfe]; exact hI
      · intro x' hx
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hx
          obtain ⟨pmf, hpmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨⟨cs1, o1'⟩, hin, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hfi1v := add1_ok _ _ hfi1
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have hfv : fi.val < prog.functions.val.length := by simpa [alloc.vec.Vec.len] using hlt
          have := counts_inner prog args fi pmf (vidx hpmf) cs o cs1 o1' hI hin
          have hle : fi1.val ≤ prog.functions.val.length := by rw [hfi1v]; exact hfv
          refine ⟨⟨hle, by rw [hfi1v]; exact this⟩, ?_⟩
          show prog.functions.val.length + 1 - fi1.val < prog.functions.val.length + 1 - fi.val
          omega
        · simp only [hlt, ↓reduceIte] at hx
          cases Result.ok_injective hx
    · simp [hc0v]
    · intro _
      refine ⟨fun g u n ⟨_, _, _, _, _, _, _, _, hlt'⟩ => ?_, fun gi c hc hcn => ?_⟩
      · rcases hlt' with h | ⟨_, h⟩ <;> simp at h
      · rw [hc0v] at hc
        simp [List.getElem?_replicate] at hc
        obtain ⟨-, rfl⟩ := hc
        exact absurd no_val hcn
  · cases Result.ok_injective h

/-! ## The x-entries -/

/-- The x-entry pass of `check_local_funs`, ending `true`: the non-zero x-entries strictly increase
with the function index. -/
theorem xentries_mono (v : alloc.vec.Vec BeamcCore.Verify.encode.CompiledFunc) (n : Std.Usize)
    (hn : n.val = v.val.length) (okf : Bool)
    (h : BeamcCore.Orch.closure_rows.check_local_funs_loop0 v n true 0#u32 0#usize = ok okf)
    (hok : okf = true) :
    ∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j → v.val[i]? = some ci →
      v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 → ci.xentry.val < cj.xentry.val := by
  unfold BeamcCore.Orch.closure_rows.check_local_funs_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.U32 × Std.Usize) => n.val + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ n.val ∧ (z.1 = true →
      (∀ (i : Nat) (ci : BeamcCore.Verify.encode.CompiledFunc), i < z.2.2.val → v.val[i]? = some ci →
        ci.xentry.val ≤ z.2.1.val) ∧
      (∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j → j < z.2.2.val →
        v.val[i]? = some ci → v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 →
        ci.xentry.val < cj.xentry.val)))
    (fun y => y = true → ∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j →
      v.val[i]? = some ci → v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 →
      ci.xentry.val < cj.xentry.val)
    ?_ (true, 0#u32, 0#usize) okf ⟨by simp, fun _ => ⟨fun i _ h => by simp at h, fun i j _ _ _ h => by simp at h⟩⟩ h hok
  rintro ⟨o, prev, g⟩ ⟨hg, hI⟩
  dsimp only at hg hI
  simp only [BeamcCore.Orch.closure_rows.check_local_funs_loop0.body]
  constructor
  · intro y hy
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro ho i j ci cj hij hi hj
      have hge : n.val ≤ g.val := by have : ¬ g.val < n.val := hlt; omega
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact (hI ho).2 i j ci cj hij (by omega) hi hj
  · intro x' hx
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hx
      have hgv : g.val < n.val := hlt
      obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hcf' := vidx hcf
      obtain ⟨⟨o2, p2⟩, hp, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hg1v := add1_ok _ _ hg1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, fun ho => ?_⟩, by omega⟩
      split at hp
      · rename_i hnz
        have hp' := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
        obtain ⟨ho, hlt2⟩ := ho
        have hlt2' : prev.val < cf.xentry.val := hlt2
        obtain ⟨h1, h2⟩ := hI ho
        refine ⟨fun i ci hi hci => ?_, fun i j ci cj hij hj hci hcj _ hnzj => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < g.val + 1 by omega) with hi' | hi'
          · have := h1 i ci hi' hci; omega
          · subst hi'; rw [hcf'] at hci; cases hci; exact le_refl _
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < g.val + 1 by omega) with hj' | hj'
          · exact h2 i j ci cj hij hj' hci hcj ‹_› hnzj
          · subst hj'; rw [hcf'] at hcj; cases hcj
            have := h1 i ci hij hci; omega
      · rename_i hz
        have hp' := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        have hz' : cf.xentry.val = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
          rw [hz]; rfl
        obtain ⟨h1, h2⟩ := hI ho
        refine ⟨fun i ci hi hci => ?_, fun i j ci cj hij hj hci hcj _ hnzj => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < g.val + 1 by omega) with hi' | hi'
          · exact h1 i ci hi' hci
          · subst hi'; rw [hcf'] at hci; cases hci; omega
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < g.val + 1 by omega) with hj' | hj'
          · exact h2 i j ci cj hij hj' hci hcj ‹_› hnzj
          · subst hj'; rw [hcf'] at hcj; cases hcj; exact absurd hz' hnzj
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-! ## The rows -/

/-- What the row pass establishes for row `r` (byte `first + 28 r` of `t`): some function `gi`
has its x-entry, which is not `0`, and its module; the free count is not `NO`; `gi`'s `MakeFun`
count is none or the row's, and some in the certified build. -/
def RowOk (prog : mach.PhysMachProgram) (funcs : List BeamcCore.Verify.encode.CompiledFunc)
    (counts : List Std.U32) (certified : Bool) (t : List Std.U8) (first r : Nat) : Prop :=
  ∃ (gi : Nat) (f : mach.PhysMachFunction) (cf : BeamcCore.Verify.encode.CompiledFunc) (c : Std.U32),
    prog.functions.val[gi]? = some f ∧ funcs[gi]? = some cf ∧ counts[gi]? = some c ∧
    cf.xentry.val = rdv t (first + 28 * r) ∧ rdv t (first + 28 * r) ≠ 0 ∧
    rdv t (first + 28 * r + 8) = f.mod_atom.val ∧ rdv t (first + 28 * r + 4) ≠ NO ∧
    (c.val = NO ∨ c.val = rdv t (first + 28 * r + 4)) ∧ (certified = true → c.val ≠ NO)

/-- The row pass of `check_local_funs`, from `(true, all NO, 0, 0, 0)`, ending `true`: every row
is `RowOk`, the rows' x-entries strictly increase, and every function given a free count has a
row with its x-entry, that count and its module. -/
theorem rows_ok (prog : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (tail : Slice Std.U8) (certified : Bool) (n : Std.Usize) (counts : alloc.vec.Vec Std.U32)
    (rows first : Std.Usize) (row_free : alloc.vec.Vec Std.U32)
    (hn : n.val = prog.functions.val.length) (hfn : out.funcs.val.length = n.val)
    (hcn : counts.val.length = n.val)
    (hrf : row_free.val = List.replicate n.val BeamcCore.Orch.closure_rows.NO_COUNT)
    (ok0 okf : Bool) (rf : alloc.vec.Vec Std.U32)
    (h : BeamcCore.Orch.closure_rows.check_local_funs_loop1 prog.functions out.funcs tail certified
      n counts first rows ok0 row_free 0#u32 0#usize 0#usize = ok (okf, rf)) :
    rf.val.length = n.val ∧ (okf = true → ok0 = true ∧
      (∀ r < rows.val, RowOk prog out.funcs.val counts.val certified tail.val first.val r) ∧
      (∀ r1 r2, r1 < r2 → r2 < rows.val →
        rdv tail.val (first.val + 28 * r1) < rdv tail.val (first.val + 28 * r2)) ∧
      (∀ (gi : Nat) (c : Std.U32), rf.val[gi]? = some c → c.val ≠ NO → ∃ r < rows.val, ∃ (f : mach.PhysMachFunction) (cf : BeamcCore.Verify.encode.CompiledFunc),
        prog.functions.val[gi]? = some f ∧ out.funcs.val[gi]? = some cf ∧
        cf.xentry.val = rdv tail.val (first.val + 28 * r) ∧ rdv tail.val (first.val + 28 * r) ≠ 0 ∧
        rdv tail.val (first.val + 28 * r + 4) = c.val ∧
        rdv tail.val (first.val + 28 * r + 8) = f.mod_atom.val)) := by
  unfold BeamcCore.Orch.closure_rows.check_local_funs_loop1 at h
  refine loop_ind _ (fun (z : Bool × alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize × Std.Usize) =>
      rows.val + 1 - z.2.2.2.2.val)
    (fun z => z.2.2.2.2.val ≤ rows.val ∧ z.2.1.val.length = n.val ∧ (z.1 = true → ok0 = true ∧
      (∀ r < z.2.2.2.2.val, RowOk prog out.funcs.val counts.val certified tail.val first.val r) ∧
      (∀ r1 r2, r1 < r2 → r2 < z.2.2.2.2.val →
        rdv tail.val (first.val + 28 * r1) < rdv tail.val (first.val + 28 * r2)) ∧
      (∀ r < z.2.2.2.2.val, rdv tail.val (first.val + 28 * r) ≤ z.2.2.1.val) ∧
      (∀ (gi : Nat) (c : Std.U32), z.2.1.val[gi]? = some c → c.val ≠ NO → ∃ r < z.2.2.2.2.val, ∃ (f : mach.PhysMachFunction) (cf : BeamcCore.Verify.encode.CompiledFunc),
        prog.functions.val[gi]? = some f ∧ out.funcs.val[gi]? = some cf ∧
        cf.xentry.val = rdv tail.val (first.val + 28 * r) ∧ rdv tail.val (first.val + 28 * r) ≠ 0 ∧
        rdv tail.val (first.val + 28 * r + 4) = c.val ∧
        rdv tail.val (first.val + 28 * r + 8) = f.mod_atom.val)))
    (fun y => y.2.val.length = n.val ∧ (y.1 = true → ok0 = true ∧
      (∀ r < rows.val, RowOk prog out.funcs.val counts.val certified tail.val first.val r) ∧
      (∀ r1 r2, r1 < r2 → r2 < rows.val →
        rdv tail.val (first.val + 28 * r1) < rdv tail.val (first.val + 28 * r2)) ∧
      (∀ (gi : Nat) (c : Std.U32), y.2.val[gi]? = some c → c.val ≠ NO → ∃ r < rows.val, ∃ (f : mach.PhysMachFunction) (cf : BeamcCore.Verify.encode.CompiledFunc),
        prog.functions.val[gi]? = some f ∧ out.funcs.val[gi]? = some cf ∧
        cf.xentry.val = rdv tail.val (first.val + 28 * r) ∧ rdv tail.val (first.val + 28 * r) ≠ 0 ∧
        rdv tail.val (first.val + 28 * r + 4) = c.val ∧
        rdv tail.val (first.val + 28 * r + 8) = f.mod_atom.val)))
    ?_ (ok0, row_free, 0#u32, 0#usize, 0#usize) (okf, rf) ?_ h
  · rintro ⟨o, rfr, last, g, r⟩ ⟨hr, hlen, hI⟩
    dsimp only at hr hlen hI
    simp only [BeamcCore.Orch.closure_rows.check_local_funs_loop1.body]
    constructor
    · intro y hy
      by_cases hlt : r < rows
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have hre : r.val = rows.val := by have : ¬ r.val < rows.val := hlt; omega
        refine ⟨hlen, fun ho => ?_⟩
        obtain ⟨h0, h1, h2, -, h4⟩ := hI ho
        exact ⟨h0, fun r' hr' => h1 r' (by omega), fun r1 r2 h12 hr2 => h2 r1 r2 h12 (by omega),
          fun gi c hc hcn => by obtain ⟨r', hr', rest⟩ := h4 gi c hc hcn; exact ⟨r', by omega, rest⟩⟩
    · intro x' hx
      by_cases hlt : r < rows
      · simp only [hlt, ↓reduceIte] at hx
        have hrv : r.val < rows.val := hlt
        obtain ⟨i, hi, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨at_, hat, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨x, hxr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨free, hfree, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨g1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨o2, rf2⟩, hst, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨r1, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hr1v := add1_ok _ _ hr1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        dsimp only
        have hiv := mul_val hi
        have hatv := add_val hat
        have hi1v := add_val hi1
        have hxv : x.val = rdv tail.val (first.val + 28 * r.val) := by
          rw [rd32_val hxr, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
        have hfreev : free.val = rdv tail.val (first.val + 28 * r.val + 4) := by
          rw [rd32_val hfree, hi1v, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
        refine ⟨⟨by omega, ?_, fun ho => ?_⟩, by omega⟩
        · split at hst
          · obtain ⟨cf, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
            split at hst
            · obtain ⟨f, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨_, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨_, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨_, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨_, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨_, -, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨⟨_, back⟩, hback, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨hbl, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
              have := Result.ok_injective hst
              simp only [Prod.mk.injEq] at this
              rw [← this.2, hset]; simp [hlen]
            · have := Result.ok_injective hst
              simp only [Prod.mk.injEq] at this
              rw [← this.2]; exact hlen
          · have := Result.ok_injective hst
            simp only [Prod.mk.injEq] at this
            rw [← this.2]; exact hlen
        · split at hst
          · rename_i hg1n
            obtain ⟨cf, hcf, hst⟩ := (bind_eq_ok _ _ _).mp hst
            have hcf' := vidx hcf
            split at hst
            · rename_i hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hmatch
              obtain ⟨hxe, hfnz⟩ := hmatch
              obtain ⟨f, hf, hst⟩ := (bind_eq_ok _ _ _).mp hst
              have hf' := vidx hf
              obtain ⟨i2, hi2, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨i3, hi3, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨i4, hi4, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨i5, hi5, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨i6, hi6, hst⟩ := (bind_eq_ok _ _ _).mp hst
              have hi6' := vidx hi6
              obtain ⟨⟨_, back⟩, hback, hst⟩ := (bind_eq_ok _ _ _).mp hst
              obtain ⟨hbl, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
              have hst' := Result.ok_injective hst
              simp only [Prod.mk.injEq] at hst'
              obtain ⟨ho2, hrf2⟩ := hst'
              subst ho2; subst hrf2
              have hi2v := add_val hi2
              have hmod : i3.val = rdv tail.val (first.val + 28 * r.val + 8) := by
                rw [rd32_val hi3, hi2v, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
                Bool.not_eq_true'] at ho
              obtain ⟨⟨ho1, hlast⟩, ⟨⟨⟨hmodeq, -⟩, -⟩, hcnt⟩, hcert⟩ := ho
              obtain ⟨h0, h1, h2, h3, h4⟩ := hI ho1
              have hlast' : last.val < x.val := hlast
              have hxnz : rdv tail.val (first.val + 28 * r.val) ≠ 0 := by omega
              have hfnz' : rdv tail.val (first.val + 28 * r.val + 4) ≠ NO := by
                rw [← hfreev]; intro e; apply hfnz; apply UScalar.eq_of_val_eq; rw [e, no_val]
              have hrow : RowOk prog out.funcs.val counts.val certified tail.val first.val r.val := by
                refine ⟨g1.val, f, cf, i6, hf', hcf', hi6', by rw [hxe, hxv], hxnz,
                  by rw [← hmod, hmodeq], hfnz', ?_, ?_⟩
                · rcases hcnt with e | e
                  · left; rw [e, no_val]
                  · right; rw [e, hfreev]
                · intro hc
                  rcases hcert with e | e
                  · subst hc; exact absurd rfl e
                  · intro e'; apply e; apply UScalar.eq_of_val_eq; rw [e', no_val]
              refine ⟨h0, fun r' hr' => ?_, fun r1 r2 h12 hr2 => ?_, fun r' hr' => ?_, fun gi c hc hcn => ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r.val + 1 by omega) with e | e
                · exact h1 r' e
                · subst e; exact hrow
              · rcases Nat.lt_succ_iff_lt_or_eq.mp (show r2 < r.val + 1 by omega) with e | e
                · exact h2 r1 r2 h12 e
                · subst e; have := h3 r1 h12; omega
              · rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r.val + 1 by omega) with e | e
                · have := h3 r' e; omega
                · subst e; omega
              · rw [hset] at hc
                by_cases hgi : gi = g1.val
                · subst hgi
                  rw [List.getElem?_set_self hbl] at hc
                  cases hc
                  exact ⟨r.val, by omega, f, cf, hf', hcf', by rw [hxe, hxv], hxnz, hfreev.symm,
                    by rw [← hmod, hmodeq]⟩
                · rw [List.getElem?_set_ne (Ne.symm hgi)] at hc
                  obtain ⟨r', hr', rest⟩ := h4 gi c hc hcn
                  exact ⟨r', by omega, rest⟩
            · have := Result.ok_injective hst
              simp only [Prod.mk.injEq] at this
              rw [← this.1] at ho; cases ho
          · have := Result.ok_injective hst
            simp only [Prod.mk.injEq] at this
            rw [← this.1] at ho; cases ho
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · refine ⟨by simp, by rw [hrf]; simp, fun h0 => ⟨h0, fun r h => by simp at h, fun _ _ _ h => by simp at h,
      fun r h => by simp at h, fun gi c hc hcn => ?_⟩⟩
    rw [hrf] at hc
    simp [List.getElem?_replicate] at hc
    obtain ⟨-, rfl⟩ := hc
    exact absurd no_val hcn

/-- The last pass of `check_local_funs`, ending `true`: every function with a `MakeFun` count has
that count as its row's. -/
theorem final_ok (n : Std.Usize) (counts row_free : alloc.vec.Vec Std.U32)
    (okf : Bool) (hc : counts.val.length = n.val) (hr : row_free.val.length = n.val) (o : Bool)
    (h : BeamcCore.Orch.closure_rows.check_local_funs_loop2 n counts o row_free 0#usize = ok okf)
    (hok : okf = true) :
    o = true ∧ (∀ (gi : Nat) (c : Std.U32), counts.val[gi]? = some c → c.val ≠ NO →
      row_free.val[gi]? = some c) := by
  unfold BeamcCore.Orch.closure_rows.check_local_funs_loop2 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => n.val + 1 - z.2.val)
    (fun z => z.2.val ≤ n.val ∧ (z.1 = true → o = true ∧
      (∀ (gi : Nat) (c : Std.U32), gi < z.2.val →
        counts.val[gi]? = some c → c.val ≠ NO → row_free.val[gi]? = some c)))
    (fun y => y = true → o = true ∧
      (∀ (gi : Nat) (c : Std.U32), counts.val[gi]? = some c → c.val ≠ NO →
        row_free.val[gi]? = some c))
    ?_ (o, 0#usize) okf ⟨by simp, fun ho => ⟨ho, fun _ _ h => by simp at h⟩⟩ h hok
  rintro ⟨o1, g⟩ ⟨hg, hI⟩
  dsimp only at hg hI
  simp only [BeamcCore.Orch.closure_rows.check_local_funs_loop2.body]
  constructor
  · intro y hy
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro ho
      obtain ⟨h1, h2⟩ := hI ho
      have hge : ∀ gi (c : Std.U32), counts.val[gi]? = some c → gi < g.val := by
        intro gi c hc'
        have := (List.getElem?_eq_some_iff.mp hc').1
        have : ¬ g.val < n.val := hlt
        omega
      exact ⟨h1, fun gi c hc' hcn => h2 gi c (hge gi c hc') hc' hcn⟩
  · intro x' hx
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hx
      obtain ⟨a, ha, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hg1v := add1_ok _ _ hg1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hgv : g.val < n.val := hlt
      dsimp only
      refine ⟨⟨by omega, fun ho => ?_⟩, by omega⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
      obtain ⟨ho1, hab⟩ := ho
      obtain ⟨h1, h2⟩ := hI ho1
      refine ⟨h1, fun gi c hgi hc' hcn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show gi < g.val + 1 by omega) with e | e
      · exact h2 gi c e hc' hcn
      · subst e
        rw [vidx ha] at hc'; cases hc'
        rcases hab with e | e
        · exact absurd (by rw [e, no_val]) hcn
        · rw [vidx hb, e]
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-! ## `check_local_funs` -/

private theorem rowsOf_mem {t : List Std.U8} {first rows : Nat} {ρ : Nat × Nat × Nat}
    (h : ρ ∈ rowsOf t first rows) :
    ∃ r < rows, ρ = (rdv t (first + 28 * r), rdv t (first + 28 * r + 4), rdv t (first + 28 * r + 8)) := by
  simp only [rowsOf, List.mem_map, List.mem_range] at h
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr, e.symm⟩

private theorem rowsOf_find {t : List Std.U8} {first rows r : Nat} (hr : r < rows)
    (hmono : ∀ r1 r2, r1 < r2 → r2 < rows → rdv t (first + 28 * r1) < rdv t (first + 28 * r2)) :
    (rowsOf t first rows).find? (fun ρ => ρ.1 == rdv t (first + 28 * r)) =
      some (rdv t (first + 28 * r), rdv t (first + 28 * r + 4), rdv t (first + 28 * r + 8)) := by
  cases hf : (rowsOf t first rows).find? (fun ρ => ρ.1 == rdv t (first + 28 * r)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf
      (rdv t (first + 28 * r), rdv t (first + 28 * r + 4), rdv t (first + 28 * r + 8))
      (by simp only [rowsOf, List.mem_map, List.mem_range]; exact ⟨r, hr, rfl⟩)
    simp at this
  | some ρ =>
    have hp := List.find?_some hf
    obtain ⟨r', hr', e⟩ := rowsOf_mem (List.mem_of_find?_eq_some hf)
    subst e
    simp only [beq_iff_eq] at hp
    have : r' = r := by
      rcases Nat.lt_trichotomy r' r with h | h | h
      · have := hmono r' r h hr; omega
      · exact h
      · have := hmono r r' h hr'; omega
    subst this; rfl

/-- **`check_local_funs` accepting**: the tail's rows (`table_rows`) give every Mach closure its
free count; in the certified build they give nothing else; and every row's x-entry is a function's. -/
theorem check_local_funs_ok (prog : mach.PhysMachProgram)
    (out : BeamcCore.Verify.encode.CompiledProgram) (tail : Slice Std.U8) (lf certified : Bool)
    (h : BeamcCore.Orch.closure_rows.check_local_funs prog out tail lf certified = ok true) :
    ∃ first rows : Std.Usize,
      BeamcCore.Orch.closure_rows.table_rows tail lf = ok (some (first, rows)) ∧
      (∀ m fid n, MachClosure prog out.target m fid n →
        tailFuns out.funcs.val (rowsOf tail.val first.val rows.val) m fid = some n) ∧
      (certified = true → ∀ m fid n,
        tailFuns out.funcs.val (rowsOf tail.val first.val rows.val) m fid = some n →
        MachClosure prog out.target m fid n) ∧
      (∀ r < rows.val, ∃ (g : Nat) (cf : BeamcCore.Verify.encode.CompiledFunc),
        out.funcs.val[g]? = some cf ∧ cf.xentry.val = rdv tail.val (first.val + 28 * r) ∧
          cf.xentry.val ≠ 0) := by
  unfold BeamcCore.Orch.closure_rows.check_local_funs at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  rename_i hne
  have hlen : out.funcs.val.length = prog.functions.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    have := congrArg (fun x : Std.Usize => x.val) hne
    simpa [alloc.vec.Vec.len] using this
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some counts =>
  dsimp only at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none => cases Result.ok_injective h
  | some p =>
  obtain ⟨first, rows⟩ := p
  dsimp only at h
  obtain ⟨ok1, hok1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rf0, hrf0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok2, rf⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨args, hargs, hcl, hA, hB⟩ := make_fun_counts_ok prog out.target counts ho
  have hnv : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
    simp [alloc.vec.Vec.len]
  have hrf0v : rf0.val = List.replicate (alloc.vec.Vec.len prog.functions).val
      BeamcCore.Orch.closure_rows.NO_COUNT := by
    exact from_elem_u32 hrf0
  obtain ⟨hrfl, hrows⟩ := rows_ok prog out tail certified (alloc.vec.Vec.len prog.functions) counts
    rows first rf0 hnv (by rw [hnv, hlen]) (by rw [hnv, hcl]) hrf0v ok1 ok2 rf hl1
  obtain ⟨hok2, hfin⟩ := final_ok _ counts rf true (by rw [hnv, hcl]) hrfl ok2 h rfl
  obtain ⟨hok1t, hR, hM, hF⟩ := hrows hok2
  subst hok1t
  have hmono := xentries_mono out.funcs (alloc.vec.Vec.len prog.functions) (by rw [hnv, hlen])
    true hok1 rfl
  refine ⟨first, rows, ho1, ?_, ?_, ?_⟩
  · rintro m fid n ⟨f, hf, hfm, args', g, u, c, hargs', hg, hc, hsite⟩
    rw [hargs] at hargs'
    cases Result.ok_injective hargs'
    obtain ⟨hcg, hcnz⟩ := hA g u c hsite
    rw [hg] at hcg
    have hrfg := hfin fid c hcg hcnz
    obtain ⟨r, hr, f', cf, hf', hcf, hxe, hxnz, hfree, hmod⟩ := hF fid c hrfg hcnz
    rw [hf] at hf'
    cases hf'
    unfold tailFuns
    rw [hcf]
    dsimp only
    rw [if_neg (by rw [hxe]; exact hxnz), hxe, rowsOf_find hr hM]
    dsimp only
    rw [if_pos (by rw [hmod, hfm])]
    rw [hfree, hc]
  · intro hcert m fid n ht
    unfold tailFuns at ht
    split at ht
    · cases ht
    rename_i cf hcf
    split at ht
    · cases ht
    rename_i hxnz
    split at ht
    · cases ht
    rename_i ρ hfind
    split at ht
    swap
    · cases ht
    rename_i hm
    cases ht
    have hp := List.find?_some hfind
    obtain ⟨r, hr, e⟩ := rowsOf_mem (List.mem_of_find?_eq_some hfind)
    subst e
    simp only [beq_iff_eq] at hp
    obtain ⟨gi, f, cf', c, hf, hcf', hc, hxe', hxnz', hmod, hfnz, hcn, hcc⟩ := hR r hr
    have hgi : gi = fid := by
      rcases Nat.lt_trichotomy gi fid with h | h | h
      · have := hmono gi fid cf' cf h hcf' hcf (by omega) hxnz
        omega
      · exact h
      · have := hmono fid gi cf cf' h hcf hcf' hxnz (by omega)
        omega
    subst hgi
    have hcnz := hcc hcert
    have hcv : c.val = rdv tail.val (first.val + 28 * r + 4) := hcn.resolve_left hcnz
    obtain ⟨g, u, hg, hsite⟩ := hB gi c hc hcnz
    exact ⟨f, hf, by rw [← hmod]; exact hm, args, g, u, c, hargs, hg, hcv, hsite⟩
  · intro r hr
    obtain ⟨gi, f, cf, c, -, hcf, -, hxe, hxnz, -⟩ := hR r hr
    exact ⟨gi, cf, hcf, hxe, by rw [hxe]; exact hxnz⟩

/-! ## `finish_checked` -/

private theorem target_of_ne {a t : Target} {b : Bool}
    (h1 : core.cmp.PartialEq.ne.trait_default BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget a t = ok b)
    (h2 : ¬ b = true) : a = t := by
  cases a <;> cases t <;> first
    | rfl
    | (exfalso
       simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant,
         BeamcCore.Opt.Target.read_discriminant] at h1
       done)
    | (exfalso
       simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant,
         BeamcCore.Opt.Target.read_discriminant] at h1
       subst h1; exact h2 rfl)
    | (exfalso
       simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget,
         BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant] at h1
       first
         | (subst h1; exact h2 (by decide))
         | (rw [← h1] at h2; exact h2 (by decide))
         | (simp_all)
         | (revert h1 h2; decide))

set_option maxHeartbeats 3000000 in
/-- `finish_checked` accepting (either build mode): `reflection_agrees` accepted the ends' tail, which
`link_reflection` linked into the returned program's `.rodata` at the export table; the returned
program has the ends' encoding's function table, for `target`. -/
theorem finish_checked_agrees {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ (out : BeamcCore.Verify.encode.CompiledProgram) (atoms : alloc.vec.Vec String)
      (tail : alloc.vec.Vec Std.U8) (lf : Bool),
      BeamcCore.Orch.reflection_agrees m out (alloc.vec.Vec.deref atoms)
        (alloc.vec.Vec.deref tail) lf c = ok true ∧ out.target = target ∧
      img.funcs = out.funcs ∧ ∃ off,
        BeamcCore.Verify.encode.verify.export_table_offset out = ok (some off) ∧
        BeamcCore.Attach.module_reflection.link_reflection out.rodata off (alloc.vec.Vec.deref tail)
          lf = ok (.Ok (), img.rodata) ∧
        out.rodata.length + 8 + (alloc.vec.Vec.deref tail).length ≤ Usize.max ∧
        img.symbols = out.symbols := by
  unfold BeamcCore.Orch.finish_checked at h
  try dsimp only at h
  obtain ⟨⟨rr, ends1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
    subst hcf'
    simp [residual_err, bind_ok] at h
  | Ok val =>
    have hcf' := Result.ok_injective ((branch_ok val).symm.trans hcf)
    subst hcf'
    obtain ⟨out, w⟩ := val
    try dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    split at h
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    rename_i hbf
    have htarget : out.target = target := target_of_ne hb hbf
    cases c
    all_goals
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r1 with
      | Err e =>
        exfalso
        have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
        subst hcf'
        simp [residual_err, bind_ok] at h
      | Ok val1 =>
        have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
        subst hcf'
        obtain ⟨sites, steps, rets⟩ := val1
        try dsimp only at h
        obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r2 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val2 =>
          have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
          subst hcf'
          obtain ⟨atoms, tail, lf⟩ := val2
          try dsimp only at h
          obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
          try dsimp only at h
          split at h
          · rename_i hb1t
            refine ⟨{ out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets },
              atoms, tail, lf, ?_, htarget, ?_⟩
            · exact hb1.trans (by rw [hb1t])
            obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h
            rename_i hl1
            obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h
            rename_i hl2
            obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h
            · rename_i off
              try dsimp only at h
              obtain ⟨⟨r3, v⟩, hlink, h⟩ := (bind_eq_ok _ _ _).mp h
              cases r3
              · have h' := Result.ok_injective h
                simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                rw [← h'.1]
                have hM : core.num.Usize.MAX.val = Usize.max := by
                  first | rfl | simp [core.num.Usize.MAX] | (simp [core.num.Usize.MAX, Usize.max]; rfl)
                have hi1v : i1.val + 8 = core.num.Usize.MAX.val := by
                  have e := UScalar.sub_equiv core.num.Usize.MAX 8#usize
                  rw [hi1] at e
                  simp at e
                  omega
                have hi4v : i4.val + out.rodata.val.length = i1.val := by
                  have e := UScalar.sub_equiv i1 (alloc.vec.Vec.len out.rodata)
                  rw [hi4] at e
                  simp [alloc.vec.Vec.len] at e
                  omega
                have hl1' : out.rodata.val.length ≤ i1.val := by
                  have : ¬ (alloc.vec.Vec.len out.rodata).val > i1.val := hl1
                  simp [alloc.vec.Vec.len] at this; omega
                have hl2' : tail.val.length ≤ i4.val := by
                  have : ¬ (alloc.vec.Vec.len tail).val > i4.val := hl2
                  simp [alloc.vec.Vec.len] at this; omega
                refine ⟨rfl, off, ho, hlink, ?_, rfl⟩
                have : (alloc.vec.Vec.deref tail).val.length = tail.val.length := by
                  rw [deref_val_orch]
                show out.rodata.length + 8 + (alloc.vec.Vec.deref tail).length ≤ Usize.max
                simp only [alloc.vec.Vec.length, Slice.length]
                omega
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
          · exfalso
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            simp at h

private theorem agrees_check {m : mach.PhysMachProgram} {out : BeamcCore.Verify.encode.CompiledProgram}
    {atoms : Slice String} {tail : Slice Std.U8} {lf c : Bool}
    (h : BeamcCore.Orch.reflection_agrees m out atoms tail lf c = ok true) :
    BeamcCore.Orch.closure_rows.check_local_funs m out tail lf c = ok true := by
  unfold BeamcCore.Orch.reflection_agrees at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  have h' := Result.ok_injective h
  simp only [Bool.and_eq_true] at h'
  rw [hb1, h'.2]

/-- **`IMAGE-FUNS`, either build mode**: the program `finish_checked` returns is `link_reflection` of
the ends' encoding's `.rodata` (`rodata0`) with a reflection tail whose local fun rows
(`table_rows`) give every closure of the Mach program, by module and function index, its free
variable count. -/
theorem finish_checked_local_funs {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ (rodata0 tail : alloc.vec.Vec Std.U8) (lf : Bool) (off first rows : Std.Usize),
      BeamcCore.Attach.module_reflection.link_reflection rodata0 off (alloc.vec.Vec.deref tail)
        lf = ok (.Ok (), img.rodata) ∧
      BeamcCore.Orch.closure_rows.table_rows (alloc.vec.Vec.deref tail) lf = ok (some (first, rows)) ∧
      ∀ mod fid n, MachClosure m target mod fid n →
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n := by
  obtain ⟨out, atoms, tail, lf, hag, htarget, hfuncs, off, -, hlink, -, -⟩ :=
    finish_checked_agrees ends e0 e1 m target c img h
  obtain ⟨first, rows, hrows, hto, -⟩ := check_local_funs_ok m out _ lf c (agrees_check hag)
  refine ⟨out.rodata, tail, lf, off, first, rows, hlink, hrows, fun mod fid n hmc => ?_⟩
  rw [hfuncs, ← deref_val_orch tail]
  exact hto mod fid n (htarget ▸ hmc)

/-- **`IMAGE-FUNS`, certified build**: as `finish_checked_local_funs`, and the rows are exactly the
Mach program's closures: by module and function index, a row's free count is a closure's, and
every closure has its row. -/
theorem finish_checked_local_funs_certified {E : Type} (ends : BeamcCore.Orch.PipelineEnds E)
    (e0 e1 : E) (m : mach.PhysMachProgram) (target : Target)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok img, e1)) :
    ∃ (rodata0 tail : alloc.vec.Vec Std.U8) (lf : Bool) (off first rows : Std.Usize),
      BeamcCore.Attach.module_reflection.link_reflection rodata0 off (alloc.vec.Vec.deref tail)
        lf = ok (.Ok (), img.rodata) ∧
      BeamcCore.Orch.closure_rows.table_rows (alloc.vec.Vec.deref tail) lf = ok (some (first, rows)) ∧
      ∀ mod fid n, tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n ↔
        MachClosure m target mod fid n := by
  obtain ⟨out, atoms, tail, lf, hag, htarget, hfuncs, off, -, hlink, -, -⟩ :=
    finish_checked_agrees ends e0 e1 m target true img h
  obtain ⟨first, rows, hrows, hto, hfrom, hfun⟩ := check_local_funs_ok m out _ lf true (agrees_check hag)
  refine ⟨out.rodata, tail, lf, off, first, rows, hlink, hrows, fun mod fid n => ?_⟩
  rw [hfuncs, ← deref_val_orch tail, ← htarget]
  exact ⟨hfrom rfl mod fid n, hto mod fid n⟩

/-! ## Reading the rows back from the linked `.rodata` -/

/-- Four bytes `fmt.bv.toLEBytes` read little-endian are `fmt`. -/
theorem rdLe32_fmt {r : List Std.U8} {p : Nat} {fmt : Std.U32}
    (hb : ∀ k, k < 4 → r[p + k]? = some ((fmt.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[k]!)) :
    rdLe32 r p = some fmt.val := by
  have hl : fmt.bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]
  obtain ⟨c0, c1, c2, c3, hL⟩ : ∃ c0 c1 c2 c3, fmt.bv.toLEBytes = [c0, c1, c2, c3] := by
    match fmt.bv.toLEBytes, hl with
    | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
  have hv : fmt.val = c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * (c3.toNat + 256 * 0))) := by
    have e1 := BeamcProofs.EncodeVerify.Exports.fromLEBytes_toNat fmt.bv.toLEBytes
    rw [BitVec.fromLEBytes_toLEBytes (by norm_num)] at e1
    simp only [BitVec.toNat_cast] at e1
    simp only [hL, List.foldr_cons, List.foldr_nil] at e1
    exact e1
  have g0 := hb 0 (by norm_num)
  have g1 := hb 1 (by norm_num)
  have g2 := hb 2 (by norm_num)
  have g3 := hb 3 (by norm_num)
  simp only [hL, List.map_cons, List.map_nil, Nat.add_zero] at g0 g1 g2 g3
  try simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at g0 g1 g2 g3
  simp only [rdLe32, g0, g1, g2, g3]
  rw [hv]
  apply congrArg some
  show c0.toNat + 256 * c1.toNat + 65536 * c2.toNat + 16777216 * c3.toNat = _
  ring

private theorem slice_eq_deref (tail : alloc.vec.Vec Std.U8) (hb : tail.val.length ≤ Usize.max) :
    Slice.from tail.val hb = alloc.vec.Vec.deref tail := rfl

/-- `tailRowsOf` on the tail `table_rows` accepted. -/
theorem tailRowsOf_eq (tail : alloc.vec.Vec Std.U8) (lf : Bool) (first rows : Std.Usize)
    (h : BeamcCore.Orch.closure_rows.table_rows (alloc.vec.Vec.deref tail) lf = ok (some (first, rows))) :
    tailRowsOf tail.val lf = some (rowsOf tail.val first.val rows.val) := by
  have hb : tail.val.length ≤ Usize.max := tail.property
  have h' : BeamcCore.Orch.closure_rows.table_rows (Slice.from tail.val hb) lf = ok (some (first, rows)) := by
    rw [slice_eq_deref]; exact h
  have hp : ∃ p : Std.Usize × Std.Usize,
      BeamcCore.Orch.closure_rows.table_rows (Slice.from tail.val hb) lf = ok (some p) := ⟨_, h'⟩
  have hch : hp.choose = (first, rows) := by
    have e := Result.ok_injective (hp.choose_spec.symm.trans h')
    simp only [Option.some.injEq] at e
    exact e
  unfold tailRowsOf
  rw [dif_pos hb, dif_pos hp, hch]

/-- `tailIndexedRowsOf` on the tail `table_rows` accepted. -/
theorem tailIndexedRowsOf_eq (tail : alloc.vec.Vec Std.U8) (lf : Bool) (first rows : Std.Usize)
    (h : BeamcCore.Orch.closure_rows.table_rows (alloc.vec.Vec.deref tail) lf = ok (some (first, rows))) :
    tailIndexedRowsOf tail.val lf =
      some ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)) := by
  have hb : tail.val.length ≤ Usize.max := tail.property
  have h' : BeamcCore.Orch.closure_rows.table_rows (Slice.from tail.val hb) lf = ok (some (first, rows)) := by
    rw [slice_eq_deref]; exact h
  have hp : ∃ p : Std.Usize × Std.Usize,
      BeamcCore.Orch.closure_rows.table_rows (Slice.from tail.val hb) lf = ok (some p) := ⟨_, h'⟩
  have hch : hp.choose = (first, rows) := by
    have e := Result.ok_injective (hp.choose_spec.symm.trans h')
    simp only [Option.some.injEq] at e
    exact e
  unfold tailIndexedRowsOf
  rw [dif_pos hb, dif_pos hp, hch]

/-- **`IMAGE-FUNS`, read from the image**: the program `finish_checked` returns has local fun rows
(`localFunRows`, read from its `.rodata`) that are the rows of the tail it linked: every Mach
closure has its row, and in the certified build the rows are exactly the closures. -/
theorem finish_checked_localFunRows {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ (tail : alloc.vec.Vec Std.U8) (first rows : Std.Usize),
      localFunRows img = some (rowsOf tail.val first.val rows.val) ∧
      (∀ mod fid n, MachClosure m target mod fid n →
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n) ∧
      (c = true → ∀ mod fid n,
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n ↔
          MachClosure m target mod fid n) := by
  obtain ⟨out, atoms, tail, lf, hag, htarget, hfuncs, off, hoff, hlink, hlen, hsym⟩ :=
    finish_checked_agrees ends e0 e1 m target c img h
  obtain ⟨first, rows, hrows, hto, hfrom, hfun⟩ := check_local_funs_ok m out _ lf c (agrees_check hag)
  refine ⟨tail, first, rows, ?_, ?_, ?_⟩
  rotate_left
  · intro mod fid n hmc
    rw [hfuncs, ← deref_val_orch tail]
    exact hto mod fid n (htarget ▸ hmc)
  · intro hc mod fid n
    rw [hfuncs, ← deref_val_orch tail, ← htarget]
    exact ⟨hfrom hc mod fid n, hto mod fid n⟩
  -- the export table of `img`
  obtain ⟨o, w, x, hv, off', tail', lf', ho', hlen', hlink', hsym'⟩ :=
    BeamcProofs.Top.Orch.Exports.finish_checked_link ends e0 e1 m target c img h
  obtain ⟨a, b, ee, hm⟩ := BeamcProofs.Top.Orch.Exports.layout_meta m o w x hv
  have hce := BeamcProofs.Top.Orch.Exports.meta_check_exports m o a b ee hm
  obtain ⟨ab, ht, -⟩ := BeamcProofs.Top.Orch.Exports.check_exports_ok m o ee hce
  obtain ⟨_, _, hrlen', _, _⟩ := BeamcProofs.Top.ReflectionAttach.link_reflection_ok hlen' hlink'
  have hlo : o.rodata.val.length ≤ img.rodata.val.length := by
    have e1 : img.rodata.length = img.rodata.val.length := rfl
    have e2 : o.rodata.length = o.rodata.val.length := rfl
    omega
  have ht' := BeamcProofs.Top.Orch.Exports.table_mono hsym' hlo _ _ ht
  have hex : ∃ ab' : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table img beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab') :=
    ⟨ab, ht'⟩
  have hch : hex.choose = ab := by
    have e := Result.ok_injective (hex.choose_spec.symm.trans ht')
    simp only [core.result.Result.Ok.injEq] at e
    exact e
  -- `off` is that table's start
  have hoff' : BeamcCore.Verify.encode.verify.export_table_offset img = ok (some off) := by
    rw [BeamcProofs.Top.Orch.Exports.export_table_offset_congr hsym]; exact hoff
  have hoffab : off = ab.1 := BeamcProofs.Top.Orch.Exports.export_table_offset_table hoff' ht'
  -- the link
  obtain ⟨-, hin, hrlen, -, -, htail, fmt, hbytes, hf1, hf2, hf3, -⟩ :=
    BeamcProofs.Top.ReflectionAttach.link_reflection_ok hlen hlink
  have hrd : rdLe32 img.rodata.val (ab.1.val + 4) = some fmt.val := by
    rw [← hoffab]; exact rdLe32_fmt hbytes
  have hdrop : img.rodata.val.drop (ab.1.val + (fmt.val % 2 ^ 31 - fmt.val % 8)) = tail.val := by
    rw [hf3, ← hoffab]
    have hle : off.val ≤ out.rodata.length + (8 - out.rodata.length % 8) % 8 := by omega
    rw [show off.val + (out.rodata.length + (8 - out.rodata.length % 8) % 8 - off.val) =
      out.rodata.length + (8 - out.rodata.length % 8) % 8 by omega]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, htail j, deref_val_orch]
  have hlf : decide (fmt.val % 8 = 1) = lf := by
    rw [hf2]; cases lf <;> simp
  unfold localFunRows
  rw [dif_pos hex, hch, hrd]
  dsimp only
  rw [if_pos hf1, hdrop, hlf]
  exact tailRowsOf_eq tail lf first rows hrows


/-! ## The FunT keys of the Mach program's functions (IMAGE-FUNS) -/

/-- `fun_keys`: the `(module atom, FuncId)` of each Mach function, in order. -/
theorem fun_keys_val (prog : mach.PhysMachProgram) (keys : alloc.vec.Vec (Std.U32 × Std.U32))
    (h : BeamcCore.Orch.fun_keys prog = ok keys) :
    keys.val = prog.functions.val.map (fun f => (f.mod_atom, f.id)) := by
  unfold BeamcCore.Orch.fun_keys BeamcCore.Orch.fun_keys_loop at h
  have key := loop_ind _ (fun (z : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      prog.functions.val.length + 1 - z.2.val)
    (fun z => z.2.val ≤ prog.functions.val.length ∧
      z.1.val = (prog.functions.val.take z.2.val).map (fun f => (f.mod_atom, f.id)))
    (fun y => y.val = prog.functions.val.map (fun f => (f.mod_atom, f.id)))
    (by
      rintro ⟨acc, g⟩ ⟨hg, hacc⟩
      dsimp only at hg hacc
      simp only [BeamcCore.Orch.fun_keys_loop.body]
      by_cases hlt : g < alloc.vec.Vec.len prog.functions
      · have hgv : g.val < prog.functions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        simp only [hlt, ↓reduceIte]
        constructor
        · intro y hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · intro x' hx
          obtain ⟨pmf, hpmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨acc1, hacc1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hg1v := add1_ok _ _ hg1
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have hp := vidx hpmf
          have hpush := push_ok _ _ _ hacc1
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hg1v, hpush, hacc, List.take_succ, hp]
          simp
      · have hge : prog.functions.val.length ≤ g.val := by
          have : ¬ g.val < prog.functions.val.length := fun c => hlt (by simpa [alloc.vec.Vec.len] using c)
          omega
        simp only [hlt, ↓reduceIte]
        constructor
        · intro y hy
          have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          rw [hacc, List.take_of_length_le hge]
        · intro x' hx
          cases Result.ok_injective hx)
    (alloc.vec.Vec.with_capacity _ _, 0#usize) keys
    ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩ h
  exact key

theorem linked_xentries_mono (v : alloc.vec.Vec BeamcCore.Verify.encode.CompiledFunc) (n : Std.Usize)
    (hn : n.val = v.val.length) (okf : Bool)
    (h : BeamcCore.Orch.closure_rows.check_linked_indices_loop0 v n true 0#u32 0#usize = ok okf)
    (hok : okf = true) :
    ∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j → v.val[i]? = some ci →
      v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 → ci.xentry.val < cj.xentry.val := by
  unfold BeamcCore.Orch.closure_rows.check_linked_indices_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.U32 × Std.Usize) => n.val + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ n.val ∧ (z.1 = true →
      (∀ (i : Nat) (ci : BeamcCore.Verify.encode.CompiledFunc), i < z.2.2.val → v.val[i]? = some ci →
        ci.xentry.val ≤ z.2.1.val) ∧
      (∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j → j < z.2.2.val →
        v.val[i]? = some ci → v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 →
        ci.xentry.val < cj.xentry.val)))
    (fun y => y = true → ∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j →
      v.val[i]? = some ci → v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 →
      ci.xentry.val < cj.xentry.val)
    ?_ (true, 0#u32, 0#usize) okf ⟨by simp, fun _ => ⟨fun i _ h => by simp at h, fun i j _ _ _ h => by simp at h⟩⟩ h hok
  rintro ⟨o, prev, g⟩ ⟨hg, hI⟩
  dsimp only at hg hI
  simp only [BeamcCore.Orch.closure_rows.check_linked_indices_loop0.body]
  constructor
  · intro y hy
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro ho i j ci cj hij hi hj
      have hge : n.val ≤ g.val := by have : ¬ g.val < n.val := hlt; omega
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact (hI ho).2 i j ci cj hij (by omega) hi hj
  · intro x' hx
    by_cases hlt : g < n
    · simp only [hlt, ↓reduceIte] at hx
      have hgv : g.val < n.val := hlt
      obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hcf' := vidx hcf
      obtain ⟨⟨o2, p2⟩, hp, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hg1v := add1_ok _ _ hg1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, fun ho => ?_⟩, by omega⟩
      split at hp
      · rename_i hnz
        have hp' := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
        obtain ⟨ho, hlt2⟩ := ho
        have hlt2' : prev.val < cf.xentry.val := hlt2
        obtain ⟨h1, h2⟩ := hI ho
        refine ⟨fun i ci hi hci => ?_, fun i j ci cj hij hj hci hcj _ hnzj => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < g.val + 1 by omega) with hi' | hi'
          · have := h1 i ci hi' hci; omega
          · subst hi'; rw [hcf'] at hci; cases hci; exact le_refl _
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < g.val + 1 by omega) with hj' | hj'
          · exact h2 i j ci cj hij hj' hci hcj ‹_› hnzj
          · subst hj'; rw [hcf'] at hcj; cases hcj
            have := h1 i ci hij hci; omega
      · rename_i hz
        have hp' := Result.ok_injective hp
        simp only [Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        have hz' : cf.xentry.val = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
          rw [hz]; rfl
        obtain ⟨h1, h2⟩ := hI ho
        refine ⟨fun i ci hi hci => ?_, fun i j ci cj hij hj hci hcj _ hnzj => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < g.val + 1 by omega) with hi' | hi'
          · exact h1 i ci hi' hci
          · subst hi'; rw [hcf'] at hci; cases hci; omega
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < g.val + 1 by omega) with hj' | hj'
          · exact h2 i j ci cj hij hj' hci hcj ‹_› hnzj
          · subst hj'; rw [hcf'] at hcj; cases hcj; exact absurd hz' hnzj
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-- The seek loop of `check_linked_indices`: from `g`, the first function at or after `g` whose
x-entry is not below `x` (or `n`). -/
theorem linked_seek (v : alloc.vec.Vec BeamcCore.Verify.encode.CompiledFunc) (n : Std.Usize)
    (hn : n.val = v.val.length) (x : Std.U32) (g g1 : Std.Usize) (hg : g.val ≤ n.val)
    (h : BeamcCore.Orch.closure_rows.check_linked_indices_loop1_loop0 v n g x true = ok g1) :
    g.val ≤ g1.val ∧ g1.val ≤ n.val ∧
      (∀ j (cj : BeamcCore.Verify.encode.CompiledFunc), g.val ≤ j → j < g1.val → v.val[j]? = some cj →
        cj.xentry.val < x.val) ∧
      (∀ c : BeamcCore.Verify.encode.CompiledFunc, v.val[g1.val]? = some c → x.val ≤ c.xentry.val) := by
  unfold BeamcCore.Orch.closure_rows.check_linked_indices_loop1_loop0 at h
  refine loop_ind _ (fun (z : Std.Usize × Bool) => 2 * (n.val + 1 - z.1.val) + (if z.2 then 1 else 0))
    (fun z => g.val ≤ z.1.val ∧ z.1.val ≤ n.val ∧
      (∀ j (cj : BeamcCore.Verify.encode.CompiledFunc), g.val ≤ j → j < z.1.val → v.val[j]? = some cj →
        cj.xentry.val < x.val) ∧
      (z.2 = false → ∀ c : BeamcCore.Verify.encode.CompiledFunc, v.val[z.1.val]? = some c →
        x.val ≤ c.xentry.val))
    (fun y => g.val ≤ y.val ∧ y.val ≤ n.val ∧
      (∀ j (cj : BeamcCore.Verify.encode.CompiledFunc), g.val ≤ j → j < y.val → v.val[j]? = some cj →
        cj.xentry.val < x.val) ∧
      (∀ c : BeamcCore.Verify.encode.CompiledFunc, v.val[y.val]? = some c → x.val ≤ c.xentry.val))
    ?_ (g, true) g1 ⟨le_refl _, hg, fun j _ h1 h2 => by dsimp only at h2; omega, fun e => by cases e⟩ h
  rintro ⟨gg, sk⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [BeamcCore.Orch.closure_rows.check_linked_indices_loop1_loop0.body]
  cases sk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact ⟨h1, h2, h3, h4 rfl⟩
    · intro x' hx; cases Result.ok_injective hx
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨cf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · cases Result.ok_injective hy
      · cases Result.ok_injective hy
    · intro x' hx
      by_cases hlt : gg < n
      · have hltv : gg.val < n.val := hlt
        simp only [hlt, ↓reduceIte] at hx
        obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hcf' := vidx hcf
        by_cases hlx : cf.xentry < x
        · simp only [hlx, ↓reduceIte] at hx
          obtain ⟨g2, hg2, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hg2v := add1_ok _ _ hg2
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          rw [← hx']
          dsimp only
          refine ⟨⟨by omega, by omega, fun j cj hj1 hj2 hj => ?_, fun e => by cases e⟩, by simp; omega⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < gg.val + 1 by omega) with hlt' | heq
          · exact h3 j cj hj1 hlt' hj
          · subst heq; rw [hcf'] at hj; cases hj; exact hlx
        · simp only [hlx, ↓reduceIte] at hx
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          rw [← hx']
          dsimp only
          refine ⟨⟨h1, h2, h3, fun _ c hc => ?_⟩, by simp⟩
          rw [hcf'] at hc; cases hc
          have : ¬ cf.xentry.val < x.val := hlx
          omega
      · simp only [hlt, ↓reduceIte] at hx
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        rw [← hx']
        dsimp only
        refine ⟨⟨h1, h2, h3, fun _ c hc => ?_⟩, by simp⟩
        have hge : v.val.length ≤ gg.val := by
          have : ¬ gg.val < n.val := hlt
          omega
        rw [List.getElem?_eq_none hge] at hc; cases hc

/-- What `check_linked_indices` establishes for the row at byte `first + 28 r` of `t`: the function
whose x-entry is the row's has the row's FunT index (`+ 20`) and free count (`+ 4`) as its
`fun_index` / `fun_free` entries, both not `NO_FUN_INDEX`; and every earlier row has a smaller
x-entry (the rows' x-entries strictly increase, so the row is the first with its x-entry). -/
def RowLinked (funcs : List BeamcCore.Verify.encode.CompiledFunc) (fi ff : List Std.U32)
    (t : List Std.U8) (first r : Nat) : Prop :=
  (∀ r' < r, rdv t (first + 28 * r') < rdv t (first + 28 * r)) ∧
  ∀ (g : Nat) (c : BeamcCore.Verify.encode.CompiledFunc), funcs[g]? = some c →
    c.xentry.val = rdv t (first + 28 * r) →
    (∃ i, fi[g]? = some i ∧ i ≠ BeamcCore.Orch.ssa.program.NO_FUN_INDEX ∧
        i.val = rdv t (first + 28 * r + 20)) ∧
      (∃ f, ff[g]? = some f ∧ f ≠ BeamcCore.Orch.ssa.program.NO_FUN_INDEX ∧
        f.val = rdv t (first + 28 * r + 4))

private theorem index_ok_true {s : Slice Std.U32} {g : Std.Usize} {v : Std.U32}
    (h : BeamcCore.Orch.closure_rows.index_ok s g v = ok true) :
    ∃ i, s.val[g.val]? = some i ∧ i ≠ BeamcCore.Orch.ssa.program.NO_FUN_INDEX ∧ i = v := by
  unfold BeamcCore.Orch.closure_rows.index_ok at h
  by_cases hg : g < Slice.len s
  · simp only [hg, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, e⟩ := orch_slice_index_ok hi
    have h' := Result.ok_injective h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h'
    exact ⟨i, by rw [e]; exact List.getElem?_eq_getElem hl, h'.1, h'.2⟩
  · simp only [hg, ↓reduceIte] at h
    cases Result.ok_injective h

private theorem free_ok_true {s : Slice Std.U32} {g : Std.Usize} {v : Std.U32}
    (h : BeamcCore.Orch.closure_rows.free_ok s g v = ok true) :
    ∃ i, s.val[g.val]? = some i ∧ i ≠ BeamcCore.Orch.ssa.program.NO_FUN_INDEX ∧ i = v := by
  unfold BeamcCore.Orch.closure_rows.free_ok at h
  by_cases hg : g < Slice.len s
  · simp only [hg, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, e⟩ := orch_slice_index_ok hi
    have h' := Result.ok_injective h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h'
    exact ⟨i, by rw [e]; exact List.getElem?_eq_getElem hl, h'.1, h'.2⟩
  · simp only [hg, ↓reduceIte] at h
    cases Result.ok_injective h


/-- The row pass of `check_linked_indices` ending `true`: every row is `RowLinked`, given that the
non-zero x-entries of the functions strictly increase. -/
theorem linked_rows_ok (v : alloc.vec.Vec BeamcCore.Verify.encode.CompiledFunc) (n : Std.Usize)
    (hn : n.val = v.val.length) (fi ff : Slice Std.U32) (tail : Slice Std.U8) (first rows : Std.Usize)
    (ok1 : Bool)
    (mono : ok1 = true → ∀ (i j : Nat) (ci cj : BeamcCore.Verify.encode.CompiledFunc), i < j →
      v.val[i]? = some ci → v.val[j]? = some cj → ci.xentry.val ≠ 0 → cj.xentry.val ≠ 0 →
      ci.xentry.val < cj.xentry.val)
    (h : BeamcCore.Orch.closure_rows.check_linked_indices_loop1 v fi ff tail first rows n ok1 0#u32
      0#usize 0#usize = ok true) :
    ∀ r < rows.val, RowLinked v.val fi.val ff.val tail.val first.val r := by
  unfold BeamcCore.Orch.closure_rows.check_linked_indices_loop1 at h
  refine loop_ind _ (fun (z : Bool × Std.U32 × Std.Usize × Std.Usize) => rows.val + 1 - z.2.2.2.val)
    (fun z => z.2.2.2.val ≤ rows.val ∧ z.2.2.1.val ≤ n.val ∧
      (z.1 = true → ok1 = true ∧ (∀ r < z.2.2.2.val, RowLinked v.val fi.val ff.val tail.val first.val r) ∧
        (∀ j (cj : BeamcCore.Verify.encode.CompiledFunc), j < z.2.2.1.val → v.val[j]? = some cj →
          cj.xentry.val < z.2.1.val) ∧
        ∀ r' < z.2.2.2.val, rdv tail.val (first.val + 28 * r') ≤ z.2.1.val))
    (fun y => y = true → ∀ r < rows.val, RowLinked v.val fi.val ff.val tail.val first.val r)
    ?_ _ true ⟨by simp, by simp, fun e => ⟨e, fun r hr => by simp at hr, fun j _ hj => by simp at hj, fun r hr => by simp at hr⟩⟩ h rfl
  rintro ⟨o, last, g, r⟩ ⟨hr, hg, hI⟩
  dsimp only at hr hg hI
  simp only [BeamcCore.Orch.closure_rows.check_linked_indices_loop1.body]
  by_cases hlt : r < rows
  · have hrv : r.val < rows.val := hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy1⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy2⟩ := (bind_eq_ok _ _ _).mp hy1
      obtain ⟨_, -, hy3⟩ := (bind_eq_ok _ _ _).mp hy2
      obtain ⟨_, -, hy4⟩ := (bind_eq_ok _ _ _).mp hy3
      obtain ⟨_, -, hy5⟩ := (bind_eq_ok _ _ _).mp hy4
      obtain ⟨_, -, hy6⟩ := (bind_eq_ok _ _ _).mp hy5
      cases Result.ok_injective hy6
    · intro x' hx0
      obtain ⟨i, hi, hx1⟩ := (bind_eq_ok _ _ _).mp hx0
      obtain ⟨at_, hat, hx2⟩ := (bind_eq_ok _ _ _).mp hx1
      obtain ⟨x, hxr, hx3⟩ := (bind_eq_ok _ _ _).mp hx2
      obtain ⟨g1, hg1, hx4⟩ := (bind_eq_ok _ _ _).mp hx3
      obtain ⟨o2, hst, hx5⟩ := (bind_eq_ok _ _ _).mp hx4
      obtain ⟨r1, hr1, hx6⟩ := (bind_eq_ok _ _ _).mp hx5
      have hr1v := add1_ok _ _ hr1
      have hiv := mul_val hi
      have hatv := add_val hat
      have hxv : x.val = rdv tail.val (first.val + 28 * r.val) := by
        rw [rd32_val hxr, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
      obtain ⟨sk1, sk2, sk3, sk4⟩ := linked_seek v n hn x g g1 hg hg1
      have hx' := Result.ok_injective hx6
      simp only [cont.injEq] at hx'
      rw [← hx']
      dsimp only
      refine ⟨⟨by omega, sk2, fun ho => ?_⟩, by omega⟩
      -- `o2 = true`: the row passes and the earlier rows held
      have pass : o = true ∧ last.val < x.val ∧
          (∀ c : BeamcCore.Verify.encode.CompiledFunc, v.val[g1.val]? = some c → c.xentry = x →
            ∃ i20 i4, rdv tail.val (first.val + 28 * r.val + 20) = i20.val ∧
              rdv tail.val (first.val + 28 * r.val + 4) = i4.val ∧
              BeamcCore.Orch.closure_rows.index_ok fi g1 i20 = ok true ∧
              BeamcCore.Orch.closure_rows.free_ok ff g1 i4 = ok true) := by
        subst ho
        split at hst
        · rename_i hgn
          obtain ⟨cf, hcf, hst⟩ := (bind_eq_ok _ _ _).mp hst
          have hcf' := vidx hcf
          split at hst
          · rename_i hcx
            obtain ⟨p20, hp20, hst⟩ := (bind_eq_ok _ _ _).mp hst
            obtain ⟨i20, hi20, hst⟩ := (bind_eq_ok _ _ _).mp hst
            obtain ⟨b, hb, hst⟩ := (bind_eq_ok _ _ _).mp hst
            obtain ⟨p4, hp4, hst⟩ := (bind_eq_ok _ _ _).mp hst
            obtain ⟨i4, hi4, hst⟩ := (bind_eq_ok _ _ _).mp hst
            obtain ⟨b1, hb1, hst⟩ := (bind_eq_ok _ _ _).mp hst
            have e := Result.ok_injective hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at e
            obtain ⟨⟨⟨eo, elt⟩, eb⟩, eb1⟩ := e
            refine ⟨eo, elt, fun c hc _ => ⟨i20, i4, ?_, ?_, eb ▸ hb, eb1 ▸ hb1⟩⟩
            · rw [rd32_val hi20, add_val hp20, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
            · rw [rd32_val hi4, add_val hp4, hatv, hiv]; simp [BeamcCore.Orch.closure_rows.ROW]
          · rename_i hcx
            have e := Result.ok_injective hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at e
            refine ⟨e.1, e.2, fun c hc hce => ?_⟩
            rw [hcf'] at hc; cases hc; exact absurd hce hcx
        · rename_i hgn
          have e := Result.ok_injective hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at e
          refine ⟨e.1, e.2, fun c hc _ => ?_⟩
          have : n.val ≤ g1.val := by have : ¬ g1.val < n.val := hgn; omega
          rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      obtain ⟨ho1, hlx, hrow⟩ := pass
      obtain ⟨hok1, hprev, hbelow, hle⟩ := hI ho1
      refine ⟨hok1, fun r' hr' => ?_, fun j cj hj hcj => ?_, fun r' hr' => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r.val + 1 by omega) with hlt' | heq
        · exact hprev r' hlt'
        · subst heq
          refine ⟨fun r'' hr'' => ?_, ?_⟩
          · have := hle r'' hr''; rw [← hxv]; omega
          intro g' c hc hcx
          rw [← hxv] at hcx
          have hxnz : c.xentry.val ≠ 0 := by rw [hcx]; omega
          -- the function is `g1`
          have hgg : g' = g1.val := by
            rcases Nat.lt_trichotomy g' g1.val with hl | he | hgt
            · by_cases hlg : g' < g.val
              · have := hbelow g' c hlg hc; omega
              · have := sk3 g' c (by omega) hl hc; omega
            · exact he
            · have hg1l : g1.val < v.val.length := by
                have := (List.getElem?_eq_some_iff.mp hc).1; omega
              obtain ⟨c1, hc1⟩ : ∃ c1, v.val[g1.val]? = some c1 :=
                ⟨_, List.getElem?_eq_getElem hg1l⟩
              have hge := sk4 c1 hc1
              have := mono hok1 g1.val g' c1 c hgt hc1 hc (by omega) hxnz
              omega
          subst hgg
          obtain ⟨i20, i4, e20, e4, hb, hb1⟩ := hrow c hc (UScalar.eq_of_val_eq hcx)
          obtain ⟨ia, ha, hna, hia⟩ := index_ok_true hb
          obtain ⟨fa, hfa, hnf, hfa'⟩ := free_ok_true hb1
          exact ⟨⟨ia, ha, hna, by rw [hia, e20]⟩, ⟨fa, hfa, hnf, by rw [hfa', e4]⟩⟩
      · by_cases hjg : j < g.val
        · have := hbelow j cj hjg hcj; omega
        · exact sk3 j cj (by omega) hj hcj
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r.val + 1 by omega) with hlt' | heq
        · have := hle r' hlt'; omega
        · subst heq; exact le_of_eq hxv.symm
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro ho r' hr'
      have : rows.val ≤ r.val := by have : ¬ r.val < rows.val := hlt; omega
      exact (hI ho).2.1 r' (by omega)
    · intro x' hx; cases Result.ok_injective hx


/-- `meta.table` of the export table succeeding: `export_table_offset` finds the same symbol, at the
range's start. -/
theorem export_offset_of_table {out : BeamcCore.Verify.encode.CompiledProgram} {a b : Std.Usize}
    (ht : BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (a, b))) :
    BeamcCore.Verify.encode.verify.export_table_offset out = ok (some a) := by
  have keep := ht
  unfold BeamcCore.Verify.encode.verify.meta.table at ht
  unfold BeamcCore.Verify.encode.verify.export_table_offset
  obtain ⟨i, hi, ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hi, bind_ok]
  by_cases hil : i = alloc.vec.Vec.len out.symbols
  · rw [if_pos hil] at ht
    obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
  · rw [if_neg hil] at ht
    obtain ⟨s, hs, ht⟩ := (bind_eq_ok _ _ _).mp ht
    have hlt := vidx_lt hs
    have hlt' : i < alloc.vec.Vec.len out.symbols := by
      show i.val < (alloc.vec.Vec.len out.symbols).val
      simpa [alloc.vec.Vec.len] using hlt
    simp only [hlt', ↓reduceIte, hs, bind_ok]
    obtain ⟨a1, ha1, ht⟩ := (bind_eq_ok _ _ _).mp ht
    have := BeamcProofs.Top.Orch.Exports.export_table_offset_table (out := out) (off := a1)
      (ab := (a, b)) (by
        unfold BeamcCore.Verify.encode.verify.export_table_offset
        rw [hi, bind_ok, if_pos hlt', hs, bind_ok, ha1, bind_ok]) keep
    have e : a1 = a := this
    subst e
    rw [ha1, bind_ok]


/-- How `check_linked_indices` and `check_linked_keys_unique` read the linked tail from an image: the
export table's start, the header's format word at `+ 4`, the displacement, then the tail's rows
(`table_rows`), handed to `k`; an image without them passes (`ok true`). Both checks are this read
with their own `k` (by definition). -/
def readTail (out : BeamcCore.Verify.encode.CompiledProgram)
    (k : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool) : Result Bool := do
  let o ← BeamcCore.Orch.encode.verify.export_table_offset out
  match o with
  | none => ok true
  | some off =>
    let i := alloc.vec.Vec.len out.rodata
    if off > i
    then ok true
    else
      let i1 := alloc.vec.Vec.len out.rodata
      let i2 ← i1 - off
      if i2 < 8#usize
      then ok true
      else
        let s := alloc.vec.Vec.deref out.rodata
        let i3 ← off + 4#usize
        let fmt ← BeamcCore.Orch.closure_rows.rd32 s i3
        let i4 ← fmt >>> 31#i32
        if i4 = 0#u32
        then ok true
        else
          let i5 ← lift (fmt &&& 2147483647#u32)
          let i6 ← lift (UScalar.cast .Usize i5)
          let i7 ← fmt % 8#u32
          let i8 ← lift (UScalar.cast .Usize i7)
          let disp ← i6 - i8
          let i9 := alloc.vec.Vec.len out.rodata
          let i10 ← i9 - off
          if disp > i10
          then ok true
          else
            let i11 ← off + disp
            let tail ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                out.rodata { start := i11 }
            let o1 ← BeamcCore.Orch.closure_rows.table_rows tail (i7 = 1#u32)
            match o1 with
            | none => ok true
            | some p =>
              let (first, rows) := p
              k tail first rows

/-- **(IMAGE-FUNS, rodata reading; E1)** The linked local fun rows `localFunIndexedRows` reads from a
`finish_checked` image are the rows of the tail it linked, with their FunT indices, and they are the
rows a check that reads the tail walks (`readTail`): what it returns `true` on is its own test of
that tail and those rows. Every row's x-entry is a function's (`check_local_funs`). -/
theorem finish_checked_read_tail {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ (tail : alloc.vec.Vec Std.U8) (first rows : Std.Usize),
      localFunIndexedRows img =
        some ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)) ∧
      (∀ mod fid n, MachClosure m target mod fid n →
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n) ∧
      (c = true → ∀ mod fid n,
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n ↔
          MachClosure m target mod fid n) ∧
      (∀ r < rows.val, ∃ (g : Nat) (cf : BeamcCore.Verify.encode.CompiledFunc),
        img.funcs.val[g]? = some cf ∧ cf.xentry.val = rdv tail.val (first.val + 28 * r) ∧
          cf.xentry.val ≠ 0) ∧
      (∀ k : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool, readTail img k = ok true →
        k (alloc.vec.Vec.deref tail) first rows = ok true) := by
  obtain ⟨out, atoms, tail, lf, hag, htarget, hfuncs, off, hoff, hlink, hlen, hsym⟩ :=
    finish_checked_agrees ends e0 e1 m target c img h
  obtain ⟨first, rows, hrows, hto, hfrom, hfun⟩ := check_local_funs_ok m out _ lf c (agrees_check hag)
  -- the export table of `img`
  obtain ⟨o, w, x, hv, off', tail', lf', ho', hlen', hlink', hsym'⟩ :=
    BeamcProofs.Top.Orch.Exports.finish_checked_link ends e0 e1 m target c img h
  obtain ⟨a, b, ee, hm⟩ := BeamcProofs.Top.Orch.Exports.layout_meta m o w x hv
  have hce := BeamcProofs.Top.Orch.Exports.meta_check_exports m o a b ee hm
  obtain ⟨ab, ht, -⟩ := BeamcProofs.Top.Orch.Exports.check_exports_ok m o ee hce
  obtain ⟨_, _, hrlen', _, _⟩ := BeamcProofs.Top.ReflectionAttach.link_reflection_ok hlen' hlink'
  have hlo : o.rodata.val.length ≤ img.rodata.val.length := by
    have e1 : img.rodata.length = img.rodata.val.length := rfl
    have e2 : o.rodata.length = o.rodata.val.length := rfl
    omega
  have ht' := BeamcProofs.Top.Orch.Exports.table_mono hsym' hlo _ _ ht
  have hex : ∃ ab' : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table img beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab') :=
    ⟨ab, ht'⟩
  have hch : hex.choose = ab := by
    have e := Result.ok_injective (hex.choose_spec.symm.trans ht')
    simp only [core.result.Result.Ok.injEq] at e
    exact e
  -- `off` is that table's start
  have hoff' : BeamcCore.Verify.encode.verify.export_table_offset img = ok (some off) := by
    rw [BeamcProofs.Top.Orch.Exports.export_table_offset_congr hsym]; exact hoff
  have hoffab : off = ab.1 := BeamcProofs.Top.Orch.Exports.export_table_offset_table hoff' ht'
  -- the link
  obtain ⟨-, hin, hrlen, -, -, htail, fmt, hbytes, hf1, hf2, hf3, -⟩ :=
    BeamcProofs.Top.ReflectionAttach.link_reflection_ok hlen hlink
  have hrd : rdLe32 img.rodata.val (ab.1.val + 4) = some fmt.val := by
    rw [← hoffab]; exact rdLe32_fmt hbytes
  have hdrop : img.rodata.val.drop (ab.1.val + (fmt.val % 2 ^ 31 - fmt.val % 8)) = tail.val := by
    rw [hf3, ← hoffab]
    have hle : off.val ≤ out.rodata.length + (8 - out.rodata.length % 8) % 8 := by omega
    rw [show off.val + (out.rodata.length + (8 - out.rodata.length % 8) % 8 - off.val) =
      out.rodata.length + (8 - out.rodata.length % 8) % 8 by omega]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, htail j, deref_val_orch]
  have hlf : decide (fmt.val % 8 = 1) = lf := by
    rw [hf2]; cases lf <;> simp
  have hlf : decide (fmt.val % 8 = 1) = lf := by
    rw [hf2]; cases lf <;> simp
  have hdisp : fmt.val % 2 ^ 31 - fmt.val % 8 = out.rodata.length + (8 - out.rodata.length % 8) % 8 - off.val := hf3
  have hrlenv : img.rodata.val.length = out.rodata.length + (8 - out.rodata.length % 8) % 8 + tail.val.length := by
    have : img.rodata.length = img.rodata.val.length := rfl
    have t : (alloc.vec.Vec.deref tail).length = tail.val.length := by simp [Slice.length]
    rw [← this, hrlen, t]
  refine ⟨tail, first, rows, ?_, ?_, ?_, ?_, ?_⟩
  · -- the indexed rows, read as `localFunRows` reads them
    unfold localFunIndexedRows
    rw [dif_pos hex, hch, hrd]
    dsimp only
    rw [if_pos hf1, hdrop, hlf]
    exact tailIndexedRowsOf_eq tail lf first rows hrows
  · intro mod fid n hmc
    rw [hfuncs, ← deref_val_orch tail]
    exact hto mod fid n (htarget ▸ hmc)
  · intro hc mod fid n
    rw [hfuncs, ← deref_val_orch tail, ← htarget]
    exact ⟨hfrom hc mod fid n, hto mod fid n⟩
  · intro r hr
    rw [hfuncs, ← deref_val_orch tail]
    exact hfun r hr
  · -- `readTail` reads the same tail, first and rows
    intro k hcheck
    unfold readTail at hcheck
    have hoffO : BeamcCore.Orch.encode.verify.export_table_offset img = ok (some off) := hoff'
    rw [hoffO, bind_ok] at hcheck
    dsimp only at hcheck
    have lenv : (alloc.vec.Vec.len img.rodata).val = img.rodata.val.length := by simp [alloc.vec.Vec.len]
    have offIn : ¬ off > alloc.vec.Vec.len img.rodata := by
      intro gt
      have : (alloc.vec.Vec.len img.rodata).val < off.val := gt
      omega
    rw [if_neg offIn] at hcheck
    obtain ⟨i2, hi2, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i2v := sub_val hi2
    have notShort : ¬ i2 < 8#usize := by
      intro lt
      have : i2.val < 8 := lt
      omega
    rw [if_neg notShort] at hcheck
    obtain ⟨i3, hi3, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i3v := add_val hi3
    obtain ⟨fmt', hfmt', hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have fmtEq : fmt' = fmt := by
      apply UScalar.eq_of_val_eq
      rw [rd32_val hfmt', BeamcProofs.Ssa.deref_val, i3v]
      have : (4#usize : Std.Usize).val = 4 := rfl
      rw [this, hoffab]
      simp [rdv, hrd]
    subst fmtEq
    -- `fmt >>> 31` is the reflection flag, set
    obtain ⟨i4, hi4, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i4v : i4.val = fmt'.val / 2 ^ 31 := by
      have sp := UScalar.ShiftRight_IScalar_spec fmt' (31#i32) (by decide) (by decide)
      rw [hi4] at sp
      simp only [Aeneas.Std.WP.spec_ok] at sp
      rw [sp.1, Nat.shiftRight_eq_div_pow]
      rfl
    have i4ne : ¬ i4 = 0#u32 := by
      intro e
      have : i4.val = 0 := by rw [e]; rfl
      omega
    rw [if_neg i4ne] at hcheck
    -- `fmt &&& 0x7fffffff` and `fmt % 8`: the displacement
    obtain ⟨i5, hi5, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    simp only [lift] at hi5
    obtain rfl := (Result.ok_injective hi5).symm
    obtain ⟨i6, hi6, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    simp only [lift] at hi6
    obtain rfl := (Result.ok_injective hi6).symm
    obtain ⟨i7, hi7, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i7v : i7.val = fmt'.val % 8 := by
      have sp := UScalar.rem_spec fmt' (y := 8#u32) (by decide)
      rw [hi7] at sp
      simp only [Aeneas.Std.WP.spec_ok] at sp
      rw [sp]; rfl
    obtain ⟨i8, hi8, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    simp only [lift] at hi8
    obtain rfl := (Result.ok_injective hi8).symm
    obtain ⟨disp, hdispRun, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have andv : (fmt' &&& 2147483647#u32).val = fmt'.val % 2 ^ 31 := by
      have e : (fmt' &&& 2147483647#u32).val = fmt'.val &&& (2147483647#u32 : Std.U32).val := by
        simp [UScalar.val_and]
      rw [e]
      have c : (2147483647#u32 : Std.U32).val = 2 ^ 31 - 1 := rfl
      rw [c, Nat.and_two_pow_sub_one_eq_mod]
    have dispv : disp.val = fmt'.val % 2 ^ 31 - fmt'.val % 8 := by
      have := sub_val hdispRun
      rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq, andv, i7v] at this
      omega
    obtain ⟨i10, hi10, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i10v := sub_val hi10
    have dispIn : ¬ disp > i10 := by
      intro gt
      have : i10.val < disp.val := gt
      omega
    rw [if_neg dispIn] at hcheck
    obtain ⟨i11, hi11, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have i11v := add_val hi11
    -- the tail slice
    obtain ⟨tl, htl, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have tlEq : tl = alloc.vec.Vec.deref tail := by
      have sp := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := i11 } img.rodata.slice (by
          show i11.val ≤ img.rodata.slice.length
          have : img.rodata.slice.length = img.rodata.val.length := rfl
          omega)
      simp only [alloc.vec.Vec.index] at htl
      rw [show core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i11 } img.rodata.slice = ok tl from htl]
        at sp
      simp only [Aeneas.Std.WP.spec_ok] at sp
      apply Slice.ext
      rw [sp.1, deref_val_orch]
      have startEq : i11.val = ab.1.val + (fmt'.val % 2 ^ 31 - fmt'.val % 8) := by
        rw [i11v, dispv, hoffab]
      show img.rodata.val.drop i11.val = tail.val
      rw [startEq]
      exact hdrop
    subst tlEq
    have lfEq : decide (i7 = 1#u32) = lf := by
      rw [← hlf]
      have : (i7 = 1#u32) ↔ (fmt'.val % 8 = 1) := by
        constructor
        · intro e; rw [← i7v, e]; rfl
        · intro e; apply UScalar.eq_of_val_eq; rw [i7v, e]; rfl
      simp [this]
    obtain ⟨o1, ho1, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
    have ho1' : o1 = some (first, rows) := by
      have : BeamcCore.Orch.closure_rows.table_rows (alloc.vec.Vec.deref tail) (decide (i7 = 1#u32)) =
          ok (some (first, rows)) := by rw [lfEq]; exact hrows
      exact Result.ok_injective (ho1.symm.trans this)
    subst ho1'
    exact hcheck

/-- **(IMAGE-FUNS, rodata reading; E1)** `finish_checked_read_tail` at `check_linked_indices`: when that
check returns `true` on the image, every linked row is `RowLinked`. Interface fixed with E1; the proof
is E1's (`linked_rows_ok`, `export_offset_of_table`, and `finish_checked_localFunRows`'s reading of the
tail). -/
theorem finish_checked_linked_rows {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ (tail : alloc.vec.Vec Std.U8) (first rows : Std.Usize),
      localFunIndexedRows img =
        some ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)) ∧
      (∀ mod fid n, MachClosure m target mod fid n →
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n) ∧
      (c = true → ∀ mod fid n,
        tailFuns img.funcs.val (rowsOf tail.val first.val rows.val) mod fid = some n ↔
          MachClosure m target mod fid n) ∧
      (∀ fi ff : Slice Std.U32,
        BeamcCore.Orch.closure_rows.check_linked_indices img fi ff = ok true →
        ∀ r < rows.val, RowLinked img.funcs.val fi.val ff.val tail.val first.val r) := by
  obtain ⟨tail, first, rows, hL, hto, hiff, -, read⟩ := finish_checked_read_tail ends e0 e1 m target c img h
  refine ⟨tail, first, rows, hL, hto, hiff, fun fi ff hcheck r hr => ?_⟩
  have hcheck := read (fun tail first rows => do
      let n := alloc.vec.Vec.len img.funcs
      let ok1 ← BeamcCore.Orch.closure_rows.check_linked_indices_loop0 img.funcs n true 0#u32 0#usize
      BeamcCore.Orch.closure_rows.check_linked_indices_loop1 img.funcs fi ff tail first rows n ok1
        0#u32 0#usize 0#usize)
    (by unfold BeamcCore.Orch.closure_rows.check_linked_indices at hcheck; exact hcheck)
  dsimp only at hcheck
  obtain ⟨ok1, hok1, hcheck⟩ := (bind_eq_ok _ _ _).mp hcheck
  have nv : (alloc.vec.Vec.len img.funcs).val = img.funcs.val.length := by simp [alloc.vec.Vec.len]
  have mono := fun hok => linked_xentries_mono img.funcs _ nv ok1 hok1 hok
  have rowsOk := linked_rows_ok img.funcs _ nv fi ff _ first rows ok1 mono hcheck r hr
  simpa [deref_val_orch] using rowsOk

end BeamcProofs.Top.Orch.LocalFuns
