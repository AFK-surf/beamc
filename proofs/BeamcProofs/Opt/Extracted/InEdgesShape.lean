import BeamcProofs.Opt.Extracted.Dce
/-
  Entries of the incoming-edge table built by `opt.rewrite.in_edges`.

  Each entry `(pred, arm)` recorded for block `c` names a block `pred` whose
  terminator arm `arm` enters `c`: the jump arm of a `Jump`, the then or else
  arm of a `Branch`, or some arm of a `Switch`. Block indices fit in 32 bits,
  so the truncating cast of the source index is exact.
-/

namespace BeamcProofs.Opt.Extracted.InEdgesShape

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok vidx_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Arm `arm` of `term` enters block `c` (any arm of a `Switch`). -/
def ArmInto (term : ssa.SsaTerm) (arm : U32) (c : Nat) : Prop :=
  (∃ t args, term = .Jump t args ∧ arm = opt.ir.ARM_JUMP ∧ t.val = c) ∨
  (∃ cond yes ys no ns, term = .Branch cond yes ys no ns ∧ arm = opt.ir.ARM_THEN ∧ yes.val = c) ∨
  (∃ cond yes ys no ns, term = .Branch cond yes ys no ns ∧ arm = opt.ir.ARM_ELSE ∧ no.val = c) ∨
  (∃ v kind cases dflt args, term = .Switch v kind cases dflt args)

/-- A recorded incoming edge of `c`: its source block's arm enters `c`. -/
def Entry (blocks : List ssa.SsaBlock) (c : Nat) (e : U32 × U32) : Prop :=
  ∃ blk, blocks[e.1.val]? = some blk ∧ ArmInto blk.term e.2 c

theorem term_arms_into {term : ssa.SsaTerm} {out arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term out = ok arms) :
    ∀ a ∈ arms.val, a ∈ out.val ∨ ArmInto term a.1 a.2.val := by
  intro a mem
  cases term with
  | Jump t args =>
    simp only [opt.ir.term_arms] at run
    rw [push_ok _ _ _ run] at mem
    rcases List.mem_append.mp mem with h | h
    · exact .inl h
    · rw [List.mem_singleton] at h; subst h
      exact .inr (.inl ⟨t, args, rfl, (by simp only [opt.ir.ARM_JUMP]), rfl⟩)
  | Branch cond yes ys no ns =>
    simp only [opt.ir.term_arms] at run
    obtain ⟨mid, first, second⟩ := (bind_eq_ok _ _ _).mp run
    rw [push_ok _ _ _ second, push_ok _ _ _ first] at mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (h | h) | h
    · exact .inl h
    · subst h; exact .inr (.inr (.inl ⟨cond, yes, ys, no, ns, rfl, (by simp only [opt.ir.ARM_THEN]), rfl⟩))
    · subst h; exact .inr (.inr (.inr (.inl ⟨cond, yes, ys, no, ns, rfl, (by simp only [opt.ir.ARM_ELSE]), rfl⟩)))
  | Switch v kind cases dflt args =>
    exact .inr (.inr (.inr (.inr ⟨v, kind, cases, dflt, args, rfl⟩)))
  | _ =>
    simp only [opt.ir.term_arms] at run
    cases Result.ok_injective run
    exact .inl mem

private theorem empty_scratch {before after : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId)) before 0#usize
      (0#u32, 0#u32) = ok after) :
    after.val = [] := by
  have spec := alloc.vec.Vec.resize_spec (BuiltinClone (U32 × ssa.BlockId)) before
    0#usize (0#u32, 0#u32) rfl
  rw [run] at spec
  simpa [List.resize] using ((WP.spec_ok after).mp spec)

private abbrev Table := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))

private theorem init_empty {v : alloc.vec.Vec ssa.SsaBlock} {e out : Table} {b : Usize}
    (start : ∀ x ∈ e.val, x.val = [])
    (run : opt.rewrite.in_edges_loop0 v e b = ok out) : ∀ x ∈ out.val, x.val = [] := by
  unfold opt.rewrite.in_edges_loop0 at run
  refine loop_partial _ (fun (s : Table × Usize) => ∀ x ∈ s.1.val, x.val = [])
    (fun out => ∀ x ∈ out.val, x.val = []) ?_ (e, b) start out run
  rintro ⟨cur, i⟩ held
  constructor
  · intro y step
    simp only [opt.rewrite.in_edges_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · cases Result.ok_injective step
      exact held
  · rintro ⟨next, j⟩ step
    simp only [opt.rewrite.in_edges_loop0.body] at step
    split at step
    · obtain ⟨pushed, pushRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j', _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro x mem
      rw [push_ok _ _ _ pushRun] at mem
      rcases List.mem_append.mp mem with h | h
      · exact held x h
      · rw [List.mem_singleton] at h; subst h; rfl
    · cases Result.ok_injective step

/-- Every recorded entry of every row is an `Entry`. -/
private def Good (blocks : List ssa.SsaBlock) (e : Table) : Prop :=
  ∀ c inc, e.val[c]? = some inc → ∀ x ∈ inc.val, Entry blocks c x

private theorem cast_u32 {b : Usize} (fits : b.val < 2 ^ 32) : (UScalar.cast .U32 b).val = b.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt fits

private theorem arms_good {blocks : List ssa.SsaBlock} {e out : Table} {b : Usize}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {k : Usize} {blk : ssa.SsaBlock}
    (atB : blocks[b.val]? = some blk) (fits : b.val < 2 ^ 32)
    (into : ∀ a ∈ arms.val, ArmInto blk.term a.1 a.2.val)
    (start : Good blocks e)
    (run : opt.rewrite.in_edges_loop1_loop0 e b arms k = ok out) : Good blocks out := by
  unfold opt.rewrite.in_edges_loop1_loop0 at run
  refine loop_partial _ (fun (s : Table × Usize) => Good blocks s.1)
    (fun out => Good blocks out) ?_ (e, k) start out run
  rintro ⟨cur, i⟩ held
  constructor
  · intro y step
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact held
  · rintro ⟨next, j⟩ step
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨i1, bi⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hi, armAt⟩ := vidx_ok _ _ _ read
      have armInto : ArmInto blk.term i1 bi.val := by
        have := into _ (List.getElem_mem hi)
        rw [← armAt] at this
        exact this
      simp only [lift, bind_ok] at step
      obtain ⟨e1, update, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      split at update
      · obtain ⟨⟨row, back⟩, opened, update⟩ := (bind_eq_ok _ _ _).mp update
        obtain ⟨inside, rowAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        obtain ⟨pushed, pushRun, update⟩ := (bind_eq_ok _ _ _).mp update
        cases Result.ok_injective update
        intro c inc found x mem
        by_cases same : (UScalar.cast .Usize bi).val = c
        · subst same
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside] at found
          cases Option.some.inj found
          rw [push_ok _ _ _ pushRun] at mem
          rcases List.mem_append.mp mem with h | h
          · exact held _ _ (by rw [List.getElem?_eq_getElem inside, rowAt]) x h
          · rw [List.mem_singleton] at h; subst h
            refine ⟨blk, ?_, ?_⟩
            · simpa only [cast_u32 fits] using atB
            · have : (UScalar.cast .Usize bi).val = bi.val := by simp
              rw [this]
              exact armInto
        · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne same] at found
          exact held c inc found x mem
      · cases Result.ok_injective update
        exact held
    · cases Result.ok_injective step

theorem in_edges_entries {f : ssa.SsaFunction} {edges : Table}
    (run : opt.rewrite.in_edges f = ok edges) (fits : f.blocks.val.length < 2 ^ 32) :
    ∀ c inc, edges.val[c]? = some inc → ∀ x ∈ inc.val, Entry f.blocks.val c x := by
  simp only [opt.rewrite.in_edges] at run
  obtain ⟨e1, init, run⟩ := (bind_eq_ok _ _ _).mp run
  have empty := init_empty (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) init
  have start : Good f.blocks.val e1 := by
    intro c inc found x mem
    rw [empty inc (List.mem_of_getElem? found)] at mem
    cases mem
  unfold opt.rewrite.in_edges_loop1 at run
  refine loop_partial _ (fun (s : Table × Usize × alloc.vec.Vec (U32 × ssa.BlockId)) =>
    Good f.blocks.val s.1) (fun out => Good f.blocks.val out) ?_ _ start edges run
  rintro ⟨cur, i, arms⟩ held
  constructor
  · intro y step
    simp only [opt.rewrite.in_edges_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact held
  · rintro ⟨next, j, arms'⟩ step
    simp only [opt.rewrite.in_edges_loop1.body] at step
    split at step
    · rename_i below
      obtain ⟨scratch, cleared, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨sb, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ read
      obtain ⟨listed, enumerated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨visited, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      have eq := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at eq
      show Good _ next
      rw [← eq.1]
      have into : ∀ a ∈ listed.val, ArmInto (f.blocks.val[i.val]'hi).term a.1 a.2.val := by
        intro a mem
        rcases term_arms_into enumerated a mem with h | h
        · rw [empty_scratch cleared] at h; cases h
        · exact h
      exact arms_good (List.getElem?_eq_getElem hi) (by omega) into held visit
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.InEdgesShape
