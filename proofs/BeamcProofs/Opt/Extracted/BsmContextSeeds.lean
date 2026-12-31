import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok)
open BeamcCore.Opt.InterfProofs (update_ok)
open Specret (read_row)

abbrev Contexts := alloc.vec.Vec Bool
abbrev Incoming := alloc.vec.Vec (U32 × U32)
abbrev Predecessors := alloc.vec.Vec Incoming

theorem slice_read {α : Type} {s : Slice α} {i : Usize} {x : α}
    (read : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

/-- Origins of the optimistic context set, before eliminating parameters
with missing or unclassified incoming arguments. -/
def StartOrigin (row : ssa.SsaBlock) (slot : Nat) : Prop :=
  ∃ (position : Nat) (dsts args : Specret.Values) (exit : Option ssa.BlockId) (value : ssa.ValId),
    row.instrs.val[position]? = some (.Prim dsts .BsStartMatch args exit) ∧
      dsts.val = [value] ∧ value.val = slot

def TermParameter (f : ssa.SsaFunction) (row : ssa.SsaBlock) (slot : Nat) : Prop :=
  ∃ (position : Nat) (value : ssa.ValId), row.params.val[position]? = some value ∧ value.val = slot ∧
    f.val_types.val[slot]? = some .Term

def SeedOrigin (f : ssa.SsaFunction) (slot : Nat) : Prop :=
  ∃ b row, f.blocks.val[b]? = some row ∧
    (StartOrigin row slot ∨ (0 < b ∧ TermParameter f row slot))

def Tracks (marks : List Bool) (origin : Nat → Prop) : Prop :=
  ∀ i, marks[i]? = some true → origin i

private theorem mark_slot {prior next : Slice Bool} {slot : Usize} {origin : Nat → Prop}
    (run : Slice.update prior slot true = ok next) (before : Tracks prior.val origin)
    (added : origin slot.val) : Tracks next.val origin := by
  obtain ⟨_, set⟩ := update_ok _ _ _ _ run
  intro i marked
  by_cases same : i = slot.val
  · subst i
    exact added
  · rw [set, List.getElem?_set_ne (Ne.symm same)] at marked
    exact before i marked

private theorem mark_start {instr : ssa.SsaInstr} {prior next : Slice Bool} {origin : Nat → Prop}
    (run : opt.bsm.mark_start_destination instr prior = ok next)
    (before : Tracks prior.val origin)
    (added : ∀ dsts args exit value, instr = .Prim dsts .BsStartMatch args exit →
      dsts.val = [value] → origin value.val) :
    Tracks next.val origin := by
  unfold opt.bsm.mark_start_destination at run
  obtain ⟨o, source, updated⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    cases Result.ok_injective updated
    exact before
  | some value =>
    simp only [lift, bind_ok] at updated
    cases instr <;> simp only [opt.bsm.start_destination] at source
    all_goals try solve | cases Result.ok_injective source
    rename_i dsts op args exit
    cases op <;> simp only at source
    all_goals try solve | cases Result.ok_injective source
    split at source
    · rename_i length
      obtain ⟨got, atValue, sourceEq⟩ := (bind_eq_ok _ _ _).mp source
      have same : got = value := Option.some.inj (Result.ok_injective sourceEq)
      subst got
      have indexed := read_row atValue
      have singleton : dsts.val = [value] := by
        have one : dsts.val.length = 1 := congrArg UScalar.val length
        cases list : dsts.val with
        | nil => simp [list] at one
        | cons hd tl =>
          have tail : tl = [] := List.length_eq_zero_iff.mp (by simpa [list] using one)
          have head : hd = value := by simpa [list] using indexed
          simp [head, tail]
      exact mark_slot updated before (by rw [cast_usize]; exact added _ _ _ _ rfl singleton)
    · cases Result.ok_injective source

private theorem mark_term {types : alloc.vec.Vec ssa.ValType} {value : ssa.ValId} {prior next : Slice Bool}
    {origin : Nat → Prop} (run : opt.bsm.mark_term_parameter types.deref value prior = ok next)
    (before : Tracks prior.val origin) (added : types.val[value.val]? = some .Term → origin value.val) :
    Tracks next.val origin := by
  unfold opt.bsm.mark_term_parameter at run
  obtain ⟨b, typed, run⟩ := (bind_eq_ok _ _ _).mp run
  cases b with
  | false =>
    cases Result.ok_injective run
    exact before
  | true =>
    simp only [lift, bind_ok] at run
    simp only [opt.bsm.is_term_parameter, lift, bind_ok] at typed
    split at typed
    · obtain ⟨ty, atType, eqTerm⟩ := (bind_eq_ok _ _ _).mp typed
      cases ty <;> simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant] at eqTerm
      apply mark_slot run before
      rw [cast_usize]
      have hty := slice_read atType
      rw [cast_usize] at hty
      exact added (by simpa [alloc.vec.Vec.deref] using hty)
    · cases Result.ok_injective typed

private theorem seed_starts {row : ssa.SsaBlock} {input output : Slice Bool}
    {params : alloc.vec.Vec ssa.ValId} {origin : Nat → Prop}
    (run : opt.bsm.seed_block_contexts_loop0 input row 0#usize = ok (output, params))
    (before : Tracks input.val origin) (add : ∀ i, StartOrigin row i → origin i) :
    Tracks output.val origin ∧ params = row.params := by
  unfold opt.bsm.seed_block_contexts_loop0 at run
  refine loop_partial _ (fun (marks, _) => Tracks marks.val origin)
    (fun (marks, ps) => Tracks marks.val origin ∧ ps = row.params) ?_ _ before _ run
  rintro ⟨marks, i⟩ prior
  constructor
  · rintro ⟨out, ps⟩ stop
    simp only [opt.bsm.seed_block_contexts_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact ⟨prior, rfl⟩
  · rintro ⟨out, j⟩ step
    simp only [opt.bsm.seed_block_contexts_loop0.body] at step
    split at step
    · obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨marked, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      apply mark_start edit prior
      intro dsts args exit value shape one
      exact add _ ⟨i.val, dsts, args, exit, value, shape ▸ read_row read, one, rfl⟩
    · cases Result.ok_injective step

private theorem seed_params {f : ssa.SsaFunction} {row : ssa.SsaBlock} {input output : Slice Bool}
    {origin : Nat → Prop}
    (run : opt.bsm.seed_block_contexts_loop1 f.val_types input row.params 0#usize = ok output)
    (before : Tracks input.val origin) (add : ∀ i, TermParameter f row i → origin i) :
    Tracks output.val origin := by
  unfold opt.bsm.seed_block_contexts_loop1 at run
  refine loop_partial _ (fun (marks, _) => Tracks marks.val origin) (fun marks => Tracks marks.val origin)
    ?_ _ before _ run
  rintro ⟨marks, i⟩ prior
  constructor
  · intro out stop
    simp only [opt.bsm.seed_block_contexts_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨out, j⟩ step
    simp only [opt.bsm.seed_block_contexts_loop1.body] at step
    split at step
    · obtain ⟨value, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨marked, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      exact mark_term edit prior (fun typed => add _ ⟨i.val, value, read_row read, rfl, typed⟩)
    · cases Result.ok_injective step

private theorem seed_block {f : ssa.SsaFunction} {b : Usize} {input output : Slice Bool}
    (run : opt.bsm.seed_block_contexts f b input = ok output)
    (before : Tracks input.val (SeedOrigin f)) : Tracks output.val (SeedOrigin f) := by
  unfold opt.bsm.seed_block_contexts at run
  obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨marked, ps⟩, seeded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨good, rfl⟩ := seed_starts seeded before (fun i origin => ⟨b.val, row, read_row read, .inl origin⟩)
  split at run
  · rename_i nonentry
    exact seed_params run good (fun i origin => ⟨b.val, row, read_row read, .inr ⟨nonentry, origin⟩⟩)
  · cases Result.ok_injective run
    exact good

theorem seed_origins {f : ssa.SsaFunction} {input output : Contexts} {last : Usize}
    (run : opt.bsm.ctx_values_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types input 0#usize = ok (output, last))
    (before : Tracks input.val (SeedOrigin f)) : Tracks output.val (SeedOrigin f) := by
  unfold opt.bsm.ctx_values_loop0 at run
  refine loop_partial _ (fun (marks, _) => Tracks marks.val (SeedOrigin f))
    (fun (marks, _) => Tracks marks.val (SeedOrigin f)) ?_ _ before _ run
  rintro ⟨marks, b⟩ prior
  constructor
  · rintro ⟨out, last⟩ stop
    simp only [opt.bsm.ctx_values_loop0.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨out, j⟩ step
    simp only [opt.bsm.ctx_values_loop0.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
    split at step
    · obtain ⟨marked, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      apply seed_block edit
      exact prior
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.Bsm
