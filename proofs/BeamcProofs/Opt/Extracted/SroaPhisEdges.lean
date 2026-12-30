import BeamcProofs.Opt.Extracted.SroaPhisSplice

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val)
open Specret (Values read_row open_row)

/-- Each visited arm reads its argument from the current function. A
successful tuple lookup supplies the splice. The empty fallback in the
production helper is recorded separately by the runtime-facing witness. -/
structure EdgeEdit (f q : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (pred : Usize) (arm : U32) (position : Usize) where
  argument : ssa.ValId
  read : opt.rewrite.edge_arg f (UScalar.cast .U32 pred) arm position = ok (some argument)
  tuple : Option Values
  lookup : opt.sroa.tuple_elems f defs argument = ok tuple
  row : ssa.SsaBlock
  atRow : f.blocks.val[pred.val]? = some row
  changed : ssa.SsaTerm
  splice : opt.sroa.splice_arm_args row.term arm position
    (tuple.getD (alloc.vec.Vec.new ssa.ValId)).deref = ok changed
  install : q = { f with blocks := f.blocks.set pred { row with term := changed } }

theorem splice_edge {f q : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {pred position : Usize} {arm : U32}
    (run : opt.sroa.splice_edge f defs pred arm position = ok q) :
    (opt.rewrite.edge_arg f (UScalar.cast .U32 pred) arm position = ok none ∧ q = f) ∨
      Nonempty (EdgeEdit f q defs pred arm position) := by
  simp only [opt.sroa.splice_edge, lift, bind_ok] at run
  obtain ⟨argument, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases argument with
  | none => exact .inl ⟨read, (Result.ok_injective run).symm⟩
  | some value =>
    obtain ⟨tuple, lookup, run⟩ := (bind_eq_ok _ _ _).mp run
    cases tuple <;> simp only [bind_ok] at run
    all_goals
      obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨atRow, rfl⟩ := open_row opened
      obtain ⟨term, spliced, run⟩ := (bind_eq_ok _ _ _).mp run
      exact .inr ⟨⟨value, read, _, lookup, row, atRow, term, spliced, (Result.ok_injective run).symm⟩⟩

theorem EdgeEdit.splice_tuple {f q : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {pred position : Usize} {arm : U32} (edit : EdgeEdit f q defs pred arm position)
    {fields args : Values} {put : Option Values → ssa.SsaTerm}
    (tuple : edit.tuple = some fields) (opened : opt.ir.arm_args_mut edit.row.term arm = ok (some args, put))
    (inside : position.val < args.val.length) :
    ∃ replaced : Values, edit.changed = put (some replaced) ∧
      replaced.val = spliceList args.val position.val fields.val := by
  have run := edit.splice
  rw [tuple] at run
  simp only [Option.getD_some, opt.sroa.splice_arm_args, opened, bind_ok] at run
  obtain ⟨replaced, spliced, run⟩ := (bind_eq_ok _ _ _).mp run
  have valid : position.val < args.deref.val.length := by simpa only [deref_val] using inside
  exact ⟨replaced, (Result.ok_injective run).symm,
    by simpa only [deref_val] using splice_arguments valid spliced⟩

inductive EdgeHistory (defs : Slice opt.cfg.DefSite) (es : alloc.vec.Vec (U32 × U32))
    (position : Usize) (source : ssa.SsaFunction) : Nat → ssa.SsaFunction → Prop where
  | start : EdgeHistory defs es position source 0 source
  | append {i f q pred arm} :
      EdgeHistory defs es position source i f → es.val[i]? = some (pred, arm) →
      opt.sroa.splice_edge f defs (UScalar.cast .Usize pred) arm position = ok q →
      EdgeHistory defs es position source (i + 1) q

theorem all_edge_edits {defs : alloc.vec.Vec opt.cfg.DefSite} {es : alloc.vec.Vec (U32 × U32)}
    {position : Usize} {f q : ssa.SsaFunction}
    (run : opt.sroa.sroa_phis_loop0_loop3 position f defs es 0#usize = ok q) :
    EdgeHistory defs.deref es position f es.val.length q := by
  unfold opt.sroa.sroa_phis_loop0_loop3 at run
  refine loop_partial _ (fun (f', i) => i.val ≤ es.val.length ∧ EdgeHistory defs.deref es position f i.val f')
    (EdgeHistory defs.deref es position f es.val.length) ?_ _ ⟨Nat.zero_le _, .start⟩ _ run
  rintro ⟨current, i⟩ ⟨bounded, prior⟩
  constructor
  · intro result stop
    simp only [opt.sroa.sroa_phis_loop0_loop3.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      have eq : i.val = es.val.length := le_antisymm bounded (by simpa using complete)
      exact eq ▸ prior
  · rintro ⟨result, j⟩ step
    simp only [opt.sroa.sroa_phis_loop0_loop3.body] at step
    split at step
    · obtain ⟨⟨pred, arm⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, edited, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have read := read_row read
      have bound := (List.getElem?_eq_some_iff.mp read).1
      have inc := add1_ok _ _ advanced
      refine ⟨by omega, ?_⟩
      rw [inc]
      exact .append prior read edited
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.SroaPhis
