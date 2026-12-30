import BeamcProofs.Opt.Extracted.UnboxKinds

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (read_row)

abbrev IncomingEdges := alloc.vec.Vec (U32 × U32)

def Known (cf : opt.util.BitSet) (value : ssa.ValId) : Prop :=
  opt.util.BitSet.contains cf (UScalar.cast .Usize value) = ok true

def Incoming (f : ssa.SsaFunction) (cf : opt.util.BitSet) (position : U32) (edges : IncomingEdges) : Prop :=
  ∀ (i : Nat) pred arm, edges.val[i]? = some (pred, arm) →
    ∃ value, opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize position) = ok (some value) ∧ Known cf value

private theorem checked_incoming {f : ssa.SsaFunction} {cf : opt.util.BitSet} {position : U32} {edges : IncomingEdges}
    (run : opt.unbox.float_kinds_loop2_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types cf position edges true 0#usize = ok true) :
    Incoming f cf position edges := by
  let seen (n : Nat) := ∀ i pred arm, i < n → edges.val[i]? = some (pred, arm) →
    ∃ value, opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize position) = ok (some value) ∧ Known cf value
  unfold opt.unbox.float_kinds_loop2_loop0_loop0 at run
  refine loop_partial _ (fun (valid, i) => valid = true → seen i.val)
    (fun valid => valid = true → Incoming f cf position edges) ?_ _ (by simp [seen]) _ run rfl
  rintro ⟨valid, i⟩ prior
  constructor
  · intro out stop good j pred arm indexed
    simp only [opt.unbox.float_kinds_loop2_loop0_loop0.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have below := (List.getElem?_eq_some_iff.mp indexed).1
      have upTo : edges.val.length ≤ i.val := by simpa using outside
      exact prior good j pred arm (by omega) indexed
  · rintro ⟨flag, j⟩ step good
    subst flag
    simp only [opt.unbox.float_kinds_loop2_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨⟨pred, arm⟩, atEdge, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨arg, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, accepted, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      cases arg with
      | none => cases Result.ok_injective accepted
      | some value =>
        obtain ⟨flag, member, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] at accepted
        · cases Result.ok_injective accepted
        · intro k pred' arm' before read'
          by_cases earlier : k < i.val
          · exact prior (Result.ok_injective accepted) k pred' arm' earlier read'
          · have same : k = i.val := by have := add1_ok _ _ inc; omega
            subst k
            cases Option.some.inj ((read_row atEdge).symm.trans read')
            exact ⟨value, read, member⟩
    · cases Result.ok_injective step

def CheckedPhi (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : alloc.vec.Vec IncomingEdges) (kinds : Kinds) (cf : opt.util.BitSet) (i : Usize) : Prop :=
  opt.util.BitSet.contains cf i = ok true → kinds.val[i.val]? = some .Param →
  ∀ block position group, defs.val[i.val]? = some (.Param block position) →
    edges.val[block.val]? = some group → Incoming f cf position group

private theorem stable_step {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec IncomingEdges} {kinds : Kinds} {cf after : opt.util.BitSet} {i j : Usize} {changed : Bool}
    (run : opt.unbox.float_kinds_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types f.val_types.len defs edges kinds i cf changed = ok (.cont (j, after, false))) :
    changed = false ∧ after = cf ∧ j.val = i.val + 1 ∧ CheckedPhi f defs edges kinds cf i := by
  simp only [opt.unbox.float_kinds_loop2_loop0.body, lift, bind_ok] at run
  split at run
  · obtain ⟨member, selected, run⟩ := (bind_eq_ok _ _ _).mp run
    cases member <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      have flag := congrArg (fun x : ControlFlow (Usize × opt.util.BitSet × Bool)
          (Usize × opt.util.BitSet × Bool) => match x with | .cont (_, _, b) => b | .done _ => false)
        (Result.ok_injective run)
      cases Result.ok_injective run
      exact ⟨flag, rfl, add1_ok _ _ inc, fun present => by rw [selected] at present; cases Result.ok_injective present⟩
    · obtain ⟨kind, classified, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [kind_param_eq, bind_ok] at run
      cases kind <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      all_goals try solve
        | obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
          have flag := congrArg (fun x : ControlFlow (Usize × opt.util.BitSet × Bool)
            (Usize × opt.util.BitSet × Bool) => match x with | .cont (_, _, b) => b | .done _ => false)
            (Result.ok_injective run)
          cases Result.ok_injective run
          refine ⟨flag, rfl, add1_ok _ _ inc, ?_⟩
          intro _ classified'
          have impossible := Option.some.inj ((read_row classified).symm.trans classified')
          cases impossible
      obtain ⟨definition, atDef, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨block, position⟩, param, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨group, atEdges, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨okay, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, packed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      cases okay <;> simp only [Bool.false_eq_true, ↓reduceIte] at packed
      · obtain ⟨_, _, packed⟩ := (bind_eq_ok _ _ _).mp packed
        have contradiction := congrArg Prod.snd (Result.ok_injective packed)
        cases contradiction
      · obtain ⟨rfl, flag⟩ := Prod.mk.inj (Result.ok_injective packed)
        refine ⟨flag, rfl, add1_ok _ _ inc, ?_⟩
        intro _ _ b p group' atParam fromBlock
        cases Option.some.inj ((read_row atDef).symm.trans atParam)
        cases Result.ok_injective param
        have indexed := read_row atEdges
        rw [cast_usize] at indexed
        cases Option.some.inj (indexed.symm.trans fromBlock)
        exact checked_incoming scanned
  · cases Result.ok_injective run

def Closed (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : alloc.vec.Vec IncomingEdges) (kinds : Kinds) (cf : opt.util.BitSet) : Prop :=
  ∀ i : Usize, i < f.val_types.len → CheckedPhi f defs edges kinds cf i

private theorem stable_sweep {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec IncomingEdges} {kinds : Kinds} {cf after : opt.util.BitSet} {last : Usize}
    (run : opt.unbox.float_kinds_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types f.val_types.len defs edges kinds 0#usize cf false = ok (last, after, false)) :
    Closed f defs edges kinds after := by
  let checked (idx : Usize) (seen : opt.util.BitSet) :=
    ∀ i : Usize, i < idx → CheckedPhi f defs edges kinds seen i
  unfold opt.unbox.float_kinds_loop2_loop0 at run
  refine loop_partial _ (fun (idx, seen, changed) => changed = false → checked idx seen)
    (fun (_, seen, changed) => changed = false → Closed f defs edges kinds seen) ?_ _
    (by intro _ i early; simp at early) _ run rfl
  rintro ⟨idx, seen, changed⟩ prior
  constructor
  · rintro ⟨_, _, _⟩ stopped stable
    simp only [opt.unbox.float_kinds_loop2_loop0.body, lift, bind_ok] at stopped
    by_cases inside : idx < f.val_types.len
    · rw [ite_eq_left inside] at stopped
      simp [bind_eq_ok] at stopped
    · rw [ite_eq_right inside] at stopped
      cases Result.ok_injective stopped
      intro i ready
      exact prior stable i (lt_of_lt_of_le ready (le_of_not_gt inside))
  · rintro ⟨next, final, flag⟩ step stable
    subst flag
    obtain ⟨previous, rfl, inc, current⟩ := stable_step step
    intro i within
    by_cases earlier : i < idx
    · exact prior previous i earlier
    · have pair : ¬ i.val < idx.val ∧ i.val < next.val := ⟨earlier, within⟩
      have same : i = idx := UScalar.eq_of_val_eq (by omega)
      exact same ▸ current

/-- Successful production pruning stops only after a sweep which made no
deletions. Every remaining phi therefore has a known-float argument at
every enumerated predecessor position. -/
theorem Classification.closed {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {kinds : Kinds} {cf : opt.util.BitSet}
    (classified : Classification f lits kinds cf) : Closed f classified.defs classified.edges kinds cf := by
  have run := classified.pruning
  unfold opt.unbox.float_kinds_loop2 at run
  refine loop_partial _ (fun (_, seen, changed) => changed = false →
      Closed f classified.defs classified.edges kinds seen)
    (Closed f classified.defs classified.edges kinds) ?_ _ (by intro impossible; cases impossible) _ run
  rintro ⟨i, seen, changed⟩ prior
  constructor
  · intro out stopped
    simp only [opt.unbox.float_kinds_loop2.body] at stopped
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at stopped
    · cases Result.ok_injective stopped
      exact prior rfl
    · simp [bind_eq_ok] at stopped
  · rintro ⟨j, after, flag⟩ step stable
    subst flag
    simp only [opt.unbox.float_kinds_loop2.body] at step
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
    · cases Result.ok_injective step
    · obtain ⟨⟨_, _, _⟩, swept, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      exact stable_sweep swept

end BeamcProofs.Opt.Extracted.Unbox
