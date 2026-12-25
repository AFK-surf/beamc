/-
# A placed literal has its reference value (`READ-IMM-LINK`, literals)

The reference front end gives a literal chunk the value `Frontend.etfValue link term
term.nodes.length term.root` of its decoded ETF arena. The lifter appends the same arena to the
program's literal pool, node `k` converted by `convert_node` at `start + k` against the base
`start` (`LiftLiteralArena.TermPlaced`), and `CoreToFullSsa.literalTable` translates the pool in
index order, each node reading earlier slots only.

`placed_value`: whenever the reference value of node `k` is defined (at any fuel), the program
link's literal at `start + k` is that value. The induction is on the reference fuel; a child of
node `k` sits at a smaller index (the decoder's post-order, `DecodedChildrenOrdered`), so its
converted slot `start + c` is one the target translated before slot `start + k`. The fuel is the
reference's own: no bound on it is assumed.

Node kinds, side by side (`Frontend.etfValue` / `CoreToFullSsa.literalNode`):
* `Int`: `int_node` (`LiftLeafEncodings.int_node_value`), small or little-endian magnitude;
* `BigInt`, `Binary`: the bytes are cloned, the magnitude / bit slice read the same way;
* `Atom`: the lifter's atom-table id; the reference's index in the linked names, the same id
  when the linked names are the table's duplicate-free names;
* `Tuple`, `Cons`, `Map`: children rebased by `start`; a map's bindings, read in ETF order on both
  sides, become the canonical list `FullVal.canonPairs` on both sides;
* `Export`: both sides resolve the module and function atom nodes directly;
* `NativeRecord`: both sides read the literal's own flags byte (1 exported, 0 private; any other
  value is refused) and resolve the module, name and field atom nodes directly; the values are
  children rebased by `start`.
-/
import BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
import BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings
import BeamcProofs.Lift.AtomSort
import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteralValue

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open beam.etf (EtfNode EtfTerm)
open BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
open Spec FullMachine

unseal Result

/-! ### Atom ids -/

private theorem deref_bytes {s : String} {v : Str}
    (run : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok v) :
    v.val = beamc_core.utf8Bytes s := by
  have bytes : alloc.string.String.as_bytes s = ok v := by
    unfold alloc.string.String.as_bytes
    rw [run, bind_ok]
    rfl
  exact BeamcProofs.Lift.AtomTable.as_bytes_val bytes

/-- `AtomTable.lookup` finds a name only at an id whose name has the same bytes. -/
theorem lookup_names {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {wanted : Str} {id : U32}
    (run : BeamcCore.Lift.ssa.atoms.AtomTable.lookup atoms wanted = ok (some id)) :
    ∃ text, atoms.names.val[id.val]? = some text ∧ beamc_core.utf8Bytes text = wanted.val := by
  unfold BeamcCore.Lift.ssa.atoms.AtomTable.lookup at run
  obtain ⟨key, keyRun, rest⟩ := (bind_eq_ok _ _ _).mp run
  clear run
  have keyEq : key = wanted := by
    unfold core.str.Str.as_bytes at keyRun
    exact (Result.ok_injective keyRun).symm
  subst keyEq
  dsimp only at rest
  obtain ⟨lo, _, run⟩ := (bind_eq_ok _ _ _).mp rest
  split at run
  · obtain ⟨i1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨s, named, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, bytesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i3, compared, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · rename_i zero
      obtain rfl := Option.some.inj (Result.ok_injective run)
      obtain ⟨inside, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok named
      have castEq : (UScalar.cast .Usize i1).val = i1.val := by simp
      refine ⟨atoms.names.val[(UScalar.cast .Usize i1).val], ?_, ?_⟩
      · rw [← castEq, List.getElem?_eq_getElem inside]
      · rcases BeamcProofs.Lift.AtomSort.cmp_bytes_spec compared with ⟨neg, _⟩ | ⟨_, same⟩ | ⟨pos, _⟩
        · exact absurd (neg.symm.trans zero) (by first | decide | simp)
        · rw [← BeamcProofs.Lift.AtomTable.as_bytes_val bytesRun, same]
        · exact absurd (pos.symm.trans zero) (by first | decide | simp)
    · cases Result.ok_injective run
  · cases Result.ok_injective run

/-- An atom of the lifter's table, found by its text. -/
theorem lookup_text {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {text : String} {view : Str} {id : U32}
    (viewed : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok view)
    (run : BeamcCore.Lift.ssa.atoms.AtomTable.lookup atoms view = ok (some id)) :
    atoms.names.val[id.val]? = some text := by
  obtain ⟨found, at_, bytes⟩ := lookup_names run
  rw [deref_bytes viewed] at bytes
  rw [BeamcProofs.Lift.AtomTable.utf8Bytes_inj bytes] at at_
  exact at_

/-- `etf_atom_id` reads an atom node and finds its text in the table. -/
theorem etf_atom_id_text {term : EtfTerm} {node : U32} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {id : U32}
    (run : etf_atom_id term node atoms = ok (.Ok id)) :
    ∃ text, term.nodes.val[node.val]? = some (.Atom text) ∧ atoms.names.val[id.val]? = some text := by
  unfold etf_atom_id at run
  simp only [lift, bind_ok] at run
  obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok read
  have at_ : term.nodes.val[node.val]? = some term.nodes.val[(UScalar.cast .Usize node).val] := by
    rw [← List.getElem?_eq_getElem inside]
    simp
  generalize term.nodes.val[(UScalar.cast .Usize node).val] = source at run at_
  cases source with
  | Atom text =>
    obtain ⟨view, viewed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, looked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases found with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    | some value =>
      obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run))
      exact ⟨text, at_, lookup_text viewed looked⟩
  | _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-- With duplicate-free names, the name at `id` has index `id`. -/
theorem idxOf_of_nodup {names : List String} (nodup : names.Nodup) {id : Nat} {text : String}
    (named : names[id]? = some text) : names.idxOf? text = some id := by
  obtain ⟨inside, atId⟩ := List.getElem?_eq_some_iff.mp named
  apply List.idxOf?_eq_some_iff.mpr
  refine ⟨inside, atId, fun j hj same => ?_⟩
  have := List.pairwise_iff_getElem.mp nodup j id (by omega) inside hj
  exact this (same.trans atId.symm)

/-! ### Rebased children -/

/-- Positionwise `out[i] = base + source[i]`. -/
def Shifted (base : U32) (source out : List U32) : Prop :=
  out.length = source.length ∧
    ∀ (i : Nat) (c : U32), source[i]? = some c → ∃ d : U32, out[i]? = some d ∧ d.val = base.val + c.val

private theorem shifted_tuple {base : U32} {input out : alloc.vec.Vec U32}
    (run : convert_node_loop0 base input (alloc.vec.Vec.with_capacity U32 input.len) 0#usize = ok out) :
    Shifted base input.val out.val := by
  unfold convert_node_loop0 at run
  refine loop_success _ (fun (cursor : alloc.vec.Vec U32 × Usize) =>
      cursor.2.val ≤ input.val.length ∧ cursor.1.val.length = cursor.2.val ∧
      ∀ (i : Nat) (c : U32), i < cursor.2.val → input.val[i]? = some c →
        ∃ d : U32, cursor.1.val[i]? = some d ∧ d.val = base.val + c.val)
    (fun (out : alloc.vec.Vec U32) => Shifted base input.val out.val) ?_ ?_ _ _ ?_ run
  · rintro ⟨previous, k⟩ next ⟨within, width, held⟩ step
    change k.val ≤ input.val.length at within
    change previous.val.length = k.val at width
    simp only [convert_node_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨c, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨d, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨updated, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨insideK, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok read
      have sum := UScalar.add_equiv base input.val[k.val]
      rw [added] at sum
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      have contents := push_ok _ _ _ pushed
      refine ⟨by change k'.val ≤ _; omega, by change updated.val.length = k'.val; simp [contents, width, counted], ?_⟩
      intro i c hi at_
      change i < k'.val at hi
      change ∃ d : U32, updated.val[i]? = some d ∧ _
      rw [contents]
      by_cases old : i < k.val
      · obtain ⟨d', found, value⟩ := held i c old at_
        exact ⟨d', by rw [List.getElem?_append_left (by omega)]; exact found, value⟩
      · have same : i = k.val := by omega
        subst same
        rw [List.getElem?_eq_getElem insideK] at at_
        obtain rfl := Option.some.inj at_
        exact ⟨d, by rw [List.getElem?_append_right (by omega), width, Nat.sub_self]; rfl, sum.2.1⟩
    · cases Result.ok_injective step
  · rintro ⟨previous, k⟩ out ⟨within, width, held⟩ step
    change k.val ≤ input.val.length at within
    change previous.val.length = k.val at width
    simp only [convert_node_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i stop
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      change ¬ k.val < input.val.length at stop
      refine ⟨by omega, fun i c at_ => held i c ?_ at_⟩
      have := (List.getElem?_eq_some_iff.mp at_).1
      show i < k.val
      omega
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity], fun i c hi => by simp at hi⟩

private theorem shifted_map {base : U32} {keys values outK outV : alloc.vec.Vec U32}
    (run : convert_node_loop1 base keys values (alloc.vec.Vec.with_capacity U32 keys.len)
      (alloc.vec.Vec.with_capacity U32 values.len) 0#usize = ok (outK, outV)) :
    keys.val.length = values.val.length →
      Shifted base keys.val outK.val ∧ Shifted base values.val outV.val := by
  unfold convert_node_loop1 at run
  refine loop_success _ (fun (cursor : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) =>
      cursor.2.2.val ≤ keys.val.length ∧ cursor.1.val.length = cursor.2.2.val ∧
      cursor.2.1.val.length = cursor.2.2.val ∧
      (∀ (i : Nat) (c : U32), i < cursor.2.2.val → keys.val[i]? = some c →
        ∃ d : U32, cursor.1.val[i]? = some d ∧ d.val = base.val + c.val) ∧
      (∀ (i : Nat) (c : U32), i < cursor.2.2.val → values.val[i]? = some c →
        ∃ d : U32, cursor.2.1.val[i]? = some d ∧ d.val = base.val + c.val))
    (fun (out : alloc.vec.Vec U32 × alloc.vec.Vec U32) => keys.val.length = values.val.length →
      Shifted base keys.val out.1.val ∧ Shifted base values.val out.2.val) ?_ ?_ _ _ ?_ run
  · rintro ⟨ks, vs, k⟩ next ⟨within, widthK, widthV, heldK, heldV⟩ step
    change k.val ≤ keys.val.length at within
    change ks.val.length = k.val at widthK
    change vs.val.length = k.val at widthV
    simp only [convert_node_loop1.body] at step
    split at step
    · rename_i inside
      obtain ⟨c, readK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨d, addK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ks', pushK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c', readV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨d', addV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vs', pushV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨insideK, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok readK
      obtain ⟨insideV, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok readV
      have sumK := UScalar.add_equiv base keys.val[k.val]
      rw [addK] at sumK
      have sumV := UScalar.add_equiv base values.val[k.val]
      rw [addV] at sumV
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      have contentsK := push_ok _ _ _ pushK
      have contentsV := push_ok _ _ _ pushV
      refine ⟨by change k'.val ≤ _; omega,
        by change ks'.val.length = k'.val; simp [contentsK, widthK, counted],
        by change vs'.val.length = k'.val; simp [contentsV, widthV, counted], ?_, ?_⟩
      · intro i c hi at_
        change i < k'.val at hi
        change ∃ d : U32, ks'.val[i]? = some d ∧ _
        rw [contentsK]
        by_cases old : i < k.val
        · obtain ⟨e, found, value⟩ := heldK i c old at_
          exact ⟨e, by rw [List.getElem?_append_left (by omega)]; exact found, value⟩
        · have same : i = k.val := by omega
          subst same
          rw [List.getElem?_eq_getElem insideK] at at_
          obtain rfl := Option.some.inj at_
          exact ⟨d, by rw [List.getElem?_append_right (by omega), widthK, Nat.sub_self]; rfl, sumK.2.1⟩
      · intro i c hi at_
        change i < k'.val at hi
        change ∃ d : U32, vs'.val[i]? = some d ∧ _
        rw [contentsV]
        by_cases old : i < k.val
        · obtain ⟨e, found, value⟩ := heldV i c old at_
          exact ⟨e, by rw [List.getElem?_append_left (by omega)]; exact found, value⟩
        · have same : i = k.val := by omega
          subst same
          rw [List.getElem?_eq_getElem insideV] at at_
          obtain rfl := Option.some.inj at_
          exact ⟨d', by rw [List.getElem?_append_right (by omega), widthV, Nat.sub_self]; rfl, sumV.2.1⟩
    · cases Result.ok_injective step
  · rintro ⟨ks, vs, k⟩ out ⟨within, widthK, widthV, heldK, heldV⟩ step
    change k.val ≤ keys.val.length at within
    change ks.val.length = k.val at widthK
    change vs.val.length = k.val at widthV
    simp only [convert_node_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i stop
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      change ¬ k.val < keys.val.length at stop
      intro equal
      refine ⟨⟨by change ks.val.length = _; omega, fun i c at_ => heldK i c ?_ at_⟩,
        ⟨by change vs.val.length = _; omega, fun i c at_ => heldV i c ?_ at_⟩⟩
      · have := (List.getElem?_eq_some_iff.mp at_).1
        show i < k.val
        omega
      · have := (List.getElem?_eq_some_iff.mp at_).1
        show i < k.val
        omega
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      fun i c hi => by simp at hi, fun i c hi => by simp at hi⟩

private theorem clone_bytes {v w : alloc.vec.Vec U8}
    (run : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok w) : w.val = v.val := by
  unfold alloc.vec.CloneVec.clone at run
  obtain ⟨s, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  have spec := Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl)
  rw [cloned, Std.WP.spec_ok] at spec
  subst spec
  rfl

/-! ### `convert_node` -/

/-- Positionwise, `out[i]` is the table id of the atom node `keys[i]`. -/
def NamedFields (term : EtfTerm) (atoms : BeamcCore.Lift.ssa.atoms.AtomTable) (keys out : List U32) : Prop :=
  out.length = keys.length ∧
    ∀ (i : Nat) (c : U32), keys[i]? = some c → ∃ d : U32, out[i]? = some d ∧
      ∃ text, term.nodes.val[c.val]? = some (.Atom text) ∧ atoms.names.val[d.val]? = some text

/-- What `convert_node` makes of a decoded node against the base `base` (`convert_node_spec`). -/
inductive ConvertedNode (atoms : BeamcCore.Lift.ssa.atoms.AtomTable) (term : EtfTerm) (base : U32) :
    EtfNode → ssa.LitNode → Prop
  | int {v : I64} {node : ssa.LitNode} : int_node v = ok node → ConvertedNode atoms term base (.Int v) node
  | bigInt {negative : Bool} {bytes bytes' : alloc.vec.Vec U8} : bytes'.val = bytes.val →
      ConvertedNode atoms term base (.BigInt negative bytes) (.BigInt negative bytes')
  | atom {text : String} {id : U32} : atoms.names.val[id.val]? = some text →
      ConvertedNode atoms term base (.Atom text) (.Atom id)
  | nil : ConvertedNode atoms term base .Nil .Nil
  | floatBits {bits : U64} : ConvertedNode atoms term base (.FloatBits bits) (.FloatBits bits)
  | tuple {el out : alloc.vec.Vec U32} : Shifted base el.val out.val →
      ConvertedNode atoms term base (.Tuple el) (.Tuple out)
  | cons {head tail head' tail' : U32} : head'.val = base.val + head.val →
      tail'.val = base.val + tail.val → ConvertedNode atoms term base (.Cons head tail) (.Cons head' tail')
  | binary {bytes bytes' : alloc.vec.Vec U8} {size : U64} : bytes'.val = bytes.val →
      ConvertedNode atoms term base (.Binary bytes size) (.Binary bytes' size)
  | map {keys values ks vs : alloc.vec.Vec U32} :
      (keys.val.length = values.val.length → Shifted base keys.val ks.val ∧ Shifted base values.val vs.val) →
      ConvertedNode atoms term base (.Map keys values) (.Map ks vs)
  | exported {m f m' f' arity : U32} {mText fText : String} :
      term.nodes.val[m.val]? = some (.Atom mText) → atoms.names.val[m'.val]? = some mText →
      term.nodes.val[f.val]? = some (.Atom fText) → atoms.names.val[f'.val]? = some fText →
      ConvertedNode atoms term base (.Export m f arity) (.ExternalFun m' f' arity)
  | record {flags : U8} {m n m' n' : U32} {keys values fa vs : alloc.vec.Vec U32} {exported : Bool}
      {mText nText : String} :
      term.nodes.val[m.val]? = some (.Atom mText) → atoms.names.val[m'.val]? = some mText →
      term.nodes.val[n.val]? = some (.Atom nText) → atoms.names.val[n'.val]? = some nText →
      exported = decide (flags.val = 1) → NamedFields term atoms keys.val fa.val →
      (keys.val.length = values.val.length → Shifted base values.val vs.val) →
      ConvertedNode atoms term base (.NativeRecord flags m n keys values) (.NativeRecord m' n' exported fa vs)

/-- The first `k` entries are filled, entry `i` satisfying `P i`. -/
private def Filled (P : Nat → U32 → Prop) (xs : List U32) (k : Nat) : Prop :=
  xs.length = k ∧ ∀ i < k, ∃ e : U32, xs[i]? = some e ∧ P i e

private theorem Filled.push {P : Nat → U32 → Prop} {previous next : List U32} {d : U32} {k m : Nat}
    (held : Filled P previous k) (contents : next = previous ++ [d]) (new : P k d) (count : m = k + 1) :
    Filled P next m := by
  subst contents count
  have width := held.1
  refine ⟨by simp [width], fun i hi => ?_⟩
  by_cases old : i < k
  · obtain ⟨e, found, holds⟩ := held.2 i old
    exact ⟨e, by rw [List.getElem?_append_left (by omega)]; exact found, holds⟩
  · have same : i = k := by omega
    subst same
    exact ⟨d, by rw [List.getElem?_append_right (by omega), width, Nat.sub_self]; rfl, new⟩

private theorem Filled.all {P : Nat → U32 → Prop} {xs source : List U32} {k : Nat}
    (held : Filled P xs k) (full : k = source.length) :
    xs.length = source.length ∧
      ∀ (i : Nat) (c : U32), source[i]? = some c → ∃ d : U32, xs[i]? = some d ∧ P i d :=
  ⟨held.1.trans full, fun i _ at_ => held.2 i (full ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩

/-- `convert_node`'s record arm after the distinct-names check: the names are the table ids of their
atom nodes, the visibility is the literal's flags byte, the values are rebased. -/
private theorem converted_record {term : EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {base m n : U32} {flags : U8} {keys values : alloc.vec.Vec U32} {out : ssa.LitNode}
    (run : convert_node_loop2 term.nodes term.root atoms base flags m n keys values
      (alloc.vec.Vec.with_capacity U32 keys.len) (alloc.vec.Vec.with_capacity U32 values.len)
      0#usize = ok (.Ok out)) :
    ConvertedNode atoms term base (.NativeRecord flags m n keys values) out := by
  unfold convert_node_loop2 at run
  let Named (i : Nat) (d : U32) : Prop := ∀ c : U32, keys.val[i]? = some c →
    ∃ text, term.nodes.val[c.val]? = some (.Atom text) ∧ atoms.names.val[d.val]? = some text
  let Moved (i : Nat) (d : U32) : Prop := ∀ c : U32, values.val[i]? = some c → d.val = base.val + c.val
  let Post (answer : core.result.Result ssa.LitNode CompileError) :=
    ∀ node, answer = .Ok node → ConvertedNode atoms term base (.NativeRecord flags m n keys values) node
  refine (loop_success _ (fun (cursor : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) =>
      cursor.2.2.val ≤ keys.val.length ∧ Filled Named cursor.1.val cursor.2.2.val ∧
        Filled Moved cursor.2.1.val cursor.2.2.val) Post ?_ ?_ _ _ ?_ run) out rfl
  · rintro ⟨fa, vs, k⟩ next ⟨within, heldF, heldV⟩ step
    change Filled Named fa.val k.val at heldF
    change Filled Moved vs.val k.val at heldV
    simp only [convert_node_loop2.body] at step
    split at step
    · obtain ⟨c, readK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, named, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok id =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨fa', pushF, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨c', readV, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨d, addV, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨vs', pushV, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨insideK, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok readK
        obtain ⟨insideV, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok readV
        obtain ⟨text, textAt, nameAt⟩ := etf_atom_id_text named
        have sumV := UScalar.add_equiv base values.val[k.val]
        rw [addV] at sumV
        have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
        have newF : Named k.val id := by
          intro c at_
          rw [List.getElem?_eq_getElem insideK] at at_
          obtain rfl := Option.some.inj at_
          exact ⟨text, textAt, nameAt⟩
        have newV : Moved k.val d := by
          intro c at_
          rw [List.getElem?_eq_getElem insideV] at at_
          obtain rfl := Option.some.inj at_
          exact sumV.2.1
        exact ⟨by change k'.val ≤ _; omega, heldF.push (push_ok _ _ _ pushF) newF counted,
          heldV.push (push_ok _ _ _ pushV) newV counted⟩
    · split at step
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · rintro ⟨fa, vs, k⟩ answer ⟨within, heldF, heldV⟩ step node success
    change k.val ≤ keys.val.length at within
    change Filled Named fa.val k.val at heldF
    change Filled Moved vs.val k.val at heldV
    simp only [convert_node_loop2.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        cases step.trans success
      | Ok value =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i stop
      change ¬ k.val < keys.val.length at stop
      have full : k.val = keys.val.length := by omega
      have fields : NamedFields term atoms keys.val fa.val :=
        ⟨(heldF.all full).1, fun i c at_ =>
          ((heldF.all full).2 i c at_).imp fun _ found => ⟨found.1, found.2 c at_⟩⟩
      have moved : keys.val.length = values.val.length → Shifted base values.val vs.val := fun lens =>
        ⟨(heldV.all (full.trans lens)).1, fun i c at_ =>
          ((heldV.all (full.trans lens)).2 i c at_).imp fun _ found => ⟨found.1, found.2 c at_⟩⟩
      split at step
      · obtain ⟨status, first, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          cases step.trans success
        | Ok m' =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, second, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
            cases step.trans success
          | Ok n' =>
            simp only [bind_ok] at step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            obtain rfl := (core.result.Result.Ok.inj success).symm
            obtain ⟨mText, mAt, mNamed⟩ := etf_atom_id_text first
            obtain ⟨nText, nAt, nNamed⟩ := etf_atom_id_text second
            exact .record mAt mNamed nAt nNamed (by decide) fields moved
      · obtain ⟨status, first, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          cases step.trans success
        | Ok m' =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, second, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
            cases step.trans success
          | Ok n' =>
            simp only [bind_ok] at step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            obtain rfl := (core.result.Result.Ok.inj success).symm
            obtain ⟨mText, mAt, mNamed⟩ := etf_atom_id_text first
            obtain ⟨nText, nAt, nNamed⟩ := etf_atom_id_text second
            exact .record mAt mNamed nAt nNamed (by decide) fields moved
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
  · exact ⟨by simp, ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp at hi⟩,
      ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp at hi⟩⟩

theorem convert_node_spec {term : EtfTerm} {k : Usize} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {base : U32} {node : ssa.LitNode}
    (run : convert_node term k atoms base = ok (.Ok node)) :
    ∃ source, term.nodes.val[k.val]? = some source ∧ ConvertedNode atoms term base source node := by
  unfold convert_node at run
  obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok read
  refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
  generalize term.nodes.val[k.val] = source at run
  cases source with
  | Int value =>
    obtain ⟨converted, make, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .int make
  | BigInt negative bytes =>
    obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .bigInt (clone_bytes cloneRun)
  | Binary bytes size =>
    obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .binary (clone_bytes cloneRun)
  | Atom text =>
    obtain ⟨view, viewed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨id, looked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases id with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    | some value =>
      obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
      exact .atom (lookup_text viewed looked)
  | Nil =>
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .nil
  | FloatBits bits =>
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .floatBits
  | Tuple el =>
    obtain ⟨elements, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .tuple (shifted_tuple converted)
  | Cons head tail =>
    obtain ⟨h, sumH, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨t, sumT, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    have addH := UScalar.add_equiv base head
    have addT := UScalar.add_equiv base tail
    rw [sumH] at addH
    rw [sumT] at addT
    exact .cons addH.2.1 addT.2.1
  | Map keys values =>
    obtain ⟨⟨outK, outV⟩, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact .map (shifted_map converted)
  | Export m f arity =>
    obtain ⟨status, first, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok m' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨status, second, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok f' =>
        simp only [bind_ok] at run
        obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
        obtain ⟨mText, mAt, mNamed⟩ := etf_atom_id_text first
        obtain ⟨fText, fAt, fNamed⟩ := etf_atom_id_text second
        exact .exported mAt mNamed fAt fNamed
  | NativeRecord flags m n keys values =>
    -- A literal with a repeated field name is an error (`record_keys_distinct`).
    obtain ⟨distinct, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · exact converted_record run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run

/-! ### The value of a placed term -/

private theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem obind_intro {α β : Type} {x : Option α} {f : α → Option β} {a : α} {b : β}
    (hx : x = some a) (hf : f a = some b) : (x >>= f) = some b := by
  subst hx
  exact hf

/-- Related lists map to the same values. -/
private theorem mapM_related {α β γ : Type} {f : α → Option γ} {g : β → Option γ}
    {source : List α} {out : List β} (len : out.length = source.length)
    (each : ∀ (i : Nat) (a : α) (b : β), source[i]? = some a → out[i]? = some b →
      ∀ x, f a = some x → g b = some x) :
    ∀ {xs : List γ}, source.mapM f = some xs → out.mapM g = some xs := by
  induction source generalizing out with
  | nil =>
    intro xs run
    cases out with
    | nil => simpa using run
    | cons _ _ => simp at len
  | cons a rest ih =>
    intro xs run
    cases out with
    | nil => simp at len
    | cons b more =>
      rw [List.mapM_cons] at run ⊢
      obtain ⟨x, fx, run⟩ := obind_some run
      obtain ⟨ys, rest', run⟩ := obind_some run
      obtain rfl := (Option.some.inj run).symm
      exact obind_intro (each 0 a b rfl rfl x fx)
        (obind_intro (ih (by simpa using len) (fun i a' b' sa ob => each (i + 1) a' b' sa ob) rest') rfl)

private theorem leaf_int_spec {pre : Array (Option FullVal)}
    {node : ssa.LitNode} {n : Int}
    (leaf : BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings.LeafInt node n) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.literalNodeSpec pre node = some (.int n) := by
  cases leaf <;> rfl

/-- No node of the arena is a native record: what the narrow check's fail-closed scan gives
(`record_free`). Only `etfValue_total` reads it; `placed_value` covers native records. -/
def RecordFree (term : EtfTerm) : Prop :=
  ∀ node ∈ term.nodes.val, ∀ (flags : U8) (m n : U32) (keys values : alloc.vec.Vec U32),
    node ≠ .NativeRecord flags m n keys values

/-- **A placed term has its reference value.** `term`'s node `k` sits converted at `start + k` in
`p`'s literal pool (against the base `start`, which fits `u32`), the linked names are the lifter's
duplicate-free atom names, and the arena is post-ordered. Then wherever the reference value of node
`k` is defined, at any fuel, the program link's literal `start + k` is it. -/
theorem placed_value {p : ssa.SsaProgram} {link : Frontend.Linkage}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    (names : link.names = atoms.names.val) (nodup : atoms.names.val.Nodup)
    {term : EtfTerm} {start : Nat} {base : U32} (baseVal : base.val = start)
    (ordered : DecodedChildrenOrdered term)
    (placed : ∀ k : Usize, k.val < term.nodes.val.length → ∃ node,
      convert_node term k atoms base = ok (.Ok node) ∧ p.literals.val[start + k.val]? = some node) :
    ∀ (fuel k : Nat) (v : FullVal), Frontend.etfValue link term fuel k = some v →
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).literal (start + k) = some v := by
  -- an atom node has the linked id of its text
  have atomValue : ∀ (fuel : Nat) (i : U32) (text : String) (id : U32) (x : FullVal),
      term.nodes.val[i.val]? = some (.Atom text) → atoms.names.val[id.val]? = some text →
      Frontend.etfValue link term fuel i.val = some x → x = .atom id.val := by
    intro fuel i text id x atI named reference
    cases fuel with
    | zero => simp [Frontend.etfValue] at reference
    | succ fuel =>
      simp only [Frontend.etfValue] at reference
      obtain ⟨node, atI', rest⟩ := Option.bind_eq_some_iff.mp reference
      rw [atI] at atI'
      obtain rfl := Option.some.inj atI'
      obtain ⟨j, found, rest⟩ := obind_some rest
      rw [names, idxOf_of_nodup nodup named] at found
      obtain rfl := Option.some.inj found
      exact (Option.some.inj rest).symm
  intro fuel
  induction fuel with
  | zero => intro k v run; simp [Frontend.etfValue] at run
  | succ fuel ih =>
    intro k v run
    simp only [Frontend.etfValue] at run
    obtain ⟨source, atK, run⟩ := Option.bind_eq_some_iff.mp run
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    obtain ⟨k', kVal⟩ : ∃ k' : Usize, k'.val = k :=
      ⟨⟨BitVec.ofNat _ k⟩, by
        simp only [UScalar.val]
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := term.nodes.property; scalar_tac)⟩
    subst kVal
    obtain ⟨node, converted, slot⟩ := placed k' inside
    obtain ⟨source', atK', shape⟩ := convert_node_spec converted
    rw [atK] at atK'
    obtain rfl := Option.some.inj atK'
    obtain ⟨pre, size, agree, value⟩ :=
      BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_literal_slot slot
    rw [value]
    -- a child below `k`, rebased by `start`, has the reference value in the slots before `start + k`
    have child : ∀ (c d : U32) (x : FullVal), c ∈ decodedChildren source → d.val = base.val + c.val →
        Frontend.etfValue link term fuel c.val = some x → pre[d.val]?.join = some x := by
      intro c d x member shifted reference
      have below := ordered k'.val source atK c member
      rw [agree d.val (by omega), shifted, baseVal]
      exact ih c.val x reference
    cases shape with
    | int make =>
      obtain rfl := (Option.some.inj run).symm
      exact leaf_int_spec (BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings.int_node_value make)
    | bigInt same =>
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.literalNodeSpec, same]
      exact run
    | atom named =>
      obtain ⟨i, found, rest⟩ := obind_some run
      rw [names, idxOf_of_nodup nodup named] at found
      obtain rfl := Option.some.inj found
      obtain rfl := (Option.some.inj rest).symm
      rfl
    | nil =>
      obtain rfl := (Option.some.inj run).symm
      rfl
    | floatBits =>
      obtain rfl := (Option.some.inj run).symm
      rfl
    | tuple shifted =>
      obtain ⟨xs, mapped, rest⟩ := obind_some run
      obtain rfl := (Option.some.inj rest).symm
      refine obind_intro (mapM_related (g := _) shifted.1 ?_ mapped) rfl
      intro i c d atC atD x reference
      obtain ⟨d', atD', dVal⟩ := shifted.2 i c atC
      rw [atD] at atD'
      obtain rfl := Option.some.inj atD'
      exact child c d x (List.mem_of_getElem? atC) dVal reference
    | cons headVal tailVal =>
      rename_i head tail head' tail'
      obtain ⟨h, hRun, rest⟩ := obind_some run
      obtain ⟨t, tRun, rest⟩ := obind_some rest
      obtain rfl := (Option.some.inj rest).symm
      exact obind_intro (child head head' h (by simp [decodedChildren]) headVal hRun)
        (obind_intro (child tail tail' t (by simp [decodedChildren]) tailVal tRun) rfl)
    | binary same =>
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.literalNodeSpec, same]
      exact run
    | map shifted =>
      rename_i keys values ks vs
      by_cases lengths : keys.val.length = values.val.length
      · simp only [alloc.vec.Vec.length, lengths, ne_eq, not_true_eq_false, ite_false] at run
        obtain ⟨entries, mapped, rest⟩ := obind_some run
        obtain rfl := (Option.some.inj rest).symm
        obtain ⟨shiftK, shiftV⟩ := shifted lengths
        have outLengths : ks.val.length = vs.val.length := by
          rw [shiftK.1, shiftV.1, lengths]
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.literalNodeSpec
        simp only [alloc.vec.Vec.length, outLengths, ne_eq, not_true_eq_false, ite_false]
        refine obind_intro (mapM_related (g := _) (out := ks.val.zip vs.val)
          (by simp [shiftK.1, shiftV.1]) ?_ mapped) rfl
        intro i pair pair' atPair atPair' x reference
        obtain ⟨key, value⟩ := pair
        obtain ⟨key', value'⟩ := pair'
        rw [List.getElem?_zip_eq_some] at atPair atPair'
        obtain ⟨atKey, atValue⟩ := atPair
        obtain ⟨atKey', atValue'⟩ := atPair'
        obtain ⟨k2, atK2, kShift⟩ := shiftK.2 i key atKey
        obtain ⟨v2, atV2, vShift⟩ := shiftV.2 i value atValue
        rw [atKey'] at atK2
        rw [atValue'] at atV2
        obtain rfl := Option.some.inj atK2
        obtain rfl := Option.some.inj atV2
        obtain ⟨a, aRun, rest⟩ := obind_some reference
        obtain ⟨b, bRun, rest⟩ := obind_some rest
        obtain rfl := (Option.some.inj rest).symm
        exact obind_intro
          (child key key' a (by simp [decodedChildren, List.mem_of_getElem? atKey]) kShift aRun)
          (obind_intro
            (child value value' b (by simp [decodedChildren, List.mem_of_getElem? atValue]) vShift bRun) rfl)
      · simp [alloc.vec.Vec.length, lengths] at run
    | exported mAt mNamed fAt fNamed =>
      rename_i m f m' f' arity mText fText
      obtain ⟨mv, mRun, rest⟩ := obind_some run
      obtain ⟨fv, fRun, rest⟩ := obind_some rest
      obtain rfl := atomValue fuel m mText m' mv mAt mNamed mRun
      obtain rfl := atomValue fuel f fText f' fv fAt fNamed fRun
      obtain rfl := (Option.some.inj rest).symm
      rfl
    | @record flags m n m' n' keys values fa vs exported mText nText mAt mNamed nAt nNamed visible named
        shifted =>
      change (if keys.length ≠ values.length || flags.val > 1 then none else _) = some v at run
      split at run
      · cases run
      · rename_i accepted
        have lengths : keys.val.length = values.val.length := by
          by_contra differ
          apply accepted
          rw [Bool.or_eq_true]
          exact Or.inl (decide_eq_true differ)
        obtain ⟨mv, mRun, rest⟩ := obind_some run
        obtain ⟨nv, nRun, rest⟩ := obind_some rest
        obtain rfl := atomValue fuel m mText m' mv mAt mNamed mRun
        obtain rfl := atomValue fuel n nText n' nv nAt nNamed nRun
        obtain ⟨fields, mapped, rest⟩ := obind_some rest
        obtain rfl := (Option.some.inj rest).symm
        have moved := shifted lengths
        have outLengths : fa.val.length = vs.val.length := by
          rw [named.1, moved.1, lengths]
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.literalNodeSpec
        simp only [outLengths, ne_eq, not_true_eq_false, ite_false]
        refine obind_intro (mapM_related (g := _) (out := fa.val.zip vs.val)
          (by simp [named.1, moved.1]) ?_ mapped)
          (by subst visible; by_cases one : flags.val = 1 <;> simp [one])
        intro i pair pair' atPair atPair' x reference
        obtain ⟨key, value⟩ := pair
        obtain ⟨key', value'⟩ := pair'
        rw [List.getElem?_zip_eq_some] at atPair atPair'
        obtain ⟨atKey, atValue⟩ := atPair
        obtain ⟨atKey', atValue'⟩ := atPair'
        obtain ⟨k2, atK2, text, textAt, nameAt⟩ := named.2 i key atKey
        obtain ⟨v2, atV2, vShift⟩ := moved.2 i value atValue
        rw [atKey'] at atK2
        rw [atValue'] at atV2
        obtain rfl := Option.some.inj atK2
        obtain rfl := Option.some.inj atV2
        obtain ⟨a, aRun, rest⟩ := obind_some reference
        obtain rfl := atomValue fuel key text key' a textAt nameAt aRun
        obtain ⟨b, bRun, rest⟩ := obind_some rest
        obtain rfl := (Option.some.inj rest).symm
        exact obind_intro
          (child value value' b (by simp [decodedChildren, List.mem_of_getElem? atValue]) vShift bRun) rfl

/-! ### The reference literal table -/

/-- Entry `i` of the reference literal table is the reference value of the decoding of chunk `i`. -/
theorem literalValues_at {link : Frontend.Linkage} :
    ∀ {chunks : List (alloc.vec.Vec U8)} {values : List (Option FullVal)},
      Frontend.literalValues link chunks = ok values →
      ∀ {i : Nat} {v : FullVal}, values[i]? = some (some v) →
        ∃ bytes term, chunks[i]? = some bytes ∧
          beam.etf.decode_etf bytes.slice = ok (.Ok term) ∧
          Frontend.etfValue link term term.nodes.length term.root.val = some v := by
  intro chunks
  induction chunks with
  | nil =>
    intro values run i v found
    simp only [Frontend.literalValues] at run
    obtain rfl := (Result.ok_injective run).symm
    simp at found
  | cons entry rest ih =>
    intro values run i v found
    simp only [Frontend.literalValues] at run
    obtain ⟨decoded, decodeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨tail, tailRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      cases decoded with
      | Ok term => exact ⟨entry, term, rfl, decodeRun, found⟩
      | Err _ => cases found
    | succ i =>
      simp only [List.getElem?_cons_succ] at found ⊢
      exact ih tailRun found

/-! ### Every literal converts (`DECODE-LIT-TOTAL`) -/

/-- What the narrow build's literal scan adds (`ssa::program::literal_shapes`): a map has as many
values as keys, a bitstring's size fits its bytes, and an export's module and function atoms sit
before it. -/
def LiteralShapes (term : EtfTerm) : Prop :=
  ∀ (i : Nat) (node : EtfNode), term.nodes.val[i]? = some node →
    (∀ keys values, node = .Map keys values → keys.val.length = values.val.length) ∧
    (∀ bytes size, node = .Binary bytes size → size.val ≤ bytes.val.length * 8) ∧
    (∀ m f a, node = .Export m f a → m.val < i ∧ f.val < i)

private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a rest ih =>
    intro each
    rw [List.mapM_cons]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (each a (by simp))
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (ih (fun b hb => each b (by simp [hb])))
    rw [hx, hxs]
    rfl

/-- **Every node of a converted arena has its reference value.** The arena is post-ordered
without native records, has `LiteralShapes`, and the lifter converted every node against the
atom table whose duplicate-free names the linkage reads: then `Frontend.etfValue` is defined at
node `k` with any fuel above `k`. -/
theorem etfValue_total {link : Frontend.Linkage} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    (names : link.names = atoms.names.val) (nodup : atoms.names.val.Nodup)
    {term : EtfTerm} {base : U32}
    (ordered : DecodedChildrenOrdered term) (recordFree : RecordFree term)
    (shapes : LiteralShapes term)
    (converts : ∀ k : Usize, k.val < term.nodes.val.length → ∃ node,
      convert_node term k atoms base = ok (.Ok node)) :
    ∀ (fuel k : Nat), k < fuel → k < term.nodes.val.length →
      (Frontend.etfValue link term fuel k).isSome := by
  -- an atom node has a value at any positive fuel
  have atomSome : ∀ (fuel : Nat) (i : U32) (text : String) (id : U32),
      term.nodes.val[i.val]? = some (.Atom text) → atoms.names.val[id.val]? = some text →
      Frontend.etfValue link term (fuel + 1) i.val = some (.atom id.val) := by
    intro fuel i text id atI named
    simp only [Frontend.etfValue, atI, Option.bind_eq_bind, Option.bind_some]
    rw [names, idxOf_of_nodup nodup named]
    rfl
  intro fuel
  induction fuel with
  | zero => intro k h; omega
  | succ fuel ih =>
    intro k hk inside
    obtain ⟨source, atK⟩ : ∃ s, term.nodes.val[k]? = some s :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    have child : ∀ c ∈ decodedChildren source, (Frontend.etfValue link term fuel c.val).isSome := by
      intro c mem
      have below := ordered k source atK c mem
      exact ih c.val (by omega) (by omega)
    obtain ⟨k', kVal⟩ : ∃ k' : Usize, k'.val = k :=
      ⟨⟨BitVec.ofNat _ k⟩, by
        simp only [UScalar.val]
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := term.nodes.property; scalar_tac)⟩
    subst kVal
    obtain ⟨node, converted⟩ := converts k' inside
    obtain ⟨source', atK', shape⟩ := convert_node_spec converted
    rw [atK] at atK'
    obtain rfl := Option.some.inj atK'
    obtain ⟨mapShape, binShape, exportShape⟩ := shapes k'.val source atK
    simp only [Frontend.etfValue, atK, Option.bind_eq_bind, Option.bind_some]
    cases shape with
    | int _ => dsimp only; rfl
    | bigInt _ => dsimp only; rfl
    | @atom text id named =>
      dsimp only
      rw [names, idxOf_of_nodup nodup named]
      rfl
    | nil => dsimp only; rfl
    | floatBits => dsimp only; rfl
    | @tuple el out _ =>
      dsimp only
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
        (mapM_isSome (f := fun i : U32 => Frontend.etfValue link term fuel i.val)
          (fun c mem => child c (by simpa [decodedChildren] using mem)))
      simp [hxs]
    | @cons head tail head' tail' _ _ =>
      dsimp only
      obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (child head (by simp [decodedChildren]))
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (child tail (by simp [decodedChildren]))
      simp [hh, ht]
    | @binary bytes bytes' size _ =>
      dsimp only
      have fits := binShape bytes size rfl
      simp only [BitSlice.extract, BitSlice.ofBytes, List.length_flatMap, List.length_map,
        List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      rw [if_pos (by simp; omega)]
      rfl
    | @map keys values ks vs _ =>
      dsimp only
      have lengths := mapShape keys values rfl
      simp only [alloc.vec.Vec.length, lengths, ne_eq, not_true_eq_false, ite_false]
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
        (mapM_isSome (l := keys.val.zip values.val)
          (f := fun (p : U32 × U32) => do
            return (← Frontend.etfValue link term fuel p.1.val, ← Frontend.etfValue link term fuel p.2.val))
          (by
            rintro ⟨kk, vv⟩ mem
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
              (child kk (by simp [decodedChildren, List.of_mem_zip mem |>.1]))
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
              (child vv (by simp [decodedChildren, List.of_mem_zip mem |>.2]))
            simp [ha, hb]))
      have bindSome : ∀ o : Option (List (FullVal × FullVal)), o = some xs →
          (o.bind fun a => some (FullVal.map (FullVal.canonPairs a))).isSome = true := by
        rintro _ rfl; rfl
      exact bindSome _ hxs
    | @exported m f m' f' arity mText fText mAt mNamed fAt fNamed =>
      dsimp only
      obtain ⟨mBelow, fBelow⟩ := exportShape m f arity rfl
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      simp only [atomSome fuel' m mText m' mAt mNamed, atomSome fuel' f fText f' fAt fNamed]
      rfl
    | record =>
      exact (recordFree _ (List.mem_of_getElem? atK) _ _ _ _ _ rfl).elim

end BeamcProofs.Sim.BeamToSsa.LiftLiteralValue
