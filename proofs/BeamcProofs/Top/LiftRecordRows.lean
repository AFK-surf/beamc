import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings

/-! # The lifter's native record table (`RECORD-LAYOUT`)

`lift_prepare` lowers every module's `Recs` declarations in module order (`resolve_module_tables`,
`lower_module_records`, `lower_record`), pushing the default values that are not in the literal table onto
the pool. `prepared_records`: the plan's record table is the modules' declarations, module after module,
each row the image of its declaration (`RowOf`).
-/

namespace BeamcProofs.Top.LiftRecordRows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings (LeafInt int_node_value)

set_option maxHeartbeats 1000000

/-- Node `node` is in the pool where the id points (an id is a pool position as `u32`). -/
def Placed (pool : List ssa.LitNode) (id : U32) (node : ssa.LitNode) : Prop :=
  ∃ k, id.val = k % 2 ^ 32 ∧ pool[k]? = some node

/-- The pool id of a default value. Values the certified build refuses in a declaration are left open. -/
def DefaultOf (map : List U32) (pool : List ssa.LitNode) (declared : Option beam.BeamArg)
    (row : Option U32) : Prop :=
  match declared with
  | none => row = none
  | some (.LiteralInt v) => ∃ id node, row = some id ∧ Placed pool id node ∧ LeafInt node v.val
  | some (.Atom a) => ∃ id g, row = some id ∧ map[a.val]? = some g ∧ Placed pool id (.Atom g)
  | some .Nil => ∃ id, row = some id ∧ Placed pool id .Nil
  | some _ => True

/-- A record row is the image of its declaration under the module's atom map. -/
structure RowOf (modAtom : U32) (map : List U32) (pool : List ssa.LitNode) (declared : beam.NativeRecordDef)
    (row : ssa.SsaRecordDef) : Prop where
  modAtom : row.mod_atom = modAtom
  nameAtom : map[declared.name_atom.val]? = some row.name_atom
  exported : row.exported = declared.exported
  atomsLen : row.field_atoms.val.length =
    min declared.field_atoms.val.length declared.field_defaults.val.length
  defaultsLen : row.field_defaults.val.length =
    min declared.field_atoms.val.length declared.field_defaults.val.length
  fields : ∀ (j : Nat) (key : U32) (value : Option beam.BeamArg),
    declared.field_atoms.val[j]? = some key → declared.field_defaults.val[j]? = some value →
    ∃ atom id, map[key.val]? = some atom ∧ row.field_atoms.val[j]? = some atom ∧
      row.field_defaults.val[j]? = some id ∧ DefaultOf map pool value id

theorem grown_get {α : Type} {l l' : List α} (grown : l <+: l') {i : Nat} {x : α}
    (h : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := grown
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem Placed.grow {pool pool' : List ssa.LitNode} {id : U32} {node : ssa.LitNode}
    (placed : Placed pool id node) (grown : pool <+: pool') : Placed pool' id node := by
  obtain ⟨k, at_, found⟩ := placed
  exact ⟨k, at_, grown_get grown found⟩

theorem DefaultOf.grow {map : List U32} {pool pool' : List ssa.LitNode} {declared : Option beam.BeamArg}
    {row : Option U32} (default : DefaultOf map pool declared row) (grown : pool <+: pool') :
    DefaultOf map pool' declared row := by
  cases declared with
  | none => exact default
  | some value =>
    cases value with
    | LiteralInt v =>
      obtain ⟨id, node, e, placed, leaf⟩ := default
      exact ⟨id, node, e, placed.grow grown, leaf⟩
    | Atom a =>
      obtain ⟨id, g, e, mapped, placed⟩ := default
      exact ⟨id, g, e, mapped, placed.grow grown⟩
    | Nil =>
      obtain ⟨id, e, placed⟩ := default
      exact ⟨id, e, placed.grow grown⟩
    | _ => trivial

theorem RowOf.grow {modAtom : U32} {map : List U32} {pool pool' : List ssa.LitNode}
    {declared : beam.NativeRecordDef} {row : ssa.SsaRecordDef} (image : RowOf modAtom map pool declared row)
    (grown : pool <+: pool') : RowOf modAtom map pool' declared row where
  modAtom := image.modAtom
  nameAtom := image.nameAtom
  exported := image.exported
  atomsLen := image.atomsLen
  defaultsLen := image.defaultsLen
  fields := fun j key value keyAt valueAt => by
    obtain ⟨atom, id, mapped, atomAt, idAt, default⟩ := image.fields j key value keyAt valueAt
    exact ⟨atom, id, mapped, atomAt, idAt, default.grow grown⟩

/-! ## One default, one declaration -/

private theorem pushed_node {old new : alloc.vec.Vec ssa.LitNode} {node : ssa.LitNode} {last : Usize}
    (push : alloc.vec.Vec.push old node = ok new) (sub : alloc.vec.Vec.len new - 1#usize = ok last) :
    old.val <+: new.val ∧ Placed new.val (UScalar.cast .U32 last) node := by
  have grown := BeamcProofs.Ssa.push_ok _ _ _ push
  have e := UScalar.sub_equiv (alloc.vec.Vec.len new) 1#usize
  rw [sub] at e
  simp only [alloc.vec.Vec.len_val] at e
  have lastVal : last.val = old.val.length := by
    have width : new.val.length = old.val.length + 1 := by rw [grown]; simp
    have : (1#usize : Usize).val = 1 := rfl
    simp only [alloc.vec.Vec.length] at e
    omega
  refine ⟨grown ▸ List.prefix_append _ _, last.val, by rw [UScalar.cast_val_eq]; rfl, ?_⟩
  rw [grown, lastVal, List.getElem?_append_right (le_refl _)]
  simp

private theorem map_read {map : alloc.vec.Vec U32} {a : U32} {g : U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) map (UScalar.cast .Usize a) = ok g) :
    map.val[a.val]? = some g := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  rw [← List.getElem?_eq_getElem inside, BeamcProofs.Ssa.cast_usize]

theorem default_node_image {declared : Option beam.BeamArg} {mc : ssa.program.ModCtx}
    {old new : alloc.vec.Vec ssa.LitNode} {row : Option U32}
    (run : ssa.program.default_node declared mc old = ok (.Ok row, new)) :
    old.val <+: new.val ∧ DefaultOf mc.atom_map.val new.val declared row := by
  unfold ssa.program.default_node at run
  cases declared with
  | none =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨List.prefix_rfl, (core.result.Result.Ok.inj e).symm⟩
  | some value =>
    cases value with
    | LiteralInt v =>
      obtain ⟨node, made, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨pool, push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨last, sub, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨grown, placed⟩ := pushed_node push sub
      exact ⟨grown, _, node, (core.result.Result.Ok.inj e).symm, placed,
        int_node_value made⟩
    | Atom a =>
      simp only [lift, bind_ok] at run
      obtain ⟨g, read, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨pool, push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨last, sub, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨grown, placed⟩ := pushed_node push sub
      exact ⟨grown, _, g, (core.result.Result.Ok.inj e).symm, map_read read, placed⟩
    | Nil =>
      obtain ⟨pool, push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨last, sub, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨grown, placed⟩ := pushed_node push sub
      exact ⟨grown, _, (core.result.Result.Ok.inj e).symm, placed⟩
    | BigInt b =>
      obtain ⟨node, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨pool, push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨last, sub, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨(pushed_node push sub).1, trivial⟩
    | FloatBits b =>
      obtain ⟨pool, push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨last, sub, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨(pushed_node push sub).1, trivial⟩
    | LiteralRef l =>
      simp only [lift, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨List.prefix_rfl, trivial⟩
    | _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective run)).1

private theorem push_get {α : Type} {xs ys : alloc.vec.Vec α} {x : α} (push : xs.push x = ok ys) {j : Nat} :
    (j < xs.val.length → ys.val[j]? = xs.val[j]?) ∧ (j = xs.val.length → ys.val[j]? = some x) := by
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  refine ⟨fun h => List.getElem?_append_left h, fun h => ?_⟩
  subst h
  rw [List.getElem?_append_right (le_refl _)]
  simp

theorem lower_record_image {declared : beam.NativeRecordDef} {mc : ssa.program.ModCtx}
    {old new : alloc.vec.Vec ssa.LitNode} {row : ssa.SsaRecordDef}
    (run : ssa.program.lower_record declared mc old = ok (.Ok row, new)) :
    old.val <+: new.val ∧ RowOf mc.mod_atom mc.atom_map.val new.val declared row := by
  unfold ssa.program.lower_record ssa.program.lower_record_loop at run
  dsimp only at run
  refine loop_success _
    (fun (c : alloc.vec.Vec ssa.LitNode × alloc.vec.Vec U32 × alloc.vec.Vec (Option U32) × Usize) =>
      old.val <+: c.1.val ∧ c.2.1.val.length = c.2.2.2.val ∧ c.2.2.1.val.length = c.2.2.2.val ∧
      c.2.2.2.val ≤ declared.field_atoms.val.length ∧ c.2.2.2.val ≤ declared.field_defaults.val.length ∧
      ∀ (j : Nat) (key : U32) (value : Option beam.BeamArg), j < c.2.2.2.val →
        declared.field_atoms.val[j]? = some key → declared.field_defaults.val[j]? = some value →
        ∃ atom id, mc.atom_map.val[key.val]? = some atom ∧ c.2.1.val[j]? = some atom ∧
          c.2.2.1.val[j]? = some id ∧ DefaultOf mc.atom_map.val c.1.val value id)
    (fun (res : core.result.Result ssa.SsaRecordDef beamc_core.CompileError × alloc.vec.Vec ssa.LitNode) =>
      ∀ row, res.1 = .Ok row → old.val <+: res.2.val ∧
        RowOf mc.mod_atom mc.atom_map.val res.2.val declared row)
    ?_ ?_ (old, alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len declared.field_atoms),
      alloc.vec.Vec.with_capacity (Option U32) (alloc.vec.Vec.len declared.field_defaults), 0#usize) _
    ⟨List.prefix_rfl, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      by simp, by simp, fun j _ _ h => absurd h (by simp)⟩ run row rfl
  · rintro ⟨pool, atoms, defaults, k⟩ next ⟨grown, atomsLen, defaultsLen, inAtoms, inDefaults, fields⟩ step
    dsimp only at grown atomsLen defaultsLen inAtoms inDefaults fields
    simp only [ssa.program.lower_record_loop.body] at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨key, keyRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨atom, atomRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨atoms', atomPush, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨value, valueRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, pool'⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        | Ok id =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue id)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨defaults', defaultPush, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨k', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          obtain ⟨more, default⟩ := default_node_image lowered
          have k'Val := BeamcProofs.Ssa.add1_ok _ _ advance
          obtain ⟨keyIn, keyEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ keyRead
          obtain ⟨valueIn, valueEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ valueRead
          have aLen : atoms'.val.length = atoms.val.length + 1 := by rw [BeamcProofs.Ssa.push_ok _ _ _ atomPush]; simp
          have dLen : defaults'.val.length = defaults.val.length + 1 := by
            rw [BeamcProofs.Ssa.push_ok _ _ _ defaultPush]; simp
          refine ⟨grown.trans more, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, ?_⟩
          intro j key' value' small keyAt valueAt
          dsimp only at small ⊢
          by_cases before : j < k.val
          · obtain ⟨atom0, id0, mapped, atomAt, idAt, default0⟩ := fields j key' value' before keyAt valueAt
            exact ⟨atom0, id0, mapped, by rw [(push_get atomPush).1 (by omega)]; exact atomAt,
              by rw [(push_get defaultPush).1 (by omega)]; exact idAt, default0.grow more⟩
          · obtain rfl : j = k.val := by omega
            rw [List.getElem?_eq_getElem keyIn, keyEq] at keyAt
            rw [List.getElem?_eq_getElem valueIn, valueEq] at valueAt
            obtain rfl := Option.some.inj keyAt
            obtain rfl := Option.some.inj valueAt
            exact ⟨atom, id, map_read atomRead, (push_get atomPush).2 atomsLen.symm,
              (push_get defaultPush).2 defaultsLen.symm, default⟩
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, atoms, defaults, k⟩ out ⟨grown, atomsLen, defaultsLen, inAtoms, inDefaults, fields⟩ step
      row success
    dsimp only at grown atomsLen defaultsLen inAtoms inDefaults fields
    -- both exits build the row from the fields read so far, at the end of one of the two lists
    have finish : ∀ nameId : U32,
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) mc.atom_map
          (UScalar.cast .Usize declared.name_atom) = ok nameId →
        k.val = min declared.field_atoms.val.length declared.field_defaults.val.length →
        out = (.Ok { mod_atom := mc.mod_atom, name_atom := nameId, exported := declared.exported,
          field_atoms := atoms, field_defaults := defaults }, pool) →
        old.val <+: out.2.val ∧ RowOf mc.mod_atom mc.atom_map.val out.2.val declared row := by
      intro nameId nameRead ended e
      subst e
      obtain rfl := core.result.Result.Ok.inj success
      refine ⟨grown, rfl, map_read nameRead, rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩
      intro j key value keyAt valueAt
      have := (List.getElem?_eq_some_iff.mp keyAt).1
      have := (List.getElem?_eq_some_iff.mp valueAt).1
      exact fields j key value (by omega) keyAt valueAt
    simp only [ssa.program.lower_record_loop.body] at step
    split at step
    · rename_i inA
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
          subst out
          cases success
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · rename_i outD
        simp only [lift, bind_ok] at step
        obtain ⟨nameId, nameRead, step⟩ := (bind_eq_ok _ _ _).mp step
        have : ¬ k.val < declared.field_defaults.val.length := outD
        exact finish nameId nameRead (by omega) (ControlFlow.done.inj (Result.ok_injective step)).symm
    · rename_i outA
      simp only [lift, bind_ok] at step
      obtain ⟨nameId, nameRead, step⟩ := (bind_eq_ok _ _ _).mp step
      have : ¬ k.val < declared.field_atoms.val.length := outA
      exact finish nameId nameRead (by omega) (ControlFlow.done.inj (Result.ok_injective step)).symm

/-! ## A module's declarations -/

/-- The rows of one module, in the order of its declarations. -/
def PartOf (modAtom : U32) (map : List U32) (pool : List ssa.LitNode) (m : beam.BeamModule)
    (part : List ssa.SsaRecordDef) : Prop :=
  part.length = m.records.val.length ∧ ∀ (j : Nat) declared, m.records.val[j]? = some declared →
    ∃ row, part[j]? = some row ∧ RowOf modAtom map pool declared row

theorem PartOf.grow {modAtom : U32} {map : List U32} {pool pool' : List ssa.LitNode} {m : beam.BeamModule}
    {part : List ssa.SsaRecordDef} (image : PartOf modAtom map pool m part) (grown : pool <+: pool') :
    PartOf modAtom map pool' m part :=
  ⟨image.1, fun j declared found => (image.2 j declared found).imp fun _ row => ⟨row.1, row.2.grow grown⟩⟩

theorem lower_module_records_image {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {old new : alloc.vec.Vec ssa.LitNode} {rows out : alloc.vec.Vec ssa.SsaRecordDef}
    (run : ssa.program.lower_module_records m mc old rows = ok (.Ok (), new, out)) :
    old.val <+: new.val ∧ ∃ part, out.val = rows.val ++ part ∧
      PartOf mc.mod_atom mc.atom_map.val new.val m part := by
  unfold ssa.program.lower_module_records ssa.program.lower_module_records_loop at run
  refine loop_success _
    (fun (c : alloc.vec.Vec ssa.LitNode × alloc.vec.Vec ssa.SsaRecordDef × Usize) =>
      old.val <+: c.1.val ∧ c.2.2.val ≤ m.records.val.length ∧ ∃ part, c.2.1.val = rows.val ++ part ∧
        part.length = c.2.2.val ∧ ∀ (j : Nat) declared, j < c.2.2.val → m.records.val[j]? = some declared →
          ∃ row, part[j]? = some row ∧ RowOf mc.mod_atom mc.atom_map.val c.1.val declared row)
    (fun (res : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef) => res.1 = .Ok () → old.val <+: res.2.1.val ∧
      ∃ part, res.2.2.val = rows.val ++ part ∧ PartOf mc.mod_atom mc.atom_map.val res.2.1.val m part)
    ?_ ?_ (old, rows, 0#usize) _ ⟨List.prefix_rfl, by simp, [], by simp, by simp, fun j _ h => absurd h (by simp)⟩ run rfl
  · rintro ⟨pool, acc, k⟩ next ⟨grown, within, part, accEq, width, image⟩ step
    dsimp only at grown within accEq width image
    simp only [ssa.program.lower_module_records_loop.body] at step
    split at step
    · obtain ⟨declared, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, pool'⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok row =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue row)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨acc', push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨more, rowImage⟩ := lower_record_image lowered
        have k'Val := BeamcProofs.Ssa.add1_ok _ _ advance
        obtain ⟨inside, declaredEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
        refine ⟨grown.trans more, by dsimp only; omega, part ++ [row], ?_, ?_, ?_⟩
        · dsimp only
          rw [BeamcProofs.Ssa.push_ok _ _ _ push, accEq, List.append_assoc]
        · dsimp only
          rw [List.length_append, List.length_singleton]
          omega
        · intro j declared' small found
          dsimp only at small ⊢
          by_cases before : j < k.val
          · obtain ⟨row0, rowAt, image0⟩ := image j declared' before found
            exact ⟨row0, by rw [List.getElem?_append_left (by omega)]; exact rowAt, image0.grow more⟩
          · obtain rfl : j = k.val := by omega
            rw [List.getElem?_eq_getElem inside, declaredEq] at found
            obtain rfl := Option.some.inj found
            exact ⟨row, by rw [List.getElem?_append_right (by omega), width]; simp, rowImage⟩
    · cases Result.ok_injective step
  · rintro ⟨pool, acc, k⟩ out ⟨grown, within, part, accEq, width, image⟩ step success
    dsimp only at grown within accEq width image
    simp only [ssa.program.lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i finished
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have : ¬ k.val < m.records.val.length := finished
      refine ⟨grown, part, accEq, by omega, fun j declared found => ?_⟩
      exact image j declared (by have := (List.getElem?_eq_some_iff.mp found).1; omega) found

theorem resolve_row_image {m : beam.BeamModule} {exports deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {old new : alloc.vec.Vec ssa.LitNode}
    {rows out : alloc.vec.Vec ssa.SsaRecordDef}
    (run : ssa.program.resolve_module_tables_row m exports deferred ctx old rows =
      ok (.Ok (), after, new, out)) :
    after.mod_atom = ctx.mod_atom ∧ after.atom_map = ctx.atom_map ∧ old.val <+: new.val ∧
      ∃ part, out.val = rows.val ++ part ∧ PartOf ctx.mod_atom ctx.atom_map.val new.val m part := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨status, pool, acc⟩, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e, tail⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl, tail'⟩ := Prod.mk.inj tail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail'
    subst e
    obtain ⟨grown, part, accEq, image⟩ := lower_module_records_image lowered
    exact ⟨rfl, rfl, grown, part, accEq, image⟩

/-! ## The program's table -/

/-- `records` is the modules' declarations in module order, each module's under its own atom map. -/
def TableOf (modules : List beam.BeamModule) (mods : List ssa.program.ModCtx) (pool : List ssa.LitNode)
    (records : List ssa.SsaRecordDef) : Prop :=
  ∃ parts : List (List ssa.SsaRecordDef), records = parts.flatten ∧ parts.length = modules.length ∧
    ∀ (k : Nat) m, modules[k]? = some m → ∃ ctx part, mods[k]? = some ctx ∧ parts[k]? = some part ∧
      PartOf ctx.mod_atom ctx.atom_map.val pool m part

theorem resolve_tables_image {prog : BeamcCore.Lift.beam.BeamProgram} {exports deferred : Slice (U64 × U32)}
    {mods after : Slice ssa.program.ModCtx} {old new : alloc.vec.Vec ssa.LitNode}
    {records : alloc.vec.Vec ssa.SsaRecordDef}
    (run : ssa.program.resolve_module_tables prog exports deferred mods old = ok (.Ok records, after, new)) :
    TableOf prog.modules.val after.val new.val records.val := by
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine loop_success _
    (fun (c : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode × alloc.vec.Vec ssa.SsaRecordDef × Usize) =>
      c.2.2.2.val ≤ prog.modules.val.length ∧ ∃ parts : List (List ssa.SsaRecordDef),
        c.2.2.1.val = parts.flatten ∧ parts.length = c.2.2.2.val ∧
        ∀ (k : Nat) m, k < c.2.2.2.val → prog.modules.val[k]? = some m →
          ∃ ctx part, c.1.val[k]? = some ctx ∧ parts[k]? = some part ∧
            PartOf ctx.mod_atom ctx.atom_map.val c.2.1.val m part)
    (fun (res : core.result.Result (alloc.vec.Vec ssa.SsaRecordDef) beamc_core.CompileError ×
        Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode) =>
      ∀ r, res.1 = .Ok r → TableOf prog.modules.val res.2.1.val res.2.2.val r.val)
    ?_ ?_ (mods, old, alloc.vec.Vec.new ssa.SsaRecordDef, 0#usize) _ ⟨by simp, [], by simp [alloc.vec.Vec.new], by simp, fun k _ h => absurd h (by simp)⟩ run
    records rfl
  · rintro ⟨current, pool, acc, mi⟩ next ⟨within, parts, accEq, width, image⟩ step
    dsimp only at within accEq width image
    simp only [ssa.program.resolve_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨m, moduleRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ctx, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, ctx', pool', acc'⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => cases Result.ok_injective step
      | Ok u =>
        cases u
        obtain ⟨mi', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        unfold Slice.index_mut_usize at indexed
        obtain ⟨before, fetched, indexed⟩ := (bind_eq_ok _ _ _).mp indexed
        obtain ⟨ctxIn, ctxEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective indexed)
        obtain ⟨sameAtom, sameMap, more, part, acc'Eq, partImage⟩ := resolve_row_image lowered
        obtain ⟨moduleIn, moduleEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleRead
        have mi'Val := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨by dsimp only; omega, parts ++ [part], ?_, ?_, ?_⟩
        · dsimp only
          rw [acc'Eq, accEq, List.flatten_append]
          simp
        · dsimp only
          rw [List.length_append, List.length_singleton]
          omega
        · intro k m' small found
          dsimp only at small ⊢
          by_cases earlier : k < mi.val
          · obtain ⟨ctx0, part0, ctxAt, partAt, image0⟩ := image k m' earlier found
            refine ⟨ctx0, part0, ?_, by rw [List.getElem?_append_left (by omega)]; exact partAt,
              image0.grow more⟩
            rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]
            exact ctxAt
          · obtain rfl : k = mi.val := by omega
            rw [List.getElem?_eq_getElem moduleIn, moduleEq] at found
            obtain rfl := Option.some.inj found
            refine ⟨ctx', part, ?_, by rw [List.getElem?_append_right (by omega), width]; simp, ?_⟩
            · rw [Slice.set_val_eq, List.getElem?_set_self ctxIn]
            · rw [sameAtom, sameMap]; exact partImage
  · rintro ⟨current, pool, acc, mi⟩ out ⟨within, parts, accEq, width, image⟩ step r success
    dsimp only at within accEq width image
    simp only [ssa.program.resolve_module_tables_loop.body] at step
    split at step
    · rename_i finished
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      have ended : mi.val = prog.modules.val.length := by rw [finished]; exact alloc.vec.Vec.len_val _
      exact ⟨parts, accEq, by omega, fun k m found =>
        image k m (by have := (List.getElem?_eq_some_iff.mp found).1; omega) found⟩
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step

/-- **The prepared record table is the modules' declarations.** -/
theorem prepared_records {prog : BeamcCore.Lift.beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    TableOf prog.modules.val plan.ctx.mods.val plan.literals.val plan.records.val := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, keys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, keys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        cases d
        case' false =>
          simp only [Bool.false_eq_true, ite_false] at prepared
        case' true =>
          simp only [ite_true] at prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        all_goals
          obtain ⟨⟨resolved, _, _⟩, resolve, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
            rw [bind_ok] at prepared
            obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective prepared)).symm
            exact resolve_tables_image resolve

end BeamcProofs.Top.LiftRecordRows
