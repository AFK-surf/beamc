/-
`DECODE-PROJ` on the narrow build (`Stmt.sourceProjects`): the reference front end
(`LiftSourceNames.projectModules`) accepts every program the certified build compiles.

The per-module facts come from three places:
* `beam::decode_module` (`validate_module` → `check_labels` / `check_instr_operands`): every
  instruction has its opcode's operand count and kinds, its atoms, registers and labels in range
  (`Frontend.decode_module_operands`, `Top.Loader`);
* the narrow check (`ssa::program::check_narrow`): every instruction is admitted (`LiftAdmit.Admitted`)
  (`first_wide_module`), and the module tables are `TablesNarrow`
  (`first_untabled_module`: no lambda, native record declarations `record_narrow` accepts, the atom table starts with the module
  name and has no repeated text, imports name atoms of the table, every `call_ext_only` has its
  import's arity, every export names an atom and a defined label, no label is defined twice, no
  two modules share a name);
* `lift_prepare`: the atoms are names of the linked table (`READ-IMM-LINK`), the module atom is
  the atom map's first entry (`NarrowFacts.prepared_mod_atoms`), every module has a context.
-/
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.LoaderShapeDecode
import BeamcProofs.Top.Pipeline
import BeamcProofs.Top.Fragment
import BeamcProofs.Lift.AtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Top.LiftHopF0CallArity
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Frontend.DecodeSoundness
import BeamcProofs.Frontend.ConformanceUnique
import BeamcProofs.Frontend.DecodeLiterals
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! ### The tables the narrow build accepts -/

/-- A record field default the narrow build accepts (`default_narrow`): absent, an integer, `[]`
or an atom of the table. -/
def DefaultNarrow (atoms : Nat) : Option BeamArg → Prop
  | none => True
  | some (.Atom i) => i.val < atoms
  | some (.LiteralInt _) => True
  | some .Nil => True
  | some _ => False

/-- What `record_narrow` checks of declaration `r`. -/
def RecordNarrow (m : BeamModule) (r : Nat) : Prop :=
  ∃ (hr : r < m.records.val.length),
    m.records.val[r].name_atom.val < m.atoms.val.length ∧
    m.records.val[r].field_atoms.val.length = m.records.val[r].field_defaults.val.length ∧
    (∀ q (hq : q < m.records.val.length), q ≠ r → m.records.val[q].name_atom ≠ m.records.val[r].name_atom) ∧
    ∀ k (hk : k < m.records.val[r].field_atoms.val.length),
      m.records.val[r].field_atoms.val[k].val < m.atoms.val.length ∧
      (∀ l (hl : l < m.records.val[r].field_atoms.val.length), k < l →
        m.records.val[r].field_atoms.val[l] ≠ m.records.val[r].field_atoms.val[k]) ∧
      ∃ d, m.records.val[r].field_defaults.val[k]? = some d ∧ DefaultNarrow m.atoms.val.length d

/-- What `tables_narrow` checks of a module (`crates/beamc-core/src/ssa/program.rs`). -/
structure TablesNarrow (m : BeamModule) : Prop where
  funAtoms : ∀ e ∈ m.funs.val, e.fun_atom.val < m.atoms.val.length
  funLabels : ∀ e ∈ m.funs.val, LabelDefined m e.label.val
  funFree : ∀ e ∈ m.funs.val, e.num_free.val ≤ e.arity.val
  records : ∀ j < m.records.val.length, RecordNarrow m j
  moduleAtom : m.atoms.val[0]? = some m.«name»
  imports : ∀ e ∈ m.imports.val, e.mod_atom.val < m.atoms.val.length ∧
    e.fun_atom.val < m.atoms.val.length
  callArity : ∀ ins ∈ m.code.val, ins.opcode.val = 78 → ∀ a i : U64,
    ins.args.val = [.Unsigned a, .Unsigned i] →
      ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val = a.val
  bif0 : ∀ ins ∈ m.code.val, ins.opcode.val = 9 → ∀ (i : U64) (d : BeamArg), ins.args.val = [.Unsigned i, d] →
    ∃ e funText, m.imports.val[i.val]? = some e ∧ e.arity.val = 0 ∧
      m.atoms.val[e.mod_atom.val]? = some "erlang" ∧ m.atoms.val[e.fun_atom.val]? = some funText ∧
      (funText = "self" ∨ funText = "node")
  makeFunFits : ∀ ins ∈ m.code.val, ins.opcode.val = 171 → ∀ (i : U64) (d : BeamArg) (l : alloc.vec.Vec BeamArg),
    ins.args.val = [.Unsigned i, d, .List l] →
      ∃ fe, m.funs.val[i.val]? = some fe ∧ l.val.length = fe.num_free.val
  exportAtoms : ∀ e ∈ m.exports.val, e.fun_atom.val < m.atoms.val.length
  exportLabels : ∀ e ∈ m.exports.val, LabelDefined m e.label.val
  labelsUnique : ((labels m).map Prod.fst).Nodup

/-! ### `tables_narrow` and `first_untabled_module` (`ssa::program`) -/

section NarrowTables

open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)

private theorem nt_vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem nt_slt {α : Type} {s : Slice α} {i : Usize} :
    i < Slice.len s ↔ i.val < s.val.length := by
  simp [Slice.len]

private theorem nt_op_label : beam.opcodes.OP_LABEL = 1#u16 := by rw [beam.opcodes.OP_LABEL]

private theorem nt_op_call_ext_only : beam.opcodes.OP_CALL_EXT_ONLY = 78#u16 := by
  rw [beam.opcodes.OP_CALL_EXT_ONLY]

private theorem nt_cast_u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

private theorem nt_cast_u32_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq] at *
  omega

/-- `as_str` is the string's UTF-8 bytes. -/
theorem as_str_val {s : String} {x : Str} (h : _root_.alloc.string.String.as_str s = ok x) :
    x.val = beamc_core.utf8Bytes s := by
  unfold _root_.alloc.string.String.as_str _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at h
  split at h
  · rw [← Result.ok_injective h, Slice.from_val]
  · simp at h

/-- `&str` equality of two `as_str` views is equality of the strings. -/
theorem str_eq_iff {s t : String} {x y : Str} {b : Bool}
    (hx : _root_.alloc.string.String.as_str s = ok x) (hy : _root_.alloc.string.String.as_str t = ok y)
    (h : _root_.Str.Insts.CoreCmpPartialEqStr.eq x y = ok b) : b = true ↔ s = t := by
  unfold _root_.Str.Insts.CoreCmpPartialEqStr.eq at h
  rw [← Result.ok_injective h, as_str_val hx, as_str_val hy]
  constructor
  · intro e; exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj (by simpa using e)
  · intro e; subst e; simp

/-- `label_number` reads the label a `label` instruction defines (`labelAt`). -/
theorem label_number_map {ins : BeamInstr} {o : Option U64}
    (h : BeamcCore.Lift.ssa.program.label_number ins = ok o) : o.map (·.val) = labelAt ins := by
  unfold BeamcCore.Lift.ssa.program.label_number at h
  dsimp only at h
  by_cases hop : ins.opcode = beam.opcodes.OP_LABEL
  · rw [if_pos hop] at h
    have opv : ins.opcode.val = 1 := by rw [hop, nt_op_label]; rfl
    by_cases hlen : alloc.vec.Vec.len ins.args = 1#usize
    · rw [if_pos hlen] at h
      have len1 : ins.args.val.length = 1 := by
        have := congrArg UScalar.val hlen; rw [nt_vlen] at this; exact this
      obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, e0⟩ := vidx_ok _ _ _ hba
      obtain ⟨a, ha⟩ : ∃ a, ins.args.val = [a] := List.length_eq_one_iff.mp len1
      have : ba = a := by rw [e0]; simp [ha]
      subst this
      unfold labelAt
      rw [opv, ha]
      cases ba <;> simp at h <;> subst h <;> rfl
    · rw [if_neg hlen] at h
      cases Result.ok_injective h
      unfold labelAt
      split
      · next label hop' hargs =>
        exact absurd (UScalar.eq_of_val_eq (by rw [nt_vlen, hargs]; rfl)) hlen
      · rfl
  · rw [if_neg hop] at h
    cases Result.ok_injective h
    unfold labelAt
    split
    · next label hop' hargs =>
      exact absurd (UScalar.eq_of_val_eq (by rw [nt_op_label]; exact hop')) hop
    · rfl

/-- A label `labelAt` reads is one a `label` instruction defines. -/
theorem labelAt_some {ins : BeamInstr} {n : Nat} (h : labelAt ins = some n) :
    ins.opcode = beam.opcodes.OP_LABEL ∧
      ∃ v : U64, ins.args.val[0]? = some (.Unsigned v) ∧ v.val = n := by
  unfold labelAt at h
  split at h
  · next label hop hargs =>
    cases h
    exact ⟨by rw [nt_op_label]; exact UScalar.eq_of_val_eq hop, label, by rw [hargs]; rfl, rfl⟩
  · cases h

/-- `label_from code start l`: `true` names a `label` instruction defining `l`; `false` means no
instruction at `start` or later defines it. -/
theorem label_from_spec {code : Slice BeamInstr} {start : Usize} {l : U64} {b : Bool}
    (h : BeamcCore.Lift.ssa.program.label_from code start l = ok b) :
    (b = true → ∃ j, ∃ (_ : j < code.val.length), labelAt code.val[j] = some l.val) ∧
    (b = false → ∀ j (hj : j < code.val.length), start.val ≤ j → labelAt code.val[j] ≠ some l.val) := by
  unfold BeamcCore.Lift.ssa.program.label_from BeamcCore.Lift.ssa.program.label_from_loop at h
  refine post_loop (invariant := fun (st : Bool × Usize) => start.val ≤ st.2.val ∧
      (st.1 = true → ∃ j, ∃ (_ : j < code.val.length), labelAt code.val[j] = some l.val) ∧
      (st.1 = false → ∀ j (hj : j < code.val.length), start.val ≤ j → j < st.2.val →
        labelAt code.val[j] ≠ some l.val))
    (property := fun b : Bool =>
      (b = true → ∃ j, ∃ (_ : j < code.val.length), labelAt code.val[j] = some l.val) ∧
      (b = false → ∀ j (hj : j < code.val.length), start.val ≤ j → labelAt code.val[j] ≠ some l.val))
    (by dsimp only; exact ⟨Nat.le_refl _, (fun e => absurd e (by decide)), fun _ j _ a1 a2 => absurd a2 (by omega)⟩)
    ?_ b h
  rintro ⟨found, k⟩ ⟨le, tr, fl⟩ out stepped
  dsimp only at le tr fl ⊢
  unfold BeamcCore.Lift.ssa.program.label_from_loop.body at stepped
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · rename_i lt
      have lt' : k.val < code.val.length := nt_slt.mp lt
      obtain ⟨bi, hbi, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hbi
      obtain ⟨o, ho, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      have om := label_number_map ho
      obtain ⟨found1, hf1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨k1, hk1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have kv := add1_ok _ _ hk1
      dsimp only [flow]
      cases o with
      | none =>
        obtain rfl := Result.ok_injective hf1
        refine ⟨by omega, (fun e => absurd e (by decide)), fun _ j hj a1 a2 => ?_⟩
        rcases Nat.lt_or_ge j k.val with c | c
        · exact fl rfl j hj a1 c
        · have : j = k.val := by omega
          subst this
          rw [← om]; simp
      | some m =>
        dsimp only at hf1
        by_cases e : m = l
        · rw [if_pos e] at hf1
          obtain rfl := Result.ok_injective hf1
          refine ⟨by omega, fun _ => ⟨k.val, lt', ?_⟩, (fun e => absurd e (by decide))⟩
          rw [← om, e]; rfl
        · rw [if_neg e] at hf1
          obtain rfl := Result.ok_injective hf1
          refine ⟨by omega, (fun e => absurd e (by decide)), fun _ j hj a1 a2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with c | c
          · exact fl rfl j hj a1 c
          · have : j = k.val := by omega
            subst this
            rw [← om]
            intro hm
            exact e (UScalar.eq_of_val_eq (by simpa using hm))
    · rename_i ge
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      have ge' : code.val.length ≤ k.val := by
        have : ¬ k.val < code.val.length := fun x => ge (nt_slt.mpr x)
        omega
      exact ⟨tr, fun _ j hj a1 => fl rfl j hj a1 (by omega)⟩
  · simp only [↓reduceIte] at stepped
    obtain rfl := Result.ok_injective stepped
    dsimp only [flow]
    exact ⟨tr, (fun e => absurd e (by decide))⟩

/-- A list whose `f`-values never repeat at a later position has a duplicate-free `filterMap`. -/
theorem filterMap_nodup_of {α : Type} (f : α → Option Nat) : ∀ (xs : List α),
    (∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → ∀ n,
      f xs[i] = some n → f xs[j] ≠ some n) →
    (xs.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    have tail : (t.filterMap f).Nodup := filterMap_nodup_of f t (fun i j hi hj lt n fi fj =>
      h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) n (by simpa using fi)
        (by simpa using fj))
    rw [List.filterMap_cons]
    cases fa : f a with
    | none => exact tail
    | some n =>
      refine List.nodup_cons.mpr ⟨?_, tail⟩
      intro mem
      obtain ⟨b, bm, fb⟩ := List.mem_filterMap.mp mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem bm
      exact h 0 (j + 1) (by simp) (by simp; omega) (by omega) n (by simpa using fa)
        (by simpa using fb)

/-- The label numbers of `labels m` are the `labelAt` of the code, in order. -/
theorem labels_fst (m : BeamModule) : (labels m).map Prod.fst = m.code.val.filterMap labelAt := by
  unfold labels
  suffices ∀ (l : List BeamInstr) (n : Nat),
      ((l.zipIdx n).filterMap fun (ins, pc) => (labelAt ins).map (·, pc)).map Prod.fst =
        l.filterMap labelAt from this _ 0
  intro l
  induction l with
  | nil => intro n; rfl
  | cons a t ih =>
    intro n
    cases h : labelAt a <;> simp [List.zipIdx_cons, List.filterMap_cons, h, ih]

/-- `repeated_label` answers `false` only on code whose labels are defined once. -/
theorem repeated_label_false {code : Slice BeamInstr}
    (h : BeamcCore.Lift.ssa.program.repeated_label code = ok false) :
    (code.val.filterMap labelAt).Nodup := by
  unfold BeamcCore.Lift.ssa.program.repeated_label BeamcCore.Lift.ssa.program.repeated_label_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = false →
      ∀ j (hj : j < code.val.length), j < st.2.val → ∀ n, labelAt code.val[j] = some n →
        ∀ i (hi : i < code.val.length), j < i → labelAt code.val[i] ≠ some n)
    (property := fun r : Bool => r = false →
      ∀ j (hj : j < code.val.length), ∀ n, labelAt code.val[j] = some n →
        ∀ i (hi : i < code.val.length), j < i → labelAt code.val[i] ≠ some n)
    (by dsimp only; exact fun _ j _ lt => absurd lt (by simp)) ?_ false h
  · exact filterMap_nodup_of labelAt code.val
      (fun i j hi hj lt n fi => done rfl i hi n fi j hj lt)
  · rintro ⟨bad, j⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.repeated_label_loop.body at stepped
    cases bad
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : j.val < code.val.length := nt_slt.mp lt
        obtain ⟨bi, hbi, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hbi
        obtain ⟨o, ho, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        have om := label_number_map ho
        obtain ⟨b1, hb1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨j1, hj1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have jv := add1_ok _ _ hj1
        dsimp only [flow]
        intro f0 j' hj' lt2 n hn i hi ji
        subst f0
        rcases Nat.lt_or_ge j' j.val with c | c
        · exact inv rfl j' hj' c n hn i hi ji
        · have : j' = j.val := by omega
          subst this
          cases o with
          | none => rw [← om] at hn; simp at hn
          | some l =>
            dsimp only at hb1
            obtain ⟨i1, hi1, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
            obtain ⟨b, hb, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
            have i1v := add1_ok _ _ hi1
            cases b
            · have := (label_from_spec hb).2 rfl i hi (by omega)
              rw [← om] at hn
              have nv : l.val = n := by simpa using hn
              rw [← nv]; exact this
            · simp at hb1
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        have ge' : code.val.length ≤ j.val := by
          have : ¬ j.val < code.val.length := fun x => ge (nt_slt.mpr x)
          omega
        intro _ j' hj' n hn i hi ji
        exact inv rfl j' hj' (by omega) n hn i hi ji
    · simp only [↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e

/-- A `call_ext_only` (78) with two unsigned operands has its import's arity. -/
def CallArity (imports : alloc.vec.Vec ImportEntry) (ins : BeamInstr) : Prop :=
  ins.opcode.val = 78 → ∀ a i : U64, ins.args.val = [.Unsigned a, .Unsigned i] →
    ∃ e, imports.val[i.val]? = some e ∧ e.arity.val = a.val

/-- `call_arity_ok` answers `true` only on an instruction meeting `CallArity`. -/
theorem call_arity_true {mm : BeamModule} {ins : BeamInstr}
    (h : BeamcCore.Lift.ssa.program.call_arity_ok mm ins = ok true) : CallArity mm.imports ins := by
  intro op a i args
  unfold BeamcCore.Lift.ssa.program.call_arity_ok at h
  dsimp only at h
  have opE : ins.opcode = beam.opcodes.OP_CALL_EXT_ONLY := by
    rw [nt_op_call_ext_only]; exact UScalar.eq_of_val_eq op
  rw [if_pos opE] at h
  have lenE : alloc.vec.Vec.len ins.args = 2#usize :=
    UScalar.eq_of_val_eq (by rw [nt_vlen, args]; rfl)
  rw [if_pos lenE] at h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, e0⟩ := vidx_ok _ _ _ hb0
  have : b0 = .Unsigned a := by rw [e0]; simp [args]
  subst this
  dsimp only at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, e1⟩ := vidx_ok _ _ _ hb1
  have : b1 = .Unsigned i := by rw [e1]; simp [args]
  subst this
  simp only [lift, bind_ok] at h
  split at h
  · rename_i ilt
    have ilt' : i.val < mm.imports.val.length := by
      have : i.val < (UScalar.cast .U64 (alloc.vec.Vec.len mm.imports)).val := ilt
      rw [UScalar.cast_val_eq, nt_vlen] at this
      exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
    have ci : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := (alloc.vec.Vec.len mm.imports).hBounds
      rw [nt_vlen] at this
      omega
    obtain ⟨ie, hie, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hie
    have e := Result.ok_injective h
    simp only [decide_eq_true_eq] at e
    refine ⟨_, List.getElem?_eq_getElem ilt', ?_⟩
    have e2 := congrArg UScalar.val e
    rw [nt_cast_u32_u64] at e2
    rw [← e2]
    simp only [ci]
  · cases Result.ok_injective h

/-- A `bif0` (9) with an unsigned import operand names `erlang:self/0` or `erlang:node/0`. -/
def Bif0Named (atoms : alloc.vec.Vec String) (imports : alloc.vec.Vec ImportEntry) (ins : BeamInstr) : Prop :=
  ins.opcode.val = 9 → ∀ (i : U64) (d : BeamArg), ins.args.val = [.Unsigned i, d] →
    ∃ e funText, imports.val[i.val]? = some e ∧ e.arity.val = 0 ∧
      atoms.val[e.mod_atom.val]? = some "erlang" ∧ atoms.val[e.fun_atom.val]? = some funText ∧
      (funText = "self" ∨ funText = "node")

private theorem nt_op_bif0 : beam.opcodes.OP_BIF0 = 9#u16 := by rw [beam.opcodes.OP_BIF0]

private theorem nt_text_eq {s : String} {t : Str} (lit : String) (view : beamc_core.utf8Bytes lit = t.val)
    (h : _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok true) : s = lit := by
  unfold _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at h
  have same := Result.ok_injective h
  rw [← view] at same
  exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj (by simpa using same)

/-- `import_is_bif0` answers `true` only on `erlang:self/0` and `erlang:node/0`. -/
theorem import_is_bif0_true {mm : BeamModule} {e : ImportEntry}
    (h : BeamcCore.Lift.ssa.program.import_is_bif0 mm e = ok true) :
    ∃ funText, e.arity.val = 0 ∧ mm.atoms.val[e.mod_atom.val]? = some "erlang" ∧
      mm.atoms.val[e.fun_atom.val]? = some funText ∧ (funText = "self" ∨ funText = "node") := by
  unfold BeamcCore.Lift.ssa.program.import_is_bif0 at h
  simp only [lift, bind_ok] at h
  split at h
  swap
  · cases Result.ok_injective h
  rename_i nullary
  split at h
  swap
  · cases Result.ok_injective h
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨modText, hmod, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨modIn, modIs⟩ := vidx_ok _ _ _ hmod
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨funText, hfun, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨funIn, funIs⟩ := vidx_ok _ _ _ hfun
  have erlang := nt_text_eq "erlang" (by first | rfl | decide +kernel) hb
  refine ⟨funText, by simp [nullary], ?_, ?_, ?_⟩
  · rw [← erlang, modIs, ← nt_cast_u32_usize]
    exact List.getElem?_eq_getElem modIn
  · rw [funIs, ← nt_cast_u32_usize]
    exact List.getElem?_eq_getElem funIn
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (nt_text_eq "node" (by first | rfl | decide +kernel) h)
    · exact .inl (nt_text_eq "self" (by first | rfl | decide +kernel) hb1)

/-- `call_arity_ok` answers `true` only on an instruction meeting `Bif0Named`. -/
theorem bif0_named_true {mm : BeamModule} {ins : BeamInstr}
    (h : BeamcCore.Lift.ssa.program.call_arity_ok mm ins = ok true) : Bif0Named mm.atoms mm.imports ins := by
  intro op i d args
  unfold BeamcCore.Lift.ssa.program.call_arity_ok at h
  dsimp only at h
  have opE : ins.opcode = beam.opcodes.OP_BIF0 := by
    rw [nt_op_bif0]; exact UScalar.eq_of_val_eq op
  have opNe : ¬ ins.opcode = beam.opcodes.OP_CALL_EXT_ONLY := by
    rw [opE, nt_op_bif0, nt_op_call_ext_only]; decide
  rw [if_neg opNe, if_pos opE] at h
  have lenE : alloc.vec.Vec.len ins.args = 2#usize :=
    UScalar.eq_of_val_eq (by rw [nt_vlen, args]; rfl)
  rw [if_pos lenE] at h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, e0⟩ := vidx_ok _ _ _ hb0
  have : b0 = .Unsigned i := by rw [e0]; simp [args]
  subst this
  simp only [lift, bind_ok] at h
  split at h
  · rename_i ilt
    have ilt' : i.val < mm.imports.val.length := by
      have : i.val < (UScalar.cast .U64 (alloc.vec.Vec.len mm.imports)).val := ilt
      rw [UScalar.cast_val_eq, nt_vlen] at this
      exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
    have ci : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := (alloc.vec.Vec.len mm.imports).hBounds
      rw [nt_vlen] at this
      omega
    obtain ⟨ie, hie, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨inside, is⟩ := vidx_ok _ _ _ hie
    obtain ⟨funText, nullary, modAt, funAt, which⟩ := import_is_bif0_true h
    refine ⟨ie, funText, ?_, nullary, modAt, funAt, which⟩
    rw [← ci, is]
    exact List.getElem?_eq_getElem inside
  · cases Result.ok_injective h

/-- A `make_fun3` with an unsigned index and a list of free variables names a FunT entry and
captures that entry's `num_free` values. -/
def MakeFunFits (funs : alloc.vec.Vec FunEntry) (ins : BeamInstr) : Prop :=
  ins.opcode.val = 171 → ∀ (i : U64) (d : BeamArg) (l : alloc.vec.Vec BeamArg),
    ins.args.val = [.Unsigned i, d, .List l] →
      ∃ fe, funs.val[i.val]? = some fe ∧ l.val.length = fe.num_free.val

private theorem nt_op_make_fun3 : beamc_core.beam.opcodes.OP_MAKE_FUN3 = 171#u16 := by
  rw [beamc_core.beam.opcodes.OP_MAKE_FUN3]

private theorem nt_cast_usize_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq, bits] at * <;> omega

/-- `make_fun_fits` answers `true` only on an instruction meeting `MakeFunFits`. -/
theorem make_fun_fits_true {mm : BeamModule} {ins : BeamInstr}
    (h : BeamcCore.Lift.ssa.program.make_fun_fits mm ins = ok true) : MakeFunFits mm.funs ins := by
  intro op i d l args
  unfold BeamcCore.Lift.ssa.program.make_fun_fits at h
  have opE : ins.opcode = beamc_core.beam.opcodes.OP_MAKE_FUN3 := by
    rw [nt_op_make_fun3]; exact UScalar.eq_of_val_eq op
  simp only [opE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  have lenE : alloc.vec.Vec.len ins.args = 3#usize :=
    UScalar.eq_of_val_eq (by rw [nt_vlen, args]; rfl)
  simp only [lenE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, e0⟩ := vidx_ok _ _ _ hb0
  have : b0 = .Unsigned i := by rw [e0]; simp [args]
  subst this
  dsimp only at h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, e2⟩ := vidx_ok _ _ _ hb2
  have : b2 = .List l := by rw [e2]; simp [args]
  subst this
  dsimp only at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i ilt
    have ilt' : i.val < mm.funs.val.length := by
      have : i.val < (UScalar.cast .U64 (alloc.vec.Vec.len mm.funs)).val := ilt
      rw [nt_cast_usize_u64, nt_vlen] at this
      exact this
    have ci : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := (alloc.vec.Vec.len mm.funs).hBounds
      rw [nt_vlen] at this
      omega
    obtain ⟨fe, hfe, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hfe
    have e := Result.ok_injective h
    simp only [decide_eq_true_eq] at e
    refine ⟨_, by rw [List.getElem?_eq_getElem ilt'], ?_⟩
    have e2 := congrArg UScalar.val e
    rw [nt_cast_usize_u64, nt_cast_u32_u64, nt_vlen] at e2
    simpa only [ci] using e2
  · cases Result.ok_injective h

/-- The import loop of `tables_narrow`: `true` only when every import names atoms of the table. -/
theorem tables_loop0_true {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec ImportEntry} {ok1 r : Bool}
    (h : BeamcCore.Lift.ssa.program.tables_narrow_loop0 v v1 ok1 0#usize = ok r) :
    r = true → ok1 = true ∧ ∀ e ∈ v1.val, e.mod_atom.val < v.val.length ∧
      e.fun_atom.val < v.val.length := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow_loop0 at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true → ok1 = true ∧
      ∀ j (hj : j < v1.val.length), j < st.2.val →
        v1.val[j].mod_atom.val < v.val.length ∧ v1.val[j].fun_atom.val < v.val.length)
    (property := fun r : Bool => r = true → ok1 = true ∧ ∀ j (hj : j < v1.val.length),
        v1.val[j].mod_atom.val < v.val.length ∧ v1.val[j].fun_atom.val < v.val.length)
    (by dsimp only; exact fun e => ⟨e, fun j _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro rt
    obtain ⟨o, all⟩ := done rt
    refine ⟨o, fun e mem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact all j hj
  · rintro ⟨flag, k⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.tables_narrow_loop0.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : k.val < v1.val.length := by
          have h' : k.val < (alloc.vec.Vec.len v1).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨ie, hie, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hie
        simp only [lift, bind_ok] at stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨k1, hk1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have kv := add1_ok _ _ hk1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun j hj lt2 => ?_⟩
        rcases Nat.lt_or_ge j k.val with c | c
        · exact prev j hj c
        · have : j = k.val := by omega
          subst this
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i nge
            split at hok2
            · cases Result.ok_injective hok2
            · rename_i nge2
              have a1 : ¬ (alloc.vec.Vec.len v).val ≤
                  (UScalar.cast .Usize v1.val[k.val].mod_atom).val := nge
              have a2 : ¬ (alloc.vec.Vec.len v).val ≤
                  (UScalar.cast .Usize v1.val[k.val].fun_atom).val := nge2
              rw [nt_vlen, nt_cast_u32_usize] at a1 a2
              exact ⟨by omega, by omega⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun j hj => prev j hj ?_⟩
        have ge' : ¬ k.val < (alloc.vec.Vec.len v1).val := ge
        rw [nt_vlen] at ge'; omega

/-- The instruction loop of `tables_narrow`: `true` only when every instruction meets
`CallArity` and `Bif0Named` against the imports. -/
theorem tables_loop1_true {s v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3}
    {ok1 r : Bool}
    (h : BeamcCore.Lift.ssa.program.tables_narrow_loop1 s v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10
      v11 v12 v13 v14 o v15 i3 ok1 0#usize = ok r) :
    r = true → ok1 = true ∧ ∀ ins ∈ v8.val, CallArity v2 ins ∧ MakeFunFits v3 ins ∧ Bif0Named v v2 ins := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow_loop1 at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true → ok1 = true ∧
      ∀ j (hj : j < v8.val.length), j < st.2.val → CallArity v2 v8.val[j] ∧ MakeFunFits v3 v8.val[j] ∧ Bif0Named v v2 v8.val[j])
    (property := fun r : Bool => r = true → ok1 = true ∧
      ∀ j (hj : j < v8.val.length), CallArity v2 v8.val[j] ∧ MakeFunFits v3 v8.val[j] ∧ Bif0Named v v2 v8.val[j])
    (by dsimp only; exact fun e => ⟨e, fun j _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro rt
    obtain ⟨o, all⟩ := done rt
    refine ⟨o, fun e mem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact all j hj
  · rintro ⟨flag, c⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.tables_narrow_loop1.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : c.val < v8.val.length := by
          have h' : c.val < (alloc.vec.Vec.len v8).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨bi, hbi, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hbi
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨c1, hc1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have cv := add1_ok _ _ hc1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨o', prev⟩ := inv rfl
        refine ⟨o', fun j hj lt2 => ?_⟩
        rcases Nat.lt_or_ge j c.val with l | g
        · exact prev j hj l
        · have : j = c.val := by omega
          subst this
          cases b
          · simp at hok2
          · simp only [↓reduceIte] at hok2
            obtain ⟨b1, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            cases b1
            · simp only [Bool.false_eq_true, ↓reduceIte] at hok2
              cases Result.ok_injective hok2
            · exact ⟨call_arity_true hb, make_fun_fits_true hb1, bif0_named_true hb⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨o', prev⟩ := inv rfl
        refine ⟨o', fun j hj => prev j hj ?_⟩
        have ge' : ¬ c.val < (alloc.vec.Vec.len v8).val := ge
        rw [nt_vlen] at ge'; omega

/-- The export loop of `tables_narrow`: `true` only when every export names an atom of the
table and a label some `label` instruction defines. -/
theorem tables_loop2_true {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec ExportEntry}
    {v2 : alloc.vec.Vec BeamInstr} {ok1 r : Bool}
    (h : BeamcCore.Lift.ssa.program.tables_narrow_loop2 v v1 v2 ok1 0#usize = ok r) :
    r = true → ok1 = true ∧ ∀ e ∈ v1.val, e.fun_atom.val < v.val.length ∧
      ∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some e.label.val := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow_loop2 at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true → ok1 = true ∧
      ∀ k (hk : k < v1.val.length), k < st.2.val → v1.val[k].fun_atom.val < v.val.length ∧
        ∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some v1.val[k].label.val)
    (property := fun r : Bool => r = true → ok1 = true ∧
      ∀ k (hk : k < v1.val.length), v1.val[k].fun_atom.val < v.val.length ∧
        ∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some v1.val[k].label.val)
    (by dsimp only; exact fun e => ⟨e, fun j _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro rt
    obtain ⟨o, all⟩ := done rt
    refine ⟨o, fun e mem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact all j hj
  · rintro ⟨flag, e⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.tables_narrow_loop2.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : e.val < v1.val.length := by
          have h' : e.val < (alloc.vec.Vec.len v1).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨ee, hee, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hee
        simp only [lift, bind_ok] at stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨e1, he1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have ev := add1_ok _ _ he1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun k hk lt2 => ?_⟩
        rcases Nat.lt_or_ge k e.val with c | c
        · exact prev k hk c
        · have : k = e.val := by omega
          subst this
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i nge
            have a1 : ¬ (alloc.vec.Vec.len v).val ≤
                (UScalar.cast .Usize v1.val[e.val].fun_atom).val := nge
            rw [nt_vlen, nt_cast_u32_usize] at a1
            obtain ⟨b, hb, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            cases b
            · simp at hok2
            · obtain ⟨j, hj, lab⟩ := (label_from_spec hb).1 rfl
              simp only [BeamcProofs.Ssa.deref_val, nt_cast_u32_u64] at hj lab
              exact ⟨by omega, j, hj, lab⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun k hk => prev k hk ?_⟩
        have ge' : ¬ e.val < (alloc.vec.Vec.len v1).val := ge
        rw [nt_vlen] at ge'; omega

/-! ### The native record declarations (`record_narrow`) -/

theorem default_narrow_true {atoms : Usize} {d : Option BeamArg}
    (h : BeamcCore.Lift.ssa.program.default_narrow atoms d = ok true) : DefaultNarrow atoms.val d := by
  rcases d with _ | a
  · trivial
  · cases a
    case Atom i =>
      simp only [BeamcCore.Lift.ssa.program.default_narrow, lift, bind_ok] at h
      have lt : UScalar.cast .Usize i < atoms := by simpa using Result.ok_injective h
      have lt' : (UScalar.cast .Usize i).val < atoms.val := lt
      rw [nt_cast_u32_usize] at lt'
      exact lt'
    all_goals first
      | trivial
      | (simp [BeamcCore.Lift.ssa.program.default_narrow] at h)

/-- `field_unique`: no field after `k` repeats field `k`. -/
theorem field_unique_true {fields : Slice U32} {k : Usize} {r : Bool}
    (h : BeamcCore.Lift.ssa.program.field_unique fields k = ok r) :
    r = true → ∀ l (hl : l < fields.val.length) (hk : k.val < fields.val.length), k.val < l →
      fields.val[l] ≠ fields.val[k.val] := by
  unfold BeamcCore.Lift.ssa.program.field_unique at h
  obtain ⟨l0, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  have l0v := add1_ok _ _ hl0
  unfold BeamcCore.Lift.ssa.program.field_unique_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true →
      k.val < st.2.val ∧ ∀ l (hl : l < fields.val.length) (hk : k.val < fields.val.length), k.val < l →
        l < st.2.val → fields.val[l] ≠ fields.val[k.val])
    (property := fun r : Bool => r = true → ∀ l (hl : l < fields.val.length)
      (hk : k.val < fields.val.length), k.val < l → fields.val[l] ≠ fields.val[k.val])
    (by dsimp only; intro _; exact ⟨by omega, fun l _ _ lo hi => absurd hi (by omega)⟩) ?_ r h
  · exact done
  · rintro ⟨flag, c⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.field_unique_loop.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : c.val < fields.val.length := nt_slt.mp lt
        obtain ⟨a, ha, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ ha
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨hkb, rfl⟩ := sidx_ok _ _ _ hb
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨c1, hc1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have cv := add1_ok _ _ hc1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨kc, prev⟩ := inv rfl
        refine ⟨by omega, fun l hl hk lo hi => ?_⟩
        rcases Nat.lt_or_ge l c.val with p | p
        · exact prev l hl hk lo p
        · have : l = c.val := by omega
          subst this
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i ne
            exact ne
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨kc, prev⟩ := inv rfl
        refine fun l hl hk lo => prev l hl hk lo ?_
        have : ¬ c.val < fields.val.length := fun x => ge (nt_slt.mpr x)
        omega

/-- `record_fields_narrow`: every field is an atom of the table, distinct from the later fields,
with an accepted default. -/
theorem record_fields_narrow_true {atoms : Usize} {fields : Slice U32} {defaults : Slice (Option BeamArg)}
    {r : Bool} (h : BeamcCore.Lift.ssa.program.record_fields_narrow atoms fields defaults = ok r) :
    r = true → ∀ k (hk : k < fields.val.length), fields.val[k].val < atoms.val ∧
      (∀ l (hl : l < fields.val.length), k < l → fields.val[l] ≠ fields.val[k]) ∧
      ∃ d, defaults.val[k]? = some d ∧ DefaultNarrow atoms.val d := by
  unfold BeamcCore.Lift.ssa.program.record_fields_narrow BeamcCore.Lift.ssa.program.record_fields_narrow_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true →
      ∀ k (hk : k < fields.val.length), k < st.2.val → fields.val[k].val < atoms.val ∧
        (∀ l (hl : l < fields.val.length), k < l → fields.val[l] ≠ fields.val[k]) ∧
        ∃ d, defaults.val[k]? = some d ∧ DefaultNarrow atoms.val d)
    (property := fun r : Bool => r = true → ∀ k (hk : k < fields.val.length), fields.val[k].val < atoms.val ∧
      (∀ l (hl : l < fields.val.length), k < l → fields.val[l] ≠ fields.val[k]) ∧
      ∃ d, defaults.val[k]? = some d ∧ DefaultNarrow atoms.val d)
    (by dsimp only; intro _ k _ lt; exact absurd lt (by simp)) ?_ r h
  · exact done
  · rintro ⟨flag, c⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.record_fields_narrow_loop.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : c.val < fields.val.length := nt_slt.mp lt
        obtain ⟨a, ha, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := sidx_ok _ _ _ ha
        simp only [lift, bind_ok] at stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨c1, hc1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have cv := add1_ok _ _ hc1
        dsimp only [flow]
        intro t
        subst t
        have prev := inv rfl
        intro k hk lt2
        rcases Nat.lt_or_ge k c.val with p | p
        · exact prev k hk p
        · have : k = c.val := by omega
          subst this
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i nge
            have a1 : ¬ atoms.val ≤ (UScalar.cast .Usize fields.val[c.val]).val := nge
            rw [nt_cast_u32_usize] at a1
            obtain ⟨b, hb, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            cases b
            · simp at hok2
            · simp only [↓reduceIte] at hok2
              obtain ⟨o, ho, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨hd, rfl⟩ := sidx_ok _ _ _ ho
              obtain ⟨b1, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              cases b1
              · simp at hok2
              · refine ⟨by omega, fun l hl lo => field_unique_true hb rfl l hl lt' lo,
                  _, List.getElem?_eq_getElem hd, default_narrow_true hb1⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        have prev := inv rfl
        refine fun k hk => prev k hk ?_
        have : ¬ c.val < fields.val.length := fun x => ge (nt_slt.mpr x)
        omega

/-- `record_name_unique`: no other declaration has the name of declaration `r`. -/
theorem record_name_unique_true {m : BeamModule} {r : Usize} {b : Bool}
    (h : BeamcCore.Lift.ssa.program.record_name_unique m r = ok b) :
    b = true → ∀ q (hq : q < m.records.val.length) (hr : r.val < m.records.val.length), q ≠ r.val →
      m.records.val[q].name_atom ≠ m.records.val[r.val].name_atom := by
  unfold BeamcCore.Lift.ssa.program.record_name_unique BeamcCore.Lift.ssa.program.record_name_unique_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true →
      ∀ q (hq : q < m.records.val.length) (hr : r.val < m.records.val.length), q ≠ r.val → q < st.2.val →
        m.records.val[q].name_atom ≠ m.records.val[r.val].name_atom)
    (property := fun b : Bool => b = true → ∀ q (hq : q < m.records.val.length)
      (hr : r.val < m.records.val.length), q ≠ r.val → m.records.val[q].name_atom ≠ m.records.val[r.val].name_atom)
    (by dsimp only; intro _ q _ _ _ lt; exact absurd lt (by simp)) ?_ b h
  · exact done
  · rintro ⟨flag, c⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.record_name_unique_loop.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : c.val < m.records.val.length := by
          have h' : c.val < (alloc.vec.Vec.len m.records).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨c1, hc1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have cv := add1_ok _ _ hc1
        dsimp only [flow]
        intro t
        subst t
        have prev := inv rfl
        intro q hq hr ne lt2
        rcases Nat.lt_or_ge q c.val with p | p
        · exact prev q hq hr ne p
        · have : q = c.val := by omega
          subst this
          split at hok2
          · rename_i differ
            obtain ⟨n1, hn1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hn1
            obtain ⟨n2, hn2, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hn2
            split at hok2
            · cases Result.ok_injective hok2
            · rename_i neq
              exact neq
          · rename_i same
            have cr : c.val = r.val := by simpa using same
            exact absurd cr ne
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        have prev := inv rfl
        refine fun q hq hr ne => prev q hq hr ne ?_
        have ge' : ¬ c.val < (alloc.vec.Vec.len m.records).val := ge
        rw [nt_vlen] at ge'; omega

theorem record_narrow_true {m : BeamModule} {r : Usize}
    (h : BeamcCore.Lift.ssa.program.record_narrow m r = ok true) : RecordNarrow m r.val := by
  unfold BeamcCore.Lift.ssa.program.record_narrow at h
  obtain ⟨rec, hrec, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr, rfl⟩ := vidx_ok _ _ _ hrec
  simp only [lift, bind_ok] at h
  split at h
  · rename_i nameLt
    have nameLt' : (UScalar.cast .Usize m.records.val[r.val].name_atom).val < (alloc.vec.Vec.len m.atoms).val := nameLt
    rw [nt_cast_u32_usize, nt_vlen] at nameLt'
    split at h
    · rename_i lens
      have lens' : (alloc.vec.Vec.len m.records.val[r.val].field_atoms).val =
          (alloc.vec.Vec.len m.records.val[r.val].field_defaults).val := by rw [lens]
      rw [nt_vlen, nt_vlen] at lens'
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b
      · simp at h
      · simp only [↓reduceIte] at h
        have fieldsOk := record_fields_narrow_true h rfl
        refine ⟨hr, nameLt', lens', fun q hq ne => record_name_unique_true hb rfl q hq hr ne, fun k hk => ?_⟩
        have := fieldsOk k (by simpa [BeamcProofs.Ssa.deref_val] using hk)
        simp only [BeamcProofs.Ssa.deref_val, nt_vlen] at this
        exact this
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- The record loop of `tables_narrow`: `true` only when every declaration passes `record_narrow`. -/
theorem tables_loop3_true {s v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3}
    {ok1 r : Bool}
    (h : BeamcCore.Lift.ssa.program.tables_narrow_loop3 s v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10
      v11 v12 v13 v14 o v15 i3 ok1 0#usize = ok r) :
    r = true → ok1 = true ∧ ∀ j < v5.val.length, RecordNarrow
      { «name» := s, atoms := v, exports := v1, imports := v2, funs := v3, literals := v4, records := v5,
        lines := v6, type_chunk := v7, code := v8, max_opcode := i, label_count := i1, function_count := i2,
        locals := v9, strings := v10, line_files := v11, meta_chunk := v12, attr_chunk := v13,
        cinf_chunk := v14, on_load := o, nifs := v15, code_format := i3 } j := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow_loop3 at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true → ok1 = true ∧
      ∀ j < v5.val.length, j < st.2.val → RecordNarrow
      { «name» := s, atoms := v, exports := v1, imports := v2, funs := v3, literals := v4, records := v5,
        lines := v6, type_chunk := v7, code := v8, max_opcode := i, label_count := i1, function_count := i2,
        locals := v9, strings := v10, line_files := v11, meta_chunk := v12, attr_chunk := v13,
        cinf_chunk := v14, on_load := o, nifs := v15, code_format := i3 } j)
    (property := fun r : Bool => r = true → ok1 = true ∧ ∀ j < v5.val.length, RecordNarrow
      { «name» := s, atoms := v, exports := v1, imports := v2, funs := v3, literals := v4, records := v5,
        lines := v6, type_chunk := v7, code := v8, max_opcode := i, label_count := i1, function_count := i2,
        locals := v9, strings := v10, line_files := v11, meta_chunk := v12, attr_chunk := v13,
        cinf_chunk := v14, on_load := o, nifs := v15, code_format := i3 } j)
    (by dsimp only; exact fun e => ⟨e, fun j _ lt => absurd lt (by simp)⟩) ?_ r h
  · exact done
  · rintro ⟨flag, c⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.tables_narrow_loop3.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : c.val < v5.val.length := by
          have h' : c.val < (alloc.vec.Vec.len v5).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨c1, hc1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have cv := add1_ok _ _ hc1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨o', prev⟩ := inv rfl
        refine ⟨o', fun j hj lt2 => ?_⟩
        rcases Nat.lt_or_ge j c.val with p | p
        · exact prev j hj p
        · have : j = c.val := by omega
          subst this
          cases b
          · simp at hok2
          · exact record_narrow_true hb
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨o', prev⟩ := inv rfl
        refine ⟨o', fun j hj => prev j hj ?_⟩
        have ge' : ¬ c.val < (alloc.vec.Vec.len v5).val := ge
        rw [nt_vlen] at ge'; omega

/-- The FunT loop of `tables_narrow`: `true` only when every lambda entry names an atom of the
table and a label some `label` instruction defines, and captures at most its arity. -/
theorem tables_loop4_true {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec FunEntry}
    {v2 : alloc.vec.Vec BeamInstr} {ok1 r : Bool}
    (h : BeamcCore.Lift.ssa.program.tables_narrow_loop4 v v1 v2 ok1 0#usize = ok r) :
    r = true → ok1 = true ∧ ∀ e ∈ v1.val, e.fun_atom.val < v.val.length ∧
      (∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some e.label.val) ∧
      e.num_free.val ≤ e.arity.val := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow_loop4 at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = true → ok1 = true ∧
      ∀ k (hk : k < v1.val.length), k < st.2.val → v1.val[k].fun_atom.val < v.val.length ∧
        (∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some v1.val[k].label.val) ∧
        v1.val[k].num_free.val ≤ v1.val[k].arity.val)
    (property := fun r : Bool => r = true → ok1 = true ∧
      ∀ k (hk : k < v1.val.length), v1.val[k].fun_atom.val < v.val.length ∧
        (∃ j, ∃ (_ : j < v2.val.length), labelAt v2.val[j] = some v1.val[k].label.val) ∧
        v1.val[k].num_free.val ≤ v1.val[k].arity.val)
    (by dsimp only; exact fun e => ⟨e, fun j _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro rt
    obtain ⟨o, all⟩ := done rt
    refine ⟨o, fun e mem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact all j hj
  · rintro ⟨flag, e⟩ inv out stepped
    dsimp only at inv ⊢
    unfold BeamcCore.Lift.ssa.program.tables_narrow_loop4.body at stepped
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro e; cases e
    · simp only [↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : e.val < v1.val.length := by
          have h' : e.val < (alloc.vec.Vec.len v1).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨ee, hee, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hee
        simp only [lift, bind_ok] at stepped
        obtain ⟨ok2, hok2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨e1, he1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have ev := add1_ok _ _ he1
        dsimp only [flow]
        intro t
        subst t
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun k hk lt2 => ?_⟩
        rcases Nat.lt_or_ge k e.val with c | c
        · exact prev k hk c
        · have : k = e.val := by omega
          subst this
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i nge
            have a1 : ¬ (alloc.vec.Vec.len v).val ≤
                (UScalar.cast .Usize v1.val[e.val].fun_atom).val := nge
            rw [nt_vlen, nt_cast_u32_usize] at a1
            obtain ⟨b, hb, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            cases b
            · simp at hok2
            · simp only [↓reduceIte] at hok2
              split at hok2
              · cases Result.ok_injective hok2
              · rename_i nfree
                have nf : v1.val[e.val].num_free.val ≤ v1.val[e.val].arity.val := by
                  have := nfree; simp only [gt_iff_lt, not_lt] at this; exact this
                obtain ⟨j, hj, lab⟩ := (label_from_spec hb).1 rfl
                simp only [BeamcProofs.Ssa.deref_val, nt_cast_u32_u64] at hj lab
                exact ⟨by omega, ⟨j, hj, lab⟩, nf⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _
        obtain ⟨o, prev⟩ := inv rfl
        refine ⟨o, fun k hk => prev k hk ?_⟩
        have ge' : ¬ e.val < (alloc.vec.Vec.len v1).val := ge
        rw [nt_vlen] at ge'; omega

/-- **`tables_narrow` answers `true` only on a module meeting `TablesNarrow`.** -/
theorem tables_narrow_true {m : BeamModule}
    (h : BeamcCore.Lift.ssa.program.tables_narrow m = ok true) : TablesNarrow m := by
  unfold BeamcCore.Lift.ssa.program.tables_narrow at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  rename_i atoms0
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s0, rfl⟩ := vidx_ok _ _ _ hs
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨named, hnamed, h⟩ := (bind_eq_ok _ _ _).mp h
  cases named
  · simp at h
  have nameE := (str_eq_iff hs1 hs2 hnamed).mp rfl
  first
    | rw [if_pos rfl] at h
    | rw [if_neg (by decide)] at h
    | simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, not_true_eq_false] at h
  obtain ⟨ok1, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok3, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok4, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok5, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok5
  · simp at h
  · simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · have lu := repeated_label_false hb1
      simp only [BeamcProofs.Ssa.deref_val] at lu
      obtain ⟨t4, funsOk⟩ := tables_loop4_true h4 rfl
      subst t4
      obtain ⟨t3, recs⟩ := tables_loop3_true h3 rfl
      subst t3
      obtain ⟨t2, exps⟩ := tables_loop2_true h2 rfl
      subst t2
      obtain ⟨t1, calls⟩ := tables_loop1_true h1 rfl
      subst t1
      obtain ⟨_, imps⟩ := tables_loop0_true h0 rfl
      exact {
        funAtoms := fun e mem => (funsOk e mem).1
        funLabels := fun e mem => by
          obtain ⟨j, hj, lab⟩ := (funsOk e mem).2.1
          obtain ⟨op, w, arg, wv⟩ := labelAt_some lab
          exact ⟨_, List.getElem_mem hj, op, w, arg, wv⟩
        funFree := fun e mem => (funsOk e mem).2.2
        records := recs
        moduleAtom := List.getElem?_eq_some_iff.mpr ⟨s0, nameE⟩
        imports := imps
        callArity := fun ins mem => (calls ins mem).1
        makeFunFits := fun ins mem => (calls ins mem).2.1
        bif0 := fun ins mem => (calls ins mem).2.2
        exportAtoms := fun e mem => (exps e mem).1
        exportLabels := fun e mem => by
          obtain ⟨j, hj, lab⟩ := (exps e mem).2
          obtain ⟨op, w, arg, wv⟩ := labelAt_some lab
          exact ⟨_, List.getElem_mem hj, op, w, arg, wv⟩
        labelsUnique := by rw [labels_fst]; exact lu }
    · simp at h

/-- `module_from modules start i` answers `false` only when no module at `start` or later has
the name of module `i`. -/
theorem module_from_false {modules : Slice BeamModule} {start i : Usize}
    (h : BeamcCore.Lift.ssa.program.module_from modules start i = ok false) :
    ∀ k (hk : k < modules.val.length) (hi : i.val < modules.val.length), start.val ≤ k →
      modules.val[k].«name» ≠ modules.val[i.val].«name» := by
  unfold BeamcCore.Lift.ssa.program.module_from BeamcCore.Lift.ssa.program.module_from_loop at h
  refine post_loop (invariant := fun (st : Bool × Usize) => st.1 = false →
      ∀ k (hk : k < modules.val.length) (hi : i.val < modules.val.length), start.val ≤ k →
        k < st.2.val → modules.val[k].«name» ≠ modules.val[i.val].«name»)
    (property := fun r : Bool => r = false →
      ∀ k (hk : k < modules.val.length) (hi : i.val < modules.val.length), start.val ≤ k →
        modules.val[k].«name» ≠ modules.val[i.val].«name»)
    (by dsimp only; exact fun _ k _ _ a1 a2 => absurd a2 (by omega)) ?_ false h rfl
  rintro ⟨found, k⟩ inv out stepped
  dsimp only at inv ⊢
  unfold BeamcCore.Lift.ssa.program.module_from_loop.body at stepped
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · rename_i lt
      have lt' : k.val < modules.val.length := nt_slt.mp lt
      obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hbm
      obtain ⟨bm1, hbm1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hbm1
      obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨f1, hf1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨k1, hk1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have kv := add1_ok _ _ hk1
      dsimp only [flow]
      intro f0 k' hk' hi a1 a2
      subst f0
      rcases Nat.lt_or_ge k' k.val with c | c
      · exact inv rfl k' hk' hi a1 c
      · have : k' = k.val := by omega
        subst this
        cases b
        · unfold BeamcCore.Lift.ssa.program.same_name at hb
          obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨y, hy, hb⟩ := (bind_eq_ok _ _ _).mp hb
          intro e
          have := (str_eq_iff hx hy hb).mpr e
          cases this
        · simp at hf1
    · rename_i ge
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      have ge' : modules.val.length ≤ k.val := by
        have : ¬ k.val < modules.val.length := fun x => ge (nt_slt.mpr x)
        omega
      intro _ k' hk' hi a1
      exact inv rfl k' hk' hi a1 (by omega)
  · simp only [↓reduceIte] at stepped
    obtain rfl := Result.ok_injective stepped
    dsimp only [flow]
    intro e; cases e

/-- What `first_untabled_module` accepts of module `i`: its tables, and no later module of the
same name. -/
def Untabled (modules : List BeamModule) (i : Nat) (hi : i < modules.length) : Prop :=
  TablesNarrow modules[i] ∧ ∀ k (hk : k < modules.length), i < k → modules[k].«name» ≠ modules[i].«name»

/-- **Every module passes `tables_narrow`, and no two modules share a name**, when
`first_untabled_module` finds none. -/
theorem first_untabled_module_ok {prog : BeamcCore.Lift.beam.BeamProgram} {t : Usize}
    (h : BeamcCore.Lift.ssa.program.first_untabled_module prog = ok t)
    (ge : prog.modules.val.length ≤ t.val) :
    ∀ i (hi : i < prog.modules.val.length), Untabled prog.modules.val i hi := by
  unfold BeamcCore.Lift.ssa.program.first_untabled_module
    BeamcCore.Lift.ssa.program.first_untabled_module_loop at h
  dsimp only at h
  have done := post_loop (invariant := fun (s : Usize × Usize) =>
      s.1.val ≤ prog.modules.val.length ∧ (s.1.val = prog.modules.val.length →
        ∀ i (hi : i < prog.modules.val.length), i < s.2.val → Untabled prog.modules.val i hi))
    (property := fun r : Usize => r.val ≤ prog.modules.val.length ∧
      (r.val = prog.modules.val.length →
        ∀ i (hi : i < prog.modules.val.length), Untabled prog.modules.val i hi))
    (by dsimp only; exact ⟨by rw [nt_vlen], fun _ i _ lt => absurd lt (by simp)⟩) ?_ t h
  · intro i hi
    exact done.2 (by have := done.1; omega) i hi
  · rintro ⟨bad, i⟩ ⟨le, held⟩ out stepped
    dsimp only at le held ⊢
    unfold BeamcCore.Lift.ssa.program.first_untabled_module_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by rw [same, nt_vlen]
      split at stepped
      · rename_i lt
        have lt' : i.val < prog.modules.val.length := by
          have h' : i.val < (alloc.vec.Vec.len prog.modules).val := lt
          rw [nt_vlen] at h'; exact h'
        obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨iIn, rfl⟩ := vidx_ok _ _ _ hbm
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨bad1, hbad1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨i3, hi3, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have iv := add1_ok _ _ hi3
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          obtain rfl := Result.ok_injective hbad1
          dsimp only [flow]
          exact ⟨by omega, fun e => absurd e (by omega)⟩
        · simp only [↓reduceIte] at hbad1
          obtain ⟨i4, hi4, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
          obtain ⟨b1, hb1, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
          have i4v := add1_ok _ _ hi4
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
            obtain rfl := Result.ok_injective hbad1
            dsimp only [flow]
            refine ⟨le, fun e i' hi' lt2 => ?_⟩
            rcases Nat.lt_or_ge i' i.val with l | g
            · exact held e i' hi' l
            · have e2 : i' = i.val := by omega
              subst e2
              have later := module_from_false hb1
              simp only [BeamcProofs.Ssa.deref_val] at later
              exact ⟨tables_narrow_true hb, fun k hk ik => later k hk lt' (by omega)⟩
          · simp only [↓reduceIte] at hbad1
            obtain rfl := Result.ok_injective hbad1
            dsimp only [flow]
            exact ⟨by omega, fun e => absurd e (by omega)⟩
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        have ge' : prog.modules.val.length ≤ i.val := by
          have h' : ¬ i.val < (alloc.vec.Vec.len prog.modules).val := ge
          rw [nt_vlen] at h'; omega
        exact ⟨le, fun e i' hi' => held e i' hi' (by omega)⟩
    · rename_i differ
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      refine ⟨le, fun e => absurd ?_ differ⟩
      apply UScalar.eq_of_val_eq
      rw [nt_vlen]; exact e

end NarrowTables

/-! ### Atoms -/

theorem atomId_isSome {link : Linkage} {m : BeamModule} (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names)
    {i : Nat} (hi : i < m.atoms.val.length) : (atomId link m i).isSome := by
  have mem : m.atoms.val[i] ∈ link.names := atomsIn _ (List.getElem_mem hi)
  have some : (link.names.idxOf? m.atoms.val[i]).isSome := List.isSome_idxOf?.mpr mem
  simpa [atomId, List.getElem?_eq_getElem hi] using some

/-- Distinct atom indices of a module with distinct atom texts name distinct linked atoms. -/
theorem atomId_inj {link : Linkage} {m : BeamModule} (nodup : m.atoms.val.Nodup) {i j x : Nat}
    (hi : atomId link m i = some x) (hj : atomId link m j = some x) : i = j := by
  obtain ⟨ti, ai, ni⟩ := atomId_resolves hi
  obtain ⟨tj, aj, nj⟩ := atomId_resolves hj
  have same : ti = tj := Option.some.inj (ni.symm.trans nj)
  subst same
  obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.mp ai
  obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.mp aj
  exact (List.Nodup.getElem_inj_iff nodup).mp (ei.trans ej.symm)

private theorem nodup_of_lt_ne {α : Type} {l : List α}
    (h : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] ≠ l[j]) : l.Nodup := by
  refine List.nodup_iff_injective_get.mpr ?_
  intro ⟨i, hi⟩ ⟨j, hj⟩ e
  simp only [List.get_eq_getElem] at e
  apply Fin.ext
  simp only
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact h i j hi hj lt e
  · exact h j i hj hi gt e.symm

private theorem record_names_nodup {m : BeamModule}
    (records : ∀ j < m.records.val.length, RecordNarrow m j) :
    (m.records.val.map fun r => r.name_atom.val).Nodup := by
  apply nodup_of_lt_ne
  intro i j hi hj lt
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  obtain ⟨_, _, _, names, _⟩ := records j hj
  intro e
  exact names i hi (by omega) (UScalar.eq_of_val_eq e)

open private referenceInBounds from BeamcProofs.Frontend.DecodeTables in
private theorem records_accepted {m : BeamModule}
    (records : ∀ j < m.records.val.length, RecordNarrow m j) :
    m.records.val.all (fun e => e.name_atom.val < m.atoms.length &&
      e.field_atoms.length == e.field_defaults.length &&
      decide ((e.field_atoms.val.map (·.val)).Nodup) &&
      e.field_atoms.val.all (fun key => key.val < m.atoms.length) &&
      e.field_defaults.val.all (fun d => (d.map (referenceInBounds m (labels m))).getD true)) = true := by
  apply List.all_eq_true.mpr
  intro e mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, nameLt, lens, _, fields⟩ := records j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨by simpa [alloc.vec.Vec.length] using nameLt, by simpa [alloc.vec.Vec.length] using lens⟩, ?_⟩,
    ?_⟩, ?_⟩
  · apply nodup_of_lt_ne
    intro a b ha hb lt
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map]
    intro eq
    exact (fields a ha).2.1 b hb lt (UScalar.eq_of_val_eq eq.symm)
  · intro key kmem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem kmem
    simpa [alloc.vec.Vec.length] using (fields k hk).1
  · intro d dmem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem dmem
    obtain ⟨_, _, d', at', good⟩ := fields k (by omega)
    rw [List.getElem?_eq_getElem hk] at at'
    rw [Option.some.inj at']
    rcases d' with _ | a
    · rfl
    · cases a <;> simp_all [DefaultNarrow, referenceInBounds, alloc.vec.Vec.length]

/-- Two modules whose first atoms are different texts get different linked module atoms. -/
theorem atomId_first_ne {link : Linkage} {m m' : BeamModule} {x : Nat}
    (hm : atomId link m 0 = some x) (hm' : atomId link m' 0 = some x) :
    m.atoms.val[0]? = m'.atoms.val[0]? := by
  obtain ⟨t, a, n⟩ := atomId_resolves hm
  obtain ⟨t', a', n'⟩ := atomId_resolves hm'
  have same : t = t' := Option.some.inj (n.symm.trans n')
  rw [a, a', same]

/-! ### The tables -/

theorem tablesAccepted_of_narrow {m : BeamModule} (narrow : TablesNarrow m)
    (atomsUnique : m.atoms.val.Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (funIdsUnique : (m.funs.val.map fun f => f.index.val).Nodup)
    (funLabelsUnique : (m.funs.val.map fun f => f.label.val).Nodup)
    (arity : ∀ ins ∈ m.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val) :
    tablesAccepted m = true := by
  have funsOk : m.funs.val.all (fun e => e.fun_atom.val < m.atoms.length &&
      (target m e.label.val).isSome && decide (e.num_free.val ≤ e.arity.val)) = true := by
    apply List.all_eq_true.mpr
    intro e em
    obtain ⟨index, ht, _⟩ := labelDefined_target arity (narrow.funLabels e em)
    have a := narrow.funAtoms e em
    have f := narrow.funFree e em
    simp only [alloc.vec.Vec.length] at *
    simp [a, f, ht]
  have exportsIn : ∀ e ∈ m.exports.val, (target m e.label.val).isSome := by
    intro e em
    obtain ⟨index, ht, _⟩ := labelDefined_target arity (narrow.exportLabels e em)
    simp [ht]
  have imps : m.imports.val.all
      (fun e => e.mod_atom.val < m.atoms.length && e.fun_atom.val < m.atoms.length) = true := by
    apply List.all_eq_true.mpr
    intro e em
    have := narrow.imports e em
    simp only [alloc.vec.Vec.length] at *
    simp [this.1, this.2]
  have exps : m.exports.val.all
      (fun e => e.fun_atom.val < m.atoms.length && (target m e.label.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro e em
    have := narrow.exportAtoms e em
    simp only [alloc.vec.Vec.length] at *
    simp [this, exportsIn e em]
  have h1 := narrow.moduleAtom
  have h2 := atomsUnique
  have h3 := narrow.labelsUnique
  unfold tablesAccepted
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, exportsUnique⟩, funIdsUnique⟩,
    funLabelsUnique⟩, record_names_nodup narrow.records⟩, imps⟩, exps⟩, ?_⟩, records_accepted narrow.records⟩
  simpa [Bool.and_assoc] using funsOk

/-! ### Instructions -/

section Lower

variable {link : Linkage} {m d : BeamModule} {bytes : Slice U8}

/-- An operand of kind `I` (an import index) is unsigned. -/
private theorem kind_import {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 73#u8 a = ok true) : ∃ v, a = .Unsigned v := by
  have h' : (do
      let i1 ← lift (UScalar.cast .U64 (alloc.vec.Vec.len m.imports))
      beam.validate.unsigned_below a i1) = ok true := h
  simp only [lift, bind_ok] at h'
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso
       unfold beam.validate.unsigned_below at h'
       have h2 : false = true := Result.ok_injective h'
       cases h2)

/-- A decoded module's `call_ext_only` has an unsigned count and an import index (`validate_module`'s
operand kinds `UI`). -/
theorem call_ext_operands (hd : beam.decode_module bytes = ok (.Ok d)) (hm : m = stripReflection d)
    {ins : BeamInstr} (mem : ins ∈ m.code.val) (op : ins.opcode.val = 78) :
    ∃ n i, ins.args.val = [.Unsigned n, .Unsigned i] := by
  subst hm
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have hops := ops ins mem
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  cases Loader.entry_of hoi (X := 78#u32) (by rw [op]; rfl) opInfo_78
  obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_UI kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨i, rfl⟩ := kind_import (Loader.kindAt spec_UI kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  exact ⟨n, i, h⟩

/-- A decoded module's `func_info` has two atoms and an unsigned arity (operand kinds `AAU`). -/
theorem func_info_operands (hd : beam.decode_module bytes = ok (.Ok d)) {fi : BeamInstr}
    (mem : fi ∈ d.code.val) (op : fi.opcode.val = 2) :
    ∃ x y u, fi.args.val = [.Atom x, .Atom y, .Unsigned u] := by
  obtain ⟨dv, _, ops⟩ := decode_module_operands hd
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts (ops fi mem)
  have kinds' : Loader.Kinds d fi oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  cases Loader.entry_of hoi (X := 2#u32) (by rw [op]; rfl) opInfo_2
  obtain ⟨a0, a1, a2, h⟩ := Loader.len3 (by simpa using len)
  obtain ⟨a, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨b, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_AAU kinds' 2 (by simp) _ rfl a2 (by simp [h]))
  exact ⟨a, b, u, h⟩

/-- A label `label_of` reads resolves, under the reference tables, to its own position, and is
nonzero (labels are defined once, `check_labels`). -/
theorem label_target (hd : beam.decode_module bytes = ok (.Ok d)) {i1 : Usize} {l : U32}
    (lab : beam.validate.label_of d i1 = ok (some l)) :
    target d l.val = some i1.val ∧ l.val ≠ 0 ∧ i1.val < d.code.val.length := by
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val := fun ins mem => by
    obtain ⟨oi, hoi, len, _⟩ := check_instr_operands_facts (ops ins mem)
    exact ⟨oi, hoi, len⟩
  obtain ⟨w, li, lw⟩ := Frontend.label_of_some lab
  have b := check_labels_bound hl _ _ li
  have nz := check_labels_nonzero hl _ _ li
  have lc : d.label_count.val < 2 ^ 32 := by scalar_tac
  have lv : l.val = w.val := by
    rw [lw]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalarTy.numBits]; omega)
  rw [lv]
  have li0 := li
  obtain ⟨ins, insAt, isLabel, v, arg0, vw⟩ := li
  obtain ⟨index, ht, _⟩ := labelDefined_target arity ⟨ins, List.mem_of_getElem? insAt, isLabel, v, arg0, vw⟩
  obtain ⟨ins', at', named⟩ := target_is_label ht
  have li' : LabelAt d index w.val := by
    unfold labelAt at named
    split at named
    · rename_i u h1 h2
      refine ⟨ins', at', ?_, u, by simp [h2], Option.some.inj named⟩
      apply UScalar.eq_of_val_eq; rw [h1]; unfold beam.opcodes.OP_LABEL; rfl
    · cases named
  refine ⟨by rw [ht, check_labels_unique hl _ _ _ li' li0], nz, (List.getElem?_eq_some_iff.mp insAt).1⟩

/-- **A decoded module's local tail call lowers** (`call_last` 5, `call_only` 6): the validator
makes its label the entry after a `func_info` of its arity (`validated_local_call`). -/
theorem lower_local_tail (hd : beam.decode_module bytes = ok (.Ok d)) {ctx : Context}
    (hm : ctx.module = stripReflection d) (hoff : ctx.offsets = instructionOffsets (stripReflection d))
    {ins : BeamInstr} (mem : ins ∈ d.code.val) {a : U64} {l : U32} (small : a.val ≤ 255)
    (shape : ins.opcode.val = 5 ∧ (∃ k : U64, ins.args.val = [.Unsigned a, .Label l, .Unsigned k]) ∨
      ins.opcode.val = 6 ∧ ins.args.val = [.Unsigned a, .Label l] ∨
      ins.opcode.val = 4 ∧ ins.args.val = [.Unsigned a, .Label l]) (pc : Nat) :
    (lowerInstruction ctx pc ins).isSome := by
  have opc : ins.opcode = beam.opcodes.OP_CALL ∨ ins.opcode = beam.opcodes.OP_CALL_LAST ∨
      ins.opcode = beam.opcodes.OP_CALL_ONLY := by
    rcases shape with ⟨o, -⟩ | ⟨o, _⟩ | ⟨o, _⟩
    · right; left; apply UScalar.eq_of_val_eq; rw [o]; unfold beam.opcodes.OP_CALL_LAST; rfl
    · right; right; apply UScalar.eq_of_val_eq; rw [o]; unfold beam.opcodes.OP_CALL_ONLY; rfl
    · left; apply UScalar.eq_of_val_eq; rw [o]; unfold beam.opcodes.OP_CALL; rfl
  have args : ins.args.val[0]? = some (.Unsigned a) ∧ ins.args.val[1]? = some (.Label l) := by
    rcases shape with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  obtain ⟨k, fi, n, i1, fiAt, fop, farg, i1v, lab, nv⟩ :=
    validated_local_call (decode_module_validated hd) mem opc args.1 args.2
  obtain ⟨tgt, lpos, inside⟩ := label_target hd lab
  rw [i1v] at tgt inside
  obtain ⟨x, y, u, fargs⟩ := func_info_operands hd (List.mem_of_getElem? fiAt)
    (by rw [fop]; unfold beam.opcodes.OP_FUNC_INFO; rfl)
  rw [fargs] at farg
  obtain rfl : u = n := by simpa using farg
  refine lower_call_local_isSome ctx pc ins a l ?_ lpos (by rw [hm]; exact tgt) (by omega)
    (by rw [hm]; simpa [stripReflection] using fiAt) fargs
    (by rw [fop]; unfold beam.opcodes.OP_FUNC_INFO; rfl) nv ?_ small
  · rcases shape with ⟨o, k, h⟩ | ⟨o, h⟩ | ⟨o, h⟩
    · exact .inl ⟨o, _, h⟩
    · exact .inr (.inl ⟨o, h⟩)
    · exact .inr (.inr ⟨o, h⟩)
  · rw [hoff]
    simp [instructionOffsets, List.length_scanl, stripReflection]
    omega

/-! ### The module prologue (`check_prologue`) -/

private theorem op_vals : beam.opcodes.OP_FUNC_INFO.val = 2 ∧ beam.opcodes.OP_LABEL.val = 1 ∧
    beam.opcodes.OP_LINE.val = 153 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold beam.opcodes.OP_FUNC_INFO; rfl
  · unfold beam.opcodes.OP_LABEL; rfl
  · unfold beam.opcodes.OP_LINE; rfl

/-- An instruction of the prologue (`label` and the line annotations `line` / `executable_line` /
`debug_line`), or `int_code_end` (the code of a module without functions). -/
abbrev Prologue (x : BeamInstr) : Prop :=
  x.opcode = beam.opcodes.OP_LABEL ∨ x.opcode = beam.opcodes.OP_LINE ∨
    x.opcode = beam.opcodes.OP_EXECUTABLE_LINE ∨ x.opcode = beam.opcodes.OP_DEBUG_LINE ∨
    x.opcode = beam.opcodes.OP_INT_CODE_END

theorem prologue_val {x : BeamInstr} (h : Prologue x) :
    x.opcode.val = 1 ∨ x.opcode.val = 153 ∨ x.opcode.val = 183 ∨ x.opcode.val = 184 ∨
      x.opcode.val = 3 := by
  rcases h with e | e | e | e | e <;> rw [e]
  · left; unfold beam.opcodes.OP_LABEL; rfl
  · right; left; unfold beam.opcodes.OP_LINE; rfl
  · right; right; left; unfold beam.opcodes.OP_EXECUTABLE_LINE; rfl
  · right; right; right; left; unfold beam.opcodes.OP_DEBUG_LINE; rfl
  · right; right; right; right; unfold beam.opcodes.OP_INT_CODE_END; rfl

/-- What the prologue loop has seen from index `i` on, with `done` its stop flag: when not done,
every earlier instruction is a prologue one; when done, a `func_info` before `i` follows only
prologue ones. -/
abbrev PrologueInv (code : List BeamInstr) (i : Nat) (done : Bool) : Prop :=
  (done = false → ∀ j < i, ∀ x, code[j]? = some x → Prologue x) ∧
  (done = true → ∃ k < i, ∃ y : BeamInstr, code[k]? = some y ∧ y.opcode.val = 2 ∧
    ∀ j < k, ∀ x, code[j]? = some x → Prologue x)

/-- The conclusion: every instruction that is neither a prologue one nor a `func_info` has a
`func_info` before it. -/
abbrev AfterFuncInfo (code : List BeamInstr) : Prop :=
  ∀ (j : Nat) (x : BeamInstr), code[j]? = some x → ¬ Prologue x → x.opcode.val ≠ 2 →
    ∃ k < j, ∃ y : BeamInstr, code[k]? = some y ∧ y.opcode.val = 2

private theorem after_of_done {code : List BeamInstr} {k : Nat} {y : BeamInstr}
    (hk : code[k]? = some y) (fi : y.opcode.val = 2)
    (before : ∀ j < k, ∀ x, code[j]? = some x → Prologue x) : AfterFuncInfo code := by
  intro j x hx np nf
  rcases Nat.lt_trichotomy j k with lt | rfl | gt
  · exact absurd (before j lt x hx) np
  · rw [hk] at hx; cases hx; exact absurd fi nf
  · exact ⟨k, gt, y, hk, fi⟩

theorem check_prologue_loop_spec {m : BeamModule} :
    ∀ (n : Nat) (i : Usize) (ok0 done0 : Bool), m.code.val.length - i.val = n →
      beam.validate.check_prologue_loop m i ok0 done0 = ok true →
      PrologueInv m.code.val i.val done0 → ok0 = true ∧ AfterFuncInfo m.code.val := by
  obtain ⟨vfi, vlab, vline⟩ := op_vals
  intro n
  induction n with
  | zero =>
    intro i ok0 done0 hn h inv
    have hge : ¬ i < alloc.vec.Vec.len m.code := by
      intro lt
      have : i.val < (alloc.vec.Vec.len m.code).val := lt
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    unfold beam.validate.check_prologue_loop at h
    simp only [hge, ↓reduceIte] at h
    obtain rfl := (Result.ok_injective h)
    refine ⟨rfl, ?_⟩
    cases done0 with
    | false =>
      intro j x hx np _
      have hj : j < m.code.val.length := (List.getElem?_eq_some_iff.mp hx).1
      exact absurd (inv.1 rfl j (by omega) x hx) np
    | true =>
      obtain ⟨k, _, y, hk, fi, before⟩ := inv.2 rfl
      exact after_of_done hk fi before
  | succ n ih =>
    intro i ok0 done0 hn h inv
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.check_prologue_loop at h
    simp only [hlt, ↓reduceIte] at h
    cases done0 with
    | true =>
      simp only [↓reduceIte] at h
      obtain rfl := (Result.ok_injective h)
      obtain ⟨k, _, y, hk, fi, before⟩ := inv.2 rfl
      exact ⟨rfl, after_of_done hk fi before⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have hget : m.code.val[i.val]? = some bi := by
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          alloc.vec.Vec.getElem?_Nat_eq] at hbi
        rcases hx : m.code.val[i.val]? with _ | x
        · rw [hx] at hbi; simp at hbi
        · rw [hx] at hbi; exact congrArg some (Result.ok_injective hbi)
      obtain ⟨⟨ok2, done2⟩, hstep, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi2
      have before := inv.1 rfl
      have keep : ∀ (pl : Prologue bi), PrologueInv m.code.val i2.val false := fun pl =>
        ⟨fun _ j hj x hx => by
          rcases Nat.lt_or_ge j i.val with lt | ge
          · exact before j lt x hx
          · have : j = i.val := by omega
            subst this; rw [hget] at hx; cases hx; exact pl,
         fun e => absurd e (by decide)⟩
      split at hstep
      · -- `func_info`: done, with every earlier instruction a prologue one
        rename_i efi
        have e := Result.ok_injective hstep
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have fi : bi.opcode.val = 2 := by rw [efi, vfi]
        have inv' : PrologueInv m.code.val i2.val true :=
          ⟨fun e => absurd e (by decide), fun _ => ⟨i.val, by omega, bi, hget, fi, before⟩⟩
        exact ih i2 ok0 true (by omega) h inv'
      · -- not a `func_info`: a prologue instruction goes on, any other stops with `false`
        repeat' split at hstep
        all_goals
          have e := Result.ok_injective hstep
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
        all_goals first
          | (exfalso
             unfold beam.validate.check_prologue_loop at h
             split at h <;> first
               | (simp at h; done)
               | (rename_i hn; exact absurd rfl hn)
               | (split at h <;> first | (simp at h; done) | (rename_i hn; exact absurd rfl hn)))
          | exact ih i2 ok0 false (by omega) h (keep (by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true] at *
              first
                | exact .inl ‹_›
                | exact .inr (.inl ‹_›)
                | exact .inr (.inr (.inl ‹_›))
                | exact .inr (.inr (.inr (.inl ‹_›)))
                | exact .inr (.inr (.inr (.inr ‹_›)))))

/-- **The module prologue of a decoded module** (`check_prologue`): an instruction that is
neither `label`, `line` nor `func_info` has a `func_info` before it. -/
theorem decode_prologue (hd : beam.decode_module bytes = ok (.Ok d)) : AfterFuncInfo d.code.val := by
  have hp := Frontend.validate_module_prologue (decode_module_validated hd)
  unfold beam.validate.check_prologue at hp
  obtain ⟨ok1, hloop, hp⟩ := (bind_tc_ok_iff _ _ _).mp hp
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    obtain ⟨_, _, hp⟩ := (bind_tc_ok_iff _ _ _).mp hp
    simp at hp
  | true =>
    exact (check_prologue_loop_spec d.code.val.length 0#usize true false (by simp) hloop
      ⟨fun _ j hj => absurd hj (by simp), fun e => by cases e⟩).2

/-! ### `nif_start`'s function: the nearest earlier `func_info` -/

/-- `check_instr` accepts a `func_info` only with an arity in `0..=255` (`func_info arity out of
range`). -/
theorem check_instr_func_info_small {m : BeamModule} {defined : Slice Bool} {i : Usize}
    {a : Slice Std.U32} {b : Bool} {a' : Slice Std.U32}
    (h : beam.validate.check_instr m defined i a = ok (.Ok b, a')) {ins : BeamInstr}
    (hins : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamInstr) m.code i = ok ins)
    (op : ins.opcode = beam.opcodes.OP_FUNC_INFO) :
    ∃ n : Std.U64, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 2#usize =
      ok (.Unsigned n) ∧ n ≤ 255#u64 := by
  rcases check_instr_table h with rfl | ⟨ins', n, l, i1, v, hins', -, harg, -, -, -, -, small⟩
  · -- the table is unchanged only off a `func_info`
    unfold beam.validate.check_instr at h
    rw [hins] at h
    repeat' (first
      | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
      | split at h
      | dsimp only at h)
    all_goals (try (exfalso; apply from_residual_ne_ok _ _ _; assumption; done))
    all_goals (try (rename_i hres; exact absurd hres (from_residual_ne_ok _ _ _)))
    all_goals (try (exfalso; simp only [ne_eq, from_residual_ne_ok, not_false_eq_true] at *; done))
    all_goals (try (exfalso; simp_all [from_residual_ne_ok]; done))
    all_goals (try (exfalso; rename_i hres _; exact from_residual_ne_ok _ _ _ hres))
    all_goals first
      | exact absurd h (from_residual_ne_ok _ _ _)
      | (rename_i hres; exact absurd hres (from_residual_ne_ok _ _ _))
      | (exfalso; exact absurd ‹core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ _ _ = _›
          (from_residual_ne_ok _ _ _))
      | (have e := Result.ok_injective h; cases e; done)
      | (simp_all; done)
      | (simp only [lift, Result.ok.injEq] at *; subst_vars; exact ⟨_, by assumption, by assumption⟩)
      | (exfalso; simp_all [bne_iff_ne]; done)
  · rw [hins] at hins'
    cases Result.ok_injective hins'
    exact ⟨n, harg, small⟩

/-- **Every `func_info` of a decoded module has arguments `[atom, atom, arity]` with the arity in
`0..=255`** (`check_instr_operands`' kinds and `check_instr`'s range). -/
theorem decoded_func_info (hd : beam.decode_module bytes = ok (.Ok d)) {k : Nat} {y : BeamInstr}
    (hk : d.code.val[k]? = some y) (op : y.opcode.val = 2) :
    ∃ (a b : U32) (n : U64), y.args.val = [.Atom a, .Atom b, .Unsigned n] ∧ n.val ≤ 255 ∧
      ArgInRange d (alloc.vec.Vec.deref (Classical.choose (decode_module_operands hd))) (.Atom b) := by
  obtain ⟨hl, ops⟩ := Classical.choose_spec (decode_module_operands hd)
  have mem : y ∈ d.code.val := List.mem_of_getElem? hk
  have hops := ops y mem
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ x ∈ y.args.val, ArgInRange d (alloc.vec.Vec.deref (Classical.choose (decode_module_operands hd))) x := by
    intro x xm; exact check_args_ranges_all hr x (by simpa using xm)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Loader.Kinds d y oi.spec := by
    intro j hj
    obtain ⟨ha, kd⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using kd⟩
  cases Loader.entry_of hoi (X := 2#u32) (by rw [op]; rfl) opInfo_2
  obtain ⟨a0, a1, a2, h⟩ := Loader.len3 (by simpa using len)
  obtain ⟨a, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨b, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_AAU kinds' 2 (by simp) _ rfl a2 (by simp [h]))
  refine ⟨a, b, u, h, ?_, rng _ (by simp [h])⟩
  -- the arity bound: `check_instr` at `k`
  obtain ⟨ea, hc⟩ := validate_module_code (decode_module_validated hd)
  obtain ⟨dv, hl', a0', count, a1', hi⟩ := check_code_instrs hc
  unfold beam.validate.check_instrs at hi
  obtain ⟨⟨a2', c2, err⟩, hloop, hi⟩ := (bind_tc_ok_iff _ _ _).mp hi
  cases err with
  | some ce => simp at hi
  | none =>
    have hkl : k < d.code.val.length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨kk, aa, bb, aa', hkk, hci⟩ := check_instrs_loop_ok _ a0' 0#u32 none 0#usize a2' c2 rfl hloop
      k (by simp) hkl
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamInstr) d.code kk = ok y := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq]
      rw [hkk, hk]
      try rfl
    have opc : y.opcode = beam.opcodes.OP_FUNC_INFO := by
      apply UScalar.eq_of_val_eq; rw [op]; unfold beam.opcodes.OP_FUNC_INFO; rfl
    obtain ⟨n, harg, small⟩ := check_instr_func_info_small hci hidx opc
    have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) y.args 2#usize =
        ok (.Unsigned u) := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq]
      simp [h]
    rw [this] at harg
    cases Result.ok_injective harg
    exact small

/-- The offsets of a module's instructions strictly increase (every instruction is at least one
pc wide). -/
private theorem scanl_ge (w : BeamInstr → Nat) :
    ∀ (l : List BeamInstr) (a : Nat) (j : Nat) (u : Nat),
      (l.scanl (fun pc ins => pc + w ins) a)[j]? = some u → a ≤ u
  | [], a, j, u, h => by
    cases j with
    | zero => simp at h; omega
    | succ j => simp at h
  | x :: rest, a, j, u, h => by
    cases j with
    | zero => simp at h; omega
    | succ j =>
      simp only [List.scanl_cons, List.getElem?_cons_succ] at h
      have := scanl_ge w rest _ j u h
      omega

private theorem scanl_strict (w : BeamInstr → Nat) (pos : ∀ x, 1 ≤ w x) :
    ∀ (l : List BeamInstr) (a : Nat) (j i : Nat) (u v : Nat), j < i →
      (l.scanl (fun pc ins => pc + w ins) a)[j]? = some u →
      (l.scanl (fun pc ins => pc + w ins) a)[i]? = some v → u < v
  | [], a, j, i, u, v, lt, hu, hv => by
    cases i with
    | zero => omega
    | succ i => simp at hv
  | x :: rest, a, j, i, u, v, lt, hu, hv => by
    cases i with
    | zero => omega
    | succ i =>
      simp only [List.scanl_cons, List.getElem?_cons_succ] at hv
      cases j with
      | zero =>
        simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq] at hu
        have := scanl_ge w rest _ i v hv
        have := pos x
        omega
      | succ j =>
        simp only [List.scanl_cons, List.getElem?_cons_succ] at hu
        exact scanl_strict w pos rest _ j i u v (by omega) hu hv

private theorem width_pos (m : BeamModule) (x : BeamInstr) : 1 ≤ instructionWidth m x := by
  unfold instructionWidth
  split <;> omega

/-- The first offset equal to an instruction's own offset is its own index. -/
theorem offsets_findIdx {m : BeamModule} {i pc : Nat} (hpc : (instructionOffsets m)[i]? = some pc) :
    (instructionOffsets m).findIdx? (· = pc) = some i := by
  have hi : i < (instructionOffsets m).size := (Array.getElem?_eq_some_iff.mp hpc).1
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, by simpa using (Array.getElem?_eq_some_iff.mp hpc).2, fun j hj => ?_⟩
  have hjv : (instructionOffsets m)[j]? = some (instructionOffsets m)[j] :=
    Array.getElem?_eq_getElem (by omega)
  have hu : (m.code.val.scanl (fun pc ins => pc + instructionWidth m ins) 0)[j]? =
      some (instructionOffsets m)[j] := by
    rw [← hjv]; simp only [instructionOffsets, List.getElem?_toArray]
  have hv : (m.code.val.scanl (fun pc ins => pc + instructionWidth m ins) 0)[i]? = some pc := by
    rw [← hpc]; simp only [instructionOffsets, List.getElem?_toArray]
  have lt := scanl_strict (instructionWidth m) (width_pos m) m.code.val 0 j i _ pc hj hu hv
  simp only [decide_eq_true_eq]
  omega

/-- The decoded-module premises of a `projects` case: the instruction at index `i` of a decoded
narrow module whose literals convert, of `spec`'s opcode and shape, satisfies `lowers` at its own
offset `ctx.offsets[i]` (the only pc `instructionPieces` lowers it at; `nif_start`'s lowering reads
the code before that offset). -/
def ProjWith (lowers : Context → Nat → BeamInstr → Prop) (spec : LiftAdmit.OpSpec) : Prop :=
  ∀ {link : Linkage} {m d : BeamModule} {bytes : Slice U8}, beam.decode_module bytes = ok (.Ok d) →
    m = stripReflection d → (∀ a ∈ m.atoms.val, a ∈ link.names) → TablesNarrow m →
    ∀ {lits : List (Option FullVal)}, (∀ i, i < m.literals.val.length → ∃ v, lits[i]? = some (some v)) →
    ∀ {ctx : Context}, moduleContext link m lits = some ctx →
    ∀ {i : Nat} {ins : BeamInstr}, m.code.val[i]? = some ins → ins.opcode.val = spec.opcode →
      spec.shape ins → ∀ {pc : Nat}, ctx.offsets[i]? = some pc → lowers ctx pc ins

/-- An instruction of `spec` lowers under the reference front end (the `projects` field before the
first `.data` opcode; every opcode outside `LiftAdmit.dataOpcodes` still proves this one). -/
def ProjRefOk (spec : LiftAdmit.OpSpec) : Prop :=
  ProjWith (fun ctx pc ins => (lowerInstruction ctx pc ins).isSome) spec

/-- **The `projects` field of the admission table**: on a decoded narrow module, an instruction of
`spec`'s opcode and shape lowers under the source front end (`LiftGuard.lowerSource`: the reference
front end, or one of the extended decoders for an opcode it does not lower). -/
def ProjOk (spec : LiftAdmit.OpSpec) : Prop :=
  ProjWith (fun ctx pc ins => (LiftGuard.lowerSource ctx pc ins).isSome) spec

/-- A reference `projects` case is a `projects` case. -/
theorem projOk_of_ref {spec : LiftAdmit.OpSpec} (h : ProjRefOk spec) : ProjOk spec := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc hpc
  obtain ⟨is, hi⟩ := Option.isSome_iff_exists.mp (h hd hm atomsIn narrow litsTotal hctx insAt op shape hpc)
  simp [LiftGuard.lowerSource, hi]

/-- **On an opcode the extended decoders do not decode, `ProjOk` is the reference statement**
(`ProjRefOk`): the generalization changes nothing for a reference-only opcode. -/
theorem projOk_iff_ref {spec : LiftAdmit.OpSpec}
    (extendedNone : ∀ (ctx : Context) (ins : BeamInstr), ins.opcode.val = spec.opcode →
      LiftGuard.decodeTypeGuard ctx ins = none ∧ LiftGuard.decodeData ctx ins = none ∧
      LiftGuard.decodeSelect ctx ins = none ∧ LiftGuard.decodeRaise ctx ins = none ∧
      LiftGuard.decodeTrim ins = none) :
    ProjOk spec ↔ ProjRefOk spec := by
  refine ⟨fun h => ?_, projOk_of_ref⟩
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc hpc
  have src := h hd hm atomsIn narrow litsTotal hctx insAt op shape hpc
  obtain ⟨g, dd, sel, r, t⟩ := extendedNone ctx ins op
  cases hl : lowerInstruction ctx pc ins with
  | none => simp [LiftGuard.lowerSource, hl, g, dd, sel, r, t] at src
  | some _ => rfl

set_option hygiene false in
/-- The decoded operand facts of `ins` every `projects` case starts from. -/
local macro "proj_start" : tactic => `(tactic| (
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc hpc
  have mem : ins ∈ m.code.val := List.mem_of_getElem? insAt
  simp only [LiftAdmit.specLabel, LiftAdmit.specFuncInfo, LiftAdmit.specIntCodeEnd, LiftAdmit.specCall,
    LiftAdmit.specCallLast, LiftAdmit.specCallOnly, LiftAdmit.specReturn, LiftAdmit.specMove,
    LiftAdmit.specCallExtOnly, LiftAdmit.specLine, LiftAdmit.specTestHeap,
      LiftAdmit.specCallFun, LiftAdmit.specMakeFun,
      LiftAdmit.specCallFun2, LiftAdmit.specJump, LiftAdmit.specAllocate, LiftAdmit.specAllocateHeap,
      LiftAdmit.specDeallocate, LiftAdmit.specInitYregs, LiftAdmit.specSwap, LiftAdmit.specNifStart,
      LiftAdmit.specGetHd, LiftAdmit.specEqExact] at op shape
  subst hm
  set m := stripReflection d with hmDef
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have hops := ops ins mem
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  obtain ⟨hlink, hm, hlit, hoff⟩ := Loader.context_eq hctx))

theorem proj_label : ProjRefOk LiftAdmit.specLabel := by
  proj_start
  cases Loader.entry_of hoi (X := 1#u32) (by rw [op]; rfl) opInfo_1
  obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
  obtain ⟨v, rfl⟩ := kind_unsigned (Loader.kindAt spec_U kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  exact lower_label_isSome ctx pc ins v op h

theorem proj_funcInfo : ProjRefOk LiftAdmit.specFuncInfo := by
  proj_start
  cases Loader.entry_of hoi (X := 2#u32) (by rw [op]; rfl) opInfo_2
  obtain ⟨a0, a1, a2, h⟩ := Loader.len3 (by simpa using len)
  obtain ⟨a, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨b, rfl⟩ := kind_atom (Loader.kindAt spec_AAU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  obtain ⟨u, rfl⟩ := kind_unsigned (Loader.kindAt spec_AAU kinds' 2 (by simp) _ rfl a2 (by simp [h]))
  exact lower_func_info_isSome ctx pc ins a b u op h

theorem proj_intCodeEnd : ProjRefOk LiftAdmit.specIntCodeEnd := by
  proj_start
  cases Loader.entry_of hoi (X := 3#u32) (by rw [op]; rfl) opInfo_3
  exact lower_int_code_end_isSome ctx pc ins op (List.eq_nil_of_length_eq_zero (by simpa using len))

theorem proj_call : ProjRefOk LiftAdmit.specCall := by
  proj_start
  obtain ⟨a, l, h, small⟩ := shape
  exact lower_local_tail hd hm hoff mem small (.inr (.inr ⟨op, h⟩)) pc

theorem proj_callLast : ProjRefOk LiftAdmit.specCallLast := by
  proj_start
  obtain ⟨a, l, k, h, small⟩ := shape
  exact lower_local_tail hd hm hoff mem small (.inl ⟨op, k, h⟩) pc

theorem proj_callOnly : ProjRefOk LiftAdmit.specCallOnly := by
  proj_start
  obtain ⟨a, l, h, small⟩ := shape
  exact lower_local_tail hd hm hoff mem small (.inr (.inl ⟨op, h⟩)) pc

theorem proj_return : ProjRefOk LiftAdmit.specReturn := by
  proj_start
  cases Loader.entry_of hoi (X := 19#u32) (by rw [op]; rfl) opInfo_19
  exact lower_return_isSome ctx pc ins op (List.eq_nil_of_length_eq_zero (by simpa using len))

theorem proj_move : ProjRefOk LiftAdmit.specMove := by
  proj_start
  cases Loader.entry_of hoi (X := 64#u32) (by rw [op]; rfl) opInfo_64
  obtain ⟨src, dst, h⟩ := Loader.len2 (by simpa using len)
  obtain ⟨reg, hreg⟩ := shape.2 src dst h
  have srcF0 := shape.1 src (by simp [h])
  have srcRng := rng src (by simp [h])
  have dstRng : reg.val < 1024 := by
    rcases hreg with rfl | ⟨rfl, -⟩
    · exact rng (.XReg reg) (by simp [h])
    · exact rng (.YReg reg) (by simp [h])
  refine lower_move_isSome ctx pc ins src dst op h ?_ (by rcases hreg with rfl | ⟨rfl, -⟩ <;> simp [register, dstRng])
  unfold Context.src
  rw [hlink, hm, hlit]
  cases src
  all_goals first
    | (exfalso; exact srcF0)
    | skip
  · simp [source, register, immediate]
  · rename_i i
    have hi : i.val < m.atoms.val.length := srcRng
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
    simp [source, register, immediate, hid]
  · have hr : _ < 1024 := srcRng
    simp [source, register, hr]
  · have hr : _ < 1024 := srcRng
    simp [source, register, hr]
  · -- a module literal (the literal-move switch): every literal of the module converts
    rename_i i
    have hi : i.val < m.literals.val.length := srcRng
    obtain ⟨v, hv⟩ := litsTotal i.val hi
    simp [source, register, immediate, hv]
  · simp [source, register, immediate]

theorem proj_callExtOnly : ProjRefOk LiftAdmit.specCallExtOnly := by
  proj_start
  cases Loader.entry_of hoi (X := 78#u32) (by rw [op]; rfl) opInfo_78
  obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_UI kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  have k1 := Loader.kindAt spec_UI kinds' 1 (by simp) _ rfl a1 (by simp [h])
  obtain ⟨i, rfl⟩ := kind_import k1
  obtain ⟨e, he, earity⟩ := narrow.callArity ins mem op n i h
  have small := shape n i h
  have eIn := narrow.imports e (List.mem_of_getElem? he)
  obtain ⟨ma, hma⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn eIn.1)
  obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn eIn.2)
  refine lower_call_ext_only_isSome ctx pc ins n i op h (modAtom := ma) (funAtom := fa) ?_ small
  unfold Context.import
  rw [hlink, hm]
  simp [he, hma, hfa, earity]

theorem proj_line : ProjRefOk LiftAdmit.specLine := by
  proj_start
  cases Loader.entry_of hoi (X := 153#u32) (by rw [op]; rfl) opInfo_153
  obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
  exact lower_line_isSome ctx pc ins a0 op h

theorem proj_testHeap : ProjRefOk LiftAdmit.specTestHeap := by
  proj_start
  cases Loader.entry_of hoi (X := 16#u32) (by rw [op]; rfl) opInfo_16
  obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
  obtain ⟨live, rfl⟩ := kind_unsigned (Loader.kindAt spec_MU kinds' 1 (by simp) _ rfl a1 (by simp [h]))
  obtain ⟨_, hshape⟩ := check_instr_operands_parts hops
  obtain ⟨_, _, _, pheap, _⟩ := check_loader_shape_parts hshape
  exact lower_test_heap_isSome ctx pc ins a0 live op h
    ((heap_need_ok_true pheap).2 op a0 (by simp [h]))

open private lowerSingle arguments from BeamcProofs.Frontend.DecodeInstructions in
theorem proj_callFun : ProjRefOk LiftAdmit.specCallFun := by
  proj_start
  obtain ⟨n, h, le⟩ := shape
  simp [lowerInstruction, op, h, lowerSingle, arguments, le]

private theorem mapM_isSome' {α β : Type} {f : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (mapM_isSome' xs (fun a m => h a (by simp [m])))
    simp [List.mapM_cons, hy, hys]

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions in
theorem proj_makeFun : ProjRefOk LiftAdmit.specMakeFun := by
  proj_start
  obtain ⟨i, r, l, h, srcs⟩ := shape
  obtain ⟨fe, hfe, len'⟩ := narrow.makeFunFits ins mem op i (.XReg r) l h
  have dstRng : r.val < 1024 := rng (.XReg r) (by simp [h])
  have itemsIn : ∀ a ∈ l.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    unfold beam.validate.check_args_ranges at hr
    obtain ⟨err, run, hr'⟩ := (bind_tc_ok_iff _ _ _).mp hr
    cases err with
    | some ce => simp at hr'
    | none =>
      have dv' : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by
        show (Slice.from ins.args.val ins.args.property).val = ins.args.val
        rw [Slice.from_val]
      have j2 : 2 < (alloc.vec.Vec.deref ins.args).val.length := by rw [dv', h]; simp
      have this := check_args_ranges_loop_none _ none 0#usize rfl run 2 j2 (by simp)
      have at2 : (alloc.vec.Vec.deref ins.args).val[2] = .List l := by
        simp only [dv', h]; rfl
      rw [at2] at this
      exact check_arg_ranges_list_items this
  have srcOk : ∀ a ∈ l.val, (ctx.src a).isSome := by
    intro a am
    have srcF0 := srcs a am
    have srcRng := itemsIn a am
    unfold Context.src
    rw [hlink, hm, hlit]
    cases a
    all_goals first
      | (exfalso; exact srcF0)
      | skip
    · simp [source, register, immediate]
    · rename_i i
      have hi : i.val < m.atoms.val.length := srcRng
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
      simp [source, register, immediate, hid]
    · have hr : _ < 1024 := srcRng
      simp [source, register, hr]
    · -- a module literal captured by the closure (main's literal move made it an F0 source)
      rename_i i
      have hi : i.val < m.literals.val.length := srcRng
      obtain ⟨v, hv⟩ := litsTotal i.val hi
      simp [source, register, immediate, hv]
    · simp [source, register, immediate]
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (mapM_isSome' l.val srcOk)
  have hfe' : ctx.module.funs.val[i.val]? = some fe := by rw [hm]; exact hfe
  simp [lowerInstruction, op, h, lowerSingle, hfe', len', hvs, register, dstRng]


open private lowerSingle arguments from BeamcProofs.Frontend.DecodeInstructions in
theorem proj_callFun2 : ProjRefOk LiftAdmit.specCallFun2 := by
  proj_start
  obtain ⟨tag, f, n, h, le, srcF0⟩ := shape
  have srcRng := rng f (by simp [h])
  have srcOk : (ctx.src f).isSome := by
    unfold Context.src
    rw [hlink, hm, hlit]
    cases f
    all_goals first
      | (exfalso; exact srcF0)
      | skip
    · simp [source, register, immediate]
    · rename_i i
      have hi : i.val < m.atoms.val.length := srcRng
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
      simp [source, register, immediate, hid]
    · have hr : _ < 1024 := srcRng
      simp [source, register, hr]
    · rename_i r isY ty
      have hfalse : isY = false := by simpa [LiftAdmit.F0FunSrc] using srcF0
      subst hfalse
      have hr : r.val < 1024 := srcRng
      simp [source, register, hr]
    · simp [source, register, immediate]
  obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.mp srcOk
  simp [lowerInstruction, op, h, lowerSingle, arguments, le, hfs]

/-- `jump Label`: the validator requires a label other than 0 (`label_required`) that the module
defines, so the reference front end resolves it to a PC. -/
theorem proj_jump : ProjRefOk LiftAdmit.specJump := by
  proj_start
  cases Loader.entry_of hoi (X := 61#u32) (by rw [op]; rfl) opInfo_61
  obtain ⟨l, h⟩ := shape
  have opc : ins.opcode = 61#u16 := UScalar.eq_of_val_eq (by rw [op]; rfl)
  have k0 := Loader.kindAt spec_L kinds' 0 (by simp) _ rfl (.Label l) (by simp [h])
  rw [opc] at k0
  obtain ⟨l', same, nz⟩ := kind_label_jump k0
  cases same
  have inRange : ArgInRange d (alloc.vec.Vec.deref dv) (.Label l) := rng (.Label l) (by simp [h])
  have defined : LabelDefined d l.val := by
    rcases inRange with zero | ⟨lt, set⟩
    · exact absurd zero nz
    · apply check_labels_defined hl
      have e : (alloc.vec.Vec.deref dv).val = dv.val := BeamcProofs.Ssa.deref_val dv
      have got : (alloc.vec.Vec.deref dv).val[l.val]? = some true := by
        rw [List.getElem?_eq_getElem lt]
        exact congrArg some set
      rwa [e] at got
  have arityAll : ∀ i ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 i.opcode) =
      ok (some oi) ∧ i.args.val.length = oi.arity.val := fun i im => by
    obtain ⟨oi, hoi, len, _⟩ := check_instr_operands_facts (ops i im)
    exact ⟨oi, hoi, len⟩
  obtain ⟨index, tgt, inside⟩ := labelDefined_target arityAll defined
  have off : index < ctx.offsets.size := by
    rw [hoff]
    simp [hmDef, instructionOffsets, List.length_scanl, stripReflection]
    omega
  have tgtM : target ctx.module l.val = some index := by rw [hm]; exact tgt
  have resolved : ctx.jumpTarget (.Label l) = some ctx.offsets[index] := by
    simp [Context.jumpTarget, nz, Context.pc, tgtM, off]
  rw [BeamcProofs.Opt.Extracted.LiftBridge.lower_jump ctx pc ins (.Label l) _ op h resolved]
  rfl
theorem proj_allocate : ProjRefOk LiftAdmit.specAllocate := by
  proj_start
  obtain ⟨n, k, h⟩ := shape
  have e : lowerInstruction ctx pc ins = some [.jump (pc + 1)] := by
    simp only [lowerInstruction, op, h]; rfl
  simp [e]

theorem proj_deallocate : ProjRefOk LiftAdmit.specDeallocate := by
  proj_start
  obtain ⟨n, h⟩ := shape
  have e : lowerInstruction ctx pc ins = some [.jump (pc + 1)] := by
    simp only [lowerInstruction, op, h]; rfl
  simp [e]

theorem proj_allocateHeap : ProjRefOk LiftAdmit.specAllocateHeap := by
  proj_start
  obtain ⟨n, heap, k, h⟩ := shape
  obtain ⟨_, hshape⟩ := check_instr_operands_parts hops
  obtain ⟨_, _, _, pheap, _⟩ := check_loader_shape_parts hshape
  obtain ⟨w, need⟩ := Option.isSome_iff_exists.mp ((heap_need_ok_true pheap).1 op heap (by simp [h]))
  have e : lowerInstruction ctx pc ins = Option.map (· :: [])
      (do let w ← heapNeed heap; return FullBeam.Instr.exec (.gcSafepoint w) [] []) := by
    simp only [lowerInstruction, op, h]; rfl
  simp [e, need]

private theorem mapM_isSome_y {regs : List BeamArg} (h : ∀ r ∈ regs, (yRegister r).isSome) :
    (regs.mapM yRegister).isSome := by
  induction regs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (ih fun z zm => h z (by simp [zm]))
    simp [List.mapM_cons, hy, hys]

theorem proj_initYregs : ProjRefOk LiftAdmit.specInitYregs := by
  proj_start
  obtain ⟨items, h, _⟩ := shape
  obtain ⟨_, hshape⟩ := check_instr_operands_parts hops
  obtain ⟨_, _, _, _, _, _, pinit, _⟩ := check_loader_shape_parts hshape
  have all := init_yregs_ok_true pinit op items (by simp [h])
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (mapM_isSome_y all)
  have e : lowerInstruction ctx pc ins = Option.map (· :: [])
      (do let dsts ← items.val.mapM yRegister; return FullBeam.Instr.exec (.nilFill dsts.length) [] dsts) := by
    simp only [lowerInstruction, op, h]; rfl
  rw [e]
  simp [hds]


/-- `swap` (a `.data` opcode): between two x registers it lowers through `LiftGuard.decodeData`. -/
theorem proj_swap : ProjOk LiftAdmit.specSwap := by
  proj_start
  obtain ⟨a, b, args⟩ : ∃ a b : U32, ins.args.val = [.XReg a, .XReg b] := shape
  have op169 : ins.opcode.val = 169 := op
  have ra : a.val < 1024 := rng (.XReg a) (by simp [args])
  have rb : b.val < 1024 := rng (.XReg b) (by simp [args])
  cases hl : lowerInstruction ctx pc ins with
  | some _ => simp [LiftGuard.lowerSource, hl]
  | none =>
    have guard : LiftGuard.decodeTypeGuard ctx ins = none := by
      simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op169]
    simp [LiftGuard.lowerSource, hl, guard, LiftGuard.decodeData, op169, args, register, ra, rb]

open private lowerSingle lowerNifStart arguments from BeamcProofs.Frontend.DecodeInstructions in
/-- The `projects` field of `nif_start` (`LiftAdmit.specNifStart`, outside the table): at its own
offset its index is found, the module prologue (`decode_prologue`) puts a `func_info` before it, and
that `func_info`'s `[atom, atom, arity]` (`decoded_func_info`) name a linked atom and at most 255
arguments. -/
theorem proj_nifStart : ProjRefOk LiftAdmit.specNifStart := by
  proj_start
  have op179 : ins.opcode.val = 179 := op
  have args : ins.args.val = [] := shape
  have insAtD : d.code.val[i]? = some ins := insAt
  -- the index `lowerNifStart` finds is `i`
  have hidx : ctx.offsets.findIdx? (· = pc) = some i := by
    rw [hoff]; exact offsets_findIdx (by rw [← hoff]; exact hpc)
  -- a `func_info` before `i`
  obtain ⟨k, hk, y, hy, fiy⟩ := decode_prologue hd i ins insAtD
    (fun hp => by rcases prologue_val hp with e | e | e | e | e <;> omega) (by omega)
  have hkLen : k < (m.code.val.take i).length := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_take]; exact Nat.lt_min.mpr ⟨hk, this⟩
  have yIn : y ∈ (m.code.val.take i).reverse := by
    rw [List.mem_reverse]
    have : (m.code.val.take i)[k]? = some y := by rw [List.getElem?_take_of_lt hk]; exact hy
    exact List.mem_of_getElem? this
  obtain ⟨fi, hfi⟩ : ∃ fi, (m.code.val.take i).reverse.find? (·.opcode.val = 2) = some fi := by
    cases h : (m.code.val.take i).reverse.find? (·.opcode.val = 2) with
    | some fi => exact ⟨fi, rfl⟩
    | none =>
      have := List.find?_eq_none.mp h y yIn
      simp [fiy] at this
  have fiOp : fi.opcode.val = 2 := by simpa using List.find?_some hfi
  have fiMem : fi ∈ d.code.val := by
    have := List.mem_reverse.mp (List.mem_of_find?_eq_some hfi)
    exact List.mem_of_mem_take this
  obtain ⟨kf, hkf⟩ := List.getElem?_of_mem fiMem
  obtain ⟨a, b, n, fiArgs, small, bIn⟩ := decoded_func_info hd hkf fiOp
  have bLt : b.val < d.atoms.val.length := by simpa [ArgInRange] using bIn
  obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn bLt)
  have hmod : ctx.module = m := hm
  have e : lowerInstruction ctx pc ins = (lowerNifStart ctx pc).map (· :: []) := by
    simp only [lowerInstruction, op179, args, lowerSingle]
  rw [e]
  simp [lowerNifStart, hidx, hmod, hfi, fiArgs, hlink, hfa, arguments, small]

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions in
theorem proj_getHd : ProjRefOk LiftAdmit.specGetHd := by
  proj_start
  obtain ⟨a, b, args⟩ : ∃ a b : U32, ins.args.val = [.XReg a, .XReg b] := shape
  have op162 : ins.opcode.val = 162 := op
  have ra : a.val < 1024 := rng (.XReg a) (by simp [args])
  have rb : b.val < 1024 := rng (.XReg b) (by simp [args])
  simp only [lowerInstruction, op162, args, lowerSingle]
  unfold Context.src
  rw [hlink, hm, hlit]
  simp [source, register, ra, rb]

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions in
theorem proj_eqExact : ProjRefOk LiftAdmit.specEqExact := by
  proj_start
  obtain ⟨l, a, b, args, nz, srcA, srcB⟩ := shape
  have op43 : ins.opcode.val = 43 := op
  have inRange : ArgInRange d (alloc.vec.Vec.deref dv) (.Label l) := rng (.Label l) (by simp [args])
  have defined : LabelDefined d l.val := by
    rcases inRange with zero | ⟨lt, set⟩
    · exact absurd zero nz
    · apply check_labels_defined hl
      have e : (alloc.vec.Vec.deref dv).val = dv.val := BeamcProofs.Ssa.deref_val dv
      have got : (alloc.vec.Vec.deref dv).val[l.val]? = some true := by
        rw [List.getElem?_eq_getElem lt]
        exact congrArg some set
      rwa [e] at got
  have arityAll : ∀ i ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 i.opcode) =
      ok (some oi) ∧ i.args.val.length = oi.arity.val := fun i im => by
    obtain ⟨oi, hoi, len, _⟩ := check_instr_operands_facts (ops i im)
    exact ⟨oi, hoi, len⟩
  obtain ⟨index, tgt, inside⟩ := labelDefined_target arityAll defined
  have off : index < ctx.offsets.size := by
    rw [hoff]
    simp [hmDef, instructionOffsets, List.length_scanl, stripReflection]
    omega
  have tgtM : target ctx.module l.val = some index := by rw [hm]; exact tgt
  have resolved : ctx.pc l.val = some ctx.offsets[index] := by
    simp [Context.pc, tgtM, off]
  have srcSome : ∀ x, LiftF0Rows.F0CmpSrc x → x ∈ ins.args.val → (ctx.src x).isSome := by
    intro x hx mem
    have xRng := rng x mem
    unfold Context.src
    rw [hlink, hm, hlit]
    cases x
    all_goals first
      | (exfalso; exact hx)
      | skip
    · simp [source, register, immediate]
    · rename_i i
      have hi : i.val < m.atoms.val.length := xRng
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
      simp [source, register, immediate, hid]
    · have hr : _ < 1024 := xRng
      simp [source, register, hr]
    · have hr : _ < 1024 := xRng
      simp [source, register, hr]
    · simp [source, register, immediate]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (srcSome a srcA (by simp [args]))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (srcSome b srcB (by simp [args]))
  simp [lowerInstruction, op43, args, lowerSingle, Context.failTarget, nz, resolved, hx, hy]

open private selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard in
private theorem selectCases_isSome (ctx : Context) : ∀ (l : List beam.BeamArg),
    (∀ k (hk : k < l.length), k % 2 = 0 → (ctx.src l[k]).isSome) →
    (∀ k (hk : k < l.length), k % 2 = 1 → (ctx.jumpTarget l[k]).isSome) → (selectCases ctx l).isSome
  | key :: label :: tail, hs, hj => by
    have h0 := hs 0 (by simp) rfl
    have h1 := hj 1 (by simp) rfl
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h1
    have rest := selectCases_isSome ctx tail
      (fun k hk e => hs (k + 2) (by simp; omega) (by omega))
      (fun k hk e => hj (k + 2) (by simp; omega) (by omega))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp rest
    simp [selectCases, hx, ht, hr]
  | [], _, _ => by simp [selectCases]
  | [_], _, _ => by simp [selectCases]

open private selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard in
/-- `select_val` (59) / `select_tuple_arity` (60): the reference front end does not lower them; with
an x register subject, table keys and defined non-zero labels they lower through
`LiftGuard.decodeSelect`. -/
theorem proj_select {spec : LiftAdmit.OpSpec} (specOp : spec.opcode = 59 ∨ spec.opcode = 60)
    (specShape : spec.shape = LiftAdmit.selectValShape) : ProjOk spec := by
  obtain ⟨specOpcode, specShape'⟩ := spec
  obtain rfl : specShape' = LiftAdmit.selectValShape := specShape
  proj_start
  obtain ⟨a, r, f, items, args, subj, nz, _, _, pairs⟩ := shape
  have opSel : ins.opcode.val = 59 ∨ ins.opcode.val = 60 := by rw [op]; exact specOp
  have rr : r.val < 1024 := by
    have inRange := rng a (by simp [args])
    rcases subj with rfl | ⟨hint, rfl⟩ <;> exact inRange
  have itemsIn : ∀ a ∈ items.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    unfold beam.validate.check_args_ranges at hr
    obtain ⟨err, run, hr'⟩ := (bind_tc_ok_iff _ _ _).mp hr
    cases err with
    | some ce => simp at hr'
    | none =>
      have dv' : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by
        show (Slice.from ins.args.val ins.args.property).val = ins.args.val
        rw [Slice.from_val]
      have j2 : 2 < (alloc.vec.Vec.deref ins.args).val.length := by rw [dv', args]; simp
      have this := check_args_ranges_loop_none _ none 0#usize rfl run 2 j2 (by simp)
      have at2 : (alloc.vec.Vec.deref ins.args).val[2] = .List items := by
        simp only [dv', args]; rfl
      rw [at2] at this
      exact check_arg_ranges_list_items this
  have arityAll : ∀ i ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 i.opcode) =
      ok (some oi) ∧ i.args.val.length = oi.arity.val := fun i im => by
    obtain ⟨oi, hoi, len, _⟩ := check_instr_operands_facts (ops i im)
    exact ⟨oi, hoi, len⟩
  have labelOk : ∀ l : U32, l.val ≠ 0 → ArgInRange d (alloc.vec.Vec.deref dv) (.Label l) →
      (ctx.jumpTarget (.Label l)).isSome := by
    intro l lnz inRange
    have defined : LabelDefined d l.val := by
      rcases inRange with zero | ⟨lt, set⟩
      · exact absurd zero lnz
      · apply check_labels_defined hl
        have e : (alloc.vec.Vec.deref dv).val = dv.val := BeamcProofs.Ssa.deref_val dv
        have got : (alloc.vec.Vec.deref dv).val[l.val]? = some true := by
          rw [List.getElem?_eq_getElem lt]
          exact congrArg some set
        rwa [e] at got
    obtain ⟨index, tgt, inside⟩ := labelDefined_target arityAll defined
    have off : index < ctx.offsets.size := by
      rw [hoff]
      simp [hmDef, instructionOffsets, List.length_scanl, stripReflection]
      omega
    have tgtM : target ctx.module l.val = some index := by rw [hm]; exact tgt
    simp [Context.jumpTarget, lnz, Context.pc, tgtM, off]
  have keyOk : ∀ x, LiftAdmit.F0SwitchKey x → x ∈ items.val → (ctx.src x).isSome := by
    intro x hx mem
    have xRng := itemsIn x mem
    unfold Context.src
    rw [hlink, hm, hlit]
    cases x
    all_goals try (exfalso; exact hx)
    · simp [source, register, immediate]
    · rename_i i
      have hi : i.val < m.atoms.val.length := xRng
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
      simp [source, register, immediate, hid]
    · rename_i n
      have small : n.val < 9223372036854775808 := by have : n.val < 2 ^ 59 := hx; omega
      simp [source, register, immediate]
      exact small
  have casesOk := selectCases_isSome ctx items.val
    (fun k hk e => keyOk _ ((pairs k hk).1 e) (List.getElem_mem hk))
    (fun k hk e => by
      obtain ⟨l, hl', lnz⟩ := (pairs k hk).2 e
      rw [hl']
      exact labelOk l lnz (by rw [← hl']; exact itemsIn _ (List.getElem_mem hk)))
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp casesOk
  obtain ⟨tf, htf⟩ := Option.isSome_iff_exists.mp (labelOk f nz (rng (.Label f) (by simp [args])))
  have hv : ctx.src a = some (.reg r.val) := by
    unfold Context.src
    rw [hlink, hm, hlit]
    rcases subj with rfl | ⟨hint, rfl⟩ <;> simp [source, register, rr]
  cases hl0 : lowerInstruction ctx pc ins with
  | some _ => simp [LiftGuard.lowerSource, hl0]
  | none =>
    have guard : LiftGuard.decodeTypeGuard ctx ins = none := by
      rcases opSel with o | o <;> simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, o]
    have data : LiftGuard.decodeData ctx ins = none := by
      rcases opSel with o | o <;> simp [LiftGuard.decodeData, o]
    rcases opSel with o | o <;>
      simp [LiftGuard.lowerSource, hl0, guard, data, LiftGuard.decodeSelect, o, args, hv, hcs, htf]

theorem proj_selectVal : ProjOk LiftAdmit.specSelectVal := proj_select (.inl rfl) rfl

theorem proj_selectArity : ProjOk LiftAdmit.specSelectArity := proj_select (.inr rfl) rfl

/-- **The `projects` field of every entry.** -/
theorem projects_all : ∀ spec ∈ LiftAdmit.admittedSpecs, ProjOk spec :=
  LiftAdmit.forall_spec (projOk_of_ref proj_label) (projOk_of_ref proj_funcInfo)
    (projOk_of_ref proj_intCodeEnd) (projOk_of_ref proj_call) (projOk_of_ref proj_callLast)
    (projOk_of_ref proj_callOnly) (projOk_of_ref proj_return) (projOk_of_ref proj_move)
    (projOk_of_ref proj_callExtOnly) (projOk_of_ref proj_line) (projOk_of_ref proj_testHeap)
    (projOk_of_ref proj_callFun) (projOk_of_ref proj_makeFun) (projOk_of_ref proj_callFun2)
    (projOk_of_ref proj_jump) (projOk_of_ref proj_allocate) (projOk_of_ref proj_allocateHeap)
    (projOk_of_ref proj_deallocate) (projOk_of_ref proj_initYregs) proj_swap
    (projOk_of_ref proj_getHd) (projOk_of_ref proj_eqExact) proj_selectVal proj_selectArity
    (projOk_of_ref proj_nifStart)

/-- The instruction has an opcode and a shape whose projection is proved. -/
def Projects (ins : BeamInstr) : Prop :=
  ∃ spec, ProjOk spec ∧ ins.opcode.val = spec.opcode ∧ spec.shape ins

/-- Every instruction of a decoded module with a proved projection lowers under the source front end. -/
theorem lower_f0 (hd : beam.decode_module bytes = ok (.Ok d)) (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) (narrow : TablesNarrow m)
    {lits : List (Option FullVal)} (litsTotal : ∀ i, i < m.literals.val.length → ∃ v, lits[i]? = some (some v))
    {ctx : Context} (hctx : moduleContext link m lits = some ctx)
    {i : Nat} {ins : BeamInstr} (insAt : m.code.val[i]? = some ins) (f0 : Projects ins)
    {pc : Nat} (hpc : ctx.offsets[i]? = some pc) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  obtain ⟨spec, proj, op, shape⟩ := f0
  exact proj hd hm atomsIn narrow litsTotal hctx insAt op shape hpc

end Lower

/-! ### One module -/

private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => by simp
  | x :: rest, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (l := rest) fun z zm => h z (by simp [zm]))
    simp [List.mapM_cons, hy, hys]

/-! ### The source projection of a module

`Frontend.projectModule_tables` is the tables half of `Frontend.projectModule_isSome` (export and
local fun entries, distinct linked export keys); the source projection (`LiftGuard.projectSource`) builds its
tables the same way and differs only in how it lowers the code (`LiftGuard.lowerSource`). -/

open private exportEntries localFunEntries from BeamcProofs.Frontend.DecodeToFullBeam
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- **A module whose instructions all lower under `lowerSource` projects** (the reference projection
when the reference front end lowers every instruction, the extended one otherwise). The tables
premises are `projectModule_tables`'s conclusion, shared with the reference projection. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftGuard.projectSource_isSome {link : Frontend.Linkage} {module : beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (accepted : Frontend.tablesAccepted module = true)
    (hctx : Frontend.moduleContext link module literals = some ctx)
    (rows : (LiftGuard.sourcePieces ctx).isSome)
    (tables : ∃ entries fs, exportEntries ctx = some entries ∧
      localFunEntries ctx = some fs ∧ (entries.map Prod.fst).Nodup) :
    (LiftGuard.projectSource link module literals).isSome := by
  obtain ⟨entries, fs, hentries, hfuns, nodup⟩ := tables
  obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp rows
  unfold LiftGuard.projectSource
  split
  · rfl
  · simp [extendedModule, accepted, hctx, hrs, hentries, hfuns, nodup]

/-- **A narrow decoded module projects** (to the source program: the reference projection when
every instruction lowers under the reference front end, the extended one otherwise). -/
theorem projectSource_some {link : Linkage} {m d : BeamModule} {bytes : Slice U8}
    (hd : beam.decode_module bytes = ok (.Ok d)) (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) (narrow : TablesNarrow m)
    (atomsUnique : m.atoms.val.Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (f0 : ∀ ins ∈ m.code.val, ins.opcode.val ≠ 177 → ins.opcode.val ∉ Fragment.floatOps →
      ins.opcode.val ∉ Fragment.startMatchOps → ins.opcode.val ∉ Fragment.bsMatchOps → Projects ins)
    (literals : List (Option FullVal))
    (createBin : Fragment.GroupLowers link m literals Fragment.createBinOps)
    (floats : Fragment.GroupLowers link m literals Fragment.floatOps)
    (startMatch : Fragment.GroupLowers link m literals Fragment.startMatchOps)
    (bsMatch : Fragment.GroupLowers link m literals Fragment.bsMatchOps)
    (litsTotal : ∀ i, i < m.literals.val.length → ∃ v, literals[i]? = some (some v)) :
    ∃ p, LiftGuard.projectSource link m literals = some p := by
  subst hm
  set m := stripReflection d with hmDef
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have arity := fun ins mem => check_instr_operands_arity (ops ins mem)
  have funsUnique := ConformanceUnique.check_conformance_unique
    (ConformanceUnique.validate_module_conformance (decode_module_validated hd))
  have accepted := tablesAccepted_of_narrow narrow atomsUnique exportsUnique funsUnique.2.1
    funsUnique.2.2.1 arity
  have atoms0 : 0 < m.atoms.val.length := by
    have := narrow.moduleAtom
    rcases h : m.atoms.val with _ | ⟨a, rest⟩
    · rw [h] at this; cases this
    · simp
  obtain ⟨modAtom, hmod⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn atoms0)
  set ctx : Context := { link := link, module := m, modAtom := modAtom, literals := literals, offsets := instructionOffsets m } with hctxDef
  have hctx : moduleContext link m literals = some ctx := by simp [moduleContext, hmod, ctx]
  have offsetsLen : ctx.offsets.size = m.code.val.length + 1 := by
    simp [ctx, instructionOffsets, List.length_scanl]
  -- instructions
  have pieces : (LiftGuard.sourcePieces ctx).isSome := by
    unfold LiftGuard.sourcePieces
    apply mapM_isSome
    rintro ⟨ins, i⟩ mem
    have hi : i < m.code.val.length := (List.mem_zipIdx mem).2.1 |> fun h => by simpa using h
    have insAt : m.code.val[i]? = some ins := by
      have := List.mem_zipIdx mem
      simpa [List.getElem?_eq_getElem hi] using this.2.2.symm
    have insMem : ins ∈ m.code.val := List.mem_of_getElem? insAt
    obtain ⟨pc, hpc⟩ : ∃ pc, ctx.offsets[i]? = some pc :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (by
      by_cases h177 : ins.opcode.val = 177
      · exact createBin ctx hctx i ins insAt (by simp [Fragment.createBinOps, h177]) pc hpc
      · by_cases hFlt : ins.opcode.val ∈ Fragment.floatOps
        · exact floats ctx hctx i ins insAt hFlt pc hpc
        · by_cases hStart : ins.opcode.val ∈ Fragment.startMatchOps
          · exact startMatch ctx hctx i ins insAt hStart pc hpc
          · by_cases hBsm : ins.opcode.val ∈ Fragment.bsMatchOps
            · exact bsMatch ctx hctx i ins insAt hBsm pc hpc
            · exact lower_f0 hd rfl atomsIn narrow litsTotal hctx insAt (f0 ins insMem h177 hFlt hStart hBsm) hpc)
    simp [hpc, hout]
  have exportOne : ∀ e ∈ m.exports.val, ∃ atom pc, atomId link m e.fun_atom.val = some atom ∧
      ctx.pc e.label.val = some pc := by
    intro e em
    obtain ⟨atom, hatom⟩ := Option.isSome_iff_exists.mp
      (atomId_isSome atomsIn (narrow.exportAtoms e em))
    obtain ⟨index, ht, hlen⟩ := labelDefined_target arity (narrow.exportLabels e em)
    have pcSome : (ctx.pc e.label.val).isSome := by
      have codeLen : m.code.val.length = d.code.val.length := rfl
      have hlt : index < ctx.offsets.size := by omega
      unfold Context.pc
      rw [show ctx.module = m from rfl, show target m e.label.val = target d e.label.val from rfl, ht]
      simp [Array.getElem?_eq_getElem hlt]
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp pcSome
    exact ⟨atom, pc, hatom, hpc⟩
  have funPc : ∀ f ∈ m.funs.val, (ctx.pc f.label.val).isSome := by
    intro f fm
    obtain ⟨index, ht, hlen⟩ := labelDefined_target arity (narrow.funLabels f fm)
    have codeLen : m.code.val.length = d.code.val.length := rfl
    have hlt : index < ctx.offsets.size := by omega
    unfold Context.pc
    rw [show ctx.module = m from rfl, show target m f.label.val = target d f.label.val from rfl, ht]
    simp [Array.getElem?_eq_getElem hlt]
  exact Option.isSome_iff_exists.mp (LiftGuard.projectSource_isSome accepted hctx pieces
    (projectModule_tables hctx exportOne funPc exportsUnique atomsUnique))

/-! ### Every module has a context -/

section Contexts

open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

private theorem module_tables_cover {prog : BeamcCore.Lift.beam.BeamProgram}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {base : Slice U32}
    {decoded : Slice (alloc.vec.Vec beamc_core.beam.etf.EtfTerm)}
    {tab : BeamcCore.Lift.ssa.program.Tables} :
    Post (BeamcCore.Lift.ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => prog.modules.val.length ≤ mods.val.length
      | .Err _ => True) := by
  intro out run
  unfold BeamcCore.Lift.ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : BeamcCore.Lift.ssa.program.Tables ×
        alloc.vec.Vec BeamcCore.Opt.ssa.program.ModCtx × alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => prog.modules.val.length ≤ mods.val.length
      | .Err _ => True)
    rfl ?_ out run
  rintro ⟨current, mods, keys, mi⟩ size step stepped
  change mods.val.length = mi.val at size
  dsimp only at stepped
  unfold BeamcCore.Lift.ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · rename_i atEnd
    obtain rfl := Result.ok_injective stepped
    show prog.modules.val.length ≤ mods.val.length
    rw [size, atEnd]
    simp
  · obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      show added.val.length = next.val
      simp [appended, size, counted]

private theorem resolve_tables_length {prog : BeamcCore.Lift.beam.BeamProgram}
    {keys deferred : Slice (U64 × U32)} {mods : Slice BeamcCore.Opt.ssa.program.ModCtx}
    {literals : alloc.vec.Vec BeamcCore.Opt.ssa.LitNode} :
    Post (BeamcCore.Lift.ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => out.2.1.val.length = mods.val.length) := by
  intro out run
  unfold BeamcCore.Lift.ssa.program.resolve_module_tables
    BeamcCore.Lift.ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice BeamcCore.Opt.ssa.program.ModCtx ×
        alloc.vec.Vec BeamcCore.Opt.ssa.LitNode × alloc.vec.Vec BeamcCore.Opt.ssa.SsaRecordDef ×
        Usize) => state.1.val.length = mods.val.length)
    (property := fun out => out.2.1.val.length = mods.val.length) rfl ?_ out run
  rintro ⟨current, pool, records, mi⟩ held step stepped
  change current.val.length = mods.val.length at held
  dsimp only at stepped
  unfold BeamcCore.Lift.ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ :=
      (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    unfold Slice.index_mut_usize at opened
    obtain ⟨_, read, opened⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    have updated : (current.set mi changed).val.length = mods.val.length := by
      rw [Slice.set_val_eq, List.length_set]; exact held
    cases result with
    | Ok _ =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact updated
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      exact updated

/-- **Every module of a prepared program has a context.** -/
theorem prepared_contexts {prog : BeamcCore.Lift.beam.BeamProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {d : Bool} (prepared : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ k < prog.modules.val.length, ∃ mc, plan.ctx.mods.val[k]? = some mc := by
  unfold
    BeamcCore.Lift.ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    have cover := module_tables_cover _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change prog.modules.val.length ≤ mods.val.length at cover
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ :=
                 (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
               have kept := resolve_tables_length _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 intro k hk
                 change changed.val.length = _ at kept
                 refine ⟨_, List.getElem?_eq_getElem (?_ : k < changed.val.length)⟩
                 have : (alloc.vec.Vec.deref mods).val.length = mods.val.length :=
                   congrArg List.length (BeamcProofs.Ssa.deref_val mods)
                 have : mods.slice.val.length = mods.val.length := rfl
                 omega)
            | obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared)

end Contexts

/-! ### The program -/

private theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → List.Forall₂ (fun x y => f x = some y) l out
  | [], out, h => by simp at h; subst h; exact .nil
  | x :: rest, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys, hys, h⟩ := h
    have e : y :: ys = out := Option.some.inj h
    subst e
    exact .cons hy (mapM_forall₂ hys)

/-- **`projectModules` accepts** when every module is prepared and no two modules have one atom. -/
theorem projectModules_some {link : Linkage} {plan : LiftSourceNames.Plan}
    {literals : Nat → List (Option FullVal)}
    (each : ∀ k < plan.prog.modules.val.length, ∃ entry,
      LiftSourceNames.preparedModule link plan literals k = some entry)
    (distinct : ∀ k k' e e', LiftSourceNames.preparedModule link plan literals k = some e →
      LiftSourceNames.preparedModule link plan literals k' = some e' → e.1 = e'.1 → k = k') :
    ∃ raw names, LiftSourceNames.projectModules link plan literals = some (raw, names) := by
  obtain ⟨entries, hentries⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := LiftSourceNames.preparedModule link plan literals)
      (l := List.range plan.prog.modules.val.length) fun k km => by
        obtain ⟨e, he⟩ := each k (List.mem_range.mp km)
        simp [he])
  have rel := mapM_forall₂ hentries
  have len := rel.length_eq
  have at_ : ∀ i (hi : i < entries.length),
      LiftSourceNames.preparedModule link plan literals i = some entries[i] := by
    intro i hi
    have := (List.forall₂_iff_get.mp rel).2 i (by simp at len ⊢; omega) hi
    simpa using this
  have nodup : (entries.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ same
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map] at same
    exact Fin.ext (distinct i j _ _ (at_ i hi) (at_ j hj) same)
  have some : (LiftSourceNames.projectModules link plan literals).isSome := by
    simp [LiftSourceNames.projectModules, hentries, nodup]
  obtain ⟨⟨raw, names⟩, h⟩ := Option.isSome_iff_exists.mp some
  exact ⟨raw, names, h⟩

/-! ### The compiled program -/

section Compiled

open BeamcProofs.Lift.AtomSort

/-- `RealLift.atomMap_linked` for a lifted and prepared program (before `projectModules` is known). -/
theorem atomMap_linked' {beam' : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Linkage}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam' mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam' = ok (.Ok plan))
    (linkNames : link.names = core.atom_table.val)
    {mi : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam'.modules.val[mi]? = some m)
    (atCtx : plan.ctx.mods.val[mi]? = some mc)
    {i : Nat} {g : U32} (mapped : mc.atom_map.val[i]? = some g) :
    Frontend.atomId link m i = some g.val := by
  obtain ⟨plan', prepared, _, _, atoms, _⟩ := LiftProgram.lift_program_tables lifts
  have samePlan : plan' = plan := by
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    exact e.symm
  subst samePlan
  obtain ⟨col, bases, finished, small, based, maps⟩ := LiftAtomMap.prepared_atom_maps prepares
  obtain ⟨nd, _, ids⟩ := finish_ids small finished
  obtain ⟨m', b, hm', hb, len, at_⟩ := maps mi mc atCtx
  rw [atModule] at hm'
  obtain rfl := Option.some.inj hm'
  have hi : i < m.atoms.val.length := by
    rw [← len]; exact (List.getElem?_eq_some_iff.mp mapped).1
  have hmi : mi < beam'.modules.val.length := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨b', hb', fits, sits⟩ := based mi hmi
  have mEq : beam'.modules.val[mi] = m := by
    rw [List.getElem?_eq_getElem hmi] at atModule; exact Option.some.inj atModule
  rw [mEq] at fits sits
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  have idAt : (plan'.ctx.atoms.appearance_ids.val)[b.val + i]? = some g := by
    rw [← at_ i hi]; exact mapped
  obtain ⟨g', hg', named⟩ := ids (b.val + i) (by omega)
  rw [idAt] at hg'
  obtain rfl := Option.some.inj hg'
  rw [sits i hi] at named
  obtain ⟨text, atomText⟩ : ∃ text, m.atoms.val[i]? = some text :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  rw [atomText] at named
  have gLt : g.val < plan'.ctx.atoms.names.val.length := (List.getElem?_eq_some_iff.mp named).1
  have gName : plan'.ctx.atoms.names.val[g.val] = text := by
    rw [List.getElem?_eq_getElem gLt] at named; exact Option.some.inj named
  unfold Frontend.atomId
  rw [atomText, Option.bind_some, linkNames, atoms]
  apply List.idxOf?_eq_some_iff.mpr
  refine ⟨gLt, gName, fun j hj same => ?_⟩
  have := List.pairwise_iff_getElem.mp nd j g.val (by omega) gLt hj
  exact this (same.trans gName.symm)

/-- The closure names of a module (`LiftIndirect.closureNames`) are distinct both ways: both
components are the FunT index, and the FunT indices are distinct. -/
theorem closureNames_nodup {m : BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (ids : (m.funs.val.map fun f => f.index.val).Nodup)
    (labels : (m.funs.val.map fun f => f.label.val).Nodup)
    (inj : LiftReachableFrames.LabelsInjective mc.label_func.val) :
    ((LiftIndirect.closureNames m mc).map Prod.fst).Nodup ∧
      ((LiftIndirect.closureNames m mc).map Prod.snd).Nodup := by
  unfold LiftIndirect.closureNames
  generalize m.funs.val = rows at ids labels
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at ids labels
    obtain ⟨ih1, ih2⟩ := ih ids.2 labels.2
    rw [List.filterMap_cons]
    cases hid : mc.label_func.val[row.label.val]? with
    | none => simpa using ⟨ih1, ih2⟩
    | some id =>
      by_cases hn : id = BeamcCore.Lift.ssa.program.NONE
      · simpa [hn] using ⟨ih1, ih2⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, hn, ite_false, List.map_cons,
          List.nodup_cons]
        refine ⟨⟨?_, ih1⟩, ⟨?_, ih2⟩⟩
        · intro mem
          obtain ⟨⟨i, j⟩, pm, rfl⟩ := List.mem_map.mp mem
          obtain ⟨r, rm, hr⟩ := List.mem_filterMap.mp pm
          cases hr' : mc.label_func.val[r.label.val]? with
          | none => simp [hr'] at hr
          | some id' =>
            by_cases hn' : id' = BeamcCore.Lift.ssa.program.NONE
            · simp [hr', hn'] at hr
            · simp [hr', hn'] at hr
              obtain ⟨e, -⟩ := hr
              exact ids.1 ⟨r, rm, e⟩
        · intro mem
          obtain ⟨⟨i, j⟩, pm, hj⟩ := List.mem_map.mp mem
          obtain ⟨r, rm, hr⟩ := List.mem_filterMap.mp pm
          cases hr' : mc.label_func.val[r.label.val]? with
          | none => simp [hr'] at hr
          | some id' =>
            by_cases hn' : id' = BeamcCore.Lift.ssa.program.NONE
            · simp [hr', hn'] at hr
            · simp [hr', hn'] at hr
              obtain ⟨-, rfl⟩ := hr
              simp only at hj
              exact ids.1 ⟨r, rm, hj⟩

/-- A module of a certified run is a decoded module, and its atoms are names of the linkage. -/
theorem compiled_decoded {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    {link : Linkage} (linked : link.names = st.core.atom_table.val)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan))
    {m : BeamModule} (mem : m ∈ st.beam.modules.val) :
    ∃ bytes d, beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d ∧
      ∀ a ∈ m.atoms.val, a ∈ link.names := by
  have mem' : m ∈ st.modules := by rw [← compiled.program]; exact mem
  obtain ⟨bytes, d, hd, hmd⟩ : ∃ bytes d, beamc_core.beam.decode_module bytes = ok (.Ok d) ∧
      m = stripReflection d := by
    have related : ∀ {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule},
        List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
          m = stripReflection decoded) rs ms →
        ∀ m ∈ ms, ∃ bytes d, beamc_core.beam.decode_module bytes = ok (.Ok d) ∧
          m = stripReflection d := by
      intro rs ms h
      induction h with
      | nil => simp
      | cons head _ ih =>
        intro m inside
        rcases List.mem_cons.mp inside with rfl | later
        · obtain ⟨d, ok, rfl⟩ := head
          exact ⟨_, d, ok, rfl⟩
        · exact ih m later
    exact related compiled.decoded m mem'
  -- atoms are linked names
  have atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names := by
    intro a am
    obtain ⟨plan', prepared', _, _, atomsEq, _⟩ := LiftProgram.lift_program_tables compiled.lifted
    have samePlan : plan' = plan := by
      rw [prepared] at prepared'
      have e := Result.ok_injective prepared'
      injection e with e
      exact e.symm
    subst samePlan
    obtain ⟨ea, col1, y, col2, hseed, hcoll, hfin, fits⟩ :=
      BeamcProofs.Lift.AtomTable.lift_prepare_atoms prepared
    have inCol := BeamcProofs.Lift.AtomTable.collect_input_atoms hcoll _ mem a am
    have inNames := BeamcProofs.Lift.AtomTable.finish_names fits hfin a inCol
    rw [linked, atomsEq]
    exact inNames
  exact ⟨bytes, d, hd, hmd, atomsIn⟩

/-- **`DECODE-PROJ` on the narrow build**, from the narrow check's table facts and the projection of
each instruction (`f0`). -/
theorem sourceProjects_narrow {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    {link : Linkage} (linked : link.names = st.core.atom_table.val)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan))
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i))
    (tables : ∀ m ∈ st.beam.modules.val, TablesNarrow m)
    (f0 : ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, ins.opcode.val ≠ 177 →
      ins.opcode.val ∉ Fragment.floatOps →
      ins.opcode.val ∉ Fragment.startMatchOps →
      ins.opcode.val ∉ Fragment.bsMatchOps → Projects ins)
    (litsTotal : ∀ k m, st.beam.modules.val[k]? = some m → ∀ i, i < m.literals.val.length →
      ∃ v, (moduleLiterals link st.beam.modules.val k)[i]? = some (some v))
    (namesDistinct : ∀ (i j : Nat) (m m' : BeamModule), st.beam.modules.val[i]? = some m →
      st.beam.modules.val[j]? = some m' → m.«name» = m'.«name» → i = j) :
    ∃ raw names, LiftSourceNames.projectModules link plan
      (moduleLiterals link st.beam.modules.val) = some (raw, names) := by
  have planProg : plan.prog = st.beam := LiftProgram.prepared_program (deferOnLoad := false) prepared
  -- every module's facts
  have facts : ∀ k m, st.beam.modules.val[k]? = some m →
      ∃ mc, plan.ctx.mods.val[k]? = some mc ∧ atomId link m 0 = some mc.mod_atom.val ∧
        (∃ p, LiftGuard.projectSource link m (moduleLiterals link st.beam.modules.val k) = some p) ∧
        (m.funs.val.map fun f => f.index.val).Nodup ∧ (m.funs.val.map fun f => f.label.val).Nodup := by
    intro k m hm
    have mem : m ∈ st.beam.modules.val := List.mem_of_getElem? hm
    have hk : k < st.beam.modules.val.length := (List.getElem?_eq_some_iff.mp hm).1
    obtain ⟨mc, hmc⟩ := prepared_contexts prepared k hk
    have first := NarrowFacts.prepared_mod_atoms prepared mc (List.mem_of_getElem? hmc)
    have named := atomMap_linked' compiled.lifted prepared linked hm hmc first
    obtain ⟨bytes, d, hd, hmd, atomsIn⟩ := compiled_decoded compiled linked prepared mem
    have uniq := (inFragment k m hm).exportsUnique
    obtain ⟨p, hp⟩ := projectSource_some hd hmd atomsIn (tables m mem)
      (inFragment k m hm).atomsUnique uniq (f0 m mem) (moduleLiterals link st.beam.modules.val k)
      (inFragment k m hm).createBin (inFragment k m hm).floats
      (inFragment k m hm).startMatch (inFragment k m hm).bsMatch (litsTotal k m hm)
    have funsUnique := ConformanceUnique.check_conformance_unique
      (ConformanceUnique.validate_module_conformance (decode_module_validated hd))
    subst hmd
    exact ⟨mc, hmc, named, ⟨_, hp⟩, funsUnique.2.1,
      funsUnique.2.2.1⟩
  apply projectModules_some
  · intro k hk
    rw [planProg] at hk
    obtain ⟨m, hm⟩ : ∃ m, st.beam.modules.val[k]? = some m := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨mc, hmc, named, ⟨p, hp⟩, idsUnique, labelsUnique⟩ := facts k m hm
    have hm' : plan.prog.modules.val[k]? = some m := by rw [planProg]; exact hm
    have inj := LiftReachableFrames.prepared_labels_injective (d := false) prepared k mc hmc
    obtain ⟨forward, backward⟩ := closureNames_nodup idsUnique labelsUnique inj
    refine ⟨_, LiftSourceNames.prepared_module_at hm' hmc named hp forward backward⟩
  · intro k k' e e' he he' same
    have row : ∀ j entry, LiftSourceNames.preparedModule link plan
        (moduleLiterals link st.beam.modules.val) j = some entry →
        ∃ m, st.beam.modules.val[j]? = some m ∧ atomId link m 0 = some entry.1 := by
      intro j entry h
      unfold LiftSourceNames.preparedModule at h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨mc, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨atom, hatom, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · rw [planProg] at hm
          refine ⟨m, hm, ?_⟩
          rw [← Option.some.inj h]
          exact hatom
        · cases h
    obtain ⟨m, hm, ha⟩ := row k e he
    obtain ⟨m', hm', ha'⟩ := row k' e' he'
    rw [same] at ha
    have firsts := atomId_first_ne ha ha'
    rw [(tables m (List.mem_of_getElem? hm)).moduleAtom,
      (tables m' (List.mem_of_getElem? hm')).moduleAtom] at firsts
    exact namesDistinct k k' m m' hm hm' (Option.some.inj firsts)

end Compiled

end BeamcProofs.Top.DecodeProj
