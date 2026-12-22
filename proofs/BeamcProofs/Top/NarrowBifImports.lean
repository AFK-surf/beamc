import BeamcProofs.Top.NarrowLiterals

/-! # The narrow build's BIF imports (`check_narrow`, `BIF-IMPORT`)

`check_narrow` refuses, fail closed, a program with a BIF instruction (`bif0`-`bif3`, `gc_bif1`-`gc_bif3`) whose
import is not a BIF (`resolves_to_bif`) or is `erlang:apply`. The bytecode validator compares the arity alone;
OTP's loader refuses such a module (`import %d not a BIF`), `erlang:apply` included.

* `bifImports_of_narrow : BifImports prog`
-/

namespace BeamcProofs.Top.NarrowBifImports

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind)
open BeamcProofs.Lift.AtomTable (vec_index_ok)
open BeamcProofs.Sim.BeamToSsa.LiftRegisters (indexed_of_getElem?)

/-- `bif0`, `bif1`, `bif2`, `gc_bif1`, `gc_bif2`, `gc_bif3`, `bif3`. -/
def callOpcodes : List Nat := [9, 10, 11, 124, 125, 152, 185]

/-- The position of the import: first in `bif0`, after the failure label in `bif1`-`bif3`, after the failure
label and the live count in `gc_bif1`-`gc_bif3`. -/
def importPos (op : Nat) : Nat := if op = 9 then 0 else if op = 124 ∨ op = 125 ∨ op = 152 then 2 else 1

/-- The import of every BIF instruction is a BIF, and not `erlang:apply`. -/
def BifImports (prog : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ins.opcode.val ∈ callOpcodes →
    ∀ (index : U64) (e : beam.ImportEntry) (modText funText : String),
      ins.args.val[importPos ins.opcode.val]? = some (.Unsigned index) → m.imports.val[index.val]? = some e →
      m.atoms.val[e.mod_atom.val]? = some modText → m.atoms.val[e.fun_atom.val]? = some funText →
      ∃ modView funView, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref modText = ok modView ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref funText = ok funView ∧
        BeamcCore.Lift.ssa.bifs.resolves_to_bif modView funView e.arity = ok true ∧
        ¬ (modText = "erlang" ∧ funText = "apply")

private theorem vec_lt {α} (k : Usize) (v : alloc.vec.Vec α) :
    (k < alloc.vec.Vec.len v) ↔ k.val < v.val.length := by
  change k.val < (alloc.vec.Vec.len v).val ↔ _
  simp [alloc.vec.Vec.len]

private theorem cast_atom (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

/-- An index within a vector survives the cast to `usize`. -/
private theorem cast_index {α} {v : alloc.vec.Vec α} {x : U64} (inside : x.val < v.val.length) :
    (UScalar.cast .Usize x).val = x.val := by
  have small : v.val.length ≤ Usize.max := v.property
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, Usize.max, Usize.numBits, bits] at * <;> omega

private theorem text_eq_self (lit : String) (t : Str) (e : beamc_core.utf8Bytes lit = t.val) :
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq lit t = ok true := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq
  rw [e]; simp

/-- `import_is_bif` answering `true`. -/
theorem import_is_bif_true {m : beam.BeamModule} {e : beam.ImportEntry} {modText funText : String}
    (h : BeamcCore.Lift.ssa.program.import_is_bif m e = ok true)
    (modAt : m.atoms.val[e.mod_atom.val]? = some modText) (funAt : m.atoms.val[e.fun_atom.val]? = some funText) :
    ∃ modView funView, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref modText = ok modView ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref funText = ok funView ∧
      BeamcCore.Lift.ssa.bifs.resolves_to_bif modView funView e.arity = ok true ∧
      ¬ (modText = "erlang" ∧ funText = "apply") := by
  have lt1 : UScalar.cast .Usize e.mod_atom < alloc.vec.Vec.len m.atoms := by
    rw [vec_lt, cast_atom]; exact (List.getElem?_eq_some_iff.mp modAt).1
  have lt2 : UScalar.cast .Usize e.fun_atom < alloc.vec.Vec.len m.atoms := by
    rw [vec_lt, cast_atom]; exact (List.getElem?_eq_some_iff.mp funAt).1
  have i1 := indexed_of_getElem? m.atoms (UScalar.cast .Usize e.mod_atom) modText (by rw [cast_atom]; exact modAt)
  have i2 := indexed_of_getElem? m.atoms (UScalar.cast .Usize e.fun_atom) funText (by rw [cast_atom]; exact funAt)
  have e1 := text_eq_self "erlang" (toStr "erlang") (by first | rfl | decide +kernel)
  have e2 := text_eq_self "apply" (toStr "apply") (by first | rfl | decide +kernel)
  unfold BeamcCore.Lift.ssa.program.import_is_bif at h
  simp only [lift, bind_ok, lt1, lt2, ↓reduceIte, i1, i2] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨modView, modIs, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨funView, funIs, h⟩ := (bind_eq_ok _ _ _).mp h
    refine ⟨modView, funView, modIs, funIs, h, fun same => ?_⟩
    rw [same.1, e1] at hb
    cases Result.ok_injective hb
  · simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨modView, modIs, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨funView, funIs, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨modView, funView, modIs, funIs, h, fun same => ?_⟩
      rw [same.2, e2] at hb1
      cases Result.ok_injective hb1
    · simp only [↓reduceIte] at h
      cases Result.ok_injective h

/-- `bif_operand_narrow` answering `true` for an operand that names an import. -/
theorem bif_operand_narrow_true {m : beam.BeamModule} {ins : beam.BeamInstr} {pos : Usize} {index : U64}
    {e : beam.ImportEntry} (h : BeamcCore.Lift.ssa.program.bif_operand_narrow m ins pos = ok true)
    (operand : ins.args.val[pos.val]? = some (.Unsigned index)) (eAt : m.imports.val[index.val]? = some e) :
    BeamcCore.Lift.ssa.program.import_is_bif m e = ok true := by
  have lt : pos < alloc.vec.Vec.len ins.args := (vec_lt _ _).mpr (List.getElem?_eq_some_iff.mp operand).1
  have cast := cast_index (v := m.imports) (List.getElem?_eq_some_iff.mp eAt).1
  have i1 := indexed_of_getElem? ins.args pos _ operand
  have i2 := indexed_of_getElem? m.imports (UScalar.cast .Usize index) e (by rw [cast]; exact eAt)
  unfold BeamcCore.Lift.ssa.program.bif_operand_narrow at h
  simp only [lift, bind_ok, lt, ↓reduceIte, i1, i2] at h
  split at h
  · exact h
  · cases Result.ok_injective h

/-- `bif_import_narrow` answering `true`: it checks the operand at `importPos`. -/
theorem bif_import_narrow_true {m : beam.BeamModule} {ins : beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.bif_import_narrow m ins = ok true) (isBif : ins.opcode.val ∈ callOpcodes) :
    ∃ pos : Usize, pos.val = importPos ins.opcode.val ∧
      BeamcCore.Lift.ssa.program.bif_operand_narrow m ins pos = ok true := by
  simp only [callOpcodes, List.mem_cons, List.not_mem_nil, or_false] at isBif
  unfold BeamcCore.Lift.ssa.program.bif_import_narrow at h
  rcases isBif with op | op | op | op | op | op | op
  · have same : ins.opcode = 9#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨0#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 10#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨1#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 11#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨1#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 124#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨2#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 125#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨2#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 152#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨2#usize, by rw [op]; rfl, h⟩
  · have same : ins.opcode = 185#u16 := UScalar.eq_of_val_eq op
    simp [same, beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2,
      beam.opcodes.OP_BIF3, beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3] at h
    exact ⟨1#usize, by rw [op]; rfl, h⟩

/-- `module_bif_imports_narrow` answering `true`. -/
theorem module_bif_imports_narrow_true {m : beam.BeamModule}
    (h : BeamcCore.Lift.ssa.program.module_bif_imports_narrow m = ok true) :
    ∀ ins ∈ m.code.val, BeamcCore.Lift.ssa.program.bif_import_narrow m ins = ok true := by
  unfold BeamcCore.Lift.ssa.program.module_bif_imports_narrow
    BeamcCore.Lift.ssa.program.module_bif_imports_narrow_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => m.code.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j, j < z.2.val → ∀ hj : j < m.code.val.length,
      BeamcCore.Lift.ssa.program.bif_import_narrow m (m.code.val[j]'hj) = ok true)
    (fun r => r = true → ∀ ins ∈ m.code.val, BeamcCore.Lift.ssa.program.bif_import_narrow m ins = ok true) ?_
    (true, 0#usize) true (fun _ j lt => absurd lt (by simp)) h rfl
  rintro ⟨okc, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.module_bif_imports_narrow_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro ins hins
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hins
      exact hinv hyt j (by omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok j hz hl => ?_, by dsimp only; omega⟩
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hbiv⟩ := vec_index_ok hbi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv hok.1 j hz hl
      · rw [← hbiv, ← hok.2]
        exact hb
    · cases Result.ok_injective hx

theorem first_foreign_bif_module_ok {prog : BeamcCore.Lift.beam.BeamProgram} {w : Usize}
    (h : BeamcCore.Lift.ssa.program.first_foreign_bif_module prog = ok w)
    (ge : prog.modules.val.length ≤ w.val) :
    ∀ m ∈ prog.modules.val, BeamcCore.Lift.ssa.program.module_bif_imports_narrow m = ok true := by
  unfold BeamcCore.Lift.ssa.program.first_foreign_bif_module
    BeamcCore.Lift.ssa.program.first_foreign_bif_module_loop at h
  dsimp only at h
  have key := loop_ind _ (fun (z : Usize × Usize) => prog.modules.val.length - z.2.val)
    (fun z => z.1.val ≤ prog.modules.val.length ∧ (z.1.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), i < z.2.val →
        BeamcCore.Lift.ssa.program.module_bif_imports_narrow (prog.modules.val[i]'hi) = ok true))
    (fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length),
        BeamcCore.Lift.ssa.program.module_bif_imports_narrow (prog.modules.val[i]'hi) = ok true)) ?_
    (alloc.vec.Vec.len prog.modules, 0#usize) w
    ⟨by simp [alloc.vec.Vec.len], fun _ i _ lt => absurd lt (by simp)⟩ h
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨le, all⟩ := key
    exact all (by omega) i hi
  rintro ⟨bad, i⟩ ⟨le, held⟩
  dsimp only at le held ⊢
  simp only [BeamcCore.Lift.ssa.program.first_foreign_bif_module_loop.body]
  constructor
  · intro y hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i ge'
        rw [vec_lt] at ge'
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        exact ⟨le, fun yEq i' hi' => held yEq i' hi' (by omega)⟩
    · rename_i notSame
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      refine ⟨le, fun yEq => absurd ?_ notSame⟩
      apply UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.len, yEq]
  · intro x' hx
    split at hx
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by
        rw [same]; simp [alloc.vec.Vec.len]
      split at hx
      · rename_i lt
        rw [vec_lt] at lt
        obtain ⟨bm, hbm, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, hbmv⟩ := vec_index_ok hbm
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨bad1, hbad1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have iv := add1_ok _ _ hi3
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨?_, by dsimp only; omega⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          exact ⟨by dsimp only; omega, fun e => absurd e (by dsimp only; omega)⟩
        · simp only [↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          refine ⟨le, fun e i' hi' lt2 => ?_⟩
          rcases Nat.lt_or_ge i' i.val with l | g
          · exact held e i' hi' l
          · dsimp only at lt2
            have e2 : i' = i.val := by omega
            subst e2
            rw [← hbmv]
            exact hb
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-- **`BIF-IMPORT`** from a certified `check_narrow`. -/
theorem bifImports_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : BifImports prog := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, q, hq, ge⟩ := Narrow.check_narrow_ok' h
  intro m hm ins hins isBif index e modText funText operand eAt modAt funAt
  obtain ⟨pos, posIs, checked⟩ := bif_import_narrow_true
    (module_bif_imports_narrow_true (first_foreign_bif_module_ok hq ge m hm) ins hins) isBif
  exact import_is_bif_true (bif_operand_narrow_true checked (by rw [posIs]; exact operand) eAt) modAt funAt

end BeamcProofs.Top.NarrowBifImports
