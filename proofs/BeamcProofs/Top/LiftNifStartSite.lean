import BeamcProofs.Top.LiftNifStart
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Sim.BeamToSsa.LiftFiFields
import Batteries.Tactic.OpenPrivate

/-! # The placed `nif_start` site facts (NIFSTART-ADMIT, `NifStartSiteF0`)

What `placed_nifStart` takes about a placed `nif_start` (179) beyond the placement: the query's four
values and two rows fit `u32` (`lift_nif_start_grows` against the linked lift's `ids_fit_u32`), and
the stub the reference lowering reads (`Frontend.lowerNifStart`) is the lifter's. -/

namespace BeamcProofs.Top.LiftNifStartSite

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Top.LiftNifStart
open private lowerSingle arguments lowerNifStart from BeamcProofs.Frontend.DecodeInstructions

/-! ## The dispatch's growth, without a width bound -/

theorem new_val_loose {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) :
    after = { state with val_types := after.val_types } ∧ after.val_types.val = state.val_types.val ++ [ty] := by
  have fields := LiftRegisters.value_allocation_shape run
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨fields, BeamcProofs.Ssa.push_ok _ _ _ pushed⟩

theorem emit_loose {state after : FnLift} {instruction : ssa.SsaInstr}
    (run : FnLift.emit state instruction = ok after) :
    after = { state with blocks := after.blocks } ∧ after.blocks.val.length = state.blocks.val.length := by
  obtain ⟨eq, blocks⟩ := LiftLiteral.emit_fields run
  refine ⟨eq, ?_⟩
  cases active : state.cur with
  | none =>
    rw [active] at blocks
    rw [blocks]
  | some c =>
    rw [active] at blocks
    obtain ⟨_, _, _, updated, _⟩ := blocks
    rw [updated, List.length_set]

theorem emit_constant_loose {state after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    (run : FnLift.emit_constant state constant = ok (id, after)) :
    after = { state with val_types := after.val_types, blocks := after.blocks } ∧
      after.val_types.val.length = state.val_types.val.length + 1 ∧
      after.blocks.val.length = state.blocks.val.length := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨allocatedEq, types⟩ := new_val_loose fresh
  obtain ⟨emittedEq, len⟩ := emit_loose emitRun
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [emittedEq, allocatedEq]
  · have v : emitted.val_types = allocated.val_types := by rw [emittedEq]
    rw [v, types, List.length_append, List.length_singleton]
  · rw [len, sameBlocks]

theorem new_block_loose {before fresh : FnLift} {t : U32} (run : FnLift.new_block before = ok (t, fresh)) :
    fresh = { before with blocks := fresh.blocks } ∧ t.val ≤ before.blocks.val.length ∧
      fresh.blocks.val.length = before.blocks.val.length + 1 := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨rfl, ?_, ?_⟩
  · rw [UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  · show blocks.val.length = _
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, List.length_append, List.length_singleton]

theorem terminate_loose {state out : FnLift} {term : ssa.SsaTerm} {current : U32}
    (run : FnLift.terminate state term = ok out) (active : state.cur = some current)
    (inside : current.val < state.blocks.val.length) :
    out = { state with blocks := out.blocks, cur := none } ∧ out.blocks.val.length = state.blocks.val.length := by
  obtain ⟨row, rowAt⟩ : ∃ row, state.blocks.val[current.val]? = some row :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨e, b⟩ := terminate_set run active rowAt
  exact ⟨e, by rw [b, List.length_set]⟩

/-- **`lift_nif_start` grows four values and two rows**, whatever the widths (the query lemma
`lift_nif_start_query` needs them to name the ids). -/
theorem lift_nif_start_grows {state after : FnLift} {input : LiftInput} {idx : Usize} {current : U32}
    (run : FnLift.lift_nif_start state input idx = ok (.Ok (), after))
    (narrow : state.fi.arity.val < 256) (noHandler : state.hstack.val = [])
    (active : state.cur = some current) (inside : current.val < state.blocks.val.length) :
    after.val_types.val.length = state.val_types.val.length + 4 ∧
      after.blocks.val.length = state.blocks.val.length + 2 := by
  unfold FnLift.lift_nif_start at run
  obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift] at iRun
  obtain rfl := (Result.ok_injective iRun).symm
  rw [if_neg (by
    unfold abi.CTX_X_MAX_ARGS
    intro big
    have := big
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.cast_val_eq] at this
    scalar_tac)] at run
  obtain ⟨empty, emptyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have emptyTrue : empty = true := by
    unfold alloc.vec.Vec.is_empty at emptyRun
    have := Result.ok_injective emptyRun
    rw [← this]; simp [noHandler]
  subst emptyTrue
  simp only [↓reduceIte] at run
  obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ids =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  obtain rfl := Result.ok_injective cfRun
  dsimp only at run
  obtain ⟨⟨mv, s1⟩, mRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_atom_g at mRun
  obtain ⟨e1, v1, b1⟩ := emit_constant_loose mRun
  obtain ⟨⟨fv, s2⟩, fRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_atom_g at fRun
  obtain ⟨e2, v2, b2⟩ := emit_constant_loose fRun
  obtain ⟨arity, arityRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift] at arityRun
  obtain rfl := (Result.ok_injective arityRun).symm
  have arityVal : (UScalar.hcast .I64 state.fi.arity).val = state.fi.arity.val := by
    rw [UScalar.hcast_val_eq]
    apply Int.bmod_eq_of_le
    all_goals first | (simp [IScalarTy.numBits]; done) | (simp [IScalarTy.numBits]; omega)
  obtain ⟨⟨av, s3⟩, aRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_small at aRun
  rw [small_fits_arity (by rw [arityVal]; omega), bind_ok, if_pos rfl] at aRun
  obtain ⟨e3, v3, b3⟩ := emit_constant_loose aRun
  obtain ⟨⟨loaded, s4⟩, vRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e4, t4⟩ := new_val_loose vRun
  obtain ⟨y, yRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨y1, y1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e5, b5⟩ := emit_loose emitRun
  obtain ⟨⟨nif, s6⟩, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e6, nifLe, b6⟩ := new_block_loose nRun
  obtain ⟨⟨cont, s7⟩, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e7, _, b7⟩ := new_block_loose cRun
  obtain ⟨s8, t1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  -- the cursor and the widths along the run
  have c1 : s1.cur = some current := by rw [e1]; exact active
  have c2 : s2.cur = some current := by rw [e2]; exact c1
  have c3 : s3.cur = some current := by rw [e3]; exact c2
  have c4 : s4.cur = some current := by rw [e4]; exact c3
  have c5 : s5.cur = some current := by rw [e5]; exact c4
  have c6 : s6.cur = some current := by rw [e6]; exact c5
  have c7 : s7.cur = some current := by rw [e7]; exact c6
  have b4 : s4.blocks = s3.blocks := by rw [e4]
  have v4 : s4.val_types.val.length = s3.val_types.val.length + 1 := by
    rw [t4, List.length_append, List.length_singleton]
  have v5 : s5.val_types = s4.val_types := by rw [e5]
  have v6 : s6.val_types = s5.val_types := by rw [e6]
  have v7 : s7.val_types = s6.val_types := by rw [e7]
  have inside7 : current.val < s7.blocks.val.length := by
    rw [b7, b6, b5, b4, b3, b2, b1]; omega
  obtain ⟨e8, b8⟩ := terminate_loose t1Run c7 inside7
  obtain ⟨s9, t2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have nifInside : nif.val < ({ s8 with cur := some nif } : FnLift).blocks.val.length := by
    show nif.val < s8.blocks.val.length
    rw [b8, b7, b6]; omega
  obtain ⟨e9, b9⟩ := terminate_loose t2Run rfl nifInside
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have v8 : s8.val_types = s7.val_types := by rw [e8]
  have v9 : s9.val_types = s8.val_types := by rw [e9]
  have b9' : s9.blocks.val.length = s8.blocks.val.length := b9
  refine ⟨?_, ?_⟩
  · show s9.val_types.val.length = _
    rw [v9, v8, v7, v6, v5]
    omega
  · show s9.blocks.val.length = _
    rw [b9', b8, b7, b6, b5, b4, b3, b2, b1]

/-! ## The list facts of the reference lowering -/

/-- The last element before `b` that satisfies `p` is what `find?` reads off the reversed prefix. -/
theorem find_reverse_take {α : Type} (l : List α) (p : α → Bool) {i k : Nat} (hi : i < l.length)
    (hk : i + 1 + k ≤ l.length) (hp : p l[i] = true)
    (clear : ∀ j (hj : j < l.length), i < j → j < i + 1 + k → p l[j] = false) :
    (l.take (i + 1 + k)).reverse.find? p = some l[i] := by
  rw [List.take_add, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.reverse_append, List.reverse_append, List.find?_append, List.find?_append]
  have hnone : ((l.drop (i + 1)).take k).reverse.find? p = none := by
    rw [List.find?_eq_none]
    intro x hx
    rw [List.mem_reverse, List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [List.length_take, List.length_drop] at hj
    simp only [List.getElem_take, List.getElem_drop]
    have := clear (i + 1 + j) (by omega) (by omega) (by omega)
    simp [this]
  rw [hnone]
  simp [hp]

/-- Instruction offsets strictly increase: every instruction is at least one source row. -/
theorem offsets_strict (m : beam.BeamModule) {j k : Nat} (hk : k < (Frontend.instructionOffsets m).size)
    (jk : j < k) :
    (Frontend.instructionOffsets m)[j]'(by omega) < (Frontend.instructionOffsets m)[k] := by
  unfold Frontend.instructionOffsets at hk ⊢
  simp only [List.getElem_toArray]
  simp only [List.size_toArray] at hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.getElem_succ_scanl]
    have wide : 1 ≤ Frontend.instructionWidth m (m.code.val[k]'(by simp at hk; omega)) := by
      unfold Frontend.instructionWidth
      split <;> omega
    by_cases same : j = k
    · subst same; omega
    · have := ih (by omega) (by omega)
      omega

/-- The offset table finds an instruction's own index at its offset. -/
theorem offsets_findIdx (m : beam.BeamModule) {k pc : Nat} (at_ : (Frontend.instructionOffsets m)[k]? = some pc) :
    (Frontend.instructionOffsets m).findIdx? (· = pc) = some k := by
  obtain ⟨hk, hpc⟩ := Array.getElem?_eq_some_iff.mp at_
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp [hpc], fun j hj same => ?_⟩
  have lt := offsets_strict m hk hj
  simp only [decide_eq_true_eq] at same
  omega

/-! ## The placement's function header -/

/-- Emission keeps the function header: a placement's `fi` is the prepared one (`LiftFiFields`, along
the rest of the block, the block's finish, the rest of the schedule, and `lift_all`). -/
theorem placement_fi {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : LiftMixed.FramePlacement core s t) : site.state.fi = site.lifted.ready.fi := by
  obtain ⟨_, _, blockOut, _, finish, _, _, _, suffix, _, _, remaining, last⟩ := site.emission
  have f2 := LiftFiFields.emission_bounds remaining
  have f3 : LiftFiFields.effectTable blockOut = LiftFiFields.effectTable finish.1 :=
    LiftFiFields.Worker.lift_block_loop2.body site.lifted.input.atoms site.lifted.input.extra
      site.lifted.input.m site.lifted.input.mc site.lifted.input.lits _ finish.1 finish.2 (.done (.Ok (), blockOut))
      last
  have f4 := LiftFiFields.function_bounds suffix
  have f5 : LiftFiFields.effectTable site.lifted.emitted = LiftFiFields.effectTable site.lifted.ready :=
    LiftFiFields.Worker.lift_all site.lifted.ready site.lifted.input _ site.lifted.liftAll
  have chain := f5.symm.trans (f4.trans (f3.trans f2))
  simp only [LiftFiFields.effectTable] at chain
  exact chain.symm

/-! ## The reference lowering of `nif_start` -/

/-- **`nif_start` lowers to the stub of the nearest `func_info` before it**: the instruction's index
at `pc`, the last `func_info` before it with operands `[atom, atom F, unsigned A]`, `F`'s atom id,
the module's own atom, and `A ≤ 255` arguments. -/
theorem lowered_nif_start_at {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {m f : Nat}
    {args : List FullBeam.Src} (op : ins.opcode.val = 179) (noArgs : ins.args.val = [])
    (h : Frontend.lowerInstruction ctx pc ins = some [.nifStart m f args]) :
    ∃ (index : Nat) (info : beam.BeamInstr) (a0 funArg : U32) (arity : U64),
      ctx.offsets.findIdx? (· = pc) = some index ∧
      (ctx.module.code.val.take index).reverse.find? (·.opcode.val = 2) = some info ∧
      info.args.val = [.Atom a0, .Atom funArg, .Unsigned arity] ∧
      Frontend.atomId ctx.link ctx.module funArg.val = some f ∧ m = ctx.modAtom ∧
      arity.val ≤ 255 ∧ args.length = arity.val ∧ args = (List.range arity.val).map FullBeam.Src.reg := by
  have e : Frontend.lowerInstruction ctx pc ins = (lowerNifStart ctx pc).map (· :: []) := by
    simp only [Frontend.lowerInstruction, op, noArgs, lowerSingle]
  rw [e, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, hi'⟩ := h
  have iEq : i = .nifStart m f args := by simpa using hi'
  subst iEq
  unfold lowerNifStart at hi
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff] at hi
  obtain ⟨index, hindex, info, hinfo, hi⟩ := hi
  split at hi
  · rename_i a0 funArg arity hargs
    try simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨funAtom, hfun, a, harg, hnif⟩ := hi
    simp only [Option.some.injEq, FullBeam.Instr.nifStart.injEq] at hnif
    obtain ⟨rfl, rfl, rfl⟩ := hnif
    unfold arguments at harg
    split at harg
    · rename_i small
      obtain rfl := Option.some.inj harg
      exact ⟨index, info, a0, funArg, arity, hindex, hinfo, hargs, hfun, rfl, small, by simp, rfl⟩
    · cases harg
  · cases hi

end BeamcProofs.Top.LiftNifStartSite
