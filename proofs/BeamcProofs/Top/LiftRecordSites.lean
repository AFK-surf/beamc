import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFloatSites
import BeamcProofs.Top.LiftExCaught

/-! # Tuple record updates, lift side (M1 native-records, `update_record` 181)

`update_record Hint Size Src Dst {list, [Pos1, Val1, …]}` lifts (`FnLift.lift_update_record`) to the
reads of `Src` and of each `Val` (`read_record_fields`, the positions checked against `Size`), one
`UpdateRecord` primitive on the active handler's edge (`exc_edge`), and the write of `Dst`. A `Size`
that does not fit `u32` is a compile error.

* `record_loop_mono`, `record_loop_prefix`: the field loop, as `LiftReadPrefix.read_list_loop_*`
  for the values at the odd positions, and its keys are the decoded positions minus one.
-/

namespace BeamcProofs.Top.LiftRecordSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftFloatSites (reprocess not_malformed_of_step set_instr_edge_prim_none
  set_instr_edge_prim_some reference_no_handler)
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ### The keys -/

/-- A checked position `1 ≤ v ≤ size` is the key `v - 1`. -/
theorem record_field_key_unsigned {st : FnLift} {input : LiftInput} {index : Usize} {size : U32} {v : U64}
    (pos : 0 < v.val) (le : v.val ≤ size.val) :
    ∃ i : U32, FnLift.record_field_key st input (.Unsigned v) (some size) index = ok (.Ok i) ∧
      i.val = v.val - 1 := by
  have small : v.val < 2 ^ 32 := by have := size.bv.isLt; simp at this; omega
  obtain ⟨p, castRun, pVal⟩ : ∃ p : U32, lift (UScalar.cast .U32 v) = ok p ∧ p.val = v.val := by
    refine ⟨UScalar.cast .U32 v, rfl, ?_⟩
    simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by simpa using small)
  have pNe : p ≠ 0#u32 := by intro h; rw [h] at pVal; simp at pVal; omega
  have pLe : ¬ p > size := by intro h; have : size.val < p.val := h; omega
  obtain ⟨i, subRun, iVal⟩ : ∃ i : U32, p - 1#u32 = ok i ∧ i.val = p.val - 1 := by
    obtain ⟨i, hi, iv⟩ := BeamcProofs.usub_ok p 1#u32 (by simp; omega)
    exact ⟨i, hi, by simpa using iv⟩
  refine ⟨i, ?_, by rw [iVal, pVal]⟩
  simp only [FnLift.record_field_key, FnLift.uarg, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    castRun, if_neg pNe, if_neg pLe, subRun]

/-! ### The field loop -/

/-- The field loop is monotone in every outcome. -/
theorem record_loop_mono {current : U32} (st : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg)
    (size : Option U32) (index : Usize) (acc : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize)
    {result : Aeneas.Std.core.result.Result (alloc.vec.Vec U32) beamc_core.CompileError} {final : FnLift}
    {vs : alloc.vec.Vec ssa.ValId}
    (active : st.cur = some current)
    (run : FnLift.read_record_fields_loop st s a bm mc s1 l size acc index keys k = ok (result, final, vs)) :
    Mono current st final := by
  unfold FnLift.read_record_fields_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Mono current st x.1) (fun y => Mono current st y.2.1)
    ?_ ?_ _ _ (Mono.refl _ _) run
  · rintro ⟨self, v, ks, i⟩ ⟨self', v', ks', i'⟩ held step
    simp only [FnLift.read_record_fields_loop.body] at step
    obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨key, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r1, after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        have readMono := read_mono read (held.fields.2.2.1.trans active)
        obtain ⟨cf1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases cf1 with
        | Continue val1 =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          have same := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at same
          obtain ⟨rfl, _, _⟩ := same
          exact held.trans readMono
        | Break residual =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨self, v, ks, i⟩ ⟨r, final', vs'⟩ held step
    simp only [FnLift.read_record_fields_loop.body] at step
    obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨key, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r0, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r1, after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        have readMono := read_mono read (held.fields.2.2.1.trans active)
        obtain ⟨cf1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases cf1 with
        | Continue val1 =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        | Break residual =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          have same := Result.ok_injective step
          simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
          obtain ⟨_, rfl, _⟩ := same
          exact held.trans readMono
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
        obtain ⟨_, rfl, _⟩ := same
        exact held
    · have same := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
      obtain ⟨_, rfl, _⟩ := same
      exact held


private theorem operands_kept' {entry : List ssa.ValId} {ids : List ssa.ValId} {bound : Nat}
    {before after : RegFile}
    (small : ∀ id ∈ ids, id.val < bound)
    (kept : ∀ id : ssa.ValId, id.val < bound →
      after (CoreToFullSsa.slot entry id) = before (CoreToFullSsa.slot entry id)) :
    (ids.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read after) =
      (ids.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read before) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have here : (CoreToFullSsa.operand entry id).read after = (CoreToFullSsa.operand entry id).read before := by
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
      exact kept id (small id (List.mem_cons_self ..))
    simp only [List.map_cons, List.mapM_cons, here,
      ih (fun id member => small id (List.mem_cons_of_mem _ member))]

/-- **The field loop at a placement**: from position `k = 2 j`, it reads the remaining values (the
odd positions) through silent target prefixes, and its keys are the decoded positions minus one. -/
theorem record_loop_prefix {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (entries : Slice beam.BeamArg) (size : Option U32) {xs : List FullVal} {idxs : List Nat} (pre : List FullVal)
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), entries.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x)
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), entries.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st site.lifted.input key size site.bytecode = ok (.Ok kv) ∧
        idxs[j]? = some kv.val)
    (evenLen : entries.val.length = 2 * xs.length) (idxsLen : idxs.length = xs.length)
    (inRange : ∀ a ∈ entries.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {vs : alloc.vec.Vec ssa.ValId} {keysOut : alloc.vec.Vec U32} {final : FnLift} {rowF : ssa.SsaBlock}
    (rowAtF : final.blocks.val[site.current.val]? = some rowF)
    (laterF : rowF.instrs.val <+: site.original.instrs.val)
    (typesPrefixF : final.val_types.val <+: site.fn.val_types.val)
    (litsKeptF : final.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∀ (m : Nat) (st : FnLift) (row : ssa.SsaBlock) (u : State World) (acc : alloc.vec.Vec ssa.ValId)
      (keys : alloc.vec.Vec U32) (k : Usize) (j : Nat),
      entries.val.length - k.val = m → k.val = 2 * j → j ≤ xs.length →
      ReadDone site st row u →
      (acc.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
        some (pre ++ xs.take j) →
      (∀ id ∈ acc.val, id.val < st.val_types.val.length) →
      keys.val.map (·.val) = idxs.take j →
      FnLift.read_record_fields_loop st site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
        site.lifted.input.mc site.lifted.input.lits entries size acc site.bytecode keys k =
          ok (.Ok keysOut, final, vs) →
      ∃ ready events, LiftBranchTrace.Prefix runtime program u ready events ∧ ReadDone site final rowF ready ∧
        (vs.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) =
          some (pre ++ xs) ∧
        keysOut.val.map (·.val) = idxs ∧
        ∀ id : ssa.ValId, id.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) := by
  have litsFit := site.lifted.fits.2
  have typesKeptF := types_kept_of_prefix typesPrefixF
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st row u acc keys k j remaining kEven jLe done accRead accNamed keysRead run
  have active : st.cur = some site.current := done.frame.1.trans site.active
  have toFinal := record_loop_mono st _ _ _ _ _ entries size site.bytecode acc keys k active run
  unfold FnLift.read_record_fields_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.read_record_fields_loop.body] at bodyRun
  obtain ⟨i1, i1Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
  have i1Val : i1.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [i1Run] at this
    simpa using this.2.1
  split at bodyRun
  · rename_i inside
    have inside' : k.val + 1 < entries.val.length := by
      have : i1.val < (Slice.len entries).val := inside
      simpa [i1Val] using this
    have jLt : j < xs.length := by omega
    obtain ⟨key, keyAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have keyAt' : entries.val[2 * j]? = some key := by
      obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
      rw [← kEven, List.getElem?_eq_getElem bound, ← equal]
    obtain ⟨kv, keyRun, idxAt⟩ := keyOf j key keyAt' st
    obtain ⟨r, rRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have rEq : r = .Ok kv := by
      have : FnLift.record_field_key st site.lifted.input key size site.bytecode = ok r := rRun
      rw [keyRun] at this
      exact (Result.ok_injective this).symm
    subst rEq
    obtain ⟨cf0, cf0Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
    obtain rfl := (Result.ok_injective cf0Run).symm
    dsimp only at bodyRun
    obtain ⟨keys1, keysPushed, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨arg, argAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have argAt' : entries.val[2 * j + 1]? = some arg := by
      obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argAt
      rw [show 2 * j + 1 = i1.val by omega, List.getElem?_eq_getElem bound, ← equal]
    obtain ⟨⟨r1, st1⟩, read, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨cf, branched, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    cases cf with
    | Break residual =>
      obtain ⟨r2, r2Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      simp only at run
      obtain ⟨failed, _⟩ := Prod.mk.inj (Result.ok_injective run)
      subst failed
      cases residual with
      | Ok never => cases never
      | Err e =>
        simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r2Run
        obtain ⟨_, _, r2Run⟩ := (bind_eq_ok _ _ _).mp r2Run
        cases Result.ok_injective r2Run
    | Continue val =>
      obtain ⟨acc1, pushed, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      have rest : FnLift.read_record_fields_loop st1 site.lifted.input.atoms site.lifted.input.extra
          site.lifted.input.m site.lifted.input.mc site.lifted.input.lits entries size acc1 site.bytecode
          keys1 k1 = ok (.Ok keysOut, final, vs) := by
        unfold FnLift.read_record_fields_loop
        exact run
      have readOk : r1 = .Ok val := by
        cases r1 with
        | Ok w =>
          simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at branched
          rw [branched]
        | Err e =>
          simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at branched
      subst readOk
      have readFull : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok val, st1) := read
      have first := read_mono readFull active
      have rest' := record_loop_mono st1 _ _ _ _ _ entries size site.bytecode acc1 keys1 k1
        (first.fields.2.2.1.trans active) rest
      obtain ⟨row1, row1At, _⟩ := first.row row done.rowAt
      obtain ⟨rowF', rowFAt, row1Grows⟩ := rest'.row row1 row1At
      obtain rfl := Option.some.inj (rowFAt.symm.trans rowAtF)
      obtain ⟨src, x, decoded, value, xAt⟩ := sources _ _ argAt'
      have argRange : ArgInRange st arg := by
        have base := inRange arg (List.mem_of_getElem? argAt')
        have lay : st.lay = site.state.lay := done.frame.2.2.1
        cases arg <;> simp only [ArgInRange, lay] at base ⊢ <;> exact base
      have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), st1.val_types.val[id.val]? = some ty →
          site.fn.val_types.val[id.val]? = some ty := by
        intro id ty found
        obtain ⟨more, whole⟩ := rest'.types
        exact typesKeptF id ty (by rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
      let events1 : Trace := []
      obtain ⟨u1, run1, done1, read1, grows1⟩ := read_step site projected unique fits done readFull
        decoded value argRange linked (rest'.lits.trans litsKeptF) row1At (row1Grows.trans laterF) typesKept1
        litsFit (by have := (first.types.trans rest'.types).length_le
                    have := site.lifted.values_fit typesPrefixF
                    omega)
      have k1Val : k1.val = k.val + 2 := by
        have := UScalar.add_equiv k 2#usize
        rw [bumped] at this
        simpa using this.2.1
      have acc1Val : acc1.val = acc.val ++ [val] := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have keys1Val : keys1.val = keys.val ++ [kv] := BeamcProofs.Ssa.push_ok _ _ _ keysPushed
      obtain ⟨ready, events, runRest, doneF, readF, keysF, keptF⟩ := ih (m - 2) (by omega) st1 row1 u1 acc1 keys1 k1 (j + 1)
        (by omega) (by omega) (by omega) done1
        (by
          rw [acc1Val, List.map_append, List.mapM_append,
            operands_kept' accNamed grows1.kept, accRead]
          simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, read1]
          rw [List.take_add_one, xAt]
          simp)
        (by
          intro id member
          rw [acc1Val] at member
          rcases List.mem_append.mp member with old | new
          · exact Nat.lt_of_lt_of_le (accNamed id old) grows1.types.length_le
          · simp only [List.mem_singleton] at new
            subst new
            exact grows1.named)
        (by rw [keys1Val, List.map_append, keysRead, List.take_add_one, idxAt]; simp)
        rest
      exact ⟨ready, events1 ++ events, run1.append runRest, doneF, readF, keysF, fun id small =>
        (keptF id (Nat.lt_of_lt_of_le small grows1.types.length_le)).trans (grows1.kept id small)⟩
  · rename_i over
    have over' : entries.val.length ≤ k.val + 1 := by
      have : ¬ i1.val < (Slice.len entries).val := over
      simp [i1Val] at this; omega
    have jEq : j = xs.length := by omega
    subst jEq
    have same := Result.ok_injective bodyRun
    rw [← same] at run
    simp only at run
    obtain ⟨vsEq, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := Aeneas.Std.core.result.Result.Ok.inj vsEq
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAtF)
    refine ⟨u, [], LiftBranchTrace.Prefix.refl runtime program u, done, ?_, ?_, fun _ _ => rfl⟩
    · rw [accRead, List.take_of_length_le (le_refl _)]
    · rw [keysRead, List.take_of_length_le (by omega)]


/-! ### The primitive -/

/-- `updateRecord` neither reads nor changes the process. -/
theorem update_record_reprocess (runtime : Runtime World) (size : Nat) (indices : List Nat)
    (args : List FullVal) (caller caller' : Nat) (p q : Process World) :
    (Prim.updateRecord size indices).eval runtime caller q args =
      reprocess q ((Prim.updateRecord size indices).eval runtime caller' p args) := by
  rcases args with _ | ⟨x, rest⟩
  · simp [Prim.eval, evalIndependent, reprocess]
  · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
    all_goals (split <;> (try split) <;> (try split) <;> simp_all [reprocess])

/-- `updateRecord` answers one value and no events, or raises with no events. -/
theorem update_record_shape (runtime : Runtime World) (size : Nat) (indices : List Nat)
    (args : List FullVal) (caller : Nat) (p : Process World) :
    (∀ results proc trace, (Prim.updateRecord size indices).eval runtime caller p args = .values results proc trace →
      ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, (Prim.updateRecord size indices).eval runtime caller p args = .failed exc proc trace →
      trace = []) := by
  rcases args with _ | ⟨x, rest⟩
  · simp [Prim.eval, evalIndependent]
  · cases x <;> simp [Prim.eval, evalIndependent]
    all_goals (split <;> (try split) <;> simp_all <;> (intro results proc trace h1 _ _; exact ⟨_, h1.symm⟩))

/-! ### The lowering -/

/-- With an edge to a handler landing, the `UpdateRecord` row lowers to the caught primitive (only in
an extended program: a reference program has no handler rows). -/
theorem lower_update_record_caught {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dsts argsV : alloc.vec.Vec ssa.ValId}
    {size : U32} {keys : alloc.vec.Vec U32} {inplace : Bool} {edge : ssa.BlockId}
    {handler : LiftSsaExt.ExceptionTarget} {rowBody : LiftSsaExt.Block}
    (noRef : ∀ old, program = .reference old → False)
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim dsts (.UpdateRecord size keys inplace) argsV (some edge)) (CoreToFullSsa.programLink core funIndex) =
        some rowBody)
    (caught : LiftSsaExt.exceptionTarget f base edge = some handler) :
    rowBody = .caughtPrimitive (.reference (.updateRecord size.val (keys.val.map (·.val))))
      (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference old => exact (noRef old rfl).elim
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
    | none =>
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, hc] at lowered
    | some a =>
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, hc,
        LiftSsaExt.rawFailure] at lowered
      subst lowered
      simp [primitiveBlock, caught]

/-! ### The site -/

/-- **`update_record` (181) at a frame placement.** The source reads the record and the new values
and runs `updateRecord size indices`; the target runs the read prefix and the linked `UpdateRecord`
row on the active handler's edge, then writes the destination. The update returns
(`fallibleValues`), or raises: to the saved frame with no handler (`RaiseTarget.saved`), or into the
handler landing (`RaiseTarget.current`, the kind from `exc_edge_row_landing_of_edge`). -/
theorem update_record_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 181#u16)
    {hint recordArg : beam.BeamArg} {sizeV : U64} {dst : LiftFrame.Register} {updates : alloc.vec.Vec beam.BeamArg}
    (argH : Slice.index_usize ins.args.deref 0#usize = ok hint)
    (argSz : Slice.index_usize ins.args.deref 1#usize = ok (.Unsigned sizeV))
    (argR : Slice.index_usize ins.args.deref 2#usize = ok recordArg)
    (argD : Slice.index_usize ins.args.deref 3#usize = ok dst.operand)
    (argL : Slice.index_usize ins.args.deref 4#usize = ok (.List updates))
    {xs : List FullVal} {idxs : List Nat}
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), updates.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x)
    (keysAt : ∀ (j : Nat) (key : beam.BeamArg), updates.val[2 * j]? = some key →
      ∃ v : U64, key = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ sizeV.val ∧ idxs[j]? = some (v.val - 1))
    (evenLen : updates.val.length = 2 * xs.length) (idxsLen : idxs.length = xs.length)
    (inRange : ∀ a ∈ updates.val, ArgInRange site.state a)
    (recordRange : ArgInRange site.state recordArg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {rsrc : FullBeam.Src} {x0 : FullVal} (recordSrc : site.context.src recordArg = some rsrc)
    (recordValue : rsrc.read s.frame.regs = some x0)
    {srcs : List FullBeam.Src} (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.updateRecord sizeV.val idxs)
      (rsrc :: srcs) [dst.beamSlot] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (argsRead : EdgeArgsRead) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .updateRecord) found opcode dispatch
  change FnLift.lift_map_or_record _ _ _ 181#u16 _ = _ at mapped
  rw [LiftLiteral.dispatch_update_record] at mapped
  obtain ⟨⟨⟩, after', lifted, fin⟩ := LiftLiteral.lift_continue_success mapped
  obtain ⟨_, hfa⟩ := Prod.mk.inj (Result.ok_injective fin)
  subst after'
  -- the lifter's steps
  unfold FnLift.lift_update_record at lifted
  rw [argH, bind_ok] at lifted
  obtain ⟨inplace, _, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  rw [argSz, bind_ok] at lifted
  simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at lifted
  split at lifted
  · obtain ⟨_, _, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
    cases (Prod.mk.inj (Result.ok_injective lifted)).1
  rename_i small
  have sizeSmall : sizeV.val < 2 ^ 32 := by
    have h1 : ¬ (sizeV.val > (UScalar.cast .U64 Aeneas.Std.core.num.U32.MAX).val) := small
    have h5 := UScalar.hBounds Aeneas.Std.core.num.U32.MAX
    rw [UScalarTy.U32_numBits_eq] at h5
    have hc : (UScalar.cast .U64 Aeneas.Std.core.num.U32.MAX).val = Aeneas.Std.core.num.U32.MAX.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  rw [argL, bind_ok] at lifted
  simp only [BeamcCore.Lift.ssa.lift.list_of, bind_ok] at lifted
  obtain ⟨mu, _, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  rw [argR, bind_ok] at lifted
  obtain ⟨⟨r0, st1⟩, readRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨cf0, cf0Run, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  cases r0 with
  | Err e =>
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
    obtain rfl := (Result.ok_injective cf0Run).symm
    simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at lifted
  | Ok v =>
  simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
  obtain rfl := (Result.ok_injective cf0Run).symm
  simp only at lifted
  obtain ⟨xArr, xRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨⟨r1, st2, ret1⟩, fieldsRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨cf1, cf1Run, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  cases r1 with
  | Err e =>
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
    obtain rfl := (Result.ok_injective cf1Run).symm
    simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at lifted
  | Ok keys =>
  simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
  obtain rfl := (Result.ok_injective cf1Run).symm
  simp only at lifted
  obtain ⟨⟨r2, edged⟩, excRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨cf2, cf2Run, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  cases r2 with
  | Err e =>
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
    obtain rfl := (Result.ok_injective cf2Run).symm
    simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at lifted
  | Ok edge =>
  simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
  obtain rfl := (Result.ok_injective cf2Run).symm
  simp only at lifted
  obtain ⟨⟨d, st3⟩, allocate, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨si, siRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  simp only [ssa.lift.record_update_instr] at siRun
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec siRun
  simp only [bind_ok] at lifted
  obtain ⟨st4, emitRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  rw [argD, bind_ok] at lifted
  obtain ⟨⟨r3, st5⟩, writeRun, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  obtain ⟨cf3, cf3Run, lifted⟩ := (bind_eq_ok _ _ _).mp lifted
  cases r3 with
  | Err e =>
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf3Run
    obtain rfl := (Result.ok_injective cf3Run).symm
    simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at lifted
  | Ok u =>
  simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf3Run
  obtain rfl := (Result.ok_injective cf3Run).symm
  simp only at lifted
  obtain ⟨_, hst5⟩ := Prod.mk.inj (Result.ok_injective lifted)
  subst st5
  have retVal : (alloc.slice.Slice.into_vec (Std.Array.to_slice xArr)).val = [v] := by
    simp [alloc.boxed.BoxMaybeUninit.write] at xRun
    subst xRun
    rfl
  have sizeVal : (UScalar.cast .U32 sizeV).val = sizeV.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by simpa using sizeSmall)
  -- monotonicity of the reads
  have monoR := read_mono readRun site.active
  have loopRun : FnLift.read_record_fields_loop st1 site.lifted.input.atoms site.lifted.input.extra
      site.lifted.input.m site.lifted.input.mc site.lifted.input.lits updates.deref (some (UScalar.cast .U32 sizeV))
      (alloc.slice.Slice.into_vec (Std.Array.to_slice xArr)) site.bytecode (alloc.vec.Vec.new U32) 0#usize =
      ok (.Ok keys, st2, ret1) := fieldsRun
  have monoF := record_loop_mono st1 _ _ _ _ _ _ _ _ _ _ _ (monoR.fields.2.2.1.trans site.active) loopRun
  have mono := monoR.trans monoF
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : st2.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  have growsRead : LiftEmissionGrowth.Grows site.state st2 := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.read_record_fields _ _ _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1 _ fieldsRun).1
  have labelsR : st2.label_block = site.state.label_block :=
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read_record_fields _ _ _ _ _ _ _ fieldsRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
  -- growth through the dispatch
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 - 1 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have excPost := LiftEmissionGrowth.Worker.exc_edge _ _ _ (heldOf st2) _ excRun
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ excPost.1 _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have readyRows : st2.blocks.val.length < 2 ^ 32 := by
    have r0 := excPost.2.2
    have r1 := allocPost.2.2.2
    have r2 := emitPost.2.2
    have r3 := writePost.2.2
    simp only [LiftEmissionGrowth.rows] at r0 r1 r2 r3
    omega
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff, -⟩ :=
    LiftReachableFrames.exception_edge_fields excRun readyRows
  -- the value, the row and the write
  have allocFields : st3 = { edged with val_types := st3.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  have allocCur : st3.cur = some site.current := by
    rw [allocFields]; change edged.cur = _; rw [edgedShape]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : st3.blocks = edged.blocks := by rw [allocFields]
    rw [blocksEq, rowsKept _ _ rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : st4.lay = site.state.lay := by
    rw [emitShape, allocFields]; change edged.lay = _; rw [edgedShape]; exact layR
  have emittedRegs : st4.regs = site.state.regs := by
    rw [emitShape, allocFields]; change edged.regs = _; rw [edgedShape]; exact regsR
  have dstRangeE : dst.inRange st4 := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized st4 := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have edgedBelow : edged.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate edgedBelow
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < st3.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change st4.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change st4.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++
      [.Prim dsts (.UpdateRecord (UScalar.cast .U32 sizeV) keys inplace) ret1 edge] := instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final', atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts (.UpdateRecord (UScalar.cast .U32 sizeV) keys inplace) ret1 edge) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := writePost.1
  have typesF : st2.val_types.val <+: site.fn.val_types.val :=
    keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : st2.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  -- the target reads: the record, then the fields
  obtain ⟨row1, row1At, _⟩ := monoR.row _ site.prefixAt
  obtain ⟨rowF', rowFAt', row1Grows⟩ := monoF.row row1 row1At
  have rowFEq : rowF' = rowF := Option.some.inj (rowFAt'.symm.trans rowAtF)
  subst rowF'
  have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), st1.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty := by
    intro id ty found
    have pre := monoF.types.trans typesF
    obtain ⟨more, whole⟩ := pre
    rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found
  let events1 : Trace := []
  obtain ⟨u1, run1, done1, read1, grows1⟩ := read_step (runtime := runtime) site projected unique fits
    (ReadDone.start site) readRun recordSrc recordValue recordRange linked (monoF.lits.trans litsF) row1At
    (row1Grows.trans laterF) typesKept1 site.lifted.fits.2 (site.lifted.values_fit
      ((monoR.types.trans monoF.types).trans typesF) |> fun h => by
        have := (monoR.types).length_le; omega)
  obtain ⟨ready, events, runRest, done, readF, keysF, keptF⟩ := record_loop_prefix (runtime := runtime) site projected unique
    fits updates.deref (some (UScalar.cast .U32 sizeV)) (xs := xs) (idxs := idxs) [x0]
    (by simpa [BeamcProofs.Ssa.deref_val] using sources)
    (by
      intro j key at' st
      rw [BeamcProofs.Ssa.deref_val] at at'
      obtain ⟨w, rfl, wPos, wLe, wAt⟩ := keysAt j key at'
      obtain ⟨kv, keyRun, kvVal⟩ := record_field_key_unsigned (st := st) (input := site.lifted.input)
        (index := site.bytecode) (size := UScalar.cast .U32 sizeV) wPos (by rw [sizeVal]; exact wLe)
      exact ⟨kv, keyRun, by rw [wAt, kvVal]⟩)
    (by simpa [BeamcProofs.Ssa.deref_val] using evenLen) idxsLen
    (by simpa [BeamcProofs.Ssa.deref_val] using inRange) linked rowAtF laterF typesF litsF
    _ st1 row1 u1 _ _ 0#usize 0 rfl rfl (by omega) done1
    (by rw [retVal]; simp [read1])
    (by rw [retVal]; intro id member; simp at member; subst member; exact grows1.named)
    (by simp) loopRun
  have setup := run1.append runRest
  obtain ⟨ids, updated, rowBody, step, keptPrim, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  have targetAtPc : program.fetch ready.frame.point = some rowBody := by
    rw [done.point]; exact atCode
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have srcsRead' : (rsrc :: srcs).mapM (FullBeam.Src.read s.frame.regs) = some (x0 :: xs) := by
    rw [List.mapM_cons, recordValue, srcsRead]; rfl
  have readF' : (ret1.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (x0 :: xs) := by simpa using readF
  have evalT := update_record_reprocess runtime sizeV.val idxs (x0 :: xs) ready.currentModule s.currentModule
    s.process ready.process
  have evalS := update_record_reprocess runtime sizeV.val idxs (x0 :: xs) s.currentModule s.currentModule
    s.process s.process
  have safe := not_malformed_of_step fetched srcsRead' moves
  have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
    LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
  -- a value resumes at the next bytecode
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot st4 = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = st2.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change st4.hstack = _
    rw [emitShape, allocFields]; change edged.hstack = _; rw [edgedShape]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have freshD : st2.val_types.val.length ≤ d.val := by rw [dVal]; exact typesLe
  have resume := fun (w : FullVal) => LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := w) site done
    stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
    dstRange aliasFree layoutA writtenRegs stackA freshD handlersReady
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
      [CoreToFullSsa.slot site.entry.params.val d] := by rw [dstsVal]; rfl
  -- the handler stack decides the edge
  cases edge with
  | none =>
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    obtain rfl := set_instr_edge_prim_none step
    rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.updateRecord sizeV.val idxs,
        ret1.val.map (CoreToFullSsa.operand site.entry.params.val), [CoreToFullSsa.slot site.entry.params.val d], none⟩)
      (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, dstsVal, sizeVal, keysF])
      rfl] at lowered
    obtain rfl := (Option.some.inj lowered).symm
    cases outcome : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) with
    | malformed => exact absurd outcome safe
    | values results proc trace =>
      have outcome' : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) =
          .values results s.process trace := by rw [evalS, outcome]; rfl
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      obtain ⟨w, rfl, rfl⟩ := (update_record_shape runtime sizeV.val idxs (x0 :: xs) _ _).1 _ _ _ outcome'
      exact ⟨_, .placed site (.fallibleValues fetched srcsRead' outcome' rfl setup targetAtPc
        (.inl ⟨none, .reference _ _ _ _⟩) readF' (by simpa [LiftSsaExt.Primitive.eval] using evalT)
        rfl processReady (by simp [FullSsa.bindResults]) (resume w))⟩
    | failed exc proc trace =>
      have outcome' : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) =
          .failed exc s.process trace := by rw [evalS, outcome]; rfl
      obtain rfl := (update_record_shape runtime sizeV.val idxs (x0 :: xs) _ _).2 _ _ _ outcome'
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      exact ⟨none, .raiseSite (LiftBranchTrace.RaiseSource.primitive fetched srcsRead' outcome')
        (LiftBranchTrace.RaiseTarget.saved setup sourceClear site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.primitive targetAtPc (.reference _ _ _ _) readF'
            (by simpa [LiftSsaExt.Primitive.eval] using evalT)))
          (fun _ _ active => by rw [sourceClear] at active; cases active)⟩
  | some old =>
    -- a handler is active
    obtain ⟨handler, outer, sourceHandler⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
      cases hs : s.frame.handlers with
      | cons handler outer => exact ⟨handler, outer, rfl⟩
      | nil =>
        exfalso
        have h := site.handlers.1
        rw [uncaught, hs] at h
        have empty : site.state.hstack.val = [] := by
          simpa using (List.forall₂_nil_left_iff.mp h)
        exact absurd (noneIff.mpr (by rw [hstackR]; exact empty)) (by simp)
    obtain ⟨new, rfl⟩ := set_instr_edge_prim_some step
    have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held => by
      have a := LiftEmissionGrowth.Worker.new_val _ _ held _ allocate
      have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ emitRun
      exact (LiftEmissionGrowth.Worker.write _ _ _ _ _ e.1 (lt_of_lt_of_le a.1 (max_le_max (le_refl _) e.2.1))
        _ writeRun).1
    have primAtJ : site.original.instrs.val[rowF.instrs.val.length]? =
        some (.Prim dsts (.UpdateRecord (UScalar.cast .U32 sizeV) keys inplace) ret1 (some old)) := by
      rw [← Nat.add_sub_cancel' grown]; exact primAt
    have excOp : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨st2, edged, after, site.bytecode, site.block, next, old, rowF.instrs.val.length, _, excRun,
        growsRead, hstackR, labelsR, readyActive, growsTail, emission, primAtJ, rfl, by rw [site.offsetEq]; omega⟩
    obtain ⟨target, caught, kindEq⟩ := exc_edge_row_landing_of_edge setting codeFits site excOp keptPrim
      (edge := new) rfl sourceHandler uncaught
    have rowEq := lower_update_record_caught
      (fun old same => reference_no_handler (same ▸ projected) site.lifted.installed located caught) lowered caught
    rw [writes, sizeVal, keysF] at rowEq
    have caughtAt : program.fetch ready.frame.point = some (.caughtPrimitive
        (.reference (.updateRecord sizeV.val idxs))
        (ret1.val.map (CoreToFullSsa.operand site.entry.params.val))
        [CoreToFullSsa.slot site.entry.params.val d] target) := by
      rw [targetAtPc, rowEq]
    cases outcome : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) with
    | malformed => exact absurd outcome safe
    | values results proc trace =>
      have outcome' : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) =
          .values results s.process trace := by rw [evalS, outcome]; rfl
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      obtain ⟨w, rfl, rfl⟩ := (update_record_shape runtime sizeV.val idxs (x0 :: xs) _ _).1 _ _ _ outcome'
      exact ⟨_, .placed site (.fallibleValues fetched srcsRead' outcome' rfl setup caughtAt
        (.inr ⟨target, rfl⟩) readF' (by simpa [LiftSsaExt.Primitive.eval] using evalT)
        rfl processReady (by simp [FullSsa.bindResults]) (resume w))⟩
    | failed exc proc trace =>
      have outcome' : (Prim.updateRecord sizeV.val idxs).eval runtime s.currentModule s.process (x0 :: xs) =
          .failed exc s.process trace := by rw [evalS, outcome]; rfl
      obtain rfl := (update_record_shape runtime sizeV.val idxs (x0 :: xs) _ _).2 _ _ _ outcome'
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      have raised := LiftBranchTrace.RaiseInstruction.caught caughtAt readF'
        (by simpa [LiftSsaExt.Primitive.eval] using evalT)
      have othersA : ∀ j, j ≠ site.current.val → after.blocks.val[j]? = edged.blocks.val[j]? := by
        intro j other
        have blocksEq : st3.blocks = edged.blocks := by rw [allocFields]
        rw [writeShape]; change st4.blocks.val[j]? = _
        rw [emittedBlocks, List.getElem?_set_ne (Ne.symm other), blocksEq]
      have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := fun a small =>
        (keptF a (Nat.lt_of_lt_of_le small grows1.types.length_le)).trans (grows1.kept a small)
      have parts : LiftExCaught.CaughtRaise runtime program site exc handler :=
        ⟨ready, _, target, st2, edged, after, skip, old, new,
          rowF.instrs.val.length - site.prefixRow.instrs.val.length, dsts, ret1, _,
          setup, raised, kindEq,
          regsR, growsRead.params, growsRead.numbers, labelsR, hstackR,
          growsRead.rows.length_le, (List.getElem?_eq_some_iff.mp rowAtF).1, excRun, dispatch,
          growsTail.rows.length_le, othersA, .inr afterActive, primAt, keptPrim, caught,
          by rw [done.point]; show t.frame.point.modAtom = _; rw [site.targetPc],
          done.handlersTarget.1, done.handlersTarget.2, readyRows, growsRead.types, growsTail.types, readKept⟩
      exact ⟨none, .raiseSite (LiftBranchTrace.RaiseSource.primitive fetched srcsRead' outcome')
        (LiftBranchTrace.RaiseTarget.current setup sourceHandler site.handlers.2.1 raised kindEq)
        (parts.lands_any argsRead setting codeFits sourceHandler uncaught stopAt within)⟩

end BeamcProofs.Top.LiftRecordSites
