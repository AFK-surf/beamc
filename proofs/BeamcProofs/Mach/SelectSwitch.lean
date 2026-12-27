import BeamcProofs.Mach.SelectFunction

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt BeamcCore.LowerRt beamc_core
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Sim (MState IsGpr MachStep LabelAt machLTS)
open BeamcProofs.Spec.Mach (Star)

/-- The immediate representation of a direct, argument-free exact switch arm. -/
def DirectSwitchArm (arm : ssa.SwitchCase) (row : I32 × U32) : Prop :=
  arm.target = row.2 ∧ arm.args.val = [] ∧
    ∃ key, mach.switch_key_bits .Exact arm.key = ok (.Ok key) ∧
      lower_rt.imm32 (some key) = ok (some row.1) ∧ row.1.bv.signExtend 64 = key.bv

def switchTests (key : U8) (arms : List (I32 × U32)) : List mach.MachOp :=
  arms.flatMap fun (imm, label) => [.CmpRI key imm, .Jcc .Eq label]

def switchDestination (key : BitVec 64) (default : U32) : List (I32 × U32) → U32
  | [] => default
  | (imm, label) :: arms =>
    if key = imm.bv.signExtend 64 then label else switchDestination key default arms

private theorem linearCase {before after : mach.MachEmission}
    {inputs : mach.switch_opt.EdgeInputs} {key scratch : U8} {cases : Slice ssa.SwitchCase}
    {i : Usize} {arm : ssa.SwitchCase} {row : I32 × U32} {result}
    (hot : before.in_cold = false) (atCase : cases.index_usize i = ok arm)
    (direct : DirectSwitchArm arm row)
    (run : mach.switch_opt.emit_linear_case before inputs .Exact key scratch cases i =
      ok (result, after)) :
    result = .Ok () ∧ after.in_cold = false ∧
      after.hot.val = before.hot.val ++ switchTests key [row] := by
  obtain ⟨target, noArgs, bits, keyBits, immediate, _⟩ := direct
  have empty : alloc.vec.Vec.is_empty arm.args = ok true := by
    simp [alloc.vec.Vec.is_empty, noArgs]
  have edge (state : mach.MachEmission) :
      mach.switch_opt.switch_output_edge state inputs arm = ok (.Ok row.2, state) := by
    simp only [mach.switch_opt.switch_output_edge, empty, bind_ok, ite_true, target]
  simp only [mach.switch_opt.emit_linear_case, atCase, keyBits,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hot, Bool.false_eq_true,
    ite_false, immediate] at run
  obtain ⟨compared, comparedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (mach.switch_opt.switch_output_edge
    { before with hot := compared, in_cold := false } inputs arm) _ = _ at run
  rw [edge, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue row.2)) _ = _ at run
  rw [bind_ok] at run
  change (do
    let next ← mach.emit_mach_op { before with hot := compared, in_cold := false } (.Jcc .Eq row.2)
    ok (core.result.Result.Ok (), next)) = _ at run
  obtain ⟨branched, branchRun, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  have mode : after.in_cold = false := by
    simp only [mach.emit_mach_op, Bool.false_eq_true, ite_false] at branchRun
    obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp branchRun
    cases Result.ok_injective finish
    rfl
  have rows := (emit_mach_op_append branchRun).2
  change after.hot.val = compared.val ++ [.Jcc .Eq row.2] ∧ _ at rows
  refine ⟨rfl, mode, ?_⟩
  rw [rows.1]
  rw [push_ok _ _ _ comparedRun]
  rcases row with ⟨imm, label⟩
  simp [switchTests, List.append_assoc]

private theorem linearCases {s out : mach.Sel} {key scratch : U8}
    {cases : Slice ssa.SwitchCase} {rows : List (I32 × U32)}
    (hot : s.in_cold = false) (sizes : cases.val.length = rows.length)
    (direct : ∀ (i : Nat) arm row, cases.val[i]? = some arm → rows[i]? = some row → DirectSwitchArm arm row)
    (run : mach.switch_opt.emit_linear_cases s .Exact key scratch cases = ok (.Ok (), out)) :
    out.in_cold = false ∧ out.ops.val = s.ops.val ++ switchTests key rows := by
  unfold mach.switch_opt.emit_linear_cases at run
  let cleared := { s with ops := alloc.vec.Vec.new _, cold := alloc.vec.Vec.new _ }
  change Std.bind (ok (emission s, cleared)) _ = _ at run
  rw [bind_ok] at run
  obtain ⟨regs, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, emitted⟩, lower, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [mach.restore_emission, bind_ok] at run
  have fields := Result.ok_injective run
  have resultOk := congrArg Prod.fst fields
  have outEq := congrArg Prod.snd fields
  unfold mach.switch_opt.lower_linear_cases at lower
  obtain ⟨⟨last, failure⟩, loopRun, finish⟩ := (bind_eq_ok _ _ _).mp lower
  cases failure with
  | some error =>
    cases (congrArg Prod.fst (Result.ok_injective finish)).trans resultOk
  | none =>
    cases Result.ok_injective finish
    let body := fun (state, i) => mach.switch_opt.lower_linear_cases_loop.body
      s.f s.locs.deref s.plan.consts.deref s.plan.skip_def.deref regs .Exact key scratch
      cases state i
    let I := fun st : mach.MachEmission × Usize =>
      st.1.in_cold = false ∧ st.2.val ≤ rows.length ∧
        st.1.hot.val = s.ops.val ++ switchTests key (rows.take st.2.val)
    let Q := fun st : mach.MachEmission × Option BeamcCore.Opt.CompileError =>
      st.2 = none ∧ st.1.in_cold = false ∧ st.1.hot.val = s.ops.val ++ switchTests key rows
    have initial : I (emission s, 0#usize) := by
      simp [I, emission, hot, switchTests]
    have result := loop_success body I Q ?_ ?_ (emission s, 0#usize) (emitted, none) initial loopRun
    · change _ = out at outEq
      rw [← outEq]
      exact result.2
    · rintro ⟨current, i⟩ ⟨next, j⟩ ⟨mode, _, priorRows⟩ step
      simp only [body, mach.switch_opt.lower_linear_cases_loop.body] at step
      split at step
      · rename_i within
        have bound : i.val < cases.val.length := by simpa using within
        have boundRow : i.val < rows.length := by simpa only [sizes] using bound
        obtain ⟨⟨res, output⟩, one, step⟩ := (bind_eq_ok _ _ _).mp step
        have atArm : cases.val[i.val]? = some cases.val[i.val] := List.getElem?_eq_getElem bound
        have atRow : rows[i.val]? = some rows[i.val] := List.getElem?_eq_getElem boundRow
        obtain ⟨rfl, nextHot, nextRows⟩ := linearCase mode
          (BeamcProofs.Sim.slice_index_ok' cases i _ atArm) (direct _ _ _ atArm atRow) one
        obtain ⟨idx, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have inc : j.val = i.val + 1 := by
          have arithmetic := UScalar.add_equiv i 1#usize
          rw [advance] at arithmetic
          simpa using arithmetic.2.1
        refine ⟨nextHot, by change j.val ≤ rows.length; omega, ?_⟩
        change next.hot.val = s.ops.val ++ switchTests key (rows.take j.val)
        change next.hot.val = current.hot.val ++ _ at nextRows
        change current.hot.val = s.ops.val ++ switchTests key (rows.take i.val) at priorRows
        have takenRows : rows.take j.val = rows.take i.val ++ [rows[i.val]] := by
          rw [inc]
          exact List.take_succ_eq_append_getElem boundRow
        rw [takenRows, nextRows, priorRows]
        simp only [switchTests, List.flatMap_append, List.append_assoc]
      · cases Result.ok_injective step
    · rintro ⟨current, i⟩ ⟨next, error⟩ ⟨mode, _, priorRows⟩ step
      simp only [body, mach.switch_opt.lower_linear_cases_loop.body] at step
      split at step
      · rename_i within
        have bound : i.val < cases.val.length := by simpa using within
        have boundRow : i.val < rows.length := by simpa only [sizes] using bound
        obtain ⟨⟨res, output⟩, one, step⟩ := (bind_eq_ok _ _ _).mp step
        have atArm : cases.val[i.val]? = some cases.val[i.val] := List.getElem?_eq_getElem bound
        have atRow : rows[i.val]? = some rows[i.val] := List.getElem?_eq_getElem boundRow
        obtain ⟨rfl, _, _⟩ := linearCase mode
          (BeamcProofs.Sim.slice_index_ok' cases i _ atArm) (direct _ _ _ atArm atRow) one
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i outside
        cases Result.ok_injective step
        have all : rows.length ≤ i.val := by
          rw [← sizes]
          exact Nat.le_of_not_gt (by simpa using outside)
        exact ⟨rfl, mode, by simpa only [List.take_of_length_le all] using priorRows⟩

private theorem switchTrace {code before tail : List mach.MachOp}
    {arms : List (I32 × U32)} {key : U8} {default : U32} {m : MState}
    (layout : code = before ++ switchTests key arms ++ [.Jmp default] ++ tail)
    (entry : m.pc = before.length) (gpr : IsGpr key)
    (labels : ∀ label, label = default ∨ label ∈ arms.map Prod.snd →
      ∃ pc, LabelAt code label pc) :
    ∃ next, Star (machLTS code) m [] next ∧ next.regs = m.regs ∧ next.mem = m.mem ∧
      LabelAt code (switchDestination (m.regs key.val) default arms) next.pc := by
  induction arms generalizing m before with
  | nil =>
    obtain ⟨pc, target⟩ := labels default (.inl rfl)
    have atJump : code[m.pc]? = some (.Jmp default) := by
      rw [entry, layout]
      simp [switchTests]
    exact ⟨m.goto pc, .single (e := none) ⟨rfl, .jmp atJump target⟩, rfl, rfl, target⟩
  | cons arm rest ih =>
    rcases arm with ⟨imm, label⟩
    let checked := (m.setFlags (some (m.regs key.val, imm.bv.signExtend 64))).adv
    have codeRows : code =
        before ++ [.CmpRI key imm, .Jcc .Eq label] ++ switchTests key rest ++ [.Jmp default] ++ tail := by
      simpa only [switchTests, List.flatMap_cons, List.append_assoc] using layout
    have compare : code[m.pc]? = some (.CmpRI key imm) := by
      rw [entry, codeRows]
      simp [List.append_assoc]
    have branch : code[checked.pc]? = some (.Jcc .Eq label) := by
      rw [codeRows]
      change (_ : List mach.MachOp)[m.pc + 1]? = _
      rw [entry, List.append_assoc, List.append_assoc, List.append_assoc]
      simp
    have checkStep : MachStep code m checked := .cmpRI compare gpr
    by_cases hit : m.regs key.val = imm.bv.signExtend 64
    · obtain ⟨pc, target⟩ := labels label (.inr (by simp))
      have cond : checked.condition .Eq = some true := by
        simp [checked, MState.adv, MState.setFlags, MState.condition, Sim.cmpCond, hit]
      refine ⟨checked.goto pc, .step (e := none) ⟨rfl, checkStep⟩
        (.single (e := none) ⟨rfl, .jccTaken branch cond target⟩), rfl, rfl, ?_⟩
      simpa [switchDestination, hit, MState.goto] using target
    · have cond : checked.condition .Eq = some false := by
        simp [checked, MState.adv, MState.setFlags, MState.condition, Sim.cmpCond, hit]
      have atNext : checked.adv.pc = (before ++ [mach.MachOp.CmpRI key imm, mach.MachOp.Jcc .Eq label]).length := by
        simp [checked, entry, MState.adv, MState.setFlags, Nat.add_assoc]
      obtain ⟨next, run, regs, mem, target⟩ := ih codeRows atNext fun dest rule =>
        labels dest (rule.imp_right fun member => List.mem_cons_of_mem _ member)
      refine ⟨next, .step (e := none) ⟨rfl, checkStep⟩
        (.step (e := none) ⟨rfl, .jccNot branch cond⟩ run), regs, mem, ?_⟩
      simpa [switchDestination, hit, checked, MState.adv, MState.setFlags] using target

/-- On the production linear, register-key path, the first matching exact
    arm is reached with the original registers and memory. The default's
    edge has an empty move sequence. Every selected label is in the actual
    caller-supplied continuation of the emitted hot stream. -/
theorem sel_term_switch_direct {s linear out : mach.Sel} {key : U8} {v : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {default : U32}
    {defaultArgs : alloc.vec.Vec ssa.ValId} {arms : List (I32 × U32)}
    {tail : List mach.MachOp} {m : MState}
    (hot : s.in_cold = false)
    (term : mach.vtype s v = ok .Term)
    (loaded : mach.get s v s.ri.s1 = ok (.Ok key, s))
    (fallback : mach.switch_opt.select s key .Exact cases.deref default defaultArgs.deref =
      ok (.Ok false, s))
    (lowered : mach.switch_opt.emit_linear_cases s .Exact key s.ri.s0 cases.deref =
      ok (.Ok (), linear))
    (defaultEdge : mach.edge_moves linear default defaultArgs.deref = ok (.Ok (), linear))
    (run : mach.sel_term s (.Switch v .Exact cases default defaultArgs) = ok (.Ok (), out))
    (sizes : cases.val.length = arms.length)
    (direct : ∀ (i : Nat) arm row, cases.val[i]? = some arm → arms[i]? = some row → DirectSwitchArm arm row)
    (entry : m.pc = s.ops.val.length) (gpr : IsGpr key)
    (labels : ∀ label, label = default ∨ label ∈ arms.map Prod.snd →
      ∃ pc, LabelAt (out.ops.val ++ tail) label pc) :
    ∃ next, Star (machLTS (out.ops.val ++ tail)) m [] next ∧
      next.regs = m.regs ∧ next.mem = m.mem ∧
      LabelAt (out.ops.val ++ tail) (switchDestination (m.regs key.val) default arms) next.pc := by
  have termOK : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .Term = ok true := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    simp
  have required : mach.require true (toStr "switch on non-Term") = ok (.Ok ()) := rfl
  have notTuple : ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq .Exact .TupleArity =
      ok false := by
    simp [ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq, read_discriminant,
      BeamcCore.Opt.ssa.SwitchKind.read_discriminant]
  simp only [mach.sel_term, mach.sel_switch, term, termOK, required,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, loaded] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue key)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq .Exact .TupleArity) _ = _ at run
  rw [notTuple, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  change Std.bind (ok (key, s)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (mach.switch_opt.select s key .Exact cases.deref default defaultArgs.deref)
    _ = _ at run
  rw [fallback, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue false)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (mach.switch_opt.emit_linear_cases s .Exact key s.ri.s0 cases.deref) _ = _ at run
  rw [lowered, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (mach.edge_moves linear default defaultArgs.deref) _ = _ at run
  rw [defaultEdge, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
  rw [bind_ok] at run
  change (do let next ← mach.emit linear (.Jmp default); ok (core.result.Result.Ok (), next)) = _ at run
  obtain ⟨_, emitted, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  obtain ⟨mode, rows⟩ := linearCases (cases := cases.deref) hot
    (by simpa only [BeamcProofs.Ssa.deref_val] using sizes)
    (by simpa only [BeamcProofs.Ssa.deref_val] using direct) lowered
  obtain ⟨lastRows, _, _⟩ := emit_hot_append mode emitted
  exact switchTrace (by rw [lastRows, rows]) entry gpr labels

end BeamcProofs.Mach.SelectRefinement
