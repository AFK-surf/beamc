import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftReadPrefix

/-! # An operand read without a source decode

`LiftReadPrefix.read_step` runs the rows of one `FnLift.read` and relates the value to the operand's source value. The
lifter also reads operands the source does not decode: the size of an appended binary and of a UTF segment of
`bs_create_bin`. `read_total` runs the rows of such a read: it ends at the next read point, and the SSA value it
returns holds some value.
-/

namespace BeamcProofs.Top.LiftReadOperand

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 1000000

variable {World : Type}

/-- `bigint_node` answers a big-integer leaf for every byte string. -/
theorem bigint_node_shape {bytes : Slice U8} {node : ssa.LitNode}
    (run : BeamcCore.Lift.ssa.program.bigint_node bytes = ok node) :
    ∃ negative magnitude, node = .BigInt negative magnitude := by
  unfold BeamcCore.Lift.ssa.program.bigint_node at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨_, _, (Result.ok_injective run).symm⟩
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨_, _, (Result.ok_injective run).symm⟩

/-- Every binding of the register map holds a value on the target. -/
theorem binding_value {state : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (sized : LiftFrame.RegistersSized state) (agree : LiftFrame.RegistersAgree state entry source target)
    {i : Nat} {id : ssa.ValId} (bound : state.regs.val[i]? = some (some id)) :
    ∃ x, target (CoreToFullSsa.slot entry id) = some x := by
  have inside := (List.getElem?_eq_some_iff.mp bound).1
  rw [sized.1] at inside
  by_cases x : i < state.lay.nx.val
  · rw [← agree.x_agree i x id bound]
    exact Option.isSome_iff_exists.mp (agree.x_defined i x id bound)
  by_cases y : i < state.lay.nx.val + state.lay.ny.val
  · have at' : state.regs.val[state.lay.nx.val + (i - state.lay.nx.val)]? = some (some id) := by
      rw [show state.lay.nx.val + (i - state.lay.nx.val) = i by omega]; exact bound
    rw [← agree.y_agree _ (by omega) id at']
    exact Option.isSome_iff_exists.mp (agree.y_defined _ (by omega) id at')
  · have at' : state.regs.val[state.lay.nx.val + state.lay.ny.val +
        (i - (state.lay.nx.val + state.lay.ny.val))]? = some (some id) := by
      rw [show state.lay.nx.val + state.lay.ny.val + (i - (state.lay.nx.val + state.lay.ny.val)) = i by omega]
      exact bound
    rw [← agree.f_agree _ (by omega) id at']
    exact Option.isSome_iff_exists.mp (agree.f_defined _ (by omega) id at')

/-- A `ConstLiteral` row of a linked program names a literal of the program's arena. -/
theorem literal_row_linked {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dst : ssa.ValId} {id : U32} {link : CoreToFullSsa.Link}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.ConstLiteral dst id) link = some body) :
    ∃ x, link.literal id.val = some x := by
  cases found : CoreToFullSsa.instr f base entry (.ConstLiteral dst id) link with
  | some block =>
    obtain ⟨_, x, literal, _⟩ := CoreToFullSsa.instr_literal_shape found
    exact ⟨x, literal⟩
  | none =>
    cases program with
    | reference old => simp [LiftSsaExt.Program.lowerInstr, found] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, found] at lowered

/-- **One operand read, whatever the source makes of it.** From a read point the rows of the read run silently to the
next read point, and the returned value holds some value there. -/
theorem read_total {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {funIndex : Option CoreToFullSsa.FunIndexTable} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift}
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32) :
    ∃ x ready, Prefix runtime program u ready [] ∧ ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready := by
  have whole := read
  simp only [FnLift.read] at whole
  obtain ⟨o, ridRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
  -- an immediate the source decodes
  have immediate : ∀ x, site.context.src arg = some (.lit x) → ArgInRange st arg →
      ∃ x ready, Prefix runtime program u ready [] ∧ ReadDone site readState readRow ready ∧
        (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
        ReadGrows site.entry.params.val st readState v u ready := fun x decoded inRange =>
    ⟨x, read_step site projected unique fits done read decoded rfl inRange linked litsKept rowAt later typesKept
      litsFit valuesFit⟩
  cases o with
  | some r =>
    -- a register: its binding holds a value
    obtain ⟨_, regRun, finish⟩ := (bind_eq_ok _ _ _).mp whole
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst same
    have binding := reg_val_binding regRun
    have sized : LiftFrame.RegistersSized st := by
      have w := site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [done.frame.2.1, done.frame.2.2.1]
      exact w
    obtain ⟨x, holds⟩ := binding_value sized done.registers binding
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAt)
    exact ⟨x, u, Prefix.refl runtime program u, done, holds,
      ⟨List.prefix_refl _, List.prefix_refl _, done.below _ _ binding, fun _ _ => rfl⟩⟩
  | none =>
    cases arg with
    | XReg r => simp [FnLift.rid] at ridRun
    | YReg r =>
      simp only [FnLift.rid] at ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      cases Result.ok_injective ridRun
    | FReg r =>
      simp only [FnLift.rid] at ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      cases Result.ok_injective ridRun
    | TypedReg r isY kind =>
      cases isY with
      | true =>
        simp only [FnLift.rid, ite_true] at ridRun
        obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
        cases Result.ok_injective ridRun
      | false => simp [FnLift.rid] at ridRun
    | LiteralInt n => exact immediate (.int n.val) rfl trivial
    | Char c => exact immediate (.int c.val) rfl trivial
    | Nil => exact immediate .nil rfl trivial
    | FloatBits bits => exact immediate (.floatBits (UInt64.ofNat bits.val)) rfl trivial
    | Unsigned n =>
      simp only [lift, bind_ok] at whole
      split at whole
      · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp whole
        cases (Prod.mk.inj (Result.ok_injective finish)).1
      · rename_i small
        have limit : (IScalar.hcast .U64 Aeneas.Std.core.num.I64.MAX).val = 2 ^ 63 - 1 := by
          rw [IScalar.hcast_val_eq]
          rfl
        have bound : n.val < 2 ^ 63 := by
          simp only [gt_iff_lt, not_lt] at small
          change n.val ≤ (IScalar.hcast .U64 Aeneas.Std.core.num.I64.MAX).val at small
          omega
        refine immediate (.int n.val) ?_ trivial
        simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, bound]
        omega
    | Atom i =>
      simp only [lift, bind_ok] at whole
      obtain ⟨g, indexed, _⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨inside, gAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
      have mapped : site.lifted.input.mc.atom_map.val[i.val]? = some g := by
        rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.cast_usize] using inside)]
        simp [gAt, BeamcProofs.Ssa.cast_usize]
      refine immediate (.atom g.val) ?_ trivial
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, linked.atoms _ _ mapped]
    | BigInt bytes =>
      simp only at whole
      obtain ⟨node, nodeRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨lit, pre⟩, pushRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain ⟨negative, magnitude, rfl⟩ := bigint_node_shape nodeRun
      exact ⟨_, pushed_read site projected unique fits done pushRun run (.big negative magnitude)
        (site_pushed_leaves site linked) litsKept litsFit valuesFit rowAt later typesKept⟩
    | LiteralRef i =>
      -- the emitted row is translated, so its literal is linked
      obtain ⟨root, _, run⟩ := literal_ref_parts read
      obtain ⟨instruction, emittedRow, made, _, _, _, atRow, appended⟩ :=
        emit_constant_shape run valuesFit (done.frame.1.trans site.active) done.rowAt
      obtain rfl := Option.some.inj (atRow.symm.trans rowAt)
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      have longer := done.grows.length_le
      have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length +
          (row.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (.ConstLiteral v root) := by
        rw [Nat.add_sub_cancel' longer]
        obtain ⟨rest, complete⟩ := later
        rw [← complete, appended]
        simp
      obtain ⟨body, translated, _⟩ := site.toRowSite.fetchData projected
        (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emitted rfl
      obtain ⟨x, literal⟩ := literal_row_linked translated
      exact ⟨x, constant_read site projected unique fits done rfl (List.prefix_refl _) run valuesFit
        (fun instruction made typed => by
          simp only [ssa.lift.constant_instr] at made
          obtain rfl := (Result.ok_injective made).symm
          exact literal_lowered typed literal)
        rowAt later typesKept⟩
    | _ =>
      simp only at whole
      obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp whole
      cases (Prod.mk.inj (Result.ok_injective finish)).1

end BeamcProofs.Top.LiftReadOperand
