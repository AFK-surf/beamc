import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftApplySites
import BeamcProofs.Top.LiftExternalCallee

/-! # `call_ext` (7), `call_ext_last` (8) and `call_ext_only` (78) at a placement (G4 and G5 `call`)

Any import: a builtin, a function of the program, or a name the lifter turns into an `apply`; and any outcome of the
call. `call_ext_sites` and `call_ext_stops` hold with or without an open handler.

`tail_ext_site` asks that no handler is open, for the reason `LiftApplySites.apply_last_site` does: the lifter emits a
tail call without an exception edge.
-/

namespace BeamcProofs.Top.LiftExternalCallSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftCallSites
open BeamcProofs.Top.LiftKeptCallRow
open BeamcProofs.Top.LiftExportCalls
open BeamcProofs.Top.LiftExternalCallee
open BeamcProofs.Top.LiftApplySites (same_module)

set_option maxHeartbeats 2000000

section Sites

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-! ## What the source calls, and the operands on the target -/

theorem external_opcode (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 7 ∨ op = 8 ∨ op = 78) :
    p.ins.opcode = 7#u16 ∨ p.ins.opcode = 8#u16 ∨ p.ins.opcode = 78#u16 := by
  have opcode := p.opcode
  rcases listed with rfl | rfl | rfl
  · exact .inl (UScalar.eq_of_val_eq (by simpa using opcode))
  · exact .inr (.inl (UScalar.eq_of_val_eq (by simpa using opcode)))
  · exact .inr (.inr (UScalar.eq_of_val_eq (by simpa using opcode)))

/-- **An external call at a placement**: its import, and the values of its arguments. -/
theorem external_call (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 7 ∨ op = 8 ∨ op = 78) :
    ∃ (n i : U64) (m f : Nat) (values : List FullVal),
      p.ins.args.val[0]? = some (.Unsigned n) ∧ p.ins.args.val[1]? = some (.Unsigned i) ∧
      (op = 7 → p.ins.args.val = [.Unsigned n, .Unsigned i]) ∧
      p.site.context.import i.val = some (m, f, n.val) ∧ n.val ≤ 255 ∧
      instruction = .reference (.callExt m f ((List.range n.val).map FullBeam.Src.reg) (externalMode op)) ∧
      folded.fetch s.frame.point =
        some (.reference (.callExt m f ((List.range n.val).map FullBeam.Src.reg) (externalMode op))) ∧
      ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      values.length = n.val ∧ n.val ≤ p.site.state.lay.nx.val := by
  obtain ⟨n, i, m, f, a0, a1, operands, imports, byte, lowered⟩ := lowered_external p.opcode listed p.lowered
  have image := p.image
  rw [(List.cons.inj lowered).1] at image
  have shape := image_external image
  have fetched := p.fetched
  rw [shape] at fetched
  obtain ⟨values, valuesRead⟩ := call_ext_reads fetched p.notStuck
  have width : values.length = n.val := by
    have := LiftF0Sites.mapM_some_length valuesRead
    simpa using this
  have cast : (UScalar.cast .U32 n).val = n.val := arity_cast byte
  have bank := placed_implicit_x p.site p.stopAt p.within p.found (implicit_x_external (external_opcode p listed) a0)
    (by omega)
  exact ⟨n, i, m, f, values, a0, a1, operands, imports, byte, shape, fetched, valuesRead, width, by omega⟩

/-- **The arguments on the target**, in any state `u` that keeps the placement's values. -/
theorem external_operands (p : PlacedImage runtime core real lifted folded entry s t op instruction) {n : U64}
    {vals : alloc.vec.Vec ssa.ValId} {values : List FullVal} {u : State World} (byte : n.val ≤ 255)
    (bank : n.val ≤ p.site.state.lay.nx.val)
    (collected : ssa.lift.collect_call_args (alloc.vec.Vec.deref p.site.state.regs) (UScalar.cast .U32 n) =
      ok (.Ok vals))
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    (slots : ∀ id : ssa.ValId, id.val < p.site.state.val_types.val.length →
      u.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id) =
        t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id)) :
    (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
      some values := by
  have reads := (collected_reads collected p.site.registers byte bank).trans valuesRead
  rw [← reads]
  apply LiftB0Apply.mapM_congr'
  intro o mem
  obtain ⟨id, idMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, bound⟩ := collected_bindings collected
  rw [BeamcProofs.Ssa.deref_val] at bound
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem idMem
  have below := p.site.lifted.emitsIn_names p.site.emission _ _ (bound k _ (List.getElem?_eq_getElem inside))
  simp only [CoreToFullSsa.operand, FullSsa.Operand.read, slots _ below]

/-- The terminator of a direct call enters the exported function. -/
theorem linked_term (p : PlacedImage runtime core real lifted folded entry s t op instruction) {g : ssa.SsaFunction}
    {m f pc : Nat} {ops : List FullSsa.Operand} {values : List FullVal} {mode : CallMode}
    (gMod : g.mod_atom.val = m) (gFun : g.fun_atom.val = f)
    (reads : ops.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (exported : lifted.tables.exports m f values.length = .function pc) :
    LinkedCall runtime lifted t m f pc values mode (directTerm p.site.fn g pc ops mode) := by
  unfold directTerm
  split
  · rename_i same
    have here : t.currentModule = p.site.fn.mod_atom.val := congrArg Point.modAtom p.site.targetPc
    exact .same (here.trans (same.symm.trans gMod)) reads
  · subst gMod gFun
    exact .other reads notApply exported

/-! ## `call_ext` -/

/-- The rows of a lifter state at a placement fit a block number. -/
theorem rows_fit (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    p.site.state.blocks.val.length < 2 ^ 32 := by
  have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
  have fits := p.site.lifted.rows
  by_contra large
  have last : p.site.lifted.emitted.blocks.val.length < p.site.state.blocks.val.length := by omega
  obtain ⟨_, beyond, _⟩ := (p.site.lifted.emitsIn_retained p.site.emission).1 _ _ (List.getElem?_eq_getElem last)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1

/-- **`call_ext` to a name the lifter turns into an `apply`**: two atom rows, then the call row. -/
theorem call_ext_apply (p : PlacedImage runtime core real lifted folded entry s t 7 instruction) {n i : U64}
    {ma fa : U32} {values : List FullVal} {after : FnLift}
    (operands : p.ins.args.val = [.Unsigned n, .Unsigned i]) (byte : n.val ≤ 255)
    (bank : n.val ≤ p.site.state.lay.nx.val)
    (imported : FnLift.import p.site.state p.site.lifted.input (.Unsigned i) = ok (.Apply ma fa))
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok 0#usize, after))
    (fetched : folded.fetch s.frame.point =
      some (.reference (.callExt ma.val fa.val ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values) :
    Simulated runtime core folded lifted s t := by
  have opcode16 : p.ins.opcode = 7#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨-, ⟨run⟩⟩ := LiftB0Apply.apply_call_run p.found opcode16 operands imported dispatch
  have rowsFit := rows_fit p
  have grown := run.values_grow rowsFit
  obtain ⟨-, -, -, valuesFit⟩ := LiftB0Test.dispatch_bounds p.site p.site.lifted.rows p.stopAt p.within dispatch
  obtain ⟨active, hstack, layout, width, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, mvNum, fvNum,
    protection⟩ := run.effects rowsFit (by omega) p.site.active p.site.prefixAt
  -- the row with the two atoms
  have short : (p.site.prefixRow.instrs.val ++ [ssa.SsaInstr.ConstAtom run.mv ma, .ConstAtom run.fv fa]).length ≤
      Usize.max := by
    have whole := nextRow.instrs.property
    have len := congrArg List.length nextBody
    simp only [List.length_append, List.length_cons, List.length_nil] at len ⊢
    change nextRow.instrs.val.length ≤ _ at whole
    omega
  let readRow : ssa.SsaBlock := { p.site.prefixRow with instrs := alloc.vec.Vec.from _ short }
  have readBody : readRow.instrs.val =
      p.site.prefixRow.instrs.val ++ [.ConstAtom run.mv ma, .ConstAtom run.fv fa] := by
    show (Slice.from _ short).val = _
    rw [Slice.from_val]
  have readLen : readRow.instrs.val.length - p.site.prefixRow.instrs.val.length = 2 := by
    rw [readBody, List.length_append, Nat.add_sub_cancel_left]
    rfl
  -- the atom rows of the installed function
  obtain ⟨_, _, emission⟩ := p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have kept : nextRow.instrs.val <+: p.site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
    exact body
  have at_k (k : Nat) (row : ssa.SsaInstr)
      (hk : [ssa.SsaInstr.ConstAtom run.mv ma, .ConstAtom run.fv fa,
        .CallApply run.dst run.mv run.fv run.args run.handler][k]? = some row) :
      p.site.original.instrs.val[p.site.prefixRow.instrs.val.length + k]? = some row := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]
  obtain ⟨u, prelude, point, handlersTarget, slots, mRead, fRead⟩ :=
    atoms_ready (runtime := runtime) p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
      (at_k 0 _ rfl) (at_k 1 _ rfl) (by omega) (by omega)
  obtain ⟨index, edge⟩ := run.edge
  have row := kept_row (u := u) (readRow := readRow)
    (mk := fun edge => .CallApply run.dst run.mv run.fv run.args edge) p.setting p.shape.codeFits p.site p.uncaught
    p.stopAt p.within p.next dispatch (LiftEmissionGrowth.grows_of_keeps fun _ held => held) rfl rfl rfl p.site.active
    edge run.grows active hstack layout width nextAt (by rw [readBody]; exact List.prefix_append _ _)
    (by rw [nextBody, readBody, List.append_assoc]; rfl) xRegs yRegs newer protection (by rw [readLen]; exact point)
    handlersTarget slots applyRow
  have reads := external_operands p byte bank run.collected valuesRead slots
  have sameModule : s.currentModule = u.currentModule :=
    (same_module p).trans (congrArg Point.modAtom point).symm
  exact export_kept_site p.setting p.shape p.bifs row prelude fetched valuesRead
    (LiftSsaExt.ExportCallSite.applied _ _ _ mRead fRead reads) rfl p.site.handlers.2.1 sameModule p.agree p.notStuck

/-- **`call_ext`** (7), both halves, with or without an open handler. -/
theorem call_ext_site (p : PlacedImage runtime core real lifted folded entry s t 7 instruction) :
    Simulated runtime core folded lifted s t := by
  obtain ⟨n, i, m, f, values, -, -, operands, imports, byte, -, fetched, valuesRead, width, bank⟩ :=
    external_call p (.inl rfl)
  change folded.fetch s.frame.point = some (.reference (.callExt m f _ (.keep 0))) at fetched
  have opcode16 : p.ins.opcode = 7#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨rfl, args, callee, xArgs, imported, rows⟩ := named_call_run p.found opcode16 (operands rfl) dispatch
  have names := external_names p.setting p.site imports imported
  have reads := external_operands p byte bank (collected_args xArgs) valuesRead (fun _ _ => rfl)
  have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
  cases callee with
  | Bif ma fa =>
    obtain ⟨rfl, rfl⟩ := names
    obtain ⟨row, e, rowEq⟩ := rows
    have kept := kept_call_row (u := t) (mk := fun edge => .CallBif e.dst ma fa args edge) p.setting p.shape.codeFits
      p.site p.uncaught p.stopAt p.within p.next dispatch
      (LiftEmissionGrowth.grows_of_keeps fun _ held => held) (.refl _ _) rfl (.start p.site) (fun _ _ => rfl) e rowEq
      bifRow
    exact export_kept_site p.setting p.shape p.bifs kept (.refl runtime lifted t) fetched valuesRead
      (LiftSsaExt.ExportCallSite.imported _ reads) rfl targetClear (same_module p) p.agree p.notStuck
  | Apply ma fa =>
    obtain ⟨rfl, rfl⟩ := names
    exact call_ext_apply p (operands rfl) byte bank imported dispatch fetched valuesRead
  | Direct id =>
    obtain ⟨row, e, dsts, single, rowEq⟩ := rows
    obtain ⟨g, spc, tpc, calleeAt, boxed, params, results, gMod, gFun, notApply, sourceExport, targetExport,
      entered⟩ := exported_callee p.setting p.shape p.bifs names
    have argsLen : args.val.length = n.val := by
      have := LiftF0Sites.mapM_some_length reads
      rw [List.length_map] at this
      omega
    have exported : (CoreToFullSsa.programLink core real.funTable).exportId g.mod_atom.val g.fun_atom.val
        args.val.length = some id := by
      rw [gMod, gFun, argsLen]
      exact names
    have kept := kept_call_row (u := t) (mk := fun edge => .CallDirect dsts id args edge) p.setting p.shape.codeFits
      p.site p.uncaught p.stopAt p.within p.next dispatch
      (LiftEmissionGrowth.grows_of_keeps fun _ held => held) (.refl _ _) rfl (.start p.site) (fun _ _ => rfl) e rowEq
      (directRow single calleeAt boxed (params.trans argsLen.symm) results exported)
    rw [← width] at notApply sourceExport targetExport
    exact linked_kept_site kept fetched valuesRead notApply sourceExport
      (linked_term p gMod gFun reads notApply targetExport) (entered values width) targetClear p.agree

/-! ## `call_ext_last` and `call_ext_only` -/

section Private

open private tailTerm from BeamcProofs.Sim.BeamToSsa.LiftCall

/-- **The row a tail call closes**, linked: for a callee whose target needs no row of its own. -/
theorem tail_row (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (opcode16 : p.ins.opcode = 8#u16 ∨ p.ins.opcode = 78#u16) {n i : U64} {skip : Usize} {after : FnLift}
    {ids : alloc.vec.Vec ssa.ValId} {callee : ssa.program.Callee} {target : ssa.lift.CallTarget}
    (a0 : p.ins.args.val[0]? = some (.Unsigned n)) (a1 : p.ins.args.val[1]? = some (.Unsigned i))
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok skip, after))
    (readArgs : FnLift.x_args p.site.state p.site.lifted.input (UScalar.cast .U32 n) p.site.bytecode = ok (.Ok ids))
    (imported : FnLift.import p.site.state p.site.lifted.input (.Unsigned i) = ok callee)
    (selected : FnLift.call_target p.site.state callee = ok (target, p.site.state)) :
    ∃ tail, LiftSsaExt.termBlock p.site.fn p.site.base p.site.entry.params.val (tailTerm ids target)
        (CoreToFullSsa.programLink core real.funTable) = some tail ∧ lifted.fetch t.frame.point = some tail := by
  obtain ⟨after', ran, finished, closedAt, -⟩ := LiftCall.external_tail_dispatch p.site.state p.site.state
    p.site.lifted.input p.site.bytecode p.site.block p.found opcode16
    (LiftTailDispatch.tail_dispatch_empty p.found (opcode16.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl))
      dispatch) a0 a1 readArgs imported selected p.site.active p.site.prefixAt
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (dispatch.symm.trans ran))
  exact LiftF0Sites.closed_target p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt p.within
    dispatch finished closedAt (fun _ => by cases target <;> rfl)

/-- **`call_ext_last`** (8) and **`call_ext_only`** (78), both halves, where no handler is open. -/
theorem tail_ext_site (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 8 ∨ op = 78) (clear : s.frame.handlers = []) : Simulated runtime core folded lifted s t := by
  obtain ⟨n, i, m, f, values, a0, a1, -, imports, byte, -, fetched, valuesRead, width, bank⟩ :=
    external_call p (.inr listed)
  have mode : externalMode op = .tail := by rcases listed with rfl | rfl <;> rfl
  rw [mode] at fetched
  have opcode16 : p.ins.opcode = 8#u16 ∨ p.ins.opcode = 78#u16 := by
    have opcode := p.opcode
    rcases listed with rfl | rfl
    · exact .inl (UScalar.eq_of_val_eq (by simpa using opcode))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using opcode))
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨ids, callee, -, readArgs, imported, -⟩ := LiftB0Apply.tail_ext_run p.found opcode16 a0 a1 dispatch
  have names := external_names p.setting p.site imports imported
  have reads := external_operands p byte bank (collected_args readArgs) valuesRead (fun _ _ => rfl)
  have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
  cases callee with
  | Bif ma fa =>
    obtain ⟨rfl, rfl⟩ := names
    obtain ⟨tail, lowered, targetAt⟩ := tail_row p opcode16 a0 a1 dispatch readArgs imported
      (target := .Import ma fa) rfl
    change LiftSsaExt.termBlock _ _ _ (.TailCallBif ma fa ids) _ = some tail at lowered
    have shape : tail = .reference (.control (.callImport ma.val fa.val
        (ids.val.map (CoreToFullSsa.operand p.site.entry.params.val)) .tail)) := by
      simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at lowered
      exact lowered.symm
    rw [shape] at targetAt
    exact export_tail_site p.setting p.shape p.bifs targetAt (.refl runtime lifted t) fetched valuesRead
      (LiftSsaExt.ExportCallSite.imported _ reads) rfl clear targetClear (same_module p) p.agree p.notStuck
  | Apply ma fa =>
    obtain ⟨rfl, rfl⟩ := names
    have grown := apply_tail_values p.found opcode16 a0 a1 imported dispatch p.site.active p.site.prefixAt
    obtain ⟨-, -, -, valuesFit⟩ := LiftB0Test.dispatch_bounds p.site p.site.lifted.rows p.stopAt p.within dispatch
    let cursor : LiftB0Apply.ApplyTailCursor folded lifted (s := s) (t := t) p.site :=
      { external := linkExternal real.link
        funIndex := real.funTable
        projected := p.setting.links
        uniqueFunctionIds := uniqueIds core real
        fits := p.site.lifted.rows
        valuesFit := by omega
        ins := p.ins
        arity := n
        importIndex := i
        m := ma
        f := fa
        bytecode := p.found
        opcode := opcode16
        arityArg := a0
        importArg := a1
        imported := imported
        byte := byte
        sourceAt := fetched
        stop := p.stop
        stopAt := p.stopAt
        within := p.within
        xBank := bank }
    obtain ⟨ready, modOp, funOp, operands, values', prelude, targetAt, sourceRead, targetRead, mRead, fRead,
      module⟩ := cursor.placed (runtime := runtime) p.notStuck
    exact export_tail_site p.setting p.shape p.bifs targetAt prelude fetched sourceRead
      (LiftSsaExt.ExportCallSite.applied _ _ _ mRead fRead targetRead) rfl clear targetClear
      ((same_module p).trans module.symm) p.agree p.notStuck
  | Direct id =>
    obtain ⟨g, spc, tpc, calleeAt, boxed, -, -, gMod, gFun, notApply, sourceExport, targetExport, entered⟩ :=
      exported_callee p.setting p.shape p.bifs names
    obtain ⟨tail, lowered, targetAt⟩ := tail_row p opcode16 a0 a1 dispatch readArgs imported
      (target := .Direct id) rfl
    change LiftSsaExt.termBlock _ _ _ (.TailCallDirect id ids) _ = some tail at lowered
    simp only [LiftSsaExt.termBlock, LiftSsaExt.term, Option.map_eq_some_iff] at lowered
    obtain ⟨ft, lowerTerm, rfl⟩ := lowered
    rw [← width] at notApply sourceExport targetExport
    have linked : LinkedCall runtime lifted t m f tpc values .tail ft := by
      have here := linked_term (mode := .tail) p gMod gFun reads notApply targetExport
      rcases term_tailCallDirect_boxed (link := CoreToFullSsa.programLink core real.funTable) calleeAt boxed
        lowerTerm with ⟨same, rfl⟩ | ⟨other, rfl⟩
      · rwa [directTerm, if_pos same] at here
      · rwa [directTerm, if_neg other] at here
    exact linked_tail_site targetAt fetched valuesRead notApply sourceExport linked (entered values width) p.agree

end Private

/-- An external call whose steps are simulated is a continuing site. -/
theorem external_continues (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 7 ∨ op = 8 ∨ op = 78) (simulated : Simulated runtime core folded lifted s t) :
    ContinuingSite runtime folded lifted core s t := by
  obtain ⟨n, i, m, f, values, -, -, -, -, -, shape, -⟩ := external_call p listed
  refine .matched p.fetched (fun o a d g same => ?_) simulated.1
  rw [shape] at same
  cases same

end Sites

/-! ## By opcode -/

/-- **`call_ext`** (7). -/
theorem call_ext_sites : ImageSites 7 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _
  exact ⟨none, external_continues p (.inl rfl) (call_ext_site p)⟩

theorem call_ext_stops : ImageStops 7 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exact (call_ext_site p).2 noNext

end BeamcProofs.Top.LiftExternalCallSites
