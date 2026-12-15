import BeamcProofs.Sim.BeamToSsa.LiftLiteral
import BeamcProofs.Sim.BeamToSsa.LiftLiteralArena

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.RebaseLiterals (RebasedInstr)
open BeamcProofs.Opt.Escape (loop_success)

theorem with_registers_relocated {base delta : U32} {source shifted : FnLift}
    (paired : RelatedStates base delta source shifted) (regs : alloc.vec.Vec (Option ssa.ValId)) :
    RelatedStates base delta { source with regs } { shifted with regs } :=
  ⟨paired.originalBase, paired.shiftedBase,
    congrArg (fun s : FnLift => { s with regs }) paired.fields, paired.blockCount, paired.blocks⟩

def RelocatingStep (base delta : U32) (left right : FnLift → LiftResult α) : Prop :=
  ∀ {source shifted after movedAfter : FnLift} {value movedValue : α},
    RelatedStates base delta source shifted →
    left source = ok (.Ok value, after) → right shifted = ok (.Ok movedValue, movedAfter) →
    movedValue = value ∧ RelatedStates base delta after movedAfter

theorem relocating_continue {base delta : U32}
    {left right : FnLift → LiftResult α} {next movedNext : α → FnLift → LiftResult β}
    (first : RelocatingStep base delta left right)
    (rest : ∀ value, RelocatingStep base delta (next value) (movedNext value)) :
    RelocatingStep base delta (fun s => continueLift (left s) next)
      (fun s => continueLift (right s) movedNext) := by
  intro source shifted after movedAfter value movedValue paired run movedRun
  obtain ⟨_, _, one, continued⟩ := lift_continue_success run
  obtain ⟨_, _, other, movedContinued⟩ := lift_continue_success movedRun
  obtain ⟨rfl, paired⟩ := first paired one other
  exact rest _ paired continued movedContinued

theorem relocating_bind {base delta : U32} (read : Result α)
    {left right : α → FnLift → LiftResult β}
    (paired : ∀ value, RelocatingStep base delta (left value) (right value)) :
    RelocatingStep base delta (fun s => do let value ← read; left value s)
      (fun s => do let value ← read; right value s) := by
  intro source shifted after movedAfter value movedValue related run movedRun
  obtain ⟨arg, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [indexed, bind_ok] at movedRun
  exact paired arg related run movedRun

private theorem relocating_if {base delta : U32} (condition : Prop) [Decidable condition]
    {yes movedYes no movedNo : FnLift → LiftResult α}
    (taken : RelocatingStep base delta yes movedYes)
    (skipped : RelocatingStep base delta no movedNo) :
    RelocatingStep base delta (fun s => if condition then yes s else no s)
      (fun s => if condition then movedYes s else movedNo s) := by
  by_cases test : condition
  · simpa only [ite_eq_left test] using taken
  · simpa only [ite_eq_right test] using skipped

def checkedStep (read : Result (core.result.Result α CompileError)) (state : FnLift) :
    LiftResult α := do
  let status ← read
  ok (status, state)

theorem relocating_checked {base delta : U32}
    {left right : FnLift → Result (core.result.Result α CompileError)}
    (same : ∀ {source shifted a b}, RelatedStates base delta source shifted →
      left source = ok (.Ok a) → right shifted = ok (.Ok b) → b = a) :
    RelocatingStep base delta (fun s => checkedStep (left s) s) (fun s => checkedStep (right s) s) := by
  intro source shifted after movedAfter value movedValue paired run movedRun
  simp only [checkedStep] at run movedRun
  obtain ⟨status, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedStatus, movedRead, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact ⟨same paired read movedRead, paired⟩

theorem relocating_state {base delta : U32} {left right : FnLift → Result FnLift}
    {next movedNext : FnLift → LiftResult α}
    (first : ∀ {source shifted after movedAfter}, RelatedStates base delta source shifted →
      left source = ok after → right shifted = ok movedAfter → RelatedStates base delta after movedAfter)
    (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun state => Std.bind (left state) next)
      (fun state => Std.bind (right state) movedNext) := by
  intro _ _ _ _ _ _ paired run movedRun
  obtain ⟨_, leftRun, continued⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rightRun, movedContinued⟩ := (bind_eq_ok _ _ _).mp movedRun
  exact rest (first paired leftRun rightRun) continued movedContinued

theorem relocating_fresh {base delta : U32} {fresh : FnLift → Result (α × FnLift)}
    {next movedNext : α → FnLift → LiftResult β}
    (introduce : ∀ {source shifted after movedAfter id movedId}, RelatedStates base delta source shifted →
      fresh source = ok (id, after) → fresh shifted = ok (movedId, movedAfter) →
      movedId = id ∧ RelatedStates base delta after movedAfter)
    (rest : ∀ id, RelocatingStep base delta (next id) (movedNext id)) :
    RelocatingStep base delta (fun state => do let (id, ready) ← fresh state; next id ready)
      (fun state => do let (id, ready) ← fresh state; movedNext id ready) := by
  intro _ _ _ _ _ _ paired run movedRun
  obtain ⟨⟨_, _⟩, added, continued⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedAdded, movedContinued⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := introduce paired added movedAdded
  exact rest _ paired continued movedContinued

theorem done_step_relocates {base delta : U32} (result : α) :
    RelocatingStep base delta (fun s => ok (.Ok result, s)) (fun s => ok (.Ok result, s)) := by
  intro source shifted after movedAfter value movedValue paired run movedRun
  obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact ⟨core.result.Result.Ok.inj (second.symm.trans first), paired⟩

theorem checked_eq_relocates {base delta : U32}
    {left right : FnLift → Result (core.result.Result α CompileError)}
    (same : ∀ {source shifted}, RelatedStates base delta source shifted → left source = right shifted) :
    RelocatingStep base delta (fun s => checkedStep (left s) s) (fun s => checkedStep (right s) s) :=
  relocating_checked (left := left) (right := right) (by
    intro _ _ _ _ paired run movedRun
    rw [← same paired] at movedRun
    exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run)))

theorem prim0_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId}
    (paired : RelatedStates base delta source shifted)
    (run : FnLift.prim0 source op args edge = ok after)
    (movedRun : FnLift.prim0 shifted op args edge = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  unfold FnLift.prim0 at run movedRun
  obtain ⟨ins, built, emitted⟩ := (bind_eq_ok _ _ _).mp run
  rw [built, bind_ok] at movedRun
  have shape : ins = .Prim (alloc.vec.Vec.new ssa.ValId) op args edge :=
    (Result.ok_injective built).symm
  subst ins
  exact emit_relocated paired (by rfl) emitted movedRun

theorem relocating_read {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (arg : beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.read s input arg index)
      (fun s => FnLift.read s shiftedInput arg index) :=
  by
    intro source shifted after movedAfter value movedValue paired run movedRun
    exact read_relocated paired sameContext (prepared source) run movedRun

theorem relocating_read_list {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (args : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.read_list s input args index)
      (fun s => FnLift.read_list s shiftedInput args index) :=
  by
    intro source shifted after movedAfter value movedValue paired run movedRun
    exact read_list_relocated paired sameContext (prepared source) run movedRun

theorem relocating_write {base delta : U32} {input shiftedInput : LiftInput}
    (arg : beam.BeamArg) (dst : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.write s input arg dst index)
      (fun s => FnLift.write s shiftedInput arg dst index) := by
  intro _ _ _ _ value movedValue paired run movedRun
  cases value
  cases movedValue
  exact ⟨rfl, write_register_relocated paired run movedRun⟩

theorem relocating_fail {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.fail_edge s input arg index)
      (fun s => FnLift.fail_edge s shiftedInput arg index) :=
  by
    intro _ _ _ _ _ _ paired run movedRun
    exact fail_edge_relocated paired sameCode run movedRun

private theorem global_atom_eq (source shifted : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (arg : beam.BeamArg) (index : Usize) :
    FnLift.global_atom source input arg index = FnLift.global_atom shifted shiftedInput arg index := by
  cases arg <;> simp only [FnLift.global_atom, FnLift.err, sameCode, sameContext]

/-- The enlarged input keeps the complete prepared arena at the original
indices. A record reference may read both children of a prepared tuple. -/
structure DataPoolRelocation (input shiftedInput : LiftInput) (base : U32) : Prop where
  suffix : ∃ rest, shiftedInput.lits.val = input.lits.val ++ rest
  baseEq : base.val = input.lits.val.length
  children : LiftLiteralArena.ChildrenWithin input.lits.val

private theorem record_ref_relocated (source shifted : FnLift) {input shiftedInput : LiftInput}
    {base : U32} (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ k root, FnLift.lit_root source input k = ok root → root.val < base.val)
    (arg : beam.BeamArg) (index : Usize) {reference movedReference : ssa.RecordRef}
    (run : FnLift.record_ref source input arg index = ok (.Ok reference))
    (movedRun : FnLift.record_ref shifted shiftedInput arg index = ok (.Ok movedReference)) :
    movedReference = reference := by
  cases arg <;> simp only [FnLift.record_ref, FnLift.err, sameCode, sameContext] at run movedRun
  all_goals try exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run))
  case LiteralRef i =>
    obtain ⟨extra, prefixEq⟩ := pool.suffix
    have sameRoot : FnLift.lit_root shifted shiftedInput i = FnLift.lit_root source input i := by
      simp only [FnLift.lit_root, sameContext]
    rw [sameRoot] at movedRun
    obtain ⟨root, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [resolved, bind_ok] at movedRun
    have inside := pool.baseEq ▸ prepared i root resolved
    rw [prepared_literal_lookup source shifted input shiftedInput prefixEq inside] at movedRun
    obtain ⟨node, lookedUp, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [lookedUp, bind_ok] at movedRun
    cases node <;> try exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run))
    case Tuple fields =>
      have inSlice : UScalar.cast .Usize root < input.lits.len := by
        simpa only [UScalar.lt_equiv, BeamcProofs.Ssa.cast_usize, Slice.len_val] using inside
      have found : input.lits.val[root.val]? = some (.Tuple fields) := by
        simp only [FnLift.lit, lift, bind_ok, inSlice, ite_true, Slice.index_usize,
          Slice.getElem?_Usize_eq, BeamcProofs.Ssa.cast_usize] at lookedUp
        have atRoot := List.getElem?_eq_getElem inside
        rw [atRoot] at lookedUp
        exact atRoot.trans (congrArg some (Result.ok_injective lookedUp))
      have child {position : Usize} {id : U32}
          (atIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) fields position = ok id) :
          id.val < input.lits.val.length := by
        obtain ⟨within, value⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atIndex
        exact pool.children _ (List.mem_of_getElem? found) _
          (value ▸ List.getElem_mem within)
      by_cases two : fields.len = 2#usize
      · simp only [ite_eq_left two] at run movedRun
        obtain ⟨first, firstAt, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [firstAt, bind_ok, prepared_literal_lookup source shifted input shiftedInput prefixEq (child firstAt)] at movedRun
        obtain ⟨modAtom, loaded, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [loaded, bind_ok] at movedRun
        obtain ⟨second, secondAt, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [secondAt, bind_ok, prepared_literal_lookup source shifted input shiftedInput prefixEq (child secondAt)] at movedRun
        exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run))
      · simp only [ite_eq_right two] at run movedRun
        exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run))

def oneValue (value : ssa.ValId) : alloc.vec.Vec ssa.ValId :=
  alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [value]))

def twoValues (first second : ssa.ValId) : alloc.vec.Vec ssa.ValId :=
  alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize [first, second]))

def writeOperand (state : FnLift) (input : LiftInput) (dest : beam.BeamArg)
    (value : ssa.ValId) (index : Usize) : LiftResult Unit :=
  continueLift (FnLift.write state input dest value index) fun _ done => ok (.Ok (), done)

theorem write_operand_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (dest : beam.BeamArg) (value : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => writeOperand s input dest value index)
      (fun s => writeOperand s shiftedInput dest value index) :=
  relocating_continue (relocating_write dest value index) (fun _ => done_step_relocates ())

def writeResult (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (destination : Usize) (value : ssa.ValId) (index : Usize) : LiftResult Unit := do
  let dest ← Slice.index_usize args destination
  writeOperand state input dest value index

private theorem write_result_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (args : Slice beam.BeamArg) (destination : Usize) (value : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => writeResult s input args destination value index)
      (fun s => writeResult s shiftedInput args destination value index) :=
  relocating_bind _ fun dest => write_operand_relocates dest value index

def primitiveWrite (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (destination : Usize) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (edge : Option ssa.BlockId) (index : Usize) : LiftResult Unit := do
  let (dst, emitted) ← FnLift.prim1 state op args .Term edge
  writeResult emitted input operands destination dst index

theorem primitive_write_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (destination : Usize) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (index : Usize) :
    RelocatingStep base delta (fun s => primitiveWrite s input operands destination op args edge index)
      (fun s => primitiveWrite s shiftedInput operands destination op args edge index) := by
  intro _ _ _ _ _ _ paired run movedRun
  unfold primitiveWrite at run movedRun
  obtain ⟨⟨_, _⟩, emitted, written⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedEmitted, movedWritten⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := prim1_relocated paired emitted movedEmitted
  exact write_result_relocates operands destination _ index paired written movedWritten

def constructWrite (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (destination : Usize) (build : ssa.ValId → Result ssa.SsaInstr) (index : Usize) : LiftResult Unit := do
  let (dst, ready) ← FnLift.new_val state .Term
  let ins ← build dst
  let emitted ← FnLift.emit ready ins
  writeResult emitted input operands destination dst index

theorem construct_write_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (destination : Usize) (build : ssa.ValId → Result ssa.SsaInstr)
    (unchanged : ∀ {dst ins}, build dst = ok ins → RebasedInstr base delta ins ins) (index : Usize) :
    RelocatingStep base delta (fun s => constructWrite s input operands destination build index)
      (fun s => constructWrite s shiftedInput operands destination build index) := by
  intro _ _ _ _ _ _ paired run movedRun
  unfold constructWrite at run movedRun
  obtain ⟨⟨_, _⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedAllocated, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := new_value_relocated paired allocated movedAllocated
  obtain ⟨ins, built, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair, built, bind_ok] at movedRun
  obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedEmitted, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  exact write_result_relocates operands destination _ index
    (emit_relocated paired (unchanged built) emitted movedEmitted) run movedRun

private theorem result_primitive_rebased {base delta : U32} {dst : ssa.ValId} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (built : ssa.lift.result_primitive dst op args edge = ok ins) : RebasedInstr base delta ins ins := by
  unfold ssa.lift.result_primitive at built
  obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain rfl := Result.ok_injective built
  rfl

private def mapPut (input : LiftInput) (operands : Slice beam.BeamArg)
    (exact : Bool) (index : Usize) (state : FnLift) : LiftResult Unit := do
  let container ← Slice.index_usize operands 1#usize
  continueLift (FnLift.read state input container index) fun map ready => do
    let entries ← Slice.index_usize operands 4#usize
    let list ← BeamcCore.Lift.ssa.lift.list_of entries
    continueLift (FnLift.read_list ready input list index) fun values ready => do
      let args ← alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone
        (LiftGuard.singletonArgument map) values.deref
      let failure ← Slice.index_usize operands 0#usize
      continueLift (FnLift.fail_edge ready input failure index) fun edge ready =>
        constructWrite ready input operands 2#usize
          (fun dst => ssa.lift.map_put_instr dst args edge exact) index

private theorem map_put_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (exact : Bool) (index : Usize) :
    RelocatingStep base delta (mapPut input operands exact index) (mapPut shiftedInput operands exact index) := by
  unfold mapPut
  apply relocating_bind; intro container
  apply relocating_continue (relocating_read sameContext prepared container index); intro map
  apply relocating_bind; intro entries
  apply relocating_bind; intro list
  apply relocating_continue (relocating_read_list sameContext prepared list index); intro values
  apply relocating_bind; intro args
  apply relocating_bind; intro failure
  apply relocating_continue (relocating_fail sameCode failure index); intro edge
  apply construct_write_relocates
  intro dst ins built
  cases exact <;> simp only [ssa.lift.map_put_instr, Bool.false_eq_true, ite_true, ite_false, bind_ok] at built <;>
    exact result_primitive_rebased built

private def recordFieldGet (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let container ← Slice.index_usize operands 1#usize
  continueLift (FnLift.read state input container index) fun record ready => do
    let recordArg ← Slice.index_usize operands 2#usize
    continueLift (checkedStep (FnLift.record_ref ready input recordArg index) ready) fun reference ready => do
      let fieldArg ← Slice.index_usize operands 3#usize
      continueLift (checkedStep (FnLift.global_atom ready input fieldArg index) ready) fun field ready => do
        let failure ← Slice.index_usize operands 0#usize
        continueLift (FnLift.fail_edge ready input failure index) fun edge ready =>
          primitiveWrite ready input operands 4#usize (.GetRecordField reference field)
            (LiftGuard.singletonArgument record) edge index

private theorem record_field_get_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (recordFieldGet input operands index) (recordFieldGet shiftedInput operands index) := by
  unfold recordFieldGet
  apply relocating_bind; intro container
  apply relocating_continue (relocating_read sameContext prepared container index); intro record
  apply relocating_bind; intro operand
  apply relocating_continue (relocating_checked
    (left := fun s => FnLift.record_ref s input operand index)
    (right := fun s => FnLift.record_ref s shiftedInput operand index) (by
      intro a b x y _ run movedRun
      exact record_ref_relocated a b sameCode sameContext pool (prepared a) operand index run movedRun))
  intro reference
  apply relocating_bind; intro fieldArg
  apply relocating_continue (relocating_checked
    (left := fun s => FnLift.global_atom s input fieldArg index)
    (right := fun s => FnLift.global_atom s shiftedInput fieldArg index) (by
      intro a b x y _ run movedRun
      rw [← global_atom_eq a b sameCode sameContext fieldArg index] at movedRun
      exact core.result.Result.Ok.inj (Result.ok_injective (movedRun.symm.trans run))))
  intro field
  apply relocating_bind; intro failure
  apply relocating_continue (relocating_fail sameCode failure index); intro edge
  exact primitive_write_relocates operands 4#usize (.GetRecordField reference field) _ edge index

private theorem lift_record_field_get_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (state : FnLift) (index : Usize) :
    FnLift.lift_map_or_record state input operands 191#u16 index = recordFieldGet input operands index state := by
  unfold FnLift.lift_map_or_record
  beamc_lift_reduce_head
  simp only [recordFieldGet, checkedStep, primitiveWrite, writeResult, continueLift,
    LiftGuard.singletonArgument, Std.bind_assoc, bind_ok, lift]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem lift_map_put_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (state : FnLift) (index : Usize) (exact : Bool) :
    FnLift.lift_map_or_record state input operands (if exact then 155#u16 else 154#u16) index =
      mapPut input operands exact index state := by
  cases exact <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    unfold FnLift.lift_map_or_record <;> beamc_lift_reduce_head <;>
    simp only [mapPut, constructWrite, writeResult, continueLift, LiftGuard.singletonArgument,
      bind_ok, lift, alloc.boxed.Box.new_uninit, alloc.boxed.BoxMaybeUninit.write,
      beamc_core.beam.opcodes.OP_PUT_MAP_EXACT]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private def loopBranch (first : LiftResult α)
    (advanced : α → FnLift → Result (ControlFlow cursor output))
    (failed : core.result.Result β CompileError → FnLift → output) :
    Result (ControlFlow cursor output) := do
  let (status, state) ← first
  let flow ← core.result.Result.Insts.CoreOpsTry.branch status
  match flow with
  | .Continue value => advanced value state
  | .Break residual =>
    let failure ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      β (core.convert.FromSame CompileError) residual
    ok (.done (failed failure state))

private theorem loop_branch_step {first : LiftResult α}
    {advanced : α → FnLift → Result (ControlFlow cursor output)}
    {failed : core.result.Result β CompileError → FnLift → output}
    {flow : ControlFlow cursor output} (run : loopBranch first advanced failed = ok flow) :
    (∃ value state, first = ok (.Ok value, state) ∧ advanced value state = ok flow) ∨
    (∃ error state, flow = .done (failed (.Err error) state)) := by
  unfold loopBranch at run
  obtain ⟨⟨status, state⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Ok value =>
    exact .inl ⟨value, state, read, by
      simpa only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run⟩
  | Err error =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    change Std.bind (Std.bind (ok (core.convert.FromSame.from error))
      (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (failed e state))) = ok flow at run
    rw [bind_ok, bind_ok] at run
    exact .inr ⟨_, state, (Result.ok_injective run).symm⟩

private abbrev DataCursor (κ : Type) := FnLift × alloc.vec.Vec κ × alloc.vec.Vec ssa.ValId × Usize
private abbrev KeyOutput (κ : Type) := core.result.Result Unit CompileError × FnLift × alloc.vec.Vec κ × alloc.vec.Vec ssa.ValId

private def appendKey (key : κ) (keys : alloc.vec.Vec κ) (dsts : alloc.vec.Vec ssa.ValId)
    (k : Usize) (state : FnLift) : Result (ControlFlow (DataCursor κ) (KeyOutput κ)) := do
  let keys ← alloc.vec.Vec.push keys key
  let (dst, ready) ← FnLift.new_val state .Term
  let dsts ← alloc.vec.Vec.push dsts dst
  let next ← k + 2#usize
  ok (.cont (ready, keys, dsts, next))

private def keyLoopBody (read : beam.BeamArg → FnLift → LiftResult κ) (entries : Slice beam.BeamArg)
    (cursor : DataCursor κ) : Result (ControlFlow (DataCursor κ) (KeyOutput κ)) := do
  let (state, keys, dsts, k) := cursor
  let next ← k + 1#usize
  if next < entries.len then
    let arg ← Slice.index_usize entries k
    loopBranch (read arg state) (fun key ready => appendKey key keys dsts k ready)
      (fun error failed => (error, failed, keys, dsts))
  else
    ok (.done (.Ok (), state, keys, dsts))

private theorem append_key_parts {κ : Type} {key : κ} {keys : alloc.vec.Vec κ}
    {dsts : alloc.vec.Vec ssa.ValId} {state : FnLift} {k : Usize} {flow : ControlFlow (DataCursor κ) (KeyOutput κ)}
    (run : appendKey key keys dsts k state = ok flow) :
    ∃ appended dst allocated assigned next,
      alloc.vec.Vec.push keys key = ok appended ∧ FnLift.new_val state .Term = ok (dst, allocated) ∧
      alloc.vec.Vec.push dsts dst = ok assigned ∧ k + 2#usize = ok next ∧
      flow = .cont (allocated, appended, assigned, next) := by
  unfold appendKey at run
  obtain ⟨appended, adding, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨dst, allocated⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨assigned, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨next, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨appended, dst, allocated, assigned, next, adding, created, pushed, advanced, (Result.ok_injective run).symm⟩

private theorem key_loop_relocated {κ : Type} {base delta : U32} {source shifted after movedAfter : FnLift}
    {read movedRead : beam.BeamArg → FnLift → LiftResult κ} {outKeys movedKeys : alloc.vec.Vec κ}
    {outDsts movedDsts : alloc.vec.Vec ssa.ValId}
    (readRelated : ∀ arg, RelocatingStep base delta (read arg) (movedRead arg))
    (entries : Slice beam.BeamArg) (initial : alloc.vec.Vec κ) (dsts : alloc.vec.Vec ssa.ValId)
    (paired : RelatedStates base delta source shifted)
    (run : loop (keyLoopBody read entries) (source, initial, dsts, 0#usize) =
      ok (.Ok (), after, outKeys, outDsts))
    (movedRun : loop (keyLoopBody movedRead entries) (shifted, initial, dsts, 0#usize) =
      ok (.Ok (), movedAfter, movedKeys, movedDsts)) :
    movedKeys = outKeys ∧ movedDsts = outDsts ∧ RelatedStates base delta after movedAfter := by
  let inv (cursor : DataCursor κ) :=
    ∃ moved, RelatedStates base delta cursor.1 moved ∧
      loop (keyLoopBody movedRead entries) (moved, cursor.2) = ok (.Ok (), movedAfter, movedKeys, movedDsts)
  let post (out : KeyOutput κ) := out.1 = .Ok () →
    movedKeys = out.2.2.1 ∧ movedDsts = out.2.2.2 ∧ RelatedStates base delta out.2.1 movedAfter
  refine loop_success (keyLoopBody read entries) inv post ?_ ?_ _ _
    ⟨shifted, paired, movedRun⟩ run rfl
  · rintro ⟨state, keys, dsts, k⟩ next ⟨moved, related, other⟩ step
    change loop (keyLoopBody movedRead entries) (moved, keys, dsts, k) = _ at other
    rw [loop.eq_1] at other
    obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
    dsimp only [keyLoopBody] at step movedStep
    obtain ⟨j, successor, step⟩ := (bind_eq_ok _ _ _).mp step
    change Std.bind (k + 1#usize) _ = _ at movedStep
    rw [successor, bind_ok] at movedStep
    by_cases inside : j < entries.len
    · simp only [ite_eq_left inside] at step movedStep
      obtain ⟨arg, readArg, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [readArg, bind_ok] at movedStep
      rcases loop_branch_step step with ⟨_, _, readKey, append⟩ | ⟨_, _, impossible⟩
      · rcases loop_branch_step movedStep with ⟨_, _, movedReadKey, movedAppend⟩ | ⟨_, _, failed⟩
        · obtain ⟨rfl, related⟩ := readRelated arg related readKey movedReadKey
          obtain ⟨_, _, _, _, _, key, allocated, written, advanced, shape⟩ := append_key_parts append
          obtain ⟨_, _, _, _, _, movedKey, movedAllocated, movedWritten, movedAdvanced, movedShape⟩ :=
            append_key_parts movedAppend
          obtain rfl := Result.ok_injective (key.symm.trans movedKey)
          obtain ⟨rfl, related⟩ := new_value_relocated related allocated movedAllocated
          obtain rfl := Result.ok_injective (written.symm.trans movedWritten)
          obtain rfl := Result.ok_injective (advanced.symm.trans movedAdvanced)
          cases shape
          rw [movedShape] at other
          exact ⟨_, related, other⟩
        · rw [failed] at other
          cases Result.ok_injective other
      · cases impossible
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨state, keys, dsts, k⟩ output ⟨moved, related, other⟩ step success
    dsimp only [keyLoopBody] at step
    obtain ⟨j, successor, step⟩ := (bind_eq_ok _ _ _).mp step
    by_cases inside : j < entries.len
    · rw [ite_eq_left inside] at step
      obtain ⟨arg, readArg, step⟩ := (bind_eq_ok _ _ _).mp step
      rcases loop_branch_step step with ⟨_, _, _, append⟩ | ⟨_, _, failed⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, impossible⟩ := append_key_parts append
        cases impossible
      · cases failed
        cases success
    · rw [ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      change loop (keyLoopBody movedRead entries) (moved, keys, dsts, k) = _ at other
      have finished : keyLoopBody movedRead entries (moved, keys, dsts, k) =
          ok (.done (.Ok (), moved, keys, dsts)) := by
        change Std.bind (k + 1#usize) _ = _
        rw [successor, bind_ok, ite_eq_right inside]
      rw [loop.eq_1, finished, bind_ok] at other
      obtain ⟨_, rfl, rfl, rfl⟩ := Result.ok_injective other
      exact ⟨rfl, rfl, related⟩

private theorem read_map_keys_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys dsts : alloc.vec.Vec ssa.ValId) (index : Usize) :
    FnLift.read_map_keys state input entries keys dsts index =
      loop (keyLoopBody (fun arg s => FnLift.read s input arg index) entries) (state, keys, dsts, 0#usize) := by
  unfold FnLift.read_map_keys FnLift.read_map_keys_loop
  apply congrArg (fun body => loop body (state, keys, dsts, 0#usize))
  funext ⟨s, keys, dsts, k⟩
  cases input
  simp only [FnLift.read_map_keys_loop.body, keyLoopBody, loopBranch, appendKey]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem read_record_keys_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (index : Usize) :
    FnLift.read_record_keys state input entries keys dsts index =
      loop (keyLoopBody (fun arg s => checkedStep (FnLift.global_atom s input arg index) s) entries)
        (state, keys, dsts, 0#usize) := by
  unfold FnLift.read_record_keys FnLift.read_record_keys_loop
  apply congrArg (fun body => loop body (state, keys, dsts, 0#usize))
  funext ⟨s, keys, dsts, k⟩
  cases input
  simp only [FnLift.read_record_keys_loop.body, keyLoopBody, loopBranch, checkedStep, appendKey,
    Std.bind_assoc, bind_ok]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private def writeLoopBody (input : LiftInput) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (index : Usize) (cursor : FnLift × Usize) :=
  FnLift.write_element_dsts_loop.body input.atoms input.extra input.m input.mc input.lits
    entries dsts index cursor.1 cursor.2

private theorem write_loop_parts {state : FnLift} {input : LiftInput} {entries : Slice beam.BeamArg}
    {dsts : Slice ssa.ValId} {index k : Usize}
    {flow : ControlFlow (FnLift × Usize) (core.result.Result Unit CompileError × FnLift)}
    (run : writeLoopBody input entries dsts index (state, k) = ok flow) :
    (∃ dest value after next, k < dsts.len ∧
      (do let i ← 2#usize * k; let i ← i + 1#usize; Slice.index_usize entries i) = ok dest ∧
      Slice.index_usize dsts k = ok value ∧ FnLift.write state input dest value index = ok (.Ok (), after) ∧
      k + 1#usize = ok next ∧ flow = .cont (after, next)) ∨
    (¬ k < dsts.len ∧ flow = .done (.Ok (), state)) ∨
    (∃ error after, flow = .done (.Err error, after)) := by
  simp only [writeLoopBody, FnLift.write_element_dsts_loop.body] at run
  by_cases inside : k < dsts.len
  · rw [ite_eq_left inside] at run
    obtain ⟨i, scaled, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨p, offset, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨dest, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨value, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨status, after⟩, written, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Ok result =>
      cases result
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨next, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
      exact .inl ⟨dest, value, after, next, inside, by rw [scaled, bind_ok, offset, bind_ok, decoded],
        indexed, written, advanced, (Result.ok_injective run).symm⟩
    | Err error =>
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      change Std.bind (Std.bind (ok (core.convert.FromSame.from error))
        (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, after))) = ok flow at run
      rw [bind_ok, bind_ok] at run
      exact .inr (.inr ⟨_, after, (Result.ok_injective run).symm⟩)
  · rw [ite_eq_right inside] at run
    exact .inr (.inl ⟨inside, (Result.ok_injective run).symm⟩)

/-- The element writeback follows both production loops with the same
destinations and the same SSA names. -/
theorem write_element_dsts_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {dsts : Slice ssa.ValId} {index : Usize}
    (paired : RelatedStates base delta source shifted)
    (run : FnLift.write_element_dsts source input entries dsts index = ok (.Ok (), after))
    (movedRun : FnLift.write_element_dsts shifted shiftedInput entries dsts index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  let left := writeLoopBody input entries dsts index
  let right := writeLoopBody shiftedInput entries dsts index
  let inv (cursor : FnLift × Usize) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop right (moved, cursor.2) = ok (.Ok (), movedAfter)
  let post (out : core.result.Result Unit CompileError × FnLift) := out.1 = .Ok () →
    RelatedStates base delta out.2 movedAfter
  change loop left (source, 0#usize) = _ at run
  change loop right (shifted, 0#usize) = _ at movedRun
  refine loop_success left inv post ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run rfl
  · rintro ⟨state, k⟩ next ⟨moved, paired, other⟩ step
    change writeLoopBody input entries dsts index (state, k) = _ at step
    rcases write_loop_parts step with ⟨_, _, _, _, inside, arg, val, written, advance, shape⟩ |
      ⟨_, impossible⟩ | ⟨_, _, impossible⟩
    · change loop right (moved, k) = _ at other
      rw [loop.eq_1] at other
      obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
      change writeLoopBody shiftedInput entries dsts index (moved, k) = _ at movedStep
      rcases write_loop_parts movedStep with
        ⟨_, _, _, _, _, movedArg, movedVal, movedWritten, movedAdvance, movedShape⟩ |
        ⟨outside, _⟩ | ⟨_, _, failed⟩
      · obtain rfl := Result.ok_injective (arg.symm.trans movedArg)
        obtain rfl := Result.ok_injective (val.symm.trans movedVal)
        obtain rfl := Result.ok_injective (advance.symm.trans movedAdvance)
        cases shape
        rw [movedShape] at other
        exact ⟨_, write_register_relocated paired written movedWritten, other⟩
      · exact (outside inside).elim
      · rw [failed] at other
        cases Result.ok_injective other
    · cases impossible
    · cases impossible
  · rintro ⟨state, k⟩ out ⟨moved, paired, other⟩ step success
    change writeLoopBody input entries dsts index (state, k) = _ at step
    rcases write_loop_parts step with ⟨_, _, _, _, _, _, _, _, _, impossible⟩ |
      ⟨outside, shape⟩ | ⟨_, _, failed⟩
    · cases impossible
    · obtain rfl := (ControlFlow.done.inj shape).symm
      change loop right (moved, k) = _ at other
      have stopped : right (moved, k) = ok (.done (.Ok (), moved)) := by
        simp only [right, writeLoopBody, FnLift.write_element_dsts_loop.body, ite_eq_right outside]
      rw [loop.eq_1, stopped, bind_ok] at other
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
      exact paired
    · cases failed
      cases success

private def bindKeys (read : Result (KeyOutput κ))
    (next : alloc.vec.Vec κ → alloc.vec.Vec ssa.ValId → FnLift → LiftResult Unit) : LiftResult Unit := do
  let (status, ready, keys, dsts) ← read
  continueLift (ok (status, ready)) (fun _ s => next keys dsts s)

private theorem bind_keys_success {read : Result (KeyOutput κ)}
    {next : alloc.vec.Vec κ → alloc.vec.Vec ssa.ValId → FnLift → LiftResult Unit} {after : FnLift}
    (run : bindKeys read next = ok (.Ok (), after)) :
    ∃ ready keys dsts, read = ok (.Ok (), ready, keys, dsts) ∧ next keys dsts ready = ok (.Ok (), after) := by
  unfold bindKeys at run
  obtain ⟨⟨status, ready, keys, dsts⟩, walked, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟩, _, checked, run⟩ := lift_continue_success run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective checked)
  exact ⟨ready, keys, dsts, walked, run⟩

private def finishElements (state : FnLift) (input : LiftInput) (operands entries : Slice beam.BeamArg)
    (op : ssa.PrimOp) (args dsts : alloc.vec.Vec ssa.ValId) (index : Usize) : LiftResult Unit := do
  let failure ← Slice.index_usize operands 0#usize
  let label ← BeamcCore.Lift.ssa.lift.label_of failure
  continueLift (FnLift.trampoline state input label index) fun edge ready => do
    let dstsCopy ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
    let emitted ← FnLift.emit ready (.Prim dstsCopy op args (some edge))
    FnLift.write_element_dsts emitted input entries dsts.deref index

private theorem finish_elements_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands entries : Slice beam.BeamArg)
    (op : ssa.PrimOp) (args dsts : alloc.vec.Vec ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => finishElements s input operands entries op args dsts index)
      (fun s => finishElements s shiftedInput operands entries op args dsts index) := by
  unfold finishElements
  apply relocating_bind; intro failure
  apply relocating_bind; intro label
  apply relocating_continue (left := fun s => FnLift.trampoline s input label index)
    (right := fun s => FnLift.trampoline s shiftedInput label index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact trampoline_relocated paired sameCode run movedRun
  intro edge
  apply relocating_bind
  intro destinations _ _ _ _ value movedValue paired run movedRun
  cases value
  cases movedValue
  obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedEmitted, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  exact ⟨rfl, write_element_dsts_relocated (emit_relocated paired (by rfl) emitted movedEmitted) run movedRun⟩

private def getElements (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (record : Bool) (state : FnLift) : LiftResult Unit := do
  let entriesArg ← Slice.index_usize operands 2#usize
  let entries ← BeamcCore.Lift.ssa.lift.list_of entriesArg
  let container ← Slice.index_usize operands 1#usize
  continueLift (FnLift.read state input container index) fun value ready =>
    if record then
      bindKeys (FnLift.read_record_keys ready input entries (alloc.vec.Vec.new U32)
        (alloc.vec.Vec.new ssa.ValId) index) fun keys dsts ready =>
          finishElements ready input operands entries (.GetRecordElements keys)
            (LiftGuard.singletonArgument value) dsts index
    else
      bindKeys (FnLift.read_map_keys ready input entries (LiftGuard.singletonArgument value)
        (alloc.vec.Vec.new ssa.ValId) index) fun args dsts ready =>
          finishElements ready input operands entries .MapGetElements args dsts index

private theorem get_elements_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) (record : Bool) :
    RelocatingStep base delta (getElements input operands index record)
      (getElements shiftedInput operands index record) := by
  unfold getElements
  apply relocating_bind; intro entriesArg
  apply relocating_bind; intro entries
  apply relocating_bind; intro container
  apply relocating_continue (relocating_read sameContext prepared container index); intro value
  cases record
  · intro state shifted after movedAfter result movedResult paired run movedRun
    cases result
    cases movedResult
    simp only [Bool.false_eq_true, ite_false] at run movedRun
    obtain ⟨_, _, _, keys, finished⟩ := bind_keys_success run
    obtain ⟨_, _, _, movedKeys, movedFinished⟩ := bind_keys_success movedRun
    rw [read_map_keys_eq] at keys movedKeys
    obtain ⟨rfl, rfl, paired⟩ := key_loop_relocated
      (fun arg => relocating_read sameContext prepared arg index) entries _ _ paired keys movedKeys
    exact finish_elements_relocates sameCode operands entries _ _ _ index paired finished movedFinished
  · intro state shifted after movedAfter result movedResult paired run movedRun
    cases result
    cases movedResult
    simp only [ite_true] at run movedRun
    obtain ⟨_, _, _, keys, finished⟩ := bind_keys_success run
    obtain ⟨_, _, _, movedKeys, movedFinished⟩ := bind_keys_success movedRun
    rw [read_record_keys_eq] at keys movedKeys
    have preserved (arg : beam.BeamArg) : RelocatingStep base delta
        (fun s => checkedStep (FnLift.global_atom s input arg index) s)
        (fun s => checkedStep (FnLift.global_atom s shiftedInput arg index) s) :=
      relocating_checked
        (left := fun s => FnLift.global_atom s input arg index)
        (right := fun s => FnLift.global_atom s shiftedInput arg index) (by
        intro a b x y _ got movedGot
        rw [← global_atom_eq a b sameCode sameContext arg index] at movedGot
        exact core.result.Result.Ok.inj (Result.ok_injective (movedGot.symm.trans got)))
    obtain ⟨rfl, rfl, paired⟩ := key_loop_relocated preserved entries _ _ paired keys movedKeys
    exact finish_elements_relocates sameCode operands entries _ _ _ index paired finished movedFinished

private abbrev FieldCursor := FnLift × alloc.vec.Vec ssa.ValId × alloc.vec.Vec U32 × Usize
private abbrev FieldOutput := core.result.Result (alloc.vec.Vec U32) CompileError × FnLift × alloc.vec.Vec ssa.ValId

private def fieldLoopBody (input : LiftInput) (entries : Slice beam.BeamArg)
    (size : Option U32) (index : Usize) (cursor : FieldCursor) :
    Result (ControlFlow FieldCursor FieldOutput) := do
  let (state, values, keys, k) := cursor
  let next ← k + 1#usize
  if next < entries.len then
    let field ← Slice.index_usize entries k
    loopBranch (checkedStep (FnLift.record_field_key state input field size index) state)
      (fun key ready => do
        let newKeys ← alloc.vec.Vec.push keys key
        let arg ← Slice.index_usize entries next
        loopBranch (FnLift.read ready input arg index)
          (fun value ready => do
            let newValues ← alloc.vec.Vec.push values value
            let n ← k + 2#usize
            ok (.cont (ready, newValues, newKeys, n)))
          (fun error failed => (error, failed, values)))
      (fun error failed => (error, failed, values))
  else
    ok (.done (.Ok keys, state, values))

private theorem record_fields_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (size : Option U32) (values : alloc.vec.Vec ssa.ValId) (index : Usize) :
    FnLift.read_record_fields state input entries size values index =
      loop (fieldLoopBody input entries size index) (state, values, alloc.vec.Vec.new U32, 0#usize) := by
  unfold FnLift.read_record_fields FnLift.read_record_fields_loop
  apply congrArg (fun body => loop body (state, values, alloc.vec.Vec.new U32, 0#usize))
  funext ⟨s, args, keys, k⟩
  cases input
  simp only [FnLift.read_record_fields_loop.body, fieldLoopBody, checkedStep, loopBranch, Std.bind_assoc, bind_ok]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem record_field_key_eq (state shifted : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (operand : beam.BeamArg) (size : Option U32) (index : Usize) :
    FnLift.record_field_key state input operand size index =
      FnLift.record_field_key shifted shiftedInput operand size index := by
  cases size with
  | none => exact global_atom_eq state shifted sameCode sameContext operand index
  | some size =>
    have sameArg : FnLift.uarg state input operand index = FnLift.uarg shifted shiftedInput operand index := by
      cases operand <;> simp only [FnLift.uarg, FnLift.err, sameCode]
    simp only [FnLift.record_field_key, sameArg, FnLift.err, sameCode]

/-- The field/value loop preserves the exact keys and SSA values for
both atom-keyed native records and indexed updates. -/
theorem read_record_fields_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {size : Option U32} {index : Usize}
    {initial values movedValues : alloc.vec.Vec ssa.ValId} {keys movedKeys : alloc.vec.Vec U32}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : FnLift.read_record_fields source input entries size initial index = ok (.Ok keys, after, values))
    (movedRun : FnLift.read_record_fields shifted shiftedInput entries size initial index =
      ok (.Ok movedKeys, movedAfter, movedValues)) :
    movedKeys = keys ∧ movedValues = values ∧ RelatedStates base delta after movedAfter := by
  rw [record_fields_eq] at run movedRun
  let left := fieldLoopBody input entries size index
  let right := fieldLoopBody shiftedInput entries size index
  let inv (cursor : FieldCursor) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop right (moved, cursor.2) = ok (.Ok movedKeys, movedAfter, movedValues)
  let post (out : FieldOutput) := ∀ ks, out.1 = .Ok ks →
    movedKeys = ks ∧ movedValues = out.2.2 ∧ RelatedStates base delta out.2.1 movedAfter
  refine loop_success left inv post ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run _ rfl
  · rintro ⟨state, values, keys, k⟩ next ⟨moved, paired, other⟩ step
    change loop right (moved, values, keys, k) = _ at other
    rw [loop.eq_1] at other
    obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
    dsimp only [left, right, fieldLoopBody] at step movedStep
    obtain ⟨j, added, step⟩ := (bind_eq_ok _ _ _).mp step
    change Std.bind (k + 1#usize) _ = _ at movedStep
    rw [added, bind_ok] at movedStep
    by_cases inside : j < entries.len
    · simp only [ite_eq_left inside] at step movedStep
      obtain ⟨field, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [selected, bind_ok] at movedStep
      rcases loop_branch_step step with ⟨_, _, fieldRead, more⟩ | ⟨_, _, failed⟩
      · rcases loop_branch_step movedStep with ⟨_, _, movedFieldRead, movedMore⟩ | ⟨_, _, failed⟩
        · simp only [checkedStep] at fieldRead movedFieldRead
          rw [← record_field_key_eq state moved sameCode sameContext field size index] at movedFieldRead
          obtain ⟨status, key, fieldRead⟩ := (bind_eq_ok _ _ _).mp fieldRead
          rw [key, bind_ok] at movedFieldRead
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fieldRead)
          obtain ⟨equal, rfl⟩ := Prod.mk.inj (Result.ok_injective movedFieldRead)
          obtain rfl := core.result.Result.Ok.inj equal
          obtain ⟨keys, pushed, more⟩ := (bind_eq_ok _ _ _).mp more
          simp only [pushed, bind_ok] at movedMore
          obtain ⟨arg, decoded, more⟩ := (bind_eq_ok _ _ _).mp more
          rw [decoded, bind_ok] at movedMore
          rcases loop_branch_step more with ⟨_, _, read, wrote⟩ | ⟨_, _, impossible⟩
          · rcases loop_branch_step movedMore with ⟨_, _, movedRead, movedWrote⟩ | ⟨_, _, failed⟩
            · obtain ⟨rfl, paired⟩ := read_relocated paired sameContext (prepared state) read movedRead
              obtain ⟨values, appended, wrote⟩ := (bind_eq_ok _ _ _).mp wrote
              simp only [appended, bind_ok] at movedWrote
              obtain ⟨next, advanced, wrote⟩ := (bind_eq_ok _ _ _).mp wrote
              rw [advanced, bind_ok] at movedWrote
              cases Result.ok_injective wrote
              rw [← Result.ok_injective movedWrote] at other
              exact ⟨_, paired, other⟩
            · rw [failed] at other
              cases Result.ok_injective other
          · cases impossible
        · rw [failed] at other
          cases Result.ok_injective other
      · cases failed
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨state, values, keys, k⟩ output ⟨moved, paired, other⟩ step ks success
    dsimp only [left, fieldLoopBody] at step
    obtain ⟨j, added, step⟩ := (bind_eq_ok _ _ _).mp step
    by_cases inside : j < entries.len
    · rw [ite_eq_left inside] at step
      obtain ⟨field, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      rcases loop_branch_step step with ⟨_, _, _, more⟩ | ⟨_, _, failed⟩
      · obtain ⟨_, _, more⟩ := (bind_eq_ok _ _ _).mp more
        obtain ⟨_, _, more⟩ := (bind_eq_ok _ _ _).mp more
        rcases loop_branch_step more with ⟨_, _, _, wrote⟩ | ⟨_, _, failed⟩
        · obtain ⟨_, _, wrote⟩ := (bind_eq_ok _ _ _).mp wrote
          obtain ⟨_, _, wrote⟩ := (bind_eq_ok _ _ _).mp wrote
          cases Result.ok_injective wrote
        · cases failed
          cases success
      · cases failed
        cases success
    · rw [ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      change loop right (moved, values, keys, k) = _ at other
      have stopped : right (moved, values, keys, k) = ok (.done (.Ok keys, moved, values)) := by
        change Std.bind (k + 1#usize) _ = _
        rw [added, bind_ok, ite_eq_right inside]
      rw [loop.eq_1, stopped, bind_ok] at other
      have equal := Prod.mk.inj (Result.ok_injective other)
      have rest := Prod.mk.inj equal.2
      exact ⟨(core.result.Result.Ok.inj equal.1).symm, rest.2.symm, rest.1 ▸ paired⟩

private def bindFields (read : Result FieldOutput)
    (next : alloc.vec.Vec U32 → alloc.vec.Vec ssa.ValId → FnLift → LiftResult Unit) : LiftResult Unit := do
  let (status, ready, values) ← read
  continueLift (ok (status, ready)) (fun keys s => next keys values s)

private theorem bind_fields_success {read : Result FieldOutput}
    {next : alloc.vec.Vec U32 → alloc.vec.Vec ssa.ValId → FnLift → LiftResult Unit} {after : FnLift}
    (run : bindFields read next = ok (.Ok (), after)) :
    ∃ ready keys values, read = ok (.Ok keys, ready, values) ∧ next keys values ready = ok (.Ok (), after) := by
  unfold bindFields at run
  obtain ⟨⟨status, ready, values⟩, visited, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨key, _, checked, run⟩ := lift_continue_success run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective checked)
  exact ⟨ready, key, values, visited, run⟩

private theorem relocating_fields {base delta : U32} {input shiftedInput : LiftInput}
    {next movedNext : alloc.vec.Vec U32 → alloc.vec.Vec ssa.ValId → FnLift → LiftResult Unit}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (size : Option U32) (initial : alloc.vec.Vec ssa.ValId) (index : Usize)
    (finish : ∀ keys values, RelocatingStep base delta (next keys values) (movedNext keys values)) :
    RelocatingStep base delta
      (fun s => bindFields (FnLift.read_record_fields s input entries size initial index) next)
      (fun s => bindFields (FnLift.read_record_fields s shiftedInput entries size initial index) movedNext) := by
  intro _ _ _ _ value movedValue paired run movedRun
  cases value
  cases movedValue
  obtain ⟨_, _, _, visited, finished⟩ := bind_fields_success run
  obtain ⟨_, _, _, movedVisited, movedFinished⟩ := bind_fields_success movedRun
  obtain ⟨rfl, rfl, paired⟩ :=
    read_record_fields_relocated paired sameCode sameContext prepared visited movedVisited
  exact finish _ _ paired finished movedFinished

private def isRecordCreation : beam.BeamArg → Bool
  | .Nil => true
  | _ => false

private def putRecordFields (state : FnLift) (input : LiftInput) (operands entries : Slice beam.BeamArg)
    (reference : ssa.RecordRef) (create : Bool) (initial : alloc.vec.Vec ssa.ValId)
    (index : Usize) : LiftResult Unit :=
  bindFields (FnLift.read_record_fields state input entries none initial index) fun keys values ready => do
    let failure ← Slice.index_usize operands 0#usize
    continueLift (FnLift.fail_edge ready input failure index) fun edge ready =>
      primitiveWrite ready input operands 3#usize (.PutRecord reference create keys) values edge index

private theorem put_record_fields_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands entries : Slice beam.BeamArg) (reference : ssa.RecordRef)
    (create : Bool) (initial : alloc.vec.Vec ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => putRecordFields s input operands entries reference create initial index)
      (fun s => putRecordFields s shiftedInput operands entries reference create initial index) := by
  unfold putRecordFields
  apply relocating_fields sameCode sameContext prepared
  intro keys values
  apply relocating_bind; intro failure
  apply relocating_continue (relocating_fail sameCode failure index); intro edge
  exact primitive_write_relocates operands 3#usize _ values edge index

private def putRecord (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let recordArg ← Slice.index_usize operands 1#usize
  continueLift (checkedStep (FnLift.record_ref state input recordArg index) state) fun reference ready => do
    let container ← Slice.index_usize operands 2#usize
    if isRecordCreation container then do
      -- OTP rejects a local creation of a record the module does not declare at load time.
      let allowed ← FnLift.creatable input reference recordArg
      if allowed then do
        let entriesArg ← Slice.index_usize operands 5#usize
        let entries ← BeamcCore.Lift.ssa.lift.list_of entriesArg
        putRecordFields ready input operands entries reference true (alloc.vec.Vec.new ssa.ValId) index
      else do
        let error ← FnLift.err ready input
          (toStr "native record creation of an undeclared local record") index
        ok (.Err error, ready)
    else do
      let entriesArg ← Slice.index_usize operands 5#usize
      let entries ← BeamcCore.Lift.ssa.lift.list_of entriesArg
      continueLift (FnLift.read ready input container index) fun value ready => do
        let args ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) value
        putRecordFields ready input operands entries reference false args index

private theorem put_record_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (putRecord input operands index) (putRecord shiftedInput operands index) := by
  unfold putRecord
  apply relocating_bind; intro operand
  apply relocating_continue (relocating_checked
    (left := fun s => FnLift.record_ref s input operand index)
    (right := fun s => FnLift.record_ref s shiftedInput operand index) (by
      intro a b x y _ run movedRun
      exact record_ref_relocated a b sameCode sameContext pool (prepared a) operand index run movedRun))
  intro reference
  apply relocating_bind; intro container
  apply relocating_if (isRecordCreation container = true)
  · have sameCreatable : FnLift.creatable shiftedInput reference operand =
        FnLift.creatable input reference operand := by
      simp only [FnLift.creatable, sameCode]
    rw [sameCreatable]
    apply relocating_bind; intro allowed
    apply relocating_if (allowed = true)
    · apply relocating_bind; intro entriesArg
      apply relocating_bind; intro entries
      exact put_record_fields_relocates sameCode sameContext prepared operands entries reference true _ index
    · intro _ _ _ _ _ _ _ run _
      obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective impossible)).1
  · apply relocating_bind; intro entriesArg
    apply relocating_bind; intro entries
    apply relocating_continue (relocating_read sameContext prepared container index); intro value
    apply relocating_bind; intro args
    exact put_record_fields_relocates sameCode sameContext prepared operands entries reference false args index

def updateRecord (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let hint ← Slice.index_usize operands 0#usize
  let inplace ← FnLift.record_update_inplace input hint
  let sizeArg ← Slice.index_usize operands 1#usize
  let n ← BeamcCore.Lift.ssa.lift.uval sizeArg
  if n > UScalar.cast .U64 core.num.U32.MAX then do
    let error ← FnLift.err state input (toStr "update_record size out of range") index
    ok (.Err error, state)
  else
    let size := UScalar.cast .U32 n
    let entriesArg ← Slice.index_usize operands 4#usize
    let entries ← BeamcCore.Lift.ssa.lift.list_of entriesArg
    let container ← Slice.index_usize operands 2#usize
    continueLift (FnLift.read state input container index) fun value ready =>
      bindFields (FnLift.read_record_fields ready input entries (some size) (LiftGuard.singletonArgument value) index)
        fun keys values ready =>
          continueLift (FnLift.exc_edge ready input index) fun edge ready =>
            constructWrite ready input operands 3#usize
              (fun dst => ssa.lift.result_primitive dst (.UpdateRecord size keys inplace) values edge) index

private theorem update_record_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (updateRecord input operands index) (updateRecord shiftedInput operands index) := by
  unfold updateRecord
  apply relocating_bind; intro hint
  have hintEq : FnLift.record_update_inplace shiftedInput hint = FnLift.record_update_inplace input hint := by
    cases hint <;> simp only [FnLift.record_update_inplace, sameCode]
  simp only [hintEq]
  apply relocating_bind; intro inplace
  apply relocating_bind; intro sizeArg
  apply relocating_bind; intro n
  apply relocating_if (n > UScalar.cast .U64 core.num.U32.MAX)
  · intro _ _ _ _ _ _ _ run _
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  apply relocating_bind; intro entriesArg
  apply relocating_bind; intro entries
  apply relocating_bind; intro container
  apply relocating_continue (relocating_read sameContext prepared container index); intro value
  apply relocating_fields sameCode sameContext prepared
  intro keys values
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge
  apply construct_write_relocates
  intro dst ins built
  exact result_primitive_rebased built

private theorem continue_unit_success {step : LiftResult Unit} {after : FnLift}
    (run : continueLift step (fun _ next => ok (.Ok (), next)) = ok (.Ok (), after)) :
    step = ok (.Ok (), after) := by
  obtain ⟨⟨⟩, _, succeeded, finished⟩ := lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact succeeded

private def originalGetElements (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (record : Bool) : LiftResult Unit :=
  if record then FnLift.lift_get_record_elements state input operands index
  else FnLift.lift_get_map_elements state input operands index

private theorem lift_get_elements_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (state : FnLift) (index : Usize) (record : Bool) :
    originalGetElements state input operands index record = getElements input operands index record state := by
  cases record <;>
    simp only [originalGetElements, FnLift.lift_get_map_elements, FnLift.lift_get_record_elements,
      getElements, bindKeys, finishElements, continueLift, LiftGuard.singletonArgument,
      bind_ok, lift, alloc.boxed.Box.new_uninit, alloc.boxed.BoxMaybeUninit.write,
      Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem lift_put_record_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (state : FnLift) (index : Usize) :
    FnLift.lift_put_record state input operands index = putRecord input operands index state := by
  simp only [FnLift.lift_put_record, putRecord, putRecordFields, bindFields, checkedStep, primitiveWrite,
    writeResult, continueLift, Std.bind_assoc, bind_ok]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | (refine ite_congr rfl (fun _ => ?_) (fun _ => ?_))
    | (split <;> simp only [isRecordCreation, bind_ok, Bool.false_eq_true, ite_false, ite_true])

private theorem lift_update_record_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (state : FnLift) (index : Usize) :
    FnLift.lift_update_record state input operands index = updateRecord input operands index state := by
  simp only [FnLift.lift_update_record, updateRecord, bindFields, constructWrite, writeResult, continueLift,
    LiftGuard.singletonArgument, bind_ok, lift, alloc.boxed.Box.new_uninit,
    alloc.boxed.BoxMaybeUninit.write, ssa.lift.record_update_instr, ssa.lift.result_primitive, Std.bind_assoc]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | (refine ite_congr rfl (fun _ => ?_) (fun _ => ?_))
    | split

private theorem dispatch_get_elements (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (record : Bool) :
    FnLift.lift_map_or_record state input operands (if record then 188#u16 else 158#u16) index =
      continueLift (originalGetElements state input operands index record) (fun _ next => ok (.Ok (), next)) := by
  cases record <;> simp only [Bool.false_eq_true, ite_false, ite_true, originalGetElements] <;>
    unfold FnLift.lift_map_or_record <;> beamc_lift_reduce_head <;> unfold continueLift
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem dispatch_put_record (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) :
    FnLift.lift_map_or_record state input operands 189#u16 index =
      continueLift (FnLift.lift_put_record state input operands index) (fun _ next => ok (.Ok (), next)) := by
  unfold FnLift.lift_map_or_record
  beamc_lift_reduce_head
  unfold continueLift
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

theorem dispatch_update_record (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) :
    FnLift.lift_map_or_record state input operands 181#u16 index =
      continueLift (FnLift.lift_update_record state input operands index) (fun _ next => ok (.Ok (), next)) := by
  unfold FnLift.lift_map_or_record
  beamc_lift_reduce_head
  unfold continueLift
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

/-- The seven production map and native record cases share one dispatcher. -/
inductive DataOpcode where
  | putMap (exact : Bool)
  | getElements (record : Bool)
  | putRecord
  | updateRecord
  | getRecordField

def dataOpcode : DataOpcode → U16
  | .putMap exact => if exact then 155#u16 else 154#u16
  | .getElements record => if record then 188#u16 else 158#u16
  | .putRecord => 189#u16
  | .updateRecord => 181#u16
  | .getRecordField => 191#u16

theorem data_dispatch_parts {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {kind : DataOpcode}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = dataOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    FnLift.lift_map_or_record state input ins.args.deref (dataOpcode kind) index = ok (.Ok (), after) ∧
      skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have shape : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_map_or_record state input ins.args.deref (dataOpcode kind) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    cases kind <;> (try cases ‹Bool›)
    all_goals
      dsimp only [dataOpcode, Bool.false_eq_true, ite_true, ite_false]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [shape] at run
  obtain ⟨⟨⟩, _, emitted, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨emitted, (core.result.Result.Ok.inj width).symm⟩

/-- Successful map and native record lowering relocates using the
real operand loops, prepared literal pool and handler edges. -/
theorem data_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr} {kind : DataOpcode}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = dataOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨emitted, rfl⟩ := data_dispatch_parts found opcode run
  obtain ⟨movedEmitted, rfl⟩ := data_dispatch_parts (sameCode ▸ found) opcode movedRun
  refine ⟨rfl, ?_⟩
  cases kind with
  | putMap exact =>
    simp only [dataOpcode, lift_map_put_eq] at emitted movedEmitted
    exact (map_put_relocates sameCode sameContext prepared _ exact index paired emitted movedEmitted).2
  | getElements record =>
    simp only [dataOpcode, dispatch_get_elements, lift_get_elements_eq] at emitted movedEmitted
    exact (get_elements_relocates sameCode sameContext prepared _ index record paired
      (continue_unit_success emitted) (continue_unit_success movedEmitted)).2
  | putRecord =>
    simp only [dataOpcode, dispatch_put_record, lift_put_record_eq] at emitted movedEmitted
    exact (put_record_relocates sameCode sameContext pool prepared _ index paired
      (continue_unit_success emitted) (continue_unit_success movedEmitted)).2
  | updateRecord =>
    simp only [dataOpcode, dispatch_update_record, lift_update_record_eq] at emitted movedEmitted
    exact (update_record_relocates sameCode sameContext prepared _ index paired
      (continue_unit_success emitted) (continue_unit_success movedEmitted)).2
  | getRecordField =>
    simp only [dataOpcode, lift_record_field_get_eq] at emitted movedEmitted
    exact (record_field_get_relocates sameCode sameContext pool prepared _ index paired emitted movedEmitted).2

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
