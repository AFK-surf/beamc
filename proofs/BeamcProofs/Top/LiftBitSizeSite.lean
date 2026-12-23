import BeamcProofs.Top.LiftArithmeticEdge

/-! # `erlang`'s size and rounding BIFs (G4 `binary`, opcodes 10 and 124)

`tuple_size/1`, `byte_size/1`, `bit_size/1`, `trunc/1`, `round/1`, `ceil/1` and `floor/1`.

The decoder reads the call as `.callSizeBif`, the lifter emits the call of the BIF. The two run alike on every value
that is a term (`oversized`, `Prim.eval_callSizeBif_eq_callBif`); on another one the source is stuck. So the sites are
those of a BIF call: the label's trampoline for a nonzero label, the caught call for label 0 under a handler, the
edge-free call for label 0 without one.

The fourth case is a call whose operand the lifter's type analysis knows to be a tuple, a bit string or a number
(`bif_total`): the lifter drops the edge. The call must then return, and that is the premise `TotalSizeReturns`, which
`LiftTotalSize` reduces to the BIFs whose calls are not yet shown to return.
-/

namespace BeamcProofs.Top.LiftBitSizeSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftDataSites
open BeamcProofs.Top.LiftDataOpcodes (placed_dispatch single_lowered)
open BeamcProofs.Top.LiftArithmeticSite (mfa_import)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private named_bif_operands select_bif_arithmetic from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private at_index sub_is add_is range_is from BeamcProofs.Top.LiftArithmeticSite

set_option maxHeartbeats 2000000

/-! ## The front end -/

/-- The BIFs that the front end reads as `.callSizeBif`. -/
inductive SizeBif where
  | tuple | bytes | bits | trunc | round | ceil | floor

/-- The name of the BIF. -/
def sizeName : SizeBif → String
  | .tuple => "tuple_size"
  | .bytes => "byte_size"
  | .bits => "bit_size"
  | .trunc => "trunc"
  | .round => "round"
  | .ceil => "ceil"
  | .floor => "floor"

/-- A one-argument BIF of the family `binary` is one of `SizeBif`, of the module `erlang`. -/
theorem size_decoded {ctx : Frontend.Context} {f : Option Nat} {index : U64} {a c : beam.BeamArg}
    {i : FullBeam.Instr} (low : Frontend.lowerBif ctx f index [a] c = some i)
    (family : instrFamily (.reference i) = .binary) :
    ∃ size m n sa d, ctx.import index.val = some (m, n, 1) ∧ ctx.link.names[m]? = some "erlang" ∧
      ctx.link.names[n]? = some (sizeName size) ∧ ctx.src a = some sa ∧
      Frontend.register c = some d ∧ i = .exec (.callSizeBif m n) [sa] [d] f := by
  unfold Frontend.lowerBif at low
  obtain ⟨⟨m, n, arity⟩, imp, low⟩ := Option.bind_eq_some_iff.mp low
  dsimp only at low
  by_cases len : [a].length ≠ arity
  · rw [if_pos len] at low; cases low
  rw [if_neg len] at low
  obtain rfl : arity = 1 := (not_not.mp len).symm
  obtain ⟨modName, hm, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨funName, hn, low⟩ := Option.bind_eq_some_iff.mp low
  have low : ([a].mapM ctx.src).bind (fun srcs => (Frontend.register c).bind fun d =>
      some (FullBeam.Instr.exec (if (decide ((1 : Nat) = 1) && modName == "erlang" &&
        (funName == "bit_size" || funName == "byte_size" || funName == "tuple_size" || funName == "trunc" ||
          funName == "round" || funName == "ceil" || funName == "floor")) = true then .callSizeBif m n
        else .callBif m n) srcs [d] f)) = some i := low
  obtain ⟨srcs, hs, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨d, hd, low⟩ := Option.bind_eq_some_iff.mp low
  obtain rfl := Option.some.inj low
  obtain ⟨sa, ha, rfl⟩ : ∃ sa, ctx.src a = some sa ∧ srcs = [sa] := by
    cases ha : ctx.src a with
    | none => simp [ha] at hs
    | some sa =>
      simp [ha] at hs
      exact ⟨sa, rfl, hs.symm⟩
  by_cases named : (decide ((1 : Nat) = 1) && modName == "erlang" &&
      (funName == "bit_size" || funName == "byte_size" || funName == "tuple_size" || funName == "trunc" ||
        funName == "round" || funName == "ceil" || funName == "floor")) = true
  · rw [if_pos named] at family ⊢
    simp only [eq_self, decide_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at named
    obtain ⟨rfl, (((((bits | bytes) | tuple) | trunc) | round) | ceil) | floor⟩ := named
    · exact ⟨.bits, m, n, sa, d, imp, hm, hn.trans (congrArg some bits), ha, hd, rfl⟩
    · exact ⟨.bytes, m, n, sa, d, imp, hm, hn.trans (congrArg some bytes), ha, hd, rfl⟩
    · exact ⟨.tuple, m, n, sa, d, imp, hm, hn.trans (congrArg some tuple), ha, hd, rfl⟩
    · exact ⟨.trunc, m, n, sa, d, imp, hm, hn.trans (congrArg some trunc), ha, hd, rfl⟩
    · exact ⟨.round, m, n, sa, d, imp, hm, hn.trans (congrArg some round), ha, hd, rfl⟩
    · exact ⟨.ceil, m, n, sa, d, imp, hm, hn.trans (congrArg some ceil), ha, hd, rfl⟩
    · exact ⟨.floor, m, n, sa, d, imp, hm, hn.trans (congrArg some floor), ha, hd, rfl⟩
  · rw [if_neg named] at family
    exact Family.noConfusion (show Family.bif = .binary from family)

/-- The arguments of `bif1` (10) and `gc_bif1` (124). -/
def bifArgs (gc : Bool) (fail live imported a c : beam.BeamArg) : List beam.BeamArg :=
  if gc then [fail, live, imported, a, c] else [fail, imported, a, c]

/-- `bif1` (10) and `gc_bif1` (124). -/
theorem bif1_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (gc : Bool) (at_ : lowerSingle ctx pc (if gc then 124 else 10) args = some i) :
    ∃ fail live index a c f, args = bifArgs gc fail live (.Unsigned index) a c ∧
      ctx.failTarget fail = some f ∧ Frontend.lowerBif ctx f index [a] c = some i := by
  cases gc with
  | false =>
    match args, at_ with
    | [fail, u, a, c], at_ =>
      cases u with
      | Unsigned index =>
        obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
          Frontend.lowerBif ctx f index [a] c) = some i from at_)
        exact ⟨fail, .Nil, index, a, c, f, rfl, hf, at_⟩
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, u], at_ => cases u <;> cases at_
    | [_, u, _], at_ => cases u <;> cases at_
    | _ :: u :: _ :: _ :: _ :: _, at_ => cases u <;> cases at_
  | true =>
    match args, at_ with
    | [fail, l, u, a, c], at_ =>
      cases l with
      | Unsigned live =>
        cases u with
        | Unsigned index =>
          obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
            Frontend.lowerBif ctx f index [a] c) = some i from at_)
          exact ⟨fail, .Unsigned live, index, a, c, f, rfl, hf, at_⟩
        | _ => cases at_
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, l], at_ => cases l <;> cases at_
    | [_, l, u], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _], at_ => cases l <;> cases u <;> cases at_
    | _ :: l :: u :: _ :: _ :: _ :: _, at_ => cases l <;> cases u <;> cases at_

/-! ## The lifter -/

/-- The lifter's split of the arguments. -/
theorem operands_split {args operands : Slice beam.BeamArg} {failure bifArg dst : beam.BeamArg} (gc : Bool)
    {fail live imported a c : beam.BeamArg} (shape : args.val = bifArgs gc fail live imported a c)
    (run : named_bif_operands gc args = ok (failure, bifArg, operands, dst)) :
    failure = fail ∧ bifArg = imported ∧ operands.val = [a] ∧ dst = c := by
  unfold named_bif_operands at run
  obtain ⟨n, count, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨failure', at0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bifArg', at1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨stop, sum, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨operands', range, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minus, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dst', atLast, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := Result.ok_injective run
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  cases gc with
  | false =>
    simp only [bifArgs, Bool.false_eq_true, ↓reduceIte] at shape count at1 sum range
    have width : args.val.length = 4 := by rw [shape]; rfl
    have len : (Slice.len args).val = 4 := by simp [width]
    obtain rfl := sub_is (c := 1#usize) (by rw [len]; decide) (by rw [len]; rfl) count
    obtain rfl := add_is (c := 3#usize) rfl sum
    obtain rfl := sub_is (c := 3#usize) (by rw [len]; decide) (by rw [len]; rfl) minus
    refine ⟨at_index at0 (by rw [shape]; rfl), at_index at1 (by rw [shape]; rfl), ?_,
      at_index atLast (by rw [shape]; rfl)⟩
    rw [range_is range, shape]
    rfl
  | true =>
    simp only [bifArgs, ↓reduceIte] at shape count at1 sum range
    have width : args.val.length = 5 := by rw [shape]; rfl
    have len : (Slice.len args).val = 5 := by simp [width]
    obtain rfl := sub_is (c := 1#usize) (by rw [len]; decide) (by rw [len]; rfl) count
    obtain rfl := add_is (c := 4#usize) rfl sum
    obtain rfl := sub_is (c := 4#usize) (by rw [len]; decide) (by rw [len]; rfl) minus
    refine ⟨at_index at0 (by rw [shape]; rfl), at_index at1 (by rw [shape]; rfl), ?_,
      at_index atLast (by rw [shape]; rfl)⟩
    rw [range_is range, shape]
    rfl

/-- The lifter makes no arithmetic choice for a call of one argument. -/
theorem select_one {state ready : FnLift} {input : LiftInput} {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp} (one : args.val.length = 1)
    (run : select_bif_arithmetic state input m f args edge = ok (ready, chosen)) : chosen = none := by
  cases edge with
  | some old => exact LiftB0Bif.select_with_edge run
  | none =>
    unfold select_bif_arithmetic at run
    have noEdge : core.option.Option.is_none (none : Option ssa.BlockId) = true := rfl
    have other : ¬ (alloc.vec.Vec.len args = 2#usize) := by
      intro two
      have value := congrArg UScalar.val two
      simp [one] at value
    simp only [noEdge, ite_true, other, ite_false] at run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm

/-! ## The call -/

/-- The decoded primitive runs as the call of the BIF where the source is not stuck. -/
theorem runs_as_call {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram} {s : State World}
    {m n : Nat} {src : FullBeam.Src} {dsts : List Nat} {fail : Option Nat} {x : FullVal}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.callSizeBif m n) [src] dsts fail)))
    (read : src.read s.frame.regs = some x) (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    (Prim.callSizeBif m n).eval runtime s.currentModule s.process [x] =
      (Prim.callBif m n).eval runtime s.currentModule s.process [x] := by
  refine Prim.eval_callSizeBif_eq_callBif ?_ _ m n
  by_contra large
  refine notStuck ?_
  have malformed : (Prim.callSizeBif m n).eval runtime s.currentModule s.process [x] = .malformed := by
    rw [Prim.eval_callSizeBif, if_pos (by simpa using large)]
  have srcs : [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by simp [read]
  rw [LiftGuard.source_fetch_reference runtime folded s fetched]
  simp only [FullBeam.exec, srcs, malformed]

private theorem row_found (size : SizeBif) : LiftBifSearch.rowFound ("erlang", sizeName size, 1) = true := by
  cases size <;> decide +kernel

theorem sizeName_ne (size : SizeBif) : sizeName size ≠ "apply" := by
  cases size <;> simp [sizeName]

/-- The linked program calls the size BIFs as builtins. -/
theorem call_builtin {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (bifs : LiftVisibleExports.OtpBifTableN real.link real.link.names) {m n : Nat} {size : SizeBif}
    (modName : real.link.names[m]? = some "erlang") (funName : real.link.names[n]? = some (sizeName size)) :
    lifted.tables.exports m n 1 = .builtin := by
  obtain ⟨-, -, -, _, _, arity, modBytes, funBytes, arityIs, isBif⟩ := LiftBifSearch.rowFound_spec (row_found size)
  have builtin := LiftBifTable.exports_builtin setting bifs modName funName modBytes funBytes isBif
    (fun both => sizeName_ne size both.2)
  rw [arityIs] at builtin
  exact builtin

/-! ## The opcodes -/

/-- **A size call the lifter emits without an edge because its type analysis marks it total returns.** The
analysis is sound, so the operand is a tuple, a bit string or a number, and the source is stuck on a value that is no
term (`oversized`). -/
def TotalSizeReturns (gc : Bool) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t : State World)
    (instruction : LiftGuard.SourceInstruction)
    (p : PlacedAt runtime core real lifted folded entry s t (if gc then 124 else 10) instruction)
    (m n : Nat) (src : FullBeam.Src) (dsts : List Nat) (fail : Option Nat) (x : FullVal)
    (effect : BeamcCore.Lift.ssa.lift.Eff),
    instruction = .reference (.exec (.callSizeBif m n) [src] dsts fail) → src.read s.frame.regs = some x →
    FnLift.eff p.site.state p.site.bytecode = ok effect → effect.bif_total = true →
    ∀ exc, (runtime.bifCall s.process s.currentModule m n [x]).1 ≠ .raised exc

/-- **Opcodes 10 and 124 in the family `binary`**: the calls of `SizeBif` with any failure operand, under any
handler. -/
theorem size_opcode (gc : Bool) (totals : TotalSizeReturns gc) :
    OpcodeRuns .binary (if gc then 124 else 10) := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, rest, same, low, restEq, -⟩ := binary_lowered p.lowered family
  obtain ⟨i', at_, shape⟩ := single_lowered (by rw [p.opcode]; cases gc <;> decide)
    (by rw [p.opcode]; cases gc <;> decide) low
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  have single : p.rest = [] := restEq
  rw [p.opcode] at at_
  obtain ⟨fail, live, index, a, c, f, shape, failDec, low⟩ := bif1_decoded gc at_
  obtain ⟨size, m, n, sa, d, imported, modName, funName, aDec, dstDec, rfl⟩ :=
    size_decoded low (by rw [← same]; exact family)
  obtain ⟨label, rfl⟩ : ∃ label, fail = .Label label := by
    cases fail with
    | Label label => exact ⟨label, rfl⟩
    | _ => simp [Frontend.Context.failTarget] at failDec
  have failAt : p.ins.args.val[0]? = some (.Label label) := by
    rw [shape]; cases gc <;> rfl
  -- the lifter's operands
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  have opcode : p.ins.opcode = if gc then 124#u16 else 10#u16 :=
    LiftDataOpcodes.opcode_is p (by cases gc <;> rfl)
  have namedOp : LiftLiteral.NamedBifOpcode p.ins.opcode := by
    rw [opcode]
    cases gc
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl rfl)))
  obtain ⟨_, failure, bifArg, operands, dst, split, _⟩ := LiftB0Bif.bif_dispatch p.found namedOp dispatch
  have split' := split
  have isGc : (p.ins.opcode = 124#u16 || p.ins.opcode = 125#u16 || p.ins.opcode = 152#u16) = gc := by
    rw [opcode]; cases gc <;> decide
  rw [isGc] at split'
  obtain ⟨rfl, rfl, operandsVal, rfl⟩ := operands_split gc (by rw [LiftB0Tuple.deref_val]; exact shape) split'
  have inArgs : ∀ arg ∈ operands.val, arg ∈ p.ins.args.val := by
    intro arg member
    rw [operandsVal] at member
    rw [shape]
    cases gc <;> simp only [bifArgs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      at member ⊢ <;> tauto
  obtain ⟨reg, dstNames, rfl, dstRange, aliasFree⟩ := destination p dstDec (by
    rw [shape]; cases gc <;> simp [bifArgs])
  -- the operand's value
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨x, hx⟩ := LiftRecordFamilySites.read_one fetched notStuck
  have srcsRead : [sa].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by simp [hx]
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), operands.val[i]? = some arg →
      ∃ src v, p.site.context.src arg = some src ∧ src.read s.frame.regs = some v ∧ [x][i]? = some v := by
    intro i arg at'
    rw [operandsVal] at at'
    match i, at' with
    | 0, at' =>
      obtain rfl := Option.some.inj at'
      exact ⟨sa, x, aDec, hx, rfl⟩
    | i + 1, at' => simp at at'
  have width : [x].length = operands.val.length := by rw [operandsVal]; rfl
  -- the call
  have contextNames : p.site.context.link.names = real.link.names := p.linkNames.trans real.linkNames.symm
  rw [contextNames] at modName funName
  have runs : (Prim.callSizeBif m n).eval runtime s.currentModule s.process [x] =
      (Prim.callBif m n).eval runtime s.currentModule s.process [x] :=
    runs_as_call fetched hx notStuck
  have mfa : ∀ mg fg, FnLift.bif_mfa p.site.state p.site.lifted.input (.Unsigned index) p.site.bytecode =
      ok (.Ok (mg, fg)) → mg.val = m ∧ fg.val = n := fun _ _ run => mfa_import p.setting p.site run imported
  have builtin : lifted.tables.exports m n [x].length = .builtin := call_builtin p.setting p.bifs modName funName
  have notApply : runtime.isApply m n [x].length = false :=
    Runtime.isApply_false_of_names p.setting.atoms.names (fun ⟨_, app, _⟩ =>
      sizeName_ne size (Option.some.inj (funName.symm.trans app)))
  have plain : ∀ st ready chosen (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (mg fg : U32),
      args.val.length = operands.val.length → mg.val = m → fg.val = n →
      select_bif_arithmetic st p.site.lifted.input mg fg args edge = ok (ready, chosen) → chosen = none :=
    fun _ _ _ _ _ _ _ long _ _ run => select_one (by rw [long, operandsVal]; rfl) run
  rcases invoked : runtime.bifCall s.process s.currentModule m n [x] with ⟨outcome, world, trace⟩
  by_cases total : ∃ e, FnLift.eff p.site.state p.site.bytecode = ok e ∧ e.bif_total = true
  · -- the analysis dropped the edge: the call returns
    obtain ⟨e, effRun, isTotal⟩ := total
    have returns := totals runtime core real lifted folded entry s t instruction p m n sa _ _ x e same hx effRun
      isTotal
    rw [invoked] at returns
    refine LiftB0Bif.bif_import_site p.setting p.site (uniqueIds core real) p.site.lifted.rows p.stopAt p.within
      p.found namedOp dstNames split p.linked (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree
      fetched sources srcsRead runs width mfa plain ?_ (p.next single) builtin notApply invoked
      (fun exc raised => absurd raised (returns exc))
    intro ready edge edged _ effSame choice
    rcases choice with ⟨_, _, _, rfl, rfl⟩ | ⟨e', effRun', partial', _⟩
    · exact ⟨rfl, rfl⟩
    · rw [effSame, effRun] at effRun'
      obtain rfl := Result.ok_injective effRun'
      rw [isTotal] at partial'
      cases partial'
  have partialCall : ∀ e, FnLift.eff p.site.state p.site.bytecode = ok e → e.bif_total = false := by
    intro e effRun
    cases marked : e.bif_total
    · rfl
    · exact absurd ⟨e, effRun, marked⟩ total
  by_cases zero : label = 0#u32
  · subst zero
    obtain rfl : none = f := Option.some.inj ((show p.site.context.failTarget (.Label 0#u32) = some none by
      simp [Frontend.Context.failTarget]).symm.trans failDec)
    cases handlers : s.frame.handlers with
    | nil =>
      -- no handler: the edge-free call
      refine LiftB0Bif.bif_import_site p.setting p.site (uniqueIds core real) p.site.lifted.rows p.stopAt p.within
        p.found namedOp dstNames split p.linked (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree
        fetched sources srcsRead runs width mfa plain ?_ (p.next single) builtin notApply invoked
        (fun _ _ => ⟨rfl, handlers, p.site.handlers.2.1⟩)
      intro ready edge edged stack _ choice
      rcases choice with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, failRun⟩
      · exact ⟨rfl, rfl⟩
      · have empty : ready.hstack.val = [] := by
          have h := p.site.handlers.1
          rw [handlers, p.uncaught, ← stack] at h
          simpa using h
        exact LiftB0BifCaught.exc_edge_empty empty (LiftB0BifCaught.fail_edge_zero failRun)
    | cons handler outer =>
      -- under a handler: the caught call
      exact ⟨none, LiftB0BifCaught.bif_caught_site p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within
        p.found namedOp dstNames split p.linked (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree
        fetched sources srcsRead runs width mfa partialCall (p.next single) builtin notApply handlers invoked⟩
  · -- a label: its trampoline
    obtain ⟨pc, rfl, failPc⟩ : ∃ pc, f = some pc ∧ p.site.context.pc label.val = some pc := by
      have nonzero : label.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp only [Frontend.Context.failTarget, nonzero, ↓reduceIte, Option.map_eq_some_iff] at failDec
      obtain ⟨pc, at', rfl⟩ := failDec
      exact ⟨pc, rfl, at'⟩
    exact ⟨_, .placed p.site (LiftB0BifTrampoline.bif_trampoline_site edgeArgsRead p.setting p.shape.codeFits p.site
      p.stopAt p.within p.found namedOp dstNames split zero p.linked
      (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree fetched failPc sources srcsRead runs width
      mfa partialCall (p.next single)
      (LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
        (by rw [p.opcode]; cases gc <;> decide) (by rw [p.opcode]; cases gc <;> decide)
        (List.mem_of_getElem? failAt))
      p.agree.process)⟩

end BeamcProofs.Top.LiftBitSizeSite
