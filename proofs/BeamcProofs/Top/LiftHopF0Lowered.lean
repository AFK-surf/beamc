/-
**What the twelve admitted opcodes lower to (C3, narrow closure; `test_heap` P2).** Under the allowlist
every module projects through the reference front end (`f0_extended_none`: the extended decoders
never decode an admitted opcode), and each opcode lowers to exactly one admitted source kind
(`lowers_all`, `LiftAdmit.Admitted.lowers`). One helper per opcode.
-/
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open private lowerSingle inert callExt callLocal arguments lowerComparison lowerBits lowerStructured
  lowerFloat lowerBitsExtra lowerRecords lowerFrameAndTypes typeTest comparison from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- The extended decoders (`.guard` / `.data` / `.select` / `.raise` / `.trim`) never decode an
F0 opcode. -/
theorem f0_extended_none {ctx : Frontend.Context} {ins : beamc_core.beam.BeamInstr}
    (member : ins.opcode.val ∈ LiftAdmit.admittedSpecs.map LiftAdmit.OpSpec.opcode) :
    LiftGuard.decodeTypeGuard ctx ins = none ∧ LiftGuard.decodeData ctx ins = none ∧
      LiftGuard.decodeSelect ctx ins = none ∧ LiftGuard.decodeRaise ctx ins = none ∧
      LiftGuard.decodeTrim ins = none := by
  simp only [LiftAdmit.opcodes_eq, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, LiftGuard.decodeData, LiftGuard.decodeSelect,
      LiftGuard.decodeRaise, LiftGuard.decodeTrim, h]

/-- `lowerSource` of an instruction whose reference lowering succeeds. -/
theorem lowerSource_of_reference {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    LiftGuard.lowerSource ctx pc ins = some (is.map .reference) := by
  simp [LiftGuard.lowerSource, ref]

/-- On an F0 opcode, `lowerSource` succeeds only through the reference lowering. -/
theorem f0_lowered_reference {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} (member : ins.opcode.val ∈ LiftAdmit.admittedSpecs.map LiftAdmit.OpSpec.opcode)
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ is, Frontend.lowerInstruction ctx pc ins = some is ∧ l = is.map .reference := by
  obtain ⟨g, d, sel, r, t⟩ := f0_extended_none (ctx := ctx) member
  cases hl : Frontend.lowerInstruction ctx pc ins with
  | none => simp [LiftGuard.lowerSource, hl, g, d, sel, r, t] at lowered
  | some is =>
    simp only [LiftGuard.lowerSource, hl, Option.some.injEq] at lowered
    exact ⟨is, rfl, lowered.symm⟩

theorem lowered_label {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 1 ∨ ins.opcode.val = 3 ∨ ins.opcode.val = 153)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) : is = [.jump (pc + 1)] := by
  rcases op with op | op | op <;>
  · simp only [Frontend.lowerInstruction, op] at ref
    generalize ins.args.val = args at ref
    simp only [lowerSingle, inert] at ref
    split at ref <;> simp_all

theorem lowered_func_info {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 2)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    is = [.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref <;> simp_all

theorem lowered_return {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 19)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ins.args.val = [] ∧ is = [.ret (.reg 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref <;> simp_all

theorem lowered_move {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 64)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ is = [.exec .move [src] [dst]] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i a b
    cases hs : ctx.src a <;> cases hr : Frontend.register b <;> simp_all
  · simp at ref

theorem lowered_call_ext_only {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 78)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ n i m f, ins.args.val = [.Unsigned n, .Unsigned i] ∧ ctx.import i.val = some (m, f, n.val) ∧
      n.val ≤ 255 ∧ is = [.callExt m f ((List.range n.val).map FullBeam.Src.reg) .tail] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle, callExt, arguments] at ref
  split at ref
  · rename_i n i
    cases hi : ctx.import i.val with
    | none => simp_all
    | some e =>
      obtain ⟨m, f, k⟩ := e
      by_cases hk : n.val = k <;> by_cases hb : k ≤ 255 <;> simp_all
  · simp at ref

theorem lowered_test_heap {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 16)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ heap live w, ins.args.val = [heap, .Unsigned live] ∧ Frontend.heapNeed heap = some w ∧
      is = [.exec (.gcSafepoint w) [] []] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i heap live
    cases hn : Frontend.heapNeed heap <;> simp_all
  · simp at ref

/-- `make_fun3` lowers to one `makeFun` primitive (`Frontend.lowerInstruction` 171). -/
theorem lowered_make_fun {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 171)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ r srcs dsts, is = [.exec (.makeFun r) srcs dsts] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref
  · rename_i index dst captured
    cases hf : ctx.module.funs.val[index.val]? with
    | none => simp [hf] at ref
    | some f =>
      by_cases len : captured.length = f.num_free.val
      · cases hs : captured.val.mapM ctx.src with
        | none => simp [hf, len, hs] at ref
        | some srcs =>
          cases hr : Frontend.register dst with
          | none => simp [hf, len, hs, hr] at ref
          | some d =>
            simp [hf, len, hs, hr] at ref
            subst ref
            exact ⟨_, _, _, rfl⟩
      · simp [hf, len] at ref
  · simp at ref

/-- `call_fun` / `call_fun2` lower to one non-tail closure call. -/
theorem lowered_call_fun {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ fn args, is = [.callFun fn args (.keep 0)] := by
  rcases op with op | op <;> simp only [Frontend.lowerInstruction, op] at ref <;>
    generalize ins.args.val = args at ref ⊢ <;> simp only [lowerSingle] at ref
  · split at ref
    · rename_i n
      cases ha : arguments n.val <;> simp_all
      exact ⟨_, _, ref.symm⟩
    · simp at ref
  · split at ref
    · rename_i n f
      cases hf : ctx.src f <;> cases ha : arguments n.val <;> simp_all
      exact ⟨_, _, ref.symm⟩
    · simp at ref

/-- `call_fun n` (75) lowers to the closure call of `x[n]` on `x[0..n)`, kept into `x0`. -/
theorem lowered_call_fun_exact {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} {n : Std.U64} (op : ins.opcode.val = 75) (args : ins.args.val = [.Unsigned n])
    (byte : n.val ≤ 255) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    is = [.callFun (.reg n.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  simp only [lowerSingle, args] at ref
  simp [arguments, byte] at ref
  exact ref.symm

/-- `call_fun2 Tag n f` (178) lowers to the closure call of `f` on `x[0..n)`, kept into `x0`. -/
theorem lowered_call_fun2_exact {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} {tag f : beamc_core.beam.BeamArg} {n : Std.U64} (op : ins.opcode.val = 178)
    (args : ins.args.val = [tag, .Unsigned n, f]) (byte : n.val ≤ 255)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ fn, ctx.src f = some fn ∧ is = [.callFun fn ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  simp only [lowerSingle, args] at ref
  cases hf : ctx.src f with
  | none => simp [hf] at ref
  | some fn =>
    simp [hf, arguments, byte] at ref
    exact ⟨fn, rfl, ref.symm⟩

/-- What `jump Label` lowers to: a jump to the label's resolved PC. -/
theorem lowered_jump {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 61)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ target dest, ins.args.val = [target] ∧ ctx.jumpTarget target = some dest ∧ is = [.jump dest] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i target
    cases hj : ctx.jumpTarget target <;> simp_all
  · simp at ref
/-- `allocate` (12) and `deallocate` (18) are inert in the reference machine (Y slots are kept
implicitly): `jump (pc + 1)`. -/
theorem lowered_frame_inert {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 12 ∨ ins.opcode.val = 18)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) : is = [.jump (pc + 1)] := by
  rcases op with op | op <;>
  · simp only [Frontend.lowerInstruction, op] at ref
    generalize ins.args.val = args at ref
    simp only [lowerSingle, inert] at ref
    split at ref <;> simp_all

/-- What a local tail call (`call_last` 5 / `call_only` 6) lowers to: `callLocal` of the entry PC of
the function its label enters (the label is resolved to an instruction index after a `func_info`
of the call's arity, `Frontend.callLocal`), with the X registers as arguments. -/
def LocalCallDecoded (ctx : Frontend.Context) (n : U64) (lab : U32) (spc : Nat) : Prop :=
  lab.val ≠ 0 ∧ ∃ (index : Nat) (info : beamc_core.beam.BeamInstr) (x y : U32) (declared : U64),
    Frontend.target ctx.module lab.val = some index ∧ index ≠ 0 ∧
    ctx.module.code.val[index - 1]? = some info ∧ info.args.val = [.Atom x, .Atom y, .Unsigned declared] ∧
    info.opcode.val = 2 ∧ declared.val = n.val ∧ ctx.offsets[index]? = some spc

/-- A local call's lowering (`Frontend.callLocal`, any mode): the label's entry after a `func_info`
of the call's arity, with the X registers as arguments. -/
theorem lowered_callLocal_body {ctx : Frontend.Context} {mode : FullMachine.CallMode} (n : U64) (target : beamc_core.beam.BeamArg)
    (is : FullBeam.Instr) (run : callLocal ctx n target mode = some is) :
    ∃ (lab : U32) (spc : Nat), target = .Label lab ∧ LocalCallDecoded ctx n lab spc ∧ n.val ≤ 255 ∧
      is = .callLocal spc ((List.range n.val).map FullBeam.Src.reg) mode := by
  cases target
  case Label lab =>
    let arguments := fun (declared : Nat) => if declared ≤ 255 then
      some ((List.range declared).map FullBeam.Src.reg) else none
    have run' : (if lab.val = 0 then none else do
        let index ← Frontend.target ctx.module lab.val
        if index = 0 then none else
          let info ← ctx.module.code.val[index - 1]?
          let [.Atom _, .Atom _, .Unsigned declared] := info.args.val | none
          if info.opcode.val ≠ 2 ∨ declared.val ≠ n.val then none else
            return FullBeam.Instr.callLocal (← ctx.offsets[index]?) (← arguments n.val) mode) = some is := run
    split at run'
    · cases run'
    rename_i zero
    obtain ⟨index, indexAt, run'⟩ := Option.bind_eq_some_iff.mp run'
    split at run'
    · cases run'
    rename_i i0
    obtain ⟨info, infoAt, run'⟩ := Option.bind_eq_some_iff.mp run'
    split at run'
    · rename_i x y declared hargs
      split at run'
      · cases run'
      rename_i good
      push_neg at good
      obtain ⟨spc, spcAt, run'⟩ := Option.bind_eq_some_iff.mp run'
      obtain ⟨args, bounded, run'⟩ := Option.bind_eq_some_iff.mp run'
      simp only [arguments] at bounded
      split at bounded
      · rename_i small
        obtain rfl := Option.some.inj bounded
        exact ⟨lab, spc, rfl, ⟨zero, index, info, x, y, declared, indexAt, i0, infoAt, hargs, good.1, good.2, spcAt⟩,
          small, (Option.some.inj run').symm⟩
      · cases bounded
    · cases run'
  all_goals first | cases run | simp at run

theorem lowered_call_local {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 5 ∨ ins.opcode.val = 6)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ (n : U64) (lab : U32) (spc : Nat),
      (ins.args.val = [.Unsigned n, .Label lab] ∨ ∃ z, ins.args.val = [.Unsigned n, .Label lab, .Unsigned z]) ∧
      LocalCallDecoded ctx n lab spc ∧ n.val ≤ 255 ∧
      is = [.callLocal spc ((List.range n.val).map FullBeam.Src.reg) .tail] := by
  have body := fun (n : U64) (target : beamc_core.beam.BeamArg) (is : FullBeam.Instr) =>
    lowered_callLocal_body (ctx := ctx) (mode := FullMachine.CallMode.tail) n target is
  rcases op with op | op
  · simp only [Frontend.lowerInstruction, op] at ref
    generalize hargs : ins.args.val = args at ref ⊢
    simp only [lowerSingle] at ref
    split at ref
    · rename_i n target z
      obtain ⟨call, called, rfl⟩ := Option.map_eq_some_iff.mp ref
      obtain ⟨lab, spc, rfl, decoded, small, rfl⟩ := body n target call called
      exact ⟨n, lab, spc, .inr ⟨z, rfl⟩, decoded, small, rfl⟩
    · simp at ref
  · simp only [Frontend.lowerInstruction, op] at ref
    generalize hargs : ins.args.val = args at ref ⊢
    simp only [lowerSingle] at ref
    split at ref
    · rename_i n target
      obtain ⟨call, called, rfl⟩ := Option.map_eq_some_iff.mp ref
      obtain ⟨lab, spc, rfl, decoded, small, rfl⟩ := body n target call called
      exact ⟨n, lab, spc, .inl rfl, decoded, small, rfl⟩
    · simp at ref

/-- What a local non-tail call (`call` 4) lowers to: `callLocal … (.keep 0)`. -/
theorem lowered_call_nontail {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 4)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ (n : U64) (lab : U32) (spc : Nat), ins.args.val = [.Unsigned n, .Label lab] ∧
      LocalCallDecoded ctx n lab spc ∧ n.val ≤ 255 ∧
      is = [.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize hargs : ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i n target
    obtain ⟨call, called, rfl⟩ := Option.map_eq_some_iff.mp ref
    obtain ⟨lab, spc, rfl, decoded, small, rfl⟩ := lowered_callLocal_body n target call called
    exact ⟨n, lab, spc, rfl, decoded, small, rfl⟩
  · simp at ref

/-- A test of the tests/branches family lowers to one test row: the predicate on its sources, then
its fail label. -/
theorem lowered_test {o : Nat} (member : o ∈ LiftAdmit.testOpcodes) {ctx : Frontend.Context} {pc : Nat}
    {ins : beamc_core.beam.BeamInstr} {is : List FullBeam.Instr} (op : ins.opcode.val = o)
    (shape : LiftAdmit.testShape o ins) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ p srcs fail, is = [.exec p srcs [] fail] ∧ LiftAdmitKinds.AdmittedPrim p := by
  obtain ⟨l, rest, args, _, len, _⟩ := shape
  simp only [LiftAdmit.testOpcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        ((do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .lt ctx.link.names) [left, right] [] d) <|> none) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    cases hx : (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .lt ctx.link.names) [left, right] [] d :
          Option FullBeam.Instr) with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      obtain rfl := Option.some.inj hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      exact ⟨_, _, _, rfl, .requireComparison _ _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        ((do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .ge ctx.link.names) [left, right] [] d) <|> none) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    cases hx : (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .ge ctx.link.names) [left, right] [] d :
          Option FullBeam.Instr) with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      obtain rfl := Option.some.inj hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      exact ⟨_, _, _, rfl, .requireComparison _ _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        ((do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .eq ctx.link.names) [left, right] [] d) <|> none) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    cases hx : (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .eq ctx.link.names) [left, right] [] d :
          Option FullBeam.Instr) with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      obtain rfl := Option.some.inj hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      exact ⟨_, _, _, rfl, .requireComparison _ _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        ((do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .ne ctx.link.names) [left, right] [] d) <|> none) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    cases hx : (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .ne ctx.link.names) [left, right] [] d :
          Option FullBeam.Instr) with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      obtain rfl := Option.some.inj hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      exact ⟨_, _, _, rfl, .requireComparison _ _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec .requireExact [left, right] [] d) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .requireExact⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        ((do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .neExact ctx.link.names) [left, right] [] d) <|> none) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    cases hx : (do let left ← ctx.src a; let right ← ctx.src b; let d ← ctx.failTarget (.Label l); return FullBeam.Instr.exec (.requireComparison .neExact ctx.link.names) [left, right] [] d :
          Option FullBeam.Instr) with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      obtain rfl := Option.some.inj hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      exact ⟨_, _, _, rfl, .requireComparison _ _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .integer) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .float) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .number) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .pid) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .reference) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .port) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .binary) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .list) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .function) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .boolean) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩
  · rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at len
    have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
        (do let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget (.Label l); return FullBeam.Instr.exec (.typeTest .bitstring) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, args]; rfl
    rw [e] at ref
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ref
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
    obtain ⟨vs, _, t, _, rfl⟩ := hi
    exact ⟨_, _, _, rfl, .typeTest _⟩

/-! ### The `lowers` field of the admission table -/

/-- The `lowers` field: an instruction of `spec`'s opcode lowers to exactly one admitted source
instruction. -/
def LowersOk (spec : LiftAdmit.OpSpec) : Prop :=
  ∀ (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr) (l : List LiftGuard.SourceInstruction),
    ins.opcode.val = spec.opcode → spec.shape ins → LiftGuard.lowerSource ctx pc ins = some l →
    ∃ si, l = [si] ∧ LiftAdmitKinds.AdmittedSource si

set_option hygiene false in
/-- Open a `lowers` case at the reference lowering `ref` of `ins`, with `op` the opcode's value. -/
local macro "lowers_start " mem:term : tactic => `(tactic| (
  intro ctx pc ins l op _shape lowered
  simp only [LiftAdmit.specLabel, LiftAdmit.specFuncInfo, LiftAdmit.specIntCodeEnd, LiftAdmit.specCall,
    LiftAdmit.specCallLast, LiftAdmit.specCallOnly, LiftAdmit.specReturn, LiftAdmit.specMove,
    LiftAdmit.specCallExtOnly, LiftAdmit.specLine, LiftAdmit.specTestHeap,
      LiftAdmit.specCallFun, LiftAdmit.specMakeFun,
      LiftAdmit.specCallFun2, LiftAdmit.specJump, LiftAdmit.specAllocate, LiftAdmit.specAllocateHeap,
      LiftAdmit.specDeallocate, LiftAdmit.specInitYregs] at op
  obtain ⟨is, ref, rfl⟩ := f0_lowered_reference
    (List.mem_map.mpr ⟨_, $mem, op.symm⟩) lowered))

theorem lowers_label : LowersOk LiftAdmit.specLabel := by
  lowers_start LiftAdmit.mem_label
  rw [lowered_label (.inl op) ref]; exact ⟨_, rfl, .jump _⟩

theorem lowers_funcInfo : LowersOk LiftAdmit.specFuncInfo := by
  lowers_start LiftAdmit.mem_funcInfo
  rw [lowered_func_info op ref]; exact ⟨_, rfl, .raiseFunctionClause⟩

theorem lowers_intCodeEnd : LowersOk LiftAdmit.specIntCodeEnd := by
  lowers_start LiftAdmit.mem_intCodeEnd
  rw [lowered_label (.inr (.inl op)) ref]; exact ⟨_, rfl, .jump _⟩

theorem lowers_call : LowersOk LiftAdmit.specCall := by
  lowers_start LiftAdmit.mem_call
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered_call_nontail op ref
  exact ⟨_, rfl, .callLocal _ _ _ (.inr rfl)⟩

theorem lowers_callLast : LowersOk LiftAdmit.specCallLast := by
  lowers_start LiftAdmit.mem_callLast
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered_call_local (.inl op) ref
  exact ⟨_, rfl, .callLocal _ _ _ (.inl rfl)⟩

theorem lowers_callOnly : LowersOk LiftAdmit.specCallOnly := by
  lowers_start LiftAdmit.mem_callOnly
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered_call_local (.inr op) ref
  exact ⟨_, rfl, .callLocal _ _ _ (.inl rfl)⟩

theorem lowers_return : LowersOk LiftAdmit.specReturn := by
  lowers_start LiftAdmit.mem_return
  obtain ⟨_, rfl⟩ := lowered_return op ref
  exact ⟨_, rfl, .ret 0⟩

theorem lowers_move : LowersOk LiftAdmit.specMove := by
  lowers_start LiftAdmit.mem_move
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := lowered_move op ref
  exact ⟨_, rfl, .exec _ _ _ _ .move .noFail⟩

theorem lowers_callExtOnly : LowersOk LiftAdmit.specCallExtOnly := by
  lowers_start LiftAdmit.mem_callExtOnly
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := lowered_call_ext_only op ref
  exact ⟨_, rfl, .callExtTail _ _ _⟩

theorem lowers_line : LowersOk LiftAdmit.specLine := by
  lowers_start LiftAdmit.mem_line
  rw [lowered_label (.inr (.inr op)) ref]; exact ⟨_, rfl, .jump _⟩

theorem lowers_testHeap : LowersOk LiftAdmit.specTestHeap := by
  lowers_start LiftAdmit.mem_testHeap
  obtain ⟨_, _, _, _, _, rfl⟩ := lowered_test_heap op ref
  exact ⟨_, rfl, .exec _ _ _ _ (.gcSafepoint _) .noFail⟩

theorem lowers_makeFun : LowersOk LiftAdmit.specMakeFun := by
  lowers_start LiftAdmit.mem_makeFun
  obtain ⟨_, _, _, rfl⟩ := lowered_make_fun op ref
  exact ⟨_, rfl, .makeFun _ _ _⟩

theorem lowers_callFun : LowersOk LiftAdmit.specCallFun := by
  lowers_start LiftAdmit.mem_callFun
  obtain ⟨_, _, rfl⟩ := lowered_call_fun (.inl op) ref
  exact ⟨_, rfl, .callFun _ _⟩

theorem lowers_callFun2 : LowersOk LiftAdmit.specCallFun2 := by
  lowers_start LiftAdmit.mem_callFun2
  obtain ⟨_, _, rfl⟩ := lowered_call_fun (.inr op) ref
  exact ⟨_, rfl, .callFun _ _⟩

theorem lowers_jump : LowersOk LiftAdmit.specJump := by
  lowers_start LiftAdmit.mem_jump
  obtain ⟨_, _, _, _, rfl⟩ := lowered_jump op ref
  exact ⟨_, rfl, .jump _⟩
theorem lowers_allocate : LowersOk LiftAdmit.specAllocate := by
  lowers_start LiftAdmit.mem_allocate
  rw [lowered_frame_inert (.inl op) ref]; exact ⟨_, rfl, .jump _⟩

theorem lowers_deallocate : LowersOk LiftAdmit.specDeallocate := by
  lowers_start LiftAdmit.mem_deallocate
  rw [lowered_frame_inert (.inr op) ref]; exact ⟨_, rfl, .jump _⟩

theorem lowers_allocateHeap : LowersOk LiftAdmit.specAllocateHeap := by
  lowers_start LiftAdmit.mem_allocateHeap
  obtain ⟨n, hp, k, h⟩ := _shape
  have e : Frontend.lowerInstruction ctx pc ins = some [.exec (.gcSafepoint hp.val) [] []] := by
    simp only [Frontend.lowerInstruction, op, h]; rfl
  rw [e] at ref
  obtain rfl := (Option.some.inj ref).symm
  exact ⟨_, rfl, .exec _ _ _ _ (.gcSafepoint _) .noFail⟩

theorem lowers_initYregs : LowersOk LiftAdmit.specInitYregs := by
  lowers_start LiftAdmit.mem_initYregs
  obtain ⟨items, h, _⟩ := _shape
  have e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
      (do let dsts ← items.val.mapM Frontend.yRegister; return FullBeam.Instr.exec (.nilFill dsts.length) [] dsts) := by
    simp only [Frontend.lowerInstruction, op, h]; rfl
  rw [e] at ref
  simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ref
  obtain ⟨_, ⟨ds, _, rfl⟩, rfl⟩ := ref
  exact ⟨_, rfl, .exec _ _ _ _ (.nilFill _) .noFail⟩

theorem lowers_test {o : Nat} (member : o ∈ LiftAdmit.testOpcodes) : LowersOk (LiftAdmit.specTest o) := by
  intro ctx pc ins l op shape lowered
  simp only [LiftAdmit.specTest] at op shape
  obtain ⟨is, ref, rfl⟩ := f0_lowered_reference
    (List.mem_map.mpr ⟨_, LiftAdmit.mem_test member, op.symm⟩) lowered
  obtain ⟨p, srcs, fail, rfl, hp⟩ := lowered_test member op shape ref
  refine ⟨_, rfl, .exec _ _ _ _ hp ?_⟩
  cases fail
  · exact .noFail
  · exact .label _

/-- **The `lowers` field of every entry.** -/
theorem lowers_all : ∀ spec ∈ LiftAdmit.admittedSpecs, LowersOk spec :=
  LiftAdmit.forall_spec lowers_label lowers_funcInfo lowers_intCodeEnd lowers_call lowers_callLast
    lowers_callOnly lowers_return lowers_move lowers_callExtOnly lowers_line lowers_testHeap
    lowers_callFun lowers_makeFun lowers_callFun2 lowers_jump
    lowers_allocate lowers_allocateHeap lowers_deallocate lowers_initYregs
    (fun _ member => lowers_test member)

/-- An admitted instruction lowers to exactly one admitted source instruction. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftAdmit.Admitted.lowers {ins : beamc_core.beam.BeamInstr} (h : LiftAdmit.Admitted ins)
    {ctx : Frontend.Context} {pc : Nat} {l : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ si, l = [si] ∧ LiftAdmitKinds.AdmittedSource si := by
  obtain ⟨spec, mem, op, shape, _⟩ := h
  exact lowers_all spec mem ctx pc ins l op shape lowered

open FullMachine in
/-- The source image of a GC safepoint is the safepoint itself: record resolution, closure-name
canonicalization and the closure tail fold leave it unchanged. -/
theorem image_gcSafepoint {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {w : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec (.gcSafepoint w) [] [])) instruction) :
    instruction = .reference (.exec (.gcSafepoint w) [] []) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords]

end BeamcProofs.Top.LiftHopGeneric
