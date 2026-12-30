import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.Specret

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)

private theorem read_row {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok x) :
    v.val[k.val]? = some x := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

/-- The only permitted call is the checked self call. Every other row must
pass the extracted replayability classifier. -/
def Admitted (f : ssa.SsaFunction) (instr : ssa.SsaInstr) : Prop :=
  opt.specret.self_call instr f.id = ok true ∨ opt.specret.replayable instr = ok true

/-- A replayable primitive has no failure continuation and passes the same
primitive-purity test used by the production optimizer. -/
theorem replayable_prim {dst op args fail}
    (pass : opt.specret.replayable (.Prim dst op args fail) = ok true) :
    fail = none ∧ opt.ir.is_pure_prim op = ok true := by
  cases fail <;> simp_all [opt.specret.replayable, core.option.Option.is_none]

/-- Replayable rows exclude external or indirect calls, closures, sends,
and all receive instructions. Recursive calls are accounted for separately. -/
theorem replayable_no_effectful_row {instr : ssa.SsaInstr}
    (pass : opt.specret.replayable instr = ok true) :
    match instr with
    | .CallDirect .. | .CallBif .. | .CallApply .. | .CallFun .. | .MakeFun ..
    | .Send .. | .RecvPeek .. | .RecvWait .. | .RecvRemove => False
    | _ => True := by
  cases instr <;> first | trivial | simp [opt.specret.replayable] at pass

private structure BlockPrefix (f : ssa.SsaFunction) (block : ssa.SsaBlock)
    (initialValid : Bool) (initialCalls initialArith : U32)
    (valid : Bool) (calls arith : U32) (cursor : Usize) : Prop where
  bound : cursor.val ≤ block.instrs.val.length
  wasValid : valid = true → initialValid = true
  accepted : valid = true → ∀ j instr, j < cursor.val → block.instrs.val[j]? = some instr → Admitted f instr
  callsSeen : initialCalls.val < calls.val →
    ∃ j instr, j < cursor.val ∧ block.instrs.val[j]? = some instr ∧ opt.specret.self_call instr f.id = ok true
  arithSeen : initialArith.val < arith.val →
    ∃ j instr, j < cursor.val ∧ block.instrs.val[j]? = some instr ∧ opt.specret.is_term_arith f instr = ok true

private theorem BlockPrefix.advance {f block startValid startCalls startArith valid calls arith cursor}
    (prior : BlockPrefix f block startValid startCalls startArith valid calls arith cursor)
    {instr : ssa.SsaInstr} (row : block.instrs.val[cursor.val]? = some instr)
    {next : Usize} (advance : cursor + 1#usize = ok next)
    {valid' : Bool} {calls' arith' : U32}
    (admission : valid' = true → valid = true ∧ Admitted f instr)
    (call : calls' = calls ∨ opt.specret.self_call instr f.id = ok true)
    (arithmetic : arith' = arith ∨ opt.specret.is_term_arith f instr = ok true) :
    BlockPrefix f block startValid startCalls startArith valid' calls' arith' next := by
  have cursorNext := add1_ok _ _ advance
  have index : cursor.val < block.instrs.val.length := (List.getElem?_eq_some_iff.mp row).1
  refine ⟨by omega, fun pass => prior.wasValid (admission pass).1, ?_, ?_, ?_⟩
  · intro pass j other below atRow
    obtain ⟨was, admitted⟩ := admission pass
    by_cases previous : j < cursor.val
    · exact prior.accepted was j other previous atRow
    · have same : j = cursor.val := by omega
      subst j
      rw [row] at atRow
      cases atRow
      exact admitted
  · intro increased
    rcases call with rfl | found
    · obtain ⟨j, other, below, lookup, called⟩ := prior.callsSeen increased
      exact ⟨j, other, by omega, lookup, called⟩
    · exact ⟨cursor.val, instr, by omega, row, found⟩
  · intro increased
    rcases arithmetic with rfl | found
    · obtain ⟨j, other, below, lookup, seen⟩ := prior.arithSeen increased
      exact ⟨j, other, by omega, lookup, seen⟩
    · exact ⟨cursor.val, instr, by omega, row, found⟩

private theorem scan_instructions {f block valid calls arith term valid' calls' arith'}
    (run : opt.specret.scan_candidate_block_loop f block valid calls arith 0#usize =
      ok (term, valid', calls', arith')) :
    term = block.term ∧ BlockPrefix f block valid calls arith valid' calls' arith' block.instrs.len := by
  unfold opt.specret.scan_candidate_block_loop at run
  refine loop_partial _ (fun (v, c, a, i) => BlockPrefix f block valid calls arith v c a i)
    (fun (t, v, c, a) => t = block.term ∧ BlockPrefix f block valid calls arith v c a block.instrs.len)
    ?_ _ ?_ _ run
  · rintro ⟨v, c, a, i⟩ prior
    constructor
    · intro finish stop
      simp only [opt.specret.scan_candidate_block_loop.body] at stop
      split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
      · rename_i noMore
        cases Result.ok_injective stop
        have eq : i = block.instrs.len := by
          apply UScalar.eq_of_val_eq
          have below := prior.bound
          scalar_tac
        subst i
        exact ⟨rfl, prior⟩
    · rintro ⟨nextValid, nextCalls, nextArith, next⟩ step
      simp only [opt.specret.scan_candidate_block_loop.body] at step
      split at step
      · obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨isCall, call, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨v', c'⟩, updated, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨isArith, arithmetic, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨a', counted, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        apply prior.advance (read_row read) advanced
        · intro pass
          cases isCall with
          | true =>
            simp only [ite_true] at updated
            obtain ⟨_, _, updated⟩ := (bind_eq_ok _ _ _).mp updated
            cases Result.ok_injective updated
            exact ⟨pass, .inl call⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at updated
            obtain ⟨_, replay, updated⟩ := (bind_eq_ok _ _ _).mp updated
            cases Result.ok_injective updated
            exact ⟨(Bool.and_eq_true_iff.mp pass).1, .inr (by simpa [(Bool.and_eq_true_iff.mp pass).2] using replay)⟩
        · cases isCall with
          | true => exact .inr call
          | false =>
            simp only [Bool.false_eq_true, ite_false] at updated
            obtain ⟨_, _, updated⟩ := (bind_eq_ok _ _ _).mp updated
            cases Result.ok_injective updated
            exact .inl rfl
        · cases isArith with
          | true => exact .inr arithmetic
          | false => exact .inl (Result.ok_injective counted).symm
      · cases Result.ok_injective step
  · refine ⟨by scalar_tac, id, ?_, ?_, ?_⟩
    · intro _ j instr lower _
      scalar_tac
    · omega
    · omega

/-- Successful production block recognition checks every row in order.
An increased count names a corresponding recursive or arithmetic row. -/
theorem scan_block_sound {f block valid calls arith valid' calls' arith'}
    (run : opt.specret.scan_candidate_block f block valid calls arith = ok (valid', calls', arith')) :
    (valid' = true → valid = true ∧ opt.specret.candidate_term block.term = ok true ∧
      ∀ instr ∈ block.instrs.val, Admitted f instr) ∧
    (calls.val < calls'.val → ∃ instr ∈ block.instrs.val, opt.specret.self_call instr f.id = ok true) ∧
    (arith.val < arith'.val → ∃ instr ∈ block.instrs.val, opt.specret.is_term_arith f instr = ok true) := by
  simp only [opt.specret.scan_candidate_block] at run
  obtain ⟨⟨term, v, c, a⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨accepted, verdict, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨rfl, history⟩ := scan_instructions scanned
  refine ⟨?_, ?_, ?_⟩
  · intro pass
    obtain ⟨vor, termOK⟩ := Bool.and_eq_true_iff.mp pass
    refine ⟨history.wasValid vor, by simpa [termOK] using verdict, ?_⟩
    intro instr member
    obtain ⟨j, row⟩ := List.mem_iff_getElem?.mp member
    have below := (List.getElem?_eq_some_iff.mp row).1
    exact history.accepted vor j instr (by simpa using below) row
  · intro inc
    obtain ⟨_, instr, _, row, called⟩ := history.callsSeen inc
    exact ⟨instr, List.mem_of_getElem? row, called⟩
  · intro inc
    obtain ⟨_, instr, _, row, arithmetic⟩ := history.arithSeen inc
    exact ⟨instr, List.mem_of_getElem? row, arithmetic⟩

private structure CandidatePrefix (f : ssa.SsaFunction) (valid : Bool) (calls arith : U32) (i : Usize) : Prop where
  bound : i.val ≤ f.blocks.val.length
  admitted : valid = true → ∀ j block, j < i.val → f.blocks.val[j]? = some block →
    opt.specret.candidate_term block.term = ok true ∧ ∀ instr ∈ block.instrs.val, Admitted f instr
  callsSeen : 0 < calls.val → ∃ j block, j < i.val ∧ f.blocks.val[j]? = some block ∧
    ∃ instr ∈ block.instrs.val, opt.specret.self_call instr f.id = ok true
  arithSeen : 0 < arith.val → ∃ j block, j < i.val ∧ f.blocks.val[j]? = some block ∧
    ∃ instr ∈ block.instrs.val, opt.specret.is_term_arith f instr = ok true

private theorem scan_function {f : ssa.SsaFunction} {v c a}
    (run : opt.specret.candidate_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types true 0#u32 0#u32 0#usize = ok (v, c, a)) :
    CandidatePrefix f v c a f.blocks.len := by
  unfold opt.specret.candidate_loop at run
  refine loop_partial _ (fun (valid, calls, arith, i) => CandidatePrefix f valid calls arith i)
    (fun (valid, calls, arith) => CandidatePrefix f valid calls arith f.blocks.len) ?_ _ ?_ _ run
  · rintro ⟨valid, calls, arith, i⟩ prior
    constructor
    · intro out stop
      simp only [opt.specret.candidate_loop.body] at stop
      split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
      · rename_i noMore
        cases Result.ok_injective stop
        have same : i = f.blocks.len := by
          apply UScalar.eq_of_val_eq
          have below := prior.bound
          scalar_tac
        subst i
        exact prior
    · rintro ⟨nextValid, nextCalls, nextArith, next⟩ advance
      simp only [opt.specret.candidate_loop.body] at advance
      split at advance
      · obtain ⟨block, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨valid', calls', arith'⟩, scan, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨next', added, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        obtain ⟨admitted, called, arithmetic⟩ := scan_block_sound scan
        have inc := add1_ok _ _ added
        have row := read_row read
        have bound := (List.getElem?_eq_some_iff.mp row).1
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro pass j other below atRow
          obtain ⟨was, eligible, allowed⟩ := admitted pass
          by_cases earlier : j < i.val
          · exact prior.admitted was j other earlier atRow
          · have same : j = i.val := by omega
            subst j
            rw [row] at atRow
            cases atRow
            exact ⟨eligible, allowed⟩
        · intro positive
          by_cases earlier : 0 < calls.val
          · obtain ⟨j, other, below, atRow, found⟩ := prior.callsSeen earlier
            exact ⟨j, other, by omega, atRow, found⟩
          · exact ⟨i.val, block, by omega, row, called (by omega)⟩
        · intro positive
          by_cases earlier : 0 < arith.val
          · obtain ⟨j, other, below, atRow, found⟩ := prior.arithSeen earlier
            exact ⟨j, other, by omega, atRow, found⟩
          · exact ⟨i.val, block, by omega, row, arithmetic (by omega)⟩
      · cases Result.ok_injective advance
  · refine ⟨by scalar_tac, ?_, ?_, ?_⟩
    · intro _ j block below _
      scalar_tac
    · intro positive
      scalar_tac
    · intro positive
      scalar_tac

/-- A production candidate has a single Term result, a nonempty non-NIF
body, and an admissible instruction and terminator at every original row. -/
structure WorkerCandidate (p : ssa.SsaProgram) (wi : Usize) where
  worker : ssa.SsaFunction
  functionRow : p.functions.val[wi.val]? = some worker
  resultType : worker.ret_types.val = [.Term]
  blocksNonempty : worker.blocks.val ≠ []
  nonNif : opt.callgraph.is_nif_stub worker = ok false
  admitted : ∀ block ∈ worker.blocks.val,
    opt.specret.candidate_term block.term = ok true ∧ ∀ instr ∈ block.instrs.val, Admitted worker instr
  hasSelfCall : ∃ block ∈ worker.blocks.val,
    ∃ instr ∈ block.instrs.val, opt.specret.self_call instr worker.id = ok true
  hasArithmetic : ∃ block ∈ worker.blocks.val,
    ∃ instr ∈ block.instrs.val, opt.specret.is_term_arith worker instr = ok true

/-- A positive result from the production candidate scan supplies the
actual function row and both required witnesses. -/
theorem candidate_sound {p : ssa.SsaProgram} {wi : Usize}
    (run : opt.specret.candidate p wi = ok true) : Nonempty (WorkerCandidate p wi) := by
  simp only [opt.specret.candidate] at run
  obtain ⟨f, lookup, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · simp at run
  · rename_i single
    obtain ⟨ret, retRow, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨different, term, run⟩ := (bind_eq_ok _ _ _).mp run
    cases different
    case true => simp at run
    case false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨empty, rows, run⟩ := (bind_eq_ok _ _ _).mp run
      cases empty
      case true => simp at run
      case false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨nif, nifCheck, run⟩ := (bind_eq_ok _ _ _).mp run
        cases nif
        case true => simp at run
        case false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨⟨valid, calls, arith⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
          change (if valid = true then if calls > 0#u32 then ok (decide (arith > 0#u32))
            else ok false else ok false) = ok true at run
          split at run
          · rename_i validResult
            split at run
            · rename_i callsPositive
              have arithPositive : 0 < arith.val := by
                have checked : (decide (0#u32 < arith)) = true := Result.ok_injective run
                have pos := of_decide_eq_true checked
                scalar_tac
              have termType : ret = .Term := by
                cases ret <;> first | rfl | simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                  ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant] at term
              have oneResult : f.ret_types.val = [.Term] := by
                have length : f.ret_types.val.length = 1 := by simpa using single
                have first := read_row retRow
                rw [termType] at first
                have zero : (0#usize : Usize).val = 0 := rfl
                rw [zero] at first
                obtain ⟨x, row⟩ := List.length_eq_one_iff.mp length
                rw [row] at first ⊢
                simpa using first
              have hasBlocks : f.blocks.val ≠ [] := by
                intro missing
                simp [alloc.vec.Vec.is_empty, missing] at rows
              have history := scan_function scanned
              have callFound : 0 < calls.val := by scalar_tac
              obtain ⟨_, callBlock, _, callRow, called⟩ := history.callsSeen callFound
              obtain ⟨_, arithBlock, _, arithRow, arithmetic⟩ := history.arithSeen arithPositive
              refine ⟨⟨f, read_row lookup, oneResult, hasBlocks, nifCheck, ?_,
                ⟨callBlock, List.mem_of_getElem? callRow, called⟩,
                ⟨arithBlock, List.mem_of_getElem? arithRow, arithmetic⟩⟩⟩
              intro block member
              obtain ⟨j, row⟩ := List.mem_iff_getElem?.mp member
              have below := (List.getElem?_eq_some_iff.mp row).1
              exact history.admitted validResult j block (by simpa using below) row
            · simp at run
          · simp at run

end BeamcProofs.Opt.Extracted.Specret
