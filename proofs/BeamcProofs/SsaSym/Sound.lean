import BeamcProofs.SsaSym.Denote

/-!
# Group 1 statements' shared definitions

What `instr_sym` / `term_sym` results say about the `CoreToFullSsa` rows, at a state whose
operand registers the symbols denote.
-/

namespace BeamcProofs.SsaSym

open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)

/-- The operand symbols denote the values the lowered row reads: symbol `syms[k]` denotes
the register of SSA value `uses[k]`. -/
def ArgsDenote (ar : Arena) (E : Env) (entry : List ssa.ValId) (regs : RegFile)
    (uses : List ssa.ValId) (syms : List Nat) : Prop :=
  List.Forall₂ (fun u a => denote ar E a = regs (slot entry u)) uses syms

/-- Arguments and mode of a direct call row (`callDirect`, `callWorker`, `callImport`). -/
def callArgs : Term → Option (List Operand × CallMode)
  | .callDirect _ args mode | .callWorker _ _ args mode | .callImport _ _ args mode =>
    some (args, mode)
  | _ => none

/-- Operands and written register of a returning dynamic call row (`callApply`): the module, the function, then the
call's arguments. Not a `callArgs` row: a terminator's tail call through `callApply` is not a direct call. -/
def applyArgs : Term → Option (List Operand × List Nat)
  | .callApply m fn args (.keep dst) => some (m :: fn :: args, [dst])
  | .callClosure fn args (.keep dst) => some (fn :: args, [dst])
  | _ => none

/-- Arguments and written registers of an effect row (a rule 6 barrier on the source side): a
returning call row (`callArgs`, the registers its mode writes; `applyArgs`) or a `send` primitive with no
failure exit. A tail call is not an effect row. -/
def effectArgs : Block → Option (List Operand × List Nat)
  | .control t =>
    match callArgs t with
    | some (args, .keep dst) => some (args, [dst])
    | some (args, .keepMany dsts) => some (args, dsts)
    | _ => applyArgs t
  | .prim ⟨.send, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.makeFun _, args, writes, none⟩ => some (args, writes)
  | .ext (.primitive (.test (.typeTest .functionArity) _) args writes none) => some (args, writes)
  | .ext (.primitive (.test .hasMapFields _) args writes none) => some (args, writes)
  | .prim ⟨.getMapElements, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.putMapAssoc, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.putMapExact, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.updateRecord _ _, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.floatFromTerm, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.floatUnbox, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.floatBox, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.floatArith _, args, writes, none⟩ => some (args, writes)
  | .prim ⟨.floatNegate, args, writes, none⟩ => some (args, writes)
  | .ext (.nifStart m f a _ writes _) => some ([m, f, a], writes)
  | _ => none

/-- What `instr_sym`'s result says about the lowered row `row`. A `marker` row's trace and
next process depend only on the process: every state with the same process steps to its
own next row with that trace and process, whatever its registers, handlers or stack. -/
def InstrSound (runtime : Runtime World) (p : Program) (s : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (ar : Arena) (E : Env)
    (syms : List Nat) (r : InstrSym) (row : Block) : Prop :=
  let defined (dst : ssa.ValId) (v : FullVal) : State World :=
    s.advance.withRegs (s.frame.regs.write (slot entry dst) v)
  match r.kind, r.defs with
  | .pure, [(dst, sym)] =>
    exec runtime p s row =
      match denote ar E sym with
      | some v => .next [] (defined dst v)
      | none => .stuck
  | .fallible, [(dst, sym)] =>
    ∃ target, r.exit = some target ∧
      exec runtime p s row =
        match denoteFails ar E r.fails, denote ar E sym with
        | some false, some v => .next [] (defined dst v)
        | some true, _ => jump runtime s (blockPc f base target.val)
        | _, _ => .stuck
  | .raising, [(dst, sym)] =>
    exec runtime p s row =
      match denoteFails ar E r.fails, denote ar E sym with
      | some false, some v => .next [] (defined dst v)
      | some true, _ => s.raise (denoteFailExc ar E r.fails)
      | _, _ => .stuck
  | .effect, defs =>
    -- An effect with an exception edge (U1, `CallBif` with `exc`) says nothing here: its row
    -- is the rule 8 barrier-row lemma's, with the call's outcome from rule 6.
    match r.exit with
    | none =>
      ∃ args, effectArgs row = some (args, defs.map fun d => slot entry d.1) ∧
        args.mapM (Operand.read s.frame.regs) = denoteAll ar E syms
    | some _ => True
  | .marker, _ =>
    ∃ tr process, ∀ s' : State World, s'.process = s.process →
      exec runtime p s' row = .next tr { s'.advance with process }
  | .unsupported, _ => True
  | _, _ => False

/-- The edge a `goto` takes on condition `c`. -/
def TermSym.pick : TermSym → Bool → Option (ssa.BlockId × List Nat)
  | .goto _ [e], _ => some e
  | .goto _ [e0, e1], c => some (if c then e0 else e1)
  | _, _ => none

/-- What `term_sym`'s result says about the lowered terminator `t`. -/
def TermSound (runtime : Runtime World) (p : Program) (s : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (ar : Arena) (E : Env)
    (ts : TermSym) (t : Term) : Prop :=
  match ts with
  | .goto cond _ =>
    let condition := if cond = NONE then some (FullVal.bool true) else denote ar E cond
    execTerm runtime p s t =
      match condition with
      | some (.bool c) =>
        match ts.pick c with
        | some (target, args) =>
          match denoteAll ar E args, f.blocks.val[target.val]? with
          | some vals, some b =>
            jump runtime
              (s.withRegs (((b.params.val.map (slot entry)).zip vals).foldl
                (fun regs (d, v) => regs.write d v) s.frame.regs))
              (blockPc f base target.val)
          | _, _ => .stuck
        | none => .stuck
      | _ => .stuck
  | .ret syms =>
    execTerm runtime p s t =
      match denoteAll ar E syms with
      | some vs => returnValues s vs
      | none => .stuck
  | .tailCall _ syms =>
    ∃ args, callArgs t = some (args, .tail) ∧
      args.mapM (Operand.read s.frame.regs) = denoteAll ar E syms
  | .unreachable => execTerm runtime p s t = .stuck
  | .unsupported => True

end BeamcProofs.SsaSym
