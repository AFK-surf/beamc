/-
# `MachRel.Cert.WellFormed`: what the certificate promises beyond `MachRel`

`MachRel` (`Sim/MachRel.lean`) leaves these facts to the certificate's well-formedness (its header,
"Left to the certificate's well-formedness"). They are what `mach_verify::linear` checks for every
function, stated over the certificate `Cert`, the Mach program `Prog`, the lowered SSA program
`p` and its `FullSsa` translation `code`:

* **placement**: the function's SSA source is a function of `p` at its module base
  (`CoreToFullSsa.ModuleFunctionAt`), its module agrees with `prog.modAtom`, `fc.entry` is its
  entry block's parameters, and the `FullSsa` row at each of its points is the full-form
  (`programExt`, lead ruling 12-10) lowering of the instruction or terminator there
  (`loweredInstr`, `loweredTerm`: `instrExt` / `termBlockExt`). With
  `programExt p external = some code` these follow from `placed` by the module layout; that
  layout lemma is not written yet, so the fields state them;
* **boundaries**: every certified boundary is a row of the function, every return point follows a
  call row;
* **completeness**: every value read at a row has a location there, and a location at the next
  row (or at an edge target, outside its parameters) has one at the current row; so every value
  used at or after a row has a location there, by induction along the run. A value live across a
  call has a location across it;
* **roots**: a `Term` value kept across a call is in that call's StackMap row;
* **locations**: slot offsets are multiples of 8 and lie below the CSR / LR save area; registers
  are not pinned; locations across a call in a register are CSRs;
* **frames**: the target's parity (`frame + raPush ≡ 0 mod 16`, or a frameless function); an
  AArch64 caller has a nonzero frame (so its return address is in the LR slot);
* **entry**: none here. Every boundary is after the function's entry template
  (`MachRel.entered`): the entry template (`Sim/F0/Entry.lean`) runs from op 0 to the first row's
  boundary, so a silent first row and the rows after it share that boundary.

`FuncCert.WellFormed.instr_row` / `term_row` give the `FullSsa` row at a certified point, the
form the template lemmas take.
-/
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.MachRel

open BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc ModuleFunctionAt programLink instrOperands
  instrDests instrExt termBlockExt)
open MachEv

/-- The SSA values a terminator reads. -/
def termUses : ssa.SsaTerm → List ssa.ValId
  | .Return vs => vs.val
  | .Jump _ args => args.val
  | .Branch c _ ys _ ns => c :: ys.val ++ ns.val
  | .Switch v _ cases _ da => v :: cases.val.flatMap (fun c => c.args.val) ++ da.val
  | .TailCallDirect _ args => args.val
  | .TailCallBif _ _ args => args.val
  | .TailCallFun g args => g :: args.val
  | .TailCallApply m n args => m :: n :: args.val
  | .Raise _ r => [r]
  | .Unreachable => []

/-- The intra-function edges of a terminator: target block and arguments. -/
def termEdges : ssa.SsaTerm → List (ssa.BlockId × List ssa.ValId)
  | .Jump t args => [(t, args.val)]
  | .Branch _ t ys e ns => [(t, ys.val), (e, ns.val)]
  | .Switch _ _ cases d da => cases.val.map (fun c => (c.target, c.args.val)) ++ [(d, da.val)]
  | _ => []

/-- A row that calls and returns to the next row (lowered to a returning `FullSsa` call). -/
def IsCall : ssa.SsaInstr → Bool
  | .CallDirect .. | .CallBif .. | .CallApply .. | .CallFun .. => true
  | .Prim _ (.Bif ..) _ _ => true
  | _ => false

namespace FuncCert

/-- `FullSsa` row `pc` is instruction `ins` of the function. -/
def InstrAt (fc : FuncCert) (pc : Nat) (ins : ssa.SsaInstr) : Prop :=
  ∃ row blk col, fc.fn.blocks.val[row]? = some blk ∧ blk.instrs.val[col]? = some ins ∧
    pc = blockPc fc.fn fc.base row + col

/-- `FullSsa` row `pc` is the terminator `term` of a block of the function. -/
def TermAt (fc : FuncCert) (pc : Nat) (term : ssa.SsaTerm) : Prop :=
  ∃ row blk, fc.fn.blocks.val[row]? = some blk ∧ blk.term = term ∧
    pc = blockPc fc.fn fc.base row + blk.instrs.val.length

/-- `FullSsa` row `pc` is a row of the function. -/
def RowAt (fc : FuncCert) (pc : Nat) : Prop :=
  (∃ ins, fc.InstrAt pc ins) ∨ ∃ term, fc.TermAt pc term

end FuncCert

/-- A value location the certificate may use in function `g`: a spill slot 8-aligned below the
save area, a register that is not pinned (SP, `ctx`, heap top, return-address register), or an
immediate. -/
def LocOk (arch : Arch) (prog : Prog) (g : Nat) : VLoc → Prop
  | .at (.slot off) => off % 8 = 0 ∧ off + 8 + F0.saveBytes arch prog g ≤ prog.frameSize g ∧
    prog.frameSize g < 2 ^ 31
  | .at (.reg r) => r ≠ arch.spReg ∧ r ≠ arch.ctxReg ∧ r ≠ arch.heapReg ∧ arch.raReg ≠ some r
  | .imm _ => True

/-- **The well-formedness of one function's certificate** (function `g` of `prog`).

A hand-written Lean mirror of the linear checker's per-function state of `linear_check`
(`crates/beamc-core/src/mach_verify/linear/mod.rs:89`) and its table (`table.rs`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure FuncCert.WellFormed (arch : Arch) (prog : Prog) (p : ssa.SsaProgram)
    (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (code : Program)
    (g : Nat) (fc : FuncCert) : Prop where
  /-- Placement. -/
  member : fc.fn ∈ p.functions.val
  placed : ModuleFunctionAt p fc.fn fc.base
  modAtom : fc.modAtom = fc.fn.mod_atom.val ∧ prog.modAtom g = fc.modAtom
  entryParams : ∃ blk, fc.fn.blocks.val.head? = some blk ∧ blk.params.val = fc.entry
  /-- The `FullSsa` rows are the full-form lowering (`programExt`). -/
  loweredInstr : ∀ pc ins, fc.InstrAt pc ins → ∃ blk resume,
    (code.blocks fc.modAtom)[pc]? = some blk ∧
      instrExt (.ofProgram p) fc.fn fc.base fc.entry ins (programLink p funIndex) resume = some blk
  loweredTerm : ∀ pc term, fc.TermAt pc term → ∃ blk,
    (code.blocks fc.modAtom)[pc]? = some blk ∧
      termBlockExt fc.fn fc.base fc.entry term (programLink p funIndex) pc = some blk
  /-- Boundaries are rows; return points follow call rows. -/
  boundaries : ∀ pc k, fc.opAt pc = some k → fc.RowAt pc
  returnPoints : ∀ pc k, fc.retOpAt pc = some k →
    0 < pc ∧ ∃ ins, fc.InstrAt (pc - 1) ins ∧ IsCall ins = true
  /-- Completeness: values read at a row have a location there. A `Branch` fused with the comparison
  before it has no boundary (`opAt = none`): its reads and edges are the comparison row's. -/
  usesInstr : ∀ pc ins, fc.InstrAt pc ins → ∀ id ∈ instrOperands ins, (fc.loc pc id).isSome
  usesTerm : ∀ pc term, fc.TermAt pc term → (fc.opAt pc).isSome →
    ∀ id ∈ termUses term, (fc.loc pc id).isSome
  /-- Completeness, backwards along the next row and along edges. -/
  flowInstr : ∀ pc ins, fc.InstrAt pc ins → ∀ id, id ∉ instrDests ins →
    (fc.loc (pc + 1) id).isSome → (fc.loc pc id).isSome
  flowEdge : ∀ pc term, fc.TermAt pc term → (fc.opAt pc).isSome →
    ∀ target args, (target, args) ∈ termEdges term →
    ∀ blk, fc.fn.blocks.val[target.val]? = some blk → ∀ id, id ∉ blk.params.val →
      (fc.loc (blockPc fc.fn fc.base target.val) id).isSome → (fc.loc pc id).isSome
  /-- Values live across a call have a location across it, and the call has a return point. -/
  across : ∀ pc ins, fc.InstrAt pc ins → IsCall ins = true →
    (fc.retOpAt (pc + 1)).isSome ∧
    ∀ id, id ∉ instrDests ins → (fc.loc (pc + 1) id).isSome → (fc.locAcross (pc + 1) id).isSome
  /-- `Term` values kept across a call are roots of its StackMap row. -/
  roots : ∀ pc id l k, fc.locAcross pc id = some (.at l) → SsaSym.TyIs fc.fn id .Term →
    fc.retOpAt pc = some k → ∃ rs, prog.stackRoots g k = some rs ∧ l ∈ rs
  /-- Locations. -/
  locs : ∀ pc id l, fc.loc pc id = some l → LocOk arch prog g l
  locsAcross : ∀ pc id l, fc.locAcross pc id = some l →
    LocOk arch prog g l ∧ ∀ r, l = .at (.reg r) → r ∈ arch.csrs
  /-- Frames: the target's parity, and AArch64 callers keep their return address in the frame. -/
  parity : prog.frameSize g = 0 ∨ (prog.frameSize g + arch.raPush) % 16 = 0
  callerFrame : arch.lr.isSome = true → (∃ pc k, fc.retOpAt pc = some k) → prog.frameSize g ≠ 0

/-- **`Cert.WellFormed`**: every certified function is a function of `prog` and its certificate
is well-formed. -/
def Cert.WellFormed (arch : Arch) (prog : Prog) (p : ssa.SsaProgram)
    (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (code : Program)
    (cert : Cert) : Prop :=
  ∀ g fc, cert.funcs g = some fc → g < prog.funcs.length ∧ fc.WellFormed arch prog p funIndex code g

namespace FuncCert.WellFormed

variable {arch : Arch} {prog : Prog} {p : ssa.SsaProgram}
  {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {code : Program} {g : Nat}
  {fc : FuncCert}

/-- The `FullSsa` row of a certified instruction is its lowering. -/
theorem instr_row (wf : fc.WellFormed arch prog p funIndex code g) {pc : Nat} {ins : ssa.SsaInstr}
    (at_ : fc.InstrAt pc ins) :
    ∃ blk resume, (code.blocks fc.modAtom)[pc]? = some blk ∧
      instrExt (.ofProgram p) fc.fn fc.base fc.entry ins (programLink p funIndex) resume = some blk :=
  wf.loweredInstr pc ins at_

/-- The `FullSsa` row of a certified terminator is its lowering. -/
theorem term_row (wf : fc.WellFormed arch prog p funIndex code g) {pc : Nat} {term : ssa.SsaTerm}
    (at_ : fc.TermAt pc term) :
    ∃ blk, (code.blocks fc.modAtom)[pc]? = some blk ∧
      termBlockExt fc.fn fc.base fc.entry term (programLink p funIndex) pc = some blk :=
  wf.loweredTerm pc term at_

end FuncCert.WellFormed

end BeamcProofs.Sim.MachRel
