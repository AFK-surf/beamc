/-
# F0 templates: the certificate of a local tail call row (`tail_direct`)

`TailDirectRowOk`: the hand-written Lean mirror of the linear checker's entry `Form::TailDirect`
(`table.rs`, `crates/beamc-core/src/mach_verify/linear/`): `Moves; FrameExit FRAME (iff FRAME !=
0); TailJmpFunc callee; Trap*`, with `A(i) ~ arg i` at the jump. That the extracted `linear_check`
accepting implies it is the open scoreboard row `VERIFY-LINEAR-ROWS`.

`TailRowCert`: a certified boundary at a `TailCallDirect id args` terminator whose linked callee
(`programLink p`) is a boxed function with a certificate, and the row's `TailDirectRowOk`. Its
lowered row `TailSrc` (a `callDirect` to the callee's entry, or a `callImport` of its export for a
callee of another module) is not part of the certificate: `tailSrc_of` derives it from
`Cert.WellFormed` and the closed-world link, the export included (`programExt` resolves a name
the program defines to that function's entry, `programExt_exports_callee`).

`F0RowsT` / `HopOkT`: `F0Rows` / `HopOk` with the tail rows (gated by `tails`), and
`HopOk.toT`: every `HopOk` is a `HopOkT False`. The flight is `flight_tailDirect`
(`TailDirect.lean`).
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.ConstLit
import BeamcProofs.Sim.F0.ConsGet
import BeamcProofs.Sim.F0.Switch
import BeamcProofs.Sim.F0.CmpBranch
import Batteries.Tactic.OpenPrivate

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand programLink programExt termBlockExt termExt
  term term_tailCallDirect)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (callee exportId findEntry moduleLayout)
open private directCall operation from BeamcProofs.Opt.Extracted.CoreToFullSsa
open MachEv MachRel

variable {W : Type}

/-- **The certificate of a `TailCallDirect callee args` row** at `pc` of function `g`, calling the
certified function `callee` (certificate `fc'`): the moves, the frame exit and `TailJmpFunc
callee`; argument `i` in argument register `i`, moved from its location; the callee's entry
parameters one per argument, of the arguments' types. -/
structure TailDirectRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (callee : Nat) (fc' : FuncCert) (args : List ssa.ValId) :
    Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (kTail : Nat)
      (f : Std.U32),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ (i : Nat) (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (MovesOk arch abi prog g moves) ∧
    ExitOps prog g ops (k + moves.length) kTail ∧ ops[kTail]? = some (.TailJmpFunc f) ∧
    f.val = callee ∧ tbl.thunkOf callee = none ∧
    (∀ (i : Nat) a, args[i]? = some a → ∃ l, i < arch.cArgs.length + abi.xMax ∧
      fc.loc pc a = some l ∧ movesSrc arch moves (argSrc arch abi i) = Src.ofVLoc l)
  count : args.length = fc'.entry.length
  types : ∀ (i : Nat) a id, args[i]? = some a → fc'.entry[i]? = some id →
    ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc'.fn id ty

/-- **The lowered row of a tail call into `fc'`'s entry** (`CoreToFullSsa.term` of
`TailCallDirect` to a boxed callee, `term_boxed_local_tail`): a `callDirect` to the entry of a
callee of the same module, or a `callImport` whose export is the callee's entry (another module of
the closed world). -/
def TailSrc (code : Program) (fc fc' : FuncCert) (args : List ssa.ValId) (pc : Nat) : Prop :=
  (fc'.modAtom = fc.modAtom ∧ (code.blocks fc.modAtom)[pc]? =
      some (.control (.callDirect fc'.base (args.map (operand fc.entry)) .tail))) ∨
    ∃ m n, (code.blocks fc.modAtom)[pc]? =
      some (.control (.callImport m n (args.map (operand fc.entry)) .tail)) ∧
      code.exports m n args.length = .function fc'.base ∧ fc'.modAtom = m

/-! ## The lowered row, from the link -/

/-- **The lowered row of a `TailCallDirect` to a boxed function** `g` (entry `gpc`): a
`callDirect` to the entry when `g` is of the caller's module, else a `callImport` of `g`'s name,
which the program exports as `id`. -/
theorem lowered_tailDirect {f g : ssa.SsaFunction} {base gpc pc : Nat} {entry : List ssa.ValId}
    {p : ssa.SsaProgram} {tbl : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {blk : Block}
    (hl : (programLink (funIndex := none) p).callee id = some (g, gpc)) (boxed : g.conv = .Boxed)
    (h : termBlockExt f base entry (.TailCallDirect id args) (programLink p tbl) pc = some blk) :
    (g.mod_atom.val = f.mod_atom.val ∧
        blk = .control (.callDirect gpc (args.val.map (operand entry)) .tail)) ∨
      ((programLink (funIndex := none) p).exportId g.mod_atom.val g.fun_atom.val args.val.length = some id ∧
        blk = .control (.callImport g.mod_atom.val g.fun_atom.val
          (args.val.map (operand entry)) .tail)) := by
  have e : termBlockExt f base entry (.TailCallDirect id args) (programLink p tbl) pc =
      (term f base entry (fun _ => none) (.TailCallDirect id args) (programLink p tbl)).map
        .control := by
    first | rfl | simp [termBlockExt, termExt]
  rw [e] at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl' : (programLink p tbl).callee id = some (g, gpc) := hl
  have hd := term_tailCallDirect hl' ht
  simp only [directCall, hl', Option.bind_eq_bind, Option.bind] at hd
  rw [boxed] at hd
  try simp only [] at hd
  split_ifs at hd
  all_goals first
    | (obtain rfl := Option.some.inj hd
       first
       | exact .inl ⟨by assumption, rfl⟩
       | exact .inr ⟨by assumption, rfl⟩)
    | cases hd
    | (simp at hd)

/-- **A name the program exports resolves to its function's entry** in `programExt p e`,
whatever the imports `e`. -/
theorem programExt_exports_callee {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {e : Exports} {c : Program}
    (hc : programExt p e funIndex = some c) {id : ssa.FuncId} {g : ssa.SsaFunction} {gpc n a : Nat}
    (hl : (programLink (funIndex := none) p).callee id = some (g, gpc))
    (hx : (programLink (funIndex := none) p).exportId g.mod_atom.val n a = some id) :
    c.exports g.mod_atom.val n a = .function gpc := by
  have hx' : exportId p g.mod_atom.val n a = some id := hx
  have hxT : (programLink p funIndex).exportId g.mod_atom.val n a = some id := hx
  have hl' : callee p id = some (g, gpc) := hl
  unfold callee at hl'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl'
  obtain ⟨f, hf, hl'⟩ := hl'
  split at hl'
  · cases hl'
  · cases hfe : findEntry (moduleLayout p f.mod_atom.val) id with
    | none => simp [hfe] at hl'
    | some pc' =>
    simp only [hfe] at hl'
    cases Option.some.inj hl'
    unfold programExt at hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨code, -, hc⟩ := hc
    cases hc
    first
    | simp [hxT, hfe]
    | simp [hx, hfe]
    | simp [hx', hfe]
    | simp [programLink, hx', hfe]

/-! ## The row -/

/-- **A certified tail call boundary**: the terminator `TailCallDirect id args`, whose linked
callee is the boxed function of certified function `callee`, and the row's certificate. -/
def TailRowCert (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (p : ssa.SsaProgram)
    (cert : Cert) (g : Nat) (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (callee : Nat) (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId) (fc' : FuncCert),
    cert.funcs callee = some fc' ∧ fc.TermAt pc (.TailCallDirect id args) ∧
    (programLink (funIndex := none) p).callee id = some (fc'.fn, fc'.base) ∧ fc'.fn.conv = .Boxed ∧
    TailDirectRowOk arch abi prog tbl g fc pc callee fc' args.val

/-- **The lowered row of a certified tail call** (`TailSrc`), from `Cert.WellFormed` and the
closed-world link: the program is `programExt p e` for some imports `e`. -/
theorem tailSrc_of {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {prog : Prog} {p : ssa.SsaProgram} {code : Program} {g g' : Nat}
    {fc fc' : FuncCert} {pc : Nat} {id : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId}
    (wf : fc.WellFormed arch prog p funIndex code g) (wf' : fc'.WellFormed arch prog p funIndex code g')
    (lowered : ∃ e, programExt p e funIndex = some code)
    (tat : fc.TermAt pc (.TailCallDirect id args))
    (hl : (programLink (funIndex := none) p).callee id = some (fc'.fn, fc'.base)) (boxed : fc'.fn.conv = .Boxed) :
    TailSrc code fc fc' args.val pc := by
  obtain ⟨blk, row, low⟩ := wf.term_row tat
  have hm := wf.modAtom.1
  have hm' := wf'.modAtom.1
  rcases lowered_tailDirect hl boxed low with ⟨same, rfl⟩ | ⟨hx, rfl⟩
  · exact .inl ⟨by rw [hm, hm', same], row⟩
  · obtain ⟨e, he⟩ := lowered
    exact .inr ⟨_, _, row, programExt_exports_callee he hl hx, hm'⟩

/-- **A checked `ConstLiteral` row** (`lit_row`): its SSA form and `LitRowOk`. -/
def LitRowShape (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (dst : ssa.ValId) (lit : Std.U32), fc.InstrAt pc (.ConstLiteral dst lit) ∧
    LitRowOk arch abi prog g fc pc dst lit.val

/-- **What a literal's constant holds** at every boundary of its function: the linked literal's
value, in the boundary's heap view (B3's `LitWordRepr` on the headline; `programLink`'s literals do
not read the FunT index table). -/
def LitWords (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (p : ssa.SsaProgram)
    (g : Nat) (lit : Std.U32) : Prop :=
  ∀ (runtime : Runtime W) (bootSp : BitVec 64) (s : MachEv.State W) (t : FullMachine.State W)
    (v : FullVal), MachRel arch abi prog cert runtime bootSp s t → OffSeparated abi prog s → s.func = g →
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).literal lit.val = some v →
    FullRepr (heapView arch prog s) (s.m.env.syms (.Literal lit)) v

/-- **A certified `ConstLiteral` row**: checked, with its literal's constant (`LitWords`). -/
def LitRowCert (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (p : ssa.SsaProgram)
    (g : Nat) (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (dst : ssa.ValId) (lit : Std.U32), fc.InstrAt pc (.ConstLiteral dst lit) ∧
    LitRowOk arch abi prog g fc pc dst lit.val ∧ LitWords W arch abi prog cert p g lit

/-- The SSA instruction of a `cons_get` row. -/
def consInstr (tail : Bool) (dst list : ssa.ValId) : ssa.SsaInstr :=
  if tail then .ConsTail dst list else .ConsHead dst list

theorem lowered_cons {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Opt.Extracted.CoreToFullSsa.Link}
    {resume : Option FullSsa.Edge} {blk : FullSsa.Block} {tail : Bool} {dst list : ssa.ValId}
    (h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry (consInstr tail dst list)
      link resume = some blk) :
    blk = .prim ⟨consPrim tail, [operand entry list],
      [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dst], none⟩ := by
  have e : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry
      (consInstr tail dst list) link resume = some (.prim ⟨consPrim tail, [operand entry list],
        [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dst], none⟩) := by
    cases tail <;> first | rfl |
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        consInstr, consPrim, operation]
  rw [e] at h
  exact (Option.some.inj h).symm

/-- **A certified `ConsHead` / `ConsTail` row** (`cons_row`): its SSA form and `ConsRowOk`. -/
def ConsRowCert (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (dst list : ssa.ValId) (tail : Bool), fc.InstrAt pc (consInstr tail dst list) ∧
    ConsRowOk arch abi prog g fc pc dst list tail

/-- **A certified `Switch` row** (`switch_row`): its SSA form, exact, and `SwitchRowOk`. -/
def SwitchRowCert (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat) :
    Prop :=
  ∃ (val : ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase) (d : ssa.BlockId)
    (da : alloc.vec.Vec ssa.ValId), fc.TermAt pc (.Switch val .Exact cases d da) ∧
    SwitchRowOk arch abi prog g fc pc val cases.val d da.val

/-- **A certified comparison fused with its block's `Branch`** (`cmp_row`, `branch_row`): their SSA
forms and `CmpRowOk`. -/
def CmpRowCert (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (dsts args : alloc.vec.Vec ssa.ValId) (c x k : ssa.ValId) (yes : ssa.BlockId)
    (ys : alloc.vec.Vec ssa.ValId) (no : ssa.BlockId) (ns : alloc.vec.Vec ssa.ValId),
    fc.InstrAt pc (.Prim dsts (.Cmp .EqExact) args none) ∧ dsts.val = [c] ∧ args.val = [x, k] ∧
    fc.TermAt (pc + 1) (.Branch c yes ys no ns) ∧
    CmpRowOk arch abi prog g fc pc c x k yes ys.val no ns.val

/-! ## The rows with tail calls -/

/-- **Every certified boundary is an F0 row** (`RowCert`) **or, when `tails`, a local tail call**
(`TailRowCert`), with a rank per function. -/
def F0RowsT (tails : Prop) (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (p : ssa.SsaProgram) (code : Program)
    (cert : Cert) : Prop :=
  ∀ g fc, cert.funcs g = some fc → ∃ rank : Nat → Nat, ∀ pc k, fc.opAt pc = some k →
    RowCert arch abi prog tbl unpack code g fc rank pc ∨
      (tails ∧ TailRowCert arch abi prog tbl p cert g fc pc) ∨ LitRowCert W arch abi prog cert p g fc pc ∨
      ConsRowCert arch abi prog g fc pc ∨ SwitchRowCert arch abi prog g fc pc ∨
      CmpRowCert arch abi prog g fc pc

/-- **The premises of the hop with tail rows**: `HopCore`, the rows `F0RowsT tails`, and, when
there are tail rows, the program is the closed-world lowering `programExt p e` (for some imports
`e`), from which the tail rows' lowered rows follow (`tailSrc_of`). -/
structure HopOkT (tails : Prop) (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (p : ssa.SsaProgram) (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (code : Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop
    extends HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf where
  rows : F0RowsT tails arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack p
    code cert
  linked : tails → ∃ e, programExt p e funIndex = some code

/-- **`HopOk` is `HopOkT False`**: its rows have no tail calls. -/
theorem HopOk.toT {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {code : Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (ok : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf) :
    HopOkT False W arch abi prog cert p funIndex code thunkOf unpack exportOf :=
  { ok.toHopCore with
    rows := fun g fc h => (ok.rows g fc h).imp fun _ hr pc k hk => .inl (hr pc k hk)
    linked := False.elim }

end BeamcProofs.Sim.F0
