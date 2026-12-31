import BeamcProofs.Sim.MachEv

/-!
# Word-level denotation of symbolic nodes (`DenoteW`, L1 of the engine plan)

**Definitions only.** This file fixes what a node of the shared symbolic arena
(`ssa_sym::sym::Node`) means as a **machine word**, so that the L1 lemmas (one `SymStep`
soundness lemma per `MachOp`, the `RtSym` contracts) and the L2 representation rules
(`R_*`, B3) are all stated against one definition. Lemmas live in other files.

Engine plan P1 (12-11), decisions recorded here:

* **Node type.** The word layer is the extracted `BeamcCore.Opt.ssa_sym.sym.Node` plus the three
  segment read leaves of `opt_verify::seg` (`InReg`, `InFlags`, `InMem`, Front K format freeze
  `f65ade95`), which the current extraction does not contain yet. `WNode` below has exactly the
  extracted constructors, with the same names and payload types, and the three leaves appended.
  Once the slice is re-extracted with the leaves, `WNode` becomes an `abbrev` for the extracted
  type; no constructor of this file changes.
* **Value nodes** (`Val`, `Int`, `AtomC`, `NilC`, `FloatC`, `LitC`, `I64C`, `BoolC`, `F64C`, `Op`,
  `Fails`) have no word meaning of their own: a word denotes such a node when it **represents**
  the node's value in its lane (`LaneRepr`, `Sim/FullRepr.lean`) in the heap view of the current
  epoch. The value and its lane come from `WEnv.valNode`, which the value layer (`SsaSym/Denote`)
  supplies; this file does not depend on how. The bridge between the two arenas (the mirror
  collapses word nodes) is stated where the value layer is instantiated.
* **Heap view** (B3, 12-11 17:25): the view is `MachEv.heapView`, which includes the constant area
  (`prog.literals`), the old generation and the young generation below the heap top.
* **Loads** (B review P1-3): `Load a e` is the 64-bit word of the **machine memory** at epoch `e`'s
  entry (`WEnv.memAt e`) at the address `a` denotes. `seg` resolves every `InMem` read with no
  earlier write on the path to a `Load` of the cut's entry memory, including `ctx` words and frame
  slots, which are outside the heap view; so `Load` reads memory, not the view. That the memory of
  the current epoch agrees with the heap view on the view's words is a separate obligation, split
  into the young generation (`WEnv.ViewAgreesYoung`, from `heapView`'s definition) and the rest
  (`WEnv.ViewAgreesOld`, from MachEv's `OffInMem`, not merged yet, see there). A GC starts a
  new epoch; nothing carries a `Load` of an old epoch over a GC
  except through a root (`Gc` steps, L4).
* **Read leaves** read the machine state **before** the step whose node they are
  (`Reads`): `InReg r` its register `r`, `InMem a w` `w` bytes at the address `a` denotes,
  zero-extended (`Memory.readSized`), `InFlags` its flag state (`FlagsW`).
* **Flags.** A node written to `Loc::Flags` denotes the machine flag state through `FlagsW`:
  `Sub a b` the compare operands `(a, b)` (`cmp` / `sub`; a logical op under `logicFlags`, which
  leaves `(r, 0)`, is written `Sub r (Imm 0)`), `Add a b` the add flag source, `InFlags` the flags
  kept, a clobber (`Fresh`, `Write.val == NONE`) any flags (shift-zero, `fcmp` and `MulOvf` flag
  sources are written as clobbers in the frozen format). Front K's flags-shape check in
  `check_segment` admits exactly these four shapes (V2 / Front K, 12-11).
  **Producer obligation** (B review P2-1): the node written to the flags is interned raw,
  `intern(Sub(a, b))` / `intern(Add(a, b))`, never through the normalizing constructors
  (`Arena::add` / `alu` rebuild linear combinations): `Lt`, `Ovf` and carry depend on the
  operands, not only on their difference.
* **Branch conditions** (B review P1-1): a `Jcc c` is translated to `SetCC c f f` with
  `ar[f] = InFlags`; it denotes `boolWord` of the condition of the flags before the step
  (`Reads.condition`, the same function as `MState.condition`), whatever the flag source
  (compare, add, shift-zero, `fcmp`, `MulOvf`). `SetCC c a b` with other operands keeps the
  compare semantics (`cmpCond`).
* **Narrow stores** (B review P2-3): `HoldsW (.mem a w)` with `w < 8` compares the zero-extended
  read (`Memory.readSized`), so a producer writing `w < 8` bytes writes the truncated node
  (e.g. `And j (Imm 0xff)`).
* **Uninterpreted words.** `Fresh k`, `CallRet c k`, `CallExc c`, `Opaque k a b` denote what the
  environment says, nothing else: two distinct `Fresh` ids are not known equal.
* **Entry words.** `SpEntry`, `Ctx`, `Csr i` are the segment's entry SP, `ctx` register and
  callee-saved register with canonical index `i` (`Arch.csrs`).
-/

namespace BeamcProofs.SsaSym.W

open BeamcCore.Opt BeamcProofs.Sim BeamcProofs.Spec Aeneas.Std

/-- `ssa_sym::sym::Node` with the segment read leaves (see the module doc). Constructor names and
payload types are the extracted ones (`BeamcCore.Opt.ssa_sym.sym.Node`). -/
inductive WNode where
  | Val : U32 → WNode
  | Int : I64 → WNode
  | AtomC : U32 → WNode
  | NilC : WNode
  | FloatC : U64 → WNode
  | LitC : U32 → WNode
  | I64C : I64 → WNode
  | BoolC : Bool → WNode
  | F64C : U64 → WNode
  | Op : U16 → U32 → U32 → WNode
  | Fails : U16 → U32 → U32 → WNode
  | Imm : U64 → WNode
  | Fresh : U32 → WNode
  | SpEntry : WNode
  | Ctx : WNode
  | Csr : U8 → WNode
  | CallRet : U32 → U8 → WNode
  | CallExc : U32 → WNode
  | Add : U32 → U32 → WNode
  | Sub : U32 → U32 → WNode
  | And : U32 → U32 → WNode
  | Or : U32 → U32 → WNode
  | Xor : U32 → U32 → WNode
  | Mul : U32 → U32 → WNode
  | Shift : U8 → U32 → U8 → WNode
  | Load : U32 → U32 → WNode
  | SetCC : U8 → U32 → U32 → WNode
  | Literal : U32 → WNode
  | XEntry : U32 → WNode
  | XRet : WNode
  | PrimDesc : U32 → WNode
  | Opaque : U32 → U32 → U32 → WNode
  /-- Segment read leaf: register `r` before the step. -/
  | InReg : U32 → WNode
  /-- Segment read leaf: the flag state before the step. -/
  | InFlags : WNode
  /-- Segment read leaf: `width` bytes at address node `addr` before the step. -/
  | InMem : U32 → U8 → WNode

/-- The extracted node as a `WNode` (constructor for constructor). -/
def ofExtracted : ssa_sym.sym.Node → WNode
  | .Val v => .Val v
  | .Int n => .Int n
  | .AtomC a => .AtomC a
  | .NilC => .NilC
  | .FloatC b => .FloatC b
  | .LitC n => .LitC n
  | .I64C n => .I64C n
  | .BoolC b => .BoolC b
  | .F64C b => .F64C b
  | .Op o a b => .Op o a b
  | .Fails o a b => .Fails o a b
  | .Imm c => .Imm c
  | .Fresh k => .Fresh k
  | .SpEntry => .SpEntry
  | .Ctx => .Ctx
  | .Csr i => .Csr i
  | .CallRet c k => .CallRet c k
  | .CallExc c => .CallExc c
  | .Add a b => .Add a b
  | .Sub a b => .Sub a b
  | .And a b => .And a b
  | .Or a b => .Or a b
  | .Xor a b => .Xor a b
  | .Mul a b => .Mul a b
  | .Shift s a k => .Shift s a k
  | .Load a e => .Load a e
  | .SetCC c a b => .SetCC c a b
  | .Literal n => .Literal n
  | .XEntry n => .XEntry n
  | .XRet => .XRet
  | .PrimDesc n => .PrimDesc n
  | .Opaque k a b => .Opaque k a b

/-- The word arena: node `i` is `ar[i]`. Operands refer to smaller indices (`Arena.WF` below);
the Rust arena interns operands before the node that uses them. -/
abbrev WArena := List WNode

/-- `ssa_sym::sym::cond_code` inverted. -/
def condOfCode : Nat → Option beamc_core.mach.Cond
  | 0 => some .Eq | 1 => some .Ne | 2 => some .Lt | 3 => some .Le | 4 => some .Gt
  | 5 => some .Ge | 6 => some .Ult | 7 => some .Ule | 8 => some .Ugt | 9 => some .Uge
  | 10 => some .Ovf | 11 => some .NoOvf | 12 => some .MulOvf | 13 => some .Unord
  | 14 => some .Ord | _ => none

/-- `ssa_sym::sym::shift_code` inverted. -/
def shiftOfCode : Nat → Option beamc_core.mach.ShiftOp
  | 0 => some .Shl | 1 => some .Sar | 2 => some .Shr | _ => none

/-- **What the heap epochs open with**: epoch `e` in memory `mem e` and, since the last call that changed the heap, in
the view `view e`. Fixed for the whole path (MEMAT-PROPHECY). -/
structure Openings where
  mem : Nat → Option Memory
  view : Nat → HeapView

instance : CoeFun Openings fun _ => Nat → Option Memory := ⟨Openings.mem⟩

/-- Epoch `e` opens with memory `m` in the view `v`. -/
abbrev Openings.Opens (o : Openings) (e : Nat) (m : Memory) (v : HeapView) : Prop :=
  o.mem e = some m ∧ o.view e = v

/-- Epoch `e'` opens with memory `m` and keeps the view of epoch `e` (a call that moves nothing and
makes no term). -/
abbrev Openings.Carries (o : Openings) (e e' : Nat) (m : Memory) : Prop :=
  o.mem e' = some m ∧ o.view e' = o.view e

/-- No epoch opens: the prophecy of a run whose own is not read. -/
def Openings.none : Openings := ⟨fun _ => .none, fun _ => ⟨fun _ => .none, fun _ => .none, .empty⟩⟩

/-- What the symbols of one check range over (one function, one segment). -/
structure WEnv where
  /-- The value-layer meaning of a value node, with the lane it is represented in
  (`Val v`: `v`'s type and value; a constant: its lane and value; `Op`: its result lane and
  value; `Fails`: `.Bool`). Supplied by the value layer (`SsaSym/Denote`). -/
  valNode : Nat → Option (ssa.ValType × FullVal)
  /-- The live value nodes of the epoch (P1 12-14 21:42, (L)): only these are represented in the
  current view (`value`). After a collection the live ones are those the roots / kept locations
  reach, and every node interned since; `Coh.liveCover` ties it to the target state. -/
  live : Nat → Prop := fun _ => True
  /-- The heap view of the current epoch, in which value nodes are represented. -/
  view : HeapView
  /-- The current heap epoch (the `e` of `Load a e` nodes the engine creates now). -/
  epoch : Nat
  /-- The machine memory at the entry of epoch `e` (`Load a e`), and the epoch's heap view, in which its term
  comparisons are read (`Extend.opqVal`). -/
  memAt : Openings
  spEntry : BitVec 64
  ctx : BitVec 64
  /-- Callee-saved register with canonical index `i` at segment entry. -/
  csr : Nat → Option (BitVec 64)
  fresh : Nat → Option (BitVec 64)
  callRet : Nat → Nat → Option (BitVec 64)
  callExc : Nat → Option (BitVec 64)
  /-- Address of literal-pool node `n`, x-entry of function `n`, `beamc_xret`, and the
  program-global index of primitive descriptor `n`. -/
  literal : Nat → Option (BitVec 64)
  xentry : Nat → Option (BitVec 64)
  xret : BitVec 64
  primDesc : Nat → Option (BitVec 64)
  /-- `Opaque k a b`: an uninterpreted operation `k` of the operand words. -/
  opaqueOp : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)
  /-- The term comparison of R-RT-BifCmp, `termCmpWord view exact mem wa wb`: the result word of
  `beamrt_bif_cmp` as a function of `exact`, the raw memory and the two operand words, read in the
  view `view` (the walk takes `Runtime.termCmpWord`, #1762, corrected at the words of calls the run
  did not make: `RouteB/E2/TermCmpView.viewCmp`). A segment's `TermCmp` node `Opaque(OPQ_TERM_CMP_SEG + x,
  a, b)` evaluates through it at the step's reads (`MachInv.evalNode`). -/
  termCmpWord : HeapView → BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64 := fun _ _ _ _ _ => 0
  /-- Ghost: the memory a resolved term comparison `TermCmp(x, a, b, e, n)` reads, the entry
  memory of epoch `e` with the epoch's first `n` writes applied (P1's `CMPMEM-COH`, set when
  `subst` resolves the segment node). -/
  cmpMem : Nat → Nat → Option Memory := fun _ _ => none

/-- The memory of comparison slot `(e, n)`; a slot the path never reaches has none, and any will do. -/
def WEnv.slotMem (E : WEnv) (e n : Nat) : Memory := (E.cmpMem e n).getD fun _ => 0

/-- The machine state the read leaves of a step read: the state before the step. -/
structure Reads where
  reg : Nat → BitVec 64
  mem : Memory
  flags : Option (BitVec 64 × BitVec 64)
  xflags : Option FlagSrc
  mulOverflow : Option Bool

/-- The reads of a machine state. -/
def Reads.ofState (m : MState) : Reads :=
  ⟨m.regs, m.mem, m.flags, m.xflags, m.mulOverflow⟩

/-- The condition `c` of a flag state (as `MState.condition`). -/
def Reads.condition (r : Reads) : beamc_core.mach.Cond → Option Bool
  | .MulOvf =>
    match r.flags, r.xflags with
    | none, none => r.mulOverflow
    | none, some x => x.condition .MulOvf
    | some _, _ => none
  | c =>
    match r.flags with
    | some (a, b) => cmpCond c a b
    | none => r.xflags.bind (·.condition c)

/-- An extracted `u32` operand as a node index. -/
def u (x : U32) : Nat := x.val

/-- The value nodes (`WEnv.valNode` gives their meaning). -/
def isValueNode : WNode → Bool
  | .Val _ | .Int _ | .AtomC _ | .NilC | .FloatC _ | .LitC _ | .I64C _ | .BoolC _ | .F64C _
  | .Op .. | .Fails .. => true
  | _ => false

/-- `DenoteW ar E R i w`: arena node `i` denotes machine word `w` (environment `E`, read leaves
read from `R`). A relation, not a function: a value node denotes every word that represents its
value. -/
inductive DenoteW (ar : WArena) (E : WEnv) (R : Reads) : Nat → BitVec 64 → Prop where
  /-- Value nodes: the word represents the node's value in its lane, in the current view. -/
  | value {i t v w} (hl : E.live i) (hn : (ar[i]?.any isValueNode) = true)
      (hv : E.valNode i = some (t, v)) (hr : LaneRepr E.view t w v) : DenoteW ar E R i w
  | imm {i c} (hn : ar[i]? = some (.Imm c)) : DenoteW ar E R i (BitVec.ofNat 64 c.val)
  | fresh {i k w} (hn : ar[i]? = some (.Fresh k)) (hw : E.fresh (u k) = some w) :
      DenoteW ar E R i w
  | spEntry {i} (hn : ar[i]? = some .SpEntry) : DenoteW ar E R i E.spEntry
  | ctx {i} (hn : ar[i]? = some .Ctx) : DenoteW ar E R i E.ctx
  | csr {i k w} (hn : ar[i]? = some (.Csr k)) (hw : E.csr k.val = some w) : DenoteW ar E R i w
  | callRet {i c k w} (hn : ar[i]? = some (.CallRet c k)) (hw : E.callRet (u c) k.val = some w) :
      DenoteW ar E R i w
  | callExc {i c w} (hn : ar[i]? = some (.CallExc c)) (hw : E.callExc (u c) = some w) :
      DenoteW ar E R i w
  | add {i a b wa wb} (hn : ar[i]? = some (.Add a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) : DenoteW ar E R i (wa + wb)
  | sub {i a b wa wb} (hn : ar[i]? = some (.Sub a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) : DenoteW ar E R i (wa - wb)
  | and {i a b wa wb} (hn : ar[i]? = some (.And a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) :
      DenoteW ar E R i (wa &&& wb)
  | or {i a b wa wb} (hn : ar[i]? = some (.Or a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) :
      DenoteW ar E R i (wa ||| wb)
  | xor {i a b wa wb} (hn : ar[i]? = some (.Xor a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) :
      DenoteW ar E R i (wa ^^^ wb)
  | mul {i a b wa wb} (hn : ar[i]? = some (.Mul a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb) : DenoteW ar E R i (wa * wb)
  /-- Both encoders mask the count to six bits (`shiftVal`). -/
  | shift {i s a k op wa} (hn : ar[i]? = some (.Shift s a k)) (lt : u a < i)
      (hs : shiftOfCode s.val = some op) (ha : DenoteW ar E R (u a) wa) :
      DenoteW ar E R i (shiftVal op wa (k.val % 64))
  /-- The machine word at the address `a` denotes, in the memory at epoch `e`'s entry. -/
  | load {i a e wa m} (hn : ar[i]? = some (.Load a e)) (lt : u a < i)
      (ha : DenoteW ar E R (u a) wa) (hm : E.memAt (u e) = some m) :
      DenoteW ar E R i (m.read64 wa)
  /-- `SetCC c f f` on the flags leaf: the condition `c` of the flags before the step, whatever
  their source (`Reads.condition`). -/
  | condFlags {i c f cond r} (hn : ar[i]? = some (.SetCC c f f)) (lt : u f < i)
      (hf : ar[u f]? = some .InFlags) (hc : condOfCode c.val = some cond)
      (hr : R.condition cond = some r) : DenoteW ar E R i (boolWord r)
  | setCC {i c a b cond wa wb r} (hn : ar[i]? = some (.SetCC c a b)) (lt : u a < i ∧ u b < i)
      (hc : condOfCode c.val = some cond) (ha : DenoteW ar E R (u a) wa)
      (hb : DenoteW ar E R (u b) wb) (hr : cmpCond cond wa wb = some r) :
      DenoteW ar E R i (boolWord r)
  | literal {i n w} (hn : ar[i]? = some (.Literal n)) (hw : E.literal (u n) = some w) :
      DenoteW ar E R i w
  | xentry {i n w} (hn : ar[i]? = some (.XEntry n)) (hw : E.xentry (u n) = some w) :
      DenoteW ar E R i w
  | xret {i} (hn : ar[i]? = some .XRet) : DenoteW ar E R i E.xret
  | primDesc {i n w} (hn : ar[i]? = some (.PrimDesc n)) (hw : E.primDesc (u n) = some w) :
      DenoteW ar E R i w
  | opaqueOp {i k a b wa wb w} (hn : ar[i]? = some (.Opaque k a b)) (lt : u a < i ∧ u b < i)
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb)
      (hw : E.opaqueOp (u k) wa wb = some w) : DenoteW ar E R i w
  | inReg {i r} (hn : ar[i]? = some (.InReg r)) : DenoteW ar E R i (R.reg (u r))
  | inMem {i a width wa} (hn : ar[i]? = some (.InMem a width)) (lt : u a < i)
      (ha : DenoteW ar E R (u a) wa) : DenoteW ar E R i (R.mem.readSized wa width.val)

/-- `FlagsW ar E R i`: node `i`, written to the flags, denotes the flag state of `R'` (the state
after the step that wrote it). `Sub a b`: the operands of `cmp a, b`; `Add a b`: the add flag
source; `InFlags`: the flags before the step, unchanged; a clobber (`Fresh`): any flags.
These four shapes are the only flag writes the engine admits: Front K's flags-shape check in
`opt_verify::seg::check_segment` (12-12) rejects a segment that writes any other node to
`Loc::Flags`, so this relation covers every accepted segment. -/
inductive FlagsW (ar : WArena) (E : WEnv) (R : Reads) : Nat → Reads → Prop where
  | cmp {i a b wa wb R'} (hn : ar[i]? = some (.Sub a b))
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb)
      (hf : R'.flags = some (wa, wb)) (hm : R'.mulOverflow = none) : FlagsW ar E R i R'
  | add {i a b wa wb R'} (hn : ar[i]? = some (.Add a b))
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb)
      (hf : R'.flags = none) (hx : R'.xflags = some (.add wa wb)) (hm : R'.mulOverflow = none) :
      FlagsW ar E R i R'
  | mul {i a b wa wb R'} (hn : ar[i]? = some (.Mul a b))
      (ha : DenoteW ar E R (u a) wa) (hb : DenoteW ar E R (u b) wb)
      (hf : R'.flags = none) (hx : R'.xflags = none) (hm : R'.mulOverflow = some (mulOverflow64 wa wb)) :
      FlagsW ar E R i R'
  | same {i R'} (hn : ar[i]? = some .InFlags) (hf : R'.flags = R.flags)
      (hx : R'.xflags = R.xflags) (hm : R'.mulOverflow = R.mulOverflow) : FlagsW ar E R i R'
  /-- A clobber (`Write.val == NONE`, which the engine binds to a `Fresh` node): flags left
  undefined by x86 arithmetic or by a jump-table dispatch. Nothing is known about them. -/
  | clobber {i k R'} (hn : ar[i]? = some (.Fresh k)) : FlagsW ar E R i R'

/-- The arena is well formed: every operand of a word operation is an earlier node. -/
def Arena.WF (ar : WArena) : Prop :=
  ∀ (i : Nat) (n : WNode), ar[i]? = some n →
    match n with
    | .Add a b | .Sub a b | .And a b | .Or a b | .Xor a b | .Mul a b | .SetCC _ a b
    | .Opaque _ a b => u a < i ∧ u b < i
    | .Shift _ a _ | .Load a _ | .InMem a _ => u a < i
    | _ => True

/-- A segment location (`opt_verify::seg::Loc`) on the Mach side: a register, `width` bytes at
the address an address node denotes, or the flags. -/
inductive MLoc where
  | reg (r : Nat)
  | mem (addr : Nat) (width : Nat)
  | flags

/-- `HoldsW ar E R s loc i`: in machine state `R'` the location `loc` holds what node `i`
denotes (`R` reads the leaves of `i` and of the address node). This is the per-location
relation the Mach-side `SymStep` soundness lemmas (L1) conclude for each `Write`. -/
def HoldsW (ar : WArena) (E : WEnv) (R : Reads) (R' : Reads) : MLoc → Nat → Prop
  | .reg r, i => DenoteW ar E R i (R'.reg r)
  | .mem a width, i => ∃ wa, DenoteW ar E R a wa ∧ DenoteW ar E R i (R'.mem.readSized wa width)
  | .flags, i => FlagsW ar E R i R'

/-- The memory of the current epoch agrees with the heap view on the view's young-generation words.
`MachEv.heapView` reads the young generation from machine memory (`Memory.words s.m.mem`), so this
part follows from the view's definition. -/
def WEnv.ViewAgreesYoung (E : WEnv) (youngLo heapTop : Nat) : Prop :=
  ∃ m, E.memAt E.epoch = some m ∧
    ∀ a x, youngLo ≤ a → a + 8 ≤ heapTop → E.view.stable a = some x →
      Memory.words m a = some x

/-- The memory of the current epoch agrees with the heap view on the words outside the young
generation (`proc.off`: old generation, heap fragments, message fragments; `prog.literals`).
It follows from the MachEv invariant `OffInMem` (MACHEV-OFF-IN-MEM, owner V2, `f271f046`, not on
main yet: `off.orElse literals = some x → Memory.words s.m.mem a = some x`) at the epoch's entry
state, since `heapView` reads `off.orElse literals` outside the young generation. No lemma may take
this predicate as a hypothesis until `OffInMem` is merged and kept by every step. -/
def WEnv.ViewAgreesOld (E : WEnv) (youngLo heapTop : Nat) : Prop :=
  ∃ m, E.memAt E.epoch = some m ∧
    ∀ a x, ¬ (youngLo ≤ a ∧ a + 8 ≤ heapTop) → E.view.stable a = some x →
      Memory.words m a = some x

end BeamcProofs.SsaSym.W
