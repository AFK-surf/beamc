import BeamcProofs.SsaSym.Mirror
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Preserve.Skeleton

/-!
# Route B: what a VALID run of `opt_verify::validate_same_cfg f g` establishes

`Valid f g` is the contract between LV0 (reading the checks off the extracted validator run,
`RouteB/Valid.lean`) and LV1/LV2 (the block and function simulations, `RouteB/Block*.lean`,
`RouteB/Function.lean`). Its fields restate, check by check, what the Rust validator compares,
in the vocabulary of the shared symbolic layer (`SsaSym`: `instrSym`, `Node`, `Arena`) and of
the extracted verifier (`ssa.verify.instr_uses` / `instr_defs` / `term_uses`); nothing below
mentions the validator's own bookkeeping (`Side`, `touched`, interning order).

**Which Rust this restates.** `opt_verify::validate_same_cfg` is not on `main` yet: the contract is
written against `feat/front-k-m1b@3846619`. Front K re-checks it field by field against the Rust
when that branch lands on `main` (and against any later change of the validator); LV0 then proves
it from the extracted run.

**Dead destinations at exits.** The two sides may define different values before a side exit
(rows float within a segment, `g` adds constants). That a value one side has written and the
other has not is dead at the exit block rests on dominance in *both* functions (`verifiedF` and
`verifiedG`): LV2 uses both directions.

**One arena per block.** The validator interns the symbols of both sides of a block into one
arena, cleared after the block. Interning only appends and deduplicates (`SsaSym.intern_prefix`,
`denote_prefix`), so every index the validator compares is an index into the block's *final*
arena `ar`, and equal indices name equal nodes. The contract keeps only that final arena: each
`instrSym` call happened on some prefix of `ar` and returned a prefix of `ar` (`SymCall`).

**Block-local environments.** `SideRun.env k v` is the validator's environment before row `k`
(`none` for the Rust `NONE`); a value not in it denotes its constant (`konst`) if a constant row
defines it anywhere in the function, and itself (`Node.val`) otherwise (`SymOf`).

**Floating segments.** Rows the validator floats (`isFloating`) are compared per segment
between two barriers: every old value `f` defines there `g` defines with the same symbol, `g`
defines new values only by constants, and the side exits `(fails, exit)` of the fallible rows
form the same sequence of same-exit runs (`exitRuns`, `ExitRunsRel`), each run the same multiset.
Within a run the order may differ: when several rows fail, both sides still leave through the
run's exit, which is the boundary `SsaSym.pure_rows_commute` draws (`bothFail`).
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Opt.Preserve (VerifiedFacts RowsFit)

/-! ## Row classification (Rust `is_const`, `is_i64_arith`, `is_floating`) -/

def isConst : ssa.SsaInstr → Bool
  | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits .. | .ConstLiteral .. => true
  | _ => false

/-- Pure `I64` arithmetic: Add / Sub / Mul whose destination and operands are typed `I64`. -/
def isI64Arith (f : ssa.SsaFunction) : ssa.SsaInstr → Bool
  | .Add dst lhs rhs _ | .Sub dst lhs rhs _ | .Mul dst lhs rhs _ =>
    hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64
  | _ => false

def isFloating (f : ssa.SsaFunction) (ins : ssa.SsaInstr) : Bool :=
  isConst ins || isI64Arith f ins

/-- Destinations of a constant row (`ssa::verify::instr_defs` on constants). -/
def constDest : ssa.SsaInstr → Option Nat
  | .ConstSmall dst _ | .ConstAtom dst _ | .ConstNil dst | .ConstFloatBits dst _
  | .ConstLiteral dst _ => some dst.val
  | _ => none

/-- Rust `side_new`'s `konst`: the constant row defining `v` that comes last in (block, row)
order, if any. -/
def konst (f : ssa.SsaFunction) (v : Nat) : Option ssa.SsaInstr :=
  ((f.blocks.val.flatMap fun b => b.instrs.val).reverse).find? fun ins =>
    isConst ins && constDest ins == some v

/-! ## Symbols against the block's final arena -/

/-- One `instrSym` call made on a prefix of `ar` that already holds its operand symbols (the
validator interns them first), returning a prefix of `ar`. -/
def SymCall (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat)
    (r : InstrSym) : Prop :=
  ∃ pre, pre <+: ar ∧ (∀ a ∈ args, a < pre.length) ∧ (instrSym pre f ins args).1 <+: ar ∧
    (instrSym pre f ins args).2 = r

/-- Rust `sym_of`: the symbol of value `v` under the block-local environment `env`. -/
def SymOf (ar : Arena) (f : ssa.SsaFunction) (env : Nat → Option Nat) (v : ssa.ValId)
    (s : Nat) : Prop :=
  v.val < f.val_types.val.length ∧
    match env v.val with
    | some s' => s = s'
    | none =>
      match konst f v.val with
      | some c => ∃ r, SymCall ar f c [] r ∧ r.defs.map Prod.snd = [s]
      | none => ar[s]? = some (.val v.val)

/-- Rust `env_set`: values outside the function's value table are not recorded. -/
def setEnv (f : ssa.SsaFunction) (env : Nat → Option Nat) (d : ssa.ValId) (s : Nat) :
    Nat → Option Nat :=
  if d.val < f.val_types.val.length then Function.update env d.val (some s) else env

/-- A floating row's symbolic result: a pure definition, or a fallible one with an exit.

Not a check of the Rust validator: it is what `instrSym` returns on the rows `isFloating`
accepts, an obligation LV0 proves from `instrSym`'s definition. -/
def FloatShape (r : InstrSym) : Prop :=
  (r.kind = .pure ∧ r.exit = none ∧ r.fails = NONE) ∨
    (r.kind = .fallible ∧ r.exit.isSome ∧ r.fails ≠ NONE)

/-! ## Segments -/

/-- First row of segment `j` (segments are separated by the barrier rows `bars`). -/
def segStart (bars : List Nat) (j : Nat) : Nat :=
  if j = 0 then 0 else (bars[j - 1]?.getD 0) + 1

/-- One past the last row of segment `j`: its barrier, or the end of the block. -/
def segEnd (bars : List Nat) (len j : Nat) : Nat :=
  bars[j]?.getD len

/-- The rows of segment `j`. -/
def segRows (bars : List Nat) (len j : Nat) : List Nat :=
  List.range' (segStart bars j) (segEnd bars len j - segStart bars j)

/-- Same-exit runs of a sequence of side exits `(fails, exit)`, in order. -/
def exitRuns : List (Nat × Nat) → List (Nat × List Nat)
  | [] => []
  | (s, e) :: rest =>
    match exitRuns rest with
    | (e', ss) :: runs => if e = e' then (e, s :: ss) :: runs else (e, [s]) :: (e', ss) :: runs
    | [] => [(e, [s])]

/-- Rust `same_exit_runs`: the same runs in the same order, each with the same exit and the same
multiset of failure predicates. -/
def ExitRunsRel (a b : List (Nat × List Nat)) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.Perm y.2) a b

/-! ## One side of one block -/

/-- What the validator computed for one side of one block, row by row. -/
structure SideRun (ar : Arena) (f : ssa.SsaFunction) (rows : List ssa.SsaInstr) (term : ssa.SsaTerm) where
  /-- Positions of the barrier rows, increasing. -/
  bars : List Nat
  barsSorted : bars.Pairwise (· < ·)
  barsLt : ∀ k ∈ bars, k < rows.length
  barsIff : ∀ k (h : k < rows.length), k ∈ bars ↔ isFloating f rows[k] = false
  /-- `instr_uses` / `instr_defs` of every row. -/
  uses : Nat → List ssa.ValId
  usesOk : ∀ k (h : k < rows.length),
    ∃ us, ssa.verify.instr_uses rows[k] (alloc.vec.Vec.new _) = ok us ∧ us.val = uses k
  defs : Nat → List ssa.ValId
  defsOk : ∀ k (h : k < rows.length),
    ∃ ds, ssa.verify.instr_defs rows[k] (alloc.vec.Vec.new _) = ok ds ∧ ds.val = defs k
  /-- The environment before row `k`; empty at the block's entry. -/
  env : Nat → Nat → Option Nat
  envStart : ∀ v, env 0 v = none
  /-- Operand symbols of row `k`, in `instr_uses` order, none of them `NONE`. -/
  args : Nat → List Nat
  argsSym : ∀ k (_h : k < rows.length), List.Forall₂ (SymOf ar f (env k)) (uses k) (args k)
  argsSome : ∀ k (_h : k < rows.length), NONE ∉ args k
  /-- A floating row is one `instrSym` call defining one value. `FloatShape` and the single
  definition are LV0's obligations from `instrSym` on the floating rows, not Rust checks. -/
  res : Nat → InstrSym
  float : ∀ k (h : k < rows.length), isFloating f rows[k] = true →
    SymCall ar f rows[k] (args k) (res k) ∧ FloatShape (res k) ∧
      ∃ d s, (res k).defs = [(d, s)] ∧ s ≠ NONE ∧ env (k + 1) = setEnv f (env k) d s
  /-- The `i`-th result of barrier row `k` denotes the fresh node `fresh k i`. -/
  freshNum : Nat → Nat → Nat
  fresh : Nat → Nat → Nat
  freshNode : ∀ k i, k ∈ bars → i < (defs k).length → ar[fresh k i]? = some (.fresh (freshNum k i))
  freshInj : ∀ k k' i i', k ∈ bars → k' ∈ bars → i < (defs k).length → i' < (defs k').length →
    freshNum k i = freshNum k' i' → k = k' ∧ i = i'
  barEnv : ∀ k, k ∈ bars →
    env (k + 1) = (defs k).zipIdx.foldl (fun e p => setEnv f e p.1 (fresh k p.2)) (env k)
  /-- The terminator's operand symbols, against the environment at the end of the block. -/
  termUses : List ssa.ValId
  termUsesOk : ∃ us, ssa.verify.term_uses term (alloc.vec.Vec.new _) = ok us ∧ us.val = termUses
  termArgs : List Nat
  termSym : List.Forall₂ (SymOf ar f (env rows.length)) termUses termArgs
  termSome : NONE ∉ termArgs

namespace SideRun

variable {ar : Arena} {f : ssa.SsaFunction} {rows : List ssa.SsaInstr} {term : ssa.SsaTerm}

/-- The rows of segment `j`. -/
def seg (run : SideRun ar f rows term) (j : Nat) : List Nat := segRows run.bars rows.length j

/-- The end of segment `j` (its barrier row, or the block's end). -/
def segEnd (run : SideRun ar f rows term) (j : Nat) : Nat := RouteB.segEnd run.bars rows.length j

/-- The values segment `j` defines, with their symbols. -/
def segDefs (run : SideRun ar f rows term) (j : Nat) : List (ssa.ValId × Nat) :=
  (run.seg j).flatMap fun k => (run.res k).defs

/-- The side exits `(fails, exit)` of segment `j`'s fallible rows, in row order. -/
def segExits (run : SideRun ar f rows term) (j : Nat) : List (Nat × Nat) :=
  (run.seg j).filterMap fun k =>
    if (run.res k).kind = .fallible then (run.res k).exit.map fun e => ((run.res k).fails, e.val)
    else none

end SideRun

/-! ## One block, both sides -/

/-- `same_shape` / the terminator comparison: equal after renaming every value to `0`. -/
def SameShape (zero : Slice ssa.ValId) (x y : ssa.SsaInstr) : Prop :=
  ∃ x' y', (opt.ir.instr_subst_uses x zero >>= fun i => opt.ir.instr_subst_defs i zero) = ok x' ∧
    (opt.ir.instr_subst_uses y zero >>= fun i => opt.ir.instr_subst_defs i zero) = ok y' ∧ x' = y'

def SameTermShape (zero : Slice ssa.ValId) (x y : ssa.SsaTerm) : Prop :=
  ∃ x' y', opt.ir.term_subst_uses x zero = ok x' ∧ opt.ir.term_subst_uses y zero = ok y' ∧ x' = y'

/-- What the validator established for block `b` (Rust `block` plus the arena check). -/
structure BlockCert (f g : ssa.SsaFunction) (zero : Slice ssa.ValId) (fb gb : ssa.SsaBlock) where
  ar : Arena
  wf : ar.WF
  bound : ar.length < NONE
  F : SideRun ar f fb.instrs.val fb.term
  G : SideRun ar g gb.instrs.val gb.term
  /-- Barriers are zipped one to one. -/
  barCount : F.bars.length = G.bars.length
  barPair : ∀ j (hf : j < F.bars.length) (hg : j < G.bars.length)
      (kf : F.bars[j] < fb.instrs.val.length) (kg : G.bars[j] < gb.instrs.val.length),
    SameShape zero fb.instrs.val[F.bars[j]] gb.instrs.val[G.bars[j]] ∧
      F.defs F.bars[j] = G.defs G.bars[j] ∧ F.args F.bars[j] = G.args G.bars[j] ∧
      ∀ i, F.freshNum F.bars[j] i = G.freshNum G.bars[j] i ∧ F.fresh F.bars[j] i = G.fresh G.bars[j] i
  /-- For every old value `f` defines in segment `j` with symbol `s`, `g`'s environment at the end
  of segment `j` maps it to `s`. (Where in the block `g` defined it is not stated here; that `g`
  defines it in segment `j` follows from `segNew` and single assignment in `f`.) -/
  segDefs : ∀ j, j ≤ F.bars.length → ∀ d s, (d, s) ∈ F.segDefs j →
    d.val < f.val_types.val.length ∧ G.env (G.segEnd j) d.val = some s
  /-- `g` defines in segment `j` only those values, or new values by constants. -/
  segNew : ∀ j, j ≤ G.bars.length → ∀ k ∈ G.seg j, ∀ (hk : k < gb.instrs.val.length) d s,
    (G.res k).defs = [(d, s)] →
      (d.val < f.val_types.val.length ∧ ∃ s', (d, s') ∈ F.segDefs j) ∨
        (f.val_types.val.length ≤ d.val ∧ isConst gb.instrs.val[k] = true)
  /-- The side exits form the same same-exit runs. -/
  segExits : ∀ j, j ≤ F.bars.length → ExitRunsRel (exitRuns (F.segExits j)) (exitRuns (G.segExits j))
  /-- Terminators: the same shape and the same operand symbols. -/
  termShape : SameTermShape zero fb.term gb.term
  termArgs : F.termArgs = G.termArgs

/-! ## The function-level contract -/

/-- **The contract of a VALID run** of `opt_verify::validate_same_cfg f g` (LV0 ↔ LV1/LV2). -/
structure Valid (f g : ssa.SsaFunction) : Prop where
  id : f.id = g.id
  modAtom : f.mod_atom = g.mod_atom
  funAtom : f.fun_atom = g.fun_atom
  arity : f.arity = g.arity
  conv : f.conv = g.conv
  paramTypes : f.param_types = g.param_types
  retTypes : f.ret_types = g.ret_types
  valTypes : f.val_types.val <+: g.val_types.val
  blocks : List.Forall₂ (fun a b : ssa.SsaBlock => a.id = b.id ∧ a.params = b.params)
    f.blocks.val g.blocks.val
  /-- Rust `size_ok` on both sides: the rows and blocks fit the verifier's 32-bit numbering. -/
  rowsF : RowsFit f.blocks.val
  rowsG : RowsFit g.blocks.val
  verifiedF : VerifiedFacts f
  verifiedG : VerifiedFacts g
  block : ∃ zero : Slice ssa.ValId,
    zero.val = List.replicate g.val_types.val.length (0#u32 : Std.U32) ∧
      ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
        Nonempty (BlockCert f g zero f.blocks.val[b] g.blocks.val[b])

end BeamcProofs.RouteB
