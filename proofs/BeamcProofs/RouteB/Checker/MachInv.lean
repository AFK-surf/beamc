import BeamcProofs.SsaSym.DenoteW
import BeamcCore.CertCheck.Funs

/-!
# The Mach-side path invariant over one valuation ρ per path (pre-B, P1; V5 r2 12-13)

`DenoteW` (`SsaSym/DenoteW.lean`) is a **relation**: a value node denotes every word that
represents its value, and `Add a b` denotes `wa + wb` for *any* denotations of its children. The
cut checker, though, decides by node identity (`mem_read` / `disjoint` / `subst` compare ids and
`base_off`s) and compares exit words (`words_equal`): equal ids must mean equal words in this run.
So the walk invariant fixes **one word per node** for the whole path, `ρ`, coherent with the
arena's structure (`PathVal`):

* every node denotes its word (`denote`), and the structural nodes compute theirs from their
  children's (`add` … `inMem`; `band` / `bor` / `bxor` for the bitwise ones), so two nodes with the same shape and children have the same word;
* `Load a e` reads the memory at epoch `e`'s entry, `E.memAt e` (V5: per-epoch memories, since a
  barrier changes memory arbitrarily; `memAt` is chosen once per path and only extended at a new
  epoch, see `PathVal.extend`'s premises);
* `RegionApart` (V2's `MemReadSem`) is gone with #1481's `disjoint` (no region branch).

**Old and new.** The new statement implies the old one: `PathVal ar E R ρ` gives
`DenoteW ar E R i (ρ i)` for every node (`denote`), so every relational holds `∃ w, DenoteW i w ∧
loc = w` follows with `w := ρ i`. The converse fails: relational holds per location do not give one
coherent ρ across locations, which is what the id comparisons need. `CheckMachSound`'s signature
is unchanged (`Checked` / `Obligations` are abstract over `Inv`); what this file fixes is how
`Inv` is instantiated and what the rule lemmas are stated over.

`AddrVal` (V2's `MemReadSem`: `base_off`'s `Add`/`Sub` of an `Imm`) is the corollary
`PathVal.addrVal`.
-/

namespace BeamcProofs.RouteB.Checker.MachInv

open Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.SsaSym.W

/-- The word arena of an extracted arena (constructor for constructor). -/
def wArena (ar : ssa_sym.sym.Arena) : WArena := ar.nodes.val.map ofExtracted

/-- **ρ is a coherent valuation of the arena**: each node denotes its word, and the structural
nodes compute theirs from their children's words (the functional core of `DenoteW`). -/
structure PathVal (ar : WArena) (E : WEnv) (R : Reads) (ρ : Nat → BitVec 64) : Prop where
  denote : ∀ i, i < ar.length → DenoteW ar E R i (ρ i)
  imm : ∀ i c, ar[i]? = some (.Imm c) → ρ i = BitVec.ofNat 64 c.val
  add : ∀ i a b, ar[i]? = some (.Add a b) → ρ i = ρ (u a) + ρ (u b)
  sub : ∀ i a b, ar[i]? = some (.Sub a b) → ρ i = ρ (u a) - ρ (u b)
  band : ∀ i a b, ar[i]? = some (.And a b) → ρ i = ρ (u a) &&& ρ (u b)
  bor : ∀ i a b, ar[i]? = some (.Or a b) → ρ i = ρ (u a) ||| ρ (u b)
  bxor : ∀ i a b, ar[i]? = some (.Xor a b) → ρ i = ρ (u a) ^^^ ρ (u b)
  mul : ∀ i a b, ar[i]? = some (.Mul a b) → ρ i = ρ (u a) * ρ (u b)
  shift : ∀ i s a k op, ar[i]? = some (.Shift s a k) → shiftOfCode s.val = some op →
    ρ i = shiftVal op (ρ (u a)) (k.val % 64)
  load : ∀ i a e m, ar[i]? = some (.Load a e) → E.memAt (u e) = some m →
    ρ i = m.read64 (ρ (u a))
  setCC : ∀ i c a b cond r, ar[i]? = some (.SetCC c a b) → a ≠ b → condOfCode c.val = some cond →
    cmpCond cond (ρ (u a)) (ρ (u b)) = some r → ρ i = boolWord r
  opaqueOp : ∀ i k a b w, ar[i]? = some (.Opaque k a b) →
    E.opaqueOp (u k) (ρ (u a)) (ρ (u b)) = some w → ρ i = w
  inMem : ∀ i a width, ar[i]? = some (.InMem a width) → ρ i = R.mem.readSized (ρ (u a)) width.val

/-- `AddrVal` (V2's `MemReadSem`): `base_off`'s shapes, `Add` / `Sub` of an `Imm`. -/
structure AddrVal (ar : WArena) (ρ : Nat → BitVec 64) : Prop where
  add : ∀ (i : Nat) (b k : U32) (c : U64), ar[i]? = some (.Add b k) → ar[u k]? = some (.Imm c) →
    ρ i = ρ (u b) + BitVec.ofNat 64 c.val
  sub : ∀ (i : Nat) (b k : U32) (c : U64), ar[i]? = some (.Sub b k) → ar[u k]? = some (.Imm c) →
    ρ i = ρ (u b) - BitVec.ofNat 64 c.val

/-- **`AddrVal` from `PathVal`.** -/
theorem PathVal.addrVal {ar : WArena} {E : WEnv} {R : Reads} {ρ : Nat → BitVec 64}
    (h : PathVal ar E R ρ) : AddrVal ar ρ where
  add i b k c hn hk := by rw [h.add i b k hn, h.imm _ c hk]
  sub i b k c hn hk := by rw [h.sub i b k hn, h.imm _ c hk]

/-- Every node of a coherent valuation denotes its word: the old, relational form. -/
theorem PathVal.denoteW {ar : WArena} {E : WEnv} {R : Reads} {ρ : Nat → BitVec 64}
    (h : PathVal ar E R ρ) {i : Nat} (hi : i < ar.length) : DenoteW ar E R i (ρ i) :=
  h.denote i hi

/-- The registers of the checker's state: `reg_get`'s table, register `r` holds node `x`. -/
def RegHolds (st : BeamcCore.CertCheck.certcheck_mach.MState) (r x : Nat) : Prop :=
  ∃ e ∈ st.regs.val, e.1.val = r ∧ e.2.val = x

/-- The path's memory in the current epoch: the epoch's entry memory with the epoch's writes in
order (8-byte stores only: #1481 rejects narrower ones). -/
def applyWrites (ρ : Nat → BitVec 64) (M : Memory) (ws : List (U32 × U8 × U32)) : Memory :=
  ws.foldl (fun m w => m.write64 (ρ w.1.val) (ρ w.2.2.val)) M

/-- **The walk invariant** at a path index: the target machine's registers, flags and memory are
what ρ gives the checker's `MState` (memory: the current epoch's entry memory `E.memAt
st.epoch` plus this epoch's writes). -/
structure HoldsM (ρ : Nat → BitVec 64) (E : WEnv) (st : BeamcCore.CertCheck.certcheck_mach.MState) (R' : Reads) :
    Prop where
  regs : ∀ r x, RegHolds st r x → R'.reg r = ρ x
  mem : ∃ M, E.memAt st.epoch.val = some M ∧ R'.mem = applyWrites ρ M st.mem.val

/-- **Extension of a path valuation** (the step obligation keeps ρ and the epoch memories, and
only extends them): a valuation coherent on a prefix of the arena stays coherent when the arena
grows by nodes the new valuation evaluates coherently, as long as it agrees on the old nodes. The
epoch memories agree on every epoch already started (`memAgree`); a new epoch only adds one. -/
def Extends (ar ar' : WArena) (E E' : WEnv) (ρ ρ' : Nat → BitVec 64) : Prop :=
  ar <+: ar' ∧ (∀ x, x < ar.length → ρ' x = ρ x) ∧
    (∀ e, e ≤ E.epoch → E'.memAt e = E.memAt e)

end BeamcProofs.RouteB.Checker.MachInv
