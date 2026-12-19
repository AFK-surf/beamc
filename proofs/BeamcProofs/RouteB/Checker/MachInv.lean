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

* the structural nodes compute their word from their children's (`add` … `opaqueOp`; `band` /
  `bor` / `bxor` for the bitwise ones), so two nodes with the same shape and children have the same
  word; constants, environment words and value nodes take what `E` says (`value` … `primDesc`);
* read leaves (`Opaque` with the reserved codes, decoded by `wArena` as `InReg` / `InFlags` /
  `InMem`, `decodeLeaf`) are not constrained by ρ: the word of a segment node at a step is
  `evalW … R x` with that step's reads `R` (V2 / P1 12-13 21:04: one ρ per path, reads per step);
* `Load a e` reads the memory at epoch `e`'s entry, `E.memAt e` (V5: per-epoch memories, since a
  barrier changes memory arbitrarily; `memAt` is chosen once per path and only extended at a new
  epoch, see `PathVal.extend`'s premises);
* `RegionApart` (V2's `MemReadSem`) is gone with #1481's `disjoint` (no region branch).

**Old and new.** On read-leaf-free nodes the new statement implies the old relational one (each
equation is a `DenoteW` case), so every relational holds `∃ w, DenoteW i w ∧ loc = w` follows with
`w := ρ i`. The converse fails: relational holds per location do not give one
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

/-- The read leaves of a segment as the extracted checker decodes them (`certcheck_mach::leaf`):
`Opaque(OPQ_IN_REG + r, NONE, NONE)` (`r < IN_REG_LIMIT`), `Opaque(OPQ_IN_FLAGS, NONE, NONE)`,
`Opaque(OPQ_IN_MEM + w, addr, NONE)` (`w < 256`). -/
def decodeLeaf : ssa_sym.sym.Node → Option WNode
  | .Opaque k a b =>
    if k.val = 61863 ∧ a.val = 4294967295 ∧ b.val = 4294967295 then some .InFlags
    else if 509607936 ≤ k.val ∧ k.val - 509607936 < 65536 ∧ a.val = 4294967295 ∧ b.val = 4294967295 then
      some (.InReg ⟨BitVec.ofNat 32 (k.val - 509607936)⟩)
    else if 506462208 ≤ k.val ∧ k.val - 506462208 < 256 ∧ b.val = 4294967295 then
      some (.InMem a ⟨BitVec.ofNat 8 (k.val - 506462208)⟩)
    else none
  | _ => none

/-- The extracted node as a `WNode`, read leaves decoded (`InReg` / `InFlags` / `InMem`). -/
def ofExtractedLeaf (n : ssa_sym.sym.Node) : WNode := (decodeLeaf n).getD (ofExtracted n)

/-- The word arena of an extracted arena (read leaves decoded). -/
def wArena (ar : ssa_sym.sym.Arena) : WArena := ar.nodes.val.map ofExtractedLeaf

/-- A read leaf (its word is the current step's state, not ρ). -/
def IsLeaf : WNode → Prop
  | .InReg _ | .InFlags | .InMem _ _ => True
  | _ => False

/-- The word of a condition that may be undefined (a fixed `0` when it is). -/
def optWord : Option Bool → BitVec 64
  | some r => boolWord r
  | none => 0

/-- `some InFlags`. -/
def isFlagsLeaf : Option WNode → Bool
  | some .InFlags => true
  | _ => false

/-- **ρ is a coherent valuation of the arena** (no read state: read leaves are not constrained; a
segment node's word at a step is `evalW` with that step's reads). The structural nodes compute
their word from their children's, so equal ids (or equal shapes over equal children) mean equal
words; constants and environment words are what `E` says, value nodes a representation of their
value in the current view. -/
structure PathVal (ar : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop where
  value : ∀ i, E.live i → (ar[i]?.any isValueNode) = true →
    ∃ t v, E.valNode i = some (t, v) ∧ LaneRepr E.view t (ρ i) v
  imm : ∀ i c, ar[i]? = some (.Imm c) → ρ i = BitVec.ofNat 64 c.val
  fresh : ∀ i k, ar[i]? = some (.Fresh k) → E.fresh (u k) = some (ρ i)
  spEntry : ∀ i, ar[i]? = some .SpEntry → ρ i = E.spEntry
  ctx : ∀ i, ar[i]? = some .Ctx → ρ i = E.ctx
  csr : ∀ i k, ar[i]? = some (.Csr k) → E.csr k.val = some (ρ i)
  callRet : ∀ i c k, ar[i]? = some (.CallRet c k) → E.callRet (u c) k.val = some (ρ i)
  callExc : ∀ i c, ar[i]? = some (.CallExc c) → E.callExc (u c) = some (ρ i)
  literal : ∀ i n, ar[i]? = some (.Literal n) → E.literal (u n) = some (ρ i)
  xentry : ∀ i n, ar[i]? = some (.XEntry n) → E.xentry (u n) = some (ρ i)
  xret : ∀ i, ar[i]? = some .XRet → ρ i = E.xret
  primDesc : ∀ i n, ar[i]? = some (.PrimDesc n) → E.primDesc (u n) = some (ρ i)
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
  setCC : ∀ i c a b cond r, ar[i]? = some (.SetCC c a b) → condOfCode c.val = some cond →
    cmpCond cond (ρ (u a)) (ρ (u b)) = some r → ρ i = boolWord r
  opaqueOp : ∀ i k a b w, ar[i]? = some (.Opaque k a b) →
    E.opaqueOp (u k) (ρ (u a)) (ρ (u b)) = some w → ρ i = w
  /-- A narrow read `mem_read` could not resolve by a write, `Opaque(OPQ_LOAD_NARROW + w, addr,
  Imm epoch)`: the `w` bytes at the address in the epoch's entry memory. -/
  loadNarrow : ∀ i k a ei c m, ar[i]? = some (.Opaque k a ei) → 279773184 ≤ k.val →
    k.val - 279773184 < 256 → ar[u ei]? = some (.Imm c) → E.memAt c.val = some m →
    ρ i = m.readSized (ρ (u a)) (k.val - 279773184)

/-- One node of `evalW`, its children's words given by `g`. -/
def evalNode (ar : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) (g : Nat → BitVec 64)
    (i : Nat) : Option WNode → BitVec 64
  | some (.InReg r) => R.reg (u r)
  | some (.InMem a w) => R.mem.readSized (g (u a)) w.val
  | some (.Add a b) => g (u a) + g (u b)
  | some (.Sub a b) => g (u a) - g (u b)
  | some (.And a b) => g (u a) &&& g (u b)
  | some (.Or a b) => g (u a) ||| g (u b)
  | some (.Xor a b) => g (u a) ^^^ g (u b)
  | some (.Mul a b) => g (u a) * g (u b)
  | some (.Shift s a k) =>
    match shiftOfCode s.val with
    | some op => shiftVal op (g (u a)) (k.val % 64)
    | none => ρ i
  | some (.Load a e) =>
    match E.memAt (u e) with
    | some m => m.read64 (g (u a))
    | none => ρ i
  | some (.SetCC c a b) =>
    match condOfCode c.val with
    | some cond =>
      if isFlagsLeaf (ar[u a]?) = true ∧ isFlagsLeaf (ar[u b]?) = true then
        optWord (R.condition cond)
      else
        match cmpCond cond (g (u a)) (g (u b)) with
        | some r => boolWord r
        | none => ρ i
    | none => ρ i
  | some (.Opaque k a b) =>
    match E.opaqueOp (u k) (g (u a)) (g (u b)) with
    | some w => w
    | none => ρ i
  | _ => ρ i

/-- **The word of a segment node at a step** with reads `R` (the state before the step): read
leaves read `R`, structural nodes compute from their children (`evalNode`), every other node is
ρ's. `fuel` bounds the depth (children are earlier nodes, so `ar.length` suffices). -/
def evalW (ar : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) : Nat → Nat → BitVec 64
  | 0, i => ρ i
  | f + 1, i => evalNode ar E ρ R (fun j => evalW ar E ρ R f j) i ar[i]?

/-- The flag state a branch reads (`Reads.flags`, `Reads.xflags`). -/
abbrev FlagState := Option (BitVec 64 × BitVec 64) × Option FlagSrc

/-- The condition `c` of a flag state (`Reads.condition` off `MulOvf`, which reads
`mulOverflow`, not the flags). -/
def FlagState.condition (f : FlagState) (c : beamc_core.mach.Cond) : Option Bool :=
  match f.1 with
  | some (a, b) => cmpCond c a b
  | none => f.2.bind (·.condition c)

/-- Two flag states give every condition alike: how a branch reads flags (`evalNode`'s `SetCC`,
`FlagsVal.cond`). A compare node reused by hash-consing fixes the compared pair, not `xflags`
(V2 / P1 12-14 00:23). -/
def FlagState.Equiv (f g : FlagState) : Prop := ∀ c, f.condition c = g.condition c

/-- The flag state of a machine read. -/
def _root_.BeamcProofs.SsaSym.W.Reads.flagState (R : Reads) : FlagState := (R.flags, R.xflags)

theorem _root_.BeamcProofs.SsaSym.W.Reads.condition_eq (R : Reads) (c : beamc_core.mach.Cond) (hc : c ≠ .MulOvf) :
    R.condition c = R.flagState.condition c := by
  cases c <;> first | exact absurd rfl hc | rfl

/-- **The flags valuation** (V2 / P1 12-13 21:25, with ρ: chosen once per path, only extended):
`φ fl` is the machine flag state while the checker's flags node is `fl`. A flags node built from a
compare (`Sub p q`) or an addition (`Add p q`) fixes it; any other (a clobber's `Fresh`, the
segment's `InFlags`) leaves it free. The branch condition the walk builds on non-compare flags,
`Opaque(OPQ_FLAGS_COND, Imm c, fl)` (codes `c ≤ 11`, `Eq` … `NoOvf`), is `φ fl`'s condition `c`. -/
structure FlagsVal (ar : WArena) (ρ : Nat → BitVec 64) (φ : Nat → FlagState) : Prop where
  sub : ∀ fl p q, ar[fl]? = some (.Sub p q) → (φ fl).1 = some (ρ (u p), ρ (u q))
  add : ∀ fl p q, ar[fl]? = some (.Add p q) → φ fl = (none, some (.add (ρ (u p)) (ρ (u q))))
  cond : ∀ i k ci fl c cond, ar[i]? = some (.Opaque k ci fl) → k.val = 61862 →
    ar[u ci]? = some (.Imm c) → c.val ≤ 11 → condOfCode c.val = some cond →
    ρ i = optWord ((φ (u fl)).condition cond)

/-- `AddrVal` (V2's `MemReadSem`): `base_off`'s shapes, `Add` / `Sub` of an `Imm`. -/
structure AddrVal (ar : WArena) (ρ : Nat → BitVec 64) : Prop where
  add : ∀ (i : Nat) (b k : U32) (c : U64), ar[i]? = some (.Add b k) → ar[u k]? = some (.Imm c) →
    ρ i = ρ (u b) + BitVec.ofNat 64 c.val
  sub : ∀ (i : Nat) (b k : U32) (c : U64), ar[i]? = some (.Sub b k) → ar[u k]? = some (.Imm c) →
    ρ i = ρ (u b) - BitVec.ofNat 64 c.val

/-- **`AddrVal` from `PathVal`.** -/
theorem PathVal.addrVal {ar : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : PathVal ar E ρ) : AddrVal ar ρ where
  add i b k c hn hk := by rw [h.add i b k hn, h.imm _ c hk]
  sub i b k c hn hk := by rw [h.sub i b k hn, h.imm _ c hk]

/-- The registers of the checker's state: `reg_get`'s table, register `r` holds node `x`. -/
def RegHolds (st : BeamcCore.CertCheck.certcheck_mach.MState) (r x : Nat) : Prop :=
  ∃ e ∈ st.regs.val, e.1.val = r ∧ e.2.val = x

/-- The path's memory in the current epoch: the epoch's entry memory with the epoch's writes in
order (8-byte stores only: #1481 rejects narrower ones). -/
def applyWrites (ρ : Nat → BitVec 64) (M : Memory) (ws : List (U32 × U8 × U32)) : Memory :=
  ws.foldl (fun m w => m.write64 (ρ w.1.val) (ρ w.2.2.val)) M

/-- **The walk invariant** at a path index: the target machine's registers, flags and memory are
what ρ and φ give the checker's `MState` (memory: the current epoch's entry memory `E.memAt
st.epoch` plus this epoch's writes). -/
structure HoldsM (ρ : Nat → BitVec 64) (φ : Nat → FlagState) (E : WEnv)
    (st : BeamcCore.CertCheck.certcheck_mach.MState) (R' : Reads) : Prop where
  regs : ∀ r x, RegHolds st r x → R'.reg r = ρ x
  /-- The flags: while the checker has a flags node, the machine's flag state reads as `φ` of it. -/
  flags : st.flags.val ≠ 4294967295 → R'.flagState.Equiv (φ st.flags.val)
  mem : ∃ M, E.memAt st.epoch.val = some M ∧ R'.mem = applyWrites ρ M st.mem.val
  /-- The first `mem_facts` entries of the write list are facts about the epoch's entry memory
  (#1754: the start contract's memory locations, the frame slots a collection carried): they hold
  in it. -/
  facts : st.mem_facts.val ≤ st.mem.val.length ∧
    ∀ M, E.memAt st.epoch.val = some M → ∀ j (hj : j < st.mem.val.length),
    j < st.mem_facts.val → M.read64 (ρ st.mem.val[j].1.val) = ρ st.mem.val[j].2.2.val

/-- **NO-PIN-BIND**: the checker's register table binds no node to SP or `ctx` (`reg_set` is
never reached for them: `apply_writes` / `finish_barrier` refuse such a write, `start_loc` such
an entry location). -/
def NoPinBind (st : BeamcCore.CertCheck.certcheck_mach.MState) : Prop :=
  ∀ e ∈ st.regs.val, e.1.val ≠ st.sp_reg.val ∧ e.1.val ≠ st.ctx_reg.val

/-- **The pinned registers** at a path index (P1 12-14 01:27): SP is the entry SP plus the
producer's offset `d` at this point (segment data), the context register is the entry `ctx`.
Kept by every step that writes neither (`StepEffect.regK` does not cover them, NO-PIN-BIND,
主控 12-18 14:25: T5's frame enter / exit lemmas rebuild it). With `HoldsM` it is the walk invariant's machine half. -/
def Pins (spR ctxR : Nat) (d : BitVec 64) (E : WEnv) (R' : Reads) : Prop :=
  R'.reg spR = E.spEntry + d ∧ R'.reg ctxR = E.ctx

/-- **Extension of a path valuation** (the step obligation keeps ρ and the epoch memories, and
only extends them): a valuation coherent on a prefix of the arena stays coherent when the arena
grows by nodes the new valuation evaluates coherently, as long as it agrees on the old nodes. The
epoch memories agree on every epoch already started (`memAgree`); a new epoch only adds one. -/
def Extends (ar ar' : WArena) (E E' : WEnv) (ρ ρ' : Nat → BitVec 64) : Prop :=
  ar <+: ar' ∧ (∀ x, x < ar.length → ρ' x = ρ x) ∧
    (∀ e, e ≤ E.epoch → E'.memAt e = E.memAt e)

/-! ## What one segment step does to the machine (the L1 / E2 interface, P1 / V2 12-13 23:35) -/

abbrev SegWrite := BeamcCore.CertCheck.opt_verify.seg.Write
abbrev SegLoc := BeamcCore.CertCheck.opt_verify.seg.Loc

/-- `NONE` as a node index. -/
def noneIdx : Nat := 4294967295

/-- The last write of the step to location `l` stores node `i` (not a clobber). -/
def LastWrite (ws : List SegWrite) (l : SegLoc) (i : Nat) : Prop :=
  ∃ k, ∃ hk : k < ws.length, ws[k].loc = l ∧ ws[k].val.val = i ∧ i ≠ noneIdx ∧
    ∀ k' (hk' : k' < ws.length), k < k' → ws[k'].loc ≠ l

/-- The step does not write location `l`. -/
def NoWrite (ws : List SegWrite) (l : SegLoc) : Prop := ∀ w ∈ ws, w.loc ≠ l

/-- The memory writes of the step in order: (address node, value node). -/
def memW (ws : List SegWrite) : List (U32 × U32) :=
  ws.filterMap fun w => match w.loc with
    | .Mem a _ => some (a, w.val)
    | _ => none

/-- **The effect of one segment step on the machine** (`R`: the reads before the step, `R'`: the
state after; every value is read before any write). Values are the functional words `evalW`
(fuel `i + 1`) under any coherent ρ: on a machine tree they depend only on `E` and `R`
(`denote_eval`). Delivered per `SymStep` pattern by L1 / E2 (LV); the walk consumes its
pin-free form `StepEffectP`. -/
structure StepEffect (A : WArena) (E : WEnv) (R R' : Reads) (ws : List SegWrite) : Prop where
  regW : ∀ r i, LastWrite ws (.Reg r) i → ∀ ρ, PathVal A E ρ → R'.reg r.val = evalW A E ρ R (i + 1) i
  regK : ∀ r, NoWrite ws (.Reg r) → R'.reg r.val = R.reg r.val
  flagsW : ∀ i, LastWrite ws .Flags i → FlagsW A E R i R'
  flagsK : NoWrite ws .Flags → R'.flagState = R.flagState
  mem : ∀ ρ, PathVal A E ρ → ∃ vs : List (BitVec 64), vs.length = (memW ws).length ∧
    (∀ k (hk : k < (memW ws).length) (hv : k < vs.length), ((memW ws)[k]).2.val ≠ noneIdx →
      vs[k] = evalW A E ρ R (((memW ws)[k]).2.val + 1) ((memW ws)[k]).2.val) ∧
    R'.mem = ((memW ws).zip vs).foldl
      (fun m p => m.write64 (evalW A E ρ R (p.1.1.val + 1) p.1.1.val) p.2) R.mem

/-- **The step effect the walk consumes** (**NO-PIN-BIND**, 主控 12-18 14:25, superseding the
P1 12-14 rule): `StepEffect` with `regK` for every register but the pinned `spR` / `ctxR` (the
checker state's `sp_reg` / `ctx_reg`). The checker never binds a node to either (`NoPinBind`), so
the walk needs no word for them; `Pins` tracks them. A frame enter / exit (SP moves, not a write)
gives this form only; every other step gives the full `StepEffect` (`StepEffect.toP`). -/
structure StepEffectP (A : WArena) (E : WEnv) (R R' : Reads) (ws : List SegWrite)
    (spR ctxR : Nat) : Prop where
  regW : ∀ r i, LastWrite ws (.Reg r) i → ∀ ρ, PathVal A E ρ → R'.reg r.val = evalW A E ρ R (i + 1) i
  regK : ∀ r, r.val ≠ spR → r.val ≠ ctxR → NoWrite ws (.Reg r) → R'.reg r.val = R.reg r.val
  flagsW : ∀ i, LastWrite ws .Flags i → FlagsW A E R i R'
  flagsK : NoWrite ws .Flags → R'.flagState = R.flagState
  mem : ∀ ρ, PathVal A E ρ → ∃ vs : List (BitVec 64), vs.length = (memW ws).length ∧
    (∀ k (hk : k < (memW ws).length) (hv : k < vs.length), ((memW ws)[k]).2.val ≠ noneIdx →
      vs[k] = evalW A E ρ R (((memW ws)[k]).2.val + 1) ((memW ws)[k]).2.val) ∧
    R'.mem = ((memW ws).zip vs).foldl
      (fun m p => m.write64 (evalW A E ρ R (p.1.1.val + 1) p.1.1.val) p.2) R.mem

/-- A full step effect is a pin-free one for any pins. -/
theorem StepEffect.toP {A : WArena} {E : WEnv} {R R' : Reads} {ws : List SegWrite}
    (h : StepEffect A E R R' ws) (spR ctxR : Nat) : StepEffectP A E R R' ws spR ctxR :=
  ⟨h.regW, fun r _ _ hn => h.regK r hn, h.flagsW, h.flagsK, h.mem⟩

/-! ### Path literals (`ps.lits`, P1 12-15 00:19; moved here from B3's `WordRule.lean`) -/

/-- Literal `l` (a condition node) has polarity `pol` under `ρ`. -/
def LitTrue (ρ : Nat → BitVec 64) (l : Nat) (pol : Bool) : Prop :=
  ρ l = boolWord pol

/-- Every literal of `pre` is true. -/
def LitsTrue (ρ : Nat → BitVec 64) (pre : BeamcCore.CertCheck.certcheck_word.Lits) : Prop :=
  ∀ p ∈ pre.v.val, LitTrue ρ p.1.val p.2

/-- **Literals survive an extension of the valuation** that keeps the old nodes' words. -/
theorem LitsTrue.extend {ρ ρ' : Nat → BitVec 64} {n0 : Nat}
    {pre : BeamcCore.CertCheck.certcheck_word.Lits} (h : LitsTrue ρ pre)
    (below : ∀ p ∈ pre.v.val, p.1.val < n0) (hold : ∀ x, x < n0 → ρ' x = ρ x) :
    LitsTrue ρ' pre :=
  fun p hp => by unfold LitTrue; rw [hold _ (below p hp)]; exact h p hp

end BeamcProofs.RouteB.Checker.MachInv
