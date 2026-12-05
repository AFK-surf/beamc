module
public import BeamcCore.Lift.Types
@[expose] public section

open Aeneas.Std Result

/-- Rust's bool inequality. -/
def Bool.Insts.CoreCmpPartialEqBool.ne (x y : Bool) : Result Bool :=
  ok (x != y)

/-- Negation modulo 2^64, including zero. -/
def core.num.U64.wrapping_neg (x : U64) : Result U64 :=
  ok ⟨-x.bv⟩

/-- Rust tuple equality evaluates fields in order and short circuits. -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
    {V U T : Type} (v : core.cmp.PartialEq V V) (u : core.cmp.PartialEq U U)
    (t : core.cmp.PartialEq T T) (x y : V × U × T) : Result Bool := do
  let first ← v.eq x.1 y.1
  if first then
    let second ← u.eq x.2.1 y.2.1
    if second then t.eq x.2.2 y.2.2 else ok false
  else ok false

/-- Rust tuple inequality calls each field's inequality until one differs. -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne
    {V U T : Type} (v : core.cmp.PartialEq V V) (u : core.cmp.PartialEq U U)
    (t : core.cmp.PartialEq T T) (x y : V × U × T) : Result Bool := do
  let first ← v.ne x.1 y.1
  if first then ok true else
    let second ← u.ne x.2.1 y.2.1
    if second then ok true else t.ne x.2.2 y.2.2

/-- Clamp the mathematical product at the maximum representable u32. -/
def core.num.U32.saturating_mul (x y : U32) : Result U32 :=
  ok ⟨BitVec.ofNat _ (min U32.max (x.val * y.val))⟩

/-- The Aeneas value for a shared reference has the same contents as its referent. -/
def core.option.Option.as_ref {T : Type u} (x : Option T) : Result (Option T) :=
  ok x

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type u} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some value => ok (.Continue value)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type u) : Option Never → Result (Option T)
  | none => ok none
  | some impossible => nomatch impossible

def Str.Insts.CoreCmpPartialEqStr.eq (x y : Str) : Result Bool :=
  ok (x.val == y.val)

def alloc.string.String.as_str (s : String) : Result Str :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s

def alloc.string.String.as_bytes (s : String) : Result (Slice U8) := do
  let view ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
  core.str.Str.as_bytes view

def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne (s : String) (t : Str) : Result Bool :=
  ok (beamc_core.utf8Bytes s != t.val)

/-- Like Aeneas's other boxed allocation operations, the model omits
allocation failure and represents a box by its contents. -/
def alloc.boxed.Box.new_uninit (T : Type u) : Result (core.mem.maybe_uninit.MaybeUninit T) :=
  ok none

def alloc.boxed.BoxMaybeUninit.write {T : Type u} (_allocator : Type v)
    (_slot : core.mem.maybe_uninit.MaybeUninit T) (value : T) : Result T :=
  ok value
