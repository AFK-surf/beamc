import BeamcProofs.Frontend.DecodeTables

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open Spec FullMachine

private def signedBytes (bytes : List U8) : Option Int := do
  let first ← bytes.head?
  let value : Nat := bytes.foldl (fun n b => n * 256 + b.val) 0
  if 128 ≤ first.val then
    return (value : Int) - (256 : Int) ^ bytes.length
  else return (value : Int)

/-- A nonempty byte string always converts. -/
theorem signedBytes_isSome {bytes : List U8} (h : bytes ≠ []) : (signedBytes bytes).isSome := by
  cases bytes with
  | nil => exact absurd rfl h
  | cons b rest =>
    unfold signedBytes
    by_cases c : 128 ≤ b.val <;> simp [c]

private def littleMagnitude (bytes : List U8) : Nat :=
  bytes.foldr (fun b n => n * 256 + b.val) 0

/-- Convert the already parsed ETF arena. Child IDs refer to nodes, never to
raw bytes. The fuel also rejects a cyclic or ill-indexed arena. -/
def etfValue (link : Linkage) (term : etf.EtfTerm) : Nat → Nat → Option FullVal
  | 0, _ => none
  | fuel + 1, index => do
    let node ← term.nodes.val[index]?
    let child := fun i : U32 => etfValue link term fuel i.val
    match node with
    | .Int n => return .int n.val
    | .BigInt negative bytes =>
      let magnitude : Int := littleMagnitude bytes.val
      return .int (if negative then -magnitude else magnitude)
    | .Atom atom => return .atom (← link.names.idxOf? atom)
    | .Nil => return .nil
    | .FloatBits bits => return .floatBits (UInt64.ofNat bits.val)
    | .Tuple fields => return .tuple (← fields.val.mapM child)
    | .Cons head tail => return .cons (← child head) (← child tail)
    | .Binary bytes size =>
      let slice := BitSlice.ofBytes (bytes.val.map fun v => UInt8.ofNat v.val)
      return .bitstring (← slice.extract 0 size.val)
    | .Map keys values =>
      if keys.length ≠ values.length then none
      else return .map (FullVal.canonPairs (← (keys.val.zip values.val).mapM fun (k, v) => do
        return (← child k, ← child v)))
    | .Export m f a =>
      match ← child m, ← child f with
      | .atom modAtom, .atom funAtom => return .fn (.exported modAtom funAtom a.val) []
      | _, _ => none
    | .NativeRecord flags m n fields values =>
      if fields.length ≠ values.length || flags.val > 1 then none
      else
        match ← child m, ← child n with
        | .atom modAtom, .atom nameAtom =>
          let fields ← (fields.val.zip values.val).mapM fun (f, v) => do
            let .atom field ← child f | none
            return (field, ← child v)
          let visibility := if flags.val = 1 then .exportedFields else .privateFields
          return .record modAtom nameAtom visibility fields
        | _, _ => none

/-- Parse each LitT entry with the extracted ETF decoder emitted in the
same slice as `decode_module`. Preserve the original table positions. -/
def literalValues (link : Linkage) :
    List (alloc.vec.Vec U8) → Result (List (Option FullVal))
  | [] => ok []
  | entry :: rest => do
    let decoded ← etf.decode_etf entry.slice
    let value := match decoded with
      | .Ok term => etfValue link term term.nodes.length term.root.val
      | .Err _ => none
    let tail ← literalValues link rest
    ok (value :: tail)

def immediate (link : Linkage) (m : BeamModule) (literals : List (Option FullVal)) :
    BeamArg → Option FullVal
  | .Atom i => (atomId link m i.val).map .atom
  | .LiteralRef i => literals[i.val]?.join
  | .LiteralInt i => some (.int i.val)
  | .Unsigned i => if i.val < 2 ^ 63 then some (.int i.val) else none
  | .BigInt bytes => (signedBytes bytes.val).map .int
  | .FloatBits bits => some (.floatBits (UInt64.ofNat bits.val))
  | .Char c => some (.int c.val)
  | .Nil => some .nil
  | _ => none

/-- X and Y registers retain distinct slots. Argument windows and the return
register use X registers starting at slot zero. -/
def register : BeamArg → Option Nat
  | .XReg r => if r.val < 1024 then some r.val else none
  | .YReg r => if r.val < 1024 then some (1024 + r.val) else none
  | .TypedReg r isY _ =>
    if r.val < 1024 then some (if isY then 1024 + r.val else r.val) else none
  | _ => none

def source (link : Linkage) (m : BeamModule) (literals : List (Option FullVal))
    (arg : BeamArg) : Option FullBeam.Src :=
  (register arg).map FullBeam.Src.reg <|> (immediate link m literals arg).map FullBeam.Src.lit

theorem literalValue_resolves {link : Linkage} {m : BeamModule}
    {lit : List (Option FullVal)} {i : U32} {v : FullVal}
    (h : immediate link m lit (.LiteralRef i) = some v) :
    lit[i.val]? = some (some v) := by
  cases hget : lit[i.val]? with
  | none => simp [immediate, hget] at h
  | some v' =>
    simpa [immediate, hget] using h

end BeamcProofs.Frontend
