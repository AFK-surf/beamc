import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.FullBinary

namespace BeamcProofs.Spec

/-- Primitive arguments are resolved before evaluation. The enclosing machine determines
guard and exception control and binds the results. -/
inductive Prim where
  | move
  | add | sub | mul
  | requireExact
  | bsStartMatch
  | bsEnsure (width : Nat) (unit : Option Nat)
  | bsGetInteger (unit : Nat) (endian : Endian) (signed : Bool)
  | bsGetBinary (unit : Nat)
  | bsGetPosition
  | bsSetPosition
  | bsSkip (unit : Nat)
  | bsCreateBin (segments : List BinSegment)
  | putMapAssoc
  | putMapExact
  | getMapElements
  | hasMapFields
  | putRecord (layout : RecordLayout) (create : Bool) (keys : List Nat)
  | updateRecord (size : Nat) (indices : List Nat)
  | getRecordElements (keys : List Nat)
  | makeFun (target : FunRef)
  | callBif (modAtom funAtom : Nat)
  | send
  | recvMarkerReserve
  | recvMarkerBind
  | recvMarkerUse
  | recvMarkerClear
  | loopRec
  | recvNext
  | removeMessage
  | gcSafepoint (words : Nat)
  deriving Repr

inductive PrimOutcome (World : Type) where
  | values (values : List FullVal) (process : Process World) (trace : Trace := [])
  | failed (exception : Exception) (process : Process World) (trace : Trace := [])
  | malformed

private def badarg : Exception := ⟨.error, .atom atomBadarg, .nil⟩

private def taggedError (tag : Nat) (value : FullVal) : Exception :=
  ⟨.error, .tuple [.atom tag, value], .nil⟩

private def getCtx (process : Process World) : FullVal → Option (Nat × MatchCtx)
  | .matchCtx address => process.heap[address]?.map (address, ·)
  | _ => none

private def consume (process : Process World) (ref : FullVal) (width : MatchCtx → Option Nat)
    (read : BitSlice → List FullVal) : PrimOutcome World :=
  match getCtx process ref with
  | some (address, ctx) =>
    match (width ctx).bind ctx.take with
    | some (part, rest) => .values (read part) { process with
      heap := process.heap.set! address rest }
    | none => .failed badarg process
  | none => .failed badarg process

private def binaryWidth (runtime : Runtime World) (size : FullVal) (unit : Nat) (ctx : MatchCtx) :
    Option Nat :=
  match size with
  | .atom a =>
    if a = runtime.allAtom ∧ ctx.remaining % max 1 unit = 0 then some ctx.remaining else none
  | _ => segmentWidth size unit

private def mapGet (entries : List (FullVal × FullVal)) (key : FullVal) : Option FullVal :=
  entries.findSome? fun (k, v) => if k.exactEq key then some v else none

private def mapPut (entries : List (FullVal × FullVal)) (key value : FullVal) :
    List (FullVal × FullVal) :=
  match entries with
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if k.exactEq key then (k, value) :: rest else (k, v) :: mapPut rest key value

private def mapPutMany (exact : Bool) (process : Process World) :
    List (FullVal × FullVal) → List FullVal → PrimOutcome World
  | entries, [] => .values [.map entries] process
  | entries, key :: value :: rest =>
    if exact && (mapGet entries key).isNone then .failed (taggedError atomBadkey key) process
    else mapPutMany exact process (mapPut entries key value) rest
  | _, [_] => .malformed

private def mapGetMany (withResults : Bool) (process : Process World)
    (args : List FullVal) : PrimOutcome World :=
  match args with
  | .map entries :: keys =>
    match keys.mapM (mapGet entries) with
    | some vals => .values (if withResults then vals else []) process
    | none => .failed badarg process
  | _ :: _ => .failed badarg process
  | [] => .malformed

private def updateFields : List (Nat × FullVal) → List Nat → List FullVal →
    Option (List (Nat × FullVal))
  | fields, [], [] => some fields
  | fields, key :: keys, value :: values =>
    if fields.any (·.1 == key) then
      updateFields (fields.map fun field => if field.1 = key then (key, value) else field) keys values
    else none
  | _, _, _ => none

private def updateTuple : List FullVal → List Nat → List FullVal → Option (List FullVal)
  | fields, [], [] => some fields
  | fields, i :: indices, value :: values =>
    if i < fields.length then updateTuple (fields.set i value) indices values else none
  | _, _, _ => none

private def arithmetic (f : Int → Int → Int) (process : Process World) :
    List FullVal → PrimOutcome World
  | [.int a, .int b] => .values [.int (f a b)] process
  | [_, _] => .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | _ => .malformed

def Prim.eval (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim → List FullVal → PrimOutcome World
  | .move, [value] => .values [value] process
  | .add, args => arithmetic (· + ·) process args
  | .sub, args => arithmetic (· - ·) process args
  | .mul, args => arithmetic (· * ·) process args
  | .requireExact, [a, b] =>
    if a.exactEq b then .values [] process else .failed badarg process
  | .bsStartMatch, [.bitstring slice] =>
    .values [.matchCtx process.heap.size] { process with heap := process.heap.push ⟨slice, 0⟩ }
  | .bsStartMatch, [value] =>
    if (getCtx process value).isSome then .values [value] process else .failed badarg process
  | .bsEnsure width unit, [ref] =>
    match getCtx process ref with
    | none => .failed badarg process
    | some (_, ctx) =>
      let ok := match unit with
        | none => ctx.remaining == width
        | some u => width ≤ ctx.remaining && (ctx.remaining - width) % max 1 u == 0
      if ok then .values [] process else .failed badarg process
  | .bsGetInteger unit endian signed, [ref, size] =>
    consume process ref (fun _ => segmentWidth size unit) fun bits => [.int (bits.integer endian signed)]
  | .bsGetBinary unit, [ref, size] =>
    consume process ref (binaryWidth runtime size unit) fun bits => [.bitstring bits]
  | .bsGetPosition, [ref] =>
    match getCtx process ref with
    | some (_, ctx) => .values [.int ctx.position] process
    | none => .failed badarg process
  | .bsSetPosition, [ref, .int position] =>
    match getCtx process ref with
    | some (address, ctx) =>
      if position < 0 then .failed badarg process
      else match ctx.seek position.toNat with
        | some next => .values [] { process with heap := process.heap.set! address next }
        | none => .failed badarg process
    | none => .failed badarg process
  | .bsSetPosition, [_, _] => .failed badarg process
  | .bsSkip unit, [ref, size] => consume process ref (binaryWidth runtime size unit) fun _ => []
  | .bsCreateBin segments, vals =>
    match BinSegment.build runtime.allAtom segments vals with
    | some bits => .values [.bitstring ⟨bits⟩] process
    | none => .failed badarg process
  | .putMapAssoc, .map entries :: args => mapPutMany false process entries args
  | .putMapExact, .map entries :: args => mapPutMany true process entries args
  | .putMapAssoc, value :: _ | .putMapExact, value :: _ =>
    .failed (taggedError atomBadmap value) process
  | .getMapElements, args => mapGetMany true process args
  | .hasMapFields, args => mapGetMany false process args
  | .putRecord layout true keys, args =>
    if layout.accessible caller then
      match updateFields layout.defaults keys args with
      | some fields => .values [.record layout.modAtom layout.nameAtom layout.visibility fields] process
      | none => .failed badarg process
    else .failed badarg process
  | .putRecord layout false keys, original@(.record modAtom nameAtom visibility fields) :: vals =>
    if layout.modAtom == modAtom && layout.nameAtom == nameAtom && layout.accessible caller then
      match updateFields fields keys vals with
      | some updated => .values [.record modAtom nameAtom visibility updated] process
      | none => .failed badarg process
    else .failed (taggedError atomBadrecord original) process
  | .putRecord _ false _, value :: _ => .failed (taggedError atomBadrecord value) process
  | .updateRecord size indices, .tuple fields :: vals =>
    if fields.length = size then
      match updateTuple fields indices vals with
      | some updated => .values [.tuple updated] process
      | none => .failed badarg process
    else .failed badarg process
  | .updateRecord .., _ :: _ => .failed badarg process
  | .getRecordElements keys, [.record modAtom _ visibility fields] =>
    if caller == modAtom || visibility == .exportedFields then
      match keys.mapM (fun key => fields.findSome? fun (k, v) => if k = key then some v else none) with
      | some vals => .values vals process
      | none => .failed badarg process
    else .failed badarg process
  | .getRecordElements _, [_] => .failed badarg process
  | .makeFun target, env => .values [.fn target env] process
  | .callBif modAtom funAtom, args =>
    let (outcome, updated, ev) := runtime.callBif process caller modAtom funAtom args
    match outcome with
    | .returned val => .values [val] updated [ev]
    | .raised exc => .failed exc updated [ev]
  | .send, [destination, msg] =>
    let (result, world) := runtime.send process.world process.pid destination msg
    match result with
    | .returned _ => .values [msg] { process with world } [.evSend process.pid destination msg]
    | .raised exception => .failed exception { process with world }
  | .recvMarkerReserve, [] =>
    let (id, mailbox) := process.mailbox.reserve runtime.markerSlots
    .values [.int id] { process with mailbox }
  | .recvMarkerBind, [.int id, .ref ref] =>
    .values [] { process with mailbox :=
      if id < 0 then process.mailbox else process.mailbox.bind id.toNat ref }
  | .recvMarkerUse, [.ref ref] =>
    .values [] { process with mailbox := process.mailbox.useMarker ref }
  | .recvMarkerClear, [.ref ref] =>
    .values [] { process with mailbox := process.mailbox.clearMarker ref }
  | .recvMarkerBind, [_, _] | .recvMarkerUse, [_] | .recvMarkerClear, [_] =>
    .values [] process
  | .loopRec, [] =>
    match process.mailbox.peek with
    | some msg => .values [msg.value] { process with
        mailbox := { process.mailbox with peeked := some msg } }
    | none => .failed badarg { process with mailbox := { process.mailbox with peeked := none } }
  | .recvNext, [] => .values [] { process with mailbox := process.mailbox.advance }
  | .removeMessage, [] =>
    match process.mailbox.remove with
    | some (msg, mailbox) => .values [] { process with mailbox } [.evRecv process.pid msg]
    | none => .malformed
  | .gcSafepoint words, [] => .values [] process [.evGcSafepoint words]
  | _, _ => .malformed

end BeamcProofs.Spec
