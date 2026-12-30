/-
Printing values of the extracted types back as Lean source, for data files generated from a run
of the extracted functions (`Top/F0/RunData.lean`). Executable only, outside the kernel: nothing
here is a proof.

* `derive_json_closure T₁ … Tₙ` derives `ToJson` for every inductive type of the extracted
  namespaces (`BeamcCore.*`, `beamc_core.*`) that `T₁ … Tₙ` reach, dependencies first.
* `source ty j` prints the `ToJson` image `j` of a value of type `ty` as a Lean term that
  elaborates back to that value: structures and constructors as fully qualified applications,
  scalars as `n#u32`, vectors and slices as `vec [...]` / `slice [...]`, which the generated
  file defines (`alloc.vec.Vec.from` / `Slice.from` with the length bound as an auto-param).
-/
import Lean
import Aeneas

open Lean Elab Command Meta Aeneas Aeneas.Std

namespace BeamcProofs.DiffFuzz.LeanSource

instance {ty : UScalarTy} : ToJson (UScalar ty) := ⟨fun x => toJson x.val⟩
instance {ty : IScalarTy} : ToJson (IScalar ty) := ⟨fun x => toJson x.val⟩
instance {α : Type} [ToJson α] : ToJson (alloc.vec.Vec α) := ⟨fun v => toJson v.val.toArray⟩
instance {α : Type} [ToJson α] : ToJson (Slice α) := ⟨fun v => toJson v.val.toArray⟩
instance {α : Type} {n : Usize} [ToJson α] : ToJson (Aeneas.Std.Array α n) := ⟨fun v => toJson v.val.toArray⟩

/-- A constant of the extracted namespaces. -/
def extracted (n : Name) : Bool :=
  n.getRoot == `BeamcCore || n.getRoot == `beamc_core

/-- The extracted inductive types a type mentions, seen through extracted definitions
(`def ssa.ValId := Std.U32`). -/
partial def mentioned (env : Environment) (seen : NameSet) (e : Expr) : NameSet × List Name :=
  e.getUsedConstants.foldl (init := (seen, [])) fun (seen, out) c =>
    if !extracted c || seen.contains c then (seen, out)
    else
      let seen := seen.insert c
      match env.find? c with
      | some (.inductInfo _) => (seen, out ++ [c])
      | some (.defnInfo d) =>
        let (seen, more) := mentioned env seen d.value
        let (seen, more') := mentioned env seen d.type
        (seen, out ++ more ++ more')
      | _ => (seen, out)

/-- Every extracted inductive type `roots` reach, each after the types its constructors use
(one entry per mutual block, its first type). -/
partial def closure (env : Environment) (roots : List Name) : List Name := Id.run do
  let mut done : NameSet := {}
  let mut order : Array Name := #[]
  let rec visit (n : Name) (done : NameSet) (order : Array Name) : NameSet × Array Name :=
    if done.contains n then (done, order) else
    match env.find? n with
    | some (.inductInfo i) =>
      let done := i.all.foldl (fun s m => s.insert m) done
      let deps := i.all.foldl (init := []) fun acc m =>
        match env.find? m with
        | some (.inductInfo mi) =>
          mi.ctors.foldl (init := acc) fun acc c =>
            match env.find? c with
            | some ci => acc ++ (mentioned env {} ci.type).2
            | none => acc
        | _ => acc
      let (done, order) := deps.foldl (fun (d, o) x => if i.all.contains x then (d, o) else visit x d o)
        (done, order)
      (done, order.push i.all.head!)
    | _ => (done, order)
  for r in roots do
    (done, order) := visit r done order
  return order.toList

/-- `derive_json_closure T …`: `deriving instance ToJson` for every extracted inductive type the
given types reach, dependencies first. -/
elab "derive_json_closure " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  for n in closure env roots do
    let some (.inductInfo i) := env.find? n | continue
    let idents := i.all.toArray.map fun m => mkIdent (`_root_ ++ m)
    elabCommand (← `(deriving instance Lean.ToJson for $idents,*))

/-! ## Printing -/

def uscalarSuffix : Name → String
  | ``UScalarTy.Usize => "usize" | ``UScalarTy.U8 => "u8" | ``UScalarTy.U16 => "u16"
  | ``UScalarTy.U32 => "u32" | ``UScalarTy.U64 => "u64" | _ => "u128"

def iscalarSuffix : Name → String
  | ``IScalarTy.Isize => "isize" | ``IScalarTy.I8 => "i8" | ``IScalarTy.I16 => "i16"
  | ``IScalarTy.I32 => "i32" | ``IScalarTy.I64 => "i64" | _ => "i128"

/-- An `Except String` result in `MetaM`. -/
def ex {α : Type} : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError e

/-- A fully qualified reference to a constant. -/
def ref (n : Name) : String := "_root_." ++ toString n

def paren (s : String) : String := "(" ++ s ++ ")"

/-- The field / constructor key `ToJson` uses for a name. -/
def key (n : Name) : String := n.eraseMacroScopes.toString (escape := false)

mutual

/-- `j` (the `ToJson` image of a value of type `ty`) as Lean source. -/
partial def source (ty : Expr) (j : Json) : MetaM String := do
  let ty ← instantiateMVars ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  match fn.constName?, args with
  | some ``UScalar, #[k] =>
    let some kn := (← whnf k).constName? | throwError "scalar kind {k}"
    let n ← ex (j.getNat?)
    return s!"{n}#{uscalarSuffix kn}"
  | some ``IScalar, #[k] =>
    let some kn := (← whnf k).constName? | throwError "scalar kind {k}"
    let n ← ex (j.getInt?)
    return if n < 0 then s!"({n})#{iscalarSuffix kn}" else s!"{n}#{iscalarSuffix kn}"
  | some ``alloc.vec.Vec, #[α] =>
    return paren s!"vec {← list α j}"
  | some ``Slice, #[α] =>
    return paren s!"slice {← list α j}"
  | some ``Aeneas.Std.Array, #[α, _] =>
    -- The length is the expected type's; `Array.make`'s default proof checks it.
    return paren s!"{ref ``Aeneas.Std.Array.make} _ {← list α j}"
  | some ``List, #[α] => list α j
  | some ``_root_.Array, #[α] => return "#" ++ (← list α j)
  | some ``Option, #[α] =>
    if j.isNull then return "none" else return paren s!"some {← source α j}"
  | some ``Prod, #[α, β] =>
    let a ← ex (j.getArrVal? 0)
    let b ← ex (j.getArrVal? 1)
    return paren s!"{← source α a}, {← source β b}"
  | some ``String, _ => return (← ex j.getStr?).quote
  | some ``Bool, _ => return toString (← ex j.getBool?)
  | some ``Nat, _ => return toString (← ex j.getNat?)
  | some ``Unit, _ => return "()"
  | some n, _ =>
    match (← getEnv).find? n with
    | some (.inductInfo i) => inductive_ i ty j
    | some (.defnInfo _) =>
      let some ty' ← unfoldDefinition? ty | throwError "cannot unfold {ty}"
      source ty' j
    | _ => throwError "no printer for {ty}"
  | none, _ => throwError "no printer for {ty}"

/-- A list, element by element. -/
partial def list (α : Expr) (j : Json) : MetaM String := do
  let xs ← ex j.getArr?
  let parts ← xs.toList.mapM (source α)
  -- One element per line once the list gets long (whitespace does not matter to Lean).
  if (parts.foldl (fun n p => n + p.length + 2) 0) ≤ 100 then
    return "[" ++ ", ".intercalate parts ++ "]"
  -- Pack short elements into lines of about 100 characters.
  let (lines, cur) := parts.foldl (init := (([] : List String), "")) fun (lines, cur) p =>
    if cur.isEmpty then (lines, p)
    else if cur.length + p.length + 2 ≤ 96 && !p.contains '\n' && !cur.contains '\n' then
      (lines, cur ++ ", " ++ p)
    else (lines ++ [cur], p)
  let lines := if cur.isEmpty then lines else lines ++ [cur]
  return "[\n    " ++ ",\n    ".intercalate lines ++ "]"

/-- The arguments of constructor `c` applied to the parameters of `ty`, as source, from the
JSON `ToJson` gave for them (an object by field name, an array, or the single argument). -/
partial def ctorArgs (c : Name) (ty : Expr) (payload : Option Json) : MetaM (List String) := do
  let ci ← getConstInfoCtor c
  let ctorTy ← instantiateForall ci.type ty.getAppArgs
  forallTelescopeReducing ctorTy fun xs _ => do
    let n := xs.size
    let mut out : List String := []
    for idx in [0:n] do
      let decl ← xs[idx]!.fvarId!.getDecl
      let v ← argJson c n idx decl.userName payload
      out := out ++ [← source decl.type v]
    return out

/-- The JSON of argument `idx` of `n` of constructor `c`. -/
partial def argJson (c : Name) (n idx : Nat) (field : Name) (payload : Option Json) : MetaM Json :=
  match payload with
  | none => throwError "constructor {c} has arguments but no payload"
  | some p =>
    if n == 1 then pure p else
    match p with
    | .obj _ => ex (p.getObjVal? (key field))
    | .arr a => pure a[idx]!
    | _ => throwError "constructor {c}: payload {p.compress}"

partial def inductive_ (i : InductiveVal) (ty : Expr) (j : Json) : MetaM String := do
  let env ← getEnv
  if isStructure env i.name then
    let some c := i.ctors.head? | throwError "no constructor"
    let fields := getStructureFields env i.name
    let ci ← getConstInfoCtor c
    let ctorTy ← instantiateForall ci.type ty.getAppArgs
    forallTelescopeReducing ctorTy fun xs _ => do
      let mut parts : List String := []
      for idx in [0:xs.size] do
        let f := fields[idx]!
        let v ← ex (j.getObjVal? (key f))
        let fty ← inferType xs[idx]!
        let fs ← source fty v
        parts := parts ++ [fs]
      -- Positional `S.mk …`, not `{ f := … }`: structure-instance fields are
      -- column-sensitive, and a multi-line field value would break the next one.
      return paren (" ".intercalate (ref c :: parts))
  else
    let (c, payload) ← match j with
      | .str s =>
        match i.ctors.find? (fun c => key c.componentsRev.head! == s) with
        | some c => pure (c, none)
        | none => throwError "no constructor {s} of {i.name}"
      | .obj _ =>
        match i.ctors.findSome? (fun c =>
            (j.getObjVal? (key c.componentsRev.head!)).toOption.map (c, ·)) with
        | some (c, v) => pure (c, some v)
        | none => throwError "no constructor of {i.name} in {j.compress}"
      | _ => throwError "constructor of {i.name}: {j.compress}"
    let args ← ctorArgs c ty payload
    if args.isEmpty then return ref c
    return paren (" ".intercalate (ref c :: args))

end

/-- `value` of type `T` as Lean source, through its `ToJson` image. -/
def print {T : Type} [ToJson T] (tyName : Name) (value : T) : MetaM String :=
  source (mkConst tyName) (toJson value)

end BeamcProofs.DiffFuzz.LeanSource
