/-
Which extracted functions the certified build can reach, for `scripts/stage-cover.py` (`U-AENEAS-BREADTH`).

usage: CERT_REACH_OUT=F lake env lean DiffFuzzMain/CertReach.lean

Walks the body of `compile_program_with` and of everything it calls, for the target and the modes
below, and writes the names of the definitions it meets, one a line, `<mode>\t<name>`. A branch is left out only where its
condition or the value it matches is made of the target, the mode and constants alone and evaluates to the other branch; what a
function answers is followed the same way. Anything else unknown takes every branch, so the
list may be too long. It is too short only if this is wrong: a run has one target, so every value of that type is it. The selector's
state gets it from its argument, and the encoder, which is not extracted, writes its argument into the image. The modes: `CERTIFIED_BUILD` (`certifiedMode`,
Top/Pipeline.lean) and the same with `CUT_SWITCH` (`cutMode`, Top/General.lean), one for each half of `Stmt.endToEnd`; and the default build's 0, as a control. It fails unless the optimizer is met in
the default build alone, the cut check with `CUT_SWITCH` alone, and the AArch64 validator nowhere.
Also walked: the checks the driver runs on the object it wrote, and the extracted functions the statement of the top theorem uses
itself. `stage-cover.py` checks the list against what the certified route executes, and asks for a reason in each of the first two modes
that reaches a function no program runs. Executable only: nothing here is a proof.
-/
import BeamcProofs.Top.General
import BeamcCore.Verify.Funs

open Lean Meta

namespace CertReach

structure State where
  /-- What a call answers, where that is known, by function and known arguments; `none` also while it is walked. -/
  calls : Std.HashMap (Name × List (Option Expr)) (Option Expr) := {}
  variants : NameMap Nat := {}
  met : NameSet := {}

abbrev M := StateRefT State MetaM

/-- Stands for a value that is not known. -/
def unknown : Expr := .fvar ⟨`unknown⟩

def known (e : Expr) : Bool := !e.hasFVar && !e.hasLooseBVars

def moduleRoot (n : Name) : M Name := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return .anonymous
  return (env.header.moduleNames[i.toNat]!).getRoot

/-- The constructor a known value reduces to in the kernel. -/
def constructor? (e : Expr) : M (Option Expr) := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok v => return if (v.getAppFn.constName?.bind (← getEnv).find?).any (· matches .ctorInfo _) then some v else none
  | .error _ => return none

/-- The parameters a call is followed for: the target, the mode and switches made of them. -/
def followed (type : Expr) : Bool :=
  match type.getAppFn.constName? with
  | some n => n == ``Bool || n.componentsRev.head? == some `Target || n == ``Aeneas.Std.U64 ||
      (n == ``Aeneas.Std.UScalar && type.appArg!.isConstOf ``Aeneas.Std.UScalarTy.U64)
  | none => false

/-- `x.target` of a record. -/
def isTarget (env : Environment) (e : Expr) : Bool :=
  match e with
  | .proj n i _ => (getStructureFields env n)[i]? == some `target
  | .app (.const n@(.str _ "target") _) _ => env.isProjectionFn n
  | _ => false

def linuxX86 : Expr := mkConst ``BeamcCore.Opt.Target.LinuxX86_64

def isTargetType (t : Expr) : Bool := t.isConstOf ``BeamcCore.Opt.Target

/-- What stands for a value of type `t` of which nothing else is known. -/
def anyOf (t : Expr) : Expr := if isTargetType t then linuxX86 else unknown

/-- `f` applied to `k` values of which nothing is known. -/
def applied (f : Expr) : Nat → Expr
  | 0 => f
  | k + 1 => match f.headBeta.consumeMData with
    | .lam _ t b _ => applied (b.instantiate1 (anyOf t)) k
    | f => applied (.app f unknown) k

def binders : Expr → List Expr
  | .forallE _ t b _ => t :: binders b
  | _ => []

mutual

/-- Walks `e`; for a `Result`, the value it surely answers with (`ok v`), if that is known. -/
partial def walk (e : Expr) : M (Option Expr) := do
  let e := e.headBeta
  match e with
  | .mdata _ e => walk e
  | .proj _ _ b => discard <| walk b; return none
  | .lam _ t b _ => discard <| walk t; discard <| walk (b.instantiate1 (anyOf t)); return none
  | .forallE _ t b _ => discard <| walk t; discard <| walk (b.instantiate1 unknown); return none
  | .letE _ t v b _ =>
    -- other values are not kept: a join point, or a long constant, would be walked again at every use
    discard <| walk v; walk (b.instantiate1 (if known v && followed t then v else anyOf t))
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let some n := f.constName? | (discard <| walk f); args.forM (discard <| walk ·); return none
    if (n == ``Bind.bind || n == ``Aeneas.Std.bind) && args.size ≥ 2 then
      let v ← walk args[args.size - 2]!
      return ← walk (match v with | some v => mkApp args.back! v | none => applied args.back! 1)
    if (n == ``ite || n == ``dite) && args.size ≥ 5 then
      let branch (i : Nat) := walk <| mkAppN (if n == ``dite then mkApp args[i]! unknown else args[i]!) args[5:]
      if known args[1]! && known args[2]! then
        if let some v ← constructor? (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!) then
          discard <| walk args[1]!
          if v.isConstOf ``Bool.true then return ← branch 3
          if v.isConstOf ``Bool.false then return ← branch 4
      discard <| walk args[1]!
      let a ← branch 3
      let b ← branch 4
      return if a == b then a else none
    if let some info ← getMatcherInfo? n then
      let discrs := args[info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs]
      if discrs.toArray.all known then
        let value := (← getConstInfo n).instantiateValueLevelParams! f.constLevels!
        return ← walk (value.beta args)
      for d in discrs do discard <| walk d
      let mut answers := #[]
      for (alt, k) in (args[info.getFirstAltPos : info.getFirstAltPos + info.numAlts].toArray).zip info.altNumParams do
        answers := answers.push (← walk (mkAppN (applied alt (max k 1)) args[info.arity:]))
      return if answers.all (· == answers[0]!) then answers[0]?.join else none
    if let .str t "casesOn" := n then
      if let some (.inductInfo t) := (← getEnv).find? t then
        let major := t.numParams + 1 + t.numIndices
        if args.size > major + t.numCtors then
          let rest := args[major + 1 + t.numCtors:]
          if known args[major]! then
            if let some v ← constructor? args[major]! then
              if let some i := t.ctors.findIdx? (some · == v.getAppFn.constName?) then
                return ← walk (mkAppN (mkAppN args[major + 1 + i]! v.getAppArgs[t.numParams:]) rest)
          discard <| walk args[major]!
          let mut answers := #[]
          for (minor, c) in args[major + 1 : major + 1 + t.numCtors].toArray.zip t.ctors.toArray do
            let some (.ctorInfo c) := (← getEnv).find? c | continue
            answers := answers.push (← walk (mkAppN (applied minor c.numFields) rest))
          return if answers.all (· == answers[0]!) then answers[0]?.join else none
    if let some p := (← getEnv).getProjectionFnInfo? n then
      -- `eq` or `ne` of a known instance: how the target is compared
      let some (.ctorInfo c) := (← getEnv).find? p.ctorName | return none
      let params := c.numParams
      if (`Aeneas.Std.core.cmp.PartialEq).isPrefixOf p.ctorName && args.size > params && known args[params]! then
        if let some v ← constructor? args[params]! then
          if let some m := v.getAppArgs[params + p.i]? then
            discard <| walk args[params]!
            return ← walk (mkAppN m args[params + 1:])
    if (`Target.Insts.CoreCmpPartialEqTarget.eq).isSuffixOf n && args.size == 2 && args.all known then
      -- two targets; it compares discriminants as `isize`, whose width the kernel does not know
      if let (some a, some b) := (← constructor? args[0]!, ← constructor? args[1]!) then
        modify fun s => { s with met := s.met.insert n }
        return some (mkConst (if a == b then ``Bool.true else ``Bool.false))
    args.forM (discard <| walk ·)
    if (n == ``Aeneas.Std.lift || n.componentsRev.head? == some `ok) && args.size > 0 then
      return if known args.back! then some args.back! else none
    let root ← moduleRoot n
    if root == `BeamcCore || (`Aeneas.Std.core.cmp.PartialEq).isPrefixOf n && args.all known then return ← call n f.constLevels! args
    return none
  | _ => return none

/-- Walks the body of `n`, once for what is known of its arguments (after eight such cases, for nothing known). -/
partial def call (n : Name) (levels : List Level) (args : Array Expr) : M (Option Expr) := do
  let some info := (← getEnv).find? n | return none
  modify fun s => { s with met := s.met.insert n }
  let some value := info.value? (allowOpaque := true) | return none
  let comparison := (`Aeneas.Std.core.cmp.PartialEq).isPrefixOf n
  let mut given := []
  for (t, a) in (binders info.type).zip args.toList do
    given := given ++ [← if comparison then pure (some a) else if followed t && known a then (do return (← constructor? a).orElse fun _ => some a) else pure none]
  let count := ((← get).variants.find? n).getD 0
  if given.any (·.isSome) && !(← get).calls.contains (n, given) then
    if count ≥ 8 && !comparison then given := given.map fun _ => none
    else modify fun s => { s with variants := s.variants.insert n (count + 1) }
  if let some v := (← get).calls[(n, given)]? then return v
  modify fun s => { s with calls := s.calls.insert (n, given) none }
  let env ← getEnv
  let body := (value.instantiateLevelParams info.levelParams levels).replace fun e => if isTarget env e then some linuxX86 else none
  let answer ← walk (body.beta ((given.zip (binders info.type)).toArray.map fun (g, t) => g.getD (anyOf t)))
  modify fun s => { s with calls := s.calls.insert (n, given) answer }
  return answer

end

/-- The mutually recursive functions defined by each `f.mutual`, whose body no longer names them. -/
def mutuals : MetaM (NameMap (Array Name)) := do
  let env ← getEnv
  let mut out := {}
  for (n, info) in env.constants.map₁.toList do
    unless n.getRoot == `beamc_core || n.getRoot == `BeamcCore do continue
    let some value := info.value? (allowOpaque := true) | continue
    if n.componentsRev.head? == some `mutual then continue
    for c in value.getUsedConstants do
      if c.componentsRev.head? == some `mutual then
        out := out.insert c ((out.find? c).getD #[] |>.push n)
  return out

/-- The extracted functions the statement of the top theorem speaks of: those its definitions use, proofs not looked into. -/
partial def stated (n : Name) (seen : NameSet) : MetaM NameSet := do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return seen
  if (env.header.moduleNames[i.toNat]!).getRoot != `BeamcProofs then return seen
  let some info := env.find? n | return seen
  if info matches .thmInfo _ then return seen
  for e in [some info.type, info.value? (allowOpaque := true)].reduceOption do
    for c in e.getUsedConstants do seen ← stated c seen
  if let .inductInfo t := info then
    for c in t.ctors do seen ← stated c seen
  return seen

/-- `compile_program_with` at the target and `mode`, the driver's checks of the object, and `more`. -/
def reach (mode : Expr) (groups : NameMap (Array Name)) (more : Array Name) : MetaM NameSet := do
  let entry := ``BeamcCore.Orch.compile_program_with
  let info ← getConstInfo entry
  let args := (binders info.type).toArray.map fun t =>
    if t.getAppFn.constName?.any (·.componentsRev.head? == some `Target) then linuxX86
    else if followed t then mode else unknown
  let (_, s) ← (do
    discard <| call entry (info.levelParams.map fun _ => .zero) args
    for n in [``BeamcCore.Verify.encode.verify.objtab.verify_object_tables,
        ``BeamcCore.Verify.encode.verify.objlits.snapshot, ``BeamcCore.Verify.encode.verify.objlits.verify_object_literals] do
      discard <| call n [] #[unknown, unknown]
    for n in more do
      let info ← getConstInfo n
      discard <| call n (info.levelParams.map fun _ => .zero) ((binders info.type).toArray.map fun (t : Expr) => if t.isConstOf ``Aeneas.Std.U64 then unknown else anyOf t)).run {}
  return s.met.toList.foldl (fun met n => ((groups.find? n).getD #[]).foldl (·.insert ·) met) s.met

open Aeneas.Std in
def cutMode : U64 := BeamcProofs.Top.certifiedMode ||| BeamcCore.Orch.build_mode.CUT_SWITCH

open Aeneas.Std in
def defaultMode : U64 := 0#u64

run_meta do
  let some out ← IO.getEnv "CERT_REACH_OUT" | return
  let h ← IO.FS.Handle.mk out .write
  let groups ← mutuals
  let spoken ← stated ``BeamcProofs.Top.General.Stmt.endToEnd {}
  for (label, mode) in [("certified", mkConst ``BeamcProofs.Top.certifiedMode), ("cut", mkConst ``cutMode), ("default", mkConst ``defaultMode)] do
    let mut names ← reach mode groups #[]
    if label == "certified" then
      -- what the theorem speaks of itself has to be compared too
      let mut more := #[]
      for n in spoken do
        if !names.contains n && (← (moduleRoot n).run' {}) == `BeamcCore then
          if let some (.defnInfo _) := (← getEnv).find? n then more := more.push n
      logInfo m!"the statement speaks of {more.size} definitions compile_program_with does not reach: {more}"
      names := names.append (← reach mode groups more)
    let met (suffix : String) := names.toList.any fun n => n.toString.endsWith suffix
    if met "a64.walk_function" || met "opt.optimize_program" != (label == "default") || met "check_program_cut" != (label == "cut")
        || met "check_program_strict" != (label == "certified") then
      logError m!"{label}: the wrong branches of compile_program_with"
    logInfo m!"{label}: {names.size} definitions"
    for n in names do h.putStrLn s!"{label}\t{n}"

end CertReach
