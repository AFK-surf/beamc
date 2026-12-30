/-
Representational semantics of Dual ABI call boundaries. I64 parameters and results
at these boundaries are proven fixnums. F64 values carry their exact bits. This
model gives the conversion and dispatch obligations for a worker that runs the
original body on decoded arguments.
-/
import BeamcProofs.Spec.SsaSpec

namespace BeamcProofs.Opt.PassSound.DualAbi

open BeamcProofs.Spec

inductive Rep where
  | term | i64 | f64

inductive Arg where
  | term (value : Val)
  | i64 (raw : Int)
  | f64 (bits : UInt64)

def Arg.decode : Arg → Val
  | .term v => v
  | .i64 n => .int n
  | .f64 bits => .floatBits bits

def encode : Rep → Val → Option Arg
  | .term, v => some (.term v)
  | .i64, .int n => if Ssa.fixnum? n then some (.i64 n) else none
  | .f64, .floatBits bits => some (.f64 bits)
  | _, _ => none

theorem encode_decode {rep : Rep} {v : Val} {a : Arg} (h : encode rep v = some a) :
    a.decode = v := by
  cases rep <;> cases v <;> simp [encode] at h
  all_goals first
    | solve | subst a; rfl
    | obtain ⟨_, rfl⟩ := h; rfl

def encodeArgs : List Rep → List Val → Option (List Arg)
  | [], [] => some []
  | rep :: reps, value :: values => do
    let a ← encode rep value
    let as ← encodeArgs reps values
    pure (a :: as)
  | _, _ => none

theorem encodeArgs_decode {reps : List Rep} {values : List Val} {args : List Arg}
    (h : encodeArgs reps values = some args) : args.map Arg.decode = values := by
  induction reps generalizing values args with
  | nil => cases values <;> simp [encodeArgs] at h; cases h; rfl
  | cons rep reps ih =>
    cases values with
    | nil => simp [encodeArgs] at h
    | cons v vs =>
      cases ha : encode rep v with
      | none => simp [encodeArgs, ha] at h
      | some a =>
        cases has : encodeArgs reps vs with
        | none => simp [encodeArgs, ha, has] at h
        | some as =>
          have hargs : a :: as = args := by simpa [encodeArgs, ha, has] using h
          subst args
          simp [encode_decode ha, ih has]

abbrev Result := Except (ExcClass × Val) (List Val)
abbrev Body := List Val → Result

def worker (body : Body) (rets : List Rep) (args : List Arg) :
    Option (Except (ExcClass × Val) (List Arg)) :=
  match body (args.map Arg.decode) with
  | .ok values => (encodeArgs rets values).map Except.ok
  | .error e => some (.error e)

def readReturn : Except (ExcClass × Val) (List Arg) → Result
  | .ok args => .ok (args.map Arg.decode)
  | .error e => .error e

def wrapper (body : Body) (params rets : List Rep) (values : List Val) : Option Result :=
  match encodeArgs params values with
  | none => some (body values)
  | some args => (worker body rets args).map readReturn

/-- A verified direct call uses the same worker arguments as the wrapper's fast
path. Reboxing an accepted worker result recovers the original result. A
rejected argument tuple selects the generic body. -/
theorem wrapper_sound (body : Body) (params rets : List Rep) (values : List Val)
    (hret : ∀ results, body values = .ok results →
      ∃ args, encodeArgs rets results = some args) :
    wrapper body params rets values = some (body values) := by
  cases hparams : encodeArgs params values with
  | none => simp [wrapper, hparams]
  | some args =>
    have hv := encodeArgs_decode hparams
    cases hbody : body values with
    | error e => simp [wrapper, hparams, worker, hv, hbody, readReturn]
    | ok results =>
      obtain ⟨resultArgs, hargs⟩ := hret results hbody
      simp [wrapper, hparams, worker, hv, hbody, hargs, readReturn, encodeArgs_decode hargs]

theorem redirected_call (body : Body) (params rets : List Rep) (values : List Val)
    (args : List Arg) (hargs : encodeArgs params values = some args) :
    (worker body rets args).map readReturn = wrapper body params rets values := by
  simp [wrapper, hargs]

end BeamcProofs.Opt.PassSound.DualAbi
