/-
The builtins the F0 fragment may call (`call_ext_only` of a builtin, F0 ledger `proofs/F0.md`).

One definition, used by the F0 fragment predicate (V5, `Top`) and by `MachEv`'s BIF rows
(`RowSem.bifDirect`, the BIF branch of `RowSem.applyMfa`): a BIF outside the list has no `MachEv`
behaviour. The list holds no BIF that sends a signal, links, monitors, spawns, registers or
hibernates, so an F0 run never receives a signal it caused itself (the concrete ABI table admits
no signal arrival; from F2 on, `signals` is written with `Runtime.fetch`).

The linear checker enforces the same list (`mach_verify::linear::F0_BUILTINS`); until the
`mach_verify` extraction slice lands, the two are mirrors, compared name by name by a unit test.
Entries are added in audited batches of pure BIFs, each with its runtime row checked.
-/
namespace BeamcProofs.Spec

/-- `(module, function, arity)` of every builtin F0 may call. -/
def f0Builtins : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2)]

/-- The builtin `m:f/n` is in the F0 fragment. -/
def F0Builtin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0Builtins

instance (m f : String) (n : Nat) : Decidable (F0Builtin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0Builtins))

end BeamcProofs.Spec
