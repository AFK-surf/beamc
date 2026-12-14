/-
The builtins the F0 fragment may call (`call_ext_only` of a builtin, F0 ledger `proofs/F0.md`).

One definition, used by the F0 fragment predicate (V5, `Top`) and by `MachEv`'s BIF rows
(`RowSem.bifDirect`, the BIF branch of `RowSem.applyMfa`): a BIF outside the list has no `MachEv`
behaviour. The list holds no BIF that sends a signal, links, monitors, spawns, registers or
hibernates, so an F0 run never receives a signal it caused itself (the concrete ABI table admits
no signal arrival; from F2 on, `signals` is written with `Runtime.fetch`).

The linear checker enforces the same list (`mach_verify::linear::F0_BUILTINS`); until the
`mach_verify` extraction slice lands, the two are mirrors, compared name by name by a unit test.
Entries are added in audited batches, each with its runtime row checked:
* `erlang:get_module_info/1,2` (`beamrt/src/bif.rs` `b_get_module_info`): reads the export table.
* `erlang:display/1` (`b_display`): writes the term's ERTS `display` text and a newline to stdout
  and returns `true`; it never raises. The write is a world effect the oracle answers, observed as
  the call's `evBif` (it is not a pure-BIF table MFA). It charges reductions by text length
  (`ctx.reds_left`, a field every OSBODY row may write) and sends no signal, links, monitors,
  spawns, registers or hibernates. It has no direct-BIF key: a tail call reaches it through
  `ApplyMfaPacked` (`resolve_mfa_impl`), the row `module_info/0,1` already use.
-/
namespace BeamcProofs.Spec

/-- `(module, function, arity)` of every builtin F0 may call. -/
def f0Builtins : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1)]

/-- The builtin `m:f/n` is in the F0 fragment. -/
def F0Builtin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0Builtins

instance (m f : String) (n : Nat) : Decidable (F0Builtin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0Builtins))

/-- `erlang:display/1` is an F0 builtin (the call of the certified hello world,
`main() -> erlang:display(hello).`). -/
theorem f0Builtin_display : F0Builtin "erlang" "display" 1 := by decide

/-- The primitives `CallRt Prim` may run (R-RT-PRIM, the A0 mechanism of the F0 builtins): their
serialized opcodes (`beamc_core::encode::serialize_prim`'s return value). The linear checker and
the runtime's certified-mode gate read the same list (`mach_verify::linear::table::ADMITTED_PRIMS`,
compared code by code by `admitted_prims_match_the_lean_spec`). Admitted in audited batches (SF's
per-opcode differential classes, the R-RT-PRIM evidence); a primitive outside the list has no
`MachEv` behaviour. One line per opcode, ascending, `code, -- PrimOp::Variant (owner)`; the
convention is at `ADMITTED_PRIMS`. -/
def primAdmitted : List Nat := [
  -- 2, -- PrimOp::IsFunctionArity (example row, not admitted)
]

end BeamcProofs.Spec
