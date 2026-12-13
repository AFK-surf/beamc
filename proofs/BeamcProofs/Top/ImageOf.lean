/-
Reading a compiled program as an `Image` (`Top/Pipeline.lean`): the one definition the F0
instance's data (`Top/F0/RunData.lean`: `imgF0 := Image.ofCompiled tablesF0`), the encoder rows of
the F0 closure table (row 17 `encodedRows`, row 5 `entries`) and the byte slices of row 19 refer to.

`CompiledTables` is what the Rust `CompiledProgram` holds, as read by the runtime:

Every address is **relative to the start of `text`** (the code start, `beamc_code_start`), as in
`BytesAt` and the ISA models' `pc`; loading at an address is `META-IMAGE`.

* `text`: `CompiledProgram::text` (or the object's `.text` section). Relocations are **not**
  applied here: applying them as the system linker and the loader do is `META-IMAGE` (and the
  linker `TCB-LINK`).
* `stackMaps`: `CompiledProgram::stack_maps`, the rows the collector reads; `pc_offset` is
  code-relative, an offset into `text`.
* `redsSites`: `(address, cost)` of every reduction check `reds_left -= cost; jle yield`, as the
  encode validator's walk found them (`encode::verify::verify_encoded_sites`). No table of the
  object holds them (the runtime never reads them): a model annotation of the validated layout.
  `none` for a table read back from an object.
* `exports`: `(module, function, arity, xentry)` of each row of the export table the runtime
  reads (`beamc_export_table`; `verify_encoded` checks every row against `funcs`). `xentry` is the
  code-relative address of the function's x-entry stub, where the runtime starts a process;
  `0`: the runtime cannot start it there.
* `atoms`: `CompiledProgram::atom_table` (for `Image.atoms`, F0 row 24').
* `relocs`: `CompiledProgram::relocs`, the relocations of `text` (offsets into `text`); for a
  table read back from an object, its `.text` relocation section (`Image.relocs`).

`redsSites`, `exports` and `atoms` are `Option`: `none` where a reading does not provide them
(an object whose packed export table or atom table is not decoded yet). The `Image` then has no
site and no entry, so an agreement with the compiler's image cannot hold by `rfl`.

An object-side `Image` (`Image.ofCompiled tablesObjF0*`) reads its export rows back from the
object (`f0_obj_entries`); a table that gives `exports := none` has no entries, and then under
`BootsAtExports` no call can start and every "for each started call" field holds vacuously: do not
instantiate `obj` with such a table.
-/
import BeamcProofs.Top.Pipeline

namespace BeamcProofs.Top

open Aeneas Aeneas.Std

/-! `CompiledTables`, `Image.ofCompiled` and `Image.ofProgram` (the certified run's reading of the
validated `CompiledProgram`) are defined in `Top/Pipeline.lean`, next to `Image`, because
`Production.compileProgram` reads its output with them. -/

end BeamcProofs.Top
