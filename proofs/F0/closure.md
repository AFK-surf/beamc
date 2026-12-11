<!-- The closure table of F0 on one program (proofs/F0.md, "Closing F0 on one program"). One table row per line, edited in place
(ordinary merges, no `union`); proofs/scripts/top_obligations.py fails if a row number repeats. -->

| # | Field / premise | proved | wit. | path | For this program | Owner, time | depends |
|---|---|---|---|---|---|---|---|
| G0 | `F0-RUN-TRACE` (`Top/F0/RunTrace.lean`: `RunTrace`, consumed by `RunTrace.sound`): the run's concrete stages `st`, `img`, `obj` as one named premise | `RunTrace.sound` | ASSUMED: checked outside the kernel by a CI step that evaluates the extracted functions stage by stage on the input and compares the result with the exported data (`Top/F0/RunData.lean`) | yes | the data file, the Rust export script and the CI step; a headline > 0 holds under `F0-RUN-TRACE`, and G0a (in-kernel run or stepwise equations) stays open | P3 (data, script, CI), B2 (image) | — |
| P0 | certified bypass (#1099) | yes | n/a | yes | merge | P3, waiting on #1045 | #1045 |
| 1 | ORCH `orchestration` | yes (`compile_program_with_spec`) | no (Rust run only) | yes | nothing beyond G0 | P3 | G0 |
| 2 | DRIVER | no | no | no (driver) | `verify_object_tables` on the program's sections, or the certified driver calling `compile_program_certified` directly (done in main) plus the section comparison | B2 | 17, 19 |
| 3 | DECODE-LIT `literalsDecode` | yes (`literals_decode`) | n/a | yes | — | E1 | — |
| 3' | DECODE-LIT-TOTAL | no | no | yes | the program's literal table evaluated to values (`cbv` witness) | E1, with #1111 | — |
| 4 | DECODE-PROJ `sourceProjects` | no | no | yes | `projectModules` on the decoded program by evaluation (same witness file as `f0_inFragment`) | E1, 12-11 18:00 | #1111 |
| 5 | BOOT-EXPORT / BOOT-ENTRY | no | no | yes | the program's export table against `Image.entries` of its image; needs the encoder's export table (IMAGE-DATA) | E1 (fields); encoder export table B2, ahead of its cost table | 17, 19 |
| 6 | EXT-OUTSIDE | yes (#1085) | n/a | n/a | — | P1 | — |
| 7 | LIFT-LINK `liftLinks` | no | no | yes | `LiftSsaExt.program = some` on the program's lift | Front C, 12-11 08:00 | G0 |
| 8 | LIFT-HOP `liftHop` (spine) | partly (`LiftF0Rows`, lifter side) | no (`F0Function` not instantiated) | yes | `F0Function` on the program's functions (K2 promised), then the F0 lift hop | Front C 08:00; K2 (witness) | 21b |
| 8' | LIFT-PROJECT | no | no | yes | follows from 7 on the fragment | Front C | 7 |
| 9 | OPT-IN-LINK `inputLinks` | lifter side yes | no | yes | with #1099 the optimizer does not run, so this is `programExt (lift) = some` on the program (C3 promised `programExt … isSome`) | C3 | P0, 7 |
| 10 | OPT-RTLINK | yes (#1086, pending) | yes (`echo_agrees`) | n/a | — | P1 | — |
| 11 | OPT-ENTRY `entries` | no | no | yes | after 5 | E1 | 5 |
| 12 | optimizer stages | identity under #1099 | n/a | yes | with #1099: `OptimizeStep` = `wf` ok ∧ `q = p` (P3: `hopt`) | P3 | P0 |
| 13 | P-LOWSEM-LINK `lowLinks` | no | no | yes | `CoreToFullSsa.programExt` on the lowered program | C2 / C3 | 14 |
| 14 | P-LOWSEM `lowHop` (spine) | L2, L3, L5 | no | L2, L3 yes; L1, L4, L5 off the certified path after C2's PR | L6 on `programExt`; `CheckedLowering` witness by `rfl` on a real function | C2, 12-11 12:00 | P0 |
| 15 | P-FNS `fnsPipeline` | no | no | yes | the selector's stack-map data for the program | V2, C2 | 14 |
| 16 | `selectionRoots` (spine) | no | no | yes | **(c) as stated: not satisfiable.** It quantifies every reachable state, and depth 0 of `callPoint` is the active frame, so an active frame stopped at any instruction (`ConstSmall`, `RedsCheck`) needs a selected safepoint row there. Restatement pending: only at GC points (P1's finding). After that, vacuous on the fragment's frames below the top (`NoKeepCalls`) | P1, after #1028 / #1086 | 21 |
| 17 | P-B2 `encodedRows` | no | no | yes | the image's stack-map table equals the selected rows (encoder not extracted) | B2, ahead of its cost table | 19 |
| 18 | `frameReturns`, `collectorReads` | no | no | yes | vacuous on the fragment (no non-tail call); lemma missing | P1, after #1028 / #1086 | — |
| 19 | ENCODE `encodedOps` (spine) | per-op lemmas, 40 + 8 rows | **no: 0 / 67** | yes (67 / 67) | witness the `Encoded*` premises on the ops of the program's own compiled code (`decide`). **Fastest route to headline > 0** | Front B (lead), P4 (assist), B3 (`divDefined`) | — |
| 19' | MachEv byte facts (G1) | 18 rows + GrowStack | frame premises only (`*FrameOk_production`) | yes | `hapart`, `hslot`, `A64GrowStub` | Front B | — |
| 20 | REDS-SITE `redsSites` | no | no | yes | a non-empty annotation `obj.redsSites` of f0's reduction-check sites, each decoding as the check sequence (the empty annotation does not count) | Front B, B2 | 19 |
| 21 | `simulates` (spine) | template lemmas | yes (`f0_hop_module_info0_safe`, F0 hop PR, with #1070) | no today; yes after V2's `check_program_strict` wiring | merge the F0 hop PR; `linear_check` strict wiring plus "accepted ⇒ `Cert.WellFormed`"; `TailBifDirect` template | V2, 12-11 18:00 | #1070, 14 |
| 21a | `simulates`: typed registers | optimizer side (`wfTyped_of_check_*`) | no | yes | `WfTyped` of the `lower_rt` output (second check after lowering) | K2, C2 | 14 |
| 21b | `simulates`: fragment bridge | no | no | yes | `InFragment` → `F0Row` on the program | Front C, C2 | 8, 21a |
| 22 | `progress` | no | no | — | as 21 | V2 | 21 |
| 23 | compose premises | GC bridge | no | — | image and GC witness bindings | V2, B2, Front B | 17, 19 |
| 24 | premise `fragment` (`InFragmentAll`) | — | **in #1111** (`f0_inFragment`) | — | merge #1111; `CompileSpec.beam_unique` for the wiring | E1, after #1111's review P0 | — |
| 24' | premise `loadsAtoms` (`model.link.names = obj.atoms`, replaces `LinkAgrees`) | — | no: definitionally satisfiable (take `link.names := obj.atoms`), the trust is `META-LOAD` (`register_program`, `program.rs:408` / `:413`); an instance once `objF0.atoms` is read from the real object | n/a (loader) | the encoder half is the [O] row `ATOMS-ENCODED` (`imgF0.atoms = stF0.core.atom_table.val`), B2 with 17 / 5; on the F0 run `f0_linkTable` (`rfl`) and `f0_interned` (`Top/F0/InternedAtomsWitness.lean`) | LV (premise, done); B2 (`ATOMS-ENCODED`) | 17 |
| 24''' | joint satisfiability of the premises on the F0 object | — | no | — | `loadsAtoms`, `interned`, `fragment`, `coherent` and `booting` hold together for one model on `objF0` (each alone can hold vacuously); given by V5's assembled instance theorem | V5 (assembly); LV (`f0_interned`, `f0_linkTable`) | 24, 24', 24'', 26, 27 |
| 25 | premise `SafeFrom` | — | no | — | no source run of `f/0` / `module_info/0` gets stuck: one evaluation of the reference semantics | P4 | 4 |
| 26 | premise `coherent` | — | no | — | `silentAbi_coherent` covers the fragment's model; needs a `NativeModel` instance | V5, with 27 | 27 |
| 27 | premise `booting` | — | no | — | an `ExportBoot` for `FullRepr` (V2's representation) | V5 + V2 | 21 |
| 28 | `observe` / `stripFinal` / `StackExit` terminal states | — | — | — | the exit stack trace erased from traces and finals | V5, 12-11 10:00 | #1046, #1055 |
