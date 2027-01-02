import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.F0Builtins
import BeamcProofs.Spec.ApplyFreeVal

/-!
# Values with no fun `RowSem.applyFun` has no step for (APPLY-VIA-CALLFUN-MACH)

`RowSem.applyFun` (R-RT-ApplyFun) has no successor for (a) an export fun naming
`erlang:apply/2,3` of the call's arity (`resolveMfa`; beamrt unwraps it before any lookup) and
(b) a remote closure, which the source sees as a `.legacy` fun (a fun only the ETF decoder builds;
a certified program's closures come from its own `MakeFun`). `FullVal.ApplyFree names v`: no
subterm of `v` is either (`names`, an atom table such as `Prog.atomName`).

APPLY-VIA-CALLFUN-MACH's derivation (`F0_HOP_PREMISES.jsonl`): (1) no literal is such a fun
(`Top/NarrowLiterals.lean` `pool_no_apply_of_narrow`); (2) the trusted clause here,
`WorldStoreApplyFree`: an admitted builtin called on such values returns or raises such values, and
so does every other oracle call, from a world whose invariant they keep;
(3) every source step keeps the invariant over the whole state; (4) the initial state has it;
(5) carried to `RowSem.applyFun`'s consumers (`tail_fun_top`'s `notApplyFun` / `notLegacy`).
-/

namespace BeamcProofs.Spec

/-- The builtins R-RT-BIF-APPLYFREE's per-builtin basis covers (its docstring and `TCB-ORACLE`
name each one's reason). The clause is stated over this list, not over `f0Builtins`:
`f0Builtins_sub_applyFreeBasis` fails to build when a builtin is admitted without a basis
here (Fable on #2022). -/
def applyFreeBasis : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2), ("erlang", "load_nif", 2), ("erlang", "nif_error", 1),
    ("erlang", "exit", 1), ("erlang", "monotonic_time", 1),
    ("ets", "whereis", 1), ("ets", "safe_fixtable", 2), ("erlang", "alias", 1),
    ("os", "system_time", 1),
    ("maps", "remove", 2), ("ets", "insert", 2), ("ets", "member", 2), ("persistent_term", "put", 2),
    ("ets", "lookup", 2), ("ets", "lookup_element", 3),
    ("persistent_term", "get", 1), ("persistent_term", "get", 2),
    ("erlang", "whereis", 1), ("erlang", "get", 1), ("erlang", "node", 0), ("erlang", "nodes", 0),
    ("erlang", "node", 1), ("erlang", "band", 2), ("erlang", "bor", 2), ("erlang", "bxor", 2),
    ("erlang", "error", 1), ("erlang", "error", 2), ("erlang", "error", 3), ("erlang", "throw", 1),
    ("erlang", "atom_to_list", 1), ("erlang", "=:=", 2), ("erlang", "=/=", 2),
    ("erlang", "++", 2), ("lists", "member", 2), ("lists", "reverse", 2), ("lists", "keyfind", 3),
    ("erlang", "length", 1), ("erlang", "integer_to_list", 1),
    ("erlang", "--", 2), ("erlang", "bsl", 2), ("erlang", "bsr", 2), ("erlang", "div", 2),
    ("maps", "merge", 2), ("lists", "keymember", 3), ("erlang", "binary_to_list", 1),
    ("erlang", "list_to_binary", 1), ("erlang", "hd", 1), ("erlang", "self", 0),
    ("erlang", "list_to_atom", 1), ("erlang", "is_atom", 1), ("erlang", "byte_size", 1), ("erlang", "-", 1),
    ("erlang", "-", 2), ("erlang", "float_to_list", 1), ("erts_internal", "binary_to_integer", 2),
    ("ets", "first", 1), ("ets", "next", 2), ("ets", "delete", 2), ("ets", "delete_object", 2), ("ets", "new", 2),
    ("erlang", "make_ref", 0),
    ("erlang", "rem", 2), ("erlang", "iolist_to_binary", 1), ("erlang", "integer_to_list", 2),
    ("maps", "keys", 1), ("maps", "from_list", 1), ("lists", "keysearch", 3),
    ("erlang", "element", 2), ("erlang", "map_get", 2), ("erlang", ">=", 2),
    ("maps", "find", 2), ("erlang", "is_map_key", 2), ("erlang", "map_size", 1),
    ("maps", "put", 3), ("erlang", "tuple_size", 1), ("erlang", "max", 2),
    ("erlang", "min", 2), ("maps", "take", 2),
    ("erlang", "+", 2), ("erlang", "*", 2), ("erlang", "not", 1),
    ("erlang", "split_binary", 2),
    ("ets", "take", 2),
    ("erlang", "abs", 1), ("erlang", "monotonic_time", 0), ("ets", "info", 2),
    ("erlang", "tl", 1), ("erlang", "bit_size", 1), ("erlang", "setelement", 3),
    ("maps", "is_key", 2), ("maps", "update", 3),
    ("erlang", "bnot", 1), ("erlang", "and", 2), ("erlang", "or", 2), ("erlang", "xor", 2),
    ("erlang", "float", 1), ("erlang", "trunc", 1), ("erlang", "round", 1),
    ("erlang", "ceil", 1), ("erlang", "floor", 1), ("erlang", "size", 1),
    ("erlang", "==", 2), ("erlang", "/=", 2), ("erlang", "<", 2),
    ("erlang", "=<", 2), ("erlang", ">", 2),
    ("erlang", "is_binary", 1), ("erlang", "is_bitstring", 1), ("erlang", "is_boolean", 1),
    ("erlang", "is_float", 1), ("erlang", "is_function", 1), ("erlang", "is_integer", 1),
    ("erlang", "is_list", 1), ("erlang", "is_map", 1), ("erlang", "is_number", 1),
    ("erlang", "is_pid", 1), ("erlang", "is_port", 1), ("erlang", "is_reference", 1),
    ("erlang", "is_tuple", 1),
    ("erlang", "is_function", 2), ("erlang", "is_record", 2), ("erlang", "is_record", 3),
    ("erlang", "is_integer", 3), ("erlang", "+", 1), ("erlang", "/", 2),
    ("erlang", "binary_part", 3), ("erlang", "insert_element", 3), ("erlang", "delete_element", 2),
    ("maps", "get", 2), ("binary", "first", 1), ("binary", "last", 1),
    ("binary", "at", 2), ("binary", "part", 2), ("binary", "part", 3),
    ("erts_internal", "cmp_term", 2),
    ("math", "sqrt", 1), ("math", "floor", 1), ("math", "ceil", 1),
    ("math", "log", 1), ("math", "log2", 1), ("math", "log10", 1),
    ("math", "exp", 1), ("math", "pow", 2),
    ("erlang", "binary_part", 2),
    ("erlang", "float_to_binary", 1), ("erlang", "float_to_binary", 2),
    ("erlang", "float_to_list", 2),
    ("erlang", "binary_to_float", 1), ("erlang", "list_to_float", 1),
    ("erts_internal", "time_unit", 0), ("erts_internal", "perf_counter_unit", 0),
    ("erlang", "integer_to_binary", 1), ("erlang", "integer_to_binary", 2),
    ("erlang", "atom_to_binary", 2),
    ("binary", "encode_unsigned", 1), ("binary", "encode_unsigned", 2),
    ("binary", "decode_unsigned", 1), ("binary", "decode_unsigned", 2),
    ("binary", "referenced_byte_size", 1), ("unicode", "bin_is_7bit", 1),
    ("erlang", "binary_to_atom", 2), ("erlang", "binary_to_existing_atom", 2),
    ("erlang", "list_to_existing_atom", 1),
    ("erlang", "system_time", 0), ("erlang", "system_time", 1),
    ("os", "system_time", 0), ("erlang", "timestamp", 0),
    ("erlang", "time_offset", 0), ("erlang", "time_offset", 1),
    ("os", "timestamp", 0), ("os", "perf_counter", 0),
    ("erlang", "iolist_size", 1), ("erlang", "iolist_to_iovec", 1),
    ("binary", "list_to_bin", 1), ("erlang", "binary_to_list", 3),
    ("erlang", "bitstring_to_list", 1), ("maps", "values", 1),
    ("erlang", "md5", 1), ("erlang", "crc32", 1), ("erlang", "crc32", 2),
    ("erlang", "adler32", 1), ("erlang", "adler32", 2),
    ("erlang", "tuple_to_list", 1),
    ("erlang", "unique_integer", 0), ("erlang", "get", 0),
    ("ets", "is_compiled_ms", 1),
    ("maps", "from_keys", 2), ("erlang", "make_tuple", 2), ("erlang", "make_tuple", 3),
    ("binary", "copy", 1), ("binary", "copy", 2),
    ("erlang", "phash2", 1), ("erlang", "phash2", 2), ("erlang", "phash", 2),
    ("erlang", "external_size", 1), ("erlang", "external_size", 2),
    ("ets", "info", 1), ("ets", "last", 1), ("ets", "prev", 2),
    ("ets", "first_lookup", 1), ("ets", "last_lookup", 1),
    ("ets", "next_lookup", 2), ("ets", "prev_lookup", 2),
    ("ets", "rename", 2), ("ets", "setopts", 2),
    ("atomics", "get", 2), ("atomics", "put", 3), ("atomics", "add", 3),
    ("atomics", "add_get", 3), ("atomics", "exchange", 3),
    ("erts_internal", "counters_get", 2), ("erts_internal", "counters_put", 3),
    ("ets", "insert_new", 2),
    ("ets", "update_counter", 3), ("ets", "update_element", 3),
    ("ets", "slot", 2), ("ets", "match_spec_compile", 1),
    ("erts_internal", "counters_add", 3),
    ("erts_internal", "map_next", 3), ("erlang", "unique_integer", 1),
    ("erlang", "append_element", 2), ("erlang", "decode_packet", 3),
    ("binary", "split", 2), ("binary", "split", 3),
    ("binary", "match", 2), ("binary", "match", 3),
    ("binary", "matches", 2), ("binary", "matches", 3),
    ("binary", "compile_pattern", 1), ("ets", "match_spec_run_r", 3),
    ("erlang", "term_to_binary", 1), ("erlang", "term_to_binary", 2),
    ("erlang", "term_to_iovec", 1), ("erlang", "term_to_iovec", 2),
    ("erlang", "system_info", 1), ("os", "getenv", 1),
    ("erlang", "module_loaded", 1), ("file", "native_name_encoding", 0),
    ("erlang", "registered", 0), ("erlang", "processes", 0),
    ("erlang", "ports", 0),
    ("erlang", "has_prepared_code_on_load", 1), ("erlang", "display_string", 2),
    ("erlang", "list_to_tuple", 1), ("unicode", "characters_to_list", 2),
    ("erlang", "function_exported", 3), ("unicode", "characters_to_binary", 2),
    ("erlang", "pid_to_list", 1), ("erlang", "port_to_list", 1),
    ("erlang", "is_builtin", 3), ("erlang", "md5_update", 2),
    ("erlang", "nodes", 1), ("erts_internal", "list_to_integer", 2),
    ("erlang", "loaded", 0), ("erlang", "md5_final", 1),
    ("erlang", "md5_init", 0), ("erlang", "nodes", 2),
    ("erlang", "pre_loaded", 0), ("erlang", "ref_to_list", 1),
    ("os", "getpid", 0), ("net_kernel", "dflag_unicode_io", 1),
    ("io", "printable_range", 0), ("error_logger", "warning_map", 0),
    ("string", "list_to_float", 1),
    ("re", "run", 3), ("re", "run", 2),
    ("erlang", "cancel_timer", 1), ("erlang", "read_timer", 1),
    ("erlang", "fun_info", 2), ("erlang", "fun_info_mfa", 1)]

/-- Every admitted builtin has an R-RT-BIF-APPLYFREE basis. -/
theorem f0Builtins_sub_applyFreeBasis : ∀ b ∈ f0Builtins, b ∈ applyFreeBasis :=
  fun _ hb => (show f0Builtins = applyFreeBasis from rfl) ▸ hb

/-- **R-RT-BIF-APPLYFREE** (`TCB-ORACLE`, APPLY-VIA-CALLFUN-MACH step 2), the clause: from an `ok`
world and on `ApplyFree` arguments every oracle call answers `ApplyFree` values and leaves an `ok`
world. It is trusted only with a start: `StartsApplyFree`.

What `ok` means: no term the runtime keeps outside the model's registers, stack frames and mailbox
(`State.ApplyFree` has those), and that a later request or fetch can hand to a process, holds an
export fun naming `erlang:apply/2,3` or a `.legacy` fun. **This process's own dictionary is part of
it**: the source `Process` has none, the world does (`Spec/WorldParts.lean`). Other examples, which do
not bound the clause: every other process's dictionary, the terms in persistent_term and ETS, an ETS
table's heir data, messages queued or in flight, a timer's message that is not due, a monitor's tag
and a spawn request's, the reason of an exit not yet fetched or not yet sent.

The world a call leaves may have other processes' writes to the shared stores (ETS, persistent_term)
folded in, so the clause also says that every other writer keeps `ok`. The signals they send are not
brought by a call: a world has them from the start, each in the fetch that will deliver it, and a call
does not move one to another fetch (`Spec/FetchApart.lean`, `Runtime.pendingExit`); `ok` speaks of
them as of every message in flight. That half is a **closed-world multi-process premise**: Lean has no induction
over all processes together. Its basis is who can build such a fun at all:
* compiled code: no literal is one (`pool_no_apply_of_narrow`), its own closures are `.local`, and a
  step hands over only what the process holds (`Sim.ApplyFree.step_ok`);
* beamrt, outside tests: an export fun comes only from `heap::make_export`, called by
  `erlang:make_fun/3` (not admitted) and by the decoder of external terms; a `.legacy` fun only from
  `program::resolve_fun_entry`, called by that decoder. Services, ports and timers call neither (but for an inet port's reply, below): they
  build other terms and pass on what a process gave them;
* so what is left is who reaches the decoder (`dist/etf.rs`). `erlang:get_module_info/1,2` does, on
  terms the certified build has checked (below). `binary_to_term/1,2` and `dist_ext_to_term/2` are
  not admitted. A command to an inet port decodes the sender's tag and echoes it (`net/prim_inet.rs`,
  what `prim_inet:send` uses; `Port ! {Pid, {command, Data}}` gets there too), and an inet port comes
  only from `open_port/2`, `erlang`'s or `erts_internal`'s, not admitted. `enif_binary_to_term` is for a NIF's
  code: a certified image binds only the libraries beamrt carries (N-CLOSED) and ends the instance at
  a NIF that is not admitted. Another node's messages are decoded, but a certified image has no
  connection to one: it needs a local node name (`set_local_node`: only `setnode/2`, and
  `dist::Node::start*`, which nothing in beamrt or the driver calls) and a channel
  (`create_dist_channel/3`, `dist_ctrl_put_data/2`), and none of these builtins is admitted.

**Admitting any builtin or NIF named here changes this basis first.**

A builtin of `applyFreeBasis` (which contains every admitted one, `F0Builtin`) returns or raises
`ApplyFree` values. Per builtin (beamrt `bif.rs`): `erlang:get_module_info/1,2` returns atoms,
lists, tuples, binaries and the decoded `Attr` / `CInf` terms, whose ETF the certified build
accepts only of allowlisted tags, none of them `NEW_FUN_EXT` / `EXPORT_EXT` / `FUN_EXT`
(`reflection_etf`, #1732; the decoder's faithfulness is RT-MODULE-INFO-ETF); `erlang:display/1`
returns `true`; `erlang:halt/2` does not return (`badarg` on bad arguments); `erlang:load_nif/2`
returns `ok` or `{error, {Reason, Text}}` with atoms and a string; `erlang:nif_error/1` raises
`error` with its argument as the reason and a stack-trace frame holding the argument, building no
fun; `erlang:exit/1` raises `exit` with its argument as the reason (`b_exit1`, by reference, no
frame); `erlang:monotonic_time/1` returns an integer or raises `badarg`; `ets:whereis/1`
returns the table id (a local reference) or `undefined`, `ets:safe_fixtable/2` returns `true`, each or
raises `badarg`; `erlang:alias/1` returns a fresh local reference or raises
`badarg`; `os:system_time/1` returns an
integer or raises `badarg`; `maps:remove/2` returns its map argument without one entry, or raises
`{badmap, M}` of its argument; `ets:insert/2` returns `true`, `ets:member/2` a boolean, each or raises
`badarg`; `persistent_term:put/2` returns `ok`. The two writes store copies of their arguments, which
keeps `ok`. `ets:lookup/2` returns copies of
stored objects and `ets:lookup_element/3` of their elements, or raise `badarg`;
`persistent_term:get/1` returns the stored term itself or raises `badarg`, `get/2` the stored term or
its second argument: what is stored is `ApplyFree` because the world is `ok`, not because the arguments
are. `erlang:get/1` returns, for the same reason, a term of this process's own dictionary, or `undefined`;
`erlang:whereis/1` returns a local pid or port or `undefined`, `erlang:node/0,1` an atom, `erlang:nodes/0` a list
of atoms, `erlang:'band'/2`, `'bor'/2` and `'bxor'/2` an integer, each but `get/1`, `node/0` and `nodes/0` or
raises an atom (`badarg`, `badarith`, `system_limit`). `erlang:error/1,2,3` and `erlang:throw/1` raise their first argument, by reference;
`error/2,3` also build the stack trace: the frames of the calls (atoms, integers and file names), with
their second argument in the top one and, for `error/3`, `{error_info, Map}` with a map out of the third.
`erlang:atom_to_list/1` returns a list of integers or raises `badarg`; `erlang:'=:='/2` and
`erlang:'=/='/2` return a boolean. `erlang:'++'/2` and `lists:reverse/2` return a list of the elements of their
first argument in front of the second, `lists:keyfind/3` an element of its list or `false`; `lists:member/2` returns a
boolean, `erlang:length/1` an integer, `erlang:integer_to_list/1` a list of integers; or they raise `badarg`.
`erlang:'--'/2` returns a list of elements of its first argument, `maps:merge/2` a map of the keys and values of its
arguments, `erlang:'bsl'/2`, `'bsr'/2` and `'div'/2` an integer, `lists:keymember/3` a boolean, `erlang:binary_to_list/1` a list of integers,
`erlang:list_to_binary/1` a binary; or they raise an atom or `{badmap, Argument}`.
`erlang:element/2` returns a tuple element, `tuple_size/1` and `map_size/1` an integer, `map_get/2` a map value, `is_map_key/2` and `>=/2` a boolean,
`maps:find/2` `{ok, Value}` or `error`, `maps:put/3` a map of its arguments, `maps:take/2` `{Value, Map}` or `error`, `max/2` and `min/2` one of their
arguments; or they raise an atom, `{badmap, Argument}`, or `{badkey, Argument}`.
`erlang:'+'/2` and `'*'/2` return an integer or number, `not/1` a boolean,
`split_binary/2` a pair of sub-binaries; `ets:take/2` returns a list of stored terms; or they raise an atom.
`erlang:hd/1` returns the head of its argument, a part of it and so
`ApplyFree` because the argument is, or raises `badarg`; `erlang:self/0` returns a local pid.
`erlang:list_to_atom/1` returns an atom, `is_atom/1` a boolean, `byte_size/1` an integer, `erlang:'-'/1` and `'-'/2` a number,
`float_to_list/1` a list of integers, `erts_internal:binary_to_integer/2` an integer or an atom; `ets:first/1` and `ets:next/2` a copy of a
stored key, `ApplyFree` as what is stored is, or an atom; `ets:delete/2` and `ets:delete_object/2` return `true`, `ets:new/2` an atom or a
local reference, `erlang:make_ref/0` a local reference; or they raise an atom. A deletion and a new table store no term.
`erlang:'rem'/2` returns an integer, `iolist_to_binary/1` a binary, `integer_to_list/2` a list of integers, `maps:keys/1` a list of its
argument's keys, `maps:from_list/1` a map of the keys and values of its argument, `lists:keysearch/3` an element of its list in a
tuple or `false`; or they raise an atom or
`{badmap, Argument}`.
A raise's reason is an atom or a tuple of atoms and the arguments. Tested: machev-probe C9
on every admitted builtin's returned value and raised exception reason (no export fun naming
`erlang:apply/2,3`, no code-0 fun); the stack-trace half rests on reading the code
(`nif_error/1`'s frame holds only its argument, `error/2,3`'s only parts of theirs, the other builtins add no frame with a fun).
Admitting a builtin whose result may hold such a fun (`erlang:make_fun/3`, `binary_to_term/1,2`,
a port family decoding external terms) needs this clause stated for it first. -/
structure WorldStoreApplyFree (names : Nat → String) (runtime : Runtime World)
    (ok : World → Prop) : Prop where
  builtin : ∀ world callerMod modAtom funAtom (args : List FullVal), ok world →
    (names modAtom, names funAtom, args.length) ∈ applyFreeBasis →
    (∀ a ∈ args, a.ApplyFree names) →
    (runtime.bifStep world callerMod modAtom funAtom args).1.ApplyFree names ∧
      ok (runtime.bifStep world callerMod modAtom funAtom args).2.1
  send : ∀ world pid d m, ok world → d.ApplyFree names → m.ApplyFree names →
    (∀ e, (runtime.send world pid d m).1 = .raised e → e.ApplyFree names) ∧
      ok (runtime.send world pid d m).2
  look : ∀ world pid msgs next, ok world → runtime.look world pid = some (msgs, next) →
    (∀ m ∈ msgs, m.2.ApplyFree names) ∧ ok next
  fetch : ∀ world pid, ok world →
    (∀ m ∈ (runtime.fetch world pid).1.messages, m.2.ApplyFree names) ∧
    (∀ e, (runtime.fetch world pid).1.exit = some e → e.ApplyFree names) ∧
      ok (runtime.fetch world pid).2
  pending : ∀ world e, ok world → runtime.pendingExit world = some e → e.ApplyFree names

/-- **The premise a run takes** (R-RT-BIF-APPLYFREE): some invariant holds of the world it starts in
and is kept by every call. One proposition, so that no statement can carry the clause without the
start (`ok := False` meets the clause alone). It reads: from `world`, no sequence of requests on
`ApplyFree` arguments gets a value that is not `ApplyFree`.

It is asked of **every** `entered` state, a spawned process's and the user-I/O server's as much as the
root's, whose stores other processes have written by then. Its basis has two steps. At system start
beamrt itself has stored no such term: only `ets:new/2`, `persistent_term:put/2` and `put_new/2` create
a table or write a persistent term, a program calls them, and a certified image has no `on_load` hook
that could run first (read from the code, and both stores probed empty at the first entry; `TCB-ORACLE`). Every writer since then keeps it so (above).
The arguments and the mailbox of a spawned or user-I/O start (`Top.ApplyFreeInit.boot_applyFree`) come
from other processes too: the same trusted row and the same basis cover them. -/
def StartsApplyFree (names : Nat → String) (runtime : Runtime World) (world : World) : Prop :=
  ∃ ok, WorldStoreApplyFree names runtime ok ∧ ok world

/-- An `ApplyFree` export fun of the call's arity names no `erlang:apply/2,3`, and no `ApplyFree`
value is a `.legacy` fun: the two premises `tail_fun_top` asks of the applied fun
(`notApplyFun`, `notLegacy`). -/
theorem FullVal.ApplyFree.not_apply {names : Nat → String} {v : FullVal}
    (h : v.ApplyFree names) {modAtom funAtom arity : Nat} {env : List FullVal}
    (hv : v = .fn (.exported modAtom funAtom arity) env) :
    ¬ IsApplyName names modAtom funAtom arity := by
  subst hv
  cases h with
  | exportedFn notApply _ => exact notApply

theorem FullVal.ApplyFree.not_legacy {names : Nat → String} {v : FullVal}
    (h : v.ApplyFree names) (e : Nat) (env : List FullVal) : v ≠ .fn (.legacy e) env := by
  rintro rfl
  cases h


/-! ## The pure-BIF table keeps `ApplyFree`

`Runtime.bifStep` evaluates a pure MFA as `inlineBifOutcome`, `arithBifOutcome` or `typedBifOutcome`, without the oracle and
without an `evBif` event: its result is a subterm of an argument (`element`, `hd`, `tl`), an integer, a
float or an exception of an atom. -/

section PureBif

open BeamcCore.Opt

variable {names : Nat → String}

theorem bifError_applyFree (a : Nat) : (bifError a).ApplyFree names := ⟨.atom a, .nil⟩

theorem intOutcome_applyFree (n : Int) : (intOutcome n).ApplyFree names := by
  unfold intOutcome; split
  · exact .int n
  · exact bifError_applyFree _

theorem sizeOutcome_applyFree (n : Nat) : (sizeOutcome n).ApplyFree names := by
  unfold sizeOutcome; split
  · exact intOutcome_applyFree _
  · exact bifError_applyFree _

theorem shiftOutcome_applyFree (x k : Int) : (shiftOutcome x k).ApplyFree names := by
  unfold shiftOutcome
  repeat' split
  all_goals first | exact .int _ | exact bifError_applyFree _ | exact intOutcome_applyFree _

theorem intBinOutcome_applyFree {f : Int → Int → BifOutcome}
    (hf : ∀ x y, (f x y).ApplyFree names) (args : List FullVal) :
    (intBinOutcome f args).ApplyFree names := by
  unfold intBinOutcome; split
  · exact hf _ _
  · exact bifError_applyFree _

theorem inlineBifOutcome_applyFree (intrinsic : ssa.InlineBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.ApplyFree names) : (inlineBifOutcome intrinsic args).ApplyFree names := by
  cases intrinsic <;> simp only [inlineBifOutcome]
  all_goals first
    | exact intBinOutcome_applyFree (fun x y => by
        first
          | exact intOutcome_applyFree _
          | exact shiftOutcome_applyFree _ _
          | (split <;> first | exact bifError_applyFree _ | exact intOutcome_applyFree _)) args
    | skip
  all_goals
    first
      | (unfold elementOutcome; repeat' split
         all_goals first
           | exact bifError_applyFree _
           | (rename_i heq
              have ht := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
              simp only [af_tuple_iff] at ht
              exact ht _ (List.mem_of_getElem? heq)))
      | (unfold tupleSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold hdOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [af_cons_iff] at hc
           exact hc.1
         · exact bifError_applyFree _)
      | (unfold tlOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [af_cons_iff] at hc
           exact hc.2
         · exact bifError_applyFree _)
      | (unfold byteSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold bitSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold sqrtOutcome; repeat' split
         all_goals first
           | exact bifError_applyFree _
           | (unfold sqrtOfDouble; split
              · exact .floatBits _
              · exact bifError_applyFree _))
      | (unfold truncOutcome; repeat' split
         all_goals first | exact bifError_applyFree _ | exact intOutcome_applyFree _)
      | (unfold bnotOutcome; split
         · exact intOutcome_applyFree _
         · exact bifError_applyFree _)

theorem arithBifOutcome_applyFree (op : I64Op) (args : List FullVal) :
    (arithBifOutcome op args).ApplyFree names := by
  unfold arithBifOutcome
  split
  · rename_i a b
    cases h : mixedArithmetic op.floatOp op.eval a b with
    | none => exact bifError_applyFree _
    | some v =>
      unfold mixedArithmetic at h
      split at h
      · cases h
        simp only [arithClass]
        split
        · rename_i heq
          split at heq <;> cases heq
          exact .int _
        · rename_i heq
          split at heq <;> cases heq
          exact bifError_applyFree _
      · obtain ⟨⟨bits, rfl⟩, -⟩ := mixedFloat_some h
        exact .floatBits _
  · exact bifError_applyFree _

theorem typedBifOutcome_applyFree (typed : TypedBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.ApplyFree names) : (typedBifOutcome typed args).ApplyFree names := by
  have badmap : ∀ v ∈ args, (badmapError v).ApplyFree names := fun v hv =>
    ⟨.tuple (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro _ (rfl | rfl); exacts [.atom _, h _ hv]), .nil⟩
  have rounding : ∀ r, (roundingOutcome r args).ApplyFree names := by
    intro r
    unfold roundingOutcome
    split
    · exact .int _
    · split
      · exact .int _
      · exact bifError_applyFree _
    · exact bifError_applyFree _
  cases typed <;> simp only [typedBifOutcome]
  · unfold mapSizeOutcome
    split
    · exact .int _
    · exact badmap _ (by simp)
    · exact bifError_applyFree _
  · unfold isMapKeyOutcome
    split
    · exact .atom _
    · exact badmap _ (by simp)
    · exact bifError_applyFree _
  all_goals exact rounding _

theorem pureOutcome_applyFree {table : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {outcome : BifOutcome} (h : ∀ a ∈ args, a.ApplyFree names)
    (pure : pureOutcome table modAtom funAtom args = some outcome) : outcome.ApplyFree names := by
  unfold pureOutcome at pure
  split at pure
  · cases pure; exact inlineBifOutcome_applyFree _ h
  · split at pure
    · cases pure; exact arithBifOutcome_applyFree _ args
    · obtain ⟨typed, -, rfl⟩ := Option.map_eq_some_iff.mp pure
      exact typedBifOutcome_applyFree typed h

end PureBif

end BeamcProofs.Spec
