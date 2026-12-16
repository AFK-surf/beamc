# rt-rows: runtime-entry facts for the hello boot (RC)

`rt-rows.tsv` has one row per runtime entry that the hello OTP boot reaches. Each row records the facts that admitting the entry depends on, with a `file:line` for every cell. All paths are relative to `crates/beamrt/src` at beamc `main` `e8cf4e88`. The facts hold for the native targets (Linux, macOS and OpenBSD on x86-64 and AArch64); rows where a Wasm target differs say so in `notes` (for example `erlang:!/2` to a port on the Wasm reactor).

- **This delivery (full):** every runtime entry the hello88 boot reaches: 126 BIFs and 18 `PrimOp`s, plus the 7 dispatch thunks (151 rows). Delivered in two steps: the first 38 rows at 15:35, the rest at the full delivery.
- **Row order:** call count, highest first.
- **Inputs:** SF's `hello88-builtins.tsv`, from one full OTP boot under gdb on `e8cf4e88`. It gives the call counts, the entry each was reached through (`bifDirect` → `beamrt_call_bif_direct`, `applyMfaPacked(builtin)` → `beamrt_apply_mfa_packed_thunk`, `PrimOp` → `beamrt_prim_thunk`) and the P1 class.
- **Generator:** `gen.py` builds the file from hand-checked per-row data.

## Columns

TSV, UTF-8, header first. A cell with several values uses `,`; an empty cell is `-`.

| column | values | meaning |
|---|---|---|
| `key` | `bif:<m>:<f>/<a>`, `prim:<PrimOp>`, `thunk:<NativeThunk>` | the entry. A `thunk:` row restates `entryOf` (#1613) with the runtime evidence; `per BIF` / `per PrimOp` in a cell means the rows of the entries it dispatches to decide that cell. |
| `entry` | `beamrt_call_bif_direct`, `beamrt_apply_mfa_packed_thunk` | the helpers the boot enters it through: static direct call, dynamic apply, or both |
| `calls` | integer | calls during the hello boot |
| `collects` | `0`/`1` | the **body** may run a collection on the caller's heap. The thunk's own collect point (`CallBifDirect` / `ApplyMfaPacked`) is already in `entryOf`; it is not repeated here. |
| `suspends` | `-` or a subset of `trap,wait,hibernate,yield` | the body may switch the process out. **A non-empty `suspends` implies more than the other cells say:** when the process is switched back in, the scheduler takes its signals first (`prepare_slice`, `scheduler.rs:2305-2319`, `fetch_signals`), so messages may arrive in its mailbox and an exit may end it. The `may_exit` and `footprint` cells record only what the entry itself does; read them together with `suspends`. |
| `ctx_writes` | `ProcessCtx` field names | `ctx` fields written **beyond OSBODY's common set**. The common set is `heap_top, heap_limit, reds_left, saved_pc, saved_sp, x_regs` (`osBodyWrites`). |
| `may_exit` | `0`/`1` | the body itself may make an exit pending, which leaves through `exit_helper` on return. Not counted: the instance-wide fail-stops every row shares (out of memory, panic: META-RT), and an exit that was already pending, which the thunk handles. |
| `raises` | `0`/`1` | the entry may return an exception (`NON_VALUE` with the `exc_*` fields set) |
| `fallback` | `0`/`1` | the builtin may return `EXC_FALLBACK`. Only `prim_inet:send/2,3` can (`net/prim_inet.rs:658,661,672,690`); none of these rows can. |
| `unrepr` | `-` or kinds | value kinds `FullRepr` cannot represent today that may occur in the arguments or the result: `ref`, `port`, `map`, `fun` (records and remote identities never occur in these 30). `passthrough` means the result or stored state may carry argument subterms of any kind, so the caller's values decide. `bignum` and `float` are representable and are listed only where noted. |
| `footprint` | `-` or a subset of `world,procLocal,mailbox` | the source-level parts the entry may **change** (K2's bit mask: world 1, procLocal 2, mailbox 4). `procLocal` is state that belongs to the calling process alone, reaches no shared table or signal, and its own later code can read: the process dictionary and process flags such as `trap_exit`. Relations between processes (links, monitors, registered names, the pid table) are `world` (R-RT-ROW-DATA footprint). Reads are mentioned in `notes`. |
| `int_system_limit` | `-` / `0` / `1` | does an integer result raise `system_limit` at the 65,535-limb cap? `-` means the row produces no computed integer. |
| `sf_class` | text | the class from `hello-bif-admission.tsv`. SF's per-row probe class goes here once it exists. |
| `src` | `field=file:line;…` | evidence for each cell. A shared path is given by the constants below. |
| `notes` | text | anything else the row depends on |

`kind` (OracleValue / SpecValue / …) is left to P1 and K2.

## Shared facts behind every row

- **Raising writes the exception fields.** A BIF's `Err(Exc)` of a user class reaches compiled code through one of two paths:
  - direct call: `bif_failure_with` → `fail` → `record_exception`, which writes `exc_class`, `exc_reason` and `exc_trace` (`exports.rs:58-83`, `1196-1220`);
  - apply: `run_bif_xregs` → the same function (`exports.rs:1491-1497`).

  This is the `RAISE_PATH` cited in every raising row. A `PrimOp` raises through `prim.rs:383-391` (`err` / `err_tag` → `fail`).
- **A trap or wait switches the process out.**
  - `set_trap` stores the trap state and returns `EXC_TRAP` (`bif.rs:894-900`).
  - `bif_failure_with` maps `EXC_TRAP` to `Y_YIELD`, `EXC_WAIT` to `Y_WAIT` and `EXC_HIBERNATE` to `Y_HIBERNATE`, then returns `BLOCK` (`exports.rs:1201-1206`, `1220`).

  This is `TRAP_PATH`.
- **`PrimOp` entries.** `beamrt_prim_thunk` → `prim_impl`. Only `BsCreateBin` and `GetException` collect at the call (`prim.rs:1672-1674`, `1700-1704`), and `NifStart` is answered before dispatch (`prim.rs:1690-1697`). The other `PrimOp` rows here neither collect nor suspend.
- **A BIF body never collects; it allocates.** When the young heap is full, `alloc_words` allocates in an overflow fragment and pulls `heap_limit` down to `heap_top`, so the next `beamrt_gc_alloc` from compiled code collects (`process.rs:1186-1197`). That is why `collects` is 0 in every row here, and why `heap_top` / `heap_limit` writes are always inside the common set.

## Method and how far the evidence goes

- **Reading the code.** Every row was read by hand from its registered implementation (`cg/extract.py` locates it). The `src` cells cite those lines.
- **Call graph as a cross-check.** I generated beamrt's LLVM IR call graph at `opt-level=0` on `e8cf4e88` (`cg/parse_ir.py`, 37,482 functions) and checked, for each row, which sink sets its **direct** calls reach (`cg/rows.py`, output for every hello88 BIF in `call-graph-reach.txt`):
  - `trap`: `set_trap`;
  - `wait`: `process_request::wait_for`, `b_suspend_process1`, `hibernate_wait`, `port::…::wait`;
  - `collect`: `gc::collect`;
  - plus exit, signal, link/monitor, spawn, the process table, atom interning and ETS;
  - `mailbox` (own mailbox): `fetch_signals`, `recv_remove`, `Process::enqueue_msg` and `try_deliver_self_direct`. The last two were added after Fable's check found `monitor/2`'s DOWN to self (`scheduler.rs:4281-4284`). The direct graph also reaches `try_deliver_self_direct` from many rows through port close, but that path is `write_reply` → `write_reply_to(None, …)` (`net/prim_inet.rs:470-472`, `484`), which never delivers to the caller. Only the inet send paths that pass the caller (`net/prim_inet.rs:267`, `486`, `2697`, `2721`) reach the caller's mailbox. That reading of the `write_reply` path (the `None` argument) is a hand judgment the call graph cannot make.

  The hand values agree with it. In particular:
  - Only `reverse/2`, `member/2`, `keyfind/3`, `++/2` and `maps:merge/2` reach `set_trap`, and only `process_info/2` reaches `wait_for`.
  - The only `gc::collect` is under `spawn_opt/4`, in `copy_args` (`scheduler.rs:3153-3158`), and it collects the **new** process's heap, not the caller's.
  - Only `process_info/2` reaches `handle_exit`.
- **Limit: indirect calls.** With indirect calls resolved conservatively, almost every row "reaches" every sink. The cause is the `take_trap` → `Box<dyn Any>` drop glue (bif-effects r3 notes). The `indirect-only` hits are therefore not evidence either way; the hand reading decides those cells.
- **Drop glue that is real.** Rows that look up a process may drop the last `Arc` of an exited process's cell. Its `Drop` answers the signals still queued to it with `noproc` (`process.rs:876-884` → `scheduler::answer_dead_signals`). That is a world change, and it is why `system_info/1` carries `world`. The other rows that reach this drop are `world` already.
- **The `wait` sink set misses the Wasm reactor's port waits** (`port.rs` `host_queue`, compiled only for `wasm32` without WASI: `port.rs:1028-1030`); the native IR has none. The rows of `port_close/1` and `port_command/3` say so.
- **`erlang:whereis/1`** is filled as after #1621 (merged, `bfc8482d`): a non-atom name raises `badarg`. Its line numbers are those of `main` `1c80084d`; every other row is against `e8cf4e88`.
- **Rows to split.** The values of `system_info/1`, `process_flag/2` and `process_info/2` depend on their first argument. Each row here is the union over all values of that argument. A per-key split, like the `process_flag/2` split of bif-effects r3, would tighten them.
