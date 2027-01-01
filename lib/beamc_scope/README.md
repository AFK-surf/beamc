# beamc_scope

Runs a part of a program that may use too much memory, never end or reach for what is not its own, in
an execution scope: it has a memory limit, reaches nothing that you do not hand it, and can be ended at
any moment. It needs [beamc](../../README.md); OTP has no counterpart.

**Do not rely on a scope yet to contain hostile code.** That is what scopes are made for, but they are
new, and every audit so far has found ways out of their limits. Run code of
people you do not trust in an operating system process of its own.

## Islands

A program has a Mainland and any number of Islands. Which modules are of which Island is said when the
program is built. Everything else is the Mainland:

```sh
beamc --emit exe --entry app:main --island plugins=plugin,plugin_* --island reports=report *.beam
```

- An Island runs only in scopes, each of one Island. A program may run any number of scopes at once,
  several of the same Island too.
- An Island may call the Mainland's modules: `lists`, `gen_server`, your own. What runs then has the
  rights of the scope, not those of the Mainland.
- Nothing may call into an Island from outside. A direct call is a compile error; a name the program
  computes (`Module:function(X)`, `apply`, `spawn`) raises `undef`.
- The one exception is the entry of a scope, written where the scope is started: `fun plugin:render/1`,
  `&Plugin.render/1`, `plugin.render`.

The sources are in `lib/beamc_scope` of this repository and of a release of beamc. The modules of an
Elixir program are named in full: `--island plugins=Elixir.Plugin,Elixir.Plugin.*`. A Gleam module
`app/plugin` is `app@plugin`.

## Gleam

```toml
[dependencies]
beamc_scope = { path = "path/to/beamc/lib/beamc_scope" }
```

```gleam
import beamc/scope

let limits = scope.Limits(memory: 64_000_000, millis: 500)
case scope.run(limits, plugin.render, request, page_decoder()) {
  Ok(page) -> page
  Error(scope.MemoryExceeded) | Error(scope.TimedOut) -> too_expensive()
  Error(failure) -> broken(failure)
}
```

The compiler checks the type of what goes in. What comes out is decoded, for an Island returns whatever
it likes. A scope that goes on is started with `start`. The two sides then send each other messages:

```gleam
let inbox = process.new_subject()
let assert Ok(s) = scope.start(64_000_000, plugin.serve, plugin.Init(reply_to: inbox))
let assert Ok(worker) = process.receive(inbox, 1000)
process.send(worker, plugin.Event("..."))
scope.info(s)  // Ok(Info(memory, peak, processes))
scope.stop(s)
```

## Erlang and Elixir

```erlang
case beamc_scope:run(#{memory => 64_000_000, timeout => 500}, fun plugin:render/1, Request) of
    {ok, Page} -> check(Page);
    {error, memory_exceeded} -> ...;
    {error, timed_out} -> ...;
    {error, {crashed, Reason}} -> ...
end,
{ok, Scope} = beamc_scope:start(#{memory => 64_000_000}, fun plugin:serve/1, self()),
#{memory := _, peak := _, processes := _} = beamc_scope:info(Scope),
_Unreceived = beamc_scope:stop(Scope).
```

```elixir
:beamc_scope.run(%{memory: 64_000_000, timeout: 500}, &Plugin.render/1, request)
```

## What a scope is held to

- **Memory.** Heaps, stacks, binaries, tables, atoms, messages, timers: all of it counts. A scope that
  passes its limit ends; the program goes on. A message a scope has sent counts for the scope until it
  is received, and so do two places in the queue it waits in, so that no scope can fill the memory of
  another by sending. A scope also pays for the pages that its stacks, heaps and binaries keep in
  use, not only for what is live in them; a small one needs a few hundred kilobytes for that. The limit is on what the runtime counts, which is not quite what the
  system sees: gaps that small allocations leave behind and the runtime's own caches are not in it, and
  a scope may be over its limit for a moment before it ends. Leave the instance some room.
- **Processor.** A scope never runs on two cores at once and gets the turns of one process, however many
  processes it has.
- **Names.** Registered names, ETS tables, `persistent_term`, the atoms made at run time and
  `processes()` are the scope's own.
- **The outside.** No files, network, ports, environment, NIFs, `halt`, nor other nodes. Printing fails,
  too, unless the option `output` (`run_printing`, `start_printing`) says who gets the text. What is
  logged is dropped.
- **Pids.** A scope cannot make up a pid or a reference; it knows those of its own processes and those it
  was handed. To a process of another scope it can send messages and it can monitor it. `link`, `exit`,
  `process_info` and the like raise `badarg`.
- **The end.** `stop` ends a scope wherever its code is, in a built-in function too. When `stop` returns
  no process of the scope runs and its memory is free, but for messages it sent that nobody has received
  yet; `stop` returns how many bytes those are at that time. A scope also ends when its entry returns, and
  when the process that started it ends.

What goes in or out of a scope is copied. It must not hold funs (named ones neither) or ports. What comes
out must not hold an atom that the program does not have.

## What to look out for

- **A pid is a permission.** Whoever has one can send any message. A `gen_server` obeys system messages,
  an I/O server calls functions it is told to call. Hand a scope the pid of a process that expects
  hostile messages and decodes them, not that of a server of yours or of `user`.
- **What you send is yours until it is received.** A scope that asks and never reads the answers makes
  them pile up in the Mainland's memory until it ends. Answer it only so often, or give it a time limit.
  Atoms are the exception: one that is new to the scope counts for the scope at once. Do not make atoms of
  text from others and send them on.
- **Treat bytes from an Island as untrusted input.** Validate the decoded data, and never call a fun
  decoded from those bytes, even with `binary_to_term(Bin, [safe])`: the call can crash the instance.
- **Keep secrets out of the code.** An Island may call every exported function of the Mainland, so it can
  read what those return.
- **Keep secrets out of atoms.** A message with an atom that the program does not have is refused, so an
  Island that has the pid of one of your processes can find out which atoms there are.
- **An application's settings** (`application:get_env`) and its running processes are not in the scope.
  Hand the entry what it needs.
- **It is not a second operating system process.** A scope does not protect from a flaw in the runtime
  itself, nor from what a program can learn from timing.
