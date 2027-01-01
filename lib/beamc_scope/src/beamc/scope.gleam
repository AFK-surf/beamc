//// Runs the modules of an Island, each time in an execution scope of its own.
////
//// Which modules are of which Island is said when the program is built
//// (`beamc --island plugins=plugin,plugin@*`). The processes of a scope hold no more memory than
//// its limit, take no more of a processor than one process does, and reach no files, no network
//// and no process whose pid or subject they were not given. When the scope ends, all of it is
//// gone but for messages it sent that are still to be received. That is meant to hold whatever the
//// code of an Island does, but every audit so far has found ways around it: see README.md before
//// you run code that you do not trust.
////
//// The entry is written where the scope is started, as the function's name: `plugin.render`.
//// Anywhere else, in an anonymous function too, the compiler refuses a function of an Island.
////
//// The types of what goes in are checked. What comes out is whatever the Island likes, so it is
//// decoded, and so should be the messages it sends: receive them on a `Subject(Dynamic)`. What
//// goes in or out must not hold functions.

import gleam/dynamic.{type Dynamic}
import gleam/dynamic/decode.{type DecodeError, type Decoder}
import gleam/erlang/process.{type Pid}
import gleam/result

/// A scope that was started. It ends when its entry returns or crashes, when it is stopped, when
/// it is out of memory, or when the process that started it ends.
pub type Scope

/// The bytes a scope may hold, all told, and the milliseconds `run` waits.
pub type Limits {
  Limits(memory: Int, millis: Int)
}

pub type Failure {
  MemoryExceeded
  TimedOut
  /// The scope was stopped by `stop`, or by the end of the process that started it.
  Stopped
  /// There is no room for another scope.
  SystemLimit
  Crashed(reason: Dynamic)
  /// The entry returned something the decoder does not accept.
  BadOutput(errors: List(DecodeError))
}

/// What a scope holds now, the most it has held, and how many processes it has.
pub type Info {
  Info(memory: Int, peak: Int, processes: Int)
}

/// Calls `entry` with `input` in a new scope and waits until the scope has ended.
pub fn run(
  limits: Limits,
  entry: fn(input) -> output,
  input: input,
  decoder: Decoder(a),
) -> Result(a, Failure) {
  do_run(options(limits.memory, limits.millis), entry, input)
  |> result.try(decoded(_, decoder))
}

/// `run`, with `print` called outside the scope for everything the scope prints. Printing fails in
/// a scope without one.
pub fn run_printing(
  limits: Limits,
  entry: fn(input) -> output,
  input: input,
  decoder: Decoder(a),
  print: fn(String) -> b,
) -> Result(a, Failure) {
  options(limits.memory, limits.millis)
  |> printing(print)
  |> do_run(entry, input)
  |> result.try(decoded(_, decoder))
}

/// Calls `entry` with `input` in a new scope that may hold `memory` bytes, and does not wait. The
/// two sides send each other messages through the subjects in `input` and in what comes back.
pub fn start(
  memory: Int,
  entry: fn(input) -> output,
  input: input,
) -> Result(Scope, Failure) {
  do_start(memory_options(memory), entry, input)
}

/// `start`, with `print` called outside the scope for everything the scope prints.
pub fn start_printing(
  memory: Int,
  entry: fn(input) -> output,
  input: input,
  print: fn(String) -> b,
) -> Result(Scope, Failure) {
  do_start(printing(memory_options(memory), print), entry, input)
}

/// Ends the scope now. When this returns, none of its processes runs any more and its memory is
/// free, except for messages it sent that are still to be received: this many bytes.
@external(erlang, "beamc_scope", "stop")
pub fn stop(scope: Scope) -> Int

/// `Error(Nil)`: the scope has ended.
@external(erlang, "beamc_scope_gleam", "info")
pub fn info(scope: Scope) -> Result(Info, Nil)

/// The process that ends when the scope has ended, to monitor.
@external(erlang, "beamc_scope", "pid")
pub fn pid(scope: Scope) -> Pid

fn decoded(output: Dynamic, decoder: Decoder(a)) -> Result(a, Failure) {
  decode.run(output, decoder) |> result.map_error(BadOutput)
}

type Options

@external(erlang, "beamc_scope_gleam", "limits")
fn options(memory: Int, millis: Int) -> Options

@external(erlang, "beamc_scope_gleam", "memory")
fn memory_options(memory: Int) -> Options

@external(erlang, "beamc_scope_gleam", "printing")
fn printing(options: Options, print: fn(String) -> b) -> Options

@external(erlang, "beamc_scope", "run")
fn do_run(
  options: Options,
  entry: fn(input) -> output,
  input: input,
) -> Result(Dynamic, Failure)

@external(erlang, "beamc_scope", "start")
fn do_start(
  options: Options,
  entry: fn(input) -> output,
  input: input,
) -> Result(Scope, Failure)
