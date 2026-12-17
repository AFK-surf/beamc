# beamc

beamc is an ahead-of-time compiler for Erlang/OTP 29 bytecode. It turns
the `.beam` files from your Erlang, Elixir, Gleam or LFE project into
**a standalone executable or a WebAssembly module**.

- **Soft real-time scheduling.** A busy Erlang process yields so others
  can handle messages and timers. With a tight loop running on the same
  CPU, we measured [**9.4 µs at p99** for one-way message delivery](DESIGN.md#soft-real-time-under-load).
- **Erlang concurrency.** Lightweight processes have their own mailboxes,
  heaps and garbage collection. Share data across processes with ETS.
- **Single-binary deployment.** Ship to Linux, macOS or OpenBSD without
  installing Erlang on the target. You can
  [bundle OTP boot scripts and assets](DESIGN.md#otp-releases)
  and [link native extensions](DESIGN.md#static-nifs-and-embedded-files).
- **WebAssembly.** Run in browsers, Node.js, Bun or Cloudflare Workers with
  [`@beamc/wasm`](https://github.com/AFK-surf/beamc/blob/main/js/beamc-wasm/README.md).
  In the [Durable Object example](https://github.com/AFK-surf/beamc/tree/main/examples/wasm-workers),
  an Erlang process receives POST bodies and runs timers between requests.

## Try it

[Download beamc](https://github.com/AFK-surf/beamc/releases) and add its `bin`
directory to `PATH`. This example needs OTP 29 and a C linker. It prints `hello`.

```sh
cat > hello.erl <<'EOF'
-module(hello).
-export([main/0]).
main() -> erlang:display(hello).
EOF
erlc hello.erl
beamc --emit exe -o hello hello.beam
./hello
```

## Benchmarks

Each bar shows the geometric mean across ten tests relative to BEAM.
CLBG timings include startup and I/O.

![Netbench throughput and CLBG speed relative to BEAM. beamc 1.59× and 3.01×, Go 1.51× and 7.81×, Node.js 0.55× and 2.49×, Bun 0.88× and 4.02×.](docs/benchmarks.svg)

[Benchmark details](DESIGN.md#benchmarks) · [Latency under load](DESIGN.md#tail-latency)

## Status

Supply all modules at build time. Dynamic BEAM loading and hot code upgrades
are unsupported. See the
[OTP compatibility report](https://github.com/AFK-surf/beamc/blob/main/docs/OTP29_CONFORMANCE.md)
for known gaps. Formal verification is in progress.

[Build from source](DESIGN.md#build-from-source) · [Compiler design](DESIGN.md) · [MIT license](LICENSE)
