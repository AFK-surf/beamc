# beamc

beamc compiles Erlang/OTP 29 bytecode ahead of time into **native executables
or WebAssembly**. Start with the `.beam` files your Erlang, Elixir, Gleam or
LFE build already produces.

- **Ship one executable** on Linux, macOS or OpenBSD. The runtime is included.
  You can [bundle OTP boot scripts and `priv/` assets](DESIGN.md#otp-releases)
  and [link native extensions](DESIGN.md#static-nifs-and-embedded-files).
  No Erlang installation is needed on the target.
- **Keep lightweight processes, mailboxes, timers and ETS.** A busy process
  yields to others. Garbage collection can pause one process while others run.
- **Run in browsers, Node.js, Bun or Cloudflare Workers** with
  [`@beamc/wasm`](https://github.com/AFK-surf/beamc/blob/main/js/beamc-wasm/README.md).
  In the [Durable Object example](https://github.com/AFK-surf/beamc/tree/main/examples/wasm-workers),
  an Erlang process receives POST bodies and runs timers between requests.

Supply all modules at build time. Dynamic BEAM loading and hot code upgrades
are unsupported. See the
[OTP compatibility report](https://github.com/AFK-surf/beamc/blob/main/docs/OTP29_CONFORMANCE.md)
for known gaps. Formal verification is in progress.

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

beamc delivered higher throughput than BEAM in 9 of 10 netbench cases.
In our CLBG run, Go was fastest overall, followed by Bun and beamc.
CLBG timings include startup and I/O.
Each suite used one machine. Hardware and beamc revisions differed between suites.

![Netbench throughput and CLBG speed relative to BEAM. beamc 1.59× and 3.01×, Go 1.51× and 7.81×, Node.js 0.55× and 2.49×, Bun 0.88× and 4.02×.](docs/benchmarks.svg)

[Results and methodology](DESIGN.md#benchmarks) · [Build from source](DESIGN.md#build-from-source) · [Compiler design](DESIGN.md) · [MIT license](LICENSE)
