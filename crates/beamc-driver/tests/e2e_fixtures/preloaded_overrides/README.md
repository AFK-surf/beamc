`erlang.beam`, `counters.beam` and `prim_tty.beam` are unchanged OTP 29.1.2
build artifacts from `erts-17.1.1/ebin` and `kernel-11.0.4/ebin`.
The corresponding sources are in the [OTP-29.1.2 release](https://github.com/erlang/otp/tree/OTP-29.1.2).

- `erlang.beam` and `prim_tty.beam` © Ericsson AB 1996–2026
- `counters.beam` © Ericsson AB 2018–2025

The OTP artifacts are distributed under Apache 2.0 (see `LICENSE-OTP.txt`).

Build the probe bytecode with OTP 29.1.2 using `erlc +deterministic -Werror *_probe.erl`.

`spawn_apply_probe.expected` is the stdout of OTP 29.1.2 `erl -noshell -run spawn_apply_probe main -s init stop`.
