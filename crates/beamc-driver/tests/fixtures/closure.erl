%% `make/1` makes a closure. Compiled with `erlc +deterministic` (OTP 29).
-module(closure).
-export([make/1]).

make(X) -> fun(_) -> X end.
