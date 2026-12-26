%% `call/2` calls a closure. Compiled with `erlc +deterministic` (OTP 29).
-module(call_fun).
-export([call/2]).

call(F, X) -> F(X).
