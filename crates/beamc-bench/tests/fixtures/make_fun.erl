%% Closures over none, one and two captures, returned and never called. Compiled with `erlc +deterministic` (OTP 29).
-module(make_fun).
-export([none/0, one/1, two/2]).

none() -> fun(X) -> X end.
one(A) -> fun() -> A end.
two(A, B) -> fun(a) -> A; (_) -> B end.
