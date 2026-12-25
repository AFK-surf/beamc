%% `erlc +deterministic gc_alloc.erl` (OTP 29): a function that allocates a tuple on the heap,
%% and its caller.
-module(gc_alloc).
-export([f/1]).
f(X) -> g(X), ok.
g(X) when is_integer(X) -> {X, X}.
