%% The second sample of the R10 witnesses (proofs/BeamcProofs/Top/R10): a call of a compiled function that may raise,
%% a raise and a direct builtin call, and no heap allocation: no op of the certified allowlist allocates yet.
%% Regenerate r10.beam: erlc +deterministic r10.erl (OTP 29).
-module(r10).
-export([f/1, b/1]).
f(X) -> g(X), done.
g(a) -> ok.
b(X) -> erlang:monotonic_time(X).
