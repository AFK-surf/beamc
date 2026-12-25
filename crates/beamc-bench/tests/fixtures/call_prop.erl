%% Regenerate: erlc +deterministic call_prop.erl (OTP 29).
-module(call_prop).
-export([f/1, h/1, k/1, q/1, s/2, b/1, d/1]).
g(X) when is_integer(X) -> X;
g(X) -> exit(X).
f(X) -> g(X), ok.
h(X) -> g(X).
k(X) -> h(X), ok.
c(X) -> X.
q(X) -> c(X), ok.
s(P, M) -> P ! M, ok.
b(X) -> erlang:monotonic_time(X).
d(X) -> erlang:monotonic_time(X), ok.
