%% `erlc +deterministic bif_cmp.erl` (OTP 29): two terms of unknown type compared for exact equality
%% and in the term order, and a caller.
-module(bif_cmp).
-export([f/2]).
f(A, B) -> g(A, B), ok.
g(A, B) when A =:= B -> exact;
g(A, B) when A < B -> less;
g(_, _) -> no.
