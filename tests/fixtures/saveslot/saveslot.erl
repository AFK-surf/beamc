%% `erlc +deterministic saveslot.erl` (OTP 29): `g/2` saves the callee-saved register in which `f/2` keeps `X`
%% across the call, and makes a runtime call that may collect (its list cell) while its frame is up; `k/2`
%% compares two terms of unknown type with `=:=` (`beamrt_bif_cmp`).
-module(saveslot).
-export([f/2]).
f(X, Y) -> Z = g(Y, X), [X | Z].
g(A, B) -> C = k(A, B), [B | C].
k(A, B) when A =:= B -> [A];
k(_, B) -> [B].
