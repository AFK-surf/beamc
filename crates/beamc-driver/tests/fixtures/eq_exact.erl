%% `erlc +deterministic eq_exact.erl` (OTP 29): two terms of unknown type compared with `=:=`, the one
%% comparison whose slow path the certified build's opcode list lets through, and a caller.
-module(eq_exact).
-export([f/2]).
f(A, B) -> g(A, B), ok.
g(A, B) when A =:= B -> exact;
g(_, _) -> no.
