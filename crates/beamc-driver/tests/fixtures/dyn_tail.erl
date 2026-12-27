%% Regenerate: erlc +deterministic dyn_tail.erl (OTP 29).
-module(dyn_tail).
-export([none/2, one/3, four/6]).
none(M, F) -> M:F().
one(M, F, A) -> M:F(A).
four(M, F, A, B, C, D) -> M:F(D, A, B, C).
