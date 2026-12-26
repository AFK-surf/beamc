%% Regenerate: erlc +deterministic tail_apply.erl (OTP 29).
-module(tail_apply).
-export([one/4, none/2, four/6]).
one(M, F, A, _) -> M:F(A).
none(M, F) -> M:F().
four(M, F, A, B, C, D) -> M:F(D, A, B, C).
