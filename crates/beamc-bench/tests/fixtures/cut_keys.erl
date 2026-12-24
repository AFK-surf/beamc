%% Regenerate: erlc +deterministic cut_keys.erl (OTP 29).
-module(cut_keys).
-export([k/8]).
k(1, 2, 3, 4, 5, 6, 7, 8) -> yes;
k(_, _, _, _, _, _, _, _) -> no.
