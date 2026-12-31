%% Regenerate: erlc +deterministic cut_literal.erl (OTP 29).
-module(cut_literal).
-export([t/0, n/0]).
t() -> {ok, 1}.
n() -> [{a, [2]}, <<"b">>, 1.5].
