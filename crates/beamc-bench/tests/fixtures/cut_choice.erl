%% Regenerate: erlc +deterministic cut_choice.erl (OTP 29).
-module(cut_choice).
-export([conv/1]).
conv({error, R}) -> R;
conv({exit, R, _}) -> R;
conv(R) -> R.
