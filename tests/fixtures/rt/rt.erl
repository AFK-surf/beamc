%% The witness of the general lift hop's premises (proofs/BeamcProofs/Top/Rt): a call protected by a `try` whose
%% handler receives a message or times out. The certified build refuses it (no `try`, no `receive`); the lifter takes it.
%% Regenerate rt.beam: erlc +deterministic rt.erl (OTP 29).
-module(rt).
-export([f/1]).
f(X) ->
    try g(X)
    catch _:_ ->
        receive M -> M after 10 -> ok end
    end.
g(a) -> ok.
