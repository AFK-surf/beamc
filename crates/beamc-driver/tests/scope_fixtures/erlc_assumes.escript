#!/usr/bin/env escript
%% What erlc takes functions of OTP to return (`beam_call_types:types/3`): it leaves out tests that
%% this makes needless. Of every function that is no BIF, for arguments nothing is known of
%% (`any`), and for ones of which one is known to be more. `erlc_assumes.txt` is what this prints
%% with the OTP that is pinned: a line that is new, gone or different is to be looked at.
main([]) ->
    [report(M, F, A) || App <- [erts, kernel, stdlib], B <- beams(App), {M, Exports} <- [exports(B)], {F, A} <- Exports,
                        F =/= module_info, not erlang:is_builtin(M, F, A)],
    ok.

report(M, F, A) ->
    P = pair(),
    One = [fun_of(P), P, {t_cons, P, nil}, {t_list, P, nil}, {t_map, P, P}],
    Known = [{K, X, T} || K <- lists:seq(1, A), X <- One, T <- [any, P]],
    Plain = returns(M, F, lists:duplicate(A, any)),
    Plain =:= any orelse io:format("~s:~s/~b ~0p~n", [M, F, A, Plain]),
    More = lists:usort([{K, X, R} || {K, X, T} <- Known, R <- [returns(M, F, args(K, X, T, A))],
                                     R =/= Plain, R =/= any, R =/= none]),
    [io:format("~s:~s/~b ~b: ~0p -> ~0p~n", [M, F, A, K, X, R]) || {K, X, R} <- More].

pair() -> {t_tuple, 2, true, #{2 => {t_integer, {7, 7}}}}.
fun_of(R) -> {t_fun, any, any, R}.
args(K, X, T, A) -> lists:duplicate(K - 1, T) ++ [X] ++ lists:duplicate(A - K, T).
returns(M, F, As) -> {R, _, _} = beam_call_types:types(M, F, As), R.
beams(App) -> lists:sort(filelib:wildcard(filename:join([code:lib_dir(App), "ebin", "*.beam"]))).
exports(Beam) ->
    {ok, {M, [{exports, E}]}} = beam_lib:chunks(Beam, [exports]),
    {M, lists:sort(E)}.
