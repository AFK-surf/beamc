#!/usr/bin/env escript
%% What erlc takes functions of OTP to return (`beam_call_types:types/3`): it leaves out tests that
%% this makes needless. (What that says of their arguments it only uses for BIFs.) This writes it to
%% a file: `erlc_assumes.txt` is what it wrote with the OTP that is pinned, and a line that is new,
%% gone or different is to be looked at.
%%
%% Every function that erts, kernel and stdlib export and that is no BIF is asked about, for all
%% combinations of the arguments in `known/0` (from five arguments on, for `any` alone). One is
%% written if erlc knows more of the result than it does with any one of them left at `any`. What it
%% may assume for other arguments than these is not seen.
main([File]) ->
    Lines = [lines(M, F, A) || App <- [erts, kernel, stdlib], B <- beams(App), {M, Exports} <- [exports(B)], {F, A} <- Exports,
                        F =/= module_info, not erlang:is_builtin(M, F, A)],
    ok = file:write_file(File, Lines).

lines(M, F, A) ->
    Known = if A > 4 -> [any]; true -> [any | known()] end,
    [io_lib:format("~s:~s/~w(~s) -> ~s~n", [M, F, A, lists:join(", ", [text(X) || X <- As]), text(R)]) ||
        As <- all(A, Known), R <- [returns(M, F, As)], R =/= any, R =/= none,
        lists:all(fun(K) -> lists:nth(K, As) =:= any orelse returns(M, F, forget(K, As)) =/= R end, lists:seq(1, A))].

%% `p` is a pair, of which only the second element is known.
known() ->
    P = {t_tuple, 2, true, #{2 => {t_integer, {7, 7}}}},
    [P, {t_fun, any, any, P}, {t_cons, P, nil}, {t_list, P, nil}, {t_map, P, P}].

all(0, _) -> [[]];
all(A, Known) -> [[X | As] || X <- Known, As <- all(A - 1, Known)].

forget(K, As) -> lists:sublist(As, K - 1) ++ [any | lists:nthtail(K, As)].
returns(M, F, As) -> {R, _, _} = beam_call_types:types(M, F, As), R.

text(Type) ->
    Text = lists:flatten(io_lib:format("~0p", [Type])),
    string:replace(Text, "{t_tuple,2,true,#{2 => {t_integer,{7,7}}}}", "p", all).

beams(App) -> lists:sort(filelib:wildcard(filename:join([code:lib_dir(App), "ebin", "*.beam"]))).
exports(Beam) ->
    {ok, {M, [{exports, E}]}} = beam_lib:chunks(Beam, [exports]),
    {M, lists:sort(E)}.
