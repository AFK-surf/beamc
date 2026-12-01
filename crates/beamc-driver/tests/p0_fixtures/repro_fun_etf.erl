-module(repro_fun_etf).
-export([main/0]).

make_f0() -> fun(X) -> X + 10 end.
make_f1(A) -> fun(X) -> {A, X * 2} end.
make_f8(A, B, C, D, E, F, G, H) ->
    fun(X) -> {X, A, B, C, D, E, F, G, H} end.

check_fun(F, Arg) ->
    Bin = term_to_binary(F),
    F2 = binary_to_term(Bin),
    Eq = (F =:= F2),
    Ets = ets:new(fun_tab, [set]),
    true = ets:insert(Ets, {k, F}),
    [{k, F3}] = ets:lookup(Ets, k),
    true = ets:delete(Ets),
    EqEts = (F =:= F3),
    erlang:garbage_collect(),
    R1 = F(Arg),
    R2 = F2(Arg),
    R3 = F3(Arg),
    {Eq, EqEts, R1 =:= R2, R2 =:= R3, R1}.

main() ->
    F0 = make_f0(),
    F1 = make_f1(<<"cap1">>),
    F8 = make_f8(1, <<"two">>, {3, 4}, [5, 6], #{a => 7}, 8.5, nine, 10),
    R0 = check_fun(F0, 5),
    R1 = check_fun(F1, 7),
    R8 = check_fun(F8, go),
    erlang:display({R0, R1, R8}),
    ok.
