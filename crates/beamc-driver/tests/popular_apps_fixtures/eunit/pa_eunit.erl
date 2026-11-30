%% Minimal, io-free eunit runner for the beamc popular-apps audit.
%% Runs upstream `*_test/0` and `*_test_/0` functions (compiled with -DTEST) and reports with
%% erlang:display/1 only, so the same program runs on BEAM (erl) and natively (beamc + beamrt).
-module(pa_eunit).
-export([run/1]).

run(Specs) ->
    Totals = [run_mod(M, Fs) || {M, Fs} <- Specs],
    {P, F} = lists:foldl(fun({_, A, B}, {X, Y}) -> {X + A, Y + B} end, {0, 0}, Totals),
    erlang:display({total, P, F}),
    ok.

run_mod(M, Fs) ->
    put(pa_fails, []),
    {P, F} = lists:foldl(fun(Fn, Acc) -> run_fun(M, Fn, Acc) end, {0, 0}, Fs),
    erlang:display({M, P, F}),
    [erlang:display({fail, M, Fn, I, C, short(R)}) || {Fn, I, C, R} <- lists:reverse(get(pa_fails))],
    {M, P, F}.

run_fun(M, Fn, Acc) ->
    put(pa_cur, {Fn, 0}),
    case lists:reverse(atom_to_list(Fn)) of
        "_" ++ _ ->
            try M:Fn() of
                T -> walk(T, Acc)
            catch C:R:St -> fail(C, R, St, Acc)
            end;
        _ ->
            exec(fun() -> M:Fn() end, Acc)
    end.

exec(F, {P, Fl} = Acc) ->
    {Fn, I} = get(pa_cur),
    put(pa_cur, {Fn, I + 1}),
    case get(pa_verbose) of true -> erlang:display({run, Fn, I}); _ -> ok end,
    try F() of
        _ -> {P + 1, Fl}
    catch C:R:St -> fail(C, R, St, Acc)
    end.

fail(C, R, St, {P, Fl}) ->
    {Fn, I} = get(pa_cur),
    R1 = case {R, St} of
             {undef, [{UM, UF, UA, _} | _]} -> {undef, UM, UF, arity(UA)};
             _ -> R
         end,
    put(pa_fails, [{Fn, I, C, R1} | get(pa_fails)]),
    {P, Fl + 1}.

short({undef, _, _, _} = U) -> U;
short({K, _}) when is_atom(K) -> K;
short({K, _, _}) when is_atom(K) -> K;
short(R) when is_tuple(R), tuple_size(R) > 0, is_atom(element(1, R)) -> element(1, R);
short(R) when is_atom(R) -> R;
short(_) -> other.

walk(T, Acc) when is_function(T, 0) -> exec(T, Acc);
walk([], Acc) -> Acc;
walk([H | T], Acc) -> walk(T, walk(H, Acc));
walk({L, F}, Acc) when is_integer(L), is_function(F, 0) -> exec(F, Acc);
walk({generator, G}, Acc) -> walk_gen(G, Acc);
walk({generator, M, F}, Acc) -> walk_gen(fun() -> M:F() end, Acc);
walk({M, F}, Acc) when is_atom(M), is_atom(F) -> exec(fun() -> M:F() end, Acc);
walk({timeout, _, T}, Acc) -> walk(T, Acc);
walk({spawn, T}, Acc) -> walk(T, Acc);
walk({inorder, T}, Acc) -> walk(T, Acc);
walk({inparallel, T}, Acc) -> walk(T, Acc);
walk({inparallel, _, T}, Acc) -> walk(T, Acc);
walk({setup, S, I}, Acc) -> walk({setup, S, fun(_) -> ok end, I}, Acc);
walk({setup, _Where, S, C, I}, Acc) when is_atom(_Where) -> walk({setup, S, C, I}, Acc);
walk({setup, S, C, I}, Acc) ->
    try S() of
        X ->
            R = walk(inst(I, X), Acc),
            try C(X) catch _:_ -> ok end,
            R
    catch Cl:Re:St -> fail(Cl, Re, St, Acc)
    end;
walk({foreach, S, Is}, Acc) -> walk({foreach, S, fun(_) -> ok end, Is}, Acc);
walk({foreach, S, C, Is}, Acc) ->
    lists:foldl(fun(I, A) -> walk({setup, S, C, I}, A) end, Acc, Is);
walk({with, X, Fs}, Acc) -> lists:foldl(fun(F, A) -> exec(fun() -> F(X) end, A) end, Acc, Fs);
walk({D, T}, Acc) when is_list(D); is_binary(D) -> walk(T, Acc);
walk(Other, Acc) -> fail(error, {bad_test, Other}, [], Acc).

walk_gen(G, Acc) ->
    try G() of T -> walk(T, Acc) catch C:R:St -> fail(C, R, St, Acc) end.

inst(I, X) when is_function(I, 1) -> I(X);
inst(I, _) when is_function(I, 0) -> I;
inst(T, _) -> T.

arity(A) when is_list(A) -> length(A);
arity(A) -> A.
