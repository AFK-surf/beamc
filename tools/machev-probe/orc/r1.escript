#!/usr/bin/env escript
%% r1.escript r1-cases.txt summary.json hello88.txt  -> R1 per MFA, and export-fun undef split
%% r1.escript --check r1-cases.txt  (calltypes.sh, U-ORACLE-CALLTYPES): the gate. Every case's
%% result must lie in beam_call_types:types/3's return type for its arguments' types, and every
%% argument in the argument type it gives (erlc narrows to that after the call returned).
%% exit 0: all do and at least one was judged against a type other than `any`; 4: a result
%% outside its type; 2: a case not judged (unreadable, or beam_call_types failed), or none judged.
main(["--check", Cases]) ->
    Acc = run(Cases),
    N = fun(What) -> lists:sum([V || {{_, W}, V} <- maps:to_list(Acc), W =:= What]) end,
    [io:format("#CALLTYPES violation ~p: ~p arguments ~P result ~P return and argument types ~p~n", [K, maps:get({K, violation}, Acc), As, 30, R, 30, T])
     || {{example, K}, {As, R, T}} <- lists:sort(maps:to_list(Acc))],
    [io:format("#CALLTYPES not judged ~p: ~p~n", [K, V]) || {{K, types_error}, V} <- lists:sort(maps:to_list(Acc))],
    Err = maps:get(parse_error, Acc, 0),
    Err > 0 andalso io:format("#CALLTYPES cases not read: ~p, the last ~P~n", [Err, maps:get(last_error, Acc), 30]),
    Names = fun(What) -> lists:join(", ", [io_lib:format("~s:~s/~b ~b", [M, F, A, V]) || {{{M, F, A}, W}, V} <- lists:sort(maps:to_list(Acc)), W =:= What]) end,
    io:format("#CALLTYPES judged ~s~n#CALLTYPES return type any ~s~n", [Names(ok), Names(any_ret)]),
    Ok = N(ok), Bad = N(violation), Und = N(types_error) + Err,
    io:format("#CALLTYPES results in their return type ~b (~b MFAs), return type any ~b (~b MFAs), violations ~b, not judged ~b~n",
              [Ok, length([1 || {_, ok} <- maps:keys(Acc)]), N(any_ret), length([1 || {_, any_ret} <- maps:keys(Acc)]), Bad, Und]),
    halt(if Bad > 0 -> 4; Und > 0; Ok =:= 0 -> 2; true -> 0 end);
main([Cases, Summary, H88]) ->
    Acc = run(Cases),
    io:format("R1 ~p~n", [Acc]),
    {ok, SJ} = file:read_file(Summary),
    Mods = [list_to_atom(string:trim(X)) || X <- string:split(binary_to_list(element(2, file:read_file(H88))), "\n", all),
            string:trim(X) =/= "", hd(string:trim(X)) =/= $#],
    Exps = export_names(SJ),
    [begin
         [M, FA] = string:split(Name, ":"), [F, A] = string:split(FA, "/", trailing),
         Ma = list_to_atom(M), Fa = list_to_atom(F), Ai = list_to_integer(A),
         Builtin = erlang:is_builtin(Ma, Fa, Ai),
         InImage = lists:member(Ma, Mods),
         Exported = InImage andalso (code:ensure_loaded(Ma) =:= {module, Ma}) andalso erlang:function_exported(Ma, Fa, Ai),
         io:format("EXPORTFUN ~s ~p builtin=~p in_hello88=~p exported=~p undef=~p~n",
                   [Name, N, Builtin, InImage, Exported, not (Builtin orelse Exported)])
     end || {Name, N} <- Exps],
    ok.
run(Cases) ->
    {ok, Bin} = file:read_file(Cases),
    Lines = [L || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>],
    Local = fun local/2,
    lists:foldl(fun(L, A) ->
        try
            {ok, Toks, _} = erl_scan:string(binary_to_list(L)),
            {ok, [E]} = erl_parse:parse_exprs(Toks),
            {value, {M, F, Args, Ret}, _} = erl_eval:expr(E, #{}, {value, Local}),
            check(M, F, Args, Ret, A)
        catch C:R -> maps:update_with(parse_error, fun(N) -> N + 1 end, 1, A#{last_error => {C, R}})
        end end, #{}, Lines).
export_names(SJ) ->
    %% "export_funs": {"m:f/a": n, ...} (crude JSON read: the summary is ours)
    case re:run(SJ, "\"export_funs\": \\{([^}]*)\\}", [{capture, [1], list}]) of
        {match, [Body]} ->
            [{K, list_to_integer(V)} || [K, V] <- [element(2, re:run(P, "\"([^\"]+)\": (\\d+)", [{capture, [1, 2], list}])) ||
                                                    P <- string:split(Body, ",", all), re:run(P, "\"") =/= nomatch]];
        _ -> []
    end.
check(M, F, Args, Ret, A) ->
    Key = {M, F, length(Args)},
    try beam_call_types:types(M, F, [vtype(X) || X <- Args]) of
        {RetT, ArgTs, _} ->
            In = fun('$any_argument', _) -> true;
                    (V, T) -> VT = vtype(V), beam_types:meet(VT, T) =:= VT end,
            case In(Ret, RetT) andalso length(ArgTs) =:= length(Args) andalso lists:all(fun({V, T}) -> In(V, T) end, lists:zip(Args, ArgTs)) of
                false -> bump(Key, violation, A#{{example, Key} => {Args, Ret, {RetT, ArgTs}}});
                true when RetT =:= any -> bump(Key, any_ret, A);
                true -> bump(Key, ok, A)
            end
    catch _:_ -> bump(Key, types_error, A)
    end.
%% beam_types:make_type_from_value/1, which gives `any` for identifiers at every depth, with their types: the
%% atoms pid / reference / port. Tuples, lists and maps are typed as it types them (`mtfv_1`).
vtype('$any_argument') -> any;
vtype(V) when is_pid(V) -> pid;
vtype(V) when is_reference(V) -> reference;
vtype(V) when is_port(V) -> port;
vtype(V) when is_tuple(V) ->
    {_, Es} = lists:foldl(fun(E, {I, Es0}) -> {I + 1, beam_types:set_tuple_element(I, vtype(E), Es0)} end, {1, #{}}, tuple_to_list(V)),
    {t_tuple, tuple_size(V), true, Es};
vtype([_ | _] = V) -> vcons(V, none);
vtype(V) when is_map(V) ->
    {K, E} = maps:fold(fun(K, E, {Ks, Es}) -> {beam_types:join(vtype(K), Ks), beam_types:join(vtype(E), Es)} end, {none, none}, V),
    {t_map, K, E};
vtype(V) -> beam_types:make_type_from_value(V).
vcons([H | T], Type) -> vcons(T, beam_types:join(vtype(H), Type));
vcons(T, Type) -> {t_cons, Type, vtype(T)}.
bump(Key, What, A) -> maps:update_with({Key, What}, fun(N) -> N + 1 end, 1, A).
local('$float', [Bits]) -> <<F:64/float>> = <<Bits:64>>, F;
%% opaque values: distinct each time, so two of them as map keys stay two entries
local('$bin', [Bits]) -> <<(erlang:unique_integer([positive])):64, 0:(Bits - 64)>>;
local('$any', []) -> '$any_argument';
local('$pid', []) -> list_to_pid("<0." ++ integer_to_list(erlang:unique_integer([positive]) rem 100000 + 1000) ++ ".0>");
local('$port', []) -> list_to_port("#Port<0." ++ integer_to_list(erlang:unique_integer([positive])) ++ ">");
local('$ref', []) -> make_ref();
local('$fun', [N]) -> erlang:make_fun(erlang, apply, N);
local(Name, Args) -> erlang:error({unknown_placeholder, Name, Args}).
