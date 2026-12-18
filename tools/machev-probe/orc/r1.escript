#!/usr/bin/env escript
%% r1.escript r1-cases.txt summary.json hello88.txt  -> R1 per MFA, and export-fun undef split
main([Cases, Summary, H88]) ->
    {ok, Bin} = file:read_file(Cases),
    Lines = [L || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>],
    Local = fun local/2,
    Acc = lists:foldl(fun(L, A) ->
        try
            {ok, Toks, _} = erl_scan:string(binary_to_list(L)),
            {ok, [E]} = erl_parse:parse_exprs(Toks),
            {value, {M, F, Args, Ret}, _} = erl_eval:expr(E, #{}, {value, Local}),
            check(M, F, Args, Ret, A)
        catch C:R -> maps:update_with(parse_error, fun(N) -> N + 1 end, 1, A#{last_error => {C, R}})
        end end, #{}, Lines),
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
        {any, _, _} -> bump(Key, any_ret, A);
        {RetT, _, _} ->
            VT = vtype(Ret),
            case beam_types:meet(VT, RetT) =:= VT of
                true -> bump(Key, ok, A);
                false -> bump(Key, violation, A#{{example, Key} => {Args, Ret, RetT}})
            end
    catch _:_ -> bump(Key, types_error, A)
    end.
%% make_type_from_value/1 gives `any` for identifiers; their types are the atoms pid / reference / port
vtype(V) when is_pid(V) -> pid;
vtype(V) when is_reference(V) -> reference;
vtype(V) when is_port(V) -> port;
vtype(V) -> beam_types:make_type_from_value(V).
bump(Key, What, A) -> maps:update_with({Key, What}, fun(N) -> N + 1 end, 1, A).
local('$float', [Bits]) -> <<F:64/float>> = <<Bits:64>>, F;
local('$bin', [Bits]) -> <<0:Bits>>;
local('$hamt', []) -> maps:from_list([{I, I} || I <- lists:seq(1, 40)]);
local('$pid', []) -> self();
local('$port', []) -> hd(erlang:ports() ++ [list_to_port("#Port<0.1>")]);
local('$ref', []) -> make_ref();
local('$fun', [N]) -> erlang:make_fun(erlang, apply, N);
local(Name, Args) -> erlang:error({unknown_placeholder, Name, Args}).
