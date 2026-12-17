#!/usr/bin/env escript
%% Throwaway: count export-fun literals `fun erlang:apply/2,3` (and every export-fun literal) in the
%% literal tables of the given .beam files (chunks LitT compressed / LitU uncompressed).
main(Files) ->
    {Apply, All} = lists:foldl(fun(F, {A, T}) ->
        {A1, T1} = scan(F), {A + A1, T + T1} end, {0, 0}, Files),
    io:format("litapply RESULT: ~p files, ~p export-fun literals, ~p of erlang:apply/2,3~n",
              [length(Files), All, Apply]),
    Attr = [F || F <- Files, attr_funs(F) > 0],
    [io:format("attrfun module with a fun in Attr/CInf: ~s~n", [F]) || F <- Attr],
    io:format("attrfun RESULT: ~p files, ~p with a fun in Attr or CInf~n", [length(Files), length(Attr)]).
attr_funs(F) ->
    case beam_lib:chunks(F, [attributes, compile_info], [allow_missing_chunks]) of
        {ok, {_, Cs}} -> lists:sum([anyfun(V) || {_, V} <- Cs, V =/= missing_chunk]);
        _ -> 0
    end.
anyfun(T) when is_function(T) -> 1;
anyfun(T) when is_tuple(T) -> anyfun(tuple_to_list(T));
anyfun([H | T]) -> anyfun(H) + anyfun(T);
anyfun(M) when is_map(M) -> anyfun(maps:to_list(M));
anyfun(_) -> 0.
scan(F) ->
    Lits = lits(F),
    Funs = lists:append([funs(L) || L <- Lits]),
    Ap = [X || X <- Funs, X =:= {erlang, apply, 2} orelse X =:= {erlang, apply, 3}],
    [io:format("litapply apply literal in ~s~n", [F]) || _ <- Ap],
    {length(Ap), length(Funs)}.
lits(F) ->
    case beam_lib:chunks(F, ["LitT", "LitU"], [allow_missing_chunks]) of
        {ok, {_, Cs}} -> lists:append([dec(Id, B) || {Id, B} <- Cs, is_binary(B)]);
        _ -> []
    end.
dec(_, B) ->
    Cands = [fun() -> <<_:32, Z/binary>> = B, zlib:uncompress(Z) end, fun() -> B end,
             fun() -> <<_:32, R/binary>> = B, R end],
    first(Cands).
first([]) -> io:format("litapply: undecodable literal chunk~n"), [];
first([C | Cs]) ->
    try tbl(C()) catch _:_ -> first(Cs) end.
tbl(<<_N:32, R/binary>>) -> each(R).
each(<<Sz:32, T:Sz/binary, R/binary>>) -> [binary_to_term(T) | each(R)];
each(<<>>) -> [];
each(_) -> erlang:error(trailing).
funs(T) when is_function(T) ->
    case erlang:fun_info(T, type) of
        {type, external} ->
            {module, M} = erlang:fun_info(T, module), {name, N} = erlang:fun_info(T, name),
            {arity, A} = erlang:fun_info(T, arity), [{M, N, A}];
        _ -> []
    end;
funs(T) when is_tuple(T) -> funs(tuple_to_list(T));
funs([H | T]) -> funs(H) ++ funs(T);
funs(M) when is_map(M) -> funs(maps:to_list(M));
funs(_) -> [].
