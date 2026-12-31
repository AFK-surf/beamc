#!/usr/bin/env escript
%% Builds e2e_copy_shared_literals.beam: compiles the .erl beside it, then writes the pairs of every
%% literal map in reverse. `erlc` writes them in key order, but the format does not ask for that.
main([]) ->
    Dir = filename:dirname(escript:script_name()),
    Name = filename:join(Dir, "e2e_copy_shared_literals"),
    {ok, Module, Beam} = compile:file(Name, [binary]),
    {ok, Module, Chunks} = beam_lib:all_chunks(Beam),
    {ok, New} = beam_lib:build_module([{Id, chunk(Id, Data)} || {Id, Data} <- Chunks]),
    ok = file:write_file(Name ++ ".beam", New).

chunk("LitT", <<0:32, Count:32, Literals/binary>>) -> <<0:32, Count:32, (literals(Literals))/binary>>;
chunk(_, Data) -> Data.

literals(<<Size:32, Etf:Size/binary, Rest/binary>>) ->
    New = <<131, (encode(binary_to_term(Etf)))/binary>>,
    <<(byte_size(New)):32, New/binary, (literals(Rest))/binary>>;
literals(<<>>) -> <<>>.

encode(Map) when is_map(Map) ->
    Pairs = [<<(encode(K))/binary, (encode(V))/binary>> || {K, V} <- lists:reverse(lists:sort(maps:to_list(Map)))],
    <<116, (map_size(Map)):32, (iolist_to_binary(Pairs))/binary>>;
encode(Term) -> <<131, Etf/binary>> = term_to_binary(Term), Etf.
