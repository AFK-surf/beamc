%% Golden frame vectors (test/vectors.json) on the Erlang side. check/1 encodes every vector
%% with beamc_wasm_frame and decodes its bytes back. Runs natively and inside the reactor,
%% where test/gen-vectors-erl.mjs provides the parsed vectors without a JSON decoder.
-module(beamc_wasm_vectors).

-export([main/1, parse/1, check/1, check_one/2, encode/1, types/1, values/1]).

%% erl -noshell -pa EBIN -s beamc_wasm_vectors main PATH
main([Path]) ->
    {ok, Json} = file:read_file(atom_to_list(Path)),
    case check(parse(Json)) of
        {ok, N} ->
            io:format("ok ~b golden frame vectors encode and decode byte for byte in Erlang~n", [N]),
            halt(0);
        {error, Name, Why} ->
            io:format("vector ~ts: ~p~n", [Name, Why]),
            halt(1)
    end.

%% [{Name, Fields, Bytes}]
parse(Json) ->
    #{<<"protocol">> := 1, <<"vectors">> := Vectors} = json:decode(Json),
    [{Name, [field(F) || F <- Fields], binary:decode_hex(Hex)}
     || #{<<"name">> := Name, <<"fields">> := Fields, <<"hex">> := Hex} <- Vectors].

field([<<"u8">>, V]) -> {u8, V};
field([<<"u16">>, V]) -> {u16, V};
field([<<"u32">>, V]) -> {u32, V};
field([<<"str">>, V]) -> {str, V};
field([<<"strs">>, V]) -> {strs, V};
field([<<"kv">>, V]) -> {kv, [{K, X} || [K, X] <- V]};
field([<<"rest">>, Hex]) -> {rest, binary:decode_hex(Hex)}.

encode(Fields) -> beamc_wasm_frame:encode(Fields).
types(Fields) -> [T || {T, _} <- Fields].
values(Fields) -> [V || {_, V} <- Fields].

%% Vectors as parse/1 returns them.
check(Vectors) ->
    check(Vectors, 0).

check([], N) -> {ok, N};
check([{Name, Fields, Bytes} | Rest], N) ->
    case check_one(Fields, Bytes) of
        ok -> check(Rest, N + 1);
        Why -> {error, Name, Why}
    end.

%% Both directions for one vector: encode to the bytes, decode the bytes to the values.
check_one(Fields, Bytes) ->
    case encode(Fields) of
        Bytes ->
            Values = values(Fields),
            case beamc_wasm_frame:decode(types(Fields), Bytes) of
                {ok, Values} -> ok;
                Other -> {decode, Other}
            end;
        Encoded -> {encode, Encoded}
    end.
