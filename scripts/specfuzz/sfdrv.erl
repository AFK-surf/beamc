%% OTP side of the spec differential test: reads `Id\tKey\tArgs` lines, applies
%% `sfcases:run(Key, Args)` and writes `Id\tV <terms>` or `Id\tX <class> <reason>`.
%% The term syntax is described in sfterm.py.
-module(sfdrv).
-export([main/1, run_lines/1, enc/1, dec/1]).

main([In, Out]) ->
    {ok, Bin} = file:read_file(In),
    ok = file:write_file(Out, run_lines(Bin)),
    ok.

%% Also the entry for beamc-compiled programs, which embed the cases as a literal.
run_lines(Bin) ->
    %% Remote native record creation needs the defining module loaded; OTP does not
    %% load it on demand. A closed-world beamc program has every module loaded.
    {module, sfrec} = code:ensure_loaded(sfrec),
    [line(L) || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>].

line(L) ->
    [Id, Key, ArgText] = binary:split(L, <<"\t">>, [global]),
    Args = dec_many(ArgText),
    R = try sfcases:run(binary_to_integer(Key), Args) of
            {values, Vs} -> [<<"V">>, [[$\s, enc(V)] || V <- Vs]]
        catch
            C:Reason -> [<<"X ">>, atom_to_list(C), $\s, enc(Reason)]
        end,
    [Id, $\t, R, $\n].

enc(I) when is_integer(I) -> [$I, integer_to_list(I)];
enc(F) when is_float(F) -> <<B:64>> = <<F:64/float>>, io_lib:format("F~16.16.0b", [B]);
enc(A) when is_atom(A) -> [$A, string:lowercase(binary:encode_hex(atom_to_binary(A, utf8)))];
enc([]) -> "N";
enc([H | T]) -> [$L, $(, enc(H), $,, enc(T), $)];
enc(R) when is_record(R) ->
    Fs = lists:sort([{lists:flatten(io_lib:format("~s", [enc(F)])), records:get(F, R)}
                     || F <- records:get_field_names(R)]),
    [$R, $(, lists:join($,, [enc(records:get_module(R)), enc(records:get_name(R)),
                             enc(records:is_exported(R)) | [[K, $,, enc(V)] || {K, V} <- Fs]]), $)];
enc(T) when is_tuple(T) -> [$T, $(, lists:join($,, [enc(E) || E <- tuple_to_list(T)]), $)];
enc(M) when is_map(M) ->
    Ps = lists:sort([{lists:flatten(io_lib:format("~s", [enc(K)])), V} || K := V <- M]),
    [$M, $(, lists:join($,, [[K, $,, enc(V)] || {K, V} <- Ps]), $)];
enc(B) when is_bitstring(B) ->
    N = bit_size(B), Pad = (8 - N rem 8) rem 8,
    [$B, integer_to_list(N), $:, string:lowercase(binary:encode_hex(<<B/bits, 0:Pad>>))];
enc(Other) -> ["?", io_lib:format("~w", [Other])].

dec(S) -> {T, <<>>} = d(S), T.

dec_many(S) -> dec_many(S, []).
dec_many(<<>>, Acc) -> lists:reverse(Acc);
dec_many(<<$\s, R/binary>>, Acc) -> dec_many(R, Acc);
dec_many(S, Acc) -> {T, R} = d(S), dec_many(R, [T | Acc]).

word(S, Ok) -> word(S, Ok, <<>>).
word(<<C, R/binary>>, Ok, Acc) ->
    case lists:member(C, Ok) of
        true -> word(R, Ok, <<Acc/binary, C>>);
        false -> {Acc, <<C, R/binary>>}
    end;
word(<<>>, _, Acc) -> {Acc, <<>>}.

-define(HEX, "0123456789abcdef").

d(<<$I, R/binary>>) -> {W, R2} = word(R, "-0123456789"), {binary_to_integer(W), R2};
d(<<$F, R/binary>>) -> {W, R2} = word(R, ?HEX), <<F:64/float>> = <<(binary_to_integer(W, 16)):64>>, {F, R2};
%% 2^K + D, whose power alone may be past the size limit when D < 0.
d(<<$P, R/binary>>) ->
    {K, <<$:, R2/binary>>} = word(R, "0123456789"),
    {W, R3} = word(R2, "-0123456789"),
    D = binary_to_integer(W),
    H = 1 bsl (binary_to_integer(K) - 1),
    {H + D + H, R3};
%% Raw CoreSSA registers stand for the BEAM value they box (internal-representation prims).
d(<<$i, R/binary>>) -> d(<<$I, R/binary>>);
d(<<$f, R/binary>>) -> d(<<$F, R/binary>>);
d(<<$A, R/binary>>) -> {W, R2} = word(R, ?HEX), {binary_to_atom(binary:decode_hex(W), utf8), R2};
d(<<$N, R/binary>>) -> {[], R};
d(<<$L, R/binary>>) -> {[H, T], R2} = args(R), {[H | T], R2};
d(<<$T, R/binary>>) -> {Es, R2} = args(R), {list_to_tuple(Es), R2};
d(<<$M, R/binary>>) -> {Es, R2} = args(R), {maps:from_list(pairs(Es)), R2};
d(<<$R, R/binary>>) ->
    {[M, N, E | Fs], R2} = args(R),
    {records:create(M, N, pairs(Fs), #{is_exported => E}), R2};
d(<<$B, R/binary>>) ->
    {N, <<$:, R2/binary>>} = word(R, "0123456789"),
    {W, R3} = word(R2, ?HEX),
    Bits = binary_to_integer(N),
    <<B:Bits/bits, _/bits>> = binary:decode_hex(W),
    {B, R3}.

pairs([K, V | T]) -> [{K, V} | pairs(T)];
pairs([]) -> [].

args(<<$(, $), R/binary>>) -> {[], R};
args(<<$(, R/binary>>) -> args1(R, []).
args1(S, Acc) ->
    {T, R} = d(S),
    case R of
        <<$,, R2/binary>> -> args1(R2, [T | Acc]);
        <<$), R2/binary>> -> {lists:reverse([T | Acc]), R2}
    end.
