-module(ibev).
-export([main/1, enc/1]).
%% Reads {Op, Args} terms, prints "V <term>" or "X <class> <reason>" per line, terms in sfterm syntax.
main([F]) -> {ok, Ts} = file:consult(F), [io:put_chars([r(O, A), $\n]) || {O, A} <- Ts].
r(O, A) ->
    {M, N} = case O of sqrt -> {math, sqrt}; _ -> {erlang, O} end,
    try apply(M, N, [val(X) || X <- A]) of V -> ["V ", encv(V)]
    catch C:R -> ["X ", atom_to_list(C), " ", enc(R)] end.
%% An integer of more than 100000 bits: "I~[-]<bits>:<low 64 bits>:<top 64 bits>" (spec_fuzz
%% renders it the same way; decimal is too slow for the ~4 Mbit results of bsl).
encv(I) when is_integer(I), abs(I) bsr 100000 =/= 0 ->
    A = abs(I), L = bitlen(A, 0),
    ["I~", [$- || I < 0], integer_to_list(L), ":", h64(A band (1 bsl 64 - 1)), ":", h64(A bsr (L - 64))];
encv(V) -> enc(V).
bitlen(0, L) -> L;
bitlen(A, L) when A bsr 4096 =/= 0 -> bitlen(A bsr 4096, L + 4096);
bitlen(A, L) -> bitlen(A bsr 1, L + 1).
h64(X) -> io_lib:format("~16.16.0b", [X]).
hex(B) -> [io_lib:format("~2.16.0b", [X]) || <<X>> <= B].
%% `{'2^', K, D}` stands for the argument 2^K + D, in term syntax "P<K>:<D>": an integer near the size
%% limit, too long to write in decimal. 2^K itself may be past the limit when D < 0.
val({'2^', K, D}) when D < 0 -> H = 1 bsl (K - 1), H + D + H;
val({'2^', K, D}) -> (1 bsl K) + D;
val(X) -> X.
enc({'2^', K, D}) -> ["P", integer_to_list(K), ":", integer_to_list(D)];
enc(I) when is_integer(I) -> ["I", integer_to_list(I)];
enc(F) when is_float(F) -> ["F", hex(<<F/float>>)];
enc(A) when is_atom(A) -> ["A", hex(atom_to_binary(A, utf8))];
enc([]) -> "N";
enc([H | T]) -> ["L(", enc(H), ",", enc(T), ")"];
enc(T) when is_tuple(T) -> ["T(", lists:join(",", [enc(X) || X <- tuple_to_list(T)]), ")"];
enc(M) when is_map(M) -> ["M(", lists:join(",", [[enc(K), ",", enc(V)] || {K, V} <- maps:to_list(M)]), ")"];
enc(B) when is_bitstring(B) ->
    N = bit_size(B), P = (8 - N rem 8) rem 8,
    ["B", integer_to_list(N), ":", hex(<<B/bitstring, 0:P>>)].
