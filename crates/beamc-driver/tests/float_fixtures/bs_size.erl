%% Bit syntax sizes and `size/1` against OTP 29: a segment size past the largest small
%% integer or overflowing with its unit is `system_limit`, a negative or non-integer one
%% `badarg`; `size/1` of a bitstring counts whole bytes only; a float segment of no bits
%% matches as 0.0. Values go through `id/1` so that the compiler cannot fold them.
-module(bs_size).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

main() ->
    B = id(<<1, 2, 3>>),
    out([r(fun() -> <<1:(id(S))>> end)
         || S <- [0, 8, 1 bsl 59, 1 bsl 64, -1, -(1 bsl 64), foo, 1.0]]),
    out([r(fun() -> <<1.0:(id(S))/float>> end)
         || S <- [1 bsl 64, 1 bsl 59, -1, 128, 16, 8]]),
    out([r(fun() -> <<B:(id(S))/binary>> end)
         || S <- [1 bsl 64, 1 bsl 59, -1, 2, 4]]),
    out([r(fun() -> <<B:(id(1 bsl 58))/binary-unit:64>> end),
         r(fun() -> <<B:(id(1 bsl 64))/bits>> end),
         %% 2^63 bits: past a signed 64-bit size, though not past an unsigned one.
         r(fun() -> <<1:(id(1 bsl 58))/unit:32>> end),
         r(fun() -> <<1.0:(id(1 bsl 58))/float-unit:32>> end),
         r(fun() -> <<B:(id(1 bsl 58))/binary-unit:32>> end)]),
    out([r(fun() -> size(id(X)) end)
         || X <- [<<0:17>>, <<0:1>>, <<0:8>>, <<0:15>>, <<0:16>>, <<>>, {a, b}, foo]]),
    out([m(id(X), id(S)) || X <- [<<>>, <<1>>, <<1.5/float>>], S <- [0, 8, 16, 64]]),
    out([m0(id(<<>>)), m0(id(<<7>>))]),
    ok.

r(F) ->
    try F() of
        V when is_bitstring(V) -> {ok, bit_size(V)};
        V -> {ok, V}
    catch
        C:E -> {C, E}
    end.

m(B, S) ->
    case B of
        <<F:S/float, R/bits>> -> {F, bit_size(R)};
        _ -> nomatch
    end.

m0(B) ->
    case B of
        <<F:0/float, R/bits>> -> {F, bit_size(R)};
        _ -> nomatch
    end.

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_float(X) -> float_to_list(X, [short]);
fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt(L) when is_list(L) -> ["[", join(L), "]"].

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
