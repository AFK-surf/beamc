-module(wasm_fast_ops).
-export([main/0, decode/2, predicates/1, compare/2, sizes/1, shifts/2, scalars/4]).

main() ->
    Payload = <<16#fe, 16#34, 16#12, 16#ff, 16#ff, 16#ff, 16#fd>>,
    erlang:display(decode(aligned, Payload)),
    erlang:display(decode(unaligned, <<1:1, Payload/binary>>)),
    erlang:display(decode(aligned, <<16#fe, 16#34>>)),
    <<_:1, Unaligned:8/bitstring, Bits:3/bitstring>> = <<0:1, 16#ff, 5:3>>,
    Refc = binary:copy(<<16#ff>>, 256),
    erlang:display([predicates(X) || X <- [<<>>, <<1>>, <<5:3>>, Unaligned, Bits, Refc, [], {}]]),
    erlang:display([compare(A, B) || {A, B} <-
        [{-4, 2}, {2, -4}, {2, 2}, {2, 2.0}, {1, 1 bsl 70}, {ok, ok}]]),
    erlang:display([sizes(B) || B <- [<<>>, <<1>>, Unaligned, Bits, Refc]]),
    erlang:display([shifts(A, S) || {A, S} <- [
        {-1, 59}, {1, 59}, {3, 63}, {-3, 64}, {7, -6}, {-7, -6},
        {1 bsl 69, 2}, {-8, -1}]]),
    erlang:display([{-1 bsr (1 bsl 65)}, {1 bsr (1 bsl 65)}]),
    erlang:display([scalars(A, B, I, T) || {A, B, I, T} <- [
        {2, -5, 2, {first, second}}, {-(1 bsl 59), 2, 1, {yes}},
        {2.0, a, 0, {yes}}, {-9, 7, 1 bsl 34, {no}}, {8, 1, 1, []}]]),
    erlang:display({map_size(#{}), map_size(#{a => 1}), map_size(map(80, #{}))}),
    erlang:display({is_pid(self()), put(fast_ops, 7), get(fast_ops), erase(fast_ops)}).

decode(aligned, <<A:8/signed, B:16/little, C:32/signed>>) -> {A, B, C};
decode(unaligned, <<_:1, A:8/signed, B:16/little, C:32/signed>>) -> {A, B, C};
decode(_, _) -> nomatch.

predicates(X) -> {is_binary(X), is_bitstring(X)}.
compare(A, B) -> {A < B, A >= B, A == B, A /= B, A =:= B, A =/= B}.

sizes(B) -> {byte_size(B), bit_size(B)}.
shifts(A, S) -> {A bsl S, A bsr S}.
scalars(A, B, I, T) ->
    Element = try element(I, T) catch error:badarg -> badarg end,
    {abs(A), min(A, B), max(A, B), not is_atom(A), Element}.

map(0, M) -> M;
map(N, M) -> map(N - 1, M#{N => N}).
