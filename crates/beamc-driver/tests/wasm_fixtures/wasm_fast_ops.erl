-module(wasm_fast_ops).
-export([main/0, decode/2, predicates/1, compare/2]).

main() ->
    Payload = <<16#fe, 16#34, 16#12, 16#ff, 16#ff, 16#ff, 16#fd>>,
    erlang:display(decode(aligned, Payload)),
    erlang:display(decode(unaligned, <<1:1, Payload/binary>>)),
    erlang:display(decode(aligned, <<16#fe, 16#34>>)),
    <<_:1, Unaligned:8/bitstring, Bits:3/bitstring>> = <<0:1, 16#ff, 5:3>>,
    Refc = binary:copy(<<16#ff>>, 256),
    erlang:display([predicates(X) || X <- [<<>>, <<1>>, <<5:3>>, Unaligned, Bits, Refc, [], {}]]),
    erlang:display([compare(A, B) || {A, B} <-
        [{-4, 2}, {2, -4}, {2, 2}, {2, 2.0}, {1, 1 bsl 70}, {ok, ok}]]).

decode(aligned, <<A:8/signed, B:16/little, C:32/signed>>) -> {A, B, C};
decode(unaligned, <<_:1, A:8/signed, B:16/little, C:32/signed>>) -> {A, B, C};
decode(_, _) -> nomatch.

predicates(X) -> {is_binary(X), is_bitstring(X)}.
compare(A, B) -> {A < B, A >= B, A == B, A /= B, A =:= B, A =/= B}.
