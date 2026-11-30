%% P0 (Track 7E): `select_val` on an integer just taken by `bs_match` always takes the default
%% branch on beamc (both with and without the oracle). Shape from cowlib 2.22.0
%% `cow_http:validate_scheme1/1`; the same code makes Elixir `URI.decode/1` return its input.
-module(pa_gap_bs_select).
-export([main/0]).
%% (1) bs loop + select_val (failing shape from cowlib cow_http:validate_scheme1/1)
v2(<<C,R/bits>>) when (C =:= $a) or (C =:= $b) or (C =:= $+) -> v2(R);
v2(<<>>) -> ok.
%% (2) same, but only one key (compiler emits is_eq_exact, not select_val)
v1(<<C,R/bits>>) when (C =:= $a) -> v1(R);
v1(<<>>) -> ok.
%% (3) bs loop with select_val over a list-cons argument instead
l2([C|R]) when (C =:= $a) or (C =:= $b) or (C =:= $+) -> l2(R);
l2([]) -> ok.
%% (4) bs loop + select_val, loop body returns a new binary (no match-context reuse)
c2(<<C,R/binary>>, Acc) when (C =:= $a) or (C =:= $b) or (C =:= $+) -> c2(R, <<Acc/binary, C>>);
c2(<<>>, Acc) -> Acc.
t(F) -> try F() of V -> V catch C:R -> {C, R} end.
main() ->
    erlang:display([t(fun() -> v2(B) end) || B <- [<<>>, <<"a">>, <<"ab+">>, <<"x">>]]),
    erlang:display([t(fun() -> v1(B) end) || B <- [<<>>, <<"a">>, <<"aa">>, <<"x">>]]),
    erlang:display([t(fun() -> l2(B) end) || B <- ["", "a", "ab+", "x"]]),
    erlang:display([t(fun() -> c2(B, <<>>) end) || B <- [<<>>, <<"a">>, <<"ab+">>, <<"x">>]]),
    ok.
