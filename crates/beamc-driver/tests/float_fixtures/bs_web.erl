%% Track 9A regression: a match-context web marked escaping (`bad`) before a later union
%% with another context value must stay escaping (`lower_rt::bs_webs` / `uf_union`);
%% otherwise its raw bit offset reaches `bs_start_match` as a Term (`{badmatch, ...}` or a
%% silently failing guard), as in cowlib's `cow_http` / `cow_cookie` and Elixir `URI`.
-module(bs_web).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

main() ->
    out([v2(?MODULE:id(B)) || B <- [<<>>, <<"a">>, <<"ab+">>, <<"ba+ab">>]]),
    out([try_any(fun() -> v2(?MODULE:id(B)) end) || B <- [<<"x">>, <<"ab-">>, <<1:3>>]]),
    out([c2(?MODULE:id(B), <<>>) || B <- [<<>>, <<"abc">>, <<1, 2, 3, 4, 5>>]]),
    out([v3(?MODULE:id(B), 0) || B <- [<<>>, <<"aa">>, <<"a+b+">>, <<"a b">>]]),
    ok.

v2(<<C, R/bits>>) when (C =:= $a) or (C =:= $b) or (C =:= $+) -> v2(R);
v2(<<>>) -> ok.

c2(<<C, R/binary>>, Acc) -> c2(R, <<Acc/binary, C>>);
c2(<<>>, Acc) -> byte_size(Acc).

v3(<<$\s, _/bits>>, N) -> {space, N};
v3(<<C, R/bits>>, N) when C =:= $a; C =:= $b -> v3(R, N + 1);
v3(<<$+, R/bits>>, N) -> v3(R, N + 10);
v3(<<>>, N) -> N.

try_any(F) ->
    try F() of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end.

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt([]) -> "[]";
fmt(L) when is_list(L) -> ["[", join(L), "]"];
fmt(_) -> "?".

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
