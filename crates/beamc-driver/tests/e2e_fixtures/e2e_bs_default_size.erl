-module(e2e_bs_default_size).
-export([main/0]).

t(F) -> try F() of V -> V catch error:R -> {error, R} end.
build(S, B) -> <<B:S/binary>>.
build_int(S, I) -> <<I:S>>.
whole(B) -> <<B/binary, "!">>.
utf(C) -> <<C/utf8, C/utf16, C/utf32>>.
match(S, B) -> case B of <<X:S/binary, _/binary>> -> {ok, X}; _ -> nomatch end.
match_rest(B) -> case B of <<_:8, R/binary>> -> {ok, R}; _ -> nomatch end.
skip(S, B) -> case B of <<_:S/binary, R/binary>> -> {ok, R}; _ -> nomatch end.

main() ->
    S = id(all),
    U = id(undefined),
    erlang:display(t(fun() -> build(S, <<1, 2>>) end)),
    erlang:display(t(fun() -> build(U, <<1, 2>>) end)),
    erlang:display(t(fun() -> build(2, <<1, 2, 3>>) end)),
    erlang:display(t(fun() -> build_int(S, 1) end)),
    erlang:display(t(fun() -> build_int(U, 1) end)),
    erlang:display(whole(<<"hi">>)),
    erlang:display(utf(16#e9)),
    erlang:display(match(S, <<1, 2, 3>>)),
    erlang:display(match(1, <<1, 2, 3>>)),
    erlang:display(match_rest(<<1, 2, 3>>)),
    erlang:display(skip(S, <<1, 2, 3>>)),
    erlang:display(skip(U, <<1, 2, 3>>)),
    done.

id(X) -> X.
