%% Integers past OTP's BIG_ARITY_MAX (65535 64-bit digits) against OTP 29: every operation
%% whose integer result would need more digits raises `system_limit` (`+ - * bsl bnot band
%% bor bxor`, `binary_to_integer`, with OTP's order of text checks; `list_to_integer` is in
%% `big_limit_list`),
%% `binary_to_term` of a larger bignum is `badarg`, so are `erlang:convert_time_unit/3` and
%% `erlang:time_offset/1` when the product they compute is past it, and results of exactly
%% 65535 digits stay valid. Text of that many digits is not parsed here (too slow to be worth
%% it): leading zeros stand for text that fits. Values go through `id/1` so that the compiler
%% cannot fold them. Results print as their sign and byte count.
-module(big_limit).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

-define(W, (64 * 65535)).

main() ->
    W = ?W,
    Max = ((id(1) bsl (W - 1)) - 1) * 2 + 1,
    Half = id(1) bsl (W div 2),
    Low = id(1) bsl (W - 65),
    out([r(fun() -> id(1) bsl (W - 1) end),
         r(fun() -> id(1) bsl W end),
         r(fun() -> id(1) bsl (1 bsl 26 + 1) end),
         r(fun() -> id(0) bsl (1 bsl 40) end),
         r(fun() -> id(1) bsl (1 bsl 80) end),
         r(fun() -> Max bsr id(-1) end),
         r(fun() -> (Max bsr 1) bsl id(1) end),
         r(fun() -> id(-1) bsl (W - 1) end),
         r(fun() -> erlang:'bsl'(id(3), W - 1) end)]),
    out([r(fun() -> Max + id(1) end),
         r(fun() -> -Max - id(1) end),
         r(fun() -> Max - id(1) end),
         r(fun() -> Max + id(-Max) end),
         r(fun() -> erlang:'+'(Max, id(1)) end),
         r(fun() -> erlang:'-'(id(-Max), 1) end)]),
    out([r(fun() -> Max * id(2) end),
         r(fun() -> (Max bsr 1) * id(2) end),
         r(fun() -> Low * id(1 bsl 65) end),
         r(fun() -> Low * id(1 bsl 64) end),
         r(fun() -> Max * id(Max) end),
         r(fun() -> Max * id(-1) end),
         r(fun() -> erlang:'*'(Max, id(3)) end)]),
    out([r(fun() -> bnot id(Max) end),
         r(fun() -> bnot id(-Max) end),
         r(fun() -> Max bxor id(-1) end),
         r(fun() -> Max bor id(-Max) end),
         r(fun() -> (-Max) band id(-Max) end),
         r(fun() -> Max band id(-1) end)]),
    D = fun(Len, C) -> binary:copy(<<C>>, Len) end,
    Z = D(W div 4, $0),
    out([r(fun() -> binary_to_integer(<<"1", Z/binary>>, 16) end),
         r(fun() -> binary_to_integer(<<"1", Z/binary, "x">>, 16) end),
         r(fun() -> binary_to_integer(<<"-1", Z/binary>>, 16) end),
         r(fun() -> binary_to_integer(<<Z/binary, "1">>, 16) end),
         r(fun() -> binary_to_integer(<<"1", Z/binary, Z/binary>>, 16) end)]),
    Ext = term_to_binary(Max),
    <<131, 111, N:32, S, Digits/binary>> = Ext,
    out([r(fun() -> binary_to_term(Ext) end),
         r(fun() -> binary_to_term(<<131, 111, (N + 1):32, S, Digits/binary, 0>>) end),
         r(fun() -> binary_to_term(<<131, 111, (N + 1):32, S, 0:(8 * N), 1>>) end)]),
    out([r(fun() -> case id(<<0:W, 5:8>>) of <<X:(W + 8)>> -> X; _ -> nomatch end end),
         r(fun() -> case id(<<1:1, 0:(W - 1)>>) of <<X:W/signed>> -> X; _ -> nomatch end end),
         r(fun() -> erlang:convert_time_unit(Max, second, nanosecond) end),
         r(fun() -> abs(id(-Max)) end),
         r(fun() -> -id(-Max) end)]),
    out([r(fun() -> erlang:time_offset(Max) end),
         r(fun() -> is_integer(erlang:time_offset(Half)) end),
         r(fun() -> erlang:monotonic_time(Max) end),
         r(fun() -> erlang:convert_time_unit(Max, 1, Max) end),
         r(fun() -> erlang:convert_time_unit(Max, Max, 2) end),
         r(fun() -> erlang:convert_time_unit(Max, 2, 1) end),
         r(fun() -> erlang:convert_time_unit(Max, 2, 2) end),
         r(fun() -> erlang:convert_time_unit(-Max, 1, 1) end),
         r(fun() -> erlang:convert_time_unit(-Max, 2, 1) end)]),
    %% OTP's text size limits come before the digits are checked: past 1262611 digits in a
    %% base of 10 or more, or 4194304 in any, a text is `system_limit` whatever it holds.
    out([r(fun() -> binary_to_integer(<<"1", (D(1262611, $x))/binary>>) end),
         r(fun() -> binary_to_integer(<<"1", (D(1262610, $x))/binary>>) end),
         r(fun() -> binary_to_integer(<<"-0001", (D(1262611, $x))/binary>>) end),
         r(fun() -> binary_to_integer(<<"1", (D(1262611, 255))/binary>>) end),
         r(fun() -> binary_to_integer(<<"1", (D(1262611, $x))/binary>>, 9) end),
         r(fun() -> binary_to_integer(<<"1", (D(4194304, $x))/binary>>, 2) end),
         r(fun() -> binary_to_integer(<<"1", (D(4194303, $x))/binary>>, 2) end),
         r(fun() -> binary_to_integer(<<"1", (D(1262593, $0))/binary>>) end),
         r(fun() -> binary_to_integer(<<"1", (D(811277, $0))/binary>>, 36) end)]).

r(F) ->
    try F() of
        V when is_integer(V), V < 0 -> {ok, neg, byte_size(binary:encode_unsigned(-V))};
        V when is_integer(V) -> {ok, pos, byte_size(binary:encode_unsigned(V))};
        V -> {ok, V}
    catch
        C:E -> {C, E}
    end.

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt(L) when is_list(L) -> ["[", join(L), "]"].

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
