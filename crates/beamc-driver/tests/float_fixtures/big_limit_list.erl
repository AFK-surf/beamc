%% `list_to_integer/1,2` at OTP 29's integer size limit (see `big_limit`): texts of a million
%% characters or more as lists, in OTP's order of checks. A list is read as a small first: a
%% non-digit among its first `digits_per_small + 1` digits (18 in base 10) is `badarg` whatever
%% follows; after them the text is checked as a binary is (size limits, then digits, then the
%% integer's own limit). Kept apart from `big_limit` because the lists need more memory than
%% the Wasm test hosts give.
-module(big_limit_list).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

main() ->
    H = lists:duplicate(64 * 65535 div 4, $0),
    out([r(fun() -> list_to_integer([$1 | H], 16) end),
         r(fun() -> list_to_integer([$1 | H] ++ "x", 16) end),
         r(fun() -> list_to_integer([$1 | H] ++ [$0 | foo], 16) end),
         r(fun() -> list_to_integer([$- | H] ++ "1", 16) end)]),
    T = id(lists:duplicate(1262611, $0)),
    out([r(fun() -> list_to_integer("1x" ++ T) end),
         r(fun() -> list_to_integer(lists:duplicate(17, $1) ++ "x" ++ T) end),
         r(fun() -> list_to_integer(lists:duplicate(18, $1) ++ "x" ++ T) end),
         r(fun() -> list_to_integer(lists:duplicate(18, $1) ++ [256 | T]) end),
         r(fun() -> list_to_integer([$1 | T]) end),
         r(fun() -> list_to_integer([$+, $1 | T], 36) end)]),
    %% The first digits are counted after the leading zeros.
    Z = lists:duplicate(20, $0),
    out([r(fun() -> list_to_integer(Z ++ "1x" ++ T) end),
         r(fun() -> list_to_integer(Z ++ lists:duplicate(17, $1) ++ "x" ++ T) end),
         r(fun() -> list_to_integer(Z ++ lists:duplicate(18, $1) ++ "x" ++ T) end),
         r(fun() -> list_to_integer("-0" ++ lists:duplicate(18, $1) ++ "x" ++ T) end)]).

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
