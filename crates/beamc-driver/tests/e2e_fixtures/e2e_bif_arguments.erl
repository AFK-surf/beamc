%% BIFs without side effects at the edges of their arguments, and how `erlang:display/1` writes terms.
%% The expected output is OTP 29.1.2's.
-module(e2e_bif_arguments).
-export([main/0]).

r(F) -> try F() catch C:X -> {C, X} end.

row(Name, Rs) -> erlang:display({Name, Rs}).

%% Through a variable, so that the compiler does not see the arguments.
call(M, F, As) -> r(fun() -> apply(M, F, As) end).

main() ->
    S = <<"abcab">>,
    row(split_binary, [r(fun() -> split_binary(B, N) end) || B <- [<<"ab", 5:4>>, <<1:3>>, <<0:9, "xyz", 3:3>>], N <- [0, 1, 2, 3, 4, 5, -1]]),
    row(split, [r(fun() -> binary:split(S, <<"b">>, O) end)
                || O <- [[global], [trim, {scope, {2, 3}}], [{insert_replaced, 1}], [global | foo], [{scope, {9, 9}}]]]),
    row(replace, [r(fun() -> binary:replace(S, <<"b">>, <<"X">>, O) end)
                  || O <- [[global], [{insert_replaced, [1, 0]}], [trim], [global, trim_all], [{scope, {2, 3}}], [global | foo]]]),
    row(match, [r(fun() -> binary:match(S, <<"b">>, O) end) || O <- [[], [{scope, {5, -3}}], [global], [trim], [{insert_replaced, 1}], foo, [{scope, {2, 3}} | foo]]]),
    row(matches, [r(fun() -> binary:matches(S, <<"b">>, O) end) || O <- [[], [global]]]),
    row(is_function, [r(fun() -> is_function(F, A) end)
                      || F <- [fun lists:append/1, fun() -> S end, x],
                         A <- [0, 1, 1 bsl 32, (1 bsl 32) + 1, 1 bsl 70, -1, -(1 bsl 70), 1.0]]),
    row(is_function_guard, [if is_function(F, A) -> yes; true -> no end
                            || F <- [fun lists:append/1, fun() -> S end], A <- [0, 1, 1 bsl 32, (1 bsl 32) + 1, -1]]),
    %% With the arity known to be a non-negative integer the compiler emits `is_function2`, not the guard BIF.
    row(is_function2, [if is_integer(A), A >= 0, is_function(F, A) -> yes; true -> no end
                       || F <- [fun lists:append/1, fun() -> S end, fun(X) -> [X | S] end],
                          A <- [0, 1, 1 bsl 32, (1 bsl 32) + 1, 1 bsl 70, -1]]),
    row(is_record_3, [call(erlang, is_record, [T, G, N])
                      || T <- [{a, 1}, {b, 1}, x], {G, N} <- [{a, 2}, {a, 1}, {a, -1}, {a, b}, {a, 1 bsl 70}, {a, 2.0}, {1, 2}]]),
    row(is_record_2, [call(erlang, is_record, [T, G]) || T <- [{a, 1}, {}, x, {1}], G <- [a, 1]]),
    row(list_to_binary, [call(erlang, list_to_binary, [X]) || X <- [[], <<"x">>, <<>>, [<<"x">>, 1 | <<"y">>], <<1:1>>]]
        ++ [r(fun() -> list_to_binary(X) end) || X <- [<<"x">>, "x"]]
        ++ [r(fun() -> iolist_to_binary(X) end) || X <- [<<"x">>, "x"]]),
    row(keyfind, [call(lists, F, [K, 1, L])
                  || F <- [keyfind, keymember, keysearch], K <- [a, z], L <- [[{a, 1} | foo], [{b, 1}, x], foo]]),
    row(adler32_combine, [erlang:adler32_combine(A, 1, N) || A <- [0, 1, 16#ffffffff], N <- [0, 1]]),
    row(referenced_byte_size, [binary:referenced_byte_size(X) || X <- [<<>>, <<1:1>>, <<1:9>>, <<"abc">>]]),
    <<Sign:1, _/bits>> = <<(math:erf(-0.0))/float>>,
    row(erf, [Sign | [abs(math:F(X) / Y - 1) < 1.0e-13
                      || {F, X, Y} <- [{erf, 0.5, 0.5204998778130465}, {erf, -3, -0.9999779095030014},
                                       {erfc, 0.5, 0.4795001221869535}, {erfc, 3, 2.209049699858544e-5},
                                       {erfc, 10, 2.088487583762545e-45}, {erfc, -3, 1.9999779095030014}]]]),
    row(display, ['end', 'bnot', 'maybe', a_b, 'a@b', 'A', '', 'a b', '\t\r\n\0\e', 'it\'s', 'a\\b', 'aé', 'é', 'aĀ']),
    row(display, ["a\tb", "a\nb", "a\"b", "a\\b", [$a, 11], [$a, 256], [$a, 127], "ab" ++ c, ["ab" | c]]),
    ok.
