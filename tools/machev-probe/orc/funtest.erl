-module(funtest).
-export([mk/1, main/0]).
mk(Y) -> fun(X) -> X + Y end.
try_call(Name, F) ->
    [begin
         R = try {ok, Call()} catch C:E:S -> {C, E, case S of [Top | _] -> Top; [] -> none end} end,
         io:format("~s ~s: ~p~n", [Name, How, R])
     end || {How, Call} <- [{"F(1)", fun() -> F(1) end}, {"apply(F,[1])", fun() -> apply(F, [1]) end}]].
patch(B, What) ->
    <<131, 112, Size:32, Arity:8, Uniq:16/binary, Index:32, NumFree:32, Rest/binary>> = B,
    case What of
        uniq -> <<131, 112, Size:32, Arity:8, (crypto_flip(Uniq))/binary, Index:32, NumFree:32, Rest/binary>>;
        module -> <<131, 112, Size:32, Arity:8, Uniq/binary, Index:32, NumFree:32, (binary:replace(Rest, <<"funtest">>, <<"funtesx">>))/binary>>;
        numfree_more -> <<131, 112, (Size + 2):32, Arity:8, Uniq/binary, Index:32, (NumFree + 1):32, Rest/binary, 97, 5>>;
        numfree_less -> <<131, 112, (Size - 2):32, Arity:8, Uniq/binary, Index:32, (NumFree - 1):32, (binary:part(Rest, 0, byte_size(Rest) - 2))/binary>>
    end.
crypto_flip(<<A, R/binary>>) -> <<(A bxor 16#FF), R/binary>>.
main() ->
    F0 = mk(10),
    B = term_to_binary(F0),
    io:format("orig ~p~n", [F0]),
    try_call("orig", F0),
    [begin
         R = try binary_to_term(patch(B, W)) of F -> io:format("~p decoded ~p~n", [W, F]), try_call(atom_to_list(W), F)
             catch C:E -> io:format("~p binary_to_term ~p:~p~n", [W, C, E]) end,
         R
     end || W <- [uniq, module, numfree_more, numfree_less]],
    ok.
