-module(data_ops).
-export([tuple_ok/1, list_sum/1, map_inc/2, bin_u32_sum/1, try_div/2]).
tuple_ok(X) -> {ok, X + 1}.
list_sum(L) -> list_sum(L, 0).
list_sum([], Acc) -> Acc;
list_sum([H | T], Acc) -> list_sum(T, Acc + H).
map_inc(M, K) ->
    V = maps:get(K, M, 0),
    M#{K => V + 1}.
bin_u32_sum(Bin) -> bin_u32_sum(Bin, 0).
bin_u32_sum(<<X:32/little-unsigned, Rest/binary>>, Acc) ->
    bin_u32_sum(Rest, Acc + X);
bin_u32_sum(<<>>, Acc) -> Acc.
try_div(A, B) ->
    try A div B of
        Q -> {ok, Q}
    catch
        error:badarith -> {error, div_by_zero}
    end.
