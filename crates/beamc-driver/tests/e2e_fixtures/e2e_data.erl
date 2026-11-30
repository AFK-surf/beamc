-module(e2e_data).
-export([main/0]).

main() ->
    erlang:display(data_ops:tuple_ok(41)),
    erlang:display(data_ops:list_sum(lists:seq(1, 100))),
    M1 = data_ops:map_inc(#{a => 1}, a),
    erlang:display(M1),
    erlang:display(data_ops:map_inc(M1, b)),
    erlang:display(data_ops:bin_u32_sum(<<1:32/little, 2:32/little, 1000000:32/little>>)),
    erlang:display(data_ops:try_div(7, 2)),
    erlang:display(data_ops:try_div(7, 0)),
    %% GC stress: a 300k-element list built and consumed by compiled code (many minor and
    %% major collections driven by the compiled stack maps).
    Big = lists:seq(1, 300000),
    erlang:display(data_ops:list_sum(Big)),
    erlang:display(length(lists:reverse(Big))),
    erlang:display(data_ops:list_sum(lists:map(fun(X) -> X * 2 end, Big))),
    erlang:display(lists:sum([data_ops:bin_u32_sum(<<N:32/little>>) || N <- lists:seq(1, 1000)])),
    done.
