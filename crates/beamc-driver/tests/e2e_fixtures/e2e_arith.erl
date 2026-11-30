-module(e2e_arith).
-export([main/0]).

main() ->
    erlang:display(arith:add(40, 2)),
    erlang:display(arith:fib(30)),
    erlang:display(arith:sum_loop(1000000, 0)),
    erlang:display(arith:fact(19)),
    erlang:display(arith:fact(20)),
    erlang:display(arith:fact(21)),
    erlang:display(arith:fact(50)),
    erlang:display(try arith:add(a, 1) catch C1:R1 -> {C1, R1} end),
    erlang:display(try arith:fib(-1) catch C2:R2 -> {C2, R2} end),
    done.
