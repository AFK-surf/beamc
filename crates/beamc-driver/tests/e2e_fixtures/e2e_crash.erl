-module(e2e_crash).
-export([main/0]).

main() ->
    erlang:display(before),
    arith:fib(a).
