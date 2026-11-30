-module(arith).
-export([add/2, fib/1, sum_loop/2, fact/1]).
add(A, B) -> A + B.
fib(0) -> 0;
fib(1) -> 1;
fib(N) when is_integer(N), N > 1 -> fib(N - 1) + fib(N - 2).
sum_loop(0, Acc) -> Acc;
sum_loop(N, Acc) -> sum_loop(N - 1, Acc + N).
fact(N) -> fact(N, 1).
fact(0, Acc) -> Acc;
fact(N, Acc) -> fact(N - 1, Acc * N).
