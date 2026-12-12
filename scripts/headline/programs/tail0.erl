%% A pure function: a self tail-recursive sum (clause match on 0, integer arithmetic).
-module(tail0).
-export([main/0]).
main() -> erlang:display(f(10, 0)).
f(0, Acc) -> Acc;
f(N, Acc) -> f(N - 1, Acc + N).
