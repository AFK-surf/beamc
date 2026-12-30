-module(wasm_base_clause).
-export([main/0, reductions/0]).

%% Call sites whose callee has a base clause: one that only tests its
%% arguments and returns a constant, an argument or a field of a tested tuple.
%% Each callee is called both where the base clause applies and where its
%% guard fails. Under reduction stress the remaining budget is often too small
%% for the callee's entry charge, so the call site takes the original call and
%% yields there. reductions/0 reports the same count in the direct and Scheme S
%% tiers, with and without reduction stress.
main() ->
    erlang:display(work()).

reductions() ->
    erlang:display(spent()).

spent() ->
    {reductions, Before} = process_info(self(), reductions),
    _ = work(),
    {reductions, After} = process_info(self(), reductions),
    After - Before.

work() ->
    Tree = tree(12),
    %% A caught exception before each group leaves its class in the process
    %% context. Base-clause hits after it must still return normally.
    {caught(), check(Tree),
     caught(), down(3000),
     caught(), sum(seq(4000, []), 0),
     caught(), fields([{pair, I, I * 2} || I <- seq(2000, [])], 0),
     caught(), kind(0) + kind(1) + kind(2),
     caught(), first({only, 7}) + first(other)}.

caught() ->
    try erlang:error(boom) catch error:boom -> caught end.

seq(0, Acc) -> Acc;
seq(N, Acc) -> seq(N - 1, [N | Acc]).

tree(0) -> nil;
tree(D) -> {tree(D - 1), tree(D - 1)}.

%% A constant on an atom test.
check(nil) -> 0;
check({L, R}) -> 1 + check(L) + check(R).

%% An unboxed integer worker reached through its wrapper.
down(0) -> 0;
down(N) -> 1 + down(N - 1).

%% An argument returned on the empty list.
sum(List, Acc) -> 1 + acc(List, Acc) - 1.

acc([], Acc) -> Acc;
acc([H | T], Acc) -> acc(T, Acc + H).

%% A tuple field read after its arity and tag are tested.
fields([], Acc) -> Acc;
fields([P | T], Acc) -> fields(T, Acc + second(P)).

second({pair, _, B}) -> B;
second(_) -> 0.

%% A switch on the argument.
kind(0) -> 10;
kind(1) -> 20;
kind(N) -> N.

first({only, X}) -> X;
first(_) -> 1.
