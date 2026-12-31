-module(dead_binaries).
-export([main/0, id/1]).

%% A loop whose compiled code allocates nothing itself (its accumulator is never read, so the
%% compiler drops it) builds a 1 MiB binary per iteration and drops it: 200 MiB in all, in
%% one scheduling slice (the count goes through `id/1` so that the compiler cannot specialize
%% the loop on it). Once the binaries pass the virtual binary heap, the next
%% construction collects them, as OTP's `test_bin_vheap` does.
%%
%% The loop must collect while it runs (and on Wasm finish within the default 128 MiB linear
%% memory); before, nothing collected until the slice ended. `Keep`, a heap list live across
%% every construction (natively the compiler may hold it in a callee-saved register there),
%% is read back after each one and checked whole at the end: the collections move it.
main() ->
    {Before, _, _} = erlang:statistics(garbage_collection),
    Keep = seq(?MODULE:id(100), []),
    Keep = loop(?MODULE:id(200), Keep, []),
    {After, _, _} = erlang:statistics(garbage_collection),
    5050 = sum(Keep, 0),
    case After - Before of
        N when N > 1 -> erlang:display(ok);
        N -> erlang:error({no_collection_while_building, N})
    end.

id(X) -> X.

seq(0, L) -> L;
seq(N, L) -> seq(N - 1, [N | L]).

sum([], S) -> S;
sum([X | T], S) -> sum(T, S + X).

loop(0, Keep, _) -> Keep;
loop(N, Keep, Acc) ->
    B = <<N:32, 0:8388576>>,
    [1, 2, 3 | _] = Keep,
    loop(N - 1, Keep, [B | Acc]).
