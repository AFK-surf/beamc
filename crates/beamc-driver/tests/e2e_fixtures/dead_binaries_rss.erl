-module(dead_binaries_rss).
-export([main/0, id/1]).

%% Builds 1000 refc binaries of 1 MiB that die at once (the compiler drops the unused
%% accumulator), with no other allocation in the loop: only a collection at the binary
%% construction itself frees them before the time slice ends. `L` lives on the heap across
%% every construction, so a collection there must update its root. The bound comes from a
%% remote call so that the loop is not specialized away. The final wait keeps the process
%% alive so the test can read its peak resident set.
main() ->
    N = ?MODULE:id(1000),
    L = [?MODULE:id(a), b, c],
    L = loop(N, [], L),
    [a, b, c] = L,
    receive after 300 -> ok end.

id(X) -> X.

loop(0, _Acc, L) -> L;
loop(N, Acc, L) ->
    B = <<N:32, -1:8388576>>,
    loop(N - 1, [B | Acc], L).
