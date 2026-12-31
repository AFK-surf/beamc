-module(sfgc).
-export([main/0]).
%% Relocated on nested binaries: roots that are conses / tuples / maps holding binaries (heap
%% binaries, ProcBins, sub-binaries of both, non-byte bitstrings) at any depth, live across
%% collections (erlang:garbage_collect/0 and allocation pressure, twice, meant to reach the old
%% generation). Each value's rendering (`fp/1`, built from the value itself: no addresses) and
%% its external term format are taken before and compared after; `gcrun.sh` also compares the
%% printed lines with OTP's.
main() ->
    Big = list_to_binary(dup(200, $p)),
    Heap = list_to_binary("hello world"),
    <<_:8, SubH:3/binary, _/binary>> = Heap,
    <<_:16, SubP:50/binary, _/binary>> = Big,
    <<_:3, Bits:13/bitstring, _/bitstring>> = Big,
    Cases = [{list_heap, [Heap]},
             {tuple_heap, {ok, list_to_binary("x")}},
             {list_sub_heap, [SubH]},
             {list_sub_proc, [a, SubP | SubP]},
             {tuple_proc, {big, Big, Big}},
             {deep, [[{a, [SubP, {Heap}]}], {[SubH, [Big]]}]},
             {map_bin, #{k => SubH, Big => [Heap]}},
             {bits, [<<1:3>>, {<<5:7>>}, Bits]}],
    Before = [{N, fp(V), term_to_binary(V)} || {N, V} <- Cases],
    C1 = churn(4),
    erlang:garbage_collect(),
    C2 = churn(4),
    erlang:garbage_collect(),
    After = [{N, fp(V), term_to_binary(V)} || {N, V} <- Cases],
    report(Before, After),
    erlang:display({churn, C1 + C2}),
    ok.

report([], []) -> ok;
report([{N, F0, E0} | Bs], [{N, F1, E1} | As]) ->
    erlang:display({N, F0 =:= F1, E0 =:= E1, F1}),
    report(Bs, As).

%% A rendering of the value from its contents only: bit size and bytes of every binary.
fp(B) when is_bitstring(B) -> {bin, bit_size(B), bytes(B)};
fp([H | T]) -> {cons, fp(H), fp(T)};
fp(T) when is_tuple(T) -> {tuple, fp(tuple_to_list(T))};
fp(M) when is_map(M) -> {map, fp(maps_sorted(M))};
fp(X) -> X.

bytes(B) when is_binary(B) -> binary_to_list(B);
bytes(B) ->
    Pad = 8 - bit_size(B) rem 8,
    binary_to_list(<<B/bitstring, 0:Pad>>).

maps_sorted(M) -> sort([{fp(K), fp(V)} || {K, V} <- maps:to_list(M)]).

sort([]) -> [];
sort([P | Rest]) -> sort([X || X <- Rest, X < P]) ++ [P] ++ sort([X || X <- Rest, X >= P]).

dup(0, _) -> [];
dup(N, X) -> [X | dup(N - 1, X)].

%% Allocation pressure: build and drop lists, so collections run with the cases live.
churn(0) -> 0;
churn(N) -> length(dup(200000, N)) + churn(N - 1).
