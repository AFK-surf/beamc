%% A map pattern with 20 keys compiles to one get_map_elements with 20 keys, which
%% lower_rt::split_wide_ops splits into chunks (CTX_X_REG_COUNT = 16). The second clause is the
%% failure edge: a map missing one key must fall through without binding any variable, also when
%% the missing key is in the last chunk. Every round allocates and collects, so the chunks run
%% under GC pressure with the extracted values live across safepoints.
-module(repro_wide_map_match).
-export([main/0]).

sum(#{k1 := V1, k2 := V2, k3 := V3, k4 := V4, k5 := V5, k6 := V6, k7 := V7, k8 := V8, k9 := V9, k10 := V10, k11 := V11, k12 := V12, k13 := V13, k14 := V14, k15 := V15, k16 := V16, k17 := V17, k18 := V18, k19 := V19, k20 := V20}) ->
    Garbage = seq(1, 200),
    erlang:garbage_collect(),
    {V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17 + V18 + V19 + V20, length(Garbage)};
sum(M) when is_map(M) ->
    {missing, map_size(M)}.

seq(I, N) when I > N -> [];
seq(I, N) -> [I | seq(I + 1, N)].

full(N) -> maps:from_list([{list_to_atom("k" ++ integer_to_list(I)), I * N} || I <- seq(1, 20)]).

loop(0, Acc) -> Acc;
loop(N, Acc) ->
    M = full(N),
    {S, 200} = sum(M),
    {missing, 19} = sum(maps:remove(k20, M)),
    {missing, 19} = sum(maps:remove(k1, M)),
    {missing, 19} = sum(maps:remove(k16, M)),
    loop(N - 1, Acc + S).

main() ->
    erlang:display(loop(300, 0)).
