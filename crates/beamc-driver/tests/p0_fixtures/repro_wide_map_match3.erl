%% A map pattern with 35 keys compiles to one get_map_elements with 35 keys, which
%% lower_rt::split_wide_ops splits into three chunks (15 + 15 + 5 keys; CTX_X_REG_COUNT = 16).
%% The second clause is the failure edge: a map missing one key must fall through without
%% binding any variable, whether the missing key is in the first (k35), the middle (k20) or the
%% last (k1) chunk (OTP 29 orders the keys k9 … k28 | k27 … k14 | k13 … k1).
%% Every round allocates and collects, so the chunks run under GC pressure with the extracted
%% values live across safepoints.
-module(repro_wide_map_match3).
-export([main/0]).

sum(#{k1 := V1, k2 := V2, k3 := V3, k4 := V4, k5 := V5, k6 := V6, k7 := V7, k8 := V8, k9 := V9, k10 := V10, k11 := V11, k12 := V12, k13 := V13, k14 := V14, k15 := V15, k16 := V16, k17 := V17, k18 := V18, k19 := V19, k20 := V20, k21 := V21, k22 := V22, k23 := V23, k24 := V24, k25 := V25, k26 := V26, k27 := V27, k28 := V28, k29 := V29, k30 := V30, k31 := V31, k32 := V32, k33 := V33, k34 := V34, k35 := V35}) ->
    Garbage = seq(1, 200),
    erlang:garbage_collect(),
    {V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17 + V18 + V19 + V20 + V21 + V22 + V23 + V24 + V25 + V26 + V27 + V28 + V29 + V30 + V31 + V32 + V33 + V34 + V35, length(Garbage)};
sum(M) when is_map(M) ->
    {missing, map_size(M)}.

seq(I, N) when I > N -> [];
seq(I, N) -> [I | seq(I + 1, N)].

full(N) -> maps:from_list([{list_to_atom("k" ++ integer_to_list(I)), I * N} || I <- seq(1, 35)]).

loop(0, Acc) -> Acc;
loop(N, Acc) ->
    M = full(N),
    {S, 200} = sum(M),
    {missing, 34} = sum(maps:remove(k1, M)),
    {missing, 34} = sum(maps:remove(k20, M)),
    {missing, 34} = sum(maps:remove(k35, M)),
    loop(N - 1, Acc + S).

main() ->
    erlang:display(loop(300, 0)).
