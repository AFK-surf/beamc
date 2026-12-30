-module(e2e_map_loop_gc).
-export([main/0]).

%% A loop whose compiled code allocates nothing itself: every word of garbage comes
%% from the runtime's map updates. The heap must still be collected while it runs
%% (each update leaves a few dozen words of garbage, ~18M words in all).
main() ->
    M0 = build(0, #{}),
    {Gcs0, _, _} = erlang:statistics(garbage_collection),
    M = bump(400000, 0, M0),
    {Gcs1, _, _} = erlang:statistics(garbage_collection),
    erlang:display(map_get(0, M) + map_get(4095, M)),
    erlang:display(Gcs1 - Gcs0 >= 20).

build(4096, M) -> M;
build(K, M) -> build(K + 1, M#{K => 0}).

bump(0, _K, M) -> M;
bump(N, K, M) ->
    #{K := C} = M,
    bump(N - 1, (K + 1) band 4095, M#{K := C + 1}).
