-module(wasm_direct_tier).
-export([main/0, reductions/0]).

main() ->
    8386560 = descend(4095),
    dict_ops(12),
    0 = erlang:length([]),
    15 = erlang:length(lists_for_length(15, [])),
    16 = erlang:length(lists_for_length(16, [])),
    try erlang:length(lists_for_length(1, improper)) of
        _ -> erlang:error(expected_badarg)
    catch
        error:badarg -> ok
    end,
    true = erlang:is_process_alive(self()),
    erlang:display(ok).

reductions() ->
    {reductions, Before} = process_info(self(), reductions),
    8386560 = descend(4095),
    dict_ops(12),
    {reductions, After} = process_info(self(), reductions),
    erlang:display(After - Before).

%% Keep each call live until the child returns, so the direct tier reaches
%% its full host stack budget and has to resume the rest of the descent.
descend(0) -> 0;
descend(N) -> N + descend(N - 1).

dict_ops(N) ->
    Key = {key, N},
    undefined = tail_put(Key, {old, N}),
    {old, N} = erlang:get({key, N}),
    {old, N} = erlang:put(Key, {new, N}),
    erlang:garbage_collect(),
    {new, N} = tail_get(Key),
    {new, N} = tail_erase({key, N}),
    undefined = erlang:get(Key),
    ok.

tail_put(Key, Value) -> erlang:put(Key, Value).
tail_get(Key) -> erlang:get(Key).
tail_erase(Key) -> erlang:erase(Key).

lists_for_length(0, Acc) -> Acc;
lists_for_length(N, Acc) -> lists_for_length(N - 1, [N|Acc]).
