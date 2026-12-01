-module(system_monitor).
-export([main/0]).

main() ->
    undefined = erlang:system_monitor(),
    Parent = self(),
    Options = [{large_heap, 1}, {long_message_queue, {0, 2}}],
    undefined = erlang:system_monitor(Parent, Options),
    {Parent, Active} = erlang:system_monitor(),
    true = lists:member({large_heap, 16384}, Active),
    true = lists:member({long_message_queue, {0, 2}}, Active),
    ok = try erlang:system_monitor(Parent, [{long_message_queue, {2, 2}}]) of
        _ -> unexpected_success
    catch
        error:badarg -> ok
    end,
    {Parent, Active} = erlang:system_monitor(),
    Worker = spawn_opt(fun() ->
        Parent ! ready,
        receive go ->
            receive first ->
                receive second -> ok end
            end
        end
    end, [{min_heap_size, 20000}]),
    receive ready -> ok after 3000 -> erlang:error(worker_not_ready) end,
    true = erlang:garbage_collect(Worker),
    receive
        {monitor, Worker, large_heap, Details} ->
            {heap_block_size, Words} = lists:keyfind(heap_block_size, 1, Details),
            true = Words >= 20000
    after 3000 -> erlang:error(no_heap_event)
    end,
    Worker ! first,
    Worker ! second,
    await_queue(Worker, true),
    Worker ! go,
    await_queue(Worker, false),
    {Parent, Active} = erlang:system_monitor(undefined),
    undefined = erlang:system_monitor(),
    {Other, Ref} = spawn_monitor(fun() ->
        receive stop -> ok end
    end),
    undefined = erlang:system_monitor({Other, [busy_port, busy_dist_port]}),
    {Other, [busy_dist_port, busy_port]} = erlang:system_monitor(),
    Other ! stop,
    receive
        {'DOWN', Ref, process, Other, normal} -> ok
    after 3000 -> erlang:error(no_down)
    end,
    undefined = erlang:system_monitor(),
    erlang:display(ok).

await_queue(Pid, IsLong) ->
    receive
        {monitor, Pid, long_message_queue, IsLong} -> ok
    after 3000 -> erlang:error({no_queue_event, IsLong})
    end.
