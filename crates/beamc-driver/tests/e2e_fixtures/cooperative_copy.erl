-module(cooperative_copy).
-export([main/0, copy_sender/1, relay/1, expect_arguments/2, copy_victim/1, send_options_victim/1, timer_victim/1]).

main() ->
    Parent = self(),
    Receiver = spawn(?MODULE, relay, [Parent]),
    true = register(copy_destination, Parent),
    {Sender, Monitor} = spawn_monitor(?MODULE, copy_sender, [Parent]),
    receive {starting, Sender} -> ok after 5000 -> error(sender_start) end,
    true = unregister(copy_destination),
    true = register(copy_destination, Receiver),
    receive {relayed, 80000, 1} -> ok after 5000 -> error(relayed) end,
    receive
        {sender_done, Sender, {kept_live, Keep}} when is_reference(Keep) -> ok
    after 5000 -> error(sender_return)
    end,
    receive {'DOWN', Monitor, process, Sender, normal} -> ok after 5000 -> error(sender_down) end,

    {Victim, VictimMon} = spawn_monitor(?MODULE, copy_victim, [Parent]),
    receive {starting, Victim} -> exit(Victim, kill) after 5000 -> error(victim_start) end,
    receive {'DOWN', VictimMon, process, Victim, killed} -> ok after 5000 -> error(victim_down) end,
    receive killed_payload -> error(partial_publish);
            {killed_payload, _} -> error(published_before_kill)
    after 0 -> ok
    end,

    Alias = alias([priority]),
    self() ! ordinary,
    AliasData = terms(12000, []),
    ok = erlang:send(Alias, {priority_payload, AliasData}, [priority, nosuspend, noconnect]),
    receive {priority_payload, AliasData} -> ok;
            ordinary -> error(priority_order)
    after 5000 -> error(priority_payload)
    end,
    receive ordinary -> ok after 0 -> error(ordinary) end,
    true = unalias(Alias),
    {SendOptionsVictim, SendOptionsMon} = spawn_monitor(?MODULE, send_options_victim, [Parent]),
    receive {starting, SendOptionsVictim} -> exit(SendOptionsVictim, kill)
    after 5000 -> error(send_options_start)
    end,
    receive {'DOWN', SendOptionsMon, process, SendOptionsVictim, killed} -> ok
    after 5000 -> error(send_options_down)
    end,
    receive {cancelled_options_payload, _} -> error(published_send_options_after_kill)
    after 0 -> ok
    end,

    Now = erlang:monotonic_time(millisecond),
    Deadline = erlang:send_after(Now, self(), {absolute_payload, AliasData}, [{abs, true}]),
    true = is_reference(Deadline),
    receive {absolute_payload, AliasData} -> ok after 5000 -> error(absolute_timer_payload) end,
    Timer = erlang:start_timer(0, self(), AliasData, []),
    receive {timeout, Timer, AliasData} -> ok after 5000 -> error(timer_payload) end,

    {TimerVictim, TimerMon} = spawn_monitor(?MODULE, timer_victim, [Parent]),
    receive {starting, TimerVictim} -> exit(TimerVictim, kill)
    after 5000 -> error(timer_start)
    end,
    receive {'DOWN', TimerMon, process, TimerVictim, killed} -> ok
    after 5000 -> error(timer_down)
    end,
    receive {timeout, _, {cancelled_timer_payload, _}} -> error(published_timer_after_kill)
    after 20 -> ok
    end,

    %% Each element holds its own off-heap binary. The tag is larger than one copy slice.
    Tag = terms(16000, []),
    Good = spawn_request(?MODULE, expect_arguments, [Parent, []], [{reply_tag, Tag}]),
    receive {Reply, Good, ok, Child} when Reply =:= Tag, is_pid(Child) -> ok
    after 5000 -> error(success_reply)
    end,
    receive {child_arguments, 0, 0} -> ok after 5000 -> error(child_started) end,
    Bad = spawn_request(?MODULE, expect_arguments, [Parent, []], [{reply_tag, Tag}, bad_option]),
    receive {ReplyBad, Bad, error, badopt} when ReplyBad =:= Tag -> ok
    after 5000 -> error(failure_reply)
    end,

    {WithArgs, MonArgs} = spawn_opt(?MODULE, expect_arguments, [Parent, Tag],
        [monitor, {min_heap_size, 1000}, {min_bin_vheap_size, 1000000}]),
    receive {child_arguments, 16000, 1} -> ok after 5000 -> error(child_arguments) end,
    receive {'DOWN', MonArgs, process, WithArgs, normal} -> ok after 5000 -> error(child_down) end,
    {Limited, LimitedMon} = spawn_opt(?MODULE, expect_arguments, [Parent, Tag], [monitor, {max_heap_size, 1000}]),
    receive {'DOWN', LimitedMon, process, Limited, killed} -> ok after 5000 -> error(heap_limit) end,
    receive {child_arguments, _, _} -> error(unexpected_child) after 0 -> ok end,
    erlang:display(cooperative_copy_ok),
    erlang:halt(0).

copy_sender(Parent) ->
    Values = terms(80000, []),
    Keep = {kept_live, make_ref()},
    Parent ! {starting, self()},
    copy_destination ! {payload, Values},
    copy_destination ! marker,
    Parent ! {sender_done, self(), Keep}.

copy_victim(Parent) ->
    Values = terms(80000, []),
    Parent ! {starting, self()},
    Parent ! {killed_payload, Values}.

send_options_victim(Parent) ->
    Values = terms(80000, []),
    Parent ! {starting, self()},
    ok = erlang:send(Parent, {cancelled_options_payload, Values}, [nosuspend]).

timer_victim(Parent) ->
    %% This copy spans several turns and fits alongside the earlier Wasm fixtures.
    Values = terms(24000, []),
    Parent ! {starting, self()},
    Ref = erlang:start_timer(0, Parent, {cancelled_timer_payload, Values}),
    true = is_reference(Ref).

relay(Parent) ->
    receive
        {payload, Values} ->
            receive
                marker ->
                    [{N, _} | _] = Values,
                    Parent ! {relayed, length(Values), N}
            after 5000 -> error(marker)
            end;
        marker -> error(reordered)
    after 5000 -> error(payload)
    end.

expect_arguments(Parent, []) ->
    Parent ! {child_arguments, 0, 0};
expect_arguments(Parent, [{N, Bin} | _] = Values) when byte_size(Bin) =:= 136 ->
    Parent ! {child_arguments, length(Values), N}.

terms(0, Acc) -> Acc;
terms(N, Acc) -> terms(N - 1, [{N, <<N:64, 0:1024>>} | Acc]).
