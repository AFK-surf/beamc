%% `process_info` items, sensitive processes, clock monitors and the place of an early `'DOWN'`,
%% against OTP 29.1.2. Every line is what OTP prints (undistributed node).
-module(e2e_process_info_items).
-export([main/0, woken/1]).

show(Name, F) ->
    Result = try F() catch Class:Reason -> {Class, Reason} end,
    erlang:display({Name, Result}).

flush() ->
    receive
        {'DOWN', _, process, _, Reason} -> [{down, Reason} | flush()];
        {'EXIT', _, Reason} -> [{exit, Reason} | flush()];
        M -> [M | flush()]
    after 50 -> []
    end.
raw() -> receive M -> [M | raw()] after 50 -> [] end.
poll() -> receive {'DOWN', _, process, _, Reason} -> {down, Reason}; M -> M after 0 -> none end.
woken(S) -> S ! receive {'DOWN', _, _, _, Why} -> {woken, Why} end.
idle() -> receive stop -> ok end.

%% What a process gets, in order, that monitors the dead `D`, does one more thing and sends itself
%% a message. Run in a process of its own: the monitors go with it.
released(D) ->
    S = self(), L = spawn(fun idle/0), register(live, L),
    First = fun(F) ->
        R = monitor(process, D), F(), S ! m,
        [case M of {'DOWN', R, _, _, _} -> dead; {'DOWN', _, _, _, Why} -> Why; _ -> M end || M <- raw()] end,
    %% Only calls that bring it forward: that the others do not would hold on a long slice only
    %% (the unit test `down_of_a_pid_already_gone_waits_for_the_switch_out` has those).
    [{yield, First(fun() -> erlang:yield() end)}, {live, First(fun() -> monitor(process, L) end)},
     {live_name, First(fun() -> monitor(process, live) end)}, {dead, hd(First(fun() -> monitor(process, D) end))}].

main() ->
    S = self(),
    {D, DM} = spawn_monitor(fun() -> ok end),
    receive {'DOWN', DM, _, _, _} -> ok end,
    %% The 'DOWN' of a pid already gone comes once the process has been scheduled out: each case
    %% starts on a fresh slice (after a wait), so nothing else ends it before the next step.
    show(down_after_own_message, fun() -> monitor(process, D), S ! a, S ! b, flush() end),
    show(down_after_yield, fun() -> monitor(process, D), erlang:yield(), poll() end),
    %% ... or yields or monitors another local process, and then it is ahead of its next message.
    show(down_released, fun() -> spawn(fun() -> S ! {released, released(D)} end), receive {released, X} -> X end end),
    show(down_wakes, fun() -> monitor(process, D), receive {'DOWN', _, _, _, Why} -> Why end end),
    show(down_after_1, fun() -> monitor(process, D), receive {'DOWN', _, _, _, Why} -> Why after 1 -> none end end),
    show(down_hibernating, fun() ->
        spawn(fun() -> monitor(process, D), erlang:hibernate(?MODULE, woken, [S]) end), receive X -> X after 2000 -> asleep end end),
    show(alias_before_down, fun() -> R = monitor(process, D, [{alias, demonitor}]), R ! a, X = flush(), R ! b, {X, flush()} end),
    show(alias_reply_before_down, fun() -> R = monitor(process, D, [{alias, reply_demonitor}]), R ! a, {flush(), demonitor(R, [info])} end),
    %% That of a name nobody has is there at once.
    show(name_at_once, fun() -> monitor(process, nobody), S ! a, flush() end),
    show(name_poll, fun() -> monitor(process, nobody), poll() end),
    show(name_alias, fun() -> R = monitor(process, nobody, [{alias, demonitor}]), X = poll(), R ! a, {X, flush()} end),
    process_flag(trap_exit, true),
    show(link_at_once, fun() -> link(D), S ! a, flush() end),
    process_flag(trap_exit, false),
    %% process_info items
    show(parent, fun() ->
        P = spawn(fun() -> C = spawn(fun idle/0), S ! {C, self()} end), {C, P} = receive X -> X end,
        is_process_alive(P), {process_info(C, parent) =:= {parent, P}, [parent] =:= [K || {K, _} <- process_info(C, [parent])]} end),
    show(priority_alias, fun() ->
        A = process_info(S, priority_messages), R = alias([priority]), B = process_info(S, priority_messages),
        unalias(R), {A, B, process_info(S, priority_messages)} end),
    show(priority_monitor, fun() ->
        P = spawn(fun idle/0), R = monitor(process, P, [priority]), A = process_info(S, priority_messages),
        demonitor(R), {A, process_info(S, priority_messages)} end),
    show(priority_link, fun() ->
        P = spawn(fun idle/0), link(P, [priority]), A = process_info(S, priority_messages),
        unlink(P), {A, process_info(S, priority_messages)} end),
    show(seq_token, fun() ->
        A = process_info(S, sequential_trace_token), erlang:seq_trace(label, 17),
        {sequential_trace_token, {F, L, N, _, C}} = process_info(S, sequential_trace_token),
        erlang:seq_trace(sequential_trace_token, []), {A, F, L, N, C, process_info(S, sequential_trace_token)} end),
    %% A sensitive process shows nothing of what it holds.
    show(sensitive, fun() ->
        P = spawn(fun() -> put(k, v), put('$process_label', tag), process_flag(sensitive, true), S ! ready, idle() end),
        receive ready -> ok end, P ! m, is_process_alive(P),
        [process_info(P, K) || K <- [label, messages, message_queue_len, dictionary, {dictionary, k}, last_calls, backtrace, binary]] end),
    show(sensitive_self, fun() ->
        put(k, v), Old = process_flag(sensitive, true), A = {process_info(S, dictionary), get(k)},
        {Old, A, process_flag(sensitive, false), process_info(S, {dictionary, k})} end),
    show(sensitive_bad, fun() -> process_flag(sensitive, 1) end),
    %% Clock and port monitors
    show(time_offset, fun() ->
        R = monitor(time_offset, clock_service), I = process_info(S, monitors),
        {I, demonitor(R, [info]), demonitor(R, [info])} end),
    show(time_offset_options, fun() -> demonitor(monitor(time_offset, clock_service, [{tag, t}, {alias, demonitor}]), [info]) end),
    show(time_offset_item, fun() -> monitor(time_offset, x) end),
    show(time_offset_item_options, fun() -> monitor(time_offset, x, []) end),
    show(time_offset_option, fun() -> monitor(time_offset, clock_service, [x]) end).
