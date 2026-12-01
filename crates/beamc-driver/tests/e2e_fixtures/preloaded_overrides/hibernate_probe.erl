-module(hibernate_probe).
-export([main/0, dynamic_hibernate/3]).

main() ->
    false = erlang:is_builtin(erlang, hibernate, 0),
    Parent = self(),
    Workers = [{N, spawn(fun() -> loop(Parent, N, 1) end)} || N <- seq(1)],
    rounds(Workers, 1),
    signals(),
    self() ! queued,
    ok = erlang:hibernate(),
    receive queued -> ok after 0 -> erlang:error(lost_queued_message) end,
    erlang:display(ok).

rounds(Workers, Round) ->
    Ready = receive_ready(Workers, Round),
    case Round of
        1 ->
            {Before, _} = erlang:statistics(runtime),
            receive
                {resumed, Pid, Round} -> erlang:error({early_resume, Pid})
            after 300 -> ok
            end,
            {After, _} = erlang:statistics(runtime),
            erlang:display({idle_cpu_ms, After - Before});
        _ -> ok
    end,
    [Pid ! {work, N, Round} || {N, Pid} <- Workers],
    receive_replies(Ready, Round),
    case Round of
        3 -> ok;
        _ -> rounds(Workers, Round + 1)
    end.

receive_ready([], _) -> [];
receive_ready([{N, Pid} | Rest], Round) ->
    receive
        {ready, Pid, Round, Ref} -> [{N, Pid, Ref} | receive_ready(Rest, Round)]
    after 5000 -> erlang:error({ready_timeout, Pid, Round})
    end.

receive_replies([], _) -> ok;
receive_replies([{N, Pid, Ref} | Rest], Round) ->
    receive
        {resumed, Pid, Round} -> ok
    after 1500 -> erlang:error({resume_timeout, N, Round})
    end,
    receive
        {reply, Pid, Round, {N, Round, Ref}} -> receive_replies(Rest, Round)
    after 1500 -> erlang:error({reply_timeout, N, Round})
    end.

loop(Parent, N, Round) ->
    Ref = make_ref(),
    State = {N, Round, Ref},
    Parent ! {ready, self(), Round, Ref},
    case N rem 3 of
        0 -> ok = erlang:hibernate();
        1 -> ok = tail_hibernate();
        2 -> ok = dynamic_hibernate(erlang, hibernate, [])
    end,
    Parent ! {resumed, self(), Round},
    receive
        {work, N, Round} -> Parent ! {reply, self(), Round, State}
    after 1500 -> erlang:error({worker_timeout, N, Round})
    end,
    case Round of
        3 -> ok;
        _ -> loop(Parent, N, Round + 1)
    end.

tail_hibernate() -> erlang:hibernate().
dynamic_hibernate(M, F, Args) -> erlang:apply(M, F, Args).

signals() ->
    Parent = self(),
    SignalReceiver = spawn(fun() -> signal_receiver(Parent) end),
    receive
        {ready, SignalReceiver, Alias, Target, Mon} ->
            await_waiting(SignalReceiver, 200),
            ok = erlang:send(Alias, priority_message, [priority]),
            expect_signal(SignalReceiver, priority_message),
            await_waiting(SignalReceiver, 200),
            Target ! stop,
            expect_signal(SignalReceiver, {'DOWN', Mon, process, Target, normal}),
            await_waiting(SignalReceiver, 200),
            true = erlang:exit(SignalReceiver, trapped),
            expect_signal(SignalReceiver, {'EXIT', Parent, trapped}),
            await_waiting(SignalReceiver, 200),
            Timer = erlang:start_timer(1, SignalReceiver, timer_message),
            expect_signal(SignalReceiver, {timeout, Timer, timer_message}),
            await_waiting(SignalReceiver, 200),
            Ref = monitor(process, SignalReceiver),
            true = erlang:exit(SignalReceiver, kill),
            receive
                {'DOWN', Ref, process, SignalReceiver, killed} -> ok
            after 1500 -> erlang:error(kill_timeout)
            end
    after 1500 -> erlang:error(signal_receiver_timeout)
    end.

signal_receiver(Parent) ->
    process_flag(trap_exit, true),
    Alias = erlang:alias([priority]),
    Target = spawn(fun() -> receive stop -> ok end end),
    Mon = monitor(process, Target),
    Parent ! {ready, self(), Alias, Target, Mon},
    signal_loop(Parent).

signal_loop(Parent) ->
    ok = erlang:hibernate(),
    receive Msg -> Parent ! {signal, self(), Msg} end,
    signal_loop(Parent).

expect_signal(Pid, Expected) ->
    receive
        {signal, Pid, Expected} -> ok;
        {signal, Pid, Other} -> erlang:error({wrong_signal, Expected, Other})
    after 1500 -> erlang:error({signal_timeout, Expected})
    end.

await_waiting(Pid, 0) -> erlang:error({not_waiting, Pid});
await_waiting(Pid, Attempts) ->
    case erlang:process_info(Pid, status) of
        {status, waiting} -> ok;
        _ ->
            receive after 1 -> ok end,
            await_waiting(Pid, Attempts - 1)
    end.

seq(61) -> [];
seq(N) -> [N | seq(N + 1)].
