-module(e2e_recv_sleep).
-export([main/0, sleep/1, sleep_inf/0, recv_after_zero/0]).

sleep(T) ->
    receive after T -> ok end.

sleep_inf() ->
    receive after infinity -> ok end.

recv_after_zero() ->
    receive after 0 -> timed_out end.

main() ->
    %% 1. Pre-existing messages in mailbox during sleep(20): must not spin and must preserve order.
    self() ! first,
    self() ! second,
    {reductions, R0} = process_info(self(), reductions),
    T0 = erlang:monotonic_time(millisecond),
    ok = sleep(20),
    T1 = erlang:monotonic_time(millisecond),
    {reductions, R1} = process_info(self(), reductions),
    M1 = receive A -> A end,
    M2 = receive B -> B end,
    erlang:display({case1_nonempty, M1, M2, (T1 - T0) >= 15, (R1 - R0) < 5000}),

    %% 2. Message arriving mid-sleep(80) at ~20ms: must not wake early, must not spin, keeps message.
    Self = self(),
    spawn(fun() ->
        ok = sleep(20),
        Self ! mid_msg
    end),
    {reductions, R2} = process_info(self(), reductions),
    T2 = erlang:monotonic_time(millisecond),
    ok = sleep(80),
    T3 = erlang:monotonic_time(millisecond),
    {reductions, R3} = process_info(self(), reductions),
    M3 = receive C -> C end,
    erlang:display({case2_mid_msg, M3, (T3 - T2) >= 65, (R3 - R2) < 5000}),

    %% 3. receive after 0 with non-empty mailbox: immediate timeout, message preserved.
    self() ! zero_keep,
    timed_out = recv_after_zero(),
    M4 = receive D -> D end,
    erlang:display({case3_after_zero, M4}),

    %% 4. receive after infinity with incoming messages: stays alive, does not spin, dies on kill.
    {InfPid, InfMon} = spawn_monitor(?MODULE, sleep_inf, []),
    ok = sleep(10),
    InfPid ! msg1,
    InfPid ! msg2,
    InfPid ! msg3,
    ok = sleep(30),
    Alive = is_process_alive(InfPid),
    {reductions, InfReds} = process_info(InfPid, reductions),
    {message_queue_len, InfMql} = process_info(InfPid, message_queue_len),
    exit(InfPid, kill),
    DownReason = receive
        {'DOWN', InfMon, process, InfPid, Reason} -> Reason
    after 2000 ->
        down_timeout
    end,
    erlang:display({case4_infinity, Alive, InfReds < 5000, InfMql, DownReason}),

    %% 5. Ordinary clauseful receive with selective ref (recv_marker) + timeout.
    Ref = make_ref(),
    self() ! noise1,
    self() ! {Ref, payload},
    self() ! noise2,
    Got = receive
        {Ref, Val} -> Val
    after 1000 ->
        unexpected_timeout
    end,
    NoMatch = receive
        {never_sent, _} -> bad
    after 15 ->
        clause_timed_out
    end,
    N1 = receive X1 -> X1 end,
    N2 = receive X2 -> X2 end,
    erlang:display({case5_clauseful, Got, NoMatch, N1, N2}),
    ok.
