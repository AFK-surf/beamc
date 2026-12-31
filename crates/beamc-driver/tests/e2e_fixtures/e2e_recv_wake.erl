%% What ends a `wait_timeout` that follows no `loop_rec` (`e2e_recv_wake_loop.S`: hand-written, erlc only
%% makes loops of one instruction): messages that come while it waits, and none that was there before.
-module(e2e_recv_wake).
-export([main/0]).

main() ->
    [erlang:display({Case, run(Case)}) || Case <- [none, own, own_scanned, other, fetched, one, three, own_three]],
    erlang:display({storm, storm(20)}),
    ok.

%% Messages keep coming while N waits run out, so one is there each time the timer is over: every wait ends.
%% (Nothing takes them: a loop that did need not end where the sender is as fast as it is.) The sender gives up
%% after a minute, so where a wait does not end the test fails and the queue does not grow for ever.
storm(N) ->
    S = self(), Stop = atomics:new(1, []), GiveUp = erlang:monotonic_time(millisecond) + 60000,
    {_, Ref} = spawn_monitor(fun() -> flood(S, Stop, GiveUp) end),
    Done = sleeps(N, 0),
    atomics:put(Stop, 1, 1),
    receive {'DOWN', Ref, _, _, normal} -> Done; {'DOWN', Ref, _, _, Reason} -> Reason end.

flood(S, Stop, GiveUp) ->
    case atomics:get(Stop, 1) of
        0 ->
            erlang:monotonic_time(millisecond) < GiveUp orelse exit(a_wait_did_not_end),
            S ! m, erlang:yield(), flood(S, Stop, GiveUp);
        1 -> ok
    end.

sleeps(N, N) -> N;
sleeps(N, I) -> sleep(1), sleeps(N, I + 1).

%% {times it was woken, messages left}
run(Case) ->
    Me = self(),
    spawn(fun() ->
        C = atomics:new(1, []),
        before(Case),
        meanwhile(Case, self(), C),
        e2e_recv_wake_loop:wait(C, wait_timeout(Case)),
        {message_queue_len, Left} = process_info(self(), message_queue_len),
        Me ! {done, Case, atomics:exchange(C, 1, -1), Left}
    end),
    receive {done, Case, Wakes, Left} -> {Wakes, Left} end.

%% The three timer-driven sends run in sequence and share a single deadline
%% in the waiting process. Leave room for timer and scheduler delays.
wait_timeout(Case) when Case =:= three; Case =:= own_three -> 1000;
wait_timeout(_) -> 200.

before(own) -> self() ! a, self() ! b;
before(own_scanned) -> before(own), receive never -> ok after 0 -> ok end;
%% Sent by another process: here when the wait starts, whoever fetched it.
before(other) ->
    S = self(), A = atomics:new(1, []),
    spawn(fun() -> S ! a, atomics:put(A, 1, 1) end),
    spin(A);
before(fetched) -> before(other), erlang:yield(), process_info(self(), messages);
before(own_three) -> before(own);
before(_) -> ok.

spin(A) -> case atomics:get(A, 1) of 0 -> spin(A); _ -> ok end.

meanwhile(one, S, C) -> spawn(fun() -> send(S, C, 0, 1) end);
meanwhile(Case, S, C) when Case =:= three; Case =:= own_three -> spawn(fun() -> send(S, C, 0, 3) end);
meanwhile(_, _, _) -> ok.

%% Each once the one before it has woken the process, and it waits again. Where the wait was over first (the
%% timers of a busy machine can be later than the wait is long) the count is -1: there is nobody to wake, and the
%% case tells what came. (Asking whether the process is alive would be a signal to it, which may wake it.)
send(_, _, N, N) -> ok;
send(S, C, I, N) ->
    case atomics:get(C, 1) of
        I -> sleep(20), S ! {m, I}, send(S, C, I + 1, N);
        -1 -> ok;
        _ -> sleep(1), send(S, C, I, N)
    end.

sleep(T) -> receive after T -> ok end.
