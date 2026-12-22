-module(sfrecv).
-export([main/0]).
%% C34 (U-RT-CALLS, the receive rows): the receive thunks on both lanes of the message queue. A
%% timeout comes from t/1, a call, so that `after 0` is a run-time value (a literal `after 0` is
%% compiled without a wait). Each helper process sends once this one has had time to block; the
%% cases check.py requires do not depend on the timing, except where polling/2 says so.
main() ->
    Me = self(),
    %% selective receive: messages skipped, then taken from the middle, the end and the start
    [Me ! {m, K} || K <- [1, 2, 3, 4]],
    [ok = take(K) || K <- [3, 4, 1, 2]],
    %% no `after`: blocks until a message comes
    later(Me, 200, hello),
    receive hello -> ok end,
    %% an examined message stays; the timeout is finite: it expires, or a message comes first
    Me ! junk,
    expired = receive never -> no after t(5) -> expired end,
    later(Me, 200, soon),
    receive soon -> ok after t(5000) -> halt(3) end,
    %% timeout 0 at run time, nothing new queued
    expired = receive never -> no after t(0) -> expired end,
    %% no clauses: a message already queued, then one that comes during the wait, end nothing
    pause(5),
    later(Me, 20, during),
    pause(1000),
    receive during -> ok end,
    receive junk -> ok end,
    %% a receive marker: the scan starts at the reference's; another message is taken while it stands
    Me ! {m, 9},
    Ref = make_ref(),
    P = spawn(fun() -> receive {From, R} -> From ! {R, answer} end end),
    P ! {Me, Ref},
    ok = take(9),
    receive {Ref, answer} -> ok end,
    %% the priority lane: one examined and left, another comes
    A = alias([priority]),
    erlang:send(A, {p, 1}, [priority]),
    later_prio(A, 200, {p, 2}),
    ok = receive {p, 2} -> ok end,
    %% a priority message comes when part of the ordinary lane is examined
    Me ! {o, 1}, Me ! {o, 2},
    later_prio(A, 200, {p, 3}),
    ok = receive {p, 3} -> ok end,
    ok = receive {o, 2} -> ok end,
    ok = receive {p, 1} -> ok end,
    ok = receive {o, 1} -> ok end,
    %% an exit fetched while messages are left: beamrt goes on with them, and the process ends when it has
    %% none to look at (OTP may end it before; only its end is waited for)
    {Dying, Mon} = spawn_monitor(fun dying/0),
    receive {'DOWN', Mon, process, Dying, foo} -> ok end,
    %% messages that come between a peek and the wait after it (a race, so often)
    polling(Me, 150),
    erlang:display(sfrecv_done).

t(T) -> T.

take(K) -> receive {m, K} -> ok end.

pause(T) -> receive after T -> ok end.

%% the end of a linked port sends its owner the exit signal; the next peek fetches it
dying() ->
    P = open_port({spawn, "cat"}, []),
    [self() ! {x, K} || K <- [1, 2, 3]],
    exit(P, foo),
    receive {x, 2} -> ok end,
    receive never -> ok end.

later(To, T, Msg) -> spawn(fun() -> pause(T), To ! Msg end).

later_prio(To, T, Msg) -> spawn(fun() -> pause(T), erlang:send(To, Msg, [priority]) end).

polling(Me, N) ->
    spawn(fun() -> [begin pause(1), Me ! {n, K} end || K <- lists_seq(1, N)] end),
    poll(N, 0).

poll(0, _) -> ok;
poll(N, I) ->
    receive {n, _} -> poll(N - 1, I + 1)
    after t((I rem 2) * 50) -> poll(N, I + 1)
    end.

lists_seq(A, B) when A > B -> [];
lists_seq(A, B) -> [A | lists_seq(A + 1, B)].
