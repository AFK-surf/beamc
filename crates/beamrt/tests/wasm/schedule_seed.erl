%% Races that need a process switch between two adjacent runtime calls (schedule_seed.mjs).
-module(schedule_seed).
-export([main/0]).

main() ->
    Case = list_to_atom(os:getenv("CASE")),
    erlang:display({Case, run(Case)}).

%% Four workers add 50 each with a lookup and an insert: 200 unless an update is lost.
run(ets_direct) ->
    count(fun(T) ->
        [{n, N}] = ets:lookup(T, n),
        ets:insert(T, {n, N + 1})
    end);
%% The same through dynamic calls.
run(ets_apply) ->
    Ets = list_to_atom(os:getenv("ETS")),
    count(fun(T) ->
        [{n, N}] = Ets:lookup(T, n),
        Ets:insert(T, {n, N + 1})
    end);
%% `direct` was sent after `first`, but Relay can pass `first` on before that.
run(send) ->
    Me = self(),
    Relay = spawn_link(fun() -> receive M -> Me ! M end end),
    spawn_link(fun() -> Relay ! relayed, Me ! direct end),
    receive First -> receive _ -> First end end;
%% The message may come between the insert and the receive that finds nothing.
run('receive') ->
    T = ets:new(t, [public]),
    Me = self(),
    spawn_link(fun() -> Me ! ready, await(T), Me ! seen end),
    receive ready -> ok end,
    ets:insert(T, {flag, true}),
    receive seen -> seen after 0 -> nothing end.

await(T) ->
    case ets:lookup(T, flag) of
        [] -> erlang:yield(), await(T);
        _ -> ok
    end.

count(Bump) ->
    T = ets:new(t, [public]),
    ets:insert(T, {n, 0}),
    Pids = [spawn_monitor(fun() -> bump(Bump, T, 50) end) || _ <- [1, 2, 3, 4]],
    [receive {'DOWN', R, process, P, normal} -> ok end || {P, R} <- Pids],
    [{n, N}] = ets:lookup(T, n),
    N.

bump(_, _, 0) -> ok;
bump(Bump, T, K) -> Bump(T), bump(Bump, T, K - 1).
