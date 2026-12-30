%% Heaps too large to be collected in one turn, in everything a process may do meanwhile: allocate,
%% call builtins that pause, wait, be asked for a collection, ask for one, be killed, pass its limit.
-module(large_collections).
-export([main/0]).

-define(LIVE, 60000).

main() ->
    allocates(),
    pauses(),
    waits(),
    each_other(),
    itself(),
    killed(),
    limited(),
    erlang:display(ok).

seq(From, To) -> seq(From, To, []).

seq(From, To, Seq) when From =< To -> seq(From, To - 1, [To | Seq]);
seq(_, _, Seq) -> Seq.

%% Terms of every kind, no two alike.
live() ->
    [{N, <<N:32>>, [N | N + 1], float(N)} || N <- seq(1, ?LIVE)].

check(Live) ->
    check(Live, 1).

check([{N, <<N:32>>, [N | M], F} | Live], N) when M =:= N + 1, F == N ->
    check(Live, M);
check([], N) ->
    N = ?LIVE + 1.

in_a_process(Fun) ->
    {Pid, Ref} = spawn_monitor(Fun),
    receive {'DOWN', Ref, process, Pid, Reason} -> Reason end.

%% The heap is full again and again, with a large part of it alive.
allocates() ->
    normal = in_a_process(fun() ->
        Live = live(),
        Binary = binary:copy(<<"part of it">>, 1000),
        put(kept, {Binary, Live}),
        Sum = churn(1000000, []),
        Sum = 1000000 div 100,
        check(Live),
        {Binary, Live} = get(kept),
        Binary = binary:copy(<<"part of it">>, 1000),
        ok
    end).

churn(0, Kept) -> length(Kept);
churn(N, Kept) when N rem 100 =:= 0 -> churn(N - 1, [{N, N} | Kept]);
churn(N, Kept) -> _ = put(last, {N, [N]}), churn(N - 1, Kept).

%% The collection has to come between two calls that each take many turns.
pauses() ->
    normal = in_a_process(fun() ->
        Live = live(),
        Numbers = seq(1, 200000),
        Last = [{0, <<0:32>>, [0 | 1], 0.0}],
        pause(8, Live, Numbers, Last),
        check(Live)
    end).

pause(0, _, _, _) -> ok;
pause(Times, Live, Numbers, Last) ->
    Longer = Live ++ Last,
    true = length(Longer) =:= ?LIVE + 1,
    false = lists:member(none, Longer),
    [200000 | _] = lists:reverse(Numbers),
    pause(Times - 1, Live, Numbers, Last).

%% A collection that is asked for while the process waits, and one with messages in its queue.
waits() ->
    {Pid, Ref} = spawn_monitor(fun() ->
        Live = live(),
        receive nothing -> error(nothing) after 1 -> ok end,
        wait(Live)
    end),
    Pid ! {self(), ready},
    receive {Pid, ready} -> ok end,
    true = garbage_collect(Pid),
    [Pid ! {self(), N, [N, {N}]} || N <- seq(1, 5000)],
    true = garbage_collect(Pid, [{type, minor}]),
    [receive {Pid, N, [N, {N}]} -> ok end || N <- lists:reverse(seq(1, 5000))],
    Later = make_ref(),
    async = garbage_collect(Pid, [{async, Later}]),
    Pid ! {self(), last},
    receive {Pid, last} -> ok end,
    receive {garbage_collect, Later, true} -> ok end,
    Pid ! stop,
    receive {'DOWN', Ref, process, Pid, normal} -> ok end.

wait(Live) ->
    receive
        {From, N, Term} -> From ! {self(), N, Term}, wait(Live);
        {From, What} -> From ! {self(), What}, wait(Live);
        stop -> check(Live)
    end.

%% Two that collect each other, over and over.
each_other() ->
    Parent = self(),
    Both = [spawn_monitor(fun() ->
        Live = live(),
        Parent ! {self(), ready},
        receive {other, Other} -> ok end,
        [true = garbage_collect(Other) || _ <- seq(1, 10)],
        Parent ! {self(), done},
        receive stop -> check(Live) end
    end) || _ <- [1, 2]],
    [receive {Pid, ready} -> ok end || {Pid, _} <- Both],
    [{A, _}, {B, _}] = Both,
    A ! {other, B},
    B ! {other, A},
    [receive {Pid, done} -> ok end || {Pid, _} <- Both],
    [Pid ! stop || {Pid, _} <- Both],
    [receive {'DOWN', Ref, process, Pid, normal} -> ok end || {Pid, Ref} <- Both].

%% Asked for by the process itself, it is done when the call returns.
itself() ->
    [normal = in_a_process(fun() ->
        Live = live(),
        true = Collect(),
        {garbage_collection, Info} = process_info(self(), garbage_collection),
        true = lists:member({minor_gcs, 0}, Info),
        check(Live)
    end) || Collect <- [
        fun() -> garbage_collect() end,
        fun() -> garbage_collect(self()) end,
        fun() -> garbage_collect(self(), [{type, major}]) end,
        fun() -> erts_internal:garbage_collect(major) end
    ]].

%% At any time in one of its collections.
killed() ->
    [begin
        Parent = self(),
        {Pid, Ref} = spawn_monitor(fun() ->
            Live = live(),
            put(binaries, [binary:copy(<<N:32>>, 100) || N <- seq(1, 1000)]),
            Parent ! {self(), ready},
            forever(Live)
        end),
        receive {Pid, ready} -> ok end,
        receive after After -> ok end,
        exit(Pid, kill),
        receive {'DOWN', Ref, process, Pid, killed} -> ok end
    end || After <- seq(0, 9)].

forever(Live) ->
    true = garbage_collect(),
    forever(Live).

%% The limit ends a process that passes it, in whichever collection that is.
limited() ->
    {Pid, Ref} = spawn_opt(fun() -> check(live() ++ live()) end,
        [monitor, {max_heap_size, #{size => 1200000, kill => true, error_logger => false}}]),
    receive {'DOWN', Ref, process, Pid, killed} -> ok end.
