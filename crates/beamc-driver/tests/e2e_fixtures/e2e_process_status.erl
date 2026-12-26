%% `process_info(P, status)` of a process that waits with messages in its queue that no clause takes.
-module(e2e_process_status).
-export([main/0]).

main() ->
    Waits = [
        {clauses, fun() -> receive never -> ok end end},
        {clauses_after, fun() -> receive never -> ok after 60000 -> ok end end},
        {no_clauses, fun() -> receive after 60000 -> ok end end},
        {no_clauses_infinity, fun() -> receive after infinity -> ok end end},
        {reference, fun() -> R = make_ref(), receive {R, _} -> ok end end}
    ],
    [erlang:display({Name, Queued, Later, status(Wait, Queued, Later)})
        || {Name, Wait} <- Waits, Queued <- [0, 1, 3], Later <- [0, 1, 2]],
    ok.

%% `Queued` messages come before the process waits, `Later` after.
status(Wait, Queued, Later) ->
    P = spawn(fun() -> [self() ! {queued, I} || I <- up_to(Queued)], Wait() end),
    receive after 5 -> ok end,
    [begin P ! {later, I}, receive after 2 -> ok end end || I <- up_to(Later)],
    Info = settled(P, 40),
    exit(P, kill),
    Info.

%% The process may still be on its way back to the wait.
settled(P, N) ->
    case process_info(P, [status, message_queue_len]) of
        [{status, waiting} | _] = Info -> Info;
        Info when N =:= 0 -> Info;
        _ -> receive after 5 -> settled(P, N - 1) end
    end.

up_to(0) -> [];
up_to(N) -> up_to(N - 1) ++ [N].
