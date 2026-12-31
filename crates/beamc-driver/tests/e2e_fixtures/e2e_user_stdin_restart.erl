-module(e2e_user_stdin_restart).
-export([main/0]).

%% After `user` has read input and is killed, the restarted `user` refuses input with
%% `{error, enotsup}`, as in OTP 29.1.2, where `user_drv` keeps the old server as its current
%% group and refuses reads from any other (`user_drv.erl:496-504`). The test writes `first`,
%% waits for `ready`, writes `second`, then closes stdin.
main() ->
    U = group_leader(),
    U = whereis(user),
    erlang:display({first, req(U, {get_line, unicode, ""})}),
    Mon = erlang:monitor(process, U),
    exit(U, kill),
    receive {'DOWN', Mon, process, _, _} -> ok end,
    New = wait_user(U, 500),
    erlang:display({new_user, is_pid(New)}),
    erlang:display(ready),
    erlang:display({second, req(user, {get_line, unicode, ""})}),
    erlang:display({then, req(user, {get_line, unicode, ""})}).

wait_user(_, 0) -> undefined;
wait_user(Old, N) ->
    case whereis(user) of
        P when is_pid(P), P =/= Old -> P;
        _ -> receive after 10 -> wait_user(Old, N - 1) end
    end.

%% The I/O protocol as `io.erl` `execute_request` speaks it (this test links no `io` module).
req(Name, Request) when is_atom(Name) ->
    case whereis(Name) of
        undefined -> {error, arguments};
        Pid -> req(Pid, Request)
    end;
req(Pid, Request) ->
    Mon = erlang:monitor(process, Pid),
    Pid ! {io_request, self(), Mon, Request},
    receive
        {io_reply, Mon, Reply} -> erlang:demonitor(Mon, [flush]), Reply;
        {'DOWN', Mon, _, _, _} -> {error, terminated}
    end.
