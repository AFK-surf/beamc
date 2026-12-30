-module(e2e_user_io_stack).
-export([main/0, deep/1, line/1]).

%% R-GROW for the portable service: the `user` I/O server is a Rust-native process that runs
%% compiled code for `{put_chars, Encoding, M, F, A}` (`stdio.rs`, `call_xentry`). `deep/1`
%% recurses past its 64 MiB stack reservation there: the server ends with `system_limit`
%% (it used to run its frames off the reservation), and the instance continues.
%%
%% Then, as OTP's `user_drv` (29.1.2 `user_drv.erl:584-587`), the runtime has started a new
%% `user` server: `whereis(user)` is a new pid, a `put_chars` request to the name `user` (what
%% `io:format(user, ...)` and kernel's `logger_std_h` send) writes stdout and is answered `ok`,
%% and a request to this process's group leader, still the old server, ends `terminated`
%% (`io:format/1` raises `error:terminated`), as in OTP.
main() ->
    GL = group_leader(),
    Mon = erlang:monitor(process, GL),
    Ref = make_ref(),
    GL ! {io_request, self(), Ref, {put_chars, unicode, ?MODULE, deep, [1 bsl 40]}},
    R = receive
            {io_reply, Ref, Reply} -> {reply, Reply};
            {'DOWN', Mon, process, _, Reason} -> {down, Reason}
        after 60000 -> timeout
        end,
    erlang:display(R),
    erlang:display(after_io),
    New = wait_user(GL, 500),
    erlang:display({new_user, is_pid(New) andalso New =/= GL}),
    erlang:display({format_user, req(user, {put_chars, unicode, ?MODULE, line, ["via_user"]})}),
    erlang:display({put_chars_user, req(user, {put_chars, unicode, <<"via_put_chars\n">>})}),
    erlang:display({group_leader, group_leader() =:= GL}),
    erlang:display({old_gl, req(group_leader(), {put_chars, unicode, <<"via_old_gl\n">>})}).

wait_user(_, 0) -> undefined;
wait_user(Old, N) ->
    case whereis(user) of
        P when is_pid(P), P =/= Old -> P;
        _ -> receive after 10 -> wait_user(Old, N - 1) end
    end.

%% The I/O protocol as `io.erl` `execute_request` speaks it (this test links no `io` module):
%% a name nobody has is `{error, arguments}` (`badarg` in `io`), a server that ends before it
%% replies is `{error, terminated}`.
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

line(S) -> S ++ "\n".

deep(0) -> [];
deep(N) -> [$a | deep(N - 1)].
