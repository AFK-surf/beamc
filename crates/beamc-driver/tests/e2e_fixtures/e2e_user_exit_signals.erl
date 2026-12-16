-module(e2e_user_exit_signals).
-export([main/0]).

%% `user` traps exits, as OTP's `group` (`group.erl:133`): an exit signal other than `kill`
%% (`shutdown` included) is a message it ignores. It keeps its pid and name and keeps writing.
main() ->
    U = group_leader(),
    U = whereis(user),
    Mon = erlang:monitor(process, U),
    exit(U, shutdown),
    exit(U, some_reason),
    R = receive {'DOWN', Mon, process, _, Reason} -> {down, Reason} after 300 -> alive end,
    erlang:display(R),
    erlang:display({same_user, whereis(user) =:= U}),
    erlang:display({put_chars_user, req(user, {put_chars, unicode, <<"via_user\n">>})}).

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

