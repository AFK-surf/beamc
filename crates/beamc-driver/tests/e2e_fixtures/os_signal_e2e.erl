-module(os_signal_e2e).
-export([main/1]).

main(["default"]) ->
    erlang:display(ready_default),
    receive after infinity -> ok end;
main(["child"]) ->
    Port = open_port({spawn_executable, "/bin/sh"},
                     [{args, ["-c", "kill -TERM $$; exit 42"]}, exit_status]),
    receive
        {Port, {exit_status, Status}} -> erlang:display(Status)
    after 5000 ->
        erlang:halt(5)
    end;
main(["lifecycle"]) ->
    register(erl_signal_server, self()),
    ok = os:set_signal(sigterm, ignore),
    ok = os:set_signal(sigusr1, handle),
    erlang:display(ready_ignore),
    receive
        {notify, sigusr1} -> ok
    after 5000 ->
        erlang:halt(2)
    end,
    receive
        {notify, sigterm} -> erlang:halt(3)
    after 0 ->
        ok
    end,
    ok = os:set_signal(sigterm, handle),
    erlang:display(ready_handle),
    receive
        {notify, sigterm} ->
            erlang:display(got_sigterm)
    after 5000 ->
        erlang:halt(4)
    end,
    ok = os:set_signal(sigterm, default),
    erlang:display(ready_restore_default),
    receive after infinity -> ok end.
