-module(local_name_monitor).
-export([main/0]).

main() ->
    %% Not distributed: a send to another node is dropped, or `noconnect` with that option
    %% (OTP 29.1.2 `remote_send`, ERTS_DSIG_PREP_NOT_ALIVE).
    noconnect = erlang:send({nobody, 'nobody@nohost'}, dropped, [noconnect]),
    ok = erlang:send({nobody, 'nobody@nohost'}, dropped, []),
    Name = local_name_monitor_server,
    Server = spawn(fun serve/0),
    true = register(Name, Server),
    Target = {Name, node()},
    Down = erlang:monitor(process, Target),
    Alias = erlang:alias(),
    Mon = erlang:monitor(process, Target, [{tag, Alias}]),
    ReplyTag = [[alias | Alias] | Mon],
    ok = erlang:send(Target, {Alias, ReplyTag}, [noconnect]),
    receive
        {ReplyTag, pong} -> ok;
        {Alias, Mon, process, Target, Reason} -> error({unexpected_down, Reason})
    after 5000 -> error(no_reply)
    end,
    true = erlang:demonitor(Mon, [flush]),
    true = erlang:unalias(Alias),
    ReplyAlias = erlang:monitor(process, Target,
                                [{tag, combined}, {alias, reply_demonitor}]),
    ok = erlang:send(Target, {ReplyAlias, reply_demonitor}, [noconnect]),
    receive
        {reply_demonitor, pong} -> ok;
        {combined, ReplyAlias, process, Target, Why} -> error({unexpected_down, Why})
    after 5000 -> error(no_reply_demonitor)
    end,
    false = erlang:unalias(ReplyAlias),
    Explicit = erlang:monitor(process, Target,
                              [{tag, combined}, {alias, explicit_unalias}]),
    true = erlang:demonitor(Explicit),
    true = erlang:unalias(Explicit),
    Auto = erlang:monitor(process, Target, [{tag, combined}, {alias, demonitor}]),
    true = erlang:demonitor(Auto, [flush]),
    false = erlang:unalias(Auto),
    true = unregister(Name),
    Tagged = erlang:monitor(process, Target,
                            [{tag, unavailable}, {alias, explicit_unalias}]),
    receive
        {unavailable, Tagged, process, Target, noproc} -> ok
    after 5000 -> error(no_noproc)
    end,
    true = erlang:unalias(Tagged),
    Flushed = erlang:monitor(process, Target, [{tag, discard_me}, {alias, demonitor}]),
    true = erlang:demonitor(Flushed, [flush]),
    false = erlang:unalias(Flushed),
    receive
        {discard_me, Flushed, process, Target, noproc} -> error(unflushed_down)
    after 0 -> ok
    end,
    Missing = erlang:monitor(process, Target),
    receive
        {'DOWN', Missing, process, Target, noproc} -> ok
    after 5000 -> error(no_untagged_noproc)
    end,
    Server ! stop,
    receive
        {'DOWN', Down, process, Target, normal} -> ok
    after 5000 -> error(no_down)
    end,
    erlang:display(ok).

serve() ->
    receive
        {Alias, ReplyTag} ->
            Alias ! {ReplyTag, pong},
            serve();
        stop ->
            ok
    end.
