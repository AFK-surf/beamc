-module(otp29_hibernate).
-export([main/0, awake/2]).

main() ->
    Parent = self(),
    Pid = spawn(fun() ->
        put(survives, [<<1,2>>, {dictionary, retained}]),
        Parent ! ready,
        try
            erlang:hibernate(?MODULE, awake, [Parent, [<<3,4>>, switch]]),
            Parent ! returned
        catch
            _:_ -> Parent ! stale_catch
        end
    end),
    receive ready -> ok end,
    Pid ! first,
    receive
        {awake, Message, Dict, Args} ->
            erlang:display({hibernate, Message, Dict, Args});
        Other -> error(Other)
    after 5000 ->
        error(missing_wakeup)
    end,
    P2 = spawn(fun() ->
        self() ! queued,
        erlang:hibernate(?MODULE, awake, [Parent, []])
    end),
    true = is_pid(P2),
    receive {awake, queued, undefined, []} -> erlang:display({queued, ok})
    after 5000 -> error(missing_queued_wakeup)
    end,
    try erlang:hibernate(?MODULE, awake, [one | two])
    catch error:badarg -> erlang:display({invalid, badarg})
    end,
    ok.

awake(Parent, Args) ->
    receive Message -> Parent ! {awake, Message, get(survives), Args} end.
