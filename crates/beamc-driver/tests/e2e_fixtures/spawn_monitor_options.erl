-module(spawn_monitor_options).
-export([main/0, worker/0]).

main() ->
    Tag = {watched, <<"fun">>},
    {Child, Ref} = spawn_opt(fun worker/0, [{monitor, [{tag, Tag}]}]),
    await_down(Child, Ref, Tag),
    Tag2 = {watched, <<"mfa">>},
    {Child2, Ref2} = spawn_opt(?MODULE, worker, [], [{monitor, [{tag, Tag2}]}]),
    await_down(Child2, Ref2, Tag2),
    {Child3, Ref3} = spawn_opt(fun worker/0, [{monitor, [{alias, explicit_unalias}]}]),
    await_down(Child3, Ref3, 'DOWN'),
    Ref3 ! still_aliased,
    receive
        still_aliased -> ok
    after 5000 -> error(alias_timeout)
    end,
    true = unalias(Ref3),
    {Child4, Ref4} = spawn_opt(fun worker/0, [{monitor, [{tag, Tag}]}, monitor]),
    await_down(Child4, Ref4, 'DOWN'),
    erlang:display(ok).

await_down(Child, Ref, Tag) ->
    receive
        {Tag, Ref, process, Child, finished} -> ok
    after 5000 -> error(tagged_down_timeout)
    end.

worker() -> exit(finished).
