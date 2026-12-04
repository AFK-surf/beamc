-module(e2e_family_ets_static).
-export([main/0]).

main() ->
    Tab = ets:new(ets_family_test, [set]),
    true = ets:insert(Tab, {key, 42}),
    [{key, 42}] = ets:lookup(Tab, key),
    true = ets:delete(Tab),
    erlang:display(ets_ok).
