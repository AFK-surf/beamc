-module(leaf_override).
-export([main/0, tail_get/1, tail_put/2]).
main() ->
    42 = erlang:get(key),
    value = erlang:put(key, value),
    42 = tail_get(key),
    other = tail_put(key, other),
    undefined = erlang:erase(key),
    erlang:display(ok).
tail_get(Key) -> erlang:get(Key).
tail_put(Key, Value) -> erlang:put(Key, Value).
