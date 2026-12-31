-module(persistent_term_missing_key).
-export([main/0]).

main() ->
    Key = {?MODULE, make_ref()},
    absent = persistent_term:get(Key, absent),
    absent = try persistent_term:get(Key) catch error:badarg -> absent end,
    ok = persistent_term:put(Key, value),
    value = persistent_term:get(Key),
    true = persistent_term:erase(Key),
    erlang:display(ok).
