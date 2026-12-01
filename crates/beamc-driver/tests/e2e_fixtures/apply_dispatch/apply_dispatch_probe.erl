-module(apply_dispatch_probe).
-export([main/0, identity/1]).

identity(Value) -> Value.

main() ->
    Apply = erlang:make_fun(erlang, apply, 3),
    42 = Apply(?MODULE, identity, [42]),
    43 = erlang:apply(erlang, apply, [fun identity/1, [43]]),
    44 = Apply(erlang, apply, nested(40000, Apply, [?MODULE, identity, [44]])),
    erlang:display(ok).

nested(0, _, Args) -> Args;
nested(N, Apply, Args) ->
    nested(N - 1, Apply, [erlang, apply, [Apply, Args]]).
