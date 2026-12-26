%% `erlc +deterministic flow_cmp.erl` (OTP 29): the order of any two terms, and of two small integers.
%% The selected code of either has a slow path that calls the runtime.
-module(flow_cmp).
-export([any/2, small/1]).
any(X, Y) when X < Y -> below;
any(_, _) -> above.
small(X) ->
    case rank(X) >= 2 of
        true -> above;
        false -> below
    end.
rank(a) -> 1;
rank(b) -> 2;
rank(_) -> 7.
