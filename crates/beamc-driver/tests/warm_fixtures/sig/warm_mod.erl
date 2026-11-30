%% Track 9B: warm incremental rebuild fixture. `body/` changes one function body (same
%% functions, exports, atoms and literals); `sig/` adds an exported function.
-module(warm_mod).
-export([run/1, scale/2, describe/1, sum_floats/1, big/0, apply_all/2, extra/1]).

-record(acc, {n = 0, total = 0}).

run(N) when is_integer(N) ->
    Acc = loop(N, #acc{}),
    {Acc#acc.n, Acc#acc.total, scale(N, 3), describe(N)}.

loop(0, Acc) -> Acc;
loop(N, #acc{n = C, total = T} = Acc) ->
    loop(N - 1, Acc#acc{n = C + 1, total = T + step(N)}).

step(X) -> X * 7 + 1.

scale(X, K) -> X * K + 11.

describe(N) when N > 100 -> {big, [N, <<"many">>, 1.5]};
describe(N) -> {small, #{n => N, tag => "few"}}.

sum_floats(L) -> lists:foldl(fun(X, A) -> X + A end, 0.0, L).

big() -> 123456789012345678901234567890.

apply_all(F, L) -> [F(X) || X <- L].
extra(X) -> X * 3 + 1.
