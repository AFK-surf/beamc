-module(wasm_direct_tier).
-export([main/0, reductions/0]).

main() ->
    8386560 = descend(4095),
    erlang:display(ok).

reductions() ->
    {reductions, Before} = process_info(self(), reductions),
    8386560 = descend(4095),
    {reductions, After} = process_info(self(), reductions),
    erlang:display(After - Before).

%% Keep each call live until the child returns, so the direct tier reaches
%% its full host stack budget and has to resume the rest of the descent.
descend(0) -> 0;
descend(N) -> N + descend(N - 1).
