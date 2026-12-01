-module(counter_dispatch_probe).
-export([main/0]).

main() ->
    check([atomics]),
    check([write_concurrency]),
    check([]),
    erlang:display(ok).

check(Options) ->
    %% Cross the boundary in both directions. OTP's Erlang wrappers consume
    %% tagged tuples, while beamrt's counters BIFs consume native references.
    Static = counters:new(2, Options),
    ok = dynamic(put, [Static, 1, 41]),
    41 = counters:get(Static, 1),
    ok = counters:add(Static, 1, 1),
    ok = dynamic(sub, [Static, 1, 1]),
    41 = dynamic(get, [Static, 1]),
    #{size := 2} = counters:info(Static),

    Dynamic = dynamic(new, [2, Options]),
    ok = counters:put(Dynamic, 2, 45),
    ok = dynamic(add, [Dynamic, 2, 1]),
    ok = counters:sub(Dynamic, 2, 4),
    42 = counters:get(Dynamic, 2),
    #{size := 2} = dynamic(info, [Dynamic]).

dynamic(F, Args) -> erlang:apply(counters, F, Args).
