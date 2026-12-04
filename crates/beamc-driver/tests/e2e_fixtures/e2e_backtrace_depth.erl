-module(e2e_backtrace_depth).
-export([main/0]).

%% `erlang:system_flag(backtrace_depth, N)` bounds exception stacktraces.
main() ->
    Default = depth(),
    8 = erlang:system_flag(backtrace_depth, 2),
    Two = depth(),
    2 = erlang:system_flag(backtrace_depth, 8),
    erlang:display({Default > Two, Two =< 2, Default =< 8}).

depth() ->
    try deep(30) catch error:boom:St -> length(St) end.

deep(0) -> erlang:error(boom);
deep(N) -> R = deep(N - 1), erlang:phash2(R).
