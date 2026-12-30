-module(scheduler_id).
-export([main/0]).

%% Every process sees the id of the normal scheduler running it, in 1..schedulers,
%% and CPU-bound workers spread over the schedulers report more than one id.
main() ->
    N = erlang:system_info(schedulers),
    Parent = self(),
    Deadline = erlang:monotonic_time(millisecond) + 300,
    Workers = [spawn_link(fun() -> Parent ! {self(), spin(Deadline, #{}, 0)} end)
               || _ <- lists:seq(1, 4 * N)],
    Seen = lists:foldl(fun(W, Acc) ->
                               receive {W, Ids} -> maps:merge(Acc, Ids) end
                       end, #{}, Workers),
    Ids = lists:sort(maps:keys(Seen)),
    true = lists:all(fun(I) -> is_integer(I) andalso I >= 1 andalso I =< N end, Ids),
    case N of
        1 -> [1] = Ids;
        _ -> true = length(Ids) >= 2
    end,
    erlang:display(ok).

%% Stays runnable until the deadline, recording the scheduler ids it ran on.
spin(Deadline, Ids0, K) ->
    Ids = Ids0#{erlang:system_info(scheduler_id) => true},
    case K band 1023 =:= 0 andalso erlang:monotonic_time(millisecond) > Deadline of
        true -> Ids;
        false -> spin(Deadline, Ids, K + 1)
    end.
