-module(check_io_stats).
-export([main/0]).

main() ->
    [PollSet | _] = erlang:system_info(check_io),
    MaxFds = max_fds(PollSet),
    true = is_integer(MaxFds) andalso MaxFds > 0,
    erlang:display({max_fds, MaxFds}).

max_fds([{max_fds, Limit} | _]) -> Limit;
max_fds([_ | Rest]) -> max_fds(Rest).
