%% The reason of `receive ... after T` with a T that is no timeout: the atom `timeout_value`.
-module(e2e_timeout_value).
-export([main/0]).

%% Printed with `erlang:display/1`: the test links this module alone, without `io`.
main() ->
    [erlang:display({T, wait(T)})
     || T <- [0, 1, -1, foo, <<"1">>, [], {infinity}, 1 bsl 32, 1 bsl 70, -(1 bsl 70)]],
    %% Not printed itself: `display` writes floats in its own way.
    erlang:display({float, wait(1.0)}),
    erlang:display({queued, queued(-1)}),
    erlang:display({queued_in_order, queued2(-1)}),
    {Pid, Ref} = spawn_monitor(fun() -> receive never -> ok after opaque(foo) -> ok end end),
    receive
        {'DOWN', Ref, process, Pid, {Reason, [_ | _]}} -> erlang:display({uncaught, Reason})
    end.

wait(T) ->
    try receive never -> message after T -> timeout end
    catch Class:Reason -> {Class, Reason}
    end.

%% No clause matches the queued message, so the timeout is looked at. The next `receive` starts
%% again from the first message. Nothing may run in between that completes a `receive` of its own
%% (`io:format` does): it would rewind the scan itself.
queued(T) ->
    self() ! kept,
    R = wait(T),
    {R, receive M -> M after 0 -> none end}.

queued2(T) ->
    self() ! first,
    self() ! second,
    R = wait(T),
    A = receive M -> M after 0 -> none end,
    B = receive N -> N after 0 -> none end,
    {R, A, B}.

opaque(T) -> binary_to_term(term_to_binary(T)).
