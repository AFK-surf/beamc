%% Others run during each call of `e2e_large_terms` with a large term, and it answers what it would without them.
%% This is what beamc does, and not OTP, whose comparisons end within the turn in which they begin.
-module(e2e_large_terms_turns).
-export([main/0]).

main() ->
    ticks = ets:new(ticks, [named_table, public]),
    true = ets:insert(ticks, {n, 0}),
    Ticker = spawn(fun tick/0),
    [erlang:display({Name, turns(Call)}) || {Name, Call} <- e2e_large_terms:calls()],
    exit(Ticker, kill).

tick() ->
    ets:update_counter(ticks, n, 1),
    erlang:yield(),
    tick().

ticks() -> ets:lookup_element(ticks, n, 2).

%% All that is needed is made before, and the call begins with a turn of its own: with one scheduler others only run
%% before it returns if it gives that up.
turns(Call) ->
    [A, B] = [e2e_large_terms:up_to(400000, [last], 1) || _ <- [a, b]],
    Maps = e2e_large_terms:maps_with(A),
    erlang:yield(),
    Before = ticks(),
    Answer = Call(A, B, Maps, Before),
    After = ticks(),
    {After - Before > 1, Answer =:= Call(A, A, Maps, Before)}.
