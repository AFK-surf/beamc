-module(wasm_deep_recursion).
-export([main/0]).

main() ->
    Before = stack_words(),
    {500000, Trace} = run_descent(),
    true = stack_words() < Before + 64,
    %% Run the same depth again in the same process. A leaked chain of live
    %% chunks cannot be hidden by ending the process after the first unwind.
    {500000, Trace} = run_descent(),
    true = stack_words() < Before + 64,
    erlang:display({ok, 1000000, 500000, Trace}).

run_descent() ->
    Parent = self(),
    Ticker = spawn(fun() -> receive go -> heartbeat(Parent, 3) end end),
    put(heartbeat_ticker, Ticker),
    Result = descend(1000000),
    expect_heartbeats(3),
    Ticker = erase(heartbeat_ticker),
    Result.

descend(0) ->
    expect_heartbeats(3),
    Peak = stack_words(),
    %% A ticker started at the bottom can only make progress on the
    %% exceptional unwind. No receiving process can wake us up here.
    start_ticker(),
    erlang:error({deepest, Peak});
descend(500000) ->
    try descend_odd(499999) of
        Return -> erlang:error({unexpected_return, Return})
    catch
        error:{deepest, Peak}:Trace when Peak >= 1000000 ->
            [{?MODULE, descend, 1, _}, {?MODULE, descend_odd, 1, _},
             {?MODULE, descend, 1, _}, {?MODULE, descend_odd, 1, _},
             {?MODULE, descend, 1, _}, {?MODULE, descend_odd, 1, _},
             {?MODULE, descend, 1, _}, {?MODULE, descend_odd, 1, _}] = Trace,
            expect_heartbeats(3),
            %% The second ascent returns live tuples through the marks.
            %% Collect the suspended parent from a different process.
            Pid = self(),
            spawn(fun() ->
                true = erlang:garbage_collect(Pid),
                heartbeat(Pid, 3)
            end),
            {0, Trace}
    end;
descend(100000) ->
    %% The ticker cannot start before the stack is already 900,000 frames deep.
    get(heartbeat_ticker) ! go,
    {Count, Trace} = descend_odd(99999),
    {Count + 1, Trace};
descend(N) ->
    {Count, Trace} = descend_odd(N - 1),
    {Count + 1, Trace}.

%% Alternate MFAs so OTP cannot compact the adjacent identical trace entries.
descend_odd(N) ->
    {Count, Trace} = descend(N - 1),
    {Count + 1, Trace}.

stack_words() ->
    {stack_size, Words} = process_info(self(), stack_size),
    Words.

start_ticker() ->
    Pid = self(),
    spawn(fun() -> heartbeat(Pid, 3) end).

heartbeat(_, 0) -> ok;
heartbeat(Parent, N) ->
    erlang:yield(),
    Parent ! heartbeat,
    heartbeat(Parent, N - 1).

expect_heartbeats(0) -> ok;
expect_heartbeats(N) ->
    receive heartbeat -> expect_heartbeats(N - 1)
    after 0 -> erlang:error({missing_heartbeats, N})
    end.
