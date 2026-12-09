-module(wasm_emitter).
-export([main/0, unbox/1, overflow/2, divide/2, caught/4, guarded/1]).

main() ->
    exceptions(8),
    {kept, 17} = after_gc(17),
    erlang:display(ok).

exceptions(0) -> ok;
exceptions(N) ->
    Root = {retained, N, [N|N]},
    Root = caught(unbox, 2, 0, Root),
    Root = caught(unbox, bad_input, 0, Root),
    Root = caught(overflow, 1.0e308, 1.0e308, Root),
    Root = caught(divide, 1.0, 0.0, Root),
    2.0 = unbox(2.0),
    3.0 = guarded(2.0),
    guard_failure = guarded(bad_input),
    exceptions(N - 1).

caught(Op, A, B, Root) ->
    try dispatch(Op, A, B) of
        _ -> unexpected_success
    catch
        error:badarith:Trace -> check_trace(Op, Trace, Root)
    end.

check_trace(Function, [{?MODULE, Function, Arity, Location}|_], Root) ->
    Arity = case Function of unbox -> 1; _ -> 2 end,
    {line, Line} = lists:keyfind(line, 1, Location),
    erlang:display({error, badarith, Function, Arity, Line}),
    Root.

dispatch(unbox, A, _) -> unbox(A);
dispatch(overflow, A, B) -> overflow(A, B);
dispatch(divide, A, B) -> divide(A, B).

%% The fixture assembler removes float/1 so fmove receives the original term.
unbox(X) ->
    float(X) + 0.0.

overflow(A, B) when is_float(A), is_float(B) ->
    A * B.

divide(A, B) when is_float(A), is_float(B) ->
    A / B.

guarded(X) when is_float(X) ->
    X + 1.0;
guarded(_) ->
    guard_failure.

after_gc(X) ->
    true = erlang:garbage_collect(),
    Tuple = {kept, X},
    {garbage_collection, Info} = process_info(self(), garbage_collection),
    {minor_gcs, Minor} = lists:keyfind(minor_gcs, 1, Info),
    {fullsweep_after, Limit} = lists:keyfind(fullsweep_after, 1, Info),
    true = Minor < Limit,
    Tuple.
