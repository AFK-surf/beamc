-module(otp29_trace).
-export([main/0, worker/1, child/1]).

%% erlang:trace/3, trace_info/2 and global call patterns of resolved calls.
main() ->
    erlang:display({match_spec_test_empty_body,
                    erlang:match_spec_test([a, b], [{[a, '_'], [], []}], trace)}),
    procs(),
    set_on_spawn(),
    messages(),
    calls(),
    erlang:display({untrace_all, is_integer(erlang:trace(all, false, [all]))}).

start(Flags) ->
    Self = self(),
    W = spawn(?MODULE, worker, [Self]),
    1 = erlang:trace(W, true, Flags),
    W.

%% The worker runs the functions it is sent, then reports.
worker(Parent) ->
    receive
        {run, F} -> F(), Parent ! {done, self()}, worker(Parent);
        stop -> ok
    end.

child(Parent) ->
    receive stop -> Parent ! {child_stopped, self()} end.

run(W, F) ->
    W ! {run, F},
    receive {done, W} -> ok after 5000 -> erlang:error(run_timeout) end.

%% Every trace message (and only those) received within a short quiet period.
events() ->
    receive
        T when element(1, T) =:= trace -> [T | events()]
    after 200 -> []
    end.

name(Names, T) when is_pid(T) ->
    case lists:keyfind(T, 1, Names) of
        {_, N} -> N;
        false -> other_pid
    end;
name(Names, T) when is_tuple(T) -> list_to_tuple(name(Names, tuple_to_list(T)));
name(Names, [H | T]) -> [name(Names, H) | name(Names, T)];
name(_, 'receive') -> recv;
name(_, T) -> T.

procs() ->
    Self = self(),
    W = start([procs]),
    run(W, fun() ->
        C = spawn_link(?MODULE, child, [Self]),
        put(child, C),
        true = register(otp29_trace_child, C),
        unlink(C),
        true = unregister(otp29_trace_child),
        C ! stop,
        receive after 50 -> ok end
    end),
    C = receive {child_stopped, Pid} -> Pid after 5000 -> erlang:error(child_timeout) end,
    erlang:display({trace_info_flags, erlang:trace_info(W, flags)}),
    erlang:display({trace_info_tracer, erlang:trace_info(W, tracer) =:= {tracer, Self}}),
    W ! stop,
    Events = lists:sort(name([{W, w}, {C, c}, {Self, main}], events())),
    erlang:display({procs, Events}),
    erlang:display({trace_info_dead, erlang:trace_info(W, flags)}).

set_on_spawn() ->
    Self = self(),
    W = start([procs, set_on_spawn]),
    run(W, fun() ->
        C = spawn(fun() -> D = spawn(?MODULE, child, [Self]), D ! stop end),
        put(c, C)
    end),
    D = receive {child_stopped, Pid} -> Pid after 5000 -> erlang:error(child_timeout) end,
    W ! stop,
    Events = name([{W, w}, {Self, main}, {D, d}], events()),
    Spawns = [{Tag, Who} || {trace, Who, Tag, _, _} <- Events, Tag =:= spawn],
    erlang:display({set_on_spawn, lists:sort(Spawns)}).

messages() ->
    Self = self(),
    W = start([send, 'receive']),
    W ! hello,
    run(W, fun() ->
        receive hello -> ok end,
        Self ! {from_worker, 1},
        Dead = spawn(fun() -> ok end),
        Ref = monitor(process, Dead),
        receive {'DOWN', Ref, process, Dead, _} -> ok end,
        Dead ! ignored
    end),
    receive {from_worker, 1} -> ok end,
    W ! stop,
    Events = name([{W, w}, {Self, main}], events()),
    Kept = [E || E <- Events, not is_done(E), not is_down(E)],
    erlang:display({messages, Kept}).

is_done({trace, _, send, {done, _}, _}) -> true;
is_done({trace, _, recv, {run, _}}) -> true;
is_done({trace, _, recv, stop}) -> true;
is_done(_) -> false.

is_down({trace, _, recv, {'DOWN', _, _, _, _}}) -> true;
is_down(_) -> false.

calls() ->
    erlang:display({pattern_reverse, erlang:trace_pattern({lists, reverse, 1}, true, [global])}),
    erlang:display({pattern_member, erlang:trace_pattern({lists, member, 2}, [{[a, '_'], [], []}], [global])}),
    erlang:display({pattern_ets_new, erlang:trace_pattern({ets, new, 2}, [{[otp29_trace_tab, '_'], [], []}], [global])}),
    erlang:display({trace_info_traced, erlang:trace_info({lists, reverse, 1}, traced)}),
    erlang:display({trace_info_ms, erlang:trace_info({lists, member, 2}, match_spec)}),
    erlang:display({trace_info_untraced, erlang:trace_info({lists, sort, 1}, traced)}),
    Self = self(),
    W = start([call]),
    run(W, fun() ->
        %% A module the compiler cannot know: static calls are not traced here.
        put(otp29_trace_module, lists),
        M = get(otp29_trace_module),
        [2, 1] = apply(M, reverse, [[1, 2]]),
        true = M:member(a, [a]),
        false = M:member(b, [a]),
        T = ets:new(otp29_trace_tab, []),
        ets:delete(T),
        T2 = ets:new(otp29_trace_other, []),
        ets:delete(T2)
    end),
    W ! stop,
    Events = name([{W, w}, {Self, main}], events()),
    erlang:display({calls, Events}),
    erlang:display({unpattern, erlang:trace_pattern({lists, reverse, 1}, false, []),
                    erlang:trace_pattern({lists, member, 2}, false, [global]),
                    erlang:trace_pattern({ets, new, 2}, false, [])}),
    erlang:display({trace_info_cleared, erlang:trace_info({lists, reverse, 1}, traced)}).
