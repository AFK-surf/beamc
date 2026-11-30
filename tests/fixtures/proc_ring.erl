-module(proc_ring).
-export([ping_pong/1, ring/2]).
ping_pong(N) ->
    Self = self(),
    Pid = spawn(fun() -> pong_loop(Self) end),
    ping_loop(Pid, N).
ping_loop(Pid, 0) ->
    Pid ! stop,
    ok;
ping_loop(Pid, N) ->
    Pid ! {ping, N},
    receive
        {pong, N} -> ping_loop(Pid, N - 1)
    end.
pong_loop(Parent) ->
    receive
        stop -> ok;
        {ping, N} ->
            Parent ! {pong, N},
            pong_loop(Parent)
    end.
ring(N, M) ->
    Self = self(),
    First = lists:foldl(
        fun(_, Next) -> spawn(fun() -> node_loop(Next) end) end,
        Self,
        lists:seq(1, N)
    ),
    First ! {token, M},
    ring_wait(First, M).
ring_wait(First, 0) ->
    First ! stop,
    ok;
ring_wait(First, M) ->
    receive
        {token, 0} ->
            First ! stop,
            ok;
        {token, K} ->
            First ! {token, K - 1},
            ring_wait(First, K - 1)
    end.
node_loop(Next) ->
    receive
        stop -> Next ! stop, ok;
        Msg -> Next ! Msg, node_loop(Next)
    end.
