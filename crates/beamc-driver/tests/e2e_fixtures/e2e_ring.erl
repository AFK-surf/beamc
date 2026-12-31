-module(e2e_ring).
-export([main/0]).

main() ->
    erlang:display(proc_ring:ping_pong(1000)),
    erlang:display(proc_ring:ring(100, 1000)),
    Self = self(),
    P = spawn(fun() -> receive {go, From} -> From ! {reply, second} end end),
    Self ! {noise, 1},
    Self ! {wanted, 2},
    P ! {go, Self},
    erlang:display(receive {reply, X} -> X end),
    erlang:display(receive {wanted, W} -> W end),
    erlang:display(receive {noise, N} -> N end),
    %% The last {token,0} lap races with this receive: wait long enough for it.
    erlang:display(receive Other -> Other after 5000 -> timeout end),
    done.
