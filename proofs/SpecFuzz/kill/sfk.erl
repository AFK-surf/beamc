-module(sfk).
-export([main/0]).
%% A process killed while it waits in receive or while it runs (yields): outcome and the
%% events observable before it.

main() ->
    R = [{Name, catch F()} || {Name, F} <- cases()],
    [erlang:display(X) || X <- R],
    ok.

cases() ->
    [{k1_recv_kill, fun() -> blocked(kill) end},
     {k2_recv_normal, fun() -> blocked(normal) end},
     {k3_recv_custom, fun() -> blocked(custom) end},
     {k4_trap_custom, fun() -> trapping(custom) end},
     {k5_trap_kill, fun() -> trapping(kill) end},
     {k6_busy_kill, fun() -> busy(kill) end},
     {k7_busy_custom, fun() -> busy(custom) end},
     {k8_linked_kill, fun linked_kill/0},
     {k9_self_normal, fun self_normal/0},
     {k10_recv_after_kill, fun() -> timed(kill) end},
     {k11_self_kill, fun() -> self_kill(false) end},
     {k12_trap_self_kill, fun() -> self_kill(true) end}].

wait_down(Ref) ->
    receive {'DOWN', Ref, process, _, Why} -> Why after 5000 -> no_down end.

%% Child sends ready, then waits in receive.
blocked(Sig) ->
    P = self(),
    {C, Ref} = spawn_monitor(fun() -> P ! ready, receive go -> P ! {got, go} end end),
    receive ready -> ok end,
    exit(C, Sig),
    Down1 = receive {'DOWN', Ref, process, _, W} -> {down, W} after 200 -> still_alive end,
    Alive = is_process_alive(C),
    C ! go,
    Got = receive {got, X} -> {got, X} after 500 -> no_reply end,
    Down2 = case Down1 of still_alive -> {down, wait_down(Ref)}; _ -> Down1 end,
    {Down1, Alive, Got, Down2}.

%% Child traps exits and forwards what it receives.
trapping(Sig) ->
    P = self(),
    {C, Ref} = spawn_monitor(fun() ->
        process_flag(trap_exit, true), P ! ready,
        receive M -> P ! {fwd, M} end end),
    receive ready -> ok end,
    exit(C, Sig),
    Fwd = receive {fwd, M} -> {fwd, M} after 500 -> none end,
    {Fwd, wait_down(Ref)}.

%% Child sends a, runs a long loop (many reductions: it yields), then sends b.
busy(Sig) ->
    P = self(),
    {C, Ref} = spawn_monitor(fun() -> P ! a, loop(400000000, 0), P ! b end),
    receive a -> ok end,
    exit(C, Sig),
    Why = wait_down(Ref),
    B = receive b -> got_b after 100 -> no_b end,
    {Why, B}.

loop(0, A) -> A;
loop(N, A) -> loop(N - 1, (A + N) band 16#ffff).

%% A linked child killed; the parent traps exits.
linked_kill() ->
    process_flag(trap_exit, true),
    P = self(),
    C = spawn_link(fun() -> P ! ready, receive _ -> ok end end),
    receive ready -> ok end,
    exit(C, kill),
    R = receive {'EXIT', C, W} -> {exit, W} after 5000 -> none end,
    process_flag(trap_exit, false),
    R.

%% exit(self(), normal) kills a process that does not trap exits.
self_normal() ->
    P = self(),
    {_, Ref} = spawn_monitor(fun() -> P ! before, exit(self(), normal), P ! after_exit end),
    Why = wait_down(Ref),
    Msgs = drain([]),
    {Why, Msgs}.

%% exit(self(), kill) kills the process (reason killed), trapping exits (Trap) or not.
self_kill(Trap) ->
    P = self(),
    {_, Ref} = spawn_monitor(fun() ->
                                     process_flag(trap_exit, Trap),
                                     P ! before, exit(self(), kill), P ! after_exit
                             end),
    Why = wait_down(Ref),
    Msgs = drain([]),
    {Why, Msgs}.

drain(Acc) -> receive M when M =:= before; M =:= after_exit -> drain([M | Acc]) after 100 -> lists:reverse(Acc) end.

%% Child waits in a receive with a timeout.
timed(Sig) ->
    P = self(),
    {C, Ref} = spawn_monitor(fun() -> P ! ready, receive go -> ok after 2000 -> P ! timed_out end end),
    receive ready -> ok end,
    exit(C, Sig),
    Why = wait_down(Ref),
    T = receive timed_out -> timed_out after 2500 -> none end,
    {Why, T}.
