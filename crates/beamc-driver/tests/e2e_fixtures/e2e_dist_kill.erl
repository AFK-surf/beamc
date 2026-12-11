%% Two nodes over loopback without epmd (this module is also their epmd module, the ports come
%% from E2E_DIST_PORT_<name>): `b` connects to `a`. `b` then links to and monitors processes of
%% `a` (and `a` to processes of `b`) and checks every way such a link or monitor ends: an exit,
%% `unlink/1`, `demonitor/1`, `exit/2`, a process or name that does not exist, a message to an
%% alias; and spawns a process on `a` linked to and monitored by it. Then `b` writes a control message `a` cannot act on: `a` takes the connection down,
%% and `b` connects again. Last, `a` kills the connection's controller, and both see the connection end cleanly:
%% the links and monitors left end with `noconnection`, `nodedown`, no node left, the processes
%% that served it gone, a normal exit. `scripts/test-beamc-dist-kill.py` runs it; OTP 29.1.2
%% prints the same lines.
-module(e2e_dist_kill).
-export([main/1]).
-export([start_link/0, register_node/2, register_node/3, listen_port_please/2,
         port_please/2, port_please/3, address_please/3, names/1]).

start_link() -> ignore.
register_node(Name, Port) -> register_node(Name, Port, inet).
register_node(_Name, _Port, _Family) -> {ok, 1}.
listen_port_please(Name, _Host) -> {ok, port_of(Name)}.
port_please(Name, Host) -> port_please(Name, Host, infinity).
port_please(Name, _Host, _Timeout) -> {port, port_of(Name), 6}.
address_please(_Name, _Host, _Family) -> {ok, {127, 0, 0, 1}}.
names(_Host) -> {error, address}.

port_of(Name) when is_atom(Name) -> port_of(atom_to_list(Name));
port_of(Name) -> list_to_integer(os:getenv("E2E_DIST_PORT_" ++ Name)).

start(Name) ->
    ok = application:set_env(kernel, epmd_module, ?MODULE),
    {ok, _} = net_kernel:start(Name, #{name_domain => shortnames}),
    erlang:set_cookie(e2e_dist_kill_cookie).

peer(Name) ->
    [_, Host] = string:split(atom_to_list(node()), "@"),
    list_to_atom(Name ++ "@" ++ Host).

%% A process that exits with the reason it is sent.
worker() -> receive {exit, Reason} -> exit(Reason) end.

-define(WAIT, 20000).

main(["a"]) ->
    start(a),
    register(a_main, self()),
    ok = net_kernel:monitor_nodes(true),
    io:format("a up~n"),
    B = receive {nodeup, N} -> N after ?WAIT -> exit(no_nodeup) end,
    Base = erlang:system_info(process_count),
    io:format("a: nodeup ~p~n", [B == peer("b")]),
    serve(B, Base, []);
main(["b"]) ->
    start(b),
    A = peer("a"),
    true = net_kernel:connect_node(A),
    monitor_node(A, true),
    process_flag(trap_exit, true),
    {a_main, A} ! {ping, self()},
    receive pong -> io:format("b: pong~n") after ?WAIT -> exit(no_pong) end,
    %% A link exit from a process of `a`.
    P1 = worker_on_a(A),
    link(P1),
    P1 ! {exit, boom},
    io:format("b: link exit ~p~n", [exit_from(P1)]),
    %% A monitor of a process of `a`.
    P2 = worker_on_a(A),
    M2 = monitor(process, P2),
    P2 ! {exit, bye},
    io:format("b: down ~p~n", [down(M2, P2)]),
    %% A monitor of a registered name of `a`; the 'DOWN' names it.
    _ = call(A, {register, a_named}),
    M3 = monitor(process, {a_named, A}),
    {a_named, A} ! {exit, named_bye},
    io:format("b: name down ~p~n", [down(M3, {a_named, A})]),
    %% A name that is not registered.
    M4 = monitor(process, {no_such_name, A}),
    io:format("b: no name down ~p~n", [down(M4, {no_such_name, A})]),
    %% A link to a process of `a` that has exited.
    P5 = worker_on_a(A),
    M5 = monitor(process, P5),
    P5 ! {exit, normal},
    normal = down(M5, P5),
    link(P5),
    io:format("b: dead link exit ~p~n", [exit_from(P5)]),
    %% No link exit after `unlink/1`, no 'DOWN' after `demonitor/1`.
    P6 = worker_on_a(A),
    link(P6),
    unlink(P6),
    M6 = monitor(process, P6),
    D6 = monitor(process, P6),
    true = demonitor(D6),
    P6 ! {exit, late},
    late = down(M6, P6),
    io:format("b: after unlink ~p~n", [receive {'EXIT', P6, _} -> exit; {'DOWN', D6, _, _, _} -> down after 500 -> none end]),
    %% `exit/2` to a process of `a`.
    P7 = worker_on_a(A),
    M7 = monitor(process, P7),
    exit(P7, kill),
    io:format("b: exit/2 ~p~n", [down(M7, P7)]),
    %% A spawn request to `a` with `link` and `monitor` (`DOP_SPAWN_REQUEST`, answered by
    %% `DOP_SPAWN_REPLY`): the link and the monitor are between the new process and this one,
    %% so its exit reaches this process twice, and no process of `a` is linked to it (`a`
    %% keeps serving the connection, and counts its processes at the end). An option `a`
    %% does not know: `badopt`.
    R11 = spawn_request(A, erlang, exit, [spawned_boom], [link, monitor, {reply_tag, spawned}]),
    S11 = receive {spawned, R11, ok, P11} -> P11 after ?WAIT -> exit(no_spawn_reply) end,
    io:format("b: spawn link exit ~p~n", [exit_from(S11)]),
    io:format("b: spawn down ~p~n", [down(R11, S11)]),
    R12 = spawn_request(A, erlang, exit, [x], [{no_such_option, 1}]),
    io:format("b: spawn ~p~n", [receive {spawn_reply, R12, error, E12} -> E12 after ?WAIT -> exit(no_badopt) end]),
    %% `spawn/4`, `spawn_link/4`, `spawn_monitor/4` and `spawn_opt/5` to `a` send a spawn
    %% request and wait for its reply (`erlang:spawn_opt/5`): the process runs on `a`. An option
    %% `a` does not know: `badarg`. A node that cannot be reached: a local process that exits
    %% with `noconnection` (`erts_internal:crasher/6`).
    P13 = spawn_link(A, erlang, exit, [linked_boom]),
    io:format("b: spawn_link/4 ~p ~p~n", [node(P13) =:= A, exit_from(P13)]),
    {P14, M14} = spawn_monitor(A, erlang, exit, [monitored_boom]),
    io:format("b: spawn_monitor/4 ~p ~p~n", [node(P14) =:= A, down(M14, P14)]),
    P15 = spawn(A, erlang, exit, [plain]),
    io:format("b: spawn/4 ~p~n", [node(P15) =:= A]),
    {P16, M16} = spawn_opt(A, erlang, exit, [opt_boom], [monitor]),
    io:format("b: spawn_opt/5 ~p ~p~n", [node(P16) =:= A, down(M16, P16)]),
    io:format("b: spawn_opt/5 ~p~n",
              [try spawn_opt(A, erlang, exit, [x], [{no_such_option, 1}]) catch error:E17 -> E17 end]),
    P18 = spawn_link('nonode@nohost', erlang, exit, [x]),
    io:format("b: spawn_link/4 nonode ~p ~p~n", [node(P18) =:= node(), exit_from(P18)]),
    %% `a` links to and monitors a process of `b`.
    Q = spawn(fun worker/0),
    {a_main, A} ! {watch, Q, self()},
    receive watching -> ok after ?WAIT -> exit(no_watching) end,
    Q ! {exit, from_b},
    receive watched -> ok after ?WAIT -> exit(no_watched) end,
    %% A message to an alias of a process of `a`. The alias is a reference `a` made; `b` keeps
    %% it as it came and sends it back (`DOP_ALIAS_SEND`), and only `a` reads its words. With
    %% one node OTP and the other beamc, this is the round trip of a reference through the
    %% other implementation, in each direction over the two mixed pairings; the monitors
    %% above do the same for references `b` makes (`DOP_MONITOR_P` there, `'DOWN'` back).
    Alias = call(A, alias),
    Alias ! {via_alias, hello},
    receive alias_ok -> io:format("b: alias ok~n") after ?WAIT -> exit(no_alias) end,
    %% A control message `a` cannot act on (an operation that does not exist), written to the
    %% connection under the distribution layer: `a` takes the connection down, both see
    %% `nodedown`, the link left ends with `noconnection`, and a new connection carries
    %% messages again (none is dropped behind a connection left half dead).
    P10 = worker_on_a(A),
    link(P10),
    ready = call(A, bad_frame_next),
    BadCtrl = proplists:get_value(A, erlang:system_info(dist_ctrl)),
    %% `prim_inet:send/2`, not a raw `port_command`: the socket driver's command format
    %% (send header) is the implementation's own, `prim_inet` writes it on both.
    ok = prim_inet:send(BadCtrl, [$p | term_to_binary({9999, bad})]),
    io:format("b: bad frame link exit ~p~n", [exit_from(P10)]),
    receive {nodedown, A} -> io:format("b: bad frame nodedown~n") after ?WAIT -> exit(no_bad_nodedown) end,
    true = net_kernel:connect_node(A),
    monitor_node(A, true),
    {a_main, A} ! {ping, self()},
    receive pong -> io:format("b: pong again~n") after ?WAIT -> exit(no_pong_again) end,
    %% The connection goes down with a link and a monitor left.
    P8 = worker_on_a(A),
    link(P8),
    P9 = worker_on_a(A),
    M9 = monitor(process, P9),
    ok = net_kernel:monitor_nodes(true, #{connection_id => true}),
    {a_main, A} ! kill_connection,
    io:format("b: connection link exit ~p~n", [exit_from(P8)]),
    io:format("b: connection down ~p~n", [down(M9, P9)]),
    receive {nodedown, A} -> io:format("b: nodedown~n") after ?WAIT -> exit(no_nodedown) end,
    DownId = receive {nodedown, A, #{connection_id := Id}} -> Id after ?WAIT -> exit(no_nodedown_id) end,
    ok = net_kernel:monitor_nodes(false, #{connection_id => true}),
    %% `noconnect` with no connection: not sent, and no connection set up (`a` checks `nodes()`).
    %% Nothing on either node sets one up from here; if one is there anyway, the line names the
    %% connection that went down and the ones now there.
    Connected = nodes(connected, #{connection_id => true}),
    case erlang:send({a_main, A}, hello, [noconnect]) of
        noconnect when Connected =:= [] -> io:format("b: noconnect noconnect~n");
        Sent -> io:format("b: noconnect ~p, down ~p, connected ~p~n", [Sent, DownId, Connected])
    end,
    io:format("b: done~n"),
    halt(0).

serve(B, Base, Ws) ->
    receive
        {ping, From} ->
            From ! pong,
            serve(B, Base, Ws);
        {call, From, spawn} ->
            P = spawn(fun worker/0),
            From ! {reply, P},
            serve(B, Base, [P | Ws]);
        {call, From, {register, Name}} ->
            P = spawn(fun worker/0),
            true = register(Name, P),
            From ! {reply, P},
            serve(B, Base, Ws);
        {call, From, alias} ->
            Alias = alias(),
            From ! {reply, Alias},
            receive {via_alias, hello} -> From ! alias_ok after ?WAIT -> exit(no_via_alias) end,
            serve(B, Base, Ws);
        {call, From, bad_frame_next} ->
            From ! {reply, ready},
            receive {nodedown, B} -> io:format("a: bad frame nodedown~n") after ?WAIT -> exit(no_bad_nodedown) end,
            receive {nodeup, B} -> io:format("a: nodeup again~n") after ?WAIT -> exit(no_nodeup_again) end,
            serve(B, Base, Ws);
        {watch, Q, From} ->
            Self = self(),
            Linker = spawn(fun() ->
                                   process_flag(trap_exit, true),
                                   link(Q),
                                   Self ! linked,
                                   receive {'EXIT', Q, R} -> Self ! {link_exit, R} end
                           end),
            receive linked -> ok end,
            M = monitor(process, Q),
            From ! watching,
            receive {link_exit, R1} -> io:format("a: link exit ~p~n", [R1]) end,
            receive {'DOWN', M, process, Q, R2} -> io:format("a: down ~p~n", [R2]) end,
            _ = Linker,
            From ! watched,
            serve(B, Base, Ws);
        kill_connection ->
            %% Kill the connection: its controller and the process reading from it.
            Ctrl = proplists:get_value(B, erlang:system_info(dist_ctrl)),
            exit(Ctrl, kill),
            receive {nodedown, B} -> io:format("a: nodedown~n") after ?WAIT -> exit(no_nodedown) end,
            io:format("a: nodes ~p~n", [nodes()]),
            io:format("a: dist_ctrl ~p~n", [erlang:system_info(dist_ctrl)]),
            %% The workers still waiting (the one `b` monitored is), then the count.
            [exit(W, kill) || W <- Ws],
            timer:sleep(200),
            io:format("a: processes back ~p~n", [erlang:system_info(process_count) =< Base]),
            io:format("a: done~n"),
            halt(0)
    after ?WAIT -> exit(no_request)
    end.

call(A, Request) ->
    {a_main, A} ! {call, self(), Request},
    receive {reply, Reply} -> Reply after ?WAIT -> exit({no_reply, Request}) end.

worker_on_a(A) -> call(A, spawn).

exit_from(P) ->
    receive {'EXIT', P, Reason} -> Reason after ?WAIT -> exit({no_exit, P}) end.

down(M, Object) ->
    receive {'DOWN', M, process, Object, Reason} -> Reason after ?WAIT -> exit({no_down, Object}) end.
