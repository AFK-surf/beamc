%% Guest side of the reactor host ABI v2 test (scripts/test-beamc-wasm-host-abi.py).
%% Each `ctl/2` call asks host_abi.mjs to act between steps and waits for its `go`.
-module(host_abi).
-export([main/0, wasi/0, owner/1]).

-define(SENDERS, 128).
-define(FRAME_BYTES, 32768).

main() ->
    env_seeded_before_init(),
    Ctl = erlang:open_port({host, "ctl"}, [binary]),
    ctl(Ctl, <<"env">>),
    "late" = os:getenv("LATE"),
    false = os:getenv("SEED"),
    false = os:getenv("GONE"),
    rejected_opens(),
    random(Ctl),
    guest_closes(Ctl),
    host_exits(Ctl),
    busy_senders(Ctl, command),
    busy_senders(Ctl, bang),
    busy_closes(Ctl),
    busy_order(Ctl),
    busy_fair(Ctl),
    due_timers(Ctl),
    Ref = erlang:monitor(port, Ctl),
    ctl_send(Ctl, <<"done">>),
    receive {'DOWN', Ref, port, Ctl, normal} -> ok end,
    [] = erlang:ports(),
    last_frames().

%% The last process ends with frames queued at a busy port: the program exits only after the
%% host took all four and the close of the port its exit brings.
last_frames() ->
    P = open("busy:last"),
    [F1, F2, F3, F4] = [<<I, 0:(?FRAME_BYTES * 8)>> || I <- [1, 2, 3, 4]],
    P ! {self(), {command, F1}},
    P ! {self(), {command, F2}},
    P ! {self(), {command, F3}},
    P ! {self(), {command, F4}},
    ok.

%% WASI uses its own environ and random_get.
wasi() ->
    32 = byte_size(rand(32)),
    Big = rand(100000),
    100000 = byte_size(Big),
    true = Big =/= binary:copy(<<0>>, 100000),
    false = os:getenv("BEAMC_HOST_ABI_MISSING"),
    true = os:putenv("BEAMC_HOST_ABI", "wasi"),
    "wasi" = os:getenv("BEAMC_HOST_ABI"),
    ok.

env_seeded_before_init() ->
    "before" = os:getenv("SEED"),
    [252, 10003] = os:getenv("UNI"),
    false = os:getenv("GONE"),
    false = os:getenv("NOPE"),
    "dflt" = os:getenv("NOPE", "dflt"),
    "before" = os:getenv("SEED", "dflt"),
    true = member("SEED=before", os:getenv()),
    true = member({"SEED", "before"}, os:env()),
    true = os:putenv("PUT", "1"),
    "1" = os:getenv("PUT"),
    true = member({"PUT", "1"}, os:env()),
    true = os:putenv("PUT", ""),
    "" = os:getenv("PUT"),
    true = os:unsetenv("PUT"),
    false = os:getenv("PUT"),
    true = os:unsetenv("PUT"),
    badarg = error_of(fun() -> os:putenv("", "x") end),
    badarg = error_of(fun() -> os:putenv("A=B", "x") end),
    badarg = error_of(fun() -> os:putenv("A", [0]) end),
    badarg = error_of(fun() -> os:unsetenv("") end),
    ok.

rejected_opens() ->
    Before = erlang:ports(),
    enoent = error_of(fun() -> erlang:open_port({host, "deny:2"}, [binary]) end),
    eacces = error_of(fun() -> erlang:open_port({host, "deny:3"}, [binary]) end),
    econnreset = error_of(fun() -> erlang:open_port({host, "deny:8"}, [binary]) end),
    eio = error_of(fun() -> erlang:open_port({host, "deny:77"}, [binary]) end),
    eio = error_of(fun() -> erlang:open_port({host, "deny:-5"}, [binary]) end),
    [] = erlang:ports() -- Before,
    [] = Before -- erlang:ports(),
    {links, Links} = erlang:process_info(self(), links),
    [] = [L || L <- Links, is_port(L), not member(L, Before)],
    ok.

random(Ctl) ->
    <<>> = rand(0),
    Small = rand(16),
    Big = rand(100000),
    ctl(Ctl, <<"rand", Small/binary, Big/binary>>),
    low_entropy = error_of(fun() -> rand(16) end),
    badarg = error_of(fun() -> rand(-1) end),
    ctl(Ctl, <<"rand-ok">>),
    16 = byte_size(rand(16)),
    ok.

%% Calls through a variable module, so the program does not link OTP's crypto.
rand(N) ->
    Crypto = list_to_atom("crypto"),
    Crypto:strong_rand_bytes(N).

%% Each guest close path notifies the host once, after the port's last command.
guest_closes(Ctl) ->
    P1 = open("close:port_close"),
    true = erlang:port_command(P1, <<"last">>),
    true = erlang:port_close(P1),
    badarg = error_of(fun() -> erlang:port_close(P1) end),
    P2 = open("close:message"),
    P2 ! {self(), close},
    receive {P2, closed} -> ok end,
    Self = self(),
    {Owner, Down} = spawn_monitor(fun() ->
        P = open("close:owner_exit"),
        true = erlang:port_command(P, <<"last">>),
        Self ! {owner_port, P}
    end),
    receive {owner_port, _} -> ok end,
    receive {'DOWN', Down, process, Owner, normal} -> ok end,
    process_flag(trap_exit, true),
    P4 = open("close:exit_signal"),
    true = exit(P4, boom),
    receive {'EXIT', P4, boom} -> ok end,
    process_flag(trap_exit, false),
    [] = erlang:ports() -- [Ctl],
    ctl(Ctl, <<"closed">>).

host_exits(Ctl) ->
    process_flag(trap_exit, true),
    Self = self(),
    %% Normal: an owner that traps exits gets nothing, other links and monitors do.
    Calm = spawn(?MODULE, owner, [Self]),
    P0 = receive {port, Calm, CalmPort} -> CalmPort end,
    true = link(P0),
    Mon0 = erlang:monitor(port, P0),
    ctl(Ctl, <<"exit:0">>),
    receive {'DOWN', Mon0, port, P0, normal} -> ok end,
    receive {'EXIT', P0, normal} -> ok end,
    Calm ! {check, Self},
    {none, []} = receive {Calm, Reply, CalmLinks} -> {Reply, CalmLinks} end,
    true = is_process_alive(Calm),
    exit(Calm, kill),
    %% Failure: an owner that does not trap exits ends with the reason.
    Victim = spawn(fun() ->
        P = open("exit:1"),
        Self ! {port, self(), P},
        receive never -> ok end
    end),
    P1 = receive {port, Victim, VictimPort} -> VictimPort end,
    VictimMon = erlang:monitor(process, Victim),
    PortMon = erlang:monitor(port, P1),
    ctl(Ctl, <<"exit:1">>),
    receive {'DOWN', PortMon, port, P1, eio} -> ok end,
    receive {'DOWN', VictimMon, process, Victim, eio} -> ok end,
    process_flag(trap_exit, false),
    [] = erlang:ports() -- [Ctl],
    %% Ports a process owns and the host ends normally leave no links behind.
    Many = [open("many") || _ <- lists_seq(16)],
    ctl(Ctl, <<"exit:many">>),
    [] = erlang:ports() -- [Ctl],
    {links, Links} = erlang:process_info(self(), links),
    [] = [L || L <- Links, is_port(L), L =/= Ctl],
    [] = [P || P <- Many, member(P, erlang:ports())],
    ok.

%% A busy port: the host answers `HOST_BUSY` to a `busy:` port once it took 64 KiB of it in
%% a step (never to its first command of a step). 128 senders each send a 32 KiB first
%% frame and a short second one in the same step: every frame arrives, without `eio`, each
%% sender's in order, and the host checks that no step was idle while a frame waited.

busy_senders(Ctl, How) ->
    Self = self(),
    P = open("busy:" ++ atom_to_list(How)),
    Pids = [spawn(fun() -> send_frames(How, P, Self, I) end) || I <- lists_seq(?SENDERS)],
    [receive {sent, Pid} -> ok end || Pid <- Pids],
    %% Queued behind every frame queued before it, so it returns once they are sent.
    true = erlang:port_command(P, <<"sync">>),
    ctl(Ctl, <<"busy:", (atom_to_binary(How))/binary>>),
    true = erlang:port_close(P).

send_frames(command, P, Parent, I) ->
    true = erlang:port_command(P, <<I:16, 1, 0:(?FRAME_BYTES * 8)>>),
    true = erlang:port_command(P, <<I:16, 2>>),
    Parent ! {sent, self()};
send_frames(bang, P, Parent, I) ->
    P ! {Parent, {command, <<I:16, 1, 0:(?FRAME_BYTES * 8)>>}},
    P ! {Parent, {command, <<I:16, 2>>}},
    Parent ! {sent, self()}.

%% The host keeps a `hold:` port busy, every command refused, until `release:`.
busy_closes(Ctl) ->
    Self = self(),
    %% Closing a busy port: waiting `port_command`s raise `badarg`, as OTP aborts the
    %% output tasks of a port that ends; a `!` sender goes on.
    P = open("hold:close"),
    Waiters = [spawn(fun() -> Self ! {self(), error_of(fun() -> erlang:port_command(P, <<I>>) end)} end)
               || I <- lists_seq(4)],
    Banger = spawn(fun() -> P ! {Self, {command, <<"bang">>}}, Self ! {self(), sent} end),
    receive after 10 -> ok end,
    false = erlang:port_command(P, <<"nosuspend">>, [nosuspend]),
    nosuspend = erlang:send(P, {Self, {command, <<"nosuspend">>}}, [nosuspend]),
    true = erlang:port_close(P),
    [badarg = receive {W, R} -> R end || W <- Waiters],
    receive {Banger, sent} -> ok end,
    ctl(Ctl, <<"check:hold:close">>),
    %% `!` then `close` from one sender: the close reaches the port after the command.
    X = spawn(fun() ->
        Q = open("hold:x"),
        Self ! {x_port, self()},
        Q ! {self(), {command, <<"x">>}},
        Q ! {self(), close},
        receive {Q, closed} -> Self ! {x_closed, self()} end
    end),
    receive {x_port, X} -> ok end,
    receive after 10 -> ok end,
    ctl(Ctl, <<"release:hold:x">>),
    receive {x_closed, X} -> ok end,
    ctl(Ctl, <<"check:x">>),
    %% A queued command is the port's: it is sent even though its sender was killed.
    K = open("hold:kill"),
    Y = spawn(fun() -> K ! {Self, {command, <<"y">>}}, receive never -> ok end end),
    receive after 10 -> ok end,
    YMon = erlang:monitor(process, Y),
    exit(Y, kill),
    receive {'DOWN', YMon, process, Y, killed} -> ok end,
    ctl(Ctl, <<"release:hold:kill">>),
    true = erlang:port_command(K, <<"sync">>),
    ctl(Ctl, <<"check:kill">>),
    true = erlang:port_close(K),
    ok.

%% One sender's signals to a port stay in order behind its own queued ops, as OTP moves a
%% signal behind its caller's tasks in the busy queue; the host sees each command before the
%% close that follows it.
busy_order(Ctl) ->
    Self = self(),
    %% The owner exits right after its `!`: the command, then the close its exit brings.
    %% Until then the port stays open, and data the host delivers to it is taken and dropped.
    O = spawn(fun() -> Q = open("hold:owner_exit"), Self ! {o_port, self()}, Q ! {self(), {command, <<"o">>}} end),
    OMon = erlang:monitor(process, O),
    receive {o_port, O} -> ok end,
    receive {'DOWN', OMon, process, O, normal} -> ok end,
    ctl(Ctl, <<"deliver:hold:owner_exit">>),
    ctl(Ctl, <<"release:hold:owner_exit">>),
    receive after 10 -> ok end,
    ctl(Ctl, <<"check:hold:owner_exit">>),
    %% `exit(Port, Reason)` after the sender's own command.
    process_flag(trap_exit, true),
    E = open("hold:exit"),
    spawn(fun() -> E ! {Self, {command, <<"e">>}}, exit(E, boom) end),
    receive after 10 -> ok end,
    ctl(Ctl, <<"release:hold:exit">>),
    receive {'EXIT', E, boom} -> ok end,
    process_flag(trap_exit, false),
    ctl(Ctl, <<"check:hold:exit">>),
    %% Commands to two busy ports, then a close of the first: the close waits for the
    %% first port's command, whichever port is released first.
    A = open("hold:a"),
    B = open("hold:b"),
    spawn(fun() -> A ! {Self, {command, <<"a">>}}, B ! {Self, {command, <<"b">>}}, A ! {Self, close} end),
    receive after 10 -> ok end,
    ctl(Ctl, <<"release:hold:b">>),
    receive after 10 -> ok end,
    ctl(Ctl, <<"release:hold:a">>),
    receive {A, closed} -> ok end,
    ctl(Ctl, <<"check:hold:a">>),
    true = erlang:port_close(B),
    %% `port_close/1` runs after the caller's own queued command.
    V = spawn(fun() ->
        Q = open("hold:port_close"),
        Self ! {v_port, self()},
        Q ! {self(), {command, <<"v">>}},
        true = erlang:port_close(Q),
        Self ! {v_closed, self()}
    end),
    receive {v_port, V} -> ok end,
    receive after 10 -> ok end,
    ctl(Ctl, <<"release:hold:port_close">>),
    receive {v_closed, V} -> ok end,
    ctl(Ctl, <<"check:hold:port_close">>).

%% Two `fair:` ports share the host's step budget. 40 senders queue on the first, then one on
%% the second: the second is sent within a few steps, not after the first port's whole queue.
busy_fair(Ctl) ->
    Self = self(),
    FA = open("fair:a"),
    FB = open("fair:b"),
    As = [spawn(fun() -> true = erlang:port_command(FA, <<I:16, 0:(?FRAME_BYTES * 8)>>), Self ! {sent, self()} end)
          || I <- lists_seq(40)],
    Bs = spawn(fun() -> true = erlang:port_command(FB, <<"b", 0:(?FRAME_BYTES * 8)>>), Self ! {sent, self()} end),
    [receive {sent, P} -> ok end || P <- [Bs | As]],
    ctl(Ctl, <<"check:fair">>),
    true = erlang:port_close(FA),
    true = erlang:port_close(FB).

%% Timers due together fire within the step's budget: host_abi.mjs steps the frozen clock to
%% their deadline with small budgets.
due_timers(Ctl) ->
    erts_debug:set_internal_state(available_internal_state, true),
    %% Three timers, a budget of 1: one fires a step.
    [erlang:send_after(1000, host_abi_nobody, tick) || _ <- [1, 2, 3]],
    ctl(Ctl, <<"timers:budget">>),
    %% A process woken by the first of six timers due together runs before the other five
    %% have all fired: timers leave half the budget to runnable processes.
    Self = self(),
    P = spawn(fun() ->
        Due = erlang:monotonic_time(millisecond) + 1000,
        erlang:send_after(Due, self(), wake, [{abs, true}]),
        Self ! {due, self(), Due},
        receive wake -> ok end,
        Self ! {left, self(), erts_debug:get_internal_state(timer_wheel_len)}
    end),
    Due = receive {due, P, D} -> D end,
    [erlang:send_after(Due, host_abi_nobody, tick, [{abs, true}]) || _ <- [1, 2, 3, 4, 5]],
    ctl(Ctl, <<"timers:fair">>),
    Left = receive {left, P, L} -> L end,
    erlang:display({timers_left_when_woken_process_ran, Left}),
    true = Left > 0.

lists_seq(0) -> [];
lists_seq(N) -> [N | lists_seq(N - 1)].

owner(Parent) ->
    process_flag(trap_exit, true),
    P = open("exit:0"),
    Parent ! {port, self(), P},
    receive
        {check, From} ->
            Reply = receive Other -> {got, Other} after 0 -> none end,
            {links, Links} = erlang:process_info(self(), links),
            From ! {self(), Reply, Links}
    end,
    receive never -> ok end.

open(Name) ->
    erlang:open_port({host, Name}, [binary]).

ctl(Ctl, Request) ->
    ctl_send(Ctl, Request),
    receive {Ctl, {data, <<"go">>}} -> ok end.

ctl_send(Ctl, Request) ->
    true = erlang:port_command(Ctl, Request).

member(X, [X | _]) -> true;
member(X, [_ | T]) -> member(X, T);
member(_, []) -> false.

error_of(Fun) ->
    try Fun() of
        Value -> {returned, Value}
    catch
        error:Reason -> Reason
    end.
