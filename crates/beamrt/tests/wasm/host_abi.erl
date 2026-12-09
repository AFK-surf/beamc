%% Guest side of the reactor host ABI v2 test (scripts/test-beamc-wasm-host-abi.py).
%% Each `ctl/2` call asks host_abi.mjs to act between steps and waits for its `go`.
-module(host_abi).
-export([main/0, wasi/0, owner/1]).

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
    Ref = erlang:monitor(port, Ctl),
    ctl_send(Ctl, <<"done">>),
    receive {'DOWN', Ref, port, Ctl, normal} -> ok end,
    [] = erlang:ports(),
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
