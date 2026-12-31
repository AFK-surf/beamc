-module(otp29_inet).
-export([main/0]).

%% Interface requests of the inet driver (inet:getiflist/0, inet:ifget/2; cowboy's
%% get_loopback_mtu reads the loopback MTU this way).
main() ->
    {ok, S} = prim_inet:open(udp, inet, dgram),
    {ok, Names} = prim_inet:getiflist(S),
    erlang:display({loopback_listed, lists:member("lo", Names)}),
    erlang:display({ifget_lo, prim_inet:ifget(S, "lo", [addr, mtu, flags, netmask, broadaddr, hwaddr])}),
    erlang:display({ifget_atom_name, prim_inet:ifget(S, lo, [mtu])}),
    erlang:display({ifget_missing, prim_inet:ifget(S, "nonexistent0", [mtu, addr])}),
    erlang:display({ifget_bad_option, prim_inet:ifget(S, "lo", [bogus])}),
    prim_inet:close(S),
    closed_by_other().

%% A port another process closes ends with reason normal: its non-trapping owner gets no
%% 'EXIT' message (ssl:close of a listen socket from an acceptor task, as mint's tests do).
closed_by_other() ->
    Self = self(),
    Owner = spawn(fun() ->
        {ok, L} = prim_inet:open(tcp, inet, stream),
        Self ! {port, L},
        receive go -> ok end,
        receive after 100 -> ok end,
        {messages, Ms} = process_info(self(), messages),
        Self ! {owner_mailbox, [element(1, M) || M <- Ms, is_tuple(M)]}
    end),
    L = receive {port, P} -> P after 5000 -> erlang:error(no_port) end,
    Closer = spawn(fun() -> erlang:port_close(L) end),
    Ref = monitor(process, Closer),
    receive {'DOWN', Ref, process, Closer, _} -> ok end,
    Owner ! go,
    receive {owner_mailbox, Box} -> erlang:display({port_closed_by_other, Box}) after 5000 -> erlang:error(no_mailbox) end,
    closed_by_other_trapping().

%% The same with an owner trapping exits: it gets {'EXIT', Port, normal}.
closed_by_other_trapping() ->
    Self = self(),
    Owner = spawn(fun() ->
        process_flag(trap_exit, true),
        {ok, L} = prim_inet:open(tcp, inet, stream),
        Self ! {port, L},
        receive go -> ok end,
        receive after 100 -> ok end,
        {messages, Ms} = process_info(self(), messages),
        Self ! {owner_mailbox, [{element(1, M), element(3, M)} || M <- Ms, is_tuple(M), tuple_size(M) =:= 3]}
    end),
    L = receive {port, P} -> P after 5000 -> erlang:error(no_port) end,
    Closer = spawn(fun() -> erlang:port_close(L) end),
    Ref = monitor(process, Closer),
    receive {'DOWN', Ref, process, Closer, _} -> ok end,
    Owner ! go,
    receive {owner_mailbox, Box} -> erlang:display({port_closed_by_other_trapping, Box}) after 5000 -> erlang:error(no_mailbox) end.
