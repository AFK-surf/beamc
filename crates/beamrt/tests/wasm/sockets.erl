-module(sockets).
-export([main/0]).

%% `gen_tcp` and `gen_udp` over host sockets. Run by OTP's boot in every node of sockets.mjs and,
%% as the reference, natively. `ROLE` picks the program.
main() ->
    Role = list_to_atom(os:getenv("ROLE", "local")),
    try role(Role) of
        _ -> erlang:halt(0)
    catch C:R:S ->
        io:format("~p ~p ~p~n", [C, R, S]),
        erlang:halt(1)
    end.

show(Name, F) ->
    Value = try F() catch C:R -> {C, R} end,
    io:format("~p ~0p~n", [Name, Value]).

-define(LOCAL, {127, 0, 0, 1}).

role(local) ->
    show(refused, fun() -> gen_tcp:connect(?LOCAL, 1, [binary]) end),
    show(local_family, fun() -> gen_tcp:listen(0, [{ifaddr, {local, "/none/x"}}]) =/= ok end),
    show(names, fun names/0),
    show(in_use, fun in_use/0),
    show(accept_timeout, fun() -> with_listener([], fun(L, _) -> gen_tcp:accept(L, 20) end) end),
    [show({echo, P}, fun() -> pair([binary, {packet, P}, {active, false}], fun echo/2) end)
     || P <- [1, 2, 4]],
    show(line, fun() -> pair([binary, {packet, line}, {active, false}], fun line/2) end),
    show(recv_timeout, fun() -> pair([binary, {active, false}], fun(C, _) -> gen_tcp:recv(C, 0, 30) end) end),
    show(recv_length, fun() -> pair([binary, {active, false}], fun recv_length/2) end),
    show(active_once, fun() -> pair([binary, {packet, 2}, {active, once}], fun active_once/2) end),
    show(active_n, fun() -> pair([binary, {packet, 2}, {active, 2}], fun active_n/2) end),
    show(closed, fun() -> pair([binary, {active, true}], fun closed/2) end),
    show(half_close, fun() -> pair([binary, {active, false}, {exit_on_close, false}], fun half_close/2) end),
    show(reset, fun() -> pair([binary, {active, false}, {show_econnreset, true}], fun reset/2) end),
    show(closed_send, fun() -> pair([binary, {active, false}], fun closed_send/2) end),
    show(large, fun() -> pair([binary, {active, false}], fun large/2) end),
    show(send_timeout, fun() -> pair([binary, {active, false}, {send_timeout, 50}], fun send_timeout/2) end),
    show(flush, fun flush/0),
    show(options, fun options/0),
    show(udp, fun udp/0),
    show(localhost, fun() -> inet:getaddr("localhost", inet) end),
    show(gethostname, fun() -> {ok, Name} = inet:gethostname(), is_list(Name) end);
%% A server that adds what it is sent, one connection for each client.
role(server) ->
    {ok, L} = gen_tcp:listen(7000, [binary, {packet, 4}, {active, false}, {backlog, 64}]),
    Clients = list_to_integer(os:getenv("CLIENTS")),
    Self = self(),
    [spawn_link(fun() ->
        {ok, S} = gen_tcp:accept(L),
        Self ! {total, sum(S, 0)}
     end) || _ <- lists:seq(1, Clients)],
    Totals = [receive {total, T} -> T end || _ <- lists:seq(1, Clients)],
    io:format("total ~p~n", [lists:sum(Totals)]);
role(client) ->
    {error, nxdomain} = inet:getaddr("nobody", inet),
    {ok, "client" ++ _} = inet:gethostname(),
    S = connect("server", 50),
    [ok = gen_tcp:send(S, <<N:(8 * (1 + N rem 9))>>) || N <- lists:seq(1, 100)],
    {ok, <<Sum:32>>} = begin ok = gen_tcp:send(S, <<>>), gen_tcp:recv(S, 0, 60000) end,
    io:format("sum ~p at ~p~n", [Sum, erlang:monotonic_time(millisecond)]).

connect(Server, Tries) ->
    case gen_tcp:connect(Server, 7000, [binary, {packet, 4}, {active, false}]) of
        {ok, S} -> S;
        {error, econnrefused} when Tries > 0 -> timer:sleep(5), connect(Server, Tries - 1)
    end.

sum(S, Sum) ->
    case gen_tcp:recv(S, 0) of
        {ok, <<>>} -> ok = gen_tcp:send(S, <<Sum:32>>), sum(S, Sum);
        {ok, Bytes} -> sum(S, Sum + binary:decode_unsigned(Bytes));
        {error, closed} -> Sum
    end.

with_listener(Options, F) ->
    {ok, L} = gen_tcp:listen(0, [{ip, ?LOCAL} | Options]),
    {ok, Port} = inet:port(L),
    try F(L, Port) after gen_tcp:close(L) end.

pair(Options, F) ->
    with_listener(Options, fun(L, Port) ->
        {ok, C} = gen_tcp:connect(?LOCAL, Port, Options),
        {ok, S} = gen_tcp:accept(L),
        try F(C, S) after gen_tcp:close(C), gen_tcp:close(S) end
    end).

names() ->
    pair([], fun(C, S) ->
        {ok, Client} = inet:sockname(C),
        {ok, Server} = inet:sockname(S),
        {{ok, Server} =:= inet:peername(C), {ok, Client} =:= inet:peername(S), element(1, Client)}
    end).

in_use() ->
    with_listener([], fun(_, Port) -> gen_tcp:listen(Port, [{ip, ?LOCAL}]) end).

echo(C, S) ->
    [begin
        Data = binary:copy(<<"ab">>, N),
        ok = gen_tcp:send(C, Data),
        {ok, Got} = gen_tcp:recv(S, 0),
        ok = gen_tcp:send(S, [Got]),
        {ok, Data} = gen_tcp:recv(C, 0),
        byte_size(Data)
     end || N <- [0, 1, 100]].

line(C, S) ->
    ok = gen_tcp:send(C, "one\ntwo\nthr"),
    ok = gen_tcp:send(C, "ee\n"),
    [gen_tcp:recv(S, 0) || _ <- "123"].

recv_length(C, S) ->
    Data = binary:copy(<<1, 2, 3, 4>>, 50000),
    spawn_link(fun() -> gen_tcp:send(C, [<<"head">>, Data]) end),
    {ok, Head} = gen_tcp:recv(S, 4),
    {Head, gen_tcp:recv(S, 200000) =:= {ok, Data}}.

messages(S, N, Acc) when N > 0 ->
    receive
        {tcp, S, Data} -> messages(S, N - 1, [Data | Acc]);
        {tcp_passive, S} -> messages(S, N - 1, [passive | Acc]);
        {tcp_closed, S} -> messages(S, N - 1, [closed | Acc])
    after 300 -> lists:reverse([timeout | Acc])
    end;
messages(_, 0, Acc) -> lists:reverse(Acc).

active_once(C, S) ->
    [ok = gen_tcp:send(C, Data) || Data <- ["a", "b"]],
    First = messages(S, 2, []),
    ok = inet:setopts(S, [{active, once}]),
    {First, messages(S, 1, [])}.

active_n(C, S) ->
    [ok = gen_tcp:send(C, Data) || Data <- ["a", "b", "c"]],
    {messages(S, 4, []), inet:getopts(S, [active])}.

closed(C, S) ->
    ok = gen_tcp:send(C, "bye"),
    ok = gen_tcp:close(C),
    {iolist_to_binary([M || M <- collect(S), is_binary(M)]), erlang:port_info(S), gen_tcp:send(S, "x")}.

collect(S) ->
    receive
        {tcp, S, Data} -> [Data | collect(S)];
        {tcp_closed, S} -> receive after 10 -> [closed] end
    end.

half_close(C, S) ->
    ok = gen_tcp:send(C, "question"),
    ok = gen_tcp:shutdown(C, write),
    Question = all(S, []),
    ok = gen_tcp:send(S, "answer"),
    ok = gen_tcp:close(S),
    {Question, all(C, []), gen_tcp:send(C, "more")}.

all(S, Acc) ->
    case gen_tcp:recv(S, 0) of
        {ok, Data} -> all(S, [Acc, Data]);
        {error, closed} -> iolist_to_binary(Acc)
    end.

reset(C, S) ->
    ok = inet:setopts(C, [{linger, {true, 0}}]),
    ok = gen_tcp:close(C),
    gen_tcp:recv(S, 0).

closed_send(C, S) ->
    ok = gen_tcp:close(S),
    until_error(C, 1000).

until_error(C, N) when N > 0 ->
    case gen_tcp:send(C, "x") of
        ok -> timer:sleep(1), until_error(C, N - 1);
        Error -> Error
    end.

large(C, S) ->
    Data = binary:copy(<<"0123456789abcdef">>, 1 bsl 17),
    spawn_link(fun() -> ok = gen_tcp:send(C, Data), ok = gen_tcp:shutdown(C, write) end),
    {byte_size(Data), all(S, []) =:= Data}.

send_timeout(C, _) ->
    fill(C, binary:copy(<<0>>, 1 bsl 20), 100).

fill(C, Data, N) when N > 0 ->
    case gen_tcp:send(C, Data) of
        ok -> fill(C, Data, N - 1);
        Error -> Error
    end.

%% What a process sent before it ended still arrives.
flush() ->
    with_listener([binary, {active, false}], fun(L, Port) ->
        spawn(fun() ->
            {ok, C} = gen_tcp:connect(?LOCAL, Port, [binary]),
            ok = gen_tcp:send(C, binary:copy(<<7>>, 300000))
        end),
        {ok, S} = gen_tcp:accept(L),
        byte_size(all(S, []))
    end).

options() ->
    with_listener([{nodelay, true}, {keepalive, true}], fun(L, _) ->
        ok = inet:setopts(L, [{priority, 3}]),
        inet:getopts(L, [nodelay, keepalive, priority, reuseaddr, packet, active, tos])
    end).

udp() ->
    {ok, A} = gen_udp:open(0, [binary, {ip, ?LOCAL}, {active, false}]),
    {ok, B} = gen_udp:open(0, [binary, {ip, ?LOCAL}, {active, true}]),
    {ok, Pa} = inet:port(A),
    {ok, Pb} = inet:port(B),
    ok = gen_udp:send(A, ?LOCAL, Pb, "ping"),
    From = receive {udp, B, ?LOCAL, Pa, Ping} -> Ping end,
    ok = gen_udp:send(B, ?LOCAL, Pa, [From, "/pong"]),
    {ok, {?LOCAL, Pb, Pong}} = gen_udp:recv(A, 0),
    Timeout = gen_udp:recv(A, 0, 20),
    ok = gen_udp:connect(A, ?LOCAL, Pb),
    ok = gen_udp:send(A, "connected"),
    Connected = receive {udp, B, ?LOCAL, Pa, Data} -> Data end,
    {From, Pong, Timeout, Connected}.
