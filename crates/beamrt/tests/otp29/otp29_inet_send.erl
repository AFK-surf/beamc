-module(otp29_inet_send).
-export([main/0]).

%% The TCP send queue of the inet driver (watermarks, busy port, send_timeout,
%% send_timeout_close, errors after a queued send was answered), the `buffer` option and
%% `reuseport` on a local socket.
main() ->
    buffer_opts(),
    watermarks(),
    recbuf_read_size(),
    queued_send_then_reset(),
    nosuspend_busy(),
    send_timeout_keeps_queue(),
    send_timeout_close_passive(),
    send_timeout_close_active(),
    local_reuseport().

tcp() ->
    {ok, S} = prim_inet:open(tcp, inet, stream),
    S.

%% A connected pair whose server side does not read: the client's small send buffer and
%% the server's small receive buffer keep the kernel from taking a large send at once.
pair(ClientOpts) ->
    L = tcp(),
    ok = prim_inet:setopts(L, [{active, false}, {recbuf, 4096}]),
    {ok, _} = prim_inet:bind(L, {127, 0, 0, 1}, 0),
    ok = prim_inet:listen(L),
    {ok, {_, Port}} = prim_inet:sockname(L),
    C = tcp(),
    ok = prim_inet:setopts(C, [{active, false}, {mode, binary}, {sndbuf, 4096} | ClientOpts]),
    ok = prim_inet:connect(C, {127, 0, 0, 1}, Port, 5000),
    {ok, S} = prim_inet:accept(L, 5000),
    ok = prim_inet:setopts(S, [{mode, binary}]),
    {L, C, S}.

close_all(Sockets) -> [prim_inet:close(S) || S <- Sockets].

big() -> list_to_binary(lists:duplicate(1048576, $a)).

%% Reads N bytes from S.
drain(_, 0) -> ok;
drain(S, N) ->
    case prim_inet:recv(S, 0, 5000) of
        {ok, Data} -> drain(S, N - byte_size(Data));
        Error -> Error
    end.

buffer_opts() ->
    S = tcp(),
    erlang:display({buffer_default, prim_inet:getopts(S, [buffer])}),
    ok = prim_inet:setopts(S, [{recbuf, 65536}]),
    erlang:display({buffer_raised_by_recbuf, prim_inet:getopts(S, [buffer])}),
    ok = prim_inet:setopts(S, [{recbuf, 1000}]),
    erlang:display({buffer_not_lowered_by_recbuf, prim_inet:getopts(S, [buffer])}),
    ok = prim_inet:setopts(S, [{buffer, 1024}]),
    ok = prim_inet:setopts(S, [{recbuf, 100000}]),
    erlang:display({explicit_buffer_kept, prim_inet:getopts(S, [buffer])}),
    ok = prim_inet:setopts(S, [{buffer, 0}]),
    erlang:display({buffer_at_least_one, prim_inet:getopts(S, [buffer])}),
    prim_inet:close(S).

watermarks() ->
    S = tcp(),
    erlang:display({watermark_defaults, prim_inet:getopts(S, [high_watermark, low_watermark])}),
    ok = prim_inet:setopts(S, [{high_watermark, 1000}]),
    erlang:display({high_lowers_low, prim_inet:getopts(S, [high_watermark, low_watermark])}),
    ok = prim_inet:setopts(S, [{low_watermark, 5000}]),
    erlang:display({low_raises_high, prim_inet:getopts(S, [high_watermark, low_watermark])}),
    prim_inet:close(S).

%% recbuf without buffer sets the size of each read.
recbuf_read_size() ->
    {L, C, S} = pair([]),
    ok = prim_inet:setopts(S, [{recbuf, 16384}]),
    ok = prim_inet:send(C, list_to_binary(lists:duplicate(40000, $b))),
    receive after 300 -> ok end,
    ok = prim_inet:setopts(S, [{active, true}]),
    Sizes = sizes(S, 40000),
    erlang:display({recbuf_read_size, lists:max(Sizes), lists:sum(Sizes)}),
    close_all([C, S, L]).

sizes(_, 0) -> [];
sizes(S, Left) ->
    receive
        {tcp, S, Data} -> [byte_size(Data) | sizes(S, Left - byte_size(Data))]
    after 2000 -> [timeout]
    end.

%% A send the kernel takes only part of is answered at once; the peer's reset reaches the
%% next send and receive.
queued_send_then_reset() ->
    {L, C, S} = pair([]),
    Self = self(),
    spawn(fun() -> Self ! {sent, prim_inet:send(C, big())} end),
    Sent = receive {sent, R} -> R after 3000 -> still_waiting end,
    %% Closing with unread data resets the connection.
    prim_inet:close(S),
    receive after 300 -> ok end,
    Next = prim_inet:send(C, <<"x">>),
    Recv = prim_inet:recv(C, 0, 1000),
    erlang:display({queued_send_then_reset, Sent, Next, Recv}),
    close_all([C, L]).

%% A send onto a queue that reaches the high watermark waits; the port is busy meanwhile.
nosuspend_busy() ->
    {L, C, S} = pair([]),
    Self = self(),
    ok = prim_inet:send(C, big()),
    spawn(fun() -> Self ! {second, prim_inet:send(C, <<"y">>)} end),
    receive after 200 -> ok end,
    Waiting = receive {second, R0} -> {answered, R0} after 0 -> waiting end,
    Busy = prim_inet:send(C, <<"z">>, [nosuspend]),
    Drained = drain(S, 1048576 + 1),
    Second = receive {second, R} -> R after 5000 -> still_waiting end,
    Empty = prim_inet:recv(S, 0, 200),
    erlang:display({nosuspend_busy, Waiting, Busy, Drained, Second, Empty}),
    close_all([C, S, L]).

%% send_timeout answers {error, timeout}; the data stays queued and the socket open.
send_timeout_keeps_queue() ->
    {L, C, S} = pair([{send_timeout, 200}]),
    ok = prim_inet:send(C, big()),
    TimedOut = prim_inet:send(C, <<"y">>),
    Drained = drain(S, 1048576 + 1),
    After = prim_inet:send(C, <<"w">>),
    Got = prim_inet:recv(S, 1, 1000),
    erlang:display({send_timeout_keeps_queue, TimedOut, Drained, After, Got}),
    close_all([C, S, L]).

%% send_timeout_close closes a passive socket on the timeout.
send_timeout_close_passive() ->
    {L, C, S} = pair([{send_timeout, 200}, {send_timeout_close, true}]),
    ok = prim_inet:send(C, big()),
    TimedOut = prim_inet:send(C, <<"y">>),
    Name = element(1, prim_inet:sockname(C)),
    erlang:display({send_timeout_close_passive, TimedOut, Name, is_list(erlang:port_info(C))}),
    close_all([C, S, L]).

%% An active socket also tells its owner, and the port ends (exit_on_close).
send_timeout_close_active() ->
    {L, C, S} = pair([{send_timeout, 200}, {send_timeout_close, true}]),
    ok = prim_inet:send(C, big()),
    ok = prim_inet:setopts(C, [{active, true}]),
    TimedOut = prim_inet:send(C, <<"y">>),
    Closed = receive {tcp_closed, C} -> tcp_closed after 1000 -> none end,
    receive after 100 -> ok end,
    erlang:display({send_timeout_close_active, TimedOut, Closed, erlang:port_info(C)}),
    close_all([S, L]).

%% reuseport on a local socket is ignored; a second bind to the path fails as usual.
local_reuseport() ->
    Path = "otp29_inet_send_" ++ integer_to_list(erlang:system_time()) ++ ".sock",
    Listen = fun() ->
        {ok, S} = prim_inet:open(tcp, local, stream),
        Set = prim_inet:setopts(S, [{reuseport, true}]),
        Bound = prim_inet:bind(S, {local, Path}, 0),
        {S, Set, Bound}
    end,
    {A, SetA, BoundA} = Listen(),
    ListenA = prim_inet:listen(A),
    {B, SetB, BoundB} = Listen(),
    erlang:display({local_reuseport, SetA, BoundA, ListenA, SetB, BoundB}),
    close_all([A, B]).
