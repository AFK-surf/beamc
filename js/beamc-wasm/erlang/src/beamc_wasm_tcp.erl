%% TCP and TLS client through the host, in the manner of gen_tcp: one beamc:tcp/1 port per
%% connection. The calling process owns the port; its exit closes the connection. The
%% JavaScript side is tcpDriver in @beamc/wasm/net, with nodeTcp or workersTcp.
%%
%% guest -> host  <<1, Tls:8, RecvWin:32, Port:16, Host:str, ServerName:str, Alpn:strs>>
%%                CONNECT (Tls 0 plain, 1 TLS, 2 plain until STARTTLS), <<2, Data>> DATA,
%%                <<3>> SHUTDOWN, <<4>> STARTTLS, <<5>> READ, <<16#0F, Bytes:32>> CREDIT
%% host -> guest  <<16#81, Remote:str, Alpn:str>> CONNECTED, <<16#82, Data>> DATA, <<16#83>>
%%                EOF, <<16#84>> TLS_READY, <<16#85>> CLOSED, <<16#86>> READ_DONE,
%%                <<16#8F, Bytes:32>> CREDIT, <<255, Reason:str, Message:str>> ERROR
%%
%% Before a STARTTLS upgrade the host reads the socket only for a READ, once each, and says
%% READ_DONE when that read is delivered: recv sends a READ when it has nothing to deliver
%% and none is outstanding. starttls/2 refuses to upgrade over plaintext not yet read, or a
%% read still outstanding: that plaintext would pass for data from inside TLS.
-module(beamc_wasm_tcp).

-export([connect/3, send/2, send/3, recv/2, message/2, shutdown/1, starttls/2, close/1, remote/1, alpn/1]).

-define(CONNECT, 1).
-define(DATA, 2).
-define(SHUTDOWN, 3).
-define(STARTTLS, 4).
-define(READ, 5).
-define(CONNECTED, 16#81).
-define(DATA_IN, 16#82).
-define(EOF, 16#83).
-define(TLS_READY, 16#84).
-define(CLOSED, 16#85).
-define(READ_DONE, 16#86).
-define(CREDIT_TO_GUEST, 16#8F).
-define(ERROR, 16#FF).
-define(DEFAULT_WINDOW, 262144).
-define(CHUNK, 65535).
-define(INFO(Port), {?MODULE, info, Port}).
%% Before a STARTTLS upgrade: idle, or reading (a READ is outstanding).
-define(PULL(Port), {?MODULE, pull, Port}).
%% The peer's EOF came: recv answers eof again without waiting.
-define(EOF_SEEN(Port), {?MODULE, eof, Port}).

-type options() :: #{tls => off | on | starttls,
                     server_name => iodata(),
                     alpn => [iodata()],
                     window => 1..16#FFFFFFFF,
                     timeout => timeout(),
                     port_name => iodata()}.
-export_type([options/0]).

%% Connects: {ok, Port} once connected (and, with tls => on, once TLS is up).
-spec connect(iodata(), 1..65535, options()) -> {ok, port()} | {error, term()}.
connect(Host, PortNumber, Options) when is_integer(PortNumber), PortNumber >= 1, PortNumber =< 65535 ->
    Window = maps:get(window, Options, ?DEFAULT_WINDOW),
    is_integer(Window) andalso Window > 0 andalso Window =< 16#FFFFFFFF orelse error(badarg),
    Tls = case maps:get(tls, Options, off) of off -> 0; on -> 1; starttls -> 2 end,
    Frame = [<<?CONNECT, Tls, Window:32, PortNumber:16>>, beamc_wasm_frame:str(Host),
             beamc_wasm_frame:str(maps:get(server_name, Options, <<>>)),
             beamc_wasm_frame:strs(maps:get(alpn, Options, []))],
    case beamc_wasm_port:open(maps:get(port_name, Options, "beamc:tcp/1")) of
        {ok, Port} ->
            Tls =:= 2 andalso put(?PULL(Port), idle),
            case beamc_wasm_port:command(Port, Frame) of
                ok -> await_connected(Port, maps:get(timeout, Options, infinity));
                {error, Reason} ->
                    close(Port),
                    {error, Reason}
            end;
        Error ->
            Error
    end.

await_connected(Port, Timeout) ->
    receive
        {Port, {data, <<?CONNECTED, Rest/binary>> = Frame}} ->
            case beamc_wasm_frame:decode([str, str], Rest) of
                {ok, [Remote, Alpn]} ->
                    put(?INFO(Port), {Remote, Alpn}),
                    {ok, Port};
                _ ->
                    close(Port),
                    {error, {badframe, Frame}}
            end;
        {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
            beamc_wasm_port:add_credit(Port, Bytes),
            await_connected(Port, Timeout);
        {Port, {data, <<?ERROR, Body/binary>>}} ->
            finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
        {Port, {data, Frame}} ->
            close(Port),
            {error, {badframe, Frame}};
        {'DOWN', _, port, Port, Reason} ->
            finish(Port, {error, {port_exit, Reason}})
    after Timeout ->
        close(Port),
        {error, timeout}
    end.

%% The peer's address as the host reports it.
-spec remote(port()) -> binary().
remote(Port) ->
    {Remote, _} = get(?INFO(Port)),
    Remote.

%% The ALPN protocol TLS negotiated, or <<>>.
-spec alpn(port()) -> binary().
alpn(Port) ->
    {_, Alpn} = get(?INFO(Port)),
    Alpn.

%% Sends data within the host's credit, waiting for credit as needed. A connection that has
%% ended is {error, closed}, or the host's {error, {Reason, Message}}.
-spec send(port(), iodata()) -> ok | timeout | {error, term()}.
send(Port, Data) ->
    send(Port, Data, infinity).

-spec send(port(), iodata(), timeout()) -> ok | timeout | {error, term()}.
send(Port, Data, Timeout) ->
    send_chunks(Port, iolist_to_binary(Data), beamc_wasm_port:deadline(Timeout)).

send_chunks(_Port, <<>>, _Deadline) -> ok;
send_chunks(Port, Data, Deadline) ->
    case beamc_wasm_port:await_credit(Port, beamc_wasm_port:remaining(Deadline),
                                      fun(Error) -> ended(Port, Error) end) of
        {ok, _} ->
            N = beamc_wasm_port:take_credit(Port, min(?CHUNK, byte_size(Data))),
            <<Chunk:N/binary, Rest/binary>> = Data,
            case command(Port, [?DATA, Chunk]) of
                ok -> send_chunks(Port, Rest, Deadline);
                Error -> Error
            end;
        Other ->
            Other
    end.

command(Port, Frame) ->
    case beamc_wasm_port:command(Port, Frame) of
        ok -> ok;
        Error -> ended(Port, Error)
    end.

%% The host has ended the port: the answer is how the connection ended, if it said so.
ended(Port, Error) ->
    receive
        {Port, {data, <<?CLOSED>>}} -> finish(Port, {error, closed})
    after 0 ->
        finish(Port, beamc_wasm_port:ended(Port, Error))
    end.

%% Received data, eof once the peer sends no more, or closed once both directions ended.
%% Reading grants the host credit for more. After eof, recv does not wait: it answers closed
%% or the error if the port has ended meanwhile, else eof again. Frames are handled by
%% message/2; recv waits for them, and before a STARTTLS upgrade asks for a read when nothing
%% is there.
-spec recv(port(), timeout()) -> {ok, binary()} | eof | closed | timeout | {error, term()}.
recv(Port, Timeout) ->
    case get(?EOF_SEEN(Port)) =:= true of
        true -> recv_loop(Port, beamc_wasm_port:deadline(0), eof);
        false -> recv_loop(Port, beamc_wasm_port:deadline(Timeout), timeout)
    end.

%% What is there comes first; else, before an upgrade, ask for a read (once), then wait
%% until Deadline: internal frames do not extend it. On is what a wait that times out
%% answers.
recv_loop(Port, Deadline, On) ->
    receive
        {Port, {data, _}} = Msg -> recv_result(Port, Deadline, On, message(Port, Msg));
        {'DOWN', _, port, Port, _} = Msg -> recv_result(Port, Deadline, On, message(Port, Msg))
    after 0 ->
        case On =:= timeout andalso get(?PULL(Port)) =:= idle of
            true ->
                case ask_read(Port) of
                    ok -> recv_wait(Port, Deadline, On);
                    {error, closed} -> closed;
                    Error -> Error
                end;
            false ->
                recv_wait(Port, Deadline, On)
        end
    end.

recv_wait(Port, Deadline, On) ->
    receive
        {Port, {data, _}} = Msg -> recv_result(Port, Deadline, On, message(Port, Msg));
        {'DOWN', _, port, Port, _} = Msg -> recv_result(Port, Deadline, On, message(Port, Msg))
    after beamc_wasm_port:remaining(Deadline) ->
        On
    end.

%% An internal frame: look again, which asks for the next read once a read is delivered.
recv_result(Port, Deadline, On, ignore) -> recv_loop(Port, Deadline, On);
recv_result(_Port, _Deadline, _On, Result) -> Result.

%% What a message of the port's means, for a process that receives the port's messages
%% itself, as with gen_tcp's active mode (a gen_server's handle_info, say). The same handling
%% as recv/2: data grants the host credit back, so calling this is consuming it, and data
%% still in the mailbox stays within the receive window. ignore is an internal frame (credit,
%% a read delivered), already handled; unknown is a message that is not this connection's,
%% {'EXIT', Port, _} included (a process that traps exits gets it after the result that ended
%% the connection was delivered: ignore it). Before a STARTTLS upgrade nothing is read unless
%% asked: use recv/2 until starttls/2 has returned, as message/2 never asks for a read and no
%% data would arrive. Use the connection in the process that
%% connected it (in a gen_server, connect in init/1): its state is in that process.
-spec message(port(), term()) -> {ok, binary()} | eof | closed | {error, term()} | ignore | unknown.
message(Port, {Port, {data, <<?DATA_IN, Data/binary>>}}) ->
    received(Port, Data);
message(Port, {Port, {data, <<?READ_DONE>>}}) ->
    get(?PULL(Port)) =:= undefined orelse put(?PULL(Port), idle),
    ignore;
message(Port, {Port, {data, <<?EOF>>}}) ->
    get(?PULL(Port)) =:= undefined orelse put(?PULL(Port), idle),
    put(?EOF_SEEN(Port), true),
    eof;
message(Port, {Port, {data, <<?CLOSED>>}}) ->
    finish(Port, closed);
message(Port, {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}}) ->
    beamc_wasm_port:add_credit(Port, Bytes),
    ignore;
message(Port, {Port, {data, <<?ERROR, Body/binary>>}}) ->
    finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
message(Port, {Port, {data, Frame}}) ->
    close(Port),
    {error, {badframe, Frame}};
message(Port, {'DOWN', _, port, Port, Reason}) ->
    finish(Port, {error, {port_exit, Reason}});
message(_Port, _Msg) ->
    unknown.

received(Port, Data) ->
    case beamc_wasm_port:received(Port, byte_size(Data), {ok, Data}) of
        {ok, Data} -> {ok, Data};
        Error -> finish(Port, Error)
    end.

ask_read(Port) ->
    case get(?PULL(Port)) of
        reading -> ok;
        idle ->
            put(?PULL(Port), reading),
            command(Port, <<?READ>>)
    end.

%% Half-closes: no more data from this side. Reading goes on until eof.
-spec shutdown(port()) -> ok | {error, term()}.
shutdown(Port) ->
    command(Port, <<?SHUTDOWN>>).

%% Upgrades a connection opened with tls => starttls. Send nothing until it returns. Fails,
%% and closes, with {error, read_outstanding} if a read is still outstanding (a recv timed
%% out waiting for it), and with {error, plaintext_after_starttls} if plaintext the peer sent
%% is not all read: data not taken with recv, or data arriving during the upgrade.
-spec starttls(port(), timeout()) -> ok | timeout | {error, term()}.
starttls(Port, Timeout) ->
    case plaintext_left(Port) of
        none ->
            case command(Port, <<?STARTTLS>>) of
                ok -> await_tls(Port, Timeout);
                Error -> Error
            end;
        Left ->
            close(Port),
            {error, Left}
    end.

plaintext_left(Port) ->
    receive
        {Port, {data, <<?READ_DONE>>}} ->
            put(?PULL(Port), idle),
            plaintext_left(Port);
        {Port, {data, <<?DATA_IN, _/binary>>}} -> plaintext_after_starttls;
        {Port, {data, <<?EOF>>}} -> plaintext_after_starttls
    after 0 ->
        case get(?PULL(Port)) of
            reading -> read_outstanding;
            _ -> none
        end
    end.

await_tls(Port, Timeout) ->
    receive
        {Port, {data, <<?TLS_READY>>}} ->
            erase(?PULL(Port)),
            ok;
        {Port, {data, <<Op, _/binary>>}} when Op =:= ?DATA_IN; Op =:= ?EOF; Op =:= ?READ_DONE ->
            close(Port),
            {error, plaintext_after_starttls};
        {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
            beamc_wasm_port:add_credit(Port, Bytes),
            await_tls(Port, Timeout);
        {Port, {data, <<?ERROR, Body/binary>>}} ->
            finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
        {'DOWN', _, port, Port, Reason} ->
            finish(Port, {error, {port_exit, Reason}})
    after Timeout ->
        close(Port),
        {error, timeout}
    end.

%% Drops the connection at once.
-spec close(port()) -> ok.
close(Port) ->
    finish(Port, beamc_wasm_port:close(Port)).

finish(Port, Result) ->
    erase(?INFO(Port)),
    erase(?PULL(Port)),
    erase(?EOF_SEEN(Port)),
    beamc_wasm_port:finish(Port, Result).
