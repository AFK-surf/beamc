%% WebSocket client through the host: one beamc:ws/1 port per connection. The calling
%% process owns the port; its exit closes the connection. The JavaScript side is wsDriver
%% in @beamc/wasm/net.
%%
%% guest -> host  <<1, Flags:8, RecvWin:32, Url:str, Protocols:strs, Headers:kv>> CONNECT,
%%                <<2, Data>> TEXT, <<3, Data>> BINARY (the last or only piece of a message),
%%                <<4, Data>> FRAGMENT (an earlier piece), <<5, Code:16, Reason>> CLOSE,
%%                <<16#0F, Bytes:32>> CREDIT
%% host -> guest  <<16#81, Protocol:str, Extensions:str>> OPEN, <<16#82/16#83/16#84, Data>>
%%                as above, <<16#85, Code:16, Clean:8, Reason>> CLOSED, <<16#8F, Bytes:32>>
%%                CREDIT, <<255, Reason:str, Message:str>> ERROR
-module(beamc_wasm_ws).

-export([connect/2, send/2, send/3, recv/2, close/3, close/1, protocol/1]).

-define(CONNECT, 1).
-define(TEXT, 2).
-define(BINARY, 3).
-define(FRAGMENT, 4).
-define(CLOSE, 5).
-define(OPEN, 16#81).
-define(TEXT_IN, 16#82).
-define(BINARY_IN, 16#83).
-define(FRAGMENT_IN, 16#84).
-define(CLOSED, 16#85).
-define(CREDIT_TO_GUEST, 16#8F).
-define(ERROR, 16#FF).
-define(DEFAULT_WINDOW, 262144).
-define(CHUNK, 65535).
-define(PIECES(Port), {?MODULE, pieces, Port}).
-define(PROTOCOL(Port), {?MODULE, protocol, Port}).

-type options() :: #{protocols => [iodata()],
                     headers => [{iodata(), iodata()}],
                     window => 1..16#FFFFFFFF,
                     timeout => timeout(),
                     port_name => iodata()}.
-type message() :: {text, binary()} | {binary, binary()}.
-export_type([options/0, message/0]).

%% Connects and waits for the handshake: {ok, Port} once the connection is open.
-spec connect(iodata(), options()) -> {ok, port()} | {error, term()}.
connect(Url, Options) ->
    Window = maps:get(window, Options, ?DEFAULT_WINDOW),
    is_integer(Window) andalso Window > 0 andalso Window =< 16#FFFFFFFF orelse error(badarg),
    Frame = [<<?CONNECT, 0, Window:32>>, beamc_wasm_frame:str(Url),
             beamc_wasm_frame:strs(maps:get(protocols, Options, [])),
             beamc_wasm_frame:kv(maps:get(headers, Options, []))],
    case beamc_wasm_port:open(maps:get(port_name, Options, "beamc:ws/1")) of
        {ok, Port} ->
            case beamc_wasm_port:command(Port, Frame) of
                ok -> await_open(Port, maps:get(timeout, Options, infinity));
                {error, Reason} ->
                    close(Port),
                    {error, Reason}
            end;
        Error ->
            Error
    end.

await_open(Port, Timeout) ->
    receive
        {Port, {data, <<?OPEN, Rest/binary>> = Frame}} ->
            case beamc_wasm_frame:decode([str, str], Rest) of
                {ok, [Protocol, _Extensions]} ->
                    put(?PROTOCOL(Port), Protocol),
                    {ok, Port};
                _ ->
                    close(Port),
                    {error, {badframe, Frame}}
            end;
        {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
            beamc_wasm_port:add_credit(Port, Bytes),
            await_open(Port, Timeout);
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

%% The subprotocol the server chose, or <<>>.
-spec protocol(port()) -> binary().
protocol(Port) ->
    case get(?PROTOCOL(Port)) of
        undefined -> <<>>;
        Protocol -> Protocol
    end.

%% Sends a message within the host's credit, waiting for credit as needed. A connection that
%% has ended is an error that says how: {error, {closed, Code, Reason, Clean}}, or the host's
%% {error, {Reason, Message}}.
-spec send(port(), message()) -> ok | timeout | {error, term()}.
send(Port, Message) ->
    send(Port, Message, infinity).

-spec send(port(), message(), timeout()) -> ok | timeout | {error, term()}.
send(Port, {Type, Data}, Timeout) when Type =:= text; Type =:= binary ->
    Last = case Type of text -> ?TEXT; binary -> ?BINARY end,
    send_pieces(Port, Last, iolist_to_binary(Data), beamc_wasm_port:deadline(Timeout)).

send_pieces(Port, Last, Data, Deadline) ->
    Size = byte_size(Data),
    case Size =:= 0 of
        true ->
            %% An empty message is a frame too: it costs 1 of credit.
            case await_credit(Port, Deadline) of
                {ok, _} ->
                    0 = beamc_wasm_port:take_credit(Port, 0),
                    command(Port, <<Last>>);
                Other ->
                    Other
            end;
        false ->
            case await_credit(Port, Deadline) of
                {ok, _} ->
                    N = beamc_wasm_port:take_credit(Port, min(?CHUNK, Size)),
                    <<Piece:N/binary, Rest/binary>> = Data,
                    Op = case Rest of <<>> -> Last; _ -> ?FRAGMENT end,
                    case command(Port, [Op, Piece]) of
                        ok when Rest =:= <<>> -> ok;
                        ok -> send_pieces(Port, Last, Rest, Deadline);
                        Error -> Error
                    end;
                Other ->
                    Other
            end
    end.

command(Port, Frame) ->
    case beamc_wasm_port:command(Port, Frame) of
        ok -> ok;
        Error -> ended(Port, Error)
    end.

await_credit(Port, Deadline) ->
    beamc_wasm_port:await_credit(Port, beamc_wasm_port:remaining(Deadline), fun(Error) -> ended(Port, Error) end).

%% The host has ended the port: the answer is how the connection ended, if it said so.
ended(Port, Error) ->
    receive
        {Port, {data, <<?CLOSED, Code:16, Clean, Reason/binary>>}} ->
            finish(Port, {error, {closed, Code, Reason, Clean =:= 1}})
    after 0 ->
        finish(Port, beamc_wasm_port:ended(Port, Error))
    end.

%% The next message, or how the connection ended. Reading grants the host credit for more.
-spec recv(port(), timeout()) ->
          message() | {closed, non_neg_integer(), binary(), boolean()} | timeout | {error, term()}.
recv(Port, Timeout) ->
    receive
        {Port, {data, <<?FRAGMENT_IN, Data/binary>>}} ->
            case beamc_wasm_port:received(Port, byte_size(Data), ok) of
                ok ->
                    put(?PIECES(Port), [Data | pieces(Port)]),
                    recv(Port, Timeout);
                Error ->
                    finish(Port, Error)
            end;
        {Port, {data, <<?TEXT_IN, Data/binary>>}} ->
            received(Port, Data, text);
        {Port, {data, <<?BINARY_IN, Data/binary>>}} ->
            received(Port, Data, binary);
        {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
            beamc_wasm_port:add_credit(Port, Bytes),
            recv(Port, Timeout);
        {Port, {data, <<?CLOSED, Code:16, Clean, Reason/binary>>}} ->
            finish(Port, {closed, Code, Reason, Clean =:= 1});
        {Port, {data, <<?ERROR, Body/binary>>}} ->
            finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
        {Port, {data, Frame}} ->
            close(Port),
            {error, {badframe, Frame}};
        {'DOWN', _, port, Port, Reason} ->
            finish(Port, {error, {port_exit, Reason}})
    after Timeout ->
        timeout
    end.

pieces(Port) ->
    case get(?PIECES(Port)) of
        undefined -> [];
        Pieces -> Pieces
    end.

received(Port, Data, Kind) ->
    case beamc_wasm_port:received(Port, byte_size(Data), ok) of
        ok -> {Kind, message(Port, Data)};
        Error -> finish(Port, Error)
    end.

message(Port, Last) ->
    case erase(?PIECES(Port)) of
        undefined -> Last;
        Pieces -> iolist_to_binary(lists:reverse([Last | Pieces]))
    end.

%% Starts the closing handshake: 1000 or 3000-4999, a reason of at most 123 bytes. Keep
%% calling recv/2: messages the peer sent before its close still arrive, then {closed, ...}.
-spec close(port(), 1000 | 3000..4999, iodata()) -> ok | {error, term()}.
close(Port, Code, Reason) ->
    Bin = iolist_to_binary(Reason),
    (Code =:= 1000 orelse (Code >= 3000 andalso Code =< 4999)) andalso byte_size(Bin) =< 123
        orelse error(badarg),
    command(Port, <<?CLOSE, Code:16, Bin/binary>>).

%% Drops the connection at once.
-spec close(port()) -> ok.
close(Port) ->
    finish(Port, beamc_wasm_port:close(Port)).

finish(Port, Result) ->
    erase(?PIECES(Port)),
    erase(?PROTOCOL(Port)),
    beamc_wasm_port:finish(Port, Result).
