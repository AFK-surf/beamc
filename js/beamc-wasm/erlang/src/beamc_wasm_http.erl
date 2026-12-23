%% Outbound HTTP through the host's fetch: one beamc:http/1 port per exchange. The calling
%% process owns the port, so its exit aborts the request; a timeout closes the port too. The
%% JavaScript side is httpDriver in @beamc/wasm/net.
%%
%% guest -> host  <<1, Flags:8, RecvWin:32, Method:str, Url:str, Headers:kv, Body/binary>> REQUEST
%%                (Flags bit 0: the body streams as <<2, Data/binary>> BODY frames within the
%%                host's credit, then <<3>> END; bit 1: do not follow redirects),
%%                <<16#0F, Bytes:32>> CREDIT
%% host -> guest  <<16#81, Status:16, Url:str, Headers:kv>> RESPONSE,
%%                <<16#82, Data/binary>> BODY, <<16#83>> END, <<16#8F, Bytes:32>> CREDIT,
%%                <<255, Reason:str, Message:str>> ERROR
%%
%% Headers are [{Name, Value}] binaries, in order, with repeated names (set-cookie) kept
%% apart. Host input never creates atoms.
-module(beamc_wasm_http).

-export([request/4, request/5, open/4, send_body/3, finish_body/1, recv/2, close/1]).

-define(REQUEST, 1).
-define(BODY, 2).
-define(END, 3).
-define(STREAM_BODY, 1).
-define(REDIRECT_MANUAL, 2).
-define(RESPONSE, 16#81).
-define(RESPONSE_BODY, 16#82).
-define(RESPONSE_END, 16#83).
-define(CREDIT_TO_GUEST, 16#8F).
-define(ERROR, 16#FF).
-define(DEFAULT_WINDOW, 262144).
%% An inline body above this many bytes streams instead, so the REQUEST frame stays small.
-define(INLINE_BODY, 32768).
%% Data bytes per BODY frame: a frame is at most 64 KiB with its op byte.
-define(CHUNK, 65535).

-type headers() :: [{binary(), binary()}].
-type options() :: #{port_name => iodata(),
                     body => iodata(),
                     stream_body => boolean(),
                     window => 1..16#FFFFFFFF,
                     redirect => follow | manual,
                     timeout => timeout()}.
-type error_reason() :: timeout
                      | {binary(), binary()}
                      | {port_exit, term()}
                      | {badframe, binary()}
                      | atom().
-export_type([headers/0, options/0, error_reason/0]).

%% Sends a request and collects the whole response.
-spec request(iodata(), iodata(), headers(), iodata()) ->
          {ok, non_neg_integer(), headers(), binary()} | {error, error_reason()}.
request(Method, Url, Headers, Body) ->
    request(Method, Url, Headers, Body, #{}).

-spec request(iodata(), iodata(), headers(), iodata(), options()) ->
          {ok, non_neg_integer(), headers(), binary()} | {error, error_reason()}.
request(Method, Url, Headers, Body, Options) ->
    Deadline = beamc_wasm_port:deadline(maps:get(timeout, Options, infinity)),
    Stream = iolist_size(Body) > ?INLINE_BODY,
    Open = case Stream of
               true -> Options#{stream_body => true, body => <<>>};
               false -> Options#{body => Body}
           end,
    case open(Method, Url, Headers, Open) of
        {ok, Port} ->
            Sent = case Stream of
                       true -> upload(Port, iolist_to_binary(Body), Deadline);
                       false -> ok
                   end,
            case Sent of
                ok -> collect(Port, Deadline, undefined, []);
                %% The server answered before taking the whole body.
                {response, Status, _Url, RespHeaders} ->
                    collect(Port, Deadline, {Status, RespHeaders}, []);
                Error -> Error
            end;
        {error, _} = Error ->
            Error
    end.

%% Sends the body within the host's credit. A response that comes first ends the upload: the
%% server will not read more, and waiting for credit would deadlock with a response larger
%% than the window.
upload(Port, <<>>, _Deadline) ->
    finish_body(Port);
upload(Port, Data, Deadline) ->
    case beamc_wasm_port:credit(Port) of
        0 ->
            receive
                {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
                    beamc_wasm_port:add_credit(Port, Bytes),
                    upload(Port, Data, Deadline);
                {Port, {data, <<?RESPONSE, Status:16, Rest/binary>> = Frame}} ->
                    case beamc_wasm_frame:decode([str, kv], Rest) of
                        {ok, [Url, Headers]} -> {response, Status, Url, Headers};
                        {error, badframe} ->
                            close(Port),
                            {error, {badframe, Frame}}
                    end;
                {Port, {data, <<?ERROR, Body/binary>>}} ->
                    beamc_wasm_port:finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
                {'DOWN', _, port, Port, Reason} ->
                    ended(Port, {error, {port_exit, Reason}})
            after beamc_wasm_port:remaining(Deadline) ->
                close(Port),
                {error, timeout}
            end;
        _ ->
            N = beamc_wasm_port:take_credit(Port, min(?CHUNK, byte_size(Data))),
            <<Chunk:N/binary, Rest/binary>> = Data,
            case beamc_wasm_port:command(Port, [?BODY, Chunk]) of
                ok -> upload(Port, Rest, Deadline);
                Error -> ended(Port, Error)
            end
    end.

collect(Port, Deadline, Head, Acc) ->
    case recv(Port, beamc_wasm_port:remaining(Deadline)) of
        {response, Status, _Url, Headers} -> collect(Port, Deadline, {Status, Headers}, Acc);
        {data, Data} -> collect(Port, Deadline, Head, [Data | Acc]);
        eof ->
            {Status, Headers} = Head,
            {ok, Status, Headers, iolist_to_binary(lists:reverse(Acc))};
        timeout ->
            close(Port),
            {error, timeout};
        {error, _} = Error -> Error
    end.

%% Opens the exchange and sends REQUEST. With stream_body, send the body with send_body/3
%% and finish_body/1. Then read the response with recv/2.
-spec open(iodata(), iodata(), headers(), options()) -> {ok, port()} | {error, error_reason()}.
open(Method, Url, Headers, Options) ->
    Window = maps:get(window, Options, ?DEFAULT_WINDOW),
    %% A streamed body comes from send_body/3: an inline one as well would be lost.
    maps:get(stream_body, Options, false) andalso iolist_size(maps:get(body, Options, <<>>)) > 0
        andalso error(badarg),
    is_integer(Window) andalso Window > 0 andalso Window =< 16#FFFFFFFF orelse error(badarg),
    Flags = case maps:get(stream_body, Options, false) of true -> ?STREAM_BODY; false -> 0 end
        bor case maps:get(redirect, Options, follow) of manual -> ?REDIRECT_MANUAL; follow -> 0 end,
    Frame = iolist_to_binary([<<?REQUEST, Flags, Window:32>>, beamc_wasm_frame:str(Method),
                              beamc_wasm_frame:str(Url), beamc_wasm_frame:kv(Headers),
                              maps:get(body, Options, <<>>)]),
    case beamc_wasm_port:open(maps:get(port_name, Options, "beamc:http/1")) of
        {ok, Port} ->
            case beamc_wasm_port:command(Port, Frame) of
                ok -> {ok, Port};
                {error, Reason} ->
                    close(Port),
                    {error, Reason}
            end;
        Error ->
            Error
    end.

%% Sends upload data within the host's credit, waiting for credit as needed. ok as well when
%% the whole response came first: the rest of the body is dropped, and recv/2 reads the response.
-spec send_body(port(), iodata(), timeout()) -> ok | timeout | {error, error_reason()}.
send_body(Port, Data, Timeout) ->
    send_chunks(Port, iolist_to_binary(Data), beamc_wasm_port:deadline(Timeout)).

send_chunks(_Port, <<>>, _Deadline) -> ok;
send_chunks(Port, Data, Deadline) ->
    case answered(Port) of
        true -> ok;
        false -> send_chunk(Port, Data, Deadline)
    end.

send_chunk(Port, Data, Deadline) ->
    case beamc_wasm_port:await_credit(Port, beamc_wasm_port:remaining(Deadline),
                                      fun(Error) -> ended(Port, Error) end) of
        {ok, _} ->
            N = beamc_wasm_port:take_credit(Port, min(?CHUNK, byte_size(Data))),
            <<Chunk:N/binary, Rest/binary>> = Data,
            case beamc_wasm_port:command(Port, [?BODY, Chunk]) of
                ok -> send_chunks(Port, Rest, Deadline);
                Error -> ended(Port, Error)
            end;
        Other ->
            Other
    end.

%% Ends a streamed upload.
-spec finish_body(port()) -> ok | {error, error_reason()}.
finish_body(Port) ->
    case beamc_wasm_port:command(Port, <<?END>>) of
        ok -> ok;
        Error -> ended(Port, Error)
    end.

%% The host has ended the port. With the whole response sent that is ok, as for send_body/3.
%% Else the answer is the host's error, or Error if it gave none.
ended(Port, Error) ->
    case answered(Port) of
        true -> ok;
        false -> beamc_wasm_port:finish(Port, beamc_wasm_port:ended(Port, Error))
    end.

%% Whether the host has sent the whole response and so ended the port: it has no use for the
%% rest of the body, and grants no more credit to wait for. The response stays in the mailbox
%% for recv/2.
answered(Port) ->
    receive
        {Port, {data, <<?RESPONSE_END>>}} = End ->
            %% Last again, and without a 'DOWN' before it for recv/2 to take first.
            beamc_wasm_port:unmonitor(Port),
            self() ! End,
            true
    after 0 ->
        false
    end.

%% The next part of the response. Body data grants its size back to the host as credit.
-spec recv(port(), timeout()) ->
          {response, non_neg_integer(), binary(), headers()} | {data, binary()} | eof
        | timeout | {error, error_reason()}.
recv(Port, Timeout) ->
    receive
        {Port, {data, <<?RESPONSE_BODY, Data/binary>>}} ->
            beamc_wasm_port:received(Port, byte_size(Data), {data, Data});
        {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
            beamc_wasm_port:add_credit(Port, Bytes),
            recv(Port, Timeout);
        {Port, {data, <<?RESPONSE, Status:16, Rest/binary>> = Frame}} ->
            case beamc_wasm_frame:decode([str, kv], Rest) of
                {ok, [Url, Headers]} -> {response, Status, Url, Headers};
                {error, badframe} ->
                    close(Port),
                    {error, {badframe, Frame}}
            end;
        {Port, {data, <<?RESPONSE_END>>}} ->
            beamc_wasm_port:finish(Port, eof);
        {Port, {data, <<?ERROR, Body/binary>>}} ->
            beamc_wasm_port:finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
        {Port, {data, Frame}} ->
            close(Port),
            {error, {badframe, Frame}};
        {'DOWN', _, port, Port, Reason} ->
            beamc_wasm_port:finish(Port, {error, {port_exit, Reason}})
    after Timeout ->
        timeout
    end.

%% Cancels the exchange; the host aborts the fetch.
-spec close(port()) -> ok.
close(Port) ->
    beamc_wasm_port:close(Port).
