%% Serves inbound requests from the host's ingressDriver (@beamc/wasm/net), BeamDurableObject
%% and handleRequest (@beamc/wasm/workers), and toNodeListener (@beamc/wasm/node).
%%
%% serve/3 starts acceptors. Each opens a beamc:ingress/1 port and sends ACCEPT: the port is
%% a slot, and the port term is the request's id. On REQUEST the acceptor spawns a handler,
%% passes it the port with port_connect/2 and opens the next slot at once, so concurrency is
%% not limited by the number of acceptors. The handler owns the port and is linked to it: when
%% the client goes away the host ends the port with econnreset, which ends a handler that does
%% not trap exits, so an SSE loop or a download stops within a slice.
%%
%% guest -> host  <<1, RecvWin:32, Listener:str>> ACCEPT,
%%                <<2, Flags:8, Status:16, Headers:kv, Body/binary>> RESPONSE (Flags bit 0: the
%%                body streams as <<3, Data/binary>> BODY frames within the host's credit,
%%                then <<5>> END), <<16#0F, Bytes:32>> CREDIT for the request body
%% host -> guest  <<16#81, Flags:8, Method:str, Url:str, Headers:kv, Body/binary>> REQUEST
%%                (Flags bit 0: the body streams as <<16#82, Data/binary>> frames, then
%%                <<16#83>>), <<16#8F, Bytes:32>> CREDIT for a streamed response
-module(beamc_wasm_ingress).

-export([serve/3, read_body/1, read_body/2, read_chunk/2, reply/4, stream_reply/3, send/2,
         send/3, finish/1]).

-define(ACCEPT, 1).
-define(RESPONSE, 2).
-define(BODY, 3).
-define(END, 5).
-define(STREAM, 1).
-define(REQUEST, 16#81).
-define(REQUEST_BODY, 16#82).
-define(REQUEST_END, 16#83).
-define(CREDIT_TO_GUEST, 16#8F).
-define(STATE(Port), {?MODULE, body, Port}).
-define(INLINE_BODY, 32768).
-define(CHUNK, 65535).
-define(BODY_WINDOW, 65536).

-type headers() :: [{binary(), binary()}].
-type request() :: #{port := port(),
                     method := binary(),
                     url := binary(),
                     headers := headers(),
                     body := binary() | stream}.
-type options() :: #{acceptors => pos_integer(), port_name => iodata()}.
-export_type([request/0, headers/0, options/0]).

%% Starts Acceptors (default 8) acceptors for Listener and returns their supervisor. Handler
%% is called with the request() in a process of its own; it replies with reply/4 or
%% stream_reply/3, send/2 and finish/1.
-spec serve(iodata(), options(), fun((request()) -> term())) -> {ok, pid()} | {error, term()}.
serve(Listener, Options, Handler) when is_function(Handler, 1) ->
    Count = maps:get(acceptors, Options, 8),
    Name = maps:get(port_name, Options, "beamc:ingress/1"),
    Parent = self(),
    Pid = spawn(fun() ->
                        process_flag(trap_exit, true),
                        Acceptors = [spawn_link(fun() -> accept(Name, Listener, Handler) end)
                                     || _ <- lists:seq(1, Count)],
                        Parent ! {self(), started},
                        supervise(Name, Listener, Handler, Acceptors)
                end),
    receive {Pid, started} -> {ok, Pid} end.

%% Replaces an acceptor that ended, unless the port name is not served at all.
supervise(Name, Listener, Handler, Acceptors) ->
    receive
        {'EXIT', Dead, {no_slot, enotsup}} ->
            supervise(Name, Listener, Handler, lists:delete(Dead, Acceptors));
        {'EXIT', Dead, _} ->
            New = spawn_link(fun() -> accept(Name, Listener, Handler) end),
            supervise(Name, Listener, Handler, [New | lists:delete(Dead, Acceptors)])
    end.

accept(Name, Listener, Handler) ->
    case beamc_wasm_port:open(Name) of
        {ok, Port} ->
            case beamc_wasm_port:command(Port, [<<?ACCEPT, 0:32>>, beamc_wasm_frame:str(Listener)]) of
                ok -> await_request(Port, Name, Listener, Handler);
                {error, Reason} ->
                    %% The host refused the ACCEPT: this slot never opened. Retry after a
                    %% pause, as for a port that could not be opened.
                    beamc_wasm_port:close(Port),
                    receive after 100 -> ok end,
                    exit({no_slot, Reason})
            end;
        {error, enotsup} ->
            exit({no_slot, enotsup});
        {error, Reason} ->
            %% emfile and the like may pass: retry after a pause, not in a tight loop.
            receive after 100 -> ok end,
            exit({no_slot, Reason})
    end.

await_request(Port, Name, Listener, Handler) ->
    receive
        {Port, {data, <<?REQUEST, Flags, Rest/binary>>}} ->
            {ok, [Method, Url, Headers, Body]} = beamc_wasm_frame:decode([str, str, kv, rest], Rest),
            Request = #{port => Port, method => Method, url => Url, headers => Headers,
                        body => case Flags band ?STREAM of 0 -> Body; _ -> stream end},
            hand_off(Port, Request, Handler),
            accept(Name, Listener, Handler);
        {'DOWN', _, port, Port, Reason} ->
            beamc_wasm_port:finish(Port, ok),
            exit({slot_closed, Reason})
    end.

hand_off(Port, Request, Handler) ->
    Acceptor = self(),
    Handler1 = spawn(fun() ->
                             %% Never wait for an acceptor that is gone.
                             Watch = erlang:monitor(process, Acceptor),
                             receive
                                 {?MODULE, Port, go} ->
                                     erlang:demonitor(Watch, [flush]),
                                     beamc_wasm_port:monitor(Port),
                                     Handler(Request);
                                 {?MODULE, Port, gone} -> ok;
                                 {'DOWN', Watch, process, Acceptor, _} -> ok
                             end
                     end),
    %% The handler becomes the owner and is linked to the port; the acceptor lets go of it.
    %% The client may have gone already: the host then ended the port, and there is nothing
    %% to hand over.
    Connected = try erlang:port_connect(Port, Handler1) catch error:badarg -> false end,
    unlink(Port),
    beamc_wasm_port:finish(Port, ok),
    case Connected of
        true -> Handler1 ! {?MODULE, Port, go};
        false -> Handler1 ! {?MODULE, Port, gone}
    end,
    ok.

%% The whole request body.
-spec read_body(request()) -> {ok, binary()} | {error, term()}.
read_body(Request) ->
    read_body(Request, infinity).

-spec read_body(request(), timeout()) -> {ok, binary()} | {error, term()}.
read_body(#{body := Body}, _Timeout) when is_binary(Body) -> {ok, Body};
read_body(Request, Timeout) ->
    Deadline = beamc_wasm_port:deadline(Timeout),
    collect_body(Request, Deadline, []).

collect_body(Request, Deadline, Acc) ->
    case read_chunk(Request, beamc_wasm_port:remaining(Deadline)) of
        {data, Data} -> collect_body(Request, Deadline, [Data | Acc]);
        eof -> {ok, iolist_to_binary(lists:reverse(Acc))};
        timeout -> {error, timeout};
        {error, _} = Error -> Error
    end.

%% The next part of a streamed request body. Reading grants the host credit for more, so an
%% upload advances only as fast as the handler reads it.
-spec read_chunk(request(), timeout()) -> {data, binary()} | eof | timeout | {error, term()}.
read_chunk(#{body := Body} = Request, _Timeout) when is_binary(Body) ->
    case get(?STATE(maps:get(port, Request))) of
        done -> eof;
        _ ->
            put(?STATE(maps:get(port, Request)), done),
            {data, Body}
    end;
read_chunk(#{port := Port}, Timeout) ->
    case get(?STATE(Port)) of
        done -> eof;
        undefined ->
            put(?STATE(Port), reading),
            case beamc_wasm_port:grant(Port, ?BODY_WINDOW) of
                ok -> body_frame(Port, Timeout);
                {error, Reason} ->
                    beamc_wasm_port:close(Port),
                    {error, Reason}
            end;
        reading ->
            body_frame(Port, Timeout)
    end.

body_frame(Port, Timeout) ->
    receive
        {Port, {data, <<?REQUEST_BODY, Data/binary>>}} ->
            beamc_wasm_port:received(Port, byte_size(Data), {data, Data});
        {Port, {data, <<?REQUEST_END>>}} ->
            put(?STATE(Port), done),
            eof;
        {'DOWN', _, port, Port, Reason} ->
            beamc_wasm_port:finish(Port, {error, {port_exit, Reason}})
    after Timeout ->
        timeout
    end.

%% Replies with a whole body. A large body streams within the host's credit.
-spec reply(request(), non_neg_integer(), headers(), iodata()) -> ok | {error, term()}.
reply(#{port := Port} = Request, Status, Headers, Body) ->
    case iolist_size(Body) > ?INLINE_BODY of
        false ->
            Frame = [<<?RESPONSE, 0, Status:16>>, beamc_wasm_frame:kv(Headers), Body],
            done(Port, beamc_wasm_port:command(Port, Frame));
        true ->
            case stream_reply(Request, Status, Headers) of
                ok ->
                    case send(Request, Body) of
                        ok -> finish(Request);
                        Error -> Error
                    end;
                Error ->
                    Error
            end
    end.

%% Starts a streamed response: send/2 its body, then finish/1.
-spec stream_reply(request(), non_neg_integer(), headers()) -> ok | {error, term()}.
stream_reply(#{port := Port}, Status, Headers) ->
    beamc_wasm_port:command(Port, [<<?RESPONSE, ?STREAM, Status:16>>, beamc_wasm_frame:kv(Headers)]).

%% Sends response data as the client reads it: waits for the host's credit.
-spec send(request(), iodata()) -> ok | {error, term()}.
send(Request, Data) ->
    send(Request, Data, infinity).

-spec send(request(), iodata(), timeout()) -> ok | timeout | {error, term()}.
send(#{port := Port}, Data, Timeout) ->
    send_chunks(Port, iolist_to_binary(Data), beamc_wasm_port:deadline(Timeout)).

send_chunks(_Port, <<>>, _Deadline) -> ok;
send_chunks(Port, Data, Deadline) ->
    case beamc_wasm_port:await_credit(Port, beamc_wasm_port:remaining(Deadline)) of
        {ok, _} ->
            N = beamc_wasm_port:take_credit(Port, min(?CHUNK, byte_size(Data))),
            <<Chunk:N/binary, Rest/binary>> = Data,
            case beamc_wasm_port:command(Port, [?BODY, Chunk]) of
                ok -> send_chunks(Port, Rest, Deadline);
                {error, Reason} -> beamc_wasm_port:finish(Port, {error, Reason})
            end;
        Other ->
            Other
    end.

%% Ends a streamed response. The host then ends the port normally.
-spec finish(request()) -> ok | {error, term()}.
finish(#{port := Port}) ->
    done(Port, beamc_wasm_port:command(Port, <<?END>>)).

done(Port, Result) ->
    erase(?STATE(Port)),
    beamc_wasm_port:finish(Port, Result).
