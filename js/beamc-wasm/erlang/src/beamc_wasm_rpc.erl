%% Calls a host rpcDriver method: one port per call. The calling process owns the port and
%% is linked to it, so when it exits the host sees the port close and aborts the method.
%% A timeout closes the port too. The JavaScript side is @beamc/wasm/rpc.
%%
%% guest -> host  <<1, RecvWin:32, Method:str, Args/binary>> CALL, <<16#0F, Bytes:32>> CREDIT
%% host -> guest  <<16#81, Result/binary>> REPLY, <<16#82, Data/binary>> CHUNK,
%%                <<16#83>> END, <<255, Reason:str, Message:str>> ERROR
%%
%% REPLY, END and ERROR are terminal: the host then ends the port normally. The caller also
%% monitors the port, so a port that ends without a terminal frame (a host failure, eio when
%% a frame could not be delivered) is an error from recv/2 whether or not it traps exits.
%% A call leaves no message behind, also in a process that traps exits.
-module(beamc_wasm_rpc).

-export([call/4, call/5, open/3, open/4, recv/2, close/1]).

-define(CALL, 1).
-define(REPLY, 16#81).
-define(CHUNK, 16#82).
-define(END, 16#83).
-define(CREDIT_TO_GUEST, 16#8F).
-define(ERROR, 16#FF).
-define(DEFAULT_WINDOW, 262144).
-define(MONITOR(Port), {?MODULE, monitor, Port}).

-type options() :: #{window => 1..16#FFFFFFFF}.
-type error_reason() :: timeout
                      | {binary(), binary()}
                      | {port_exit, term()}
                      | {badframe, binary()}
                      | atom().
-export_type([options/0, error_reason/0]).

%% Calls Method with Args and collects the whole result.
-spec call(iodata(), iodata(), iodata(), timeout()) -> {ok, binary()} | {error, error_reason()}.
call(Name, Method, Args, Timeout) ->
    call(Name, Method, Args, Timeout, #{}).

-spec call(iodata(), iodata(), iodata(), timeout(), options()) ->
          {ok, binary()} | {error, error_reason()}.
call(Name, Method, Args, Timeout, Options) ->
    Deadline = deadline(Timeout),
    case open(Name, Method, Args, Options) of
        {ok, Port} -> collect(Port, Deadline, []);
        {error, _} = Error -> Error
    end.

collect(Port, Deadline, Acc) ->
    case recv(Port, remaining(Deadline)) of
        {reply, Result} -> {ok, Result};
        {chunk, Data} -> collect(Port, Deadline, [Data | Acc]);
        eof -> {ok, iolist_to_binary(lists:reverse(Acc))};
        {error, _} = Error -> Error;
        timeout ->
            close(Port),
            {error, timeout}
    end.

%% Opens the port, monitors it and sends CALL. Receive the result with recv/2; after a
%% result other than a chunk, or timeout followed by close/1, nothing is left to clean up.
-spec open(iodata(), iodata(), iodata()) -> {ok, port()} | {error, atom()}.
open(Name, Method, Args) ->
    open(Name, Method, Args, #{}).

-spec open(iodata(), iodata(), iodata(), options()) -> {ok, port()} | {error, atom()}.
open(Name, Method, Args, Options) ->
    Window = maps:get(window, Options, ?DEFAULT_WINDOW),
    is_integer(Window) andalso Window > 0 andalso Window =< 16#FFFFFFFF orelse error(badarg),
    Frame = iolist_to_binary([<<?CALL, Window:32>>, beamc_wasm_frame:str(Method), Args]),
    PortName = binary_to_list(iolist_to_binary(Name)),
    try erlang:open_port({host, PortName}, [binary]) of
        Port ->
            put(?MONITOR(Port), erlang:monitor(port, Port)),
            try erlang:port_command(Port, Frame) of
                true -> {ok, Port}
            catch
                error:Reason ->
                    close(Port),
                    {error, Reason}
            end
    catch
        error:Reason -> {error, Reason}
    end.

%% The next part of the result. A chunk grants its size back to the host as credit. The
%% port ending without a terminal frame is {error, {port_exit, Reason}}, and a frame of
%% an unknown kind {error, {badframe, Frame}} (the port is closed).
-spec recv(port(), timeout()) ->
          {reply, binary()} | {chunk, binary()} | eof | {error, error_reason()} | timeout.
recv(Port, Timeout) ->
    receive
        {Port, {data, <<?CHUNK, Data/binary>>}} ->
            grant(Port, beamc_wasm_port:frame_cost(byte_size(Data))),
            {chunk, Data};
        {Port, {data, <<?CREDIT_TO_GUEST, _:32>>}} ->
            recv(Port, Timeout);
        {Port, {data, <<?REPLY, Result/binary>>}} ->
            finish(Port, {reply, Result});
        {Port, {data, <<?END>>}} ->
            finish(Port, eof);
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

%% Cancels the call. The host may already have ended the port.
-spec close(port()) -> ok.
close(Port) ->
    %% Unlinked first, a process that traps exits gets no {'EXIT', Port, normal}.
    unlink(Port),
    try erlang:port_close(Port) catch error:badarg -> ok end,
    finish(Port, ok).

%% Drops the monitor and every message of this port, including a host failure's exit
%% signal to a process that traps exits.
finish(Port, Result) ->
    case erase(?MONITOR(Port)) of
        undefined -> ok;
        Ref -> erlang:demonitor(Ref, [flush])
    end,
    flush(Port),
    Result.

flush(Port) ->
    receive
        {Port, _} -> flush(Port);
        {'EXIT', Port, _} -> flush(Port);
        {'DOWN', _, port, Port, _} -> flush(Port)
    after 0 ->
        ok
    end.

grant(_Port, 0) -> ok;
grant(Port, Bytes) ->
    %% After its terminal frame the host ends the port, possibly before this chunk is read.
    try erlang:port_command(Port, beamc_wasm_frame:credit(Bytes)) of
        true -> ok
    catch
        error:badarg -> ok
    end.

deadline(infinity) -> infinity;
deadline(Timeout) when is_integer(Timeout), Timeout >= 0 ->
    erlang:monotonic_time(millisecond) + Timeout.

remaining(infinity) -> infinity;
remaining(Deadline) -> max(0, Deadline - erlang:monotonic_time(millisecond)).
