%% Host port plumbing shared by beamc_wasm_rpc, beamc_wasm_http and beamc_wasm_ingress: a
%% monitored port, frames, credit in both directions and cleanup that leaves no message,
%% monitor or exit signal behind, also in a process that traps exits.
%%
%% The calling process monitors its port, so a port that ends without a terminal frame (the
%% host failed it, for example with eio when a frame could not be delivered) ends a wait with
%% {error, {port_exit, Reason}} instead of hanging.
-module(beamc_wasm_port).

-export([open/1, monitor/1, command/2, grant/2, credit/1, add_credit/2, take_credit/2,
         await_credit/2, finish/2, close/1, deadline/1, remaining/1]).

-define(MONITOR(Port), {?MODULE, monitor, Port}).
-define(CREDIT(Port), {?MODULE, credit, Port}).
-define(CREDIT_TO_GUEST, 16#8F).
-define(ERROR, 16#FF).

%% Opens {host, Name} and monitors it.
-spec open(iodata()) -> {ok, port()} | {error, atom()}.
open(Name) ->
    PortName = binary_to_list(iolist_to_binary(Name)),
    try erlang:open_port({host, PortName}, [binary]) of
        Port ->
            monitor(Port),
            {ok, Port}
    catch
        error:Reason -> {error, Reason}
    end.

%% Monitors a port this process now owns, such as one passed with port_connect/2.
-spec monitor(port()) -> ok.
monitor(Port) ->
    case get(?MONITOR(Port)) of
        undefined -> put(?MONITOR(Port), erlang:monitor(port, Port));
        _ -> ok
    end,
    ok.

%% Sends one frame. A closed port is an error, not an exception.
-spec command(port(), iodata()) -> ok | {error, term()}.
command(Port, Frame) ->
    try erlang:port_command(Port, Frame) of
        true -> ok
    catch
        error:Reason -> {error, Reason}
    end.

%% Grants the host more bytes of data: <<16#0F, Bytes:32>>.
-spec grant(port(), non_neg_integer()) -> ok.
grant(_Port, 0) -> ok;
grant(Port, Bytes) ->
    %% After its terminal frame the host ends the port, possibly before this is sent.
    _ = command(Port, beamc_wasm_frame:credit(Bytes)),
    ok.

%% The credit the host granted this process for sending data on Port.
-spec credit(port()) -> non_neg_integer().
credit(Port) ->
    case get(?CREDIT(Port)) of
        undefined -> 0;
        Credit -> Credit
    end.

-spec add_credit(port(), non_neg_integer()) -> ok.
add_credit(Port, Bytes) ->
    put(?CREDIT(Port), credit(Port) + Bytes),
    ok.

%% Spends up to Wanted bytes of credit and returns how many.
-spec take_credit(port(), non_neg_integer()) -> non_neg_integer().
take_credit(Port, Wanted) ->
    Credit = credit(Port),
    Taken = min(Credit, Wanted),
    put(?CREDIT(Port), Credit - Taken),
    Taken.

%% Waits for host credit: {ok, Credit} with Credit > 0, timeout, or an error when an ERROR
%% frame comes or the port ends first. Other frames stay in the mailbox.
-spec await_credit(port(), timeout()) -> {ok, pos_integer()} | timeout | {error, term()}.
await_credit(Port, Timeout) ->
    case credit(Port) of
        0 ->
            receive
                {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
                    add_credit(Port, Bytes),
                    await_credit(Port, Timeout);
                %% The host gave up on the exchange: its terminal error, then its exit.
                {Port, {data, <<?ERROR, Body/binary>>}} ->
                    finish(Port, {error, beamc_wasm_frame:decode_error(Body)});
                {'DOWN', _, port, Port, Reason} ->
                    finish(Port, {error, {port_exit, Reason}})
            after Timeout ->
                timeout
            end;
        Credit ->
            {ok, Credit}
    end.

%% Drops the monitor, the credit and every message of this port, then returns Result.
-spec finish(port(), Result) -> Result.
finish(Port, Result) ->
    case erase(?MONITOR(Port)) of
        undefined -> ok;
        Ref -> erlang:demonitor(Ref, [flush])
    end,
    erase(?CREDIT(Port)),
    flush(Port),
    Result.

%% Closes the port. The host may already have ended it.
-spec close(port()) -> ok.
close(Port) ->
    %% Unlinked first, a process that traps exits gets no {'EXIT', Port, normal}.
    unlink(Port),
    try erlang:port_close(Port) catch error:badarg -> ok end,
    finish(Port, ok).

flush(Port) ->
    receive
        {Port, _} -> flush(Port);
        {'EXIT', Port, _} -> flush(Port);
        {'DOWN', _, port, Port, _} -> flush(Port)
    after 0 ->
        ok
    end.

-spec deadline(timeout()) -> infinity | integer().
deadline(infinity) -> infinity;
deadline(Timeout) when is_integer(Timeout), Timeout >= 0 ->
    erlang:monotonic_time(millisecond) + Timeout.

-spec remaining(infinity | integer()) -> timeout().
remaining(infinity) -> infinity;
remaining(Deadline) -> max(0, Deadline - erlang:monotonic_time(millisecond)).
