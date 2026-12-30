%% Host port plumbing shared by beamc_wasm_rpc, beamc_wasm_http and beamc_wasm_ingress: a
%% monitored port, frames, credit in both directions and cleanup that leaves no message,
%% monitor or exit signal behind, also in a process that traps exits.
%%
%% The calling process monitors its port, so a port that ends without a terminal frame (the
%% host failed it, for example with eio when a frame could not be delivered) ends a wait with
%% {error, {port_exit, Reason}} instead of hanging.
-module(beamc_wasm_port).

-export([open/1, monitor/1, unmonitor/1, command/2, grant/2, received/3, frame_cost/1, credit/1, add_credit/2, take_credit/2,
         await_credit/2, await_credit/3, ended/2, finish/2, close/1, deadline/1, remaining/1]).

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

%% Drops the monitor and its 'DOWN'.
-spec unmonitor(port()) -> ok.
unmonitor(Port) ->
    case erase(?MONITOR(Port)) of
        undefined -> ok;
        Ref -> erlang:demonitor(Ref, [flush])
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

%% What a data frame of Bytes costs in credit, in both directions: its size and at least 1,
%% so empty frames are paid for too (frameCost in @beamc/wasm). Grant back frame_cost/1 of
%% every data frame received.
-spec frame_cost(non_neg_integer()) -> pos_integer().
frame_cost(Bytes) -> max(1, Bytes).

%% Grants the host more bytes of data: <<16#0F, Bytes:32>>. {error, Reason} when the host
%% refused the frame: the grant is lost, and the stream would stall, so the caller ends the
%% exchange with that error (received/3 does). A port the host has already ended is ok: it
%% may end it right after its terminal frame, before this is sent, and what it sent is still
%% in the mailbox, that frame last.
-spec grant(port(), non_neg_integer()) -> ok | {error, term()}.
grant(_Port, 0) -> ok;
grant(Port, Bytes) ->
    case command(Port, beamc_wasm_frame:credit(Bytes)) of
        ok -> ok;
        {error, badarg} -> ok;
        {error, Reason} -> {error, Reason}
    end.

%% Grants back what a received data frame of Bytes cost and answers Result; when that grant
%% fails (grant/2), closes the port and answers {error, Reason}.
-spec received(port(), non_neg_integer(), T) -> T | {error, term()}.
received(Port, Bytes, Result) ->
    case grant(Port, frame_cost(Bytes)) of
        ok -> Result;
        {error, Reason} ->
            close(Port),
            {error, Reason}
    end.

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

%% Spends the credit of one data frame of up to Wanted bytes and returns its size. A frame
%% costs its size and at least 1, empty or not, as the host counts (frameCost in
%% @beamc/wasm): call it, after await_credit/2, for every data frame, empty ones included.
%% Without credit it fails with badarg: the frame would break the protocol.
-spec take_credit(port(), non_neg_integer()) -> non_neg_integer().
take_credit(Port, Wanted) ->
    Credit = credit(Port),
    Credit > 0 orelse error(badarg),
    Taken = min(Credit, Wanted),
    put(?CREDIT(Port), Credit - frame_cost(Taken)),
    Taken.

%% Waits for host credit: {ok, Credit} with Credit > 0, timeout, or an error when an ERROR
%% frame comes or the port ends first. Other frames stay in the mailbox.
-spec await_credit(port(), timeout()) -> {ok, pos_integer()} | timeout | {error, term()}.
await_credit(Port, Timeout) ->
    await_credit(Port, Timeout, fun(Error) -> finish(Port, Error) end).

%% As await_credit/2, for a caller with state of its own to drop, or whose exchange can end with
%% more than an ERROR frame: answers Ended(Error) where await_credit/2 cleans up and answers
%% Error. When the port ended, what the host sent before is still in the mailbox.
-spec await_credit(port(), timeout(), fun(({error, term()}) -> Result)) ->
          {ok, pos_integer()} | timeout | {error, term()} | Result.
await_credit(Port, Timeout, Ended) ->
    case credit(Port) of
        0 ->
            receive
                {Port, {data, <<?CREDIT_TO_GUEST, Bytes:32>>}} ->
                    add_credit(Port, Bytes),
                    await_credit(Port, Timeout, Ended);
                %% The host gave up on the exchange: its terminal error, then its exit.
                {Port, {data, <<?ERROR, Body/binary>>}} ->
                    Ended({error, beamc_wasm_frame:decode_error(Body)});
                {'DOWN', _, port, Port, Reason} ->
                    Ended({error, {port_exit, Reason}})
            after Timeout ->
                timeout
            end;
        Credit ->
            {ok, Credit}
    end.

%% Why the host ended a port that takes no more frames. It may end one while this process still
%% has credit: command/2 then says only badarg, and the reason is the ERROR frame that came
%% before the port ended. Answers that frame's error, or Error if there is none. Ask before
%% finish/2, which drops every message of the port.
-spec ended(port(), {error, term()}) -> {error, term()}.
ended(Port, Error) ->
    receive
        {Port, {data, <<?ERROR, Body/binary>>}} -> {error, beamc_wasm_frame:decode_error(Body)}
    after 0 ->
        Error
    end.

%% Drops the monitor, the credit and every message of this port, then returns Result.
-spec finish(port(), Result) -> Result.
finish(Port, Result) ->
    unmonitor(Port),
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
