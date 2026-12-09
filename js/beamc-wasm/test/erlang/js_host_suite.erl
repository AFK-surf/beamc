%% Guest side of the @beamc/wasm conformance suite (test/suite.mjs). The host picks a
%% scenario with the SCENARIO variable, which it injects before beamrt_wasm_init, and talks
%% to the guest through a "test:ctl" port.
-module(js_host_suite).

-export([main/0]).

main() ->
    case os:getenv("SCENARIO") of
        false -> erlang:halt("SCENARIO was not injected before init");
        Name -> scenario(Name)
    end.

%% ---- scenarios --------------------------------------------------------------------

scenario("env") ->
    Ctl = ctl(),
    A = utf8(os:getenv("BEAMC_A")),
    false = os:getenv("NOT_A_STRING"),
    false = os:getenv("FILTERED"),
    send(Ctl, [<<"env:">>, A]),
    <<"check">> = wait(Ctl),
    send(Ctl, [<<"late:">>, utf8(os:getenv("LATE", "unset")), <<":">>, utf8(os:getenv("BEAMC_A", "gone"))]);

scenario("queue") ->
    Ctl = ctl(),
    Finish = erlang:open_port({host, "test:finish"}, [binary]),
    Watch = erlang:monitor(port, Finish),
    send(Ctl, <<"queue:ready">>),
    <<"go">> = wait(Ctl),
    %% The driver's admit/2 runs inside this step and calls deliver, setenv and finishPort on
    %% test:finish. They must wait until the step returns: run inside Wasm they would be
    %% rejected as reentrant. The terminal frame still arrives before the normal exit.
    Queue = erlang:open_port({host, "test:queue"}, [binary]),
    <<"queued">> = wait(Ctl),
    "yes" = os:getenv("QUEUED"),
    receive
        {Finish, {data, <<16#83>>}} -> ok;
        {'DOWN', Watch, port, Finish, Lost} -> exit({terminal_frame_lost, Lost})
    end,
    receive {'DOWN', Watch, port, Finish, normal} -> ok end,
    true = erlang:port_close(Queue),
    send(Ctl, <<"queue:ok">>);

scenario("trap") ->
    Ctl = ctl(),
    _Probe = erlang:open_port({host, "test:probe"}, [binary]),
    send(Ctl, <<"trap:armed">>),
    <<"go">> = wait(Ctl),
    %% Larger than the 96 MiB maximum linear memory: the allocator aborts, a Wasm trap.
    Huge = binary:copy(<<1>>, 128 bsl 20),
    exit({survived, byte_size(Huge)});

scenario("grow") ->
    Ctl = ctl(),
    <<"small">> = wait(Ctl),
    N = erlang:unique_integer([positive]),
    %% 100 processes holding 320 KiB each: far above the initial linear memory.
    Self = self(),
    Holders = [spawn(fun() -> hold(Self, lists:duplicate(20000, {N, I})) end) || I <- lists:seq(1, 100)],
    [receive {held, H} -> ok end || H <- Holders],
    send(Ctl, pattern(60000)),
    Expected = pattern(60001),
    Expected = wait(Ctl),
    [H ! release || H <- Holders],
    send(Ctl, [<<"grow:ok:">>, integer_to_binary(length(Holders))]);

scenario("idle") ->
    Ctl = ctl(),
    send(Ctl, <<"waiting">>),
    receive
        never -> ok
    after 60000 ->
        ok
    end;

scenario("busy") ->
    Ctl = ctl(),
    spawn(fun() -> spin(1) end),
    send(Ctl, <<"busy">>),
    receive never -> ok end;

scenario("latency") ->
    Ctl = ctl(),
    %% WORK=alloc churns the heap: far fewer reductions per millisecond than spin.
    Work = case os:getenv("WORK", "spin") of
               "alloc" -> fun() -> churn(1) end;
               "spin" -> fun() -> spin(1) end
           end,
    Busy = [spawn(Work) || _ <- [1, 2]],
    send(Ctl, <<"ready">>),
    echo(Ctl, Busy);

scenario("rpc") ->
    Ctl = ctl(),
    Rpc = "test:rpc/1",
    {ok, <<"hello">>} = beamc_wasm_rpc:call(Rpc, "echo", <<"hello">>, 5000),
    {ok, <<>>} = beamc_wasm_rpc:call(Rpc, "echo", <<>>, 5000),
    %% A 1 MiB stream through a 64 KiB window, and a Uint8Array too large for one frame.
    Mib = pattern(1048576),
    {ok, Mib} = beamc_wasm_rpc:call(Rpc, "stream", <<1048576:32>>, 60000, #{window => 65536}),
    Large = pattern(200000),
    {ok, Large} = beamc_wasm_rpc:call(Rpc, "bytes", <<200000:32>>, 60000),
    %% recv/2 one chunk at a time.
    {ok, Port} = beamc_wasm_rpc:open(Rpc, "stream", <<100:32>>, #{window => 40}),
    {chunk, <<_:40/binary>>} = beamc_wasm_rpc:recv(Port, 5000),
    {chunk, <<_:40/binary>>} = beamc_wasm_rpc:recv(Port, 5000),
    {chunk, <<_:20/binary>>} = beamc_wasm_rpc:recv(Port, 5000),
    eof = beamc_wasm_rpc:recv(Port, 5000),
    %% A guest timeout closes the port, which aborts the host method.
    {error, timeout} = beamc_wasm_rpc:call(Rpc, "hang", <<"timeout">>, 50),
    send(Ctl, <<"rpc:timeout">>),
    <<"aborted">> = wait(Ctl),
    %% The owner crashes mid-call: the link closes the port and the host aborts.
    {Pid, Ref} = spawn_monitor(fun() ->
                                       {ok, _} = beamc_wasm_rpc:open(Rpc, "hang", <<"crash">>),
                                       exit(crash)
                               end),
    receive {'DOWN', Ref, process, Pid, crash} -> ok end,
    send(Ctl, <<"rpc:crashed">>),
    <<"aborted">> = wait(Ctl),
    {error, {<<"undef">>, _}} = beamc_wasm_rpc:call(Rpc, "nope", <<>>, 5000),
    {error, {<<"boom">>, <<"kaput">>}} = beamc_wasm_rpc:call(Rpc, "fail", <<>>, 5000),
    {error, enotsup} = beamc_wasm_rpc:call("test:unknown/1", "echo", <<>>, 5000),
    %% An error message longer than a frame arrives cut to fit, not lost.
    {error, {<<"long">>, Long}} = beamc_wasm_rpc:call(Rpc, "fail_long", <<>>, infinity),
    true = byte_size(Long) > 60000 andalso byte_size(Long) =< 65536 - 13,
    %% A terminal frame the host cannot deliver fails the port with eio: the caller never
    %% waits for it. A caller that does not trap exits ends with eio, as for any port.
    {Lost, LostRef} = spawn_monitor(fun() -> beamc_wasm_rpc:call("test:oversize", "x", <<>>, infinity) end),
    receive {'DOWN', LostRef, process, Lost, eio} -> ok end,
    {error, {badframe, <<16#99, _/binary>>}} = beamc_wasm_rpc:call("test:badop", "x", <<>>, infinity),
    %% A caller that traps exits gets every outcome as a value and keeps an empty mailbox.
    Self = self(),
    spawn(fun() ->
                  erlang:process_flag(trap_exit, true),
                  {ok, <<"hi">>} = beamc_wasm_rpc:call(Rpc, "echo", <<"hi">>, 5000),
                  {error, timeout} = beamc_wasm_rpc:call(Rpc, "hang", <<"trapped">>, 30),
                  {error, {<<"boom">>, <<"kaput">>}} = beamc_wasm_rpc:call(Rpc, "fail", <<>>, 5000),
                  {error, {port_exit, eio}} = beamc_wasm_rpc:call("test:oversize", "x", <<>>, infinity),
                  {error, {badframe, _}} = beamc_wasm_rpc:call("test:badop", "x", <<>>, infinity),
                  receive after 50 -> ok end,
                  Self ! {trapped, erlang:process_info(self(), messages)}
          end),
    receive {trapped, {messages, []}} -> ok end,
    send(Ctl, <<"rpc:ok">>);

scenario("upload") ->
    Ctl = ctl(),
    %% Send only within the host's credit, as a streamFromGuest consumer grants it.
    {Up, UpRef} = spawn_monitor(fun() -> upload("test:upload", 300000) end),
    receive {'DOWN', UpRef, process, Up, normal} -> ok end,
    send(Ctl, <<"upload:done">>),
    %% The consumer cancels; the host ends the port with econnreset, which ends the owner.
    {Cancel, CancelRef} = spawn_monitor(fun() -> upload("test:upload-cancel", 1 bsl 30) end),
    receive {'DOWN', CancelRef, process, Cancel, Reason} -> send(Ctl, [<<"upload:">>, atom_to_binary(Reason)]) end;

scenario("plugin") ->
    Ctl = ctl(),
    Kv = erlang:open_port({host, "thirdparty:kv/1"}, [binary]),
    true = erlang:port_command(Kv, beamc_wasm_frame:encode([{u8, 1}, {str, <<"k">>}, {str, <<"v1">>}])),
    receive {Kv, {data, <<16#81>>}} -> ok end,
    true = erlang:port_command(Kv, beamc_wasm_frame:encode([{u8, 2}, {str, <<"k">>}])),
    receive
        {Kv, {data, <<16#82, 1, Found/binary>>}} -> {ok, [<<"v1">>]} = beamc_wasm_frame:decode([str], Found)
    end,
    true = erlang:port_command(Kv, beamc_wasm_frame:encode([{u8, 2}, {str, <<"missing">>}])),
    receive {Kv, {data, <<16#82, 0>>}} -> ok end,
    send(Ctl, <<"plugin:ok">>),
    <<"unregistered">> = wait(Ctl),
    enotsup = open_error("thirdparty:kv/1"),
    send(Ctl, <<"plugin:gone">>);

scenario("admit") ->
    Ctl = ctl(),
    enotsup = open_error("nobody:home"),
    eacces = open_error("test:deny"),
    eio = open_error("test:throw"),
    Prefix = erlang:open_port({host, "test:pre/x"}, [binary]),
    Exact = erlang:open_port({host, "test:pre/exact"}, [binary]),
    true = erlang:port_command(Prefix, <<"which">>),
    true = erlang:port_command(Exact, <<"which">>),
    %% maxOpenPorts is 4: ctl, two ports and one more.
    _Fourth = erlang:open_port({host, "test:pre/y"}, [binary]),
    emfile = open_error("test:pre/z"),
    send(Ctl, <<"admit:ok">>),
    <<"done">> = wait(Ctl);

scenario("stdio") ->
    %% One line from two writes, a line on stderr, and a last line without a newline.
    true = erlang:display_string(<<"héllo "/utf8>>),
    true = erlang:display_string(<<"wörld ✓\n"/utf8>>),
    true = erlang:display_string(stderr, <<"to stderr\n">>),
    true = erlang:display_string(<<"tail without newline">>);

scenario("golden") ->
    Ctl = ctl(),
    %% Generated from test/vectors.json by test/gen-vectors-erl.mjs.
    Vectors = beamc_wasm_vectors_data:vectors(),
    {ok, Count} = beamc_wasm_vectors:check(Vectors),
    [send(Ctl, beamc_wasm_vectors:encode(Fields)) || {_, Fields, _} <- Vectors],
    send(Ctl, [<<"golden:sent:">>, integer_to_binary(Count)]),
    lists:foreach(fun({Name, Fields, _}) ->
                          Bytes = wait(Ctl),
                          Values = beamc_wasm_vectors:values(Fields),
                          case beamc_wasm_frame:decode(beamc_wasm_vectors:types(Fields), Bytes) of
                              {ok, Values} -> ok;
                              Other -> exit({Name, Other})
                          end
                  end, Vectors),
    send(Ctl, <<"golden:ok">>);

scenario(Other) ->
    erlang:halt(["unknown scenario ", Other]).

%% ---- helpers ----------------------------------------------------------------------

utf8(Chars) -> << <<C/utf8>> || C <- Chars >>.

ctl() ->
    erlang:open_port({host, "test:ctl"}, [binary]).

send(Ctl, Data) ->
    true = erlang:port_command(Ctl, iolist_to_binary(Data)).

wait(Ctl) ->
    receive
        {Ctl, {data, Data}} -> Data
    end.

open_error(Name) ->
    try erlang:open_port({host, Name}, [binary]) of
        Port -> exit({opened, Name, Port})
    catch
        error:Reason -> Reason
    end.

upload(Name, Total) ->
    Port = erlang:open_port({host, Name}, [binary]),
    upload(Port, 0, Total, 0).

upload(Port, Total, Total, _Credit) ->
    %% The host then ends the port normally: the owner sees it through a monitor only.
    Ref = erlang:monitor(port, Port),
    true = erlang:port_command(Port, <<3>>),
    receive {'DOWN', Ref, port, Port, normal} -> ok end;
upload(Port, Sent, Total, 0) ->
    receive {Port, {data, <<16#8F, Credit:32>>}} -> upload(Port, Sent, Total, Credit) end;
upload(Port, Sent, Total, Credit) ->
    N = lists:min([Credit, 30000, Total - Sent]),
    true = erlang:port_command(Port, <<2, (pattern(Sent, Sent + N, <<>>))/binary>>),
    upload(Port, Sent + N, Total, Credit - N).

pattern(N) -> pattern(0, N, <<>>).

pattern(N, N, Acc) -> Acc;
pattern(I, N, Acc) -> pattern(I + 1, N, <<Acc/binary, ((I * 31 + 7) rem 256)>>).

%% One call per iteration. Every 65,536 iterations, answer a count request.
spin(N) when N band 16#FFFF =:= 0 ->
    receive
        {count, From} -> From ! {count, self(), N}
    after 0 ->
        ok
    end,
    spin(N + 1);
spin(N) -> spin(N + 1).

hold(Parent, Data) ->
    Parent ! {held, self()},
    receive release -> length(Data) end.

churn(N) when N band 16#FFF =:= 0 ->
    receive
        {count, From} -> From ! {count, self(), N}
    after 0 ->
        ok
    end,
    churn(N + 1);
churn(N) ->
    _ = lists:reverse([N, N, N, N, N, N, N, N]),
    _ = #{a => N, b => N},
    churn(N + 1).

count(Busy) ->
    [P ! {count, self()} || P <- Busy],
    lists:sum([receive {count, P, N} -> N end || P <- Busy]).

echo(Ctl, Busy) ->
    receive
        {Ctl, {data, <<"stop">>}} ->
            Iterations = count(Busy),
            [exit(P, kill) || P <- Busy],
            send(Ctl, [<<"stopped:">>, integer_to_binary(Iterations)]);
        {Ctl, {data, Ping}} ->
            send(Ctl, Ping),
            echo(Ctl, Busy)
    end.
