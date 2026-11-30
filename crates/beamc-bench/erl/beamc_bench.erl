%% Erlang kernels for beamc-bench (run on BeamAsm today, compiled by beamc
%% tomorrow). Mirrors go/main.go operation for operation and prints one JSON
%% line with a checksum so the runner can verify equivalence.
%%
%% Usage: erl -noshell -pa DIR -eval 'beamc_bench:main(["fib", "5"]), halt().'
-module(beamc_bench).
-export([main/1, fib/1, sum_loop/2, bin_u32_sum/2, tuple_pipeline/2, ring/2, busy/1]).

-record(point, {x, y}).

fib(N) when N < 2 -> N;
fib(N) -> fib(N - 1) + fib(N - 2).

sum_loop(0, Acc) -> Acc;
sum_loop(N, Acc) -> sum_loop(N - 1, Acc + N).

make_bin(Size) ->
    Pat = << <<((I * 31 + 7) band 255)>> || I <- lists:seq(0, 255) >>,
    binary:copy(Pat, Size div 256).

bin_u32_sum(<<X:32/little, Rest/binary>>, Acc) -> bin_u32_sum(Rest, Acc + X);
bin_u32_sum(<<>>, Acc) -> Acc.

mk_point(N) -> {ok, #point{x = N, y = N * 3}}.

move_p({ok, #point{x = X, y = Y}}) -> {ok, #point{x = X + 1, y = Y - 1}};
move_p(Other) -> Other.

tuple_pipeline(0, Acc) -> Acc;
tuple_pipeline(N, Acc) ->
    case move_p(mk_point(N)) of
        {ok, #point{x = X, y = Y}} -> tuple_pipeline(N - 1, Acc + X * 2 + Y);
        _ -> tuple_pipeline(N - 1, Acc)
    end.

%% Ring of N processes; the token goes around Hops+1 times.
ring(N, Hops) ->
    Self = self(),
    First = lists:foldl(fun(_, Next) -> spawn(fun() -> relay(Next) end) end, Self, lists:seq(1, N - 1)),
    First ! Hops,
    ring_main(First, N).

ring_main(First, N) ->
    receive
        0 -> First ! stop, wait_stop(), N;
        V when is_integer(V) -> First ! V - 1, ring_main(First, N)
    end.

wait_stop() -> receive stop -> ok end.

relay(Next) ->
    receive
        stop -> Next ! stop;
        V -> Next ! V, relay(Next)
    end.

busy(X) -> busy((X + 1) band 16#FFFFFF).

pct(Sorted, P) -> lists:nth(trunc((length(Sorted) - 1) * P) + 1, Sorted).

preempt(Samples) ->
    Cores = erlang:system_info(schedulers_online),
    Hogs = [spawn(fun() -> busy(C) end) || C <- lists:seq(1, Cores)],
    timer:sleep(50),
    %% 1. Timer wakeup lateness of a 1 ms sleep (BEAM timers have 1 ms granularity).
    Wake = [begin
                T0 = erlang:monotonic_time(nanosecond),
                receive after 1 -> ok end,
                (erlang:monotonic_time(nanosecond) - T0 - 1000000) / 1000
            end || _ <- lists:seq(1, Samples)],
    %% 2. One-way message latency: sender timestamps, blocked receiver measures.
    Me = self(),
    Rx = spawn(fun() -> Me ! {oneway, oneway_rx(Samples, [])} end),
    Tx = spawn(fun() -> oneway_tx(Rx, Samples) end),
    OneWay = receive {oneway, L} -> L end,
    exit(Tx, kill),
    %% 3. Ping-pong round trip.
    Echo = spawn(fun Loop() -> receive {P, V} -> P ! {pong, V}, Loop(); stop -> ok end end),
    Rtt = [begin
               T0 = erlang:monotonic_time(nanosecond),
               Echo ! {self(), I},
               receive {pong, I} -> ok end,
               D = (erlang:monotonic_time(nanosecond) - T0) / 1000,
               spin_us(200),
               D
           end || I <- lists:seq(1, Samples)],
    Echo ! stop,
    [exit(H, kill) || H <- Hogs],
    {Cores, lists:sort(Wake), lists:sort(OneWay), lists:sort(Rtt)}.

oneway_tx(Rx, 0) -> Rx ! done;
oneway_tx(Rx, N) ->
    Rx ! {t, erlang:monotonic_time(nanosecond)},
    receive after 1 -> ok end,
    oneway_tx(Rx, N - 1).

oneway_rx(0, Acc) -> Acc;
oneway_rx(N, Acc) ->
    receive
        {t, T} -> oneway_rx(N - 1, [(erlang:monotonic_time(nanosecond) - T) / 1000 | Acc])
    end.

spin_us(Us) ->
    End = erlang:monotonic_time(microsecond) + Us,
    receive after 0 -> ok end,
    spin_until(End).
spin_until(End) ->
    case erlang:monotonic_time(microsecond) >= End of
        true -> ok;
        false -> erlang:yield(), spin_until(End)
    end.

median(L) -> lists:nth(length(L) div 2 + 1, lists:sort(L)).

time_it(Repeats, F) ->
    _ = F(),
    Runs = [begin
                T0 = erlang:monotonic_time(nanosecond),
                R = F(),
                {erlang:monotonic_time(nanosecond) - T0, R}
            end || _ <- lists:seq(1, Repeats)],
    {median([T || {T, _} <- Runs]), element(2, lists:last(Runs))}.

main(Args) ->
    {Pid, Ref} = spawn_monitor(fun() -> run(Args) end),
    receive {'DOWN', Ref, process, Pid, normal} -> ok;
            {'DOWN', Ref, process, Pid, Reason} -> io:format(standard_error, "~p~n", [Reason]), halt(1)
    end.

run([Kernel, RepeatsS]) ->
    Repeats = list_to_integer(RepeatsS),
    case Kernel of
        "fib" ->
            {Ns, R} = time_it(Repeats, fun() -> fib(38) end),
            out("fib", 1, Ns, R, []);
        "sum_loop" ->
            N = 100000000,
            {Ns, R} = time_it(Repeats, fun() -> sum_loop(N, 0) end),
            out("sum_loop", N, Ns, R, []);
        "bin_u32_sum" ->
            B = make_bin(64 bsl 20),
            {Ns, R} = time_it(Repeats, fun() -> bin_u32_sum(B, 0) end),
            out("bin_u32_sum", byte_size(B) div 4, Ns, R, [{"bytes", byte_size(B)}]);
        "tuple_record_pipeline" ->
            N = 10000000,
            {Ns, R} = time_it(Repeats, fun() -> tuple_pipeline(N, 0) end),
            out("tuple_record_pipeline", N, Ns, R, []);
        "ring_100k" ->
            {N, Hops} = {100000, 10},
            {Ns, R} = time_it(Repeats, fun() -> ring(N, Hops) end),
            out("ring_100k", N * (Hops + 1), Ns, R, []);
        "p99_preempt_latency" ->
            {Cores, W, O, T} = preempt(1000),
            io:format("{\"bench\":\"p99_preempt_latency\",\"cores\":~p,~s,~s,~s,\"result\":\"ok\"}~n",
                      [Cores, lat("wake", W), lat("oneway", O), lat("rtt", T)])
    end.

lat(Name, L) ->
    io_lib:format("\"~s_p50_us\":~.1f,\"~s_p95_us\":~.1f,\"~s_p99_us\":~.1f,\"~s_max_us\":~.1f",
                  [Name, pct(L, 0.5), Name, pct(L, 0.95), Name, pct(L, 0.99), Name, lists:last(L)]).

out(Name, Ops, Ns, Result, Extra) ->
    ExtraS = [io_lib:format(",\"~s\":~p", [K, V]) || {K, V} <- Extra],
    io:format("{\"bench\":\"~s\",\"ops\":~p~s,\"median_ns\":~p,\"result\":\"~p\"}~n",
              [Name, Ops, ExtraS, Ns, Result]).
