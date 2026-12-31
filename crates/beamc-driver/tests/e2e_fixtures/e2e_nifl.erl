%% Track 7B: `-nifs` stubs called by *direct local calls* (and local funs) dispatch to the
%% loaded `.so` NIF after `erlang:load_nif/2` and run their Erlang fallback body before it;
%% dirty CPU/IO NIFs reached that way run on the dirty pools while another process keeps
%% running on the (single) normal scheduler.
-module(e2e_nifl).
-export([main/0]).
-nifs([add/2, cpu_block/1, io_block/1, chain/1]).

add(A, B) -> {fallback, A, B}.
cpu_block(Ms) -> {fallback_cpu, Ms}.
io_block(_Ms) -> erlang:nif_error(not_loaded).
chain(_Ms) -> erlang:nif_error(not_loaded).

ticker(N) ->
    receive
        {get, P} -> P ! {ticks, N}, ticker(N);
        stop -> ok
    after 1 -> ticker(N + 1)
    end.

ticks(T) ->
    T ! {get, self()},
    receive {ticks, N} -> N end.

main() ->
    Path = os:getenv("E2E_NIF_PATH"),
    Add = fun add/2,
    erlang:display(add(1, 2)),
    erlang:display(Add(3, 4)),
    erlang:display(cpu_block(20)),
    erlang:display(try io_block(20) catch error:R0 -> {caught, R0} end),
    erlang:display(erlang:load_nif(Path, 0)),
    erlang:display(add(1, 2)),
    erlang:display(Add(3, 4)),
    erlang:display(add(40000000000, 2)),
    erlang:display(try add(a, 1) catch error:R1 -> {caught, R1} end),
    T = spawn(fun() -> ticker(0) end),
    N0 = ticks(T),
    C0 = erlang:monotonic_time(millisecond),
    Cpu = cpu_block(20),
    Io = io_block(20),
    Chain = chain(20),
    C1 = erlang:monotonic_time(millisecond),
    N1 = ticks(T),
    T ! stop,
    %% enif_thread_type(): 3 = dirty CPU, 4 = dirty IO, 1 = normal scheduler.
    erlang:display({Cpu, Io, Chain}),
    erlang:display(C1 - C0 >= 60),
    erlang:display(N1 - N0 >= 10),
    done.
