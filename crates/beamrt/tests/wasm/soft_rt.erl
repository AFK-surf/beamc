-module(soft_rt).
-export([main/1]).

main(["frozen"]) ->
    Parent = self(),
    spawn(fun() ->
        L = sequence(160000, []),
        160000 = length(L),
        160000 = length(L ++ []),
        Parent ! {computed, digest(L)}
    end),
    receive {computed, Hash} -> erlang:display({frozen_result, Hash}) end,
    erlang:display(frozen_wait),
    receive after 10 -> erlang:display(frozen_done) end;
main(["oom_groups"]) ->
    [erlang:display_string(stdout, atom_to_list(Name) ++ "\n") || {Name, _, _} <- oom_groups()],
    ok;
main(["oom" | Groups]) ->
    Ticker = spawn_opt(fun ticker/0, [{priority, high}]),
    {Worker, Watch} = spawn_opt(fun() -> run_groups(oom_groups(), Groups) end, [monitor, {priority, low}]),
    receive {'DOWN', Watch, process, Worker, Reason} -> normal = Reason end,
    Ticker ! stop;
main(["bulk_groups"]) ->
    [erlang:display_string(stdout, atom_to_list(Name) ++ "\n") || {Name, _, _} <- bulk_groups()],
    ok;
main(["bulk" | Groups]) ->
    Ticker = spawn_opt(fun ticker/0, [{priority, high}]),
    {Worker, Watch} = spawn_opt(fun() -> bulk_worker(Groups) end, [monitor, {priority, low}]),
    receive {'DOWN', Watch, process, Worker, Reason} -> normal = Reason end,
    Ticker ! stop;
main(["recv_timers"]) ->
    recv_timers();
main(["live_timers"]) ->
    live_timers();
main(["recv_timers_schedulers"]) ->
    recv_timers_schedulers();
main(["measure"]) ->
    Ticker = spawn_opt(fun ticker/0, [{priority, high}]),
    {Worker, Watch} = spawn_opt(fun() -> worker() end, [monitor, {priority, low}]),
    receive {'DOWN', Watch, process, Worker, Reason} -> normal = Reason end,
    exit_case(),
    Ticker ! stop.

ticker() ->
    receive
        stop -> ok
    after 1 ->
        erlang:display(tick),
        ticker()
    end.

worker() ->
    ets_case(),
    etf_case(),
    list_case(),
    binary_case(),
    unicode_case(),
    checksum_case(),
    maps_case(),
    regex_case(),
    bignum_case(),
    tuple_case().

sequence(0, Acc) -> Acc;
sequence(N, Acc) -> sequence(N - 1, [N | Acc]).

pairs(0, Acc) -> Acc;
pairs(N, Acc) -> pairs(N - 1, [{N, N rem 3} | Acc]).

digits(0, Acc) -> Acc;
digits(N, Acc) -> digits(N - 1, [$0 + N rem 10 | Acc]).

digest(Term) -> erlang:md5(term_to_binary(Term)).
start(Group) -> erlang:display({start, Group}).
finish(Group, Result) ->
    erlang:display({finish, Group}),
    erlang:display({result, Group}),
    result_bytes(term_to_binary(Result, [compressed])),
    true = erlang:garbage_collect().

%% Emit the complete ETF result in bounded writes outside the measured phase.
result_bytes(<<Chunk:1024/binary, Rest/binary>>) ->
    erlang:display(Chunk),
    result_bytes(Rest);
result_bytes(Rest) -> erlang:display(Rest).

ets_case() ->
    Rows = pairs(55000, []),
    T = ets:new(ets_rt, [ordered_set]),
    Other = ets:new(ets_delete_rt, [set]),
    true = ets:insert(T, Rows),
    true = ets:insert(Other, Rows),
    All = [{{'$1','$2'}, [], ['$_']}],
    Bool = [{{'$1','$2'}, [{'=:=','$2',1}], [true]}],
    None = [{{'$1','$2'}, [{'>','$1',55000}], ['$_']}],
    start(ets),
    Selected = ets:select(T, All),
    Matched = ets:match(T, {'$1',1}),
    Objects = ets:match_object(T, {'_',1}),
    Listed = ets:tab2list(T),
    Count = ets:select_count(T, Bool),
    '$end_of_table' = ets:select(T, None, 1),
    Count = ets:select_delete(T, Bool),
    true = ets:delete_all_objects(T),
    true = ets:delete(Other),
    [] = ets:tab2list(T),
    Rows = Selected,
    Rows = Listed,
    true = length(Matched) =:= Count,
    true = length(Objects) =:= Count,
    true = ets:delete(T),
    finish(ets, {Selected, Matched, Objects, Count}).

etf_case() ->
    Data = {pairs(90000, []), <<0:800000>>, [a|b]},
    start(etf),
    Encoded = term_to_binary(Data),
    Compressed = term_to_binary(Data, [compressed]),
    Data = binary_to_term(Encoded),
    {Data, Length} = binary_to_term(Compressed, [safe,used]),
    Length = byte_size(Compressed),
    [Encoded] = term_to_iovec(Data),
    [Compressed] = term_to_iovec(Data, [compressed]),
    finish(etf, {Encoded, Compressed}).

list_case() ->
    L = sequence(190000, []),
    R = sequence(100000, []),
    start(list),
    A = L ++ R,
    B = L -- R,
    true = length(A) =:= 290000,
    true = length(B) =:= 90000,
    finish(list, {A,B}).

binary_case() ->
    Hay = binary:copy(<<"abcdefghi">>, 50000),
    Long = binary:copy(<<"abcdefghi">>, 500000),
    start(binary),
    nomatch = binary:match(Long, <<"wrong">>),
    nomatch = binary:match(Long, <<"xyz">>, [{scope,{31,4000000}}]),
    Matches = binary:matches(Hay, [<<"abc">>, <<"defghi">>]),
    Split = binary:split(Hay, <<"hi">>, [global,trim]),
    Replaced = binary:replace(Hay, <<"bcd">>, <<"X">>, [global,{insert_replaced,1}]),
    L = binary_to_list(Hay),
    Part = binary_to_list(Hay, 7, 400000),
    Hay = list_to_binary(L),
    true = length(Part) =:= 399994,
    finish(binary, {Matches, Split, Replaced, L, Part}).

unicode_case() ->
    Data = binary:copy(<<97,195,182,226,130,172>>, 80000),
    start(unicode),
    L = unicode:characters_to_list(Data),
    L = unicode:characters_to_list(Data,utf8),
    Data = unicode:characters_to_binary(L),
    Encoded = unicode:characters_to_binary(Data,utf8,{utf16,little}),
    L = unicode:characters_to_list(Encoded,{utf16,little}),
    finish(unicode, {L,Encoded}).

checksum_case() ->
    Data = binary:copy(<<1,2,3,4,5,6,7,8>>, 750000),
    Iodata = [Data,[1,2,3],Data],
    start(checksum),
    M = erlang:md5(Iodata),
    C = erlang:crc32(Iodata),
    C2 = erlang:crc32(71,Iodata),
    A = erlang:adler32(Iodata),
    A2 = erlang:adler32(71,Iodata),
    finish(checksum, {M,C,C2,A,A2}).

maps_case() ->
    P = pairs(100000, []),
    Q = pairs(95000, []),
    start(maps),
    M = maps:from_list(P),
    N = maps:from_list(Q),
    M = maps:merge(M,N),
    L = maps:to_list(M),
    K = maps:keys(M),
    V = maps:values(M),
    100000 = map_size(M),
    100000 = length(L),
    finish(maps, {M,L,K,V}).

regex_case() ->
    Subject = binary:copy(<<"a">>, 500000),
    Pattern = binary:copy(<<"ab">>, 9000),
    FancySubject = <<"a", (binary:copy(<<"x">>, 16000))/binary, "abb">>,
    start(regex),
    {ok, _} = re:compile(Pattern),
    {ok, Compiled} = re:compile(<<"^a+b$">>, []),
    nomatch = re:run(Subject, Compiled),
    nomatch = re:run(Subject, <<"a+b">>, [{capture,none}]),
    {match, [{0,500000}]} = re:run(Subject, <<"^a+$">>),
    {ok, Fancy} = re:compile(<<"(?<=a)(b)\\1$">>),
    FancyMatch = re:run(FancySubject, Fancy),
    {match, [{16002,2}, {16002,1}]} = FancyMatch,
    finish(regex, FancyMatch).

bignum_case() ->
    A = (1 bsl (40000 + binary:decode_unsigned(<<201>>))) + 19,
    B = (1 bsl (36000 + binary:decode_unsigned(<<121>>))) + 11,
    Text = digits(17000, []),
    Bits = byte_size(binary:copy(<<0>>, 6000000)),
    start(bignum),
    Product = A * B,
    A = Product div B,
    0 = Product rem B,
    Value = list_to_integer(Text),
    Text = integer_to_list(Value),
    Base = integer_to_list(Product, 16),
    Product = list_to_integer(Base, 16),
    Huge = 1 bsl Bits,
    1 = Huge bsr Bits,
    finish(bignum, {Product,Value,Base}).

tuple_case() ->
    L = sequence(240000, []),
    Init = pairs(130000, []),
    start(tuple),
    T = list_to_tuple(L),
    L = tuple_to_list(T),
    240000 = tuple_size(erlang:make_tuple(240000, default)),
    U = erlang:make_tuple(240000, default, Init),
    1 = element(1, U),
    default = element(240000,U),
    finish(tuple, {T,U}).

exit_case() ->
    Parent = self(),
    Owner = spawn_opt(fun() -> owner(Parent) end, [{priority,low}]),
    receive {ready, Owner} -> ok end,
    Refs = monitor_many(Owner, 16000, []),
    Owner ! die,
    downs(Owner, Refs),
    acks(Owner, 1000),
    finish(finalize, ets:whereis(exit_rt)).

owner(Parent) ->
    T = ets:new(exit_rt, [ordered_set,named_table]),
    true = ets:insert(T, pairs(55000, [])),
    link_many(self(), Parent, 1000),
    Parent ! {ready,self()},
    receive die -> start(finalize) end.

link_many(_,_,0) -> ok;
link_many(Owner, Parent, N) ->
    spawn_link(fun() ->
        process_flag(trap_exit,true),
        Owner ! {linked,self()},
        receive {'EXIT',Owner,normal} ->
            undefined = ets:whereis(exit_rt),
            Parent ! {ack,Owner}
        end
    end),
    receive {linked,_} -> ok end,
    link_many(Owner, Parent, N - 1).

monitor_many(_,0,Refs) -> Refs;
monitor_many(Owner,N,Refs) ->
    monitor_many(Owner,N - 1,[erlang:monitor(process,Owner)|Refs]).

downs(_,[]) -> ok;
downs(Owner,[_|Refs]) ->
    receive {'DOWN',_,process,Owner,normal} ->
        undefined = ets:whereis(exit_rt)
    end,
    downs(Owner,Refs).

acks(_,0) -> ok;
acks(Owner,N) ->
    receive {ack,Owner} -> acks(Owner,N - 1) end.

-define(MIB, 1048576).

%% Bulk byte BIFs over inputs up to 64 MiB, each step held under 50 ms, one group per
%% reactor (large blocks fragment a 128 MiB linear memory between groups). Within 128 MiB,
%% a BIF that keeps its input and builds an output of the same size gets 48 MiB, and 32 MiB
%% when it cannot know the output's length up front (its chunks and the joined result live
%% at once). A BIF that builds a list gets 288 KiB (two steps of it): the collection of its
%% 4.5 MiB result lands in the last measured step.
bulk_worker(Only) ->
    run_groups(bulk_groups(), Only).

run_groups(Groups, Only) ->
    [bulk(Name, Input, Fun) || {Name, Input, Fun} <- Groups,
                               Only =:= [] orelse [atom_to_list(Name)] -- Only =:= []],
    ok.

%% Outputs and heaps a 96 MiB reactor cannot hold. Each runs in its own process, and on
%% Wasm must end the expected way while the runtime carries on: `done` (it fits, e.g. a
%% 48 MiB concatenation with less room for later appends), `retried` (done after the
%% collector fell back to an exact-size space), `system_limit` (the output cannot be
%% allocated) or `killed` (not even the exact-size space). Native runs just finish.
oom_groups() ->
    Text = <<"0123456789abcdef">>,
    [
        {concat_2x24, fun() -> binary:copy(Text, 3 * ?MIB div 2) end,
         expect(done, fun(B) -> <<B/binary, B/binary>> end)},
        {concat_2x32, fun() -> binary:copy(Text, 2 * ?MIB) end,
         expect(system_limit, fun(B) -> <<B/binary, B/binary>> end)},
        {copy_huge, fun() -> 200 * ?MIB end,
         expect(system_limit, fun(N) -> binary:copy(<<1>>, N) end)},
        {term_to_binary_48, fun() -> 3 * ?MIB end,
         expect(system_limit, fun(N) -> term_to_binary(binary:copy(Text, N)) end)},
        {unicode_48, fun() -> 3 * ?MIB end,
         expect(system_limit, fun(N) -> unicode:characters_to_binary(binary:copy(Text, N)) end)},
        {replace_48, fun() -> 3 * ?MIB end,
         expect(system_limit, fun(N) -> binary:replace(binary:copy(Text, N), <<"f0">>, <<"F0">>, [global]) end)},
        %% 1.2 M cells: the middle of where the fullsweep needs the exact-size space on both
        %% Linux x86-64 and macOS aarch64 builds (1.1-1.5 M and 1.0-1.3 M measured).
        {gc_heap_1200k, fun() -> 1200000 end, expect(retried, fun heap_hog/1)},
        {gc_heap_2m, fun() -> 2000000 end, expect(killed, fun heap_hog/1)},
        {gc_alloc_shortfall, fun() -> 10000 end, everywhere(killed, fun alloc_shortfall/1)}
    ].

%% Runs Fun(In) in its own process; on Wasm checks how it ended against Expect.
expect(Expect, Fun) ->
    fun(In) ->
        Seen = outcome(Fun, In),
        case erlang:system_info(system_architecture) of
            "wasm32" ++ _ when Seen =/= Expect -> erlang:error({expected, Expect, got, Seen});
            _ -> survived
        end
    end.

%% As expect/2, on every target.
everywhere(Expect, Fun) ->
    fun(In) ->
        case outcome(Fun, In) of
            Expect -> survived;
            Seen -> erlang:error({expected, Expect, got, Seen})
        end
    end.

%% How Fun(In), run in its own process, ended.
outcome(Fun, In) ->
    erts_debug:set_internal_state(available_internal_state, true),
    Retries = erts_debug:get_internal_state(gc_exact_retries),
    Kills = erts_debug:get_internal_state(gc_oom_kills),
    {Pid, Ref} = spawn_monitor(fun() -> Fun(In), ok end),
    Outcome = receive
        {'DOWN', Ref, process, Pid, normal} -> done;
        {'DOWN', Ref, process, Pid, killed} -> killed;
        {'DOWN', Ref, process, Pid, {system_limit, _}} -> system_limit;
        {'DOWN', Ref, process, Pid, Reason} -> erlang:error({unexpected, Reason})
    end,
    Retried = erts_debug:get_internal_state(gc_exact_retries) > Retries,
    %% A collector kill is counted (and reported) once per process.
    Killed = erts_debug:get_internal_state(gc_oom_kills) - Kills,
    case {Outcome, Retried, Killed} of
        {done, true, 0} -> retried;
        {killed, _, 1} -> killed;
        {Other, false, 0} -> Other;
        Unclassified -> Unclassified
    end.

%% The collection a heap check of compiled code asks for leaves fewer free words than the
%% check needs (injected: the collector's sizing never does so on its own). Only this
%% process ends, with reason `killed`, counted and reported as a collector kill.
alloc_shortfall(N) ->
    ok = erts_debug:set_internal_state(gc_alloc_shortfall, true),
    Big = dup(N, {N, 1}, []),
    N = length(Big),
    ok.

%% A list of N cells kept live through a fullsweep. (A binary comprehension used to force
%% fullsweeps here by binary pressure, but only because every append charged the whole binary.)
heap_hog(N) ->
    erlang:process_flag(max_heap_size, 0),
    Big = dup(N, {N, 1}, []),
    true = erlang:garbage_collect(),
    P = << <<((I * 31 + 7) rem 256)>> || I <- sequence(60000, []) >>,
    {N, 60000} = {length(Big), byte_size(P)},
    ok.

bulk_groups() ->
    Text = <<"0123456789abcdef">>,
    Bytes = fun(N) -> dup(N div 256, sequence(255, [0]), []) end,
    [
        {copy_repeat, fun() -> Text end, fun(B) -> binary:copy(B, 4 * ?MIB) end},
        {copy_whole, fun() -> binary:copy(Text, 3 * ?MIB) end, fun(B) -> binary:copy(B) end},
        {copy_twice, fun() -> binary:copy(Text, 2 * ?MIB) end, fun(B) -> binary:copy(B, 2) end},
        {copy_unaligned, fun() -> <<1:3, (binary:copy(Text, ?MIB))/binary, 0:5>> end,
         fun(<<_:3, B:(16 * ?MIB)/binary, _:5>>) -> binary:copy(B) end},
        {iolist_binaries, fun() -> big_iodata(binary:copy(Text, ?MIB div 16), 64) end,
         fun(Io) -> iolist_to_binary(Io) end},
        {iolist_bytes, fun() -> Bytes(64 * ?MIB) end, fun(Io) -> iolist_to_binary(Io) end},
        {list_to_binary, fun() -> [binary:copy(Text, 3 * ?MIB), $x] end,
         fun(Io) -> list_to_binary(Io) end},
        {list_to_bin, fun() -> [binary:copy(Text, 3 * ?MIB), $x] end,
         fun(Io) -> binary:list_to_bin(Io) end},
        {iolist_size_bytes, fun() -> Bytes(64 * ?MIB) end, fun(Io) -> iolist_size(Io) end},
        {iolist_size_binaries, fun() -> big_iodata(binary:copy(Text, ?MIB div 16), 64) end,
         fun(Io) -> iolist_size(Io) end},
        {iolist_to_iovec, fun() -> Bytes(64 * ?MIB) end, fun(Io) -> erlang:iolist_to_iovec(Io) end},
        {binary_to_list, fun() -> binary:copy(Text, 18432) end, fun(B) -> binary_to_list(B) end},
        {bin_to_list, fun() -> binary:copy(Text, 18432) end, fun(B) -> binary:bin_to_list(B) end},
        {bitstring_to_list, fun() -> <<(binary:copy(Text, 18432))/binary, 5:3>> end,
         fun(B) -> bitstring_to_list(B) end},
        {list_to_bitstring, fun() -> [binary:copy(Text, 3 * ?MIB), $x, <<5:3>>] end,
         fun(Io) -> list_to_bitstring(Io) end},
        {part, fun() -> binary:copy(Text, 4 * ?MIB) end,
         fun(B) -> {binary:part(B, 1, 64 * ?MIB - 2), binary_part(B, 3, 64 * ?MIB - 5),
                    split_binary(B, 32 * ?MIB)} end},
        {common_prefix, fun() -> B = binary:copy(Text, 2 * ?MIB), [B, binary:copy(B)] end,
         fun(L) -> {binary:longest_common_prefix(L), binary:longest_common_suffix(L)} end},
        {replace, fun() -> binary:copy(Text, 2 * ?MIB) end,
         fun(B) -> binary:replace(B, <<"f0">>, <<"F0">>, [global]) end},
        {term_to_binary, fun() -> binary:copy(Text, 2 * ?MIB) end, fun(B) -> term_to_binary(B) end},
        {binary_to_term, fun() -> term_to_binary(binary:copy(Text, 2 * ?MIB)) end,
         fun(B) -> binary_to_term(B) end},
        {phash2, fun() -> binary:copy(Text, 4 * ?MIB) end, fun(B) -> erlang:phash2(B) end},
        {unicode, fun() -> binary:copy(Text, 2 * ?MIB) end,
         fun(B) -> unicode:characters_to_binary(B) end},
        {append_shared_limit, fun() -> binary:copy(<<"a short line of text here\n">>, 5042) end,
         fun(Doc) -> {size, 126050} = append_limited(binary:split(Doc, <<"\n">>, [global])) end}
    ].

bulk(Group, Input, Fun) ->
    In = Input(),
    %% Building the input is not the BIF's work: keep it out of the measured steps.
    receive after 1 -> ok end,
    start(Group),
    Out = Fun(In),
    erlang:display({finish, Group}),
    receive after 1 -> ok end,
    erlang:display({result, Group, erlang:phash2(Out), shape(Out)}),
    true = erlang:garbage_collect().

shape(B) when is_bitstring(B) -> bit_size(B);
shape(L) when is_list(L) -> length(L);
shape(T) when is_tuple(T) -> [shape(E) || E <- tuple_to_list(T)];
shape(X) -> X.

dup(0, _, Acc) -> Acc;
dup(N, X, Acc) -> dup(N - 1, X, [X | Acc]).

%% One MiB per element: a byte, sub-binaries and a binary tail, nested right.
big_iodata(_, 0) -> [];
big_iodata(Chunk, N) ->
    Entry = [N band 255, binary:part(Chunk, 1, 1000),
             [binary:part(Chunk, 1001, ?MIB div 2 - 1001) | binary:part(Chunk, ?MIB div 2, ?MIB div 2)]],
    [Entry, big_iodata(Chunk, N - 1)].

%% receive ... after waits that end by a message: the timers leave the wheel, so steps do not
%% get slower as such waits accumulate within the timeout. Clients call a server with a
%% 120 s timeout (the long waits of host drivers keep the most timers), and in the measured
%% windows sleep 1 ms after every 2 calls, so the scheduler goes idle and looks for the next
%% timer at the end of a step. The Wasm runner compares the
%% step times of recv_early and recv_late, around 100,000 calls; here the wheel's size and
%% the timers found dead are checked, then the timer semantics around the removal.
-define(RECV_CLIENTS, 16).
-define(RECV_WINDOW, 4000).
-define(RECV_BULK, 100000).

recv_timers() ->
    erts_debug:set_internal_state(available_internal_state, true),
    Stale = erts_debug:get_internal_state(stale_recv_timers),
    Server = spawn(fun echo/0),
    %% A first window warms up the engine (Wasm tiers up) and is not measured.
    _ = timed_calls(Server, ?RECV_WINDOW),
    erlang:display({start, recv_early}),
    _ = timed_calls(Server, ?RECV_WINDOW),
    erlang:display({finish, recv_early}),
    Early = timed_calls(Server, ?RECV_WINDOW, 0),
    _ = timed_calls(Server, ?RECV_BULK, 0),
    erlang:display({start, recv_late}),
    _ = timed_calls(Server, ?RECV_WINDOW),
    erlang:display({finish, recv_late}),
    Late = timed_calls(Server, ?RECV_WINDOW, 0),
    %% Native: the same calls without sleeping (a busy machine stretches 1 ms sleeps), timed on
    %% the wall clock; the Wasm runner's clock counts steps. The late calls may take at most
    %% twice as long as the early ones, with 20 ms to spare.
    Steady = Late =< 2 * Early + 20000,
    erlang:display({recv_late_within_twice_early, Steady}),
    Steady orelse erlang:display({recv_windows_us, Early, Late}),
    true = Steady,
    %% Only the server and this process are waiting, neither with a timeout: no timer is left
    %% of the 120,000 waits, and none of them fired into an ended wait. That none did holds
    %% on Wasm and on one native scheduler, as the gate runs it (BEAMRT_SCHEDULERS=1): with
    %% several, a timer may fire just as another scheduler ends its wait (harmless).
    Left = erts_debug:get_internal_state(timer_wheel_len),
    Fired = erts_debug:get_internal_state(stale_recv_timers) - Stale,
    erlang:display({timer_wheel_len, Left}),
    erlang:display({stale_recv_timers, Fired}),
    {0, 0} = {Left, Fired},
    recv_semantics(),
    exit(Server, kill),
    ok.

echo() ->
    receive {From, Ref, Msg} -> From ! {Ref, Msg} end,
    echo().

call(Server, Msg) ->
    Ref = make_ref(),
    Server ! {self(), Ref, Msg},
    receive {Ref, Reply} -> Reply after 120000 -> timeout end.

%% ?RECV_CLIENTS clients make Calls calls in all, each sleeping 1 ms after every Sleep calls
%% (0: never); the microseconds it took.
timed_calls(Server, Calls) ->
    timed_calls(Server, Calls, 2).

timed_calls(Server, Calls, Sleep) ->
    Started = erlang:monotonic_time(microsecond),
    Parent = self(),
    Clients = [spawn_link(fun() -> client(Server, Calls div ?RECV_CLIENTS, Sleep), Parent ! {done, self()} end)
               || _ <- dup(?RECV_CLIENTS, x, [])],
    [receive {done, C} -> ok end || C <- Clients],
    erlang:monotonic_time(microsecond) - Started.

client(_, 0, _) -> ok;
client(Server, N, Sleep) ->
    N = call(Server, N),
    Sleep > 0 andalso N rem Sleep =:= 0 andalso receive after 1 -> true end,
    client(Server, N - 1, Sleep).

wheel() -> erts_debug:get_internal_state(timer_wheel_len).

recv_semantics() ->
    Base = wheel(),
    %% A wait that times out: its timer fires and leaves the wheel.
    timeout = receive never -> got after 2 -> timeout end,
    erlang:display({timed_out_wait_leaves_wheel, wheel() =:= Base}),
    %% A process killed, or exiting on a signal, while it waits takes its timer with it.
    Waiter = fun() -> receive never -> ok after 60000 -> ok end end,
    Killed = spawn(Waiter),
    Exited = spawn(Waiter),
    wait_until(fun() -> wheel() =:= Base + 2 end),
    exit(Killed, kill),
    exit(Exited, shutdown),
    wait_until(fun() -> wheel() =:= Base end),
    erlang:display({killed_and_exited_waits_leave_wheel, wheel() =:= Base}),
    %% send_after, start_timer and cancel_timer are their own timers, untouched by removal.
    T1 = erlang:send_after(30, self(), first),
    T2 = erlang:start_timer(10, self(), second),
    T3 = erlang:send_after(60000, self(), never),
    Left = erlang:cancel_timer(T3),
    erlang:display({cancel_timer_left, is_integer(Left) andalso Left > 50000 andalso Left =< 60000}),
    false = erlang:cancel_timer(T3),
    Order = [receive {timeout, T2, second} -> second end, receive first -> first end],
    erlang:display({timer_order, Order, erlang:read_timer(T1)}),
    %% A timeout shorter than the wait for a reply still fires.
    erlang:display({short_timeout, receive never -> got after 1 -> timeout end}),
    erlang:display({timers_left, wheel() =:= Base}).

wait_until(Check) ->
    case Check() of
        true -> ok;
        false -> receive after 1 -> wait_until(Check) end
    end.

%% Live timers: the same calls with 10^3, 10^4 and 10^5 timers pending (send_after, 10 to
%% 30 minutes out, spread over the wheel's slots and revolutions). Finding the next deadline
%% does not walk them: the Wasm runner holds the mean step of live_1e5 to twice that of
%% live_1e3, and here the native calls (without sleeping) are held the same way.
live_timers() ->
    Server = spawn(fun echo/0),
    _ = timed_calls(Server, 2 * ?RECV_WINDOW),
    Windows = live_windows(Server, [1000, 10000, 100000], 0, []),
    [{1000, Small}, _, {100000, Large}] = Windows,
    Steady = Large =< 2 * Small + 20000,
    erlang:display({live_1e5_within_twice_1e3, Steady}),
    Steady orelse erlang:display({live_windows_us, Windows}),
    true = Steady,
    exit(Server, kill),
    ok.

live_windows(_, [], _, Acc) ->
    reverse(Acc, []);
live_windows(Server, [Level | Levels], Armed, Acc) ->
    arm(Armed, Level),
    Group = list_to_atom("live_" ++ integer_to_list(Level)),
    erlang:display({start, Group}),
    _ = timed_calls(Server, ?RECV_WINDOW),
    erlang:display({finish, Group}),
    Us = timed_calls(Server, ?RECV_WINDOW, 0),
    live_windows(Server, Levels, Level, [{Level, Us} | Acc]).

arm(N, N) -> ok;
arm(I, N) ->
    erlang:send_after(600000 + (I * 7919) rem 1200000, self(), {timer, I}),
    arm(I + 1, N).

reverse([], Acc) -> Acc;
reverse([H | T], Acc) -> reverse(T, [H | Acc]).

%% Native only, on several schedulers: 16 caller/server pairs, 20,000 calls each with a 120 s
%% timeout. A wait's timer sits in the wheel of the scheduler where the wait began and its
%% process may end the wait on another one, after migrating: every timer still leaves its
%% wheel. (stale_recv_timers is not checked: a timer firing as another scheduler ends its wait
%% counts there, harmlessly.)
recv_timers_schedulers() ->
    erts_debug:set_internal_state(available_internal_state, true),
    Parent = self(),
    Pairs = [spawn(fun() ->
                       Server = spawn(fun echo/0),
                       pair_calls(Server, 20000),
                       exit(Server, kill),
                       Parent ! {done, self()}
                   end) || _ <- dup(16, x, [])],
    [receive {done, P} -> ok end || P <- Pairs],
    erlang:display({schedulers_timer_wheel_len, erts_debug:get_internal_state(timer_wheel_len)}),
    0 = erts_debug:get_internal_state(timer_wheel_len),
    ok.

pair_calls(_, 0) -> ok;
pair_calls(Server, N) ->
    N = call(Server, N),
    pair_calls(Server, N - 1).

%% Appends Lines to one binary in a process whose 64 MiB max_heap_size counts shared
%% binaries: each append is charged for the bytes it adds, so the process is not killed.
append_limited(Lines) ->
    Append = fun() -> exit({size, byte_size(append_all(Lines, <<>>))}) end,
    {Pid, Ref} = spawn_opt(Append, [monitor, {max_heap_size, #{size => 8388608, kill => true,
                                                                 error_logger => false,
                                                                 include_shared_binaries => true}}]),
    receive {'DOWN', Ref, process, Pid, Reason} -> Reason end.

append_all([], Acc) -> Acc;
append_all([L | Lines], Acc) -> append_all(Lines, <<Acc/binary, L/binary>>).
