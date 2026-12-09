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
