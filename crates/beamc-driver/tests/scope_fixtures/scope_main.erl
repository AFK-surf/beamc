%% The Mainland of the test of scopes: `plugin' and `plugin_util' are the Island `plugins', `other'
%% is the Island `others'.
-module(scope_main).
-export([main/0, whom/0]).
-compile(nowarn_deprecated_catch).

-export_record([plan]).
-record #plan{a = 1}.

-define(IS(Expected, Expr), is(??Expr, Expected, Expr)).
-define(LIMITS, #{memory => 64_000_000, timeout => 5000}).

main() ->
    register(mainland, self()),
    ets:new(table, [named_table, public]),
    ets:insert(table, {key, value}),
    persistent_term:put(key, value),
    run(),
    cut_off(),
    output(),
    by_name([list_to_atom(Name) || Name <- ["plugin", "other"]]),
    goes_on(),
    gives_back(),
    ?IS(true, whereis(mainland) =:= self()),
    ?IS([{key, value}], ets:lookup(table, key)),
    ?IS(value, persistent_term:get(key)),
    ?IS(undefined, ets:info(plugin_table)),
    erlang:display(done).

is(_, Same, Same) -> ok;
is(What, Expected, Got) ->
    erlang:display({What, expected, Expected, got, Got}),
    halt(1).

run() ->
    ?IS({ok, 42}, beamc_scope:run(?LIMITS, fun plugin:answer/1, 20)),
    ?IS({ok, [2, 4, 6]}, beamc_scope:run(?LIMITS, fun plugin:sorts/1, [3, 1, 2])),
    ?IS({ok, {other, 1}}, beamc_scope:run(?LIMITS, fun other:f/1, 1)),
    {error, {crashed, {oops, [{plugin, crash, 1, _} | _]}}} = beamc_scope:run(?LIMITS, fun plugin:crash/1, oops),
    {error, {crashed, {undef, _}}} = beamc_scope:run(?LIMITS, fun plugin:no_such_function/1, x),
    ?IS({error, memory_exceeded}, beamc_scope:run(#{memory => 4_000_000}, fun plugin:grow/1, [])),
    ?IS({error, memory_exceeded}, beamc_scope:run(#{memory => 4_000_000}, fun plugin:folds/1, <<0:1_000_000/unit:8>>)),
    ?IS({error, memory_exceeded}, beamc_scope:run(#{memory => 4_000_000}, fun plugin:randoms/1, 4_000_000_000)),
    ?IS({error, memory_exceeded}, beamc_scope:run(#{memory => 4_000_000}, fun plugin:compares/1, 12_345_678)),
    ?IS({error, timed_out}, beamc_scope:run(#{memory => 4_000_000, timeout => 50}, fun plugin:spin/1, 0)),
    {error, {crashed, _}} = beamc_scope:run(?LIMITS, fun plugin:makes_fun/1, 1),
    {error, {crashed, _}} = beamc_scope:run(?LIMITS, fun plugin:makes_atom/1, "an atom of the plugin alone"),
    ?IS({ok, mainland}, beamc_scope:run(?LIMITS, fun plugin:makes_atom/1, "mainland")),
    results().

%% What a scope returns has to fit in what it may hold, together with the copy that leaves it. If it
%% does not, the scope ends for its memory, and not for a bad result.
results() ->
    L = lists:seq(1, 10_000),
    ?IS({true, true}, results({ok, [L, L, L, L, L, L, L, L]}, lists:seq(100_000, 6_100_000, 200_000), false, false)).

%% Whether any limit was enough, and whether any was not.
results(_, [], Enough, Short) -> {Enough, Short};
results(All, [Limit | Limits], Enough, Short) ->
    case beamc_scope:run(#{memory => Limit}, fun plugin:repeats/1, 10_000) of
        All -> results(All, Limits, true, Short);
        {error, memory_exceeded} -> results(All, Limits, Enough, true)
    end.

%% What a scope can not reach.
cut_off() ->
    ?IS({ok, [badarg, badarg, badarg, badarg, true]}, beamc_scope:run(?LIMITS, fun plugin:others/1, self())),
    {ok, [badarg, true, undefined, mine, 2, Registered]} = beamc_scope:run(?LIMITS, fun plugin:names/1, x),
    ?IS([mainland], Registered),
    ?IS({ok, lists:duplicate(8, 'EXIT')}, beamc_scope:run(?LIMITS, fun plugin:files/1, x)),
    ?IS({ok, [notsup, badarg, badarg, notsup]}, beamc_scope:run(?LIMITS, fun plugin:pids/1, self())),
    ?IS({ok, [crashed, "ABC", undefined, {match, [<<"b">>]}, "é"]}, beamc_scope:run(?LIMITS, fun plugin:otp/1, x)).

output() ->
    Self = self(),
    Before = length(processes()),
    {error, {crashed, {terminated, _}}} = beamc_scope:run(?LIMITS, fun plugin:prints/1, "a"),
    Output = fun(Text) -> Self ! {output, Text} end,
    Limits = ?LIMITS,
    ?IS({ok, normal}, beamc_scope:run(Limits#{output => Output}, fun plugin:prints/1, "b")),
    [receive {output, Text} -> ok end || Text <- [<<"hello b\n">>, <<"and more">>]],
    %% The process that prints is gone with its scope, whatever the scope made it do, and is gone if
    %% there was none.
    {ok, Scope} = beamc_scope:start(Limits#{output => Output}, fun plugin:forges/1, Self),
    Ended = monitor(process, beamc_scope:pid(Scope)),
    Forges = receive {forged, Pid} -> Pid after 30_000 -> error(forges) end,
    %% The scope ends while the process that prints waits for this one to take its answer.
    receive {printed, _} -> Forges ! return after 30_000 -> error(printed) end,
    ?IS({ok, ok}, receive {'DOWN', Ended, process, _, Reason} -> beamc_scope:result(Reason) end),
    {'EXIT', {badarg, _}} = catch beamc_scope:run(Limits#{output => Output, memory := -1}, fun plugin:answer/1, 1),
    are_left(Before, erlang:monotonic_time(second) + 30),
    ?IS([<<"forged">>, <<"last">>], printed()).

printed() ->
    receive
        {output, <<"x">>} -> printed();
        {output, Text} -> [Text | printed()]
    after 0 -> []
    end.

are_left(Processes, Until) ->
    case length(processes()) of
        Left when Left =< Processes -> ok;
        More ->
            erlang:monotonic_time(second) < Until orelse error({processes, More, Processes}),
            receive after 10 -> are_left(Processes, Until) end
    end.

%% Names the compiler does not see in the program: outside its scopes an Island has no functions.
by_name([Plugin, Other]) ->
    {'EXIT', {undef, _}} = catch Plugin:answer(1),
    {'EXIT', {undef, _}} = catch apply(Plugin, answer, [1]),
    F = fun Plugin:answer/1,
    {'EXIT', {undef, _}} = catch F(1),
    ?IS(false, erlang:function_exported(Plugin, answer, 1)),
    {_, Ref} = spawn_monitor(Plugin, answer, [1]),
    receive {'DOWN', Ref, process, _, {undef, _}} -> ok end,
    ?IS({ok, 42}, beamc_scope:run(?LIMITS, F, 20)),
    ?IS({ok, undef}, beamc_scope:run(?LIMITS, fun plugin:calls/1, {Other, f, [1]})),
    ?IS({ok, 4}, beamc_scope:run(?LIMITS, fun plugin:calls/1, {Plugin, answer, [1]})),
    ?IS({ok, undefined}, beamc_scope:run(?LIMITS, fun plugin:calls/1, {?MODULE, whom, []})),
    %% Nor does anything tell of a module where it has no functions.
    Asked = fun(Name, Args) -> {ok, Answer} = beamc_scope:run(?LIMITS, fun plugin:calls/1, {erlang, Name, Args}), Answer end,
    ?IS([true, false, true], [Asked(module_loaded, [M]) || M <- [Plugin, Other, ?MODULE]]),
    ?IS([Plugin, badarg, ?MODULE], [Asked(get_module_info, [M, module]) || M <- [Plugin, Other, ?MODULE]]),
    InCode = fun(Name) -> [element(2, beamc_scope:run(?LIMITS, fun plugin:calls/1, {code, Name, [M]})) || M <- [Plugin, Other, ?MODULE]] end,
    ?IS([{module, Plugin}, {error, nofile}, {module, ?MODULE}], InCode(ensure_loaded)),
    %% Nor of where the files of the program are.
    ?IS([{file, embedded}, false, {file, embedded}], InCode(is_loaded)),
    ?IS(false, erlang:module_loaded(Plugin)),
    ?IS(false, code:is_loaded(Plugin)),
    {file, _} = code:is_loaded(?MODULE),
    {'EXIT', {badarg, _}} = catch erlang:get_module_info(Plugin),
    ?IS({ok, #{is_exported => false}}, beamc_scope:run(?LIMITS, fun plugin:calls/1, {records, get_definition, [Plugin, own]})),
    ?IS({ok, badarg}, beamc_scope:run(?LIMITS, fun plugin:calls/1, {records, get_definition, [Other, secret]})),
    ?IS({ok, [{badrecord, {other, open}}, {badrecord, {other, secret}}]}, beamc_scope:run(?LIMITS, fun plugin:records/1, x)),
    {'EXIT', {{badrecord, {plugin, shown}}, _}} = catch #plugin:shown{},
    %% A scope starts none.
    ?IS({ok, notsup}, beamc_scope:run(?LIMITS, fun plugin:nests/1, ?LIMITS)).

whom() -> whereis(mainland).

goes_on() ->
    {ok, Scope} = beamc_scope:start(#{memory => 32_000_000}, fun plugin:serve/1, self()),
    Server = receive {serving, Pid} -> Pid end,
    Server ! {self(), {add, 1, 2}},
    ?IS(3, receive {Server, Sum} -> Sum end),
    #{memory := Memory, peak := Peak, processes := 2} = beamc_scope:info(Scope),
    ?IS(true, 0 < Memory andalso Memory =< Peak andalso Peak < 32_000_000),
    Ended = monitor(process, Server),
    {'EXIT', {badarg, _}} = catch exit(Server, kill),
    {'EXIT', {badarg, _}} = catch link(Server),
    ?IS(0, beamc_scope:stop(Scope)),
    receive {'DOWN', Ended, process, Server, _} -> ok end,
    ?IS(undefined, beamc_scope:info(Scope)),
    ?IS(0, beamc_scope:stop(Scope)),
    %% It ends with the process that started it.
    Self = self(),
    Owner = spawn(fun() ->
        {ok, Owned} = beamc_scope:start(#{memory => 32_000_000}, fun plugin:serve/1, Self),
        Self ! {owned, Owned},
        receive never -> ok end
    end),
    Owned = receive {owned, S} -> S end,
    receive {serving, _} -> ok end,
    Over = monitor(process, beamc_scope:pid(Owned)),
    exit(Owner, kill),
    receive {'DOWN', Over, process, _, Reason} -> {error, stopped} = beamc_scope:result(Reason) end.

%% Many scopes, at once and in turn: all that they held is free again.
gives_back() ->
    Many = fun() ->
        Runs = [spawn_monitor(fun() -> {ok, _} = beamc_scope:run(?LIMITS, fun plugin:sorts/1, lists:seq(1, 1000)) end)
                || _ <- lists:seq(1, 20)],
        [receive {'DOWN', Ref, process, _, Reason} -> ?IS(normal, Reason) end || {_, Ref} <- Runs]
    end,
    Many(),
    Before = length(processes()),
    [Many() || _ <- lists:seq(1, 10)],
    ?IS(Before, length(processes())).
