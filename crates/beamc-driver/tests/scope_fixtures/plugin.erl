%% The module of the Island `plugins' that the scopes of `scope_main' run.
-module(plugin).
-export([answer/1, sorts/1, crash/1, grow/1, spin/1, others/1, names/1, files/1, pids/1, prints/1,
         forges/1, calls/1, serve/1, otp/1, makes_fun/1, makes_atom/1, nests/1, records/1, folds/1, randoms/1, repeats/1, compares/1]).
-compile(nowarn_deprecated_catch).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_cast/2]).

-export_record([shown]).
-record #own{a = 1}.
-record #shown{a = 1}.

answer(X) -> plugin_util:double(X) + 2.

%% Takes a multiple of its room when it is copied.
repeats(N) -> L = lists:seq(1, N), [L, L, L, L, L, L, L, L].

sorts(L) -> lists:map(fun(X) -> X * 2 end, lists:sort(L)).

%% The two take more than there is room for to compare, and differ in the last element only.
compares(X) -> second({folded(60), 1, 2, 3, 4, 5, 6, 7, X}).

second(Any) ->
    case {folded(60), 1, 2, 3, 4, 5, 6, 7, {a, self()}} of
        Any -> element(2, element(9, Any));
        _ -> differ
    end.

folded(0) -> [1];
folded(N) -> T = folded(N - 1), {T, T}.

crash(X) -> error(X).

grow(L) -> grow([L | binary_to_list(<<0:80000>>)]).

spin(N) -> spin(N + 1).

makes_fun(X) -> fun() -> X end.

makes_atom(Text) -> list_to_atom(Text).

others(Parent) ->
    [why(catch exit(Parent, kill)), why(catch link(Parent)), why(catch process_info(Parent, messages)),
     why(catch group_leader(self(), Parent)), is_reference(monitor(process, Parent))].

names(_) ->
    plugin_table = ets:new(plugin_table, [named_table]),
    register(mainland, self()),
    persistent_term:put(key, mine),
    [why(catch ets:lookup(table, key)), whereis(mainland) =:= self(), whereis(init), persistent_term:get(key),
     length(processes()), registered()].

%% None of these returns.
files(_) ->
    [element(1, catch Call()) || Call <-
        [fun() -> file:read_file("/etc/passwd") end, fun() -> prim_file:read_file("/etc/passwd") end,
         fun() -> open_port({spawn, "ls"}, []) end, fun() -> halt() end, fun() -> init:stop() end,
         fun() -> {ok, _} = gen_tcp:listen(0, []) end, fun() -> os:getenv("HOME") end,
         fun() -> erlang:load_nif("x", 0) end]].

pids(Parent) ->
    [why(catch list_to_pid(pid_to_list(Parent))), why(catch binary_to_term(term_to_binary(Parent))),
     why(catch binary_to_term(term_to_binary(make_ref()))), why(catch list_to_ref("#Ref<0.1.2.3>"))].

prints(X) ->
    io:format("hello ~ts~n", [X]),
    spawn_monitor(fun() -> io:put_chars(["and ", <<"more">>]) end),
    receive {'DOWN', _, process, _, Reason} -> Reason end.

%% Finds the process that prints for the scope and has it print what is no text, and answer someone
%% who is not of the scope.
forges(Parent) ->
    spawn(fun Print() -> io:put_chars("x"), Print() end),
    Printer = printer(group_leader()),
    {_, Forger} = spawn_monitor(fun() ->
        Printer ! {print, self(), <<255>>},
        Printer ! {print, self(), <<"forged">>},
        receive {printed, Printer} -> ok end
    end),
    receive {'DOWN', Forger, process, _, normal} -> ok end,
    Printer ! {print, Parent, <<"last">>},
    Parent ! {forged, self()},
    receive return -> ok end.

printer(Leader) ->
    case process_info(Leader, monitors) of
        {monitors, [{process, Asks}]} ->
            case process_info(Asks, monitors) of
                {monitors, [{process, Printer}]} -> Printer;
                _ -> printer(Leader)
            end;
        _ -> printer(Leader)
    end.

calls({M, F, A}) -> why(catch apply(M, F, A)).

%% The records of the Mainland and its own, and not those of another Island.
records(_) ->
    #own{a = 1} = #own{},
    #plugin:shown{a = 1} = #plugin:shown{},
    #scope_main:plan{a = 1} = #scope_main:plan{},
    [why(catch #other:open{}), why(catch #other:secret{})].

%% Far more bytes than their terms take.
folds(Bytes) ->
    byte_size(iolist_to_binary(lists:foldl(fun(_, T) -> [T, T] end, [Bytes], lists:seq(1, 12)))).

randoms(N) ->
    try byte_size(crypto:strong_rand_bytes(N))
    catch error:undef -> grow([])
    end.

nests(Limits) -> why(catch beamc_scope:run(Limits, fun ?MODULE:answer/1, 1)).

serve(Owner) -> Owner ! {serving, self()}, loop().

loop() -> receive {From, {add, A, B}} -> From ! {self(), A + B}, loop() end.

otp(_) ->
    {ok, Server} = gen_server:start(?MODULE, [], []),
    3 = gen_server:call(Server, {add, 1, 2}),
    timer:sleep(1),
    ok = logger:error("goes nowhere"),
    [why(why(catch gen_server:call(Server, crash))), string:uppercase("abc"), application:get_env(kernel, x),
     re:run("abc", "b", [{capture, all, binary}]), unicode:characters_to_list(<<"é"/utf8>>)].

init(_) -> {ok, 0}.
handle_call({add, A, B}, _, S) -> {reply, A + B, S};
handle_call(crash, _, _) -> error(crashed).
handle_cast(_, S) -> {noreply, S}.

why({'EXIT', {Reason, _}}) -> Reason;
why({Reason, [_ | _]}) -> Reason;
why(Other) -> Other.
