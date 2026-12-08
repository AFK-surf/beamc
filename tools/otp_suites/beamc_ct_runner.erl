%% A serial Common Test subset shared by erl and the standalone executable.
-module(beamc_ct_runner).
-export([main/1, milliseconds/1, timetrap/1, timetrap_info/0]).

main([Mode, Name, DataDir, PrivDir, Limit | Selected]) ->
    Suite = list_to_atom(Name),
    Groups = optional(Suite, groups, [], []),
    Tree = plan(Suite:all(), Groups, []),
    case Mode of
        "list" -> walk_cases(fun(Key) -> emit({case_id, Key}) end, Tree);
        "run" ->
            Cap = list_to_integer(Limit),
            Config = [{data_dir, DataDir}, {priv_dir, PrivDir}],
            put(beamc_suite_cap, Cap),
            SuiteInfo = optional(Suite, suite, [], []),
            Default = timeout(SuiteInfo, Cap, Cap),
            StartedServices = ensure_kernel_services(),
            try
                run_scope(Suite, init_per_suite, end_per_suite, [], Config,
                          select(Tree, Selected), Default, Cap)
            after
                stop_kernel_services(StartedServices)
            end
    end,
    emit(done),
    erlang:halt(0).

plan({skip, Reason}, _, _) -> {suite_skip, Reason};
plan(Items, Groups, Path) ->
    lists:append([plan_item(Item, Groups, Path) || Item <- Items]).

plan_item(List, Groups, Path) when is_list(List) ->
    plan(List, Groups, Path);
plan_item(Case, _, Path) when is_atom(Case) ->
    [{test, Path ++ [Case], Case}];
plan_item({testcase, Case, _Props}, _, Path) when is_atom(Case) ->
    [{test, Path ++ [Case], Case}];
plan_item({group, Group}, Groups, Path) ->
    plan_item({group, Group, default, []}, Groups, Path);
plan_item({group, Group, Override}, Groups, Path) ->
    plan_item({group, Group, Override, []}, Groups, Path);
plan_item({group, Group, Override, _SubGroupProps}, Groups, Path) ->
    false = lists:member(Group, Path),
    {Props, Items} = case lists:keyfind(Group, 1, Groups) of
        {Group, Tests} -> {[], Tests};
        {Group, Properties, Tests} -> {Properties, Tests}
    end,
    GroupProps = case Override of default -> Props; _ -> Override end,
    [{group, Group, GroupProps, plan(Items, Groups, Path ++ [Group])}];
%% A group defined in place, inside the tests of another group (cowboy's static_handler_SUITE).
plan_item({Group, Props, Items}, Groups, Path)
  when is_atom(Group), is_list(Props), is_list(Items) ->
    false = lists:member(Group, Path),
    [{group, Group, Props, plan(Items, Groups, Path ++ [Group])}];
plan_item(Item, _, _) -> error({unsupported_ct_item, Item}).

select(Tree, []) -> Tree;
select({suite_skip, _} = Skip, _) -> Skip;
select(Tree, Selected) -> select_items(Tree, Selected).

select_items([], _) -> [];
select_items([{test, Key, _} = Test | Rest], Selected) ->
    case lists:member(key(Key), Selected) of
        true -> [Test | select_items(Rest, Selected)];
        false -> select_items(Rest, Selected)
    end;
select_items([{group, Group, Props, Tests} | Rest], Selected) ->
    case select_items(Tests, Selected) of
        [] -> select_items(Rest, Selected);
        Kept -> [{group, Group, Props, Kept} | select_items(Rest, Selected)]
    end.

walk_cases(_, {suite_skip, Reason}) -> emit({suite_skip, Reason});
walk_cases(Fun, Items) ->
    lists:foreach(fun({test, Path, _}) -> Fun(key(Path));
                     ({group, _, _, Tests}) -> walk_cases(Fun, Tests)
                  end, Items).

%% A list of atoms avoids depending on a pretty-printer for protocol identifiers.
%% Test and group names in the manifest contain identifier characters only.
key([Name]) -> atom_to_list(Name);
key([Group | Rest]) -> atom_to_list(Group) ++ "/" ++ key(Rest).

run_scope(_, _, _, _, _, {suite_skip, Reason}, _, _) ->
    emit({suite_skip, Reason});
run_scope(Suite, Init, End, Args, Config, Tests, Default, Cap) ->
    case with_scope_timetrap(Default, Cap, fun() -> setup(Suite, Init, Args, Config) end) of
        {ok, Inner} ->
            try run_items(Suite, Tests, Inner, Default, Cap, false)
            after
                Cleanup = with_scope_timetrap(
                    Default, Cap, fun() -> attempt(Suite, End, Args, Inner, ok) end),
                report_cleanup(End, Args, Cleanup)
            end;
        {Status, Detail} ->
            walk_cases(fun(Key) -> result(Key, Status, Detail) end, Tests)
    end.

run_items(_, [], _, _, _, _) -> pass;
run_items(Suite, [Item | Rest], Config, Default, Cap, Sequence) ->
    Outcome = run_item(Suite, Item, Config, Default, Cap),
    case Sequence andalso (Outcome =:= fail orelse Outcome =:= timeout) of
        true ->
            walk_cases(fun(Key) -> result(Key, skip, sequence_failed) end, Rest),
            fail;
        false ->
            case run_items(Suite, Rest, Config, Default, Cap, Sequence) of
                fail -> fail;
                _ -> Outcome
            end
    end.

run_item(Suite, {test, Path, Case}, Config, Default, Cap) ->
    Key = key(Path),
    emit({start, Key}),
    Info = optional(Suite, Case, [], []),
    Limit = timeout(Info, Default, Cap),
    {Status, Detail} = monitor_case(Suite, Case, Config, Limit, Cap),
    result(Key, Status, Detail),
    Status;
run_item(Suite, {group, Group, Props, Tests}, Config, Default, Cap) ->
    GroupInfo = optional(Suite, group, [Group], []),
    Limit = timeout(GroupInfo, Default, Cap),
    GroupConfig = [{tc_group_properties, [{name, Group} | Props]} | Config],
    case with_scope_timetrap(
             Limit, Cap, fun() -> setup(Suite, init_per_group, [Group], GroupConfig) end) of
        {ok, Inner} ->
            try run_items(Suite, Tests, Inner, Limit, Cap,
                          lists:member(sequence, Props))
            after
                Cleanup = with_scope_timetrap(
                    Limit, Cap, fun() -> attempt(Suite, end_per_group, [Group], Inner, ok) end),
                report_cleanup(end_per_group, [Group], Cleanup)
            end;
        {Status, Detail} ->
            walk_cases(fun(Key) -> result(Key, Status, Detail) end, Tests),
            Status
    end.

setup(Suite, Callback, Args, Config) ->
    case attempt(Suite, Callback, Args, Config, Config) of
        {returned, Inner} when is_list(Inner) -> {ok, Inner};
        Other -> outcome(Callback, Other)
    end.

attempt(Suite, Func, Args, Config, Default) ->
    try optional(Suite, Func, Args ++ [Config], Default) of
        Value -> {returned, Value}
    catch
        Class:Reason:Stack -> {caught, Class, Reason, Stack}
    end.

optional(Suite, Func, Args, Default) ->
    case erlang:function_exported(Suite, Func, length(Args)) of
        true -> apply(Suite, Func, Args);
        false -> Default
    end.

outcome(Stage, {returned, {skip, Reason}}) -> {skip, {Stage, Reason}};
outcome(Stage, {returned, {skipped, Reason}}) -> {skip, {Stage, Reason}};
outcome(Stage, {returned, {fail, Reason}}) -> {fail, {Stage, Reason}};
outcome(Stage, {caught, throw, {beamc_ct_closed_world, Capability}, Stack}) ->
    {skip_closed_world, {Stage, Capability, Stack}};
outcome(Stage, {caught, exit, {skip, Reason}, Stack}) ->
    {skip, {Stage, Reason, Stack}};
outcome(Stage, {caught, Class, Reason, Stack}) ->
    {fail, {Stage, Class, Reason, Stack}};
outcome(testcase, {returned, _}) -> {pass, ok};
outcome(Stage, {returned, Other}) -> {fail, {Stage, invalid_config, Other}}.

report_cleanup(Callback, Args, {caught, Class, Reason, Stack}) ->
    emit({cleanup_fail, Callback, Args, Class, Reason, Stack});
report_cleanup(Callback, Args, {returned, {fail, Reason}}) ->
    emit({cleanup_fail, Callback, Args, Reason});
report_cleanup(_, _, _) -> ok.

monitor_case(Suite, Case, Config, Limit, Cap) ->
    Parent = self(),
    Tag = make_ref(),
    Started = now_ms(),
    {Pid, Monitor} = spawn_monitor(fun() ->
        put(beamc_timetrap, {Parent, Tag, Limit, Cap}),
        Parent ! {Tag, case_result(Suite, Case, Config)}
    end),
    wait_case(Tag, Pid, Monitor, Started + Limit, Started + Cap).

case_result(Suite, Case, Config) ->
    case setup(Suite, init_per_testcase, [Case], Config) of
        {ok, Inner} ->
            %% A missing testcase is an undef, never the default for an optional callback.
            Body = try apply(Suite, Case, [Inner]) of
                Value -> {returned, Value}
            catch
                Class:Reason:Stack -> {caught, Class, Reason, Stack}
            end,
            TestResult = outcome(testcase, Body),
            Cleanup = attempt(Suite, end_per_testcase, [Case],
                              [{tc_status, tc_status(TestResult)} | Inner], ok),
            case Cleanup of
                {returned, {fail, Why}} -> {fail, {end_per_testcase, Why, TestResult}};
                {caught, C, R, S} -> {fail, {end_per_testcase, C, R, S, TestResult}};
                _ -> TestResult
            end;
        Other -> Other
    end.

tc_status({pass, _}) -> ok;
tc_status({skip, Reason}) -> {skipped, Reason};
tc_status({skip_closed_world, Reason}) -> {skipped, Reason};
tc_status({fail, Reason}) -> {failed, Reason}.

wait_case(Tag, Pid, Monitor, Deadline, HardDeadline) ->
    Remaining = max(0, Deadline - now_ms()),
    receive
        {Tag, {set_timetrap, At, Time}} ->
            wait_case(Tag, Pid, Monitor, min(At + Time, HardDeadline), HardDeadline);
        {Tag, Result} ->
            %% Wait for worker teardown before starting another testcase.
            receive {'DOWN', Monitor, process, Pid, _} -> Result end;
        {'DOWN', Monitor, process, Pid, Reason} ->
            {fail, {worker_exit, Reason}}
    after Remaining ->
        exit(Pid, kill),
        receive {'DOWN', Monitor, process, Pid, _} -> ok end,
        {timeout, timetrap}
    end.

timeout(Info, Default, Cap) ->
    case lists:keyfind(timetrap, 1, Info) of
        {timetrap, Time} -> min(milliseconds(Time), Cap);
        false -> Default
    end.

milliseconds({hours, N}) -> trunc(N * 3600000);
milliseconds({minutes, N}) -> trunc(N * 60000);
milliseconds({seconds, N}) -> trunc(N * 1000);
milliseconds(infinity) -> infinity;
milliseconds(N) when is_number(N), N >= 0 -> trunc(N).

with_scope_timetrap(Limit, Cap, Fun) ->
    Prev = put(beamc_timetrap, {scope, make_ref(), Limit, Cap}),
    try Fun()
    after
        case Prev of
            undefined -> erase(beamc_timetrap);
            _ -> put(beamc_timetrap, Prev)
        end
    end.

timetrap(Time) ->
    case get(beamc_timetrap) of
        {scope, Tag, _, Cap} ->
            Ms = min(milliseconds(Time), Cap),
            put(beamc_timetrap, {scope, Tag, Ms, Cap}),
            Tag;
        {Parent, Tag, _, Cap} ->
            Ms = min(milliseconds(Time), Cap),
            put(beamc_timetrap, {Parent, Tag, Ms, Cap}),
            Parent ! {Tag, {set_timetrap, now_ms(), Ms}},
            Tag;
        undefined ->
            Ms = milliseconds(Time),
            Tag = make_ref(),
            put(beamc_timetrap, {scope, Tag, Ms, Ms}),
            Tag
    end.

timetrap_info() ->
    case get(beamc_timetrap) of
        {_, _, Time, _} -> {Time, {false, 1}};
        undefined ->
            Cap = case get(beamc_suite_cap) of
                undefined -> 20000;
                V -> V
            end,
            {Cap, {false, 1}}
    end.

%% Standalone AOT executables do not boot OTP's kernel supervision tree, so
%% start real OTP kernel services on demand when their BEAM modules are linked
%% and stop them cleanly after the suite finishes so wait_user_processes exits.
ensure_kernel_services() ->
    init_os_cmd_shell(),
    lists:flatten([
        start_gen_service(file_server_2, file_server),
        start_socket_registry(),
        start_gen_service(inet_db, inet_db),
        start_gen_service(global_name_server, global)
    ]).

init_os_cmd_shell() ->
    case persistent_term:get(kernel_os_cmd_shell, undefined) of
        undefined ->
            case erlang:function_exported(os, internal_init_cmd_shell, 0) of
                true -> _ = (catch apply(os, internal_init_cmd_shell, [])), ok;
                false -> ok
            end;
        _ -> ok
    end.

start_gen_service(RegName, Mod) ->
    case whereis(RegName) of
        undefined ->
            case erlang:function_exported(Mod, start, 0) of
                true ->
                    try apply(Mod, start, []) of
                        {ok, Pid} when is_pid(Pid) -> [{RegName, Pid}];
                        _ -> []
                    catch
                        _:_ -> []
                    end;
                false -> []
            end;
        _ -> []
    end.

start_socket_registry() ->
    case whereis(socket_registry) of
        undefined ->
            case erlang:function_exported(socket_registry, start, 0) of
                true ->
                    Pid = spawn(fun() -> apply(socket_registry, start, []) end),
                    wait_registered(socket_registry, 50),
                    [{socket_registry, Pid}];
                false -> []
            end;
        _ -> []
    end.

wait_registered(_, 0) -> ok;
wait_registered(Name, N) ->
    case whereis(Name) of
        undefined ->
            receive after 1 -> wait_registered(Name, N - 1) end;
        _ -> ok
    end.

stop_kernel_services(Services) ->
    lists:foreach(fun({_, Pid}) ->
        case is_pid(Pid) andalso is_process_alive(Pid) of
            true ->
                Mon = erlang:monitor(process, Pid),
                exit(Pid, kill),
                receive {'DOWN', Mon, process, Pid, _} -> ok
                after 1000 -> erlang:demonitor(Mon, [flush])
                end;
            false -> ok
        end
    end, lists:reverse(Services)).

now_ms() -> erlang:monotonic_time(millisecond).

result(Key, Status, Detail) -> emit({result, Key, Status, Detail}).

emit(Event) ->
    Line = io_lib:format("~0p~n", [{beamc_ct, Event}]),
    erlang:display_string(stderr, binary_to_list(unicode:characters_to_binary(Line))).
