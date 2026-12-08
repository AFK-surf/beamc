-module(otp29_process).
-export([main/0, child/1]).

main() ->
    process_flag(trap_exit, false),
    Parent = self(),
    Ref = erts_internal:spawn_request(?MODULE, child, [Parent], [monitor, {reply_tag, started}]),
    receive {started, Ref, ok, Child} ->
        receive ready -> ok after 5000 -> erlang:error(ready_timeout) end,
        Alive = make_ref(),
        ok = erts_internal:is_process_alive(Child, Alive),
        receive {Alive, true} -> ok after 5000 -> erlang:error(alive_timeout) end,
        Flag = erts_internal:process_flag(Child, save_calls, 1),
        receive {Flag, 0} -> ok after 5000 -> erlang:error(flag_timeout) end,
        NewLeader = make_ref(),
        ok = erts_internal:group_leader(Parent, Child, NewLeader),
        receive {NewLeader, true} -> ok after 5000 -> erlang:error(leader_timeout) end,
        Info = process_info(Child),
        {initial_call, {?MODULE, child, 1}} = lists:keyfind(initial_call, 1, Info),
        {group_leader, Parent} = lists:keyfind(group_leader, 1, Info),
        {trap_exit, false} = lists:keyfind(trap_exit, 1, Info),
        %% `{dictionary, Key}` items (proc_lib:get_label/1, initial_call/1 use them).
        erlang:display({dictionary_item,
                        process_info(Child, {dictionary, {label, 1}}),
                        process_info(Child, {dictionary, missing}),
                        process_info(Child, [{dictionary, {label, 1}}, trap_exit, {dictionary, missing}])}),
        Suspend = make_ref(),
        true = erts_internal:suspend_process(Child, [{asynchronous, Suspend}]),
        receive {Suspend, suspended} -> ok after 5000 -> erlang:error(suspend_timeout) end,
        {status, suspended} = process_info(Child, status),
        {suspending, [{Child, 1, 0}]} = process_info(self(), suspending),
        Gc = make_ref(),
        ok = erts_internal:request_system_task(Child, inherit, {garbage_collect, Gc, major}),
        receive {garbage_collect, Gc, true} -> ok after 5000 -> erlang:error(gc_timeout) end,
        true = erlang:resume_process(Child),
        Child ! stop,
        receive {'DOWN', Ref, process, Child, normal} -> ok after 5000 -> erlang:error(down_timeout) end,
        erlang:display({process_requests, true, erlang:spawn_request_abandon(Ref)})
    after 5000 ->
        erlang:error(spawn_timeout)
    end,
    true = erlang:exit_signal(self(), normal),
    Alias = erlang:alias([priority]),
    true = process_flag(trap_exit, true) =:= false,
    self() ! ordinary,
    true = erlang:exit_signal(Alias, priority_test, [priority]),
    receive First -> erlang:display({priority, First =:= {'EXIT', Parent, priority_test}}) end,
    receive ordinary -> ok after 5000 -> erlang:error(priority_timeout) end,
    observe().

%% Observability items (recon, gproc, bandit read them).
observe() ->
    Big = binary:copy(<<7>>, 1000),
    {binary, Bins} = process_info(self(), binary),
    erlang:display({refc_binary_listed,
                    lists:any(fun({Id, 1000, Refs}) -> is_integer(Id) andalso Refs >= 1;
                                 (_) -> false end, Bins)}),
    {backtrace, Bt} = process_info(self(), backtrace),
    erlang:display({backtrace_is_binary, is_binary(Bt) andalso byte_size(Bt) > 0}),
    put(own_key, [own, value]),
    erlang:display({own_dictionary_item, process_info(self(), {dictionary, own_key})}),
    erlang:display({bad_items,
                    [try process_info(self(), Bad) catch error:Reason -> Reason end
                     || Bad <- [{dictionary}, {dictionary, a, b}, {memory, a}, [{dictionary}], [status | x]]]}),
    {memory, Mem} = process_info(self(), memory),
    erlang:display({memory_is_positive, is_integer(Mem) andalso Mem > 0}),
    {current_location, {M, F, A, Loc}} = process_info(self(), current_location),
    erlang:display({current_location, M, F, A, is_list(Loc)}),
    erlang:display({big_kept, byte_size(Big)}),
    error_handler_flag().

%% process_flag(error_handler, M) (Elixir's compiler sets it in every process it spawns).
error_handler_flag() ->
    Old = process_flag(error_handler, otp29_handler),
    Now = process_info(self(), error_handler),
    Back = process_flag(error_handler, Old),
    Bad = try process_flag(error_handler, "x") catch error:R -> R end,
    {Pid, Ref} = spawn_monitor(fun() -> exit(process_flag(error_handler, Old)) end),
    Child = receive {'DOWN', Ref, process, Pid, Why} -> Why after 5000 -> timeout end,
    erlang:display({error_handler, Old, Now, Back, Bad, Child}),
    label_item().

%% process_info(Pid, label): proc_lib:set_label/1 stores it in the dictionary.
label_item() ->
    Unset = process_info(self(), label),
    put('$process_label', {worker, 7}),
    Set = process_info(self(), label),
    erase('$process_label'),
    erlang:display({label, Unset, Set}).

child(Parent) ->
    put({label, 1}, <<"conn">>),
    Parent ! ready,
    receive stop -> ok end.
