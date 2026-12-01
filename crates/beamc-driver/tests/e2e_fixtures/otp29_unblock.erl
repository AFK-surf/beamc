-module(otp29_unblock).
-export([main/1]).

-record #request{required, mode=default}.

main([CodeDir]) ->
    distribution(),
    monitors(),
    gc(),
    debug_state(),
    code_registry(CodeDir),
    native_records(),
    erlang:display(otp29_unblock_ok).

distribution() ->
    false = process_flag(async_dist, true),
    true = process_flag(async_dist, true),
    {async_dist, true} = process_info(self(), async_dist),
    true = process_flag(async_dist, false),
    badarg = failure(fun() -> process_flag(async_dist, invalid) end),
    {async_dist, false} = process_info(self(), async_dist),

    ok = net_kernel:monitor_nodes(true),
    ok = net_kernel:monitor_nodes(false),
    ok = net_kernel:monitor_nodes(true, [nodedown_reason, {node_type, all}]),
    ok = net_kernel:monitor_nodes(false, [nodedown_reason, {node_type, all}]),
    ok = net_kernel:monitor_nodes(true, #{node_type => all, connection_id => true}),
    ok = net_kernel:monitor_nodes(false, #{node_type => all, connection_id => true}),
    {error, {unknown_options, #{unknown := true}}} =
        net_kernel:monitor_nodes(true, #{unknown => true}),
    {error, {bad_option_value, #{connection_id := invalid}}} =
        net_kernel:monitor_nodes(true, #{connection_id => invalid}),
    error = net_kernel:monitor_nodes(invalid),
    false = erlang:is_builtin(net_kernel, monitor_nodes, 2),
    ok.

monitors() ->
    Pid = spawn(fun wait_for_stop/0),
    true = register(otp29_unblock_monitor, Pid),
    Ref = monitor(process, otp29_unblock_monitor),
    Name = {otp29_unblock_monitor, node()},
    Self = self(),
    {monitors, [{process, Name}]} = process_info(Self, monitors),
    [{monitored_by, [Self]}, {monitors, []}] = process_info(Pid, [monitored_by, monitors]),
    Pid ! stop,
    receive {'DOWN', Ref, process, Name, normal} -> ok
    after 5000 -> erlang:error(monitored_process_did_not_exit)
    end,
    {monitors, []} = process_info(Self, monitors),
    undefined = process_info(Pid, monitors),
    ok.

wait_for_stop() ->
    receive stop -> ok end.

gc() ->
    false = erlang:is_builtin(erlang, garbage_collect, 1),
    false = erlang:is_builtin(erlang, garbage_collect, 2),
    true = erlang:garbage_collect(self()),
    true = erlang:garbage_collect(self(), [{type, minor}]),
    badarg = failure(fun() -> erlang:garbage_collect(invalid) end),
    badarg = failure(fun() -> erlang:garbage_collect(self(), [{type, invalid}]) end),
    badarg = failure(fun() -> erlang:garbage_collect(self(), [{type, major} | invalid]) end),
    Pid = spawn(fun wait_for_stop/0),
    Ref = monitor(process, Pid),
    true = erlang:garbage_collect(Pid, [{type, major}]),
    Request = {make_ref(), [opaque, request]},
    async = erlang:garbage_collect(Pid, [{async, Request}, {type, minor}]),
    receive {garbage_collect, Request, true} -> ok
    after 5000 -> erlang:error(gc_reply_missing)
    end,
    Pid ! stop,
    receive {'DOWN', Ref, process, Pid, normal} -> ok
    after 5000 -> erlang:error(gc_process_did_not_exit)
    end,
    false = erlang:garbage_collect(Pid),
    async = erlang:garbage_collect(Pid, [{async, Request}]),
    receive {garbage_collect, Request, false} -> ok
    after 5000 -> erlang:error(dead_gc_reply_missing)
    end.

debug_state() ->
    undef = failure(fun() -> erts_debug:set_internal_state(ets_force_trap, true) end),
    false = erts_debug:set_internal_state(available_internal_state, true),
    notsup = erts_debug:set_internal_state(ets_force_trap, true),
    notsup = erts_debug:set_internal_state(ets_force_trap, false),
    true = erts_debug:set_internal_state(available_internal_state, false),
    undef = failure(fun() -> erts_debug:set_internal_state(ets_force_trap, false) end),
    ok.

code_registry(CodeDir) ->
    true = lists:member(CodeDir, code:get_path()),
    preloaded = code:which(erlang),
    Beam = CodeDir ++ "/otp29_unblock.beam",
    Beam = code:which(?MODULE),
    non_existing = code:which(otp29_unblock_missing_module),
    function_clause = failure(fun() -> code:which(12) end),
    false = erlang:is_builtin(code, get_path, 0),
    false = erlang:is_builtin(code, which, 1),
    ok.

native_records() ->
    Module = ?MODULE,
    Options = #{is_exported => false},
    Before = make_request(first),
    Variant = decode_record(Module, request, required, extra),
    [required, extra] = records:get_field_names(Variant),
    Before = make_request(first),
    default = records:get(mode, make_request(second)),
    {Options, [required, {mode, default}]} = records:get_definition(Module, request),
    ok.

%% ETF RECORD_EXT carries a shape independent of the module's declaration.
decode_record(Module, Name, First, Second) ->
    <<131, ModuleBin/binary>> = term_to_binary(Module),
    <<131, NameBin/binary>> = term_to_binary(Name),
    <<131, FirstBin/binary>> = term_to_binary(First),
    <<131, SecondBin/binary>> = term_to_binary(Second),
    <<131, Other/binary>> = term_to_binary(other),
    <<131, Value/binary>> = term_to_binary(42),
    binary_to_term(
        <<131, 67, 2:32, 0, ModuleBin/binary, NameBin/binary,
          FirstBin/binary, SecondBin/binary, Other/binary, Value/binary>>).

make_request(Value) ->
    #request{required=Value}.

failure(Fun) ->
    try Fun() catch error:Reason -> Reason end.
