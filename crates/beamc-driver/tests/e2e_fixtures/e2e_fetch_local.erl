%% R-RT-FETCH-LOCAL differential (TCB_UNTESTED U-RT-FETCH-LOCAL): every admitted builtin
%% (`mach_verify::linear::table::ADMITTED`, all `fetch_local = true`) answers the same, and changes
%% the world the same, with and without an early drain of the inbound queue (`monotonic_time/1`'s
%% answer changes between calls: its case compares the answer's kind). For each case the
%% process first puts signals on its own inbound queue (messages to itself are delivered there and
%% wait for a fetch), calls the builtin (signals not drained), then drains (`receive` with no
%% matching clause and `after 0` fetches the signals into the mailbox and leaves them there) and
%% calls it again; it prints {Case, SameAnswer}. `display/1` also prints its argument each time
%% (the world change, compared by the test as two equal lines). The normal-return arms of
%% get_module_info and load_nif run against this module, which is loaded.
-module(e2e_fetch_local).
-export([main/0]).

main() ->
    Cases = [
        {get_module_info_1, fun() -> erlang:get_module_info(?MODULE) end},
        {get_module_info_2_module, fun() -> erlang:get_module_info(?MODULE, module) end},
        {get_module_info_2_exports, fun() -> erlang:get_module_info(?MODULE, exports) end},
        {get_module_info_2_attributes, fun() -> erlang:get_module_info(?MODULE, attributes) end},
        {get_module_info_2_compile, fun() -> erlang:get_module_info(?MODULE, compile) end},
        {get_module_info_2_md5, fun() -> erlang:get_module_info(?MODULE, md5) end},
        {get_module_info_1_badarg, fun() -> erlang:get_module_info(id(not_a_loaded_module)) end},
        {get_module_info_2_badarg, fun() -> erlang:get_module_info(?MODULE, id(not_an_item)) end},
        {display_1, fun() -> erlang:display({drain_case, id(1)}) end},
        {halt_2_badarg, fun() -> erlang:halt(id(not_a_status), []) end},
        {load_nif_2, fun() -> erlang:load_nif(id("/nonexistent/e2e_fetch_local_nif"), 0) end},
        {load_nif_2_badarg, fun() -> erlang:load_nif(id(not_a_path), 0) end},
        {nif_error_1, fun() -> erlang:nif_error(id({reason, 1})) end},
        {exit_1, fun() -> erlang:exit(id({reason, 2})) end},
        {monotonic_time_1, fun() -> is_integer(erlang:monotonic_time(id(nanosecond))) end},
        {monotonic_time_1_badarg, fun() -> erlang:monotonic_time(id(not_a_unit)) end}
    ],
    run(Cases, 0).

run([], N) ->
    %% every signal reached the mailbox: 3 per case
    erlang:display({drained, count(0) =:= 3 * N});
run([{Name, F} | T], N) ->
    Self = self(),
    Self ! {signal, N, 1},
    Self ! {signal, N, 2},
    erlang:send(Self, {signal, N, 3}),
    Undrained = call(F),
    receive not_a_message -> ok after 0 -> ok end,
    Drained = call(F),
    erlang:display({Name, Undrained =:= Drained}),
    run(T, N + 1).

call(F) ->
    try {returned, F()} catch Class:Reason -> {raised, Class, Reason} end.

count(N) ->
    receive {signal, _, _} -> count(N + 1) after 0 -> N end.

id(X) -> X.
