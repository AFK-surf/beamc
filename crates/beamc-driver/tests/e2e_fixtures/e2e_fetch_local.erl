%% R-RT-FETCH-LOCAL differential (TCB_UNTESTED U-RT-FETCH-LOCAL): every admitted builtin
%% (`mach_verify::linear::table::ADMITTED`, all `fetch_local = true`) answers the same, and changes
%% the world the same, with and without an early drain of the inbound queue (`monotonic_time/1`'s
%% and `os:system_time/1`'s answers change between calls and `erlang:alias/1` returns a fresh
%% reference each time: their cases compare the answer's kind). The ETS cases run against the named
%% table `e2e_fl_tab`; the writes (`ets:insert/2`, `persistent_term:put/2`) write the same value both
%% times. For each case the
%% process first puts signals on its own inbound queue (messages to itself are delivered there and
%% wait for a fetch), calls the builtin (signals not drained), then drains (`receive` with no
%% matching clause and `after 0` fetches the signals into the mailbox and leaves them there) and
%% calls it again; it prints {Case, SameAnswer}. `display/1` also prints its argument each time
%% (the world change, compared by the test as two equal lines). The normal-return arms of
%% get_module_info and load_nif run against this module, which is loaded. The argument rows
%% (`ARG_ADMITTED`) trap_exit and message_queue_data have a case each.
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
        {monotonic_time_1_badarg, fun() -> erlang:monotonic_time(id(not_a_unit)) end},
        {ets_whereis_1, fun() -> is_reference(ets:whereis(id(e2e_fl_tab))) end},
        {ets_whereis_1_undefined, fun() -> ets:whereis(id(not_a_table)) end},
        {ets_safe_fixtable_2, fun() -> ets:safe_fixtable(id(e2e_fl_tab), true) end},
        {ets_safe_fixtable_2_badarg, fun() -> ets:safe_fixtable(id(not_a_table), true) end},
        {alias_1, fun() -> is_reference(erlang:alias(id([]))) end},
        {alias_1_badarg, fun() -> erlang:alias(id([not_an_option])) end},
        {os_system_time_1, fun() -> is_integer(os:system_time(id(millisecond))) end},
        {os_system_time_1_badarg, fun() -> os:system_time(id(not_a_unit)) end},
        {maps_remove_2, fun() -> maps:remove(a, id(#{a => 1, b => 2})) end},
        {maps_remove_2_large, fun() -> maps:remove(id(#{50 => x}), large(100, #{#{50 => x} => 1})) end},
        {maps_remove_2_absent, fun() -> maps:remove(c, id(#{a => 1, b => 2})) end},
        {maps_remove_2_badmap, fun() -> maps:remove(a, id(not_a_map)) end},
        {ets_insert_2, fun() -> ets:insert(id(e2e_fl_tab), {k, 1}) end},
        {ets_insert_2_map_key, fun() -> ets:insert(id(e2e_fl_tab), [{#{a => 1}, 1}, {large(40, #{}), 2}]) end},
        {ets_insert_2_badarg, fun() -> ets:insert(id(e2e_fl_tab), id(not_a_tuple)) end},
        {ets_member_2, fun() -> ets:member(id(e2e_fl_tab), k) end},
        {ets_member_2_map_key, fun() -> {ets:member(e2e_fl_tab, large(40, #{})), ets:member(e2e_fl_tab, id(#{a => 2}))} end},
        {ets_member_2_badarg, fun() -> ets:member(id(not_a_table), k) end},
        {pt_put_2, fun() -> persistent_term:put(id(e2e_fl_key), {v, 1}) end},
        {ets_lookup_2, fun() -> ets:insert(e2e_fl_tab, {l, large(40, #{}), [<<0:800>>, 1.5]}), ets:lookup(id(e2e_fl_tab), l) end},
        {ets_lookup_2_none, fun() -> ets:lookup(id(e2e_fl_tab), no_such_key) end},
        {ets_lookup_2_badarg, fun() -> ets:lookup(id(not_a_table), l) end},
        {ets_lookup_element_3, fun() -> ets:lookup_element(id(e2e_fl_tab), l, 2) end},
        {ets_lookup_element_3_badarg, fun() -> ets:lookup_element(id(e2e_fl_tab), l, 9) end},
        {pt_get_1, fun() -> persistent_term:put(e2e_fl_get, {g, large(40, #{}), [<<0:800>>, 1.5]}), persistent_term:get(id(e2e_fl_get)) end},
        {pt_get_1_map_key, fun() -> persistent_term:put(large(40, #{}), {g, 2}), persistent_term:get(large(40, #{})) end},
        {pt_get_1_badarg, fun() -> persistent_term:get(id(e2e_fl_no_key)) end},
        {pt_get_2, fun() -> persistent_term:get(id(e2e_fl_get), none) end},
        {pt_get_2_default, fun() -> persistent_term:get(id(e2e_fl_no_key), id({none, 1})) end},
        {whereis_1, fun() -> erlang:whereis(id(e2e_fl_name)) =:= self() end},
        {whereis_1_none, fun() -> erlang:whereis(id(e2e_fl_no_name)) end},
        {whereis_1_badarg, fun() -> erlang:whereis(id("e2e_fl_name")) end},
        {get_1, fun() -> put(e2e_fl_dict, {d, large(40, #{}), [<<0:800>>, 1.5]}), erlang:get(id(e2e_fl_dict)) end},
        {get_1_map_key, fun() -> put(large(40, #{}), {d, 2}), erlang:get(large(40, #{})) end},
        {get_1_none, fun() -> erlang:get(id(e2e_fl_no_key)) end},
        {node_0, fun() -> erlang:node() end},
        {nodes_0, fun() -> erlang:nodes() end},
        {node_1, fun() -> {erlang:node(id(self())), erlang:node(make_ref())} end},
        {node_1_badarg, fun() -> erlang:node(id(not_a_pid)) end},
        {band_2, fun() -> {erlang:'band'(id(6), id(3)), erlang:'band'(id(1 bsl 100), id(-1))} end},
        {bor_2, fun() -> {erlang:'bor'(id(6), id(3)), erlang:'bor'(id(1 bsl 100), id(1))} end},
        {bxor_2, fun() -> {erlang:'bxor'(id(6), id(3)), erlang:'bxor'(id(1 bsl 100), id(-1))} end},
        {bxor_2_badarith, fun() -> erlang:'bxor'(id(6), id(1.0)) end},
        {error_1, fun() -> erlang:error(id({reason, 3})) end},
        {error_2, fun() -> erlang:error(id({reason, 3}), [id(a), 1]) end},
        {error_2_none, fun() -> erlang:error(id({reason, 3}), none) end},
        {error_3, fun() -> erlang:error(id({reason, 3}), [id(a)], [{error_info, #{cause => id(c)}}]) end},
        {throw_1, fun() -> erlang:throw(id({ball, 1})) end},
        {atom_to_list_1, fun() -> erlang:atom_to_list(id('an atom')) end},
        {atom_to_list_1_badarg, fun() -> erlang:atom_to_list(id("no atom")) end},
        {eqx_2, fun() -> {erlang:'=:='(large(40, #{}), large(40, #{})), erlang:'=:='(id([1, {2.0}]), id([1, {2}]))} end},
        {nex_2, fun() -> {erlang:'=/='(large(40, #{}), large(40, #{})), erlang:'=/='(id([1, {2.0}]), id([1, {2}]))} end},
        %% (`..._long`: the call yields part-way, so that the scheduler drains the queue inside the first call)
        {append_2, fun() -> id([1, {a}]) ++ id(x) end},
        {append_2_badarg, fun() -> id([1 | 2]) ++ id([]) end},
        {append_2_long, fun() -> longs(id(a)) ++ id([b]) end},
        {list_member_2, fun() -> {lists:member(id({a}), id([1, {a}])), lists:member(id(1.0), id([1, {a}]))} end},
        {list_member_2_badarg, fun() -> lists:member(id(a), id([1 | 2])) end},
        {list_member_2_long, fun() -> lists:member(id(last), longs(id(last))) end},
        {reverse_2, fun() -> lists:reverse(id([1, {a}]), id(x)) end},
        {reverse_2_badarg, fun() -> lists:reverse(id([1 | 2]), id([])) end},
        {reverse_2_long, fun() -> lists:reverse(longs(id(a)), id([b])) end},
        {keyfind_3, fun() -> lists:keyfind(id(2.0), 2, id([x, {a}, {a, 2}])) end},
        {keyfind_3_badarg, fun() -> lists:keyfind(id(a), id(0), id([{a}])) end},
        {keyfind_3_long, fun() -> lists:keyfind(id(a), 1, longs(id({a, 7}))) end},
        {length_1, fun() -> length(id([1, {a}])) end},
        {length_1_badarg, fun() -> length(id([1 | 2])) end},
        {length_1_long, fun() -> length(longs(id(a))) end},
        {integer_to_list_1, fun() -> {integer_to_list(id(-12)), integer_to_list(id(1 bsl 70))} end},
        {integer_to_list_1_badarg, fun() -> integer_to_list(id(a)) end},
        {integer_to_list_1_long, fun() -> integer_to_list(id(-(1 bsl 100000))) end},
        {subtract_2, fun() -> id([1, {a}, 1.0, {a}]) -- id([{a}, 1]) end},
        {subtract_2_bad, fun() -> id([1 | 2]) -- id([1]) end},
        {subtract_2_long, fun() -> longs(id(a)) -- id([7, a]) end},
        {bsl_2, fun() -> {id(-3) bsl id(5), id(7) bsl id(100), id(1 bsl 100) bsl id(-90)} end},
        {bsl_2_bad, fun() -> id(a) bsl id(1) end},
        {bsl_2_long, fun() -> id(3) bsl id(4000000) end},
        {bsr_2, fun() -> {id(-3) bsr id(1), id(1 bsl 100) bsr id(90), id(7) bsr id(-100)} end},
        {bsr_2_bad, fun() -> id(1) bsr id(1.0) end},
        {bsr_2_long, fun() -> (id(-3) bsl 4000000) bsr id(77) end},
        {div_2, fun() -> {id(-7) div id(2), id(1 bsl 100) div id(-(1 bsl 70))} end},
        {div_2_bad, fun() -> id(1 bsl 100) div id(0) end},
        {div_2_long, fun() -> (id(3) bsl 200000) div (id(7) bsl 100000) end},
        {maps_merge_2, fun() -> maps:merge(id(#{a => 1, b => 2}), id(#{b => 3, {c} => 4})) end},
        {maps_merge_2_bad, fun() -> maps:merge(id(#{}), id([a])) end},
        {maps_merge_2_long, fun() -> maps:merge(large(20000, #{}), large(30000, #{a => b})) end},
        {keymember_3, fun() -> {lists:keymember(id(2.0), 2, id([x, {a}, {a, 2}])), lists:keymember(id(b), 1, id([{a}]))} end},
        {keymember_3_bad, fun() -> lists:keymember(id(a), id(0), id([{a}])) end},
        {keymember_3_long, fun() -> lists:keymember(id(a), 1, longs(id({a, 7}))) end},
        {binary_to_list_1, fun() -> binary_to_list(id(<<1, 0, 255>>)) end},
        {binary_to_list_1_bad, fun() -> binary_to_list(id(<<1:9>>)) end},
        {binary_to_list_1_long, fun() -> binary_to_list(binary:copy(id(<<"abcdefg">>), 100000)) end},
        {list_to_binary_1, fun() -> list_to_binary(id([1, [<<2, 3>>, []] | <<4>>])) end},
        {list_to_binary_1_bad, fun() -> list_to_binary(id([1, 256])) end},
        {list_to_binary_1_long, fun() -> list_to_binary(lists:duplicate(id(200000), 7)) end},
        {hd_1, fun() -> erlang:hd(id([{h, large(40, #{})}, 2])) end},
        {hd_1_badarg, fun() -> erlang:hd(id([])) end},
        {self_0, fun() -> erlang:self() end},
        {list_to_atom_1, fun() -> {list_to_atom(id("e2e_fl_made")), list_to_atom(id([16#3b1]))} end},
        {list_to_atom_1_bad, fun() -> list_to_atom(id([a])) end},
        {is_atom_1, fun() -> {erlang:is_atom(id(a)), erlang:is_atom(id("a"))} end},
        {byte_size_1, fun() -> {erlang:byte_size(id(<<1:9>>)), erlang:byte_size(id(<<0:800>>))} end},
        {byte_size_1_bad, fun() -> erlang:byte_size(id([1])) end},
        {minus_1, fun() -> {erlang:'-'(id(7)), erlang:'-'(id(1 bsl 100)), erlang:'-'(id(1.5))} end},
        {minus_1_bad, fun() -> erlang:'-'(id(a)) end},
        {minus_2, fun() -> {erlang:'-'(id(7), id(9)), erlang:'-'(id(1 bsl 100), id(-1)), erlang:'-'(id(1.5), id(1))} end},
        {minus_2_bad, fun() -> erlang:'-'(id(7), id(a)) end},
        {float_to_list_1, fun() -> float_to_list(id(-1.5)) end},
        {float_to_list_1_bad, fun() -> float_to_list(id(1)) end},
        {binary_to_integer_2, fun() -> [erts_internal:binary_to_integer(id(B), id(10)) || B <- [<<"-12">>, <<"x">>, <<"123456789012345678901234">>]] end},
        {ets_first_1, fun() -> ets:insert(e2e_fl_order, [{1}, {large(40, #{})}]), ets:first(id(e2e_fl_order)) end},
        {ets_first_1_bad, fun() -> ets:first(id(not_a_table)) end},
        {ets_next_2, fun() -> {ets:next(id(e2e_fl_order), 1), ets:next(id(e2e_fl_order), id(large(40, #{})))} end},
        {ets_next_2_bad, fun() -> ets:next(id(e2e_fl_tab), id(no_such_key)) end},
        {ets_delete_2, fun() -> ets:insert(e2e_fl_tab, {d, 1}), {ets:delete(id(e2e_fl_tab), d), ets:lookup(e2e_fl_tab, d)} end},
        {ets_delete_2_bad, fun() -> ets:delete(id(not_a_table), d) end},
        {ets_delete_object_2, fun() -> ets:insert(e2e_fl_tab, {d, 1}), {ets:delete_object(id(e2e_fl_tab), {d, 1}), ets:lookup(e2e_fl_tab, d)} end},
        {ets_delete_object_2_bad, fun() -> ets:delete_object(id(e2e_fl_tab), id(not_a_tuple)) end},
        {ets_new_2, fun() -> T = ets:new(id(e2e_fl_new), [ordered_set, {keypos, 2}]), {is_reference(T), ets:insert(T, {a, 1}), ets:lookup(T, 1)} end},
        {ets_new_2_bad, fun() -> ets:new(id(e2e_fl_tab), [named_table]) end},
        {make_ref_0, fun() -> is_reference(erlang:make_ref()) end},
        {rem_2, fun() -> {id(-7) rem id(2), id(1 bsl 100) rem id(-(1 bsl 70) + 1)} end},
        {rem_2_bad, fun() -> id(1 bsl 100) rem id(0) end},
        {rem_2_long, fun() -> (id(3) bsl 200000) rem ((id(7) bsl 100000) + 1) end},
        {iolist_to_binary_1, fun() -> {iolist_to_binary(id([1, [<<2, 3>>, []] | <<4>>])), iolist_to_binary(id(<<5>>))} end},
        {iolist_to_binary_1_bad, fun() -> iolist_to_binary(id([1, a])) end},
        {iolist_to_binary_1_long, fun() -> iolist_to_binary(lists:duplicate(id(200000), [7, <<8>>])) end},
        {integer_to_list_2, fun() -> {integer_to_list(id(-255), id(16)), integer_to_list(id(1 bsl 70), id(36))} end},
        {integer_to_list_2_bad, fun() -> integer_to_list(id(1), id(37)) end},
        {integer_to_list_2_long, fun() -> integer_to_list(id(-(1 bsl 100000)), id(7)) end},
        {maps_keys_1, fun() -> {maps:keys(id(#{2 => a, 1 => b})), maps:keys(large(40, #{}))} end},
        {maps_keys_1_bad, fun() -> maps:keys(id([a])) end},
        {maps_keys_1_long, fun() -> maps:keys(large(100000, #{})) end},
        {maps_from_list_1, fun() -> maps:from_list(id([{a, 1}, {{b}, 2}, {a, 3}])) end},
        {maps_from_list_1_bad, fun() -> maps:from_list(id([{a, 1}, b])) end},
        {maps_from_list_1_long, fun() -> maps:from_list(pairs(50000, [])) end},
        {keysearch_3, fun() -> {lists:keysearch(id(2.0), 2, id([x, {a}, {a, 2}])), lists:keysearch(id(b), 1, id([{a}]))} end},
        {keysearch_3_bad, fun() -> lists:keysearch(id(a), id(0), id([{a}])) end},
        {keysearch_3_long, fun() -> lists:keysearch(id(a), 1, longs(id({a, 7}))) end},
        {element_2, fun() -> erlang:element(id(2), id({a, b, c})) end},
        {element_2_bad, fun() -> erlang:element(id(4), id({a, b})) end},
        {map_get_2, fun() -> erlang:map_get(id(a), id(#{a => 1, b => 2})) end},
        {map_get_2_bad, fun() -> erlang:map_get(id(c), id(#{a => 1})) end},
        {ge_2, fun() -> {id(2) >= id(2), id(1) >= id(2), id(1.0) >= id(1)} end},
        {maps_find_2, fun() -> {maps:find(id(a), id(#{a => 1})), maps:find(id(b), id(#{a => 1}))} end},
        {maps_find_2_bad, fun() -> maps:find(id(a), id(not_a_map)) end},
        {is_map_key_2, fun() -> {erlang:is_map_key(id(a), id(#{a => 1})), erlang:is_map_key(id(b), id(#{a => 1}))} end},
        {is_map_key_2_bad, fun() -> erlang:is_map_key(id(a), id(not_a_map)) end},
        {map_size_1, fun() -> erlang:map_size(id(#{a => 1, b => 2})) end},
        {map_size_1_bad, fun() -> erlang:map_size(id(not_a_map)) end},
        {maps_put_3, fun() -> maps:put(id(b), id(2), id(#{a => 1})) end},
        {maps_put_3_bad, fun() -> maps:put(id(a), id(1), id(not_a_map)) end},
        {tuple_size_1, fun() -> erlang:tuple_size(id({a, b, c})) end},
        {tuple_size_1_bad, fun() -> erlang:tuple_size(id(not_a_tuple)) end},
        {max_2, fun() -> {erlang:max(id(2), id(3)), erlang:max(id(1), id(1.0))} end},
        {min_2, fun() -> {erlang:min(id(2), id(3)), erlang:min(id(1), id(1.0))} end},
        {maps_take_2, fun() -> {maps:take(id(a), id(#{a => 1, b => 2})), maps:take(id(z), id(#{a => 1}))} end},
        {maps_take_2_bad, fun() -> maps:take(id(a), id(not_a_map)) end},
        {add_2, fun() -> {id(2) + id(3), id(1) + id(2.5)} end},
        {add_2_bad, fun() -> id(a) + id(1) end},
        {mul_2, fun() -> {id(2) * id(3), id(2) * id(1.5)} end},
        {mul_2_bad, fun() -> id(a) * id(2) end},
        {not_1, fun() -> {not id(true), not id(false)} end},
        {not_1_bad, fun() -> not id(1) end},
        {split_binary_2, fun() -> erlang:split_binary(id(<<"abcd">>), id(2)) end},
        {split_binary_2_bad, fun() -> erlang:split_binary(id(<<"ab">>), id(5)) end},
        {abs_1, fun() -> erlang:abs(id(-3)) end},
        {abs_1_bad, fun() -> erlang:abs(id(ok)) end},
        {monotonic_time_0, fun() -> is_integer(erlang:monotonic_time()) end},
        {ets_info_2, fun() -> T = ets:new(fl_i15, [set]), R = ets:info(T, size), true = ets:delete(T), R end},
        {ets_info_2_bad, fun() -> ets:info(id(no_such_table_fl_i15), size) end},
        {tl_1, fun() -> erlang:tl(id([1, 2])) end},
        {tl_1_bad, fun() -> erlang:tl(id([])) end},
        {bit_size_1, fun() -> erlang:bit_size(id(<<"ab">>)) end},
        {bit_size_1_bad, fun() -> erlang:bit_size(id(ok)) end},
        {setelement_3, fun() -> erlang:setelement(id(2), id({1, 2}), id(9)) end},
        {setelement_3_bad, fun() -> erlang:setelement(id(0), id(ok), id(ok)) end},
        {maps_is_key_2, fun() -> maps:is_key(id(a), id(#{a => 1})) end},
        {maps_is_key_2_bad, fun() -> maps:is_key(id(a), id([])) end},
        {maps_update_3, fun() -> maps:update(id(a), id(2), id(#{a => 1})) end},
        {maps_update_3_bad, fun() -> maps:update(id(a), id(2), id([])) end},
        {ets_match_2, fun() -> T = ets:new(fl_m, [set]), true = ets:insert(T, {a, 1}), R = ets:match(T, {a, '$1'}), true = ets:delete(T), R end},
        {ets_match_2_bad, fun() -> ets:match(id(no_such_table_fl_m), {a, '$1'}) end},
        {ets_select_2, fun() -> T = ets:new(fl_s, [set]), true = ets:insert(T, {a, 1}), R = ets:select(T, [{{a, '$1'}, [], ['$1']}]), true = ets:delete(T), R end},
        {ets_select_2_bad, fun() -> ets:select(id(no_such_table_fl_s), []) end},
        {ets_take_2, fun() -> T = ets:new(fl_t, [set]), true = ets:insert(T, {a, 1}), R = ets:take(T, a), true = ets:delete(T), R end},
        {ets_take_2_bad, fun() -> ets:take(id(no_such_table_fl_t), a) end},
        {pt_put_2_map_key, fun() -> persistent_term:put(large(40, #{}), id(#{a => [1]})) end},
        %% argument rows (`ARG_ADMITTED`, K2 #1772): process_flag/2 of trap_exit and of
        %% message_queue_data (the latter moves the queue off the heap with signals still on the
        %% inbound queue); each case puts the flag back to what it was, so both calls answer {Old, Value}
        {process_flag_2_trap_exit, fun() -> flag_and_back(trap_exit, true) end},
        {process_flag_2_message_queue_data, fun() -> flag_and_back(message_queue_data, off_heap) end}
    ],
    e2e_fl_tab = ets:new(e2e_fl_tab, [named_table, public, set]),
    e2e_fl_order = ets:new(e2e_fl_order, [named_table, public, ordered_set]),
    true = register(e2e_fl_name, self()),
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

%% 200,000 integers and `Last`
longs(Last) -> longs(200000, [Last]).
longs(0, L) -> L;
longs(N, L) -> longs(N - 1, [N | L]).

%% `[{1, {1}}, ..., {N, {N}} | L]`
pairs(0, L) -> L;
pairs(N, L) -> pairs(N - 1, [{N, {N}} | L]).

large(0, M) -> M;
large(N, M) -> large(N - 1, M#{N => N}).

call(F) ->
    try {returned, F()} catch Class:Reason -> {raised, Class, Reason} end.

count(N) ->
    receive {signal, _, _} -> count(N + 1) after 0 -> N end.

flag_and_back(Flag, Value) ->
    Old = erlang:process_flag(id(Flag), id(Value)),
    Now = erlang:process_flag(id(Flag), Old),
    {Old, Now}.

id(X) -> X.
