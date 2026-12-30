%% Functions `erlc` never makes. Those with `bad` in the name read memory they have not shown to be
%% there; the others are as close to them as safe code comes. Every function is exported but
%% `private_*`: nothing is known of what they are called with but the calls.
%% Assembled without `beam_validator`:
%%   cd crates/beamc-oracle/tests/safety_fixtures && escript assemble.escript hostile.S
{module, hostile}.
{exports, []}.
{attributes, []}.
{labels, 142}.

%% ---- Tuples ----

{function, bad_element_of_anything, 1, 2}.
  {label,1}. {func_info,{atom,hostile},{atom,bad_element_of_anything},1}.
  {label,2}. {get_tuple_element,{x,0},0,{x,0}}. return.

{function, bad_element_past_the_end, 1, 4}.
  {label,3}. {func_info,{atom,hostile},{atom,bad_element_past_the_end},1}.
  {label,4}. {test,is_tuple,{f,3},[{x,0}]}. {test,test_arity,{f,3},[{x,0},2]}.
  {get_tuple_element,{x,0},2,{x,0}}. return.

{function, ok_last_element, 1, 6}.
  {label,5}. {func_info,{atom,hostile},{atom,ok_last_element},1}.
  {label,6}. {test,is_tuple,{f,5},[{x,0}]}. {test,test_arity,{f,5},[{x,0},2]}.
  {get_tuple_element,{x,0},1,{x,0}}. return.

{function, bad_element_of_some_tuple, 1, 8}.
  {label,7}. {func_info,{atom,hostile},{atom,bad_element_of_some_tuple},1}.
  {label,8}. {test,is_tuple,{f,7},[{x,0}]}.
  {get_tuple_element,{x,0},0,{x,0}}. return.

{function, bad_arity_of_anything, 1, 10}.
  {label,9}. {func_info,{atom,hostile},{atom,bad_arity_of_anything},1}.
  {label,10}. {test,test_arity,{f,9},[{x,0},2]}. return.

{function, bad_select_arity_of_anything, 1, 12}.
  {label,11}. {func_info,{atom,hostile},{atom,bad_select_arity_of_anything},1}.
  {label,12}. {select_tuple_arity,{x,0},{f,11},{list,[1,{f,13},2,{f,13}]}}.
  {label,13}. return.

{function, bad_element_where_the_test_failed, 1, 15}.
  {label,14}. {func_info,{atom,hostile},{atom,bad_element_where_the_test_failed},1}.
  {label,15}. {test,is_tagged_tuple,{f,16},[{x,0},2,{atom,ok}]}. return.
  {label,16}. {get_tuple_element,{x,0},0,{x,0}}. return.

{function, bad_element_after_a_join, 2, 18}.
  {label,17}. {func_info,{atom,hostile},{atom,bad_element_after_a_join},2}.
  {label,18}. {test,is_eq_exact,{f,19},[{x,1},{atom,true}]}.
  {test,is_tagged_tuple,{f,17},[{x,0},3,{atom,ok}]}.
  {label,19}. {get_tuple_element,{x,0},2,{x,0}}. return.

{function, bad_element_after_a_shorter_tuple, 2, 21}.
  {label,20}. {func_info,{atom,hostile},{atom,bad_element_after_a_shorter_tuple},2}.
  {label,21}. {test,is_tuple,{f,20},[{x,0}]}.
  {select_tuple_arity,{x,0},{f,20},{list,[2,{f,22},3,{f,22}]}}.
  {label,22}. {get_tuple_element,{x,0},2,{x,0}}. return.

{function, ok_element_both_have, 2, 24}.
  {label,23}. {func_info,{atom,hostile},{atom,ok_element_both_have},2}.
  {label,24}. {test,is_tuple,{f,23},[{x,0}]}.
  {select_tuple_arity,{x,0},{f,23},{list,[2,{f,25},3,{f,25}]}}.
  {label,25}. {get_tuple_element,{x,0},1,{x,0}}. return.

%% The register was checked, but holds something else since.
{function, bad_element_of_a_new_value, 1, 27}.
  {label,26}. {func_info,{atom,hostile},{atom,bad_element_of_a_new_value},1}.
  {label,27}. {test,is_tagged_tuple,{f,26},[{x,0},2,{atom,ok}]}.
  {allocate,0,1}. {call_ext,1,{extfunc,erlang,get,1}}.
  {get_tuple_element,{x,0},1,{x,0}}. {deallocate,0}. return.

%% What the inner tuple is was never looked at.
{function, bad_element_of_an_element, 1, 29}.
  {label,28}. {func_info,{atom,hostile},{atom,bad_element_of_an_element},1}.
  {label,29}. {test,is_tagged_tuple,{f,28},[{x,0},2,{atom,ok}]}.
  {get_tuple_element,{x,0},1,{x,0}}. {get_tuple_element,{x,0},0,{x,0}}. return.

%% An annotation is a claim of the file, not a fact.
{function, bad_element_of_a_claimed_tuple, 1, 31}.
  {label,30}. {func_info,{atom,hostile},{atom,bad_element_of_a_claimed_tuple},1}.
  {label,31}. {bif,'==',{f,0},[{tr,{x,0},{t_tuple,2,true,#{}}},{atom,ok}],{x,1}}.
  {get_tuple_element,{x,0},1,{x,0}}. return.

%% ---- Lists ----

{function, bad_head_of_anything, 1, 33}.
  {label,32}. {func_info,{atom,hostile},{atom,bad_head_of_anything},1}.
  {label,33}. {get_hd,{x,0},{x,0}}. return.

{function, bad_tail_of_a_list, 1, 35}.
  {label,34}. {func_info,{atom,hostile},{atom,bad_tail_of_a_list},1}.
  {label,35}. {test,is_list,{f,34},[{x,0}]}. {get_tl,{x,0},{x,0}}. return.

{function, ok_tail_of_a_cell, 1, 37}.
  {label,36}. {func_info,{atom,hostile},{atom,ok_tail_of_a_cell},1}.
  {label,37}. {test,is_nonempty_list,{f,36},[{x,0}]}. {get_tl,{x,0},{x,0}}. return.

{function, bad_second_head, 1, 39}.
  {label,38}. {func_info,{atom,hostile},{atom,bad_second_head},1}.
  {label,39}. {test,is_nonempty_list,{f,38},[{x,0}]}. {get_tl,{x,0},{x,0}}.
  {get_list,{x,0},{x,0},{x,1}}. return.

%% ---- From one function to another ----

%% The helper is private; one of its callers gives it something else.
{function, private_bad_second_of_pair, 1, 41}.
  {label,40}. {func_info,{atom,hostile},{atom,private_bad_second_of_pair},1}.
  {label,41}. {get_tuple_element,{x,0},1,{x,0}}. return.

{function, calls_second_of_pair, 1, 43}.
  {label,42}. {func_info,{atom,hostile},{atom,calls_second_of_pair},1}.
  {label,43}. {call_only,1,{f,41}}.

{function, private_ok_first_of_pair, 1, 45}.
  {label,44}. {func_info,{atom,hostile},{atom,private_ok_first_of_pair},1}.
  {label,45}. {get_tuple_element,{x,0},0,{x,0}}. return.

{function, calls_first_of_pair, 1, 47}.
  {label,46}. {func_info,{atom,hostile},{atom,calls_first_of_pair},1}.
  {label,47}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {call_only,1,{f,45}}.

%% A pair the first time around, not the second.
{function, starts_loop, 1, 49}.
  {label,48}. {func_info,{atom,hostile},{atom,starts_loop},1}.
  {label,49}. {test_heap,3,1}. {put_tuple2,{x,1},{list,[{x,0},{x,0}]}}. {call_only,2,{f,51}}.

{function, private_bad_loop, 2, 51}.
  {label,50}. {func_info,{atom,hostile},{atom,private_bad_loop},2}.
  {label,51}. {get_tuple_element,{x,1},0,{x,1}}. {test,is_atom,{f,51},[{x,0}]}. return.

%% A pair, or an atom.
{function, private_ok_maybe_pair, 1, 53}.
  {label,52}. {func_info,{atom,hostile},{atom,private_ok_maybe_pair},1}.
  {label,53}. {test,is_atom,{f,54},[{x,0}]}. return.
  {label,54}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. return.

{function, bad_reads_maybe_pair, 1, 56}.
  {label,55}. {func_info,{atom,hostile},{atom,bad_reads_maybe_pair},1}.
  {label,56}. {allocate,0,1}. {call,1,{f,53}}. {get_tuple_element,{x,0},1,{x,0}}.
  {deallocate,0}. return.

{function, ok_reads_maybe_pair, 1, 58}.
  {label,57}. {func_info,{atom,hostile},{atom,ok_reads_maybe_pair},1}.
  {label,58}. {allocate,0,1}. {call,1,{f,53}}. {test,is_atom,{f,59},[{x,0}]}.
  {deallocate,0}. return.
  {label,59}. {get_tuple_element,{x,0},1,{x,0}}. {deallocate,0}. return.

%% The fun closes over what is not a pair; whoever has it may call it.
{function, closes_over_anything, 1, 61}.
  {label,60}. {func_info,{atom,hostile},{atom,closes_over_anything},1}.
  {label,61}. {make_fun3,{f,63},0,0,{x,0},{list,[{x,0}]}}. return.

{function, private_bad_fun, 1, 63}.
  {label,62}. {func_info,{atom,hostile},{atom,private_bad_fun},1}.
  {label,63}. {get_tuple_element,{x,0},1,{x,0}}. return.

%% What a fun is called with is up to its caller, whatever its maker thinks.
{function, fun_of_a_pair, 1, 65}.
  {label,64}. {func_info,{atom,hostile},{atom,fun_of_a_pair},1}.
  {label,65}. {make_fun3,{f,67},0,0,{x,2},{list,[]}}. {test_heap,3,3}.
  {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {call_fun2,{f,67},1,{tr,{x,2},{t_fun,1,{private_bad_fun_of_a_pair,1},any}}}. return.

{function, private_bad_fun_of_a_pair, 1, 67}.
  {label,66}. {func_info,{atom,hostile},{atom,private_bad_fun_of_a_pair},1}.
  {label,67}. {get_tuple_element,{x,0},0,{x,0}}. return.

%% ---- Floats ----

{function, bad_float_of_anything, 1, 69}.
  {label,68}. {func_info,{atom,hostile},{atom,bad_float_of_anything},1}.
  {label,69}. {fmove,{x,0},{fr,0}}. {test_heap,{alloc,[{words,0},{floats,1}]},1}.
  {fmove,{fr,0},{x,0}}. return.

{function, bad_float_of_a_number, 1, 71}.
  {label,70}. {func_info,{atom,hostile},{atom,bad_float_of_a_number},1}.
  {label,71}. {test,is_number,{f,70},[{x,0}]}. {fmove,{x,0},{fr,0}}.
  {test_heap,{alloc,[{words,0},{floats,1}]},1}. {fmove,{fr,0},{x,0}}. return.

{function, ok_float, 1, 73}.
  {label,72}. {func_info,{atom,hostile},{atom,ok_float},1}.
  {label,73}. {test,is_float,{f,72},[{x,0}]}. {fmove,{x,0},{fr,0}}.
  {test_heap,{alloc,[{words,0},{floats,1}]},1}. {fmove,{fr,0},{x,0}}. return.

{function, ok_converted_float, 1, 75}.
  {label,74}. {func_info,{atom,hostile},{atom,ok_converted_float},1}.
  {label,75}. {fconv,{x,0},{fr,0}}.
  {test_heap,{alloc,[{words,0},{floats,1}]},1}. {fmove,{fr,0},{x,0}}. return.

%% ---- Match contexts ----

{function, bad_match_without_context, 1, 77}.
  {label,76}. {func_info,{atom,hostile},{atom,bad_match_without_context},1}.
  {label,77}. {test,is_binary,{f,76},[{x,0}]}. {bs_get_tail,{x,0},{x,0},1}. return.

{function, ok_match, 1, 79}.
  {label,78}. {func_info,{atom,hostile},{atom,ok_match},1}.
  {label,79}. {test,bs_start_match3,{f,78},1,[{x,0}],{x,0}}. {bs_get_tail,{x,0},{x,0},1}. return.

{function, bad_position_made_up, 1, 81}.
  {label,80}. {func_info,{atom,hostile},{atom,bad_position_made_up},1}.
  {label,81}. {test,bs_start_match3,{f,80},1,[{x,0}],{x,0}}. {move,{integer,99999},{x,1}}.
  {bs_set_position,{x,0},{x,1}}. {bs_get_tail,{x,0},{x,0},1}. return.

{function, bad_position_of_another_context, 2, 83}.
  {label,82}. {func_info,{atom,hostile},{atom,bad_position_of_another_context},2}.
  {label,83}. {test,bs_start_match3,{f,82},2,[{x,0}],{x,0}}.
  {test,bs_start_match3,{f,82},2,[{x,1}],{x,1}}. {bs_get_position,{x,0},{x,2},2}.
  {bs_set_position,{x,1},{x,2}}. {bs_get_tail,{x,1},{x,0},2}. return.

{function, ok_position, 1, 85}.
  {label,84}. {func_info,{atom,hostile},{atom,ok_position},1}.
  {label,85}. {test,bs_start_match3,{f,84},1,[{x,0}],{x,0}}. {bs_get_position,{x,0},{x,1},1}.
  {bs_set_position,{x,0},{x,1}}. {bs_get_tail,{x,0},{x,0},2}. return.

%% A loop calls every round's context the same: a position does not outlive its round.
{function, bad_position_of_the_last_round, 2, 111}.
  {label,110}. {func_info,{atom,hostile},{atom,bad_position_of_the_last_round},2}.
  {label,111}. {test,bs_start_match3,{f,110},2,[{x,0}],{x,0}}. {bs_get_position,{x,0},{x,2},2}.
  {label,112}. {bs_set_position,{x,0},{x,2}}. {bs_get_position,{x,0},{x,2},2}.
  {test,bs_start_match3,{f,110},3,[{x,1}],{x,0}}. {jump,{f,112}}.

{function, ok_position_of_every_round, 2, 114}.
  {label,113}. {func_info,{atom,hostile},{atom,ok_position_of_every_round},2}.
  {label,114}. {test,bs_start_match3,{f,113},2,[{x,0}],{x,0}}. {bs_get_position,{x,0},{x,2},2}.
  {label,115}. {bs_set_position,{x,0},{x,2}}.
  {test,bs_start_match3,{f,113},3,[{x,1}],{x,0}}. {bs_get_position,{x,0},{x,2},2}. {jump,{f,115}}.

%% Joined with a position, a number is none; nor is it once that is joined with one again.
{function, bad_position_that_may_be_a_number, 2, 117}.
  {label,116}. {func_info,{atom,hostile},{atom,bad_position_that_may_be_a_number},2}.
  {label,117}. {test,bs_start_match3,{f,116},2,[{x,0}],{x,0}}. {bs_get_position,{x,0},{x,2},2}.
  {test,is_eq_exact,{f,118},[{x,1},{atom,true}]}. {move,{integer,99999},{x,2}}.
  {label,118}. {test,is_eq_exact,{f,119},[{x,1},{atom,false}]}. {bs_get_position,{x,0},{x,2},2}.
  {label,119}. {bs_set_position,{x,0},{x,2}}. {bs_get_tail,{x,0},{x,0},2}. return.

%% A context changes under whoever holds it.
{function, bad_returns_a_context, 1, 87}.
  {label,86}. {func_info,{atom,hostile},{atom,bad_returns_a_context},1}.
  {label,87}. {test,bs_start_match3,{f,86},1,[{x,0}],{x,0}}. return.

{function, bad_stores_a_context, 1, 89}.
  {label,88}. {func_info,{atom,hostile},{atom,bad_stores_a_context},1}.
  {label,89}. {test,bs_start_match3,{f,88},1,[{x,0}],{x,0}}. {test_heap,2,1}.
  {put_list,{x,0},nil,{x,0}}. return.

{function, bad_sends_a_context, 1, 91}.
  {label,90}. {func_info,{atom,hostile},{atom,bad_sends_a_context},1}.
  {label,91}. {test,bs_start_match3,{f,90},1,[{x,0}],{x,1}}. {allocate,0,2}. send. {deallocate,0}. return.

%% ---- Exceptions ----

%% The raw trace holds return addresses.
{function, bad_returns_a_raw_trace, 1, 93}.
  {label,92}. {func_info,{atom,hostile},{atom,bad_returns_a_raw_trace},1}.
  {label,93}. {allocate,1,1}. {init_yregs,{list,[{y,0}]}}. {'try',{y,0},{f,94}}.
  {call_ext,1,{extfunc,erlang,node,1}}. {try_end,{y,0}}. {deallocate,1}. return.
  {label,94}. {try_case,{y,0}}. {move,{x,2},{x,0}}. {deallocate,1}. return.

{function, ok_returns_a_trace, 1, 96}.
  {label,95}. {func_info,{atom,hostile},{atom,ok_returns_a_trace},1}.
  {label,96}. {allocate,1,1}. {init_yregs,{list,[{y,0}]}}. {'try',{y,0},{f,97}}.
  {call_ext,1,{extfunc,erlang,node,1}}. {try_end,{y,0}}. {deallocate,1}. return.
  {label,97}. {try_case,{y,0}}. {move,{x,2},{x,0}}. build_stacktrace. {deallocate,1}. return.

{function, bad_makes_up_a_trace, 1, 99}.
  {label,98}. {func_info,{atom,hostile},{atom,bad_makes_up_a_trace},1}.
  {label,99}. {allocate,0,1}. build_stacktrace. {deallocate,0}. return.

{function, bad_raises_with_a_made_up_trace, 3, 101}.
  {label,100}. {func_info,{atom,hostile},{atom,bad_raises_with_a_made_up_trace},3}.
  {label,101}. raw_raise. return.

%% ---- What checks for itself ----

{function, ok_map_of_anything, 1, 103}.
  {label,102}. {func_info,{atom,hostile},{atom,ok_map_of_anything},1}.
  {label,103}. {get_map_elements,{f,102},{x,0},{list,[{atom,a},{x,0}]}}. return.

{function, ok_update_of_anything, 1, 105}.
  {label,104}. {func_info,{atom,hostile},{atom,ok_update_of_anything},1}.
  {label,105}. {test_heap,4,1}. {update_record,{atom,inplace},3,{x,0},{x,0},{list,[2,{atom,a}]}}. return.

{function, ok_append_to_anything, 1, 107}.
  {label,106}. {func_info,{atom,hostile},{atom,ok_append_to_anything},1}.
  {label,107}. {bs_create_bin,{f,0},0,1,8,{x,0},{list,[{atom,private_append},1,8,nil,{x,0},{atom,all},{atom,integer},2,1,nil,{integer,7},{integer,8}]}}. return.

{function, ok_calls_anything, 1, 109}.
  {label,108}. {func_info,{atom,hostile},{atom,ok_calls_anything},1}.
  {label,109}. {move,{x,0},{x,1}}. {allocate,0,2}. {call_fun2,{atom,unsafe},1,{x,1}}. {deallocate,0}. return.

%% ---- Built-in functions ----

%% `maps:to_list/1` takes an iterator, too: it returns for `none`, and with the pairs of what is none.
{function, bad_element_after_the_pairs_of_none, 1, 121}.
  {label,120}. {func_info,{atom,hostile},{atom,bad_element_after_the_pairs_of_none},1}.
  {label,121}. {allocate,1,1}. {move,{x,0},{y,0}}. {move,{atom,none},{x,0}}. {call_ext,1,{extfunc,maps,to_list,1}}.
  {get_tuple_element,{y,0},0,{x,0}}. {deallocate,1}. return.

{function, bad_value_of_a_map_or_an_iterator, 1, 123}.
  {label,122}. {func_info,{atom,hostile},{atom,bad_value_of_a_map_or_an_iterator},1}.
  {label,123}. {test,is_tuple,{f,124},[{x,0}]}. {jump,{f,125}}.
  {label,124}. {move,{literal,#{a => {b}}},{x,0}}.
  {label,125}. {allocate,0,1}. {call_ext,1,{extfunc,maps,to_list,1}}. {test,is_nonempty_list,{f,126},[{x,0}]}.
  {get_hd,{x,0},{x,0}}. {get_tuple_element,{x,0},1,{x,0}}. {get_tuple_element,{x,0},0,{x,0}}.
  {label,126}. {deallocate,0}. return.

{function, ok_value_of_a_map_or_an_iterator, 1, 128}.
  {label,127}. {func_info,{atom,hostile},{atom,ok_value_of_a_map_or_an_iterator},1}.
  {label,128}. {allocate,0,1}. {call_ext,1,{extfunc,maps,to_list,1}}. {test,is_nonempty_list,{f,129},[{x,0}]}.
  {get_hd,{x,0},{x,0}}. {get_tuple_element,{x,0},1,{x,0}}.
  {label,129}. {deallocate,0}. return.

%% ---- Loops with two ways in ----

%% The way into the loop at the first block is never taken, and what comes around has been to the other.
{function, bad_element_in_a_loop_entered_behind, 2, 131}.
  {label,130}. {func_info,{atom,hostile},{atom,bad_element_in_a_loop_entered_behind},2}.
  {label,131}. {move,{atom,no},{x,2}}. {test,is_eq_exact,{f,133},[{x,2},{atom,yes}]}.
  {label,132}. {get_tuple_element,{x,0},0,{x,0}}. {test,is_eq_exact,{f,133},[{x,0},{x,1}]}. return.
  {label,133}. {test,is_eq_exact,{f,132},[{x,1},{atom,stop}]}. {jump,{f,132}}.

%% The same, entered at the other.
{function, bad_element_in_a_loop_entered_ahead, 2, 135}.
  {label,134}. {func_info,{atom,hostile},{atom,bad_element_in_a_loop_entered_ahead},2}.
  {label,135}. {move,{atom,no},{x,2}}. {test,is_ne_exact,{f,137},[{x,2},{atom,no}]}.
  {label,136}. {get_tuple_element,{x,0},0,{x,0}}. {test,is_ne_exact,{f,137},[{x,0},{x,1}]}. return.
  {label,137}. {test,is_ne_exact,{f,136},[{x,1},{atom,stop}]}. {jump,{f,136}}.

{function, ok_loop_with_two_ways_in, 2, 139}.
  {label,138}. {func_info,{atom,hostile},{atom,ok_loop_with_two_ways_in},2}.
  {label,139}. {test,is_tuple,{f,138},[{x,0}]}. {test,test_arity,{f,138},[{x,0},2]}. {test,is_eq_exact,{f,141},[{x,1},{atom,yes}]}.
  {label,140}. {get_tuple_element,{x,0},0,{x,1}}. {test,is_eq_exact,{f,141},[{x,1},{atom,stop}]}. return.
  {label,141}. {test,is_eq_exact,{f,140},[{x,1},{atom,stop}]}. {get_tuple_element,{x,0},1,{x,1}}. {jump,{f,140}}.
