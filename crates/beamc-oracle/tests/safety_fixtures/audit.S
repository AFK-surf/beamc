%% More of what `erlc` never makes, as in `hostile.S`.
%% Assembled without `beam_validator`:
%%   cd crates/beamc-oracle/tests/safety_fixtures && escript assemble.escript audit.S
{module, audit}.
{exports, []}.
{attributes, []}.
{labels, 100}.

%% ---- Messages ----

%% The message is the mailbox's until it is taken, and stays where it is until the collector has seen
%% all that points to it (`a_message_kept_before_it_is_taken_stays`).
{function, ok_keeps_a_message_not_taken, 1, 2}.
  {label,1}. {func_info,{atom,audit},{atom,ok_keeps_a_message_not_taken},1}.
  {label,2}. {loop_rec,{f,3},{x,0}}. {test_heap,2,1}. {put_list,{x,0},nil,{x,0}}. return.
  {label,3}. {wait,{f,2}}.

{function, ok_returns_a_message_not_taken, 1, 5}.
  {label,4}. {func_info,{atom,audit},{atom,ok_returns_a_message_not_taken},1}.
  {label,5}. {loop_rec,{f,6},{x,0}}. return.
  {label,6}. {wait,{f,5}}.

{function, ok_calls_with_a_message_not_taken, 1, 8}.
  {label,7}. {func_info,{atom,audit},{atom,ok_calls_with_a_message_not_taken},1}.
  {label,8}. {loop_rec,{f,9},{x,0}}. {allocate,0,1}. {call_ext,1,{extfunc,erlang,self,1}}. {deallocate,0}. return.
  {label,9}. {wait,{f,8}}.

{function, ok_keeps_a_message_and_goes_on, 1, 11}.
  {label,10}. {func_info,{atom,audit},{atom,ok_keeps_a_message_and_goes_on},1}.
  {label,11}. {loop_rec,{f,12},{x,1}}. {test_heap,2,2}. {put_list,{x,1},{x,0},{x,0}}. {loop_rec_end,{f,11}}.
  {label,12}. {wait,{f,11}}.

{function, ok_takes_a_message, 1, 14}.
  {label,13}. {func_info,{atom,audit},{atom,ok_takes_a_message},1}.
  {label,14}. {loop_rec,{f,15},{x,0}}. {test,is_tuple,{f,16},[{x,0}]}. {test,test_arity,{f,16},[{x,0},2]}.
  {get_tuple_element,{x,0},0,{x,1}}. {test,is_eq_exact,{f,16},[{x,1},{atom,a}]}. remove_message. {move,{x,1},{x,0}}. return.
  {label,16}. {loop_rec_end,{f,14}}.
  {label,15}. {wait,{f,14}}.

%% ---- Calls ----

{function, private_takes_a_pair, 1, 23}.
  {label,22}. {func_info,{atom,audit},{atom,private_takes_a_pair},1}.
  {label,23}. {get_tuple_element,{x,0},1,{x,0}}. return.

{function, private_with_an_inside, 1, 27}.
  {label,26}. {func_info,{atom,audit},{atom,private_with_an_inside},1}.
  {label,27}. {test,is_tuple,{f,26},[{x,0}]}. {test,test_arity,{f,26},[{x,0},2]}.
  {label,28}. {get_tuple_element,{x,0},1,{x,0}}. return.

{function, ok_calls_with_a_pair, 1, 30}.
  {label,29}. {func_info,{atom,audit},{atom,ok_calls_with_a_pair},1}.
  {label,30}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {allocate,0,1}. {call,1,{f,27}}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {deallocate,0}. {call_only,1,{f,23}}.

%% ---- Loops ----

%% The argument is another one by the time the function returns.
{function, private_ok_another_argument, 2, 32}.
  {label,31}. {func_info,{atom,audit},{atom,private_ok_another_argument},2}.
  {label,32}. {test,is_tuple,{f,33},[{x,0}]}. {test,test_arity,{f,33},[{x,0},2]}. return.
  {label,33}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {jump,{f,32}}.

{function, bad_argument_of_another_round, 2, 35}.
  {label,34}. {func_info,{atom,audit},{atom,bad_argument_of_another_round},2}.
  {label,35}. {allocate,1,2}. {move,{x,0},{y,0}}. {call,2,{f,32}}. {get_tuple_element,{y,0},0,{x,0}}. {deallocate,1}. return.

{function, ok_result_of_another_round, 2, 37}.
  {label,36}. {func_info,{atom,audit},{atom,ok_result_of_another_round},2}.
  {label,37}. {allocate,0,2}. {call,2,{f,32}}. {get_tuple_element,{x,0},0,{x,0}}. {deallocate,0}. return.

%% The test was of the value of the round before.
{function, bad_test_of_another_round, 2, 39}.
  {label,38}. {func_info,{atom,audit},{atom,bad_test_of_another_round},2}.
  {label,39}. {bif,is_tuple,{f,0},[{x,0}],{x,2}}. {move,{x,1},{x,3}}.
  {label,40}. {test,is_eq_exact,{f,38},[{x,2},{atom,true}]}. {bif,tuple_size,{f,0},[{x,0}],{x,2}}.
  {test,is_eq_exact,{f,41},[{x,2},{integer,1}]}. {get_tuple_element,{x,0},0,{x,0}}. return.
  {label,41}. {move,{x,3},{x,0}}. {move,{atom,true},{x,2}}. {test,is_eq_exact,{f,42},[{x,1},{atom,a}]}. {jump,{f,40}}.
  {label,42}. {get_tuple_element,{x,0},0,{x,0}}. return.

{function, bad_size_of_another_round, 2, 44}.
  {label,43}. {func_info,{atom,audit},{atom,bad_size_of_another_round},2}.
  {label,44}. {bif,tuple_size,{f,0},[{x,0}],{x,2}}. {move,{x,1},{x,0}}.
  {label,45}. {test,is_eq_exact,{f,46},[{x,2},{integer,1}]}. {get_tuple_element,{x,0},0,{x,0}}. return.
  {label,46}. {move,{integer,1},{x,2}}. {jump,{f,45}}.

%% ---- Exceptions ----

%% What handles an exception is come to without one.
{function, bad_handles_no_exception, 1, 48}.
  {label,47}. {func_info,{atom,audit},{atom,bad_handles_no_exception},1}.
  {label,48}. {allocate,1,1}. {init_yregs,{list,[{y,0}]}}. {'try',{y,0},{f,49}}. {call_ext,1,{extfunc,erlang,node,1}}. {jump,{f,50}}.
  {label,49}. {try_case,{y,0}}. {move,{x,2},{x,0}}. {deallocate,1}. return.
  {label,50}. {try_end,{y,0}}. {deallocate,1}. return.

{function, bad_element_kept_from_the_try, 1, 52}.
  {label,51}. {func_info,{atom,audit},{atom,bad_element_kept_from_the_try},1}.
  {label,52}. {allocate,2,1}. {init_yregs,{list,[{y,0},{y,1}]}}. {move,{x,0},{y,1}}. {'try',{y,0},{f,53}}.
  {call_ext,1,{extfunc,erlang,tuple_size,1}}.
  {try_end,{y,0}}. {get_tuple_element,{y,1},0,{x,0}}. {deallocate,2}. return.
  {label,53}. {try_case,{y,0}}. {get_tuple_element,{y,1},0,{x,0}}. {deallocate,2}. return.

%% ---- Funs ----

{function, bad_fun_result_of_another_arity, 1, 55}.
  {label,54}. {func_info,{atom,audit},{atom,bad_fun_result_of_another_arity},1}.
  {label,55}. {test,is_function2,{f,54},[{x,0},{integer,1}]}. {move,{x,0},{x,1}}. {allocate,0,2}. {call_fun2,{atom,safe},1,{x,1}}.
  {get_tuple_element,{x,0},0,{x,0}}. {deallocate,0}. return.

%% ---- Floats, numbers ----

{function, bad_number_equal_to_a_float, 1, 57}.
  {label,56}. {func_info,{atom,audit},{atom,bad_number_equal_to_a_float},1}.
  {label,57}. {test,is_eq,{f,56},[{x,0},{float,1.0}]}. {fmove,{x,0},{fr,0}}.
  {test_heap,{alloc,[{words,0},{floats,1}]},1}. {fmove,{fr,0},{x,0}}. return.

{function, ok_number_that_is_a_float, 1, 59}.
  {label,58}. {func_info,{atom,audit},{atom,ok_number_that_is_a_float},1}.
  {label,59}. {test,is_eq_exact,{f,58},[{x,0},{float,1.0}]}. {fmove,{x,0},{fr,0}}.
  {test_heap,{alloc,[{words,0},{floats,1}]},1}. {fmove,{fr,0},{x,0}}. return.

%% ---- Matching ----

%% Nothing says there are as many bits: each command looks for itself.
{function, ok_bits_nobody_looked_for, 1, 61}.
  {label,60}. {func_info,{atom,audit},{atom,ok_bits_nobody_looked_for},1}.
  {label,61}. {test,bs_start_match3,{f,60},1,[{x,0}],{x,0}}.
  {bs_match,{f,60},{x,0},{commands,[{integer,1,{literal,[]},1000,1,{x,1}},{skip,64},{binary,2,{literal,[]},800,1,{x,2}}]}}.
  {move,{x,2},{x,0}}. return.

{function, bad_match_after_a_call, 1, 63}.
  {label,62}. {func_info,{atom,audit},{atom,bad_match_after_a_call},1}.
  {label,63}. {test,bs_start_match3,{f,62},1,[{x,0}],{x,0}}. {allocate,1,1}. {move,{x,0},{y,0}}.
  {call_ext,1,{extfunc,erlang,self,1}}. {bs_get_tail,{y,0},{x,0},1}. {deallocate,1}. return.

%% A record of three is made a pair.
{function, bad_elements_left_by_an_update, 1, 65}.
  {label,64}. {func_info,{atom,audit},{atom,bad_elements_left_by_an_update},1}.
  {label,65}. {test_heap,4,1}. {update_record,{atom,reuse},3,{x,0},{x,0},{list,[2,{atom,a}]}}. {get_tuple_element,{x,0},3,{x,0}}. return.

{function, ok_elements_left_by_an_update, 1, 67}.
  {label,66}. {func_info,{atom,audit},{atom,ok_elements_left_by_an_update},1}.
  {label,67}. {test_heap,4,1}. {update_record,{atom,reuse},3,{x,0},{x,0},{list,[2,{atom,a}]}}. {get_tuple_element,{x,0},2,{x,0}}. return.

%% ---- Loops through the function's own entry, once the test has made one ----

{function, private_ok_calls_itself, 1, 69}.
  {label,68}. {func_info,{atom,audit},{atom,private_ok_calls_itself},1}.
  {label,69}. {test,is_tuple,{f,70},[{x,0}]}. {test,test_arity,{f,70},[{x,0},2]}. return.
  {label,70}. {test_heap,3,1}. {put_tuple2,{x,0},{list,[{x,0},{x,0}]}}. {call_only,1,{f,69}}.

{function, bad_argument_of_one_that_calls_itself, 1, 72}.
  {label,71}. {func_info,{atom,audit},{atom,bad_argument_of_one_that_calls_itself},1}.
  {label,72}. {allocate,1,1}. {move,{x,0},{y,0}}. {call,1,{f,69}}. {get_tuple_element,{y,0},0,{x,0}}. {deallocate,1}. return.

%% ---- What was found out in one block is not taken into another ----

{function, private_ok_returns_it, 1, 74}.
  {label,73}. {func_info,{atom,audit},{atom,private_ok_returns_it},1}.
  {label,74}. return.

%% The triple's third element is an argument of a tail call; a pair has none.
{function, bad_pair_after_a_tail_call, 1, 76}.
  {label,75}. {func_info,{atom,audit},{atom,bad_pair_after_a_tail_call},1}.
  {label,76}. {test,is_tuple,{f,75},[{x,0}]}. {select_tuple_arity,{x,0},{f,75},{list,[2,{f,77},3,{f,78}]}}.
  {label,77}. {get_tuple_element,{x,0},0,{x,0}}. {get_tuple_element,{x,0},0,{x,0}}. return.
  {label,78}. {get_tuple_element,{x,0},2,{x,0}}. {call_only,1,{f,74}}.

{function, ok_pair_after_a_tail_call, 1, 80}.
  {label,79}. {func_info,{atom,audit},{atom,ok_pair_after_a_tail_call},1}.
  {label,80}. {test,is_tuple,{f,79},[{x,0}]}. {select_tuple_arity,{x,0},{f,79},{list,[2,{f,81},3,{f,82}]}}.
  {label,81}. {get_tuple_element,{x,0},1,{x,0}}. return.
  {label,82}. {get_tuple_element,{x,0},2,{x,0}}. {call_only,1,{f,74}}.

{function, private_ok_wants_an_a, 1, 84}.
  {label,83}. {func_info,{atom,audit},{atom,private_ok_wants_an_a},1}.
  {label,84}. {test,is_tuple,{f,83},[{x,0}]}. {test,test_arity,{f,83},[{x,0},2]}. {get_tuple_element,{x,0},0,{x,1}}.
  {test,is_eq_exact,{f,83},[{x,1},{atom,a}]}. return.

%% The block that calls reads an element once the call has returned. What handles the exception comes
%% from before that.
{function, bad_element_read_once_it_returned, 1, 86}.
  {label,85}. {func_info,{atom,audit},{atom,bad_element_read_once_it_returned},1}.
  {label,86}. {allocate,2,1}. {init_yregs,{list,[{y,0},{y,1}]}}. {move,{x,0},{y,1}}. {'try',{y,0},{f,87}}.
  {call,1,{f,84}}. {get_tuple_element,{y,1},0,{x,0}}. {try_end,{y,0}}. {deallocate,2}. return.
  {label,87}. {try_case,{y,0}}. {test,is_tuple,{f,88},[{y,1}]}. {test,test_arity,{f,88},[{y,1},2]}.
  {get_tuple_element,{y,1},0,{x,0}}. {test,is_eq_exact,{f,88},[{x,0},{atom,b}]}.
  {get_tuple_element,{y,1},1,{x,0}}. {get_tuple_element,{x,0},0,{x,0}}.
  {label,88}. {deallocate,2}. return.

{function, ok_element_read_once_it_returned, 1, 90}.
  {label,89}. {func_info,{atom,audit},{atom,ok_element_read_once_it_returned},1}.
  {label,90}. {allocate,2,1}. {init_yregs,{list,[{y,0},{y,1}]}}. {move,{x,0},{y,1}}. {'try',{y,0},{f,91}}.
  {call,1,{f,84}}. {get_tuple_element,{y,1},0,{x,0}}. {try_end,{y,0}}. {deallocate,2}. return.
  {label,91}. {try_case,{y,0}}. {test,is_tuple,{f,92},[{y,1}]}. {test,test_arity,{f,92},[{y,1},2]}.
  {get_tuple_element,{y,1},0,{x,0}}. {test,is_eq_exact,{f,92},[{x,0},{atom,b}]}.
  {get_tuple_element,{y,1},1,{x,0}}.
  {label,92}. {deallocate,2}. return.
