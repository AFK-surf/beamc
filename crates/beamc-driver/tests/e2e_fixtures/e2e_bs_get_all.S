{module, e2e_bs_get_all}.
{exports, [{main,0},{rest,1},{rest16,1},{skip_all,1}]}.
{attributes, []}.
{labels, 20}.

{function, rest, 1, 2}.
  {label,1}.
    {func_info,{atom,e2e_bs_get_all},{atom,rest},1}.
  {label,2}.
    {test,bs_start_match3,{f,3},1,[{x,0}],{x,1}}.
    {test,bs_skip_bits2,{f,3},[{x,1},{integer,8},1,{field_flags,[]}]}.
    {test,bs_get_binary2,{f,3},2,[{x,1},{atom,all},8,{field_flags,[]}],{x,2}}.
    {test,bs_test_tail2,{f,3},[{x,1},0]}.
    {test_heap,3,3}.
    {put_tuple2,{x,0},{list,[{atom,ok},{x,2}]}}.
    return.
  {label,3}.
    {move,{atom,nomatch},{x,0}}.
    return.

{function, rest16, 1, 5}.
  {label,4}.
    {func_info,{atom,e2e_bs_get_all},{atom,rest16},1}.
  {label,5}.
    {test,bs_start_match3,{f,6},1,[{x,0}],{x,1}}.
    {test,bs_skip_bits2,{f,6},[{x,1},{integer,8},1,{field_flags,[]}]}.
    {test,bs_get_binary2,{f,6},2,[{x,1},{atom,all},16,{field_flags,[]}],{x,2}}.
    {test_heap,3,3}.
    {put_tuple2,{x,0},{list,[{atom,ok},{x,2}]}}.
    return.
  {label,6}.
    {move,{atom,nomatch},{x,0}}.
    return.

{function, skip_all, 1, 8}.
  {label,7}.
    {func_info,{atom,e2e_bs_get_all},{atom,skip_all},1}.
  {label,8}.
    {test,bs_start_match3,{f,9},1,[{x,0}],{x,1}}.
    {test,bs_skip_bits2,{f,9},[{x,1},{integer,8},1,{field_flags,[]}]}.
    {test,bs_skip_bits2,{f,9},[{x,1},{atom,all},8,{field_flags,[]}]}.
    {test,bs_test_tail2,{f,9},[{x,1},0]}.
    {move,{atom,ok},{x,0}}.
    return.
  {label,9}.
    {move,{atom,nomatch},{x,0}}.
    return.

{function, main, 0, 11}.
  {label,10}.
    {func_info,{atom,e2e_bs_get_all},{atom,main},0}.
  {label,11}.
    {allocate,0,0}.
    {move,{literal,<<1,2,3>>},{x,0}}.
    {call,1,{f,2}}.
    {call_ext,1,{extfunc,erlang,display,1}}.
    {move,{literal,<<1,2,3>>},{x,0}}.
    {call,1,{f,5}}.
    {call_ext,1,{extfunc,erlang,display,1}}.
    {move,{literal,<<1,2>>},{x,0}}.
    {call,1,{f,5}}.
    {call_ext,1,{extfunc,erlang,display,1}}.
    {move,{literal,<<1,2,3>>},{x,0}}.
    {call,1,{f,8}}.
    {call_ext,1,{extfunc,erlang,display,1}}.
    {move,{atom,done},{x,0}}.
    {deallocate,0}.
    return.
