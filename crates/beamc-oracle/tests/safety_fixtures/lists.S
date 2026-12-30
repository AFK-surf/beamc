%% A module that is called `lists` and is not OTP's: what the compiler knows of a function of that
%% name is believed of the code that is there only if it is true of it. Assembled as `hostile.S` is.
{module, lists}.
{exports, []}.
{attributes, []}.
{labels, 8}.

%% `map(F, _) -> [F(1)]`: a list of what `F` returns, but not `[]` for `[]`.
{function, map, 2, 2}.
  {label,1}. {func_info,{atom,lists},{atom,map},2}.
  {label,2}. {move,{x,0},{x,1}}. {move,{integer,1},{x,0}}. {allocate,0,2}.
  {call_fun2,{atom,unsafe},1,{x,1}}. {test_heap,2,1}. {put_list,{x,0},nil,{x,0}}. {deallocate,0}. return.

%% `append([H | _], L) -> [H | L]; append(_, L) -> L`: what is known of `lists:append/2` is true of it for
%% lists, and for what is none it returns, too.
{function, append, 2, 4}.
  {label,3}. {func_info,{atom,lists},{atom,append},2}.
  {label,4}. {test,is_nonempty_list,{f,5},[{x,0}]}. {get_hd,{x,0},{x,0}}. {test_heap,2,2}.
  {put_list,{x,0},{x,1},{x,0}}. return.
  {label,5}. {move,{x,1},{x,0}}. return.

{function, bad_element_after_no_list, 1, 7}.
  {label,6}. {func_info,{atom,lists},{atom,bad_element_after_no_list},1}.
  {label,7}. {allocate,1,1}. {move,{x,0},{y,0}}. {move,{literal,[a|b]},{x,0}}. {move,nil,{x,1}}. {call,2,{f,4}}.
  {get_tuple_element,{y,0},0,{x,0}}. {deallocate,1}. return.
