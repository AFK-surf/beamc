%% A module that is called `lists` and is not OTP's: what the compiler knows of a function of that
%% name is believed of the code that is there only if it is true of it. Assembled as `hostile.S` is.
{module, lists}.
{exports, []}.
{attributes, []}.
{labels, 3}.

%% `map(F, _) -> [F(1)]`: a list of what `F` returns, but not `[]` for `[]`.
{function, map, 2, 2}.
  {label,1}. {func_info,{atom,lists},{atom,map},2}.
  {label,2}. {move,{x,0},{x,1}}. {move,{integer,1},{x,0}}. {allocate,0,2}.
  {call_fun2,{atom,unsafe},1,{x,1}}. {test_heap,2,1}. {put_list,{x,0},nil,{x,0}}. {deallocate,0}. return.
