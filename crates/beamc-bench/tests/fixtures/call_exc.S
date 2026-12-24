%% Regenerate: erlc +deterministic +from_asm call_exc.S (OTP 29).
%% Written by hand: `erlc` drops a `try` around a BIF, leaving a jump to the handler, only for a BIF it
%% knows to be pure, and no admitted builtin is one.
{module, call_exc}.
{exports, [{b,1},{module_info,0},{module_info,1},{s,1}]}.
{attributes, []}.
{labels, 12}.

%% b(X) -> try erlang:monotonic_time(X) catch _:_ -> err end.
{function, b, 1, 2}.
  {label,1}.
    {func_info,{atom,call_exc},{atom,b},1}.
  {label,2}.
    {gc_bif,monotonic_time,{f,3},1,[{x,0}],{x,0}}.
    return.
  {label,3}.
    {move,{atom,err},{x,0}}.
    return.

%% s({_, _}) -> two;
%% s({_, _, _}) -> three.
{function, s, 1, 5}.
  {label,4}.
    {func_info,{atom,call_exc},{atom,s},1}.
  {label,5}.
    {test,is_tuple,{f,4},[{x,0}]}.
    {select_tuple_arity,{tr,{x,0},{t_tuple,0,false,#{}}},
                        {f,4},
                        {list,[2,{f,7},3,{f,6}]}}.
  {label,6}.
    {move,{atom,three},{x,0}}.
    return.
  {label,7}.
    {move,{atom,two},{x,0}}.
    return.

{function, module_info, 0, 9}.
  {label,8}.
    {func_info,{atom,call_exc},{atom,module_info},0}.
  {label,9}.
    {move,{atom,call_exc},{x,0}}.
    {call_ext_only,1,{extfunc,erlang,get_module_info,1}}.

{function, module_info, 1, 11}.
  {label,10}.
    {func_info,{atom,call_exc},{atom,module_info},1}.
  {label,11}.
    {move,{x,0},{x,1}}.
    {move,{atom,call_exc},{x,0}}.
    {call_ext_only,2,{extfunc,erlang,get_module_info,2}}.
