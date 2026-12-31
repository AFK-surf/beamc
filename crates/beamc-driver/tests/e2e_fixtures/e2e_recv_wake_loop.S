{module, e2e_recv_wake_loop}.  %% version = 0

{exports, [{module_info,0},{module_info,1},{wait,2}]}.

{attributes, []}.

{labels, 9}.


{function, wait, 2, 2}.
  {label,1}.
    {line,[{location,"e2e_recv_wake_loop.erl",3}]}.
    {func_info,{atom,e2e_recv_wake_loop},{atom,wait},2}.
  {label,2}.
    {allocate,2,2}.
    {move,{x,0},{y,0}}.
    {move,{x,1},{y,1}}.
  {label,3}.
    {wait_timeout,{f,8},{y,1}}.
    timeout.
    {move,{atom,ok},{x,0}}.
    {deallocate,2}.
    return.
  {label,8}.
    {move,{integer,1},{x,1}}.
    {move,{integer,1},{x,2}}.
    {move,{y,0},{x,0}}.
    {call_ext,3,{extfunc,atomics,add,3}}.
    {jump,{f,3}}.


{function, module_info, 0, 5}.
  {label,4}.
    {line,[]}.
    {func_info,{atom,e2e_recv_wake_loop},{atom,module_info},0}.
  {label,5}.
    {move,{atom,e2e_recv_wake_loop},{x,0}}.
    {call_ext_only,1,{extfunc,erlang,get_module_info,1}}.


{function, module_info, 1, 7}.
  {label,6}.
    {line,[]}.
    {func_info,{atom,e2e_recv_wake_loop},{atom,module_info},1}.
  {label,7}.
    {move,{x,0},{x,1}}.
    {move,{atom,e2e_recv_wake_loop},{x,0}}.
    {call_ext_only,2,{extfunc,erlang,get_module_info,2}}.
