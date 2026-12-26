%% cutrt.sh's program for the two builtins the direct thunk answers by itself (`beamrt_call_bif_direct`, asm_ctx.rs) that certified
%% code calls, under --cut-switch: erlang:self/0, erlang:hd/1 of a list on the heap, and hd/1 of an atom, which goes the common
%% way and raises badarg, so the program ends by it. Assembly, for erlc writes both as `bif` instructions, which the certified
%% build does not admit; otherwise what erlc makes of
%%   main() -> frame(a).
%%   frame(A) -> me(), head(info()), head(A).
%%   me() -> erlang:self().  info() -> erlang:get_module_info(cuthd, exports).  head(L) -> erlang:hd(L).
{module, cuthd}.

{exports, [{main,0},{module_info,0},{module_info,1}]}.

{attributes, []}.

{labels, 17}.


{function, main, 0, 2}.
  {label,1}.
    {func_info,{atom,cuthd},{atom,main},0}.
  {label,2}.
    {move,{atom,a},{x,0}}.
    {call_only,1,{f,4}}. % frame/1


{function, frame, 1, 4}.
  {label,3}.
    {func_info,{atom,cuthd},{atom,frame},1}.
  {label,4}.
    {allocate,1,1}.
    {move,{x,0},{y,0}}.
    {call,0,{f,6}}. % me/0
    {call,0,{f,8}}. % info/0
    {call,1,{f,10}}. % head/1
    {move,{y,0},{x,0}}.
    {call_last,1,{f,10},1}. % head/1


{function, me, 0, 6}.
  {label,5}.
    {func_info,{atom,cuthd},{atom,me},0}.
  {label,6}.
    {call_ext_only,0,{extfunc,erlang,self,0}}.


{function, info, 0, 8}.
  {label,7}.
    {func_info,{atom,cuthd},{atom,info},0}.
  {label,8}.
    {move,{atom,exports},{x,1}}.
    {move,{atom,cuthd},{x,0}}.
    {call_ext_only,2,{extfunc,erlang,get_module_info,2}}.


{function, head, 1, 10}.
  {label,9}.
    {func_info,{atom,cuthd},{atom,head},1}.
  {label,10}.
    {call_ext_only,1,{extfunc,erlang,hd,1}}.


{function, module_info, 0, 14}.
  {label,13}.
    {func_info,{atom,cuthd},{atom,module_info},0}.
  {label,14}.
    {move,{atom,cuthd},{x,0}}.
    {call_ext_only,1,{extfunc,erlang,get_module_info,1}}.


{function, module_info, 1, 16}.
  {label,15}.
    {func_info,{atom,cuthd},{atom,module_info},1}.
  {label,16}.
    {move,{x,0},{x,1}}.
    {move,{atom,cuthd},{x,0}}.
    {call_ext_only,2,{extfunc,erlang,get_module_info,2}}.
