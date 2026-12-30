%% A module that is called `maps` and is not OTP's. Assembled as `hostile.S` is.
{module, maps}.
{exports, []}.
{attributes, []}.
{labels, 14}.

%% `filter(_, M) when is_map(M) -> M; filter(_, _) -> #{a => b}`: for a map what is known of `maps:filter/2`
%% is true of it.
{function, filter, 2, 2}.
  {label,1}. {func_info,{atom,maps},{atom,filter},2}.
  {label,2}. {test,is_map,{f,3},[{x,1}]}. {move,{x,1},{x,0}}. return.
  {label,3}. {move,{literal,#{a => b}},{x,0}}. return.

{function, bad_value_where_no_map_was_given, 0, 5}.
  {label,4}. {func_info,{atom,maps},{atom,bad_value_where_no_map_was_given},0}.
  {label,5}. {allocate,0,0}. {move,nil,{x,0}}. {move,{atom,none},{x,1}}. {call,2,{f,2}}.
  {get_map_elements,{f,6},{x,0},{list,[{atom,a},{x,0}]}}. {get_tuple_element,{x,0},0,{x,0}}.
  {label,6}. {deallocate,0}. return.

%% `map(_, M) -> M`: nothing known of `maps:map/2` is true of it.
{function, map, 2, 8}.
  {label,7}. {func_info,{atom,maps},{atom,map},2}.
  {label,8}. {move,{x,1},{x,0}}. return.

%% Called as a built-in function, which it is not.
{function, bad_element_of_what_is_no_map, 2, 10}.
  {label,9}. {func_info,{atom,maps},{atom,bad_element_of_what_is_no_map},2}.
  {label,10}. {bif2,{f,0},{extfunc,maps,map,2},{x,0},{x,1},{x,0}}. {test,is_map,{f,11},[{x,0}]}. return.
  {label,11}. {get_tuple_element,{x,0},0,{x,0}}. return.

{function, bad_element_after_no_map, 1, 13}.
  {label,12}. {func_info,{atom,maps},{atom,bad_element_after_no_map},1}.
  {label,13}. {bif2,{f,0},{extfunc,maps,map,2},{atom,f},{atom,none},{x,1}}. {get_tuple_element,{x,0},0,{x,0}}. return.
