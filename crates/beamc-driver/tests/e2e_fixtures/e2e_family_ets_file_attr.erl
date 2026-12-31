-module(e2e_family_ets_file_attr).
-export([main/0]).
%% These module atoms occur only in the Attr chunk.
-families({ets, prim_file}).

main() ->
    {Ets, File} = find(?MODULE:module_info(attributes)),
    Tab = Ets:new(attr_family_test, [set]),
    true = Ets:insert(Tab, {key, 42}),
    [{key, 42}] = Ets:lookup(Tab, key),
    true = Ets:delete(Tab),
    [233] = File:internal_normalize_utf8(<<101, 204, 129>>),
    erlang:display(attr_ok).

find([{families, [Modules]} | _]) -> Modules;
find([_ | Rest]) -> find(Rest).
