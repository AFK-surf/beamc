-module(module_reflection).
-export([main/0]).
-boot_step({start, [rabbit, #{enabled => true}]}).
-boot_step({finish, [after_start]}).
-feature_tag([cold_start, <<42>>]).

main() ->
    Info = ?MODULE:module_info(),
    [{module, ?MODULE}, {exports, Exports}, {attributes, Attr},
     {compile, Compile}, {md5, MD5}] = Info,
    Attr = ?MODULE:module_info(attributes),
    Compile = ?MODULE:module_info(compile),
    MD5 = ?MODULE:module_info(md5),
    true = has({main, 0}, Exports),
    true = has({module_info, 1}, Exports),
    true = has({boot_step, [{start, [rabbit, #{enabled => true}]}]}, Attr),
    true = has({boot_step, [{finish, [after_start]}]}, Attr),
    true = has({feature_tag, [cold_start, <<42>>]}, Attr),
    {version, _} = find(version, Compile),
    {new_uniq, MD5} = erlang:fun_info(fun() -> ?MODULE end, new_uniq),
    ok = badarg(fun() -> erlang:get_module_info(?MODULE, unrecognized) end),
    ok = badarg(fun() -> erlang:get_module_info(unlinked_reflection_fixture, attributes) end),
    erlang:display({module_reflection, binary_to_list(MD5)}).

has(Needle, [Needle | _]) -> true;
has(Needle, [_ | Rest]) -> has(Needle, Rest);
has(_, []) -> false.

find(Key, [{Key, _} = Entry | _]) -> Entry;
find(Key, [_ | Rest]) -> find(Key, Rest).

badarg(Fun) ->
    try Fun() of
        _ -> unexpected_success
    catch error:badarg ->
        ok
    end.
