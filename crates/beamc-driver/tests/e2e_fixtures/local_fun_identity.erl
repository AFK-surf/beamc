-module(local_fun_identity).
-export([main/0, first/1, second/1]).

first(X) -> fun(Y) -> X + Y end.
second(X) -> fun(Y) -> X * Y end.

main() ->
    First = first(7),
    Second = second(6),
    12 = local_fun_neighbor:touch(First(5)),
    30 = local_fun_neighbor:touch(Second(5)),
    erlang:display(identity(First)),
    erlang:display(identity(Second)).

identity(Fun) ->
    {module, Module} = erlang:fun_info(Fun, module),
    {name, Name} = erlang:fun_info(Fun, name),
    {index, Index} = erlang:fun_info(Fun, index),
    {new_index, NewIndex} = erlang:fun_info(Fun, new_index),
    {uniq, Uniq} = erlang:fun_info(Fun, uniq),
    {new_uniq, MD5} = erlang:fun_info(Fun, new_uniq),
    Fields = erlang:fun_info(Fun),
    true = has({module, Module}, Fields),
    true = has({name, Name}, Fields),
    true = has({index, Index}, Fields),
    true = has({new_index, NewIndex}, Fields),
    true = has({uniq, Uniq}, Fields),
    true = has({new_uniq, MD5}, Fields),
    MD5 = ?MODULE:module_info(md5),
    {Module, Name, Index, NewIndex, Uniq, binary_to_list(MD5)}.

has(Needle, [Needle | _]) -> true;
has(Needle, [_ | Rest]) -> has(Needle, Rest);
has(_, []) -> false.
