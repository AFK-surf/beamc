-module(init_arguments_probe).
-export([main/0]).

main() ->
    Flags = init:get_arguments(),
    {ok, [[Root]]} = init:get_argument(root),
    {root, [Root]} = lists:keyfind(root, 1, Flags),
    {mode, ["embedded"]} = lists:keyfind(mode, 1, Flags),
    {ok, [["embedded"]]} = init:get_argument(mode),
    {ok, [[]]} = init:get_argument(noshell),
    error = init:get_argument(unknown_flag),
    {ok, [[_]]} = init:get_argument(progname),
    [] = init:get_plain_arguments(),
    false = erlang:is_builtin(init, get_arguments, 0),
    {?MODULE, _} = lists:keyfind(?MODULE, 1, init:fetch_loaded()),
    [] = init:fetch_loaded(),
    erlang:display(ok).
