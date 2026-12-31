-module(e2e_family_re_list_to_atom).
-export([main/0]).
%% The `re` atom is not in the program: list_to_atom/1 makes it at run time.
main() ->
    put(backend, [$r, $e]),
    M = list_to_atom(erase(backend)),
    erlang:display(M:run(<<"xyz">>, <<"z">>)).
