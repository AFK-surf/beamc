-module(e2e_family_re_list_to_atom).
-export([main/0]).
%% The `re` atom is not in the program: list_to_atom/1 makes it at run time.
main() ->
    M = list_to_atom([$r, $e]),
    erlang:display(M:run(<<"xyz">>, <<"z">>)).
