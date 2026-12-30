-module(e2e_family_re_binary_to_term).
-export([main/0]).
%% The `re` atom is not in the program: binary_to_term/1 decodes it at run time.
main() ->
    M = binary_to_term(<<131, 119, 2, $r, $e>>),
    erlang:display(apply(M, run, [<<"xyz">>, <<"x">>])).
