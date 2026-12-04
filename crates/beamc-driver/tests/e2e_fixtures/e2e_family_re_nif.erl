-module(e2e_family_re_nif).
-export([main/0]).
-nifs([backend/0]).
%% The module atom is made by a NIF (enif_make_atom); `re` is nowhere in the program.
backend() -> erlang:nif_error(not_loaded).
main() ->
    erlang:display(erlang:load_nif(os:getenv("E2E_FAMILY_NIF_PATH"), 0)),
    M = backend(),
    erlang:display(M),
    erlang:display(try M:run(<<"xyz">>, <<"y">>) catch Class:Reason -> {Class, Reason} end).
