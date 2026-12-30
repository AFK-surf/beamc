-module(e2e_family_re_attr).
-export([main/0]).
%% `re` is named only in a module attribute (Attr chunk), never in code or literals.
-regex_backend(re).
main() ->
    M = find(?MODULE:module_info(attributes)),
    erlang:display(M),
    erlang:display(try M:run(<<"xyz">>, <<"y">>) catch Class:Reason -> {Class, Reason} end).
find([{regex_backend, [M]} | _]) -> M;
find([_ | T]) -> find(T).
