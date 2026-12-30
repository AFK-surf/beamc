-module(e2e_family_re_apply).
-export([main/0]).
%% `re` only as a term: a dynamic apply through the module atom.
main() -> M = id(re), erlang:display(apply(M, run, [<<"xyz">>, <<"y">>])).
id(X) -> X.
