-module(e2e_family_re_static).
-export([main/0]).
main() -> erlang:display(re:run(<<"abcabc">>, <<"b+">>, [global])).
