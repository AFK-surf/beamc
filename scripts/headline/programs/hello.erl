%% Hello world through a builtin: erlang:display/1 (not an F0 builtin yet).
-module(hello).
-export([main/0]).
main() -> erlang:display(hello).
