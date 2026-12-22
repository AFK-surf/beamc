%% The module `oracle_world` asks `erlang:get_module_info/1,2` about.
-module(oracle_world_info).
-vsn("1.2").
-author({a, [1, <<"b">>, 2.5, #{k => v}]}).
-author(second).
-export([f/0, g/1, h/2]).

f() -> g(1).
g(X) -> h(X, private(X)).
h(X, Y) -> {X, Y}.
private(X) -> [X].
