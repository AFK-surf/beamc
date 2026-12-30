-module(e2e_cache_const).
-export([main/0]).

%% The executable cache test builds this module with N = 1 (v1/) and N = 2 (v2/).
main() ->
    erlang:display(1).
