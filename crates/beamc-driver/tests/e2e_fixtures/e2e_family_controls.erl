-module(e2e_family_controls).
-export([main/0]).

main() ->
    [] = erlang:nodes(),
    undefined = erlang:system_monitor(),
    3 = erts_debug:flat_size({alpha,beta}),
    erlang:display(control_ok).
