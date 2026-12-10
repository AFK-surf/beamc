-module(wasm_order_main).
-export([main/0]).

%% Runs after the on_load functions of wasm_order_a and wasm_order_b, which run
%% in the order of the modules on the command line.
main() ->
    erlang:display(main).
