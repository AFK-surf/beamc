-module(wasm_order_x).
-export([main/0]).

%% Without --entry, the program starts in the first module on the command line.
main() ->
    erlang:display(main_x).
