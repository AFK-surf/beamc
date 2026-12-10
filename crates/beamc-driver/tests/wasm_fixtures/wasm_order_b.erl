-module(wasm_order_b).
-on_load(init/0).

%% Shows when the runtime runs this module's on_load function.
init() ->
    erlang:display(on_load_b),
    ok.
