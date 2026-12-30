%% A static NIF that executes a Wasm trap: the "a trap fails the instance" scenario of
%% js_host_suite fails its instance deterministically, whatever the allocator does.
-module(js_host_trap).

-export([trap/0]).
-nifs([trap/0]).
-on_load(init/0).

init() ->
    erlang:load_nif("js_host_trap", 0).

trap() ->
    erlang:nif_error(not_loaded).
