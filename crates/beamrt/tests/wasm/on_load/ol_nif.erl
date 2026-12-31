%% A NIF library that does not exist, as zstd's on Wasm or without its static NIF.
-module(ol_nif).
-export([f/0]).
-on_load(init/0).
init() -> erlang:load_nif("./no_such_nif_library", 0).
f() -> erlang:nif_error(not_loaded).
