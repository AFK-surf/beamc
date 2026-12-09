%% Synthetic preloaded module to exercise real static NIF overrides of BIFs.
-module(erlang).
-export([get/1, put/2]).
-nifs([get/1, put/2]).
-on_load(init/0).
init() -> erlang:load_nif("erlang", 0).
get(_) -> erlang:nif_error(not_loaded).
put(_, _) -> erlang:nif_error(not_loaded).
