-module(ol_second).
-on_load(init/0).
init() ->
    erlang:display({on_load_ran, ?MODULE}),
    ok.
