%% Entry of the on-load gate (scripts/test-beamc-on-load.py): runs only if every linked
%% on-load function returned ok.
-module(on_load_main).
-export([main/0]).
main() ->
    erlang:display(main_runs),
    erlang:halt(0).
