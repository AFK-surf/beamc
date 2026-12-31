%% twin.sh's program for C35's direct half: its one tail call goes through the direct builtin thunk
%% (erlang:monotonic_time/1 is admitted and has a direct key), where twinlit's halt/2 has no key and is packed.
%% lits/0 is never run: twin.sh measures only an image with a literal in each area.
-module(twinbif).
-export([main/0, lits/0]).
main() ->
    erlang:monotonic_time(millisecond).
lits() ->
    erlang:halt(<<"twinbif literal binary">>, [{flush, true}]).
