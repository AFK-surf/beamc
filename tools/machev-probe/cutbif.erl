%% cutrt.sh's program: a tail call by the direct builtin thunk, whose return ends the program (twinbif.erl without its literals).
-module(cutbif).
-export([main/0]).
main() -> erlang:monotonic_time(millisecond).
