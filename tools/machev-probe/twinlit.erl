%% twin.sh's self-check of obj-lit-areas: a production build of this module is small enough that
%% its literal stream stays unpacked in the object (obj_literals.rs: below MIN_SAVING), so the
%% areas decoded from the linked object can be compared with the driver's own dump.
-module(twinlit).
-export([main/0]).
main() -> erlang:display({ok, [1, 2, 3], <<"literal binary">>, #{a => [x, y]}}).
