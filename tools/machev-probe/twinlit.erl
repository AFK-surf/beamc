%% twin.sh's program for the certified literal rows (lead's ruling (b) 12-19 23:52) and the
%% self-check of obj-lit-areas: small enough that its literal stream stays unpacked in the object
%% (obj_literals.rs: below MIN_SAVING), so the areas decoded from the linked object can be compared
%% with the driver's own dump. Two literals: a binary (no pointer: .rodata) and a term holding
%% pointers (.bss.beamc_literals), both arguments of one admitted builtin (halt/2), so LINK-DATA-NONDEGENERATE has a symbol in each area; no map
%% (map literals stay refused by kind on the certified build, lit_admitted 81).
-module(twinlit).
-export([main/0]).
main() ->
    %% one tail call (the certified build's linear check takes no non-tail call): halt/2 with a
    %% binary slogan (pure: .rodata) and an option list (pointers: .bss.beamc_literals)
    erlang:halt(<<"twinlit literal binary">>, [{flush, true}]).
