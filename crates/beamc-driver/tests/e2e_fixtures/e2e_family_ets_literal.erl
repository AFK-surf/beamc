-module(e2e_family_ets_literal).
-export([main/0]).

main() ->
    put(family, {ets, new, insert, lookup}),
    {Module, New, Insert, Lookup} = erase(family),
    Table = apply(Module, New, [literal_family_table, [set]]),
    true = apply(Module, Insert, [Table, {key, value}]),
    [{key, value}] = apply(Module, Lookup, [Table, key]),
    erlang:display(literal_ok).
