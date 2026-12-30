-module(repro_ets_mixed_boxed).
-export([main/0]).

walk_ordered(_Tab, '$end_of_table', Acc) -> Acc;
walk_ordered(Tab, Key, Acc) ->
    walk_ordered(Tab, ets:next(Tab, Key), Acc + 1).

build_map(0, M) -> M;
build_map(I, M) -> build_map(I - 1, maps:put(I, I * 2, M)).

main() ->
    Tab = ets:new(mixed_os, [ordered_set]),
    F = fun(X) -> X + 1 end,
    BigBin = binary:copy(<<$a>>, 128),
    <<_:3, SubBits:11/bits, _/bits>> = <<"abcdef">>,
    Ref = make_ref(),
    M40 = build_map(40, #{}),
    Rows = [
        {1, F, BigBin},
        {2, SubBits, Ref},
        {3, M40, #{a => 1, b => 2}},
        {4, {nested, F, M40}, [BigBin, SubBits]}
    ],
    true = ets:insert(Tab, Rows),
    erlang:garbage_collect(),
    Count = walk_ordered(Tab, ets:first(Tab), 0),
    Sel = ets:select(Tab, [{{'$1', '$2', '$3'}, [{'>', '$1', 1}], ['$1']}]),
    [{1, GF, GB}] = ets:lookup(Tab, 1),
    [{3, GM, _}] = ets:lookup(Tab, 3),
    true = ets:delete(Tab),
    erlang:display({Count, Sel, GF(41), byte_size(GB), map_size(GM), maps:get(37, GM)}),
    ok.
