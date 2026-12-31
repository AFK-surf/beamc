-module(cross_smoke).
-export([main/1]).

main([ExpectedOs]) ->
    {unix, Os} = os:type(),
    ExpectedOs = atom_to_list(Os),
    e2e_arith:main(),
    ok = proc_ring:ping_pong(2000),
    ok = proc_ring:ring(24, 200),
    self() ! skipped,
    self() ! selected,
    receive selected -> ok after 5000 -> error(select_timeout) end,
    receive skipped -> ok after 5000 -> error(mailbox_timeout) end,
    List = churn(30, []),
    true = erlang:garbage_collect(),
    8390656 = lists:sum(List),
    erlang:display({process_ring, selective_receive, garbage_collection, ok}),
    ok.

churn(0, List) ->
    List;
churn(N, _) ->
    churn(N - 1, integers(4096, [])).

integers(0, Acc) ->
    Acc;
integers(N, Acc) ->
    integers(N - 1, [N | Acc]).
