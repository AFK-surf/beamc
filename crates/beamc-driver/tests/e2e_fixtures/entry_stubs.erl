-module(entry_stubs).
-export([main/0, answer/1]).
-on_load(boot/0).

boot() ->
    erlang:display(loaded),
    ok.

main() ->
    External = fun ?MODULE:answer/1,
    42 = External(8),
    42 = erlang:apply(?MODULE, answer, [8]),
    Closure = capture(37),
    42 = Closure(5),
    Roundtrip = binary_to_term(term_to_binary(Closure)),
    42 = Roundtrip(5),
    {name, Name} = erlang:fun_info(Closure, name),
    {name, Name} = erlang:fun_info(Roundtrip, name),
    erlang:display(ok).

answer(N) -> indirect_sum(N, 6).

indirect_sum(0, Acc) -> Acc;
indirect_sum(N, Acc) -> indirect_sum(N - 1, Acc + N).

capture(Offset) -> fun(N) -> Offset + N end.
