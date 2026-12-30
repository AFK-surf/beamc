%% Functions whose arguments the solver learns little by little, first one kind and then more. What
%% `erlc` left out a test for has to be proved of them all the same, whatever came first. All are
%% safe.
%%   cd crates/beamc-oracle/tests/safety_fixtures && erlc +deterministic +no_docs grows.erl && mv grows.beam grows.code
-module(grows).
-export([all/2]).

all(X, B) ->
    {pairs([{1, 2}]), pairs(X),
     tagged({set, 1}, X), tagged(X, X),
     count({state, [zero], 0}, X),
     ops([{{lookup, self()}, 2}], X), ops([{insert, 1}, {delete, 1}, {delete_all, 3}], X),
     second(B), third(B)}.

%% A list of pairs when it is first looked at, anything afterwards.
pairs([{K, V} | T]) ->
    case erlang:phash2(K) of
        V -> {ok, T};
        _ -> pairs(T)
    end;
pairs([]) -> none.

tagged({set, V}, _) -> V;
tagged(_, X) -> X.

%% The number goes on growing; the list is never empty.
count({state, L, N}, [_ | T]) -> count({state, [N | L], N + 1}, T);
count({state, L, _}, []) -> hd(L).

%% After the atoms only the tuple is left.
ops([{Op, K} | T], X) when Op =:= insert -> ops(T, [K | X]);
ops([{Op, _} | T], X) when Op =:= delete -> ops(T, X);
ops([{Op, _} | T], _) when Op =:= delete_all -> ops(T, []);
ops([{Op, K} | T], X) -> {lookup, P} = Op, P ! {K, X}, ops(T, X);
ops([], X) -> X.

second(<<_, T/bits>>) -> skip(T, second).

third(B) -> [skip(B, third)].

%% Called with what is left of a binary and with a whole one, it goes back to where it was.
skip(<<C, T/bits>>, X) when C =< 32 -> skip(T, X);
skip(<<T/bits>>, X) -> {T, X}.
