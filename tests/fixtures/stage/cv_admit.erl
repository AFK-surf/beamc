%% Tail calls of the builtins #2294 and #2311 let certified code call: `maps:remove/2`, `ets:insert/2`, `ets:member/2`,
%% `persistent_term:put/2`, `ets:lookup/2` and `ets:lookup_element/3`.
-module(cv_admit).
-export([del/2, ins/2, mem/2, put/2, look/2, elem/3]).

del(K, M) -> maps:remove(K, M).

ins(T, R) -> ets:insert(T, R).

mem(T, K) -> ets:member(T, K).

put(K, V) -> persistent_term:put(K, V).

look(T, K) -> ets:lookup(T, K).

elem(T, K, N) -> ets:lookup_element(T, K, N).
