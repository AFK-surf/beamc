%% cutrt.sh's program for a builtin that raises after the process was switched out in it: length/1 of an improper list. A process
%% is switched out after 4,000 reductions. The five calls of length/1 on the 8,192 elements use most of them, so that the last call
%% begins with fewer than it needs (513). A list that needs 4,000 alone is too long for the probe. Only --cut-switch takes it.
-module(cutlate).
-export([main/0]).
-compile(no_type_opt).
main() -> L = one(a), long(L).
one(A) -> [A].
long(L) -> M = x128(L), long2(M).
long2(L) -> M = x64(L), use5(M).
use5(L) -> N = length(L), use4(L, N).
use4(L, _) -> N = length(L), use3(L, N).
use3(L, _) -> N = length(L), use2(L, N).
use2(L, _) -> N = length(L), use1(L, N).
use1(L, _) -> N = length(L), improper(L, N).
improper(L, _) -> M = L ++ b, late(M, L).
late(M, L) -> N = length(M), stop(N, L).
stop(_, [_ | _]) -> erlang:halt(0, []).
x128(L) -> M = x8(L), x16(M).
x64(L) -> M = x4(L), x16(M).
x16(L) -> M = x4(L), x4(M).
x8(L) -> M = L ++ L, x4(M).
x4(L) -> M = L ++ L, app(M, M).
app(A, B) -> A ++ B.
