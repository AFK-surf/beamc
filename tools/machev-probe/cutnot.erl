%% cutrt.sh: a function for each runtime entry that no certified image of one of the builds, or of both, calls yet. b2-census says of each what refuses it;
%% the module itself is refused and never runs.
-module(cutnot).
-compile(nowarn_deprecated_catch).
-export([make_fun/1, apply_fun/1, cmp/2, add/2, sub/2, mul/2, 'div'/2, 'rem'/2, send/2, recv/0, bs/1, map_put/1, map_get/1, map_value/2, apply_mfa/2, cons/2, caught/1]).
make_fun(X) -> fun() -> X end.
apply_fun(F) -> F().
cmp(A, B) -> case A =:= B of true -> a; false -> b end.
add(A, B) -> A + B.
sub(A, B) -> A - B.
mul(A, B) -> A * B.
'div'(A, B) -> A div B.
'rem'(A, B) -> A rem B.
send(P, M) -> P ! M.
recv() -> receive {a, X} -> X after 10 -> b end.
bs(<<A, R/binary>>) -> {A, R}.
map_put(M) -> M#{a => b}.
map_get(#{a := X}) -> X.
map_value(K, M) -> maps:get(K, M).
apply_mfa(M, F) -> M:F().
cons(A, B) -> [A | B].
caught(F) -> catch F().
