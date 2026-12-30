-module(cv_fun).
-export([a/1, b/2, c/1, d/0, e/1]).
a(X) -> fun(Y) -> Y end.
b(X, Z) -> fun(Y) -> {X, Y, Z} end.
c(F) -> F(ok).
d() -> fun lists:map/2.
e(X) -> F = fun() -> X end, F().
