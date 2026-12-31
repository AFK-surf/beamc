-module(cv_rec).
-export([a/2, b/1, c/2, d/1, e/1]).
-record(r, {x = 1, y = [], z}).
a(X, Y) -> #r{x = X, y = Y}.
b(#r{x = X}) -> X; b(_) -> no.
c(R, X) -> R#r{x = X, z = 3}.
d(R) when is_record(R, r) -> R#r.y; d(_) -> 0.
e(T) -> setelement(2, T, element(1, T)).
