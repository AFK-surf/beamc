-module(cv_num).
-export([a/2, b/1, c/2, d/2, e/2, f/1, g/2, h/1, i/2]).
a(X, Y) -> X + Y * 3 - 7.
b(X) -> -X.
c(X, Y) -> {X div Y, X rem Y, X band 255, X bor Y, X bxor Y, X bsl 3, X bsr Y, bnot X}.
d(X, Y) when is_float(X), is_float(Y) -> X * Y + X / Y - 1.5.
e(X, Y) when is_float(X) -> X + Y.
f(X) -> X div -1.
g(X, Y) -> {X < Y, X =:= Y, X == Y, X /= Y, X >= Y, X =/= Y, not (X > Y)}.
h(X) -> abs(X) + trunc(X) + round(X) + float(X).
i(X, Y) -> max(X, min(Y, 3)).
