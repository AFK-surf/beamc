%% `select_val` that the strict linear check accepts: arms with moves on their edge, arms that share a
%% block, arms that share an exit, a second switch in an arm.
-module(cv_switch).
-export([a/3, b/2]).
a(foo, X, Y) -> b(Y, X);
a(bar, X, _) -> X;
a(baz, _, Y) -> Y;
a(_, X, Y) -> c(Y, X).
b(one, X) -> X;
b(two, X) -> c(X, X);
b(three, X) -> c(X, X);
b(Y, _) -> Y.
c(X, _) -> X.
