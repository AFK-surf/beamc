-module(cv_send).
-export([a/2, b/2, c/1, d/1, e/0, f/1]).
a(P, M) -> P ! M.
b(P, M) -> try P ! M catch _:_ -> no end.
c(X) -> try list_to_atom(X) catch error:E -> E end.
d(F) -> catch F().
e() -> receive X -> X after 10 -> t end.
f(R) -> receive {R, X} -> X end.
