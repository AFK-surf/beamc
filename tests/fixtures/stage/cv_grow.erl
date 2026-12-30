-module(cv_grow).
-export([f/1]).
f(X) -> [g(X) | X].
g(X) -> self() ! X.
