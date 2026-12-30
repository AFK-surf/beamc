-module(cv_sel_e).
-export([e/1]).
e([H | _]) -> H; e([]) -> nil; e(X) when is_function(X, 2) -> f2; e(X) when is_function(X) -> f; e(_) -> x.
