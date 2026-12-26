%% `cv_refused.erl` with an admitted builtin called instead: the cut check accepts it.
-module(cv_admitted).
-export([f/2]).

f(X, Y) -> ets:member(X, Y).
