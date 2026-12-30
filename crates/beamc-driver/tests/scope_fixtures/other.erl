-module(other).
-export([f/1]).

-record #secret{key = 42}.

f(X) -> {other, X}.
