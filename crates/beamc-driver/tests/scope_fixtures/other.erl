-module(other).
-export([f/1]).

-export_record([open]).
-record #secret{key = 42}.
-record #open{key = 42}.

f(X) -> {other, X}.
