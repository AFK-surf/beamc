-module(cv_scan_om).
-export([s/2]).
s(<<B, R/bits>>, N) when B =:= 100; B =:= 101; B =:= 102; B =:= 104; B =:= 105; B =:= 106; B =:= 108; B =:= 109; B =:= 110; B =:= 111 -> s(R, N + 1);
s(X, N) -> {X, N}.
