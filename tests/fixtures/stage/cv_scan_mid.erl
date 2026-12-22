-module(cv_scan_mid).
-export([mid/2]).
mid(<<B, R/bits>>, N) when B =:= 120; B =:= 121; B =:= 122; B =:= 123; B =:= 124; B =:= 125; B =:= 126; B =:= 127; B =:= 128; B =:= 129; B =:= 130; B =:= 131; B =:= 132; B =:= 133; B =:= 134; B =:= 135 -> mid(R, N + 1);
mid(X, N) -> {X, N}.
