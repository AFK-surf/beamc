-module(cv_bin).
-export([a/1, b/1, c/2, d/1, e/1, f/1, g/1, h/2]).
a(<<X:8, R/binary>>) -> {X, R}; a(_) -> no.
b(<<X:16/little, Y:3, _:5, Z:32/float, _/bits>>) -> {X, Y, Z}; b(<<"abc", R/binary>>) -> R; b(<<>>) -> e.
c(X, Y) -> <<X:8, Y/binary, 3:4, X:12/little>>.
d(B) -> << <<(X + 1)>> || <<X>> <= B >>.
e(<<C/utf8, R/binary>>) -> {C, R}; e(_) -> n.
f(L) -> << <<X:16>> || X <- L >>.
g(B) -> byte_size(B) + bit_size(B).
h(N, B) -> <<_:N/binary, X, _/binary>> = B, X.
