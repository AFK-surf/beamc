-module(cv_sel).
-export([a/1, b/1, c/1, d/1, e/1, f/2, g/1]).
a(1) -> one; a(2) -> two; a(77) -> x; a(_) -> other.
b(foo) -> 1; b(bar) -> 2; b(baz) -> 3; b(_) -> 4.
c({A}) -> A; c({A, _}) -> A; c({_, _, C}) -> C; c({_, _, _, D}) -> D; c(_) -> none.
d({ok, X}) -> X; d({error, X}) -> X; d(_) -> [].
e([H | _]) -> H; e([]) -> nil; e(X) when is_function(X, 2) -> f2; e(X) when is_function(X) -> f; e(_) -> x.
f(X, Y) when X < Y -> lt; f(X, Y) when X =:= Y -> eq; f(X, Y) when X == Y -> eqq; f(X, Y) when X >= Y -> ge.
g(X) when is_atom(X); is_map(X) -> 1; g(X) when is_binary(X) -> 2; g(X) when is_bitstring(X) -> 3; g(X) when is_boolean(X) -> 4;
g(X) when is_float(X) -> 5; g(X) when is_integer(X) -> 6; g(X) when is_list(X) -> 7; g(X) when is_number(X) -> 8; g(X) when is_pid(X) -> 9;
g(X) when is_port(X) -> 10; g(X) when is_reference(X) -> 11; g(X) when is_tuple(X) -> 12; g(_) -> 13.
