-module(cv_narrow_sel).
-export([a/1, b/1]).
a(1) -> one; a(2) -> two; a(77) -> x; a(_) -> other.
b(foo) -> 1; b(bar) -> 2; b(baz) -> 3; b(_) -> 4.
