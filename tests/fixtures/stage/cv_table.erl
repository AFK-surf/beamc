-module(cv_table).
-export([f/2]).
f(1, X) -> {a, X}; f(2, X) -> [X]; f(3, _) -> 7; f(4, X) -> X; f(5, _) -> b; f(6, X) -> {X}; f(7, X) -> [X, X];
f(8, _) -> c; f(9, X) -> {X, X}; f(10, _) -> []; f(11, _) -> d; f(12, X) -> {b, X}; f(_, _) -> none.
