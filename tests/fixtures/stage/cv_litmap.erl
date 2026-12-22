-module(cv_litmap).
-export([a/0, b/0]).
a() -> #{a => 1, b => 2, zz => [3]}.
b() -> #{1 => x, 2 => y, c => {d}}.
