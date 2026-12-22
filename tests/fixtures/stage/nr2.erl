-module(nr2).
-export([a/1]).
-record #point{x = 0, y = foo, z}.
-record #q{}.
a(X) -> X.
