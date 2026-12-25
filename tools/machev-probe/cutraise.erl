%% cutrt.sh's program: no clause matches, so the program ends by an exception: Raise.
-module(cutraise).
-export([main/0]).
main() -> f(a).
f(b) -> c.
