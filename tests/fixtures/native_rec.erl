-module(native_rec).
-export([new_point/2, move_x/2, get_x/1]).
-record #point{x = 0, y = 0}.
new_point(X, Y) -> #point{x = X, y = Y}.
move_x(#point{x = X} = P, Dx) -> P#point{x = X + Dx}.
get_x(#point{x = X}) -> X.
