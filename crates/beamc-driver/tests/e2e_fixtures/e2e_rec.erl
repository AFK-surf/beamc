-module(e2e_rec).
-export([main/0]).

main() ->
    P = native_rec:new_point(1, 2),
    erlang:display(is_record(P)),
    erlang:display(is_tuple(P)),
    erlang:display(native_rec:get_x(P)),
    P2 = native_rec:move_x(P, 10),
    erlang:display(native_rec:get_x(P2)),
    erlang:display(native_rec:get_x(P)),
    done.
