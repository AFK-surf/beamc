-module(static_nif).
-export([main/0, make/1, read/2]).
-nifs([make/1, read/2]).
-on_load(init/0).

init() ->
    erlang:load_nif("static_nif", 1).

main() ->
    Counter = make(4294967338),
    true = is_reference(Counter),
    erlang:display(read(Counter, <<255>>)),
    try read(not_a_resource, <<255>>) of
        _ -> erlang:error(expected_badarg)
    catch
        error:badarg -> erlang:display(badarg)
    end.

make(_) -> erlang:nif_error(not_loaded).
read(_, _) -> erlang:nif_error(not_loaded).
