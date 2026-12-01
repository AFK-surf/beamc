-module(e2e_magic_reference).
-export([main/0]).

main() ->
    Ref = atomics:new(1, []),
    case Ref of
        _ when is_reference(Ref) -> erlang:display(true);
        _ -> erlang:display(false)
    end.
