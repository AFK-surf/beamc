-module(e2e_family_nif_existing_atom).
-export([main/0]).

main() ->
    put(dispatch, {erlang, list_to_existing_atom, binary_to_existing_atom}),
    {Module, FromList, FromBinary} = erase(dispatch),
    Load = apply(Module, FromList, ["load_nif"]),
    Load = apply(Module, FromBinary, [<<"load_nif">>, utf8]),
    {error, {Reason, _}} = apply(Module, Load, ["/beamc-nonexistent-nif", 0]),
    erlang:display(Reason).
