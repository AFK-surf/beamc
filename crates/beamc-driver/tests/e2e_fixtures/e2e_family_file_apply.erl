-module(e2e_family_file_apply).
-export([main/0]).

main() ->
    put(file_backend, prim_file),
    M = get(file_backend),
    [233] = apply(M, internal_normalize_utf8, [<<101, 204, 129>>]),
    erlang:display(file_ok).
