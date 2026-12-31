%% Stock-only inspection of BEAM imports. The native program does not include this module.
-module(beamc_ct_inventory).
-export([list_imports/1]).

imports(Path) ->
    {ok, {_, [{imports, Imports}]}} = beam_lib:chunks(Path, [imports]),
    Imports.

list_imports(Paths) ->
    [io:format("beamc-import\t~s\t~s\t~B~n", [M, F, A]) ||
        Path <- Paths, {M, F, A} <- imports(Path)],
    ok.
