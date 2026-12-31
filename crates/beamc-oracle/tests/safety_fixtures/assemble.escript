#!/usr/bin/env escript
%% Assembles a `.S` file to a `.code` file, unlike `erlc` without checking it (`beam_validator`).
%% It is a BEAM file, by another name because the tests that take every `.beam` of the repository
%% expect to compile it.
main([File]) ->
    {ok, Forms} = file:consult(File),
    {module, Mod} = lists:keyfind(module, 1, Forms),
    {labels, Labels} = lists:keyfind(labels, 1, Forms),
    Fs = functions(Forms),
    Exports = [{F, A} || {function, F, A, _, _} <- Fs, not lists:prefix("private_", atom_to_list(F))],
    {ok, Beam} = beam_asm:module({Mod, Exports, [], #{}, Fs, Labels}, [], [], []),
    ok = file:write_file(filename:rootname(File) ++ ".code", Beam).

functions([{function, F, A, L} | T]) ->
    {Code, Rest} = lists:splitwith(fun(I) -> element(1, I) =/= function orelse not is_tuple(I) end,
                                   [case I of _ when is_atom(I) -> {I}; _ -> I end || I <- T]),
    [{function, F, A, L, [case I of {X} -> X; _ -> I end || I <- Code]} | functions(Rest)];
functions([_ | T]) -> functions(T);
functions([]) -> [].
