#!/usr/bin/env escript
%% Builds e2e_nrec_lit_terms.beam: one function per literal, each returning a native record whose
%% is_exported flag is chosen here. `erlc` does not write such literals, but the format allows them.
main([]) ->
    Dir = filename:dirname(escript:script_name()),
    Pub = {e2e_nrec_a, pub, [{a, 1}]},
    Pt = {e2e_nrec_a, pt, [{x, 1}, {y, 2}]},
    Undeclared = {e2e_nrec_a, nope, [{b, 3}]},
    NoModule = {no_such_module, r, [{b, 3}]},
    Literals = [{pub_exported, 1, Pub}, {pub_private, 0, Pub},
                {pt_exported, 1, Pt}, {pt_private, 0, Pt},
                {undeclared_exported, 1, Undeclared}, {undeclared_private, 0, Undeclared},
                {no_module_exported, 1, NoModule}, {no_module_private, 0, NoModule}],
    Module = e2e_nrec_lit_terms,
    Count = length(Literals),
    Functions = [function(Module, I, L) || {I, L} <- lists:enumerate(Literals)],
    Asm = {Module, [{Name, 0} || {Name, _, _} <- Literals], [], #{}, Functions, 2 * Count + 1},
    {ok, Module, Beam} = compile:forms(Asm, [from_asm, binary, report]),
    ok = file:write_file(filename:join(Dir, "e2e_nrec_lit_terms.beam"), Beam).

function(Module, I, {Name, Flag, Record}) ->
    {function, Name, 0, 2 * I,
     [{label, 2 * I - 1}, {line, []}, {func_info, {atom, Module}, {atom, Name}, 0},
      {label, 2 * I}, {move, {literal, binary_to_term(etf(Flag, Record))}, {x, 0}}, return]}.

%% RECORD_EXT: field count, flags, module, name, keys, values.
etf(Flag, {Module, Name, Fields}) ->
    iolist_to_binary([131, 67, <<(length(Fields)):32, Flag>>, atom(Module), atom(Name),
                      [atom(K) || {K, _} <- Fields], [[97, V] || {_, V} <- Fields]]).

atom(A) -> B = atom_to_binary(A), [119, byte_size(B), B].
