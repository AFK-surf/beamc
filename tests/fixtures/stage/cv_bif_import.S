%% Not from Erlang source: a `gc_bif1` whose import, `erlang:cv_no_bif/1`, is no BIF. The certified build refuses the module for the
%% opcode, before it looks at the import (`stage-guarded.tsv`, `import_is_bif`). Assembled by `beam_asm`, as `erlc` would refuse it:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_bif_import.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_bif_import.beam", B), halt().'
{module, cv_bif_import}.
{exports, [{b, 1}]}.
{labels, 3}.
{function, b, 1, 2, [
  {label, 1}, {func_info, {atom, cv_bif_import}, {atom, b}, 1},
  {label, 2}, {gc_bif, cv_no_bif, {f, 0}, 1, [{x, 0}], {x, 0}}, return]}.
