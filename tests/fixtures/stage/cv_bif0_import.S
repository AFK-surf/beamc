%% Not from Erlang source: a `bif0` of `erlang:self/0`, one of `erlang:node/0` and one of `erlang:make_ref/0`, for which OTP's loader has no
%% rule. The certified build admits the first two and refuses the module for the third (`import_is_bif0`). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_bif0_import.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_bif0_import.beam", B), halt().'
{module, cv_bif0_import}.
{exports, [{s, 0}, {n, 0}, {r, 0}]}.
{labels, 7}.
{function, s, 0, 2, [
  {label, 1}, {func_info, {atom, cv_bif0_import}, {atom, s}, 0},
  {label, 2}, {bif, self, {f, 0}, [], {x, 0}}, return]}.
{function, n, 0, 4, [
  {label, 3}, {func_info, {atom, cv_bif0_import}, {atom, n}, 0},
  {label, 4}, {bif, node, {f, 0}, [], {x, 0}}, return]}.
{function, r, 0, 6, [
  {label, 5}, {func_info, {atom, cv_bif0_import}, {atom, r}, 0},
  {label, 6}, {bif, make_ref, {f, 0}, [], {x, 0}}, return]}.
